#!/usr/bin/env python3
"""Recheck the exact ten-problem proof bundle and every recorded theorem."""

from pathlib import Path
import argparse
import hashlib
import json
import re
import subprocess
import sys


def without_comments(text):
    """Remove Lean's nested block comments and line comments for source scanning."""
    output = []
    depth = 0
    i = 0
    while i < len(text):
        if text.startswith('/-', i):
            depth += 1
            output.append(' ')
            i += 2
        elif depth and text.startswith('-/', i):
            depth -= 1
            output.append(' ')
            i += 2
        elif depth:
            output.append('\n' if text[i] == '\n' else ' ')
            i += 1
        elif text.startswith('--', i):
            end = text.find('\n', i)
            i = len(text) if end < 0 else end
        else:
            output.append(text[i])
            i += 1
    if depth:
        raise ValueError('Unclosed block comment')
    return ''.join(output)


def main():
    root = Path(__file__).resolve().parent
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--environment-dir', type=Path, default=root,
                        help='Optional existing Lake environment with the exact pinned dependencies')
    args = parser.parse_args()
    environment = args.environment_dir.resolve()
    manifest = json.loads((root / 'manifest.json').read_text())
    source = root / manifest['proof_file']
    source_bytes = source.read_bytes()
    digest = hashlib.sha256(source_bytes).hexdigest()
    if digest != manifest['proof_sha256']:
        raise SystemExit('Proof file does not match the recorded SHA-256.')
    text = source_bytes.decode()
    forbidden = re.findall(r'\b(?:sorry|admit|axiom|native_decide|unsafe|implemented_by|extern)\b',
                           without_comments(text))
    if forbidden:
        raise SystemExit('Rejected proof constructs: ' + ', '.join(forbidden))

    version = subprocess.check_output(['lake', 'env', 'lean', '--version'],
                                      cwd=environment, text=True).strip()
    required_version = manifest['environment']['lean_version']
    if not re.search(r'\bversion ' + re.escape(required_version) + r'(?:\D|$)', version):
        raise SystemExit(f'Wrong Lean version: {version}')
    mathlib = environment / '.lake/packages/mathlib'
    revision = subprocess.check_output(['git', 'rev-parse', 'HEAD'], cwd=mathlib,
                                       text=True).strip()
    if revision != manifest['environment']['mathlib_commit']:
        raise SystemExit('Mathlib checkout does not match the pinned commit.')

    declarations = [d for problem in manifest['problems'] for d in problem['declarations']]
    if len(declarations) != len(set(declarations)):
        raise SystemExit('Duplicate declarations in manifest.')
    directory = root / 'verification'
    directory.mkdir(exist_ok=True)
    audit_file = directory / 'local-audit.lean'
    audit_file.write_text(text + '\n' + '\n'.join('#print axioms ' + d for d in declarations) + '\n')
    command = ['lake', 'env', 'lean', '-j1', '-DautoImplicit=false',
               '-DrelaxedAutoImplicit=false', str(audit_file)]
    run = subprocess.run(command, cwd=environment, text=True, stdout=subprocess.PIPE,
                         stderr=subprocess.STDOUT, timeout=600)
    (directory / 'local-axioms.log').write_text(run.stdout)

    allowed = {'propext', 'Classical.choice', 'Quot.sound'}
    results = []
    for declaration in declarations:
        pattern = re.escape("'" + declaration + "' depends on axioms: [") + r'(.*?)\]'
        found = re.search(pattern, run.stdout, re.S)
        axioms = sorted({s.strip() for s in found.group(1).split(',') if s.strip()}) if found else []
        no_axioms = "'" + declaration + "' does not depend on any axioms" in run.stdout
        results.append({'declaration': declaration, 'axioms': axioms,
                        'verified': bool(found or no_axioms) and set(axioms) <= allowed})
    verified = run.returncode == 0 and all(row['verified'] for row in results)
    report = {'verified': verified, 'exit_code': run.returncode, 'proof_sha256': digest,
              'lean': version, 'mathlib_commit': revision, 'audits': results,
              'strict_auto_implicit': True, 'source_scan_passed': True}
    (directory / 'local-result.json').write_text(json.dumps(report, indent=2) + '\n')
    print(json.dumps({'verified': verified, 'problems': len(manifest['problems']),
                      'audited_declarations': len(results), 'exit_code': run.returncode}))
    if not verified:
        print(run.stdout)
    return 0 if verified else 1


if __name__ == '__main__':
    sys.exit(main())
