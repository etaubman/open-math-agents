#!/usr/bin/env python3
"""Recheck the pinned non-OEIS proof bundle, without trusting stored verdicts."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys

ROOT = Path(__file__).resolve().parent
ALLOWED_AXIOMS = {'propext', 'Classical.choice', 'Quot.sound'}


def run(command, cwd, env=None):
    result = subprocess.run([str(x) for x in command], cwd=cwd, env=env,
                            text=True, stdout=subprocess.PIPE,
                            stderr=subprocess.STDOUT, timeout=900)
    return {'command': [str(x) for x in command], 'exit_code': result.returncode,
            'output': result.stdout}


def require_ok(record):
    if record['exit_code'] != 0:
        raise RuntimeError(record['output'] or f"Command failed: {record['command']}")
    return record['output']


def check_hashes(rows):
    for row in rows:
        pid = row['id']
        for filename, folder in [('solution.lean', 'solutions'),
                                 ('statement.lean', 'statements'),
                                 ('proof.lean', 'proofs')]:
            path = ROOT / folder / (pid + '.lean')
            expected = row['verification']['files'][filename]['sha256']
            actual = hashlib.sha256(path.read_bytes()).hexdigest()
            if actual != expected:
                raise RuntimeError(f'Source hash differs: {path}')
    print(f'PASS: source hashes for {len(rows)} results', flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--runtime', type=Path, default=ROOT,
                        help='Lake project containing the pinned Mathlib checkout')
    parser.add_argument('--lean', default='lean', help='Lean executable, or absolute path')
    parser.add_argument('--lint-repo', type=Path,
                        help='Original open-math-agents checkout for optional repeat lint')
    parser.add_argument('--setup', action='store_true',
                        help='Fetch the pinned dependencies using Lake and Mathlib cache')
    parser.add_argument('--hashes-only', action='store_true')
    parser.add_argument('--only', nargs='+', metavar='PROBLEM_ID')
    args = parser.parse_args()
    manifest = json.loads((ROOT / 'manifest.json').read_text())
    rows = manifest['results']
    if args.only:
        unknown = set(args.only) - {r['id'] for r in rows}
        if unknown:
            parser.error(f'Unknown problem IDs: {sorted(unknown)}')
        rows = [r for r in rows if r['id'] in args.only]
    check_hashes(rows)
    if args.hashes_only:
        return 0
    runtime = args.runtime.expanduser().resolve()
    if args.setup:
        if runtime != ROOT:
            parser.error('--setup is only supported for this bundle as the runtime')
        print('Fetching pinned dependencies with Lake...', flush=True)
        require_ok(run(['lake', 'update'], ROOT))
        modules = set()
        for folder in ['solutions', 'statements', 'proofs']:
            for path in (ROOT / folder).glob('*.lean'):
                modules.update(re.findall(r'^import (Mathlib(?:\.[\w]+)*)\s*$',
                                          path.read_text(), re.M))
        require_ok(run(['lake', 'exe', 'cache', 'get', *sorted(modules)], ROOT))

    version = require_ok(run([args.lean, '--version'], runtime))
    if not re.search(r'\bversion\s+4\.33\.1\b', version):
        raise RuntimeError(f'Expected Lean 4.33.1, got {version.strip()}')
    mathlib = runtime / '.lake/packages/mathlib'
    revision = require_ok(run(['git', 'rev-parse', 'HEAD'], mathlib)).strip()
    if revision != manifest['mathlib_commit']:
        raise RuntimeError(f'Mathlib pin mismatch: {revision}')
    paths = sorted(p for p in (runtime / '.lake/packages').glob('*/.lake/build/lib/lean')
                   if p.is_dir())
    own_build = runtime / '.lake/build/lib/lean'
    if own_build.is_dir():
        paths.append(own_build)
    if not (mathlib / '.lake/build/lib/lean/Mathlib').is_dir():
        raise RuntimeError('Mathlib compiled modules missing; run --setup or supply a built runtime')
    work = ROOT / '.recheck'
    work.mkdir(exist_ok=True)
    lint_root = None
    lint_script = None
    if args.lint_repo:
        lint_repo = args.lint_repo.expanduser().resolve()
        lint_script = lint_repo / 'tools/lint.py'
        if not lint_script.is_file() or not (lint_repo / 'data/catalog.json').is_file():
            raise RuntimeError('The lint repository must contain tools/lint.py and data/catalog.json')
        lint_root = work / 'lint'
        lint_root.mkdir(exist_ok=True)
        for folder in ['statements', 'proofs']:
            (lint_root / folder).mkdir(exist_ok=True)
            for row in rows:
                shutil.copyfile(ROOT / folder / (row['id'] + '.lean'),
                                lint_root / folder / (row['id'] + '.lean'))
    summary = []
    for row in rows:
        pid = row['id']
        print(f'Checking {pid}...', flush=True)
        directory = work / pid
        overlay = directory / 'OMAStatements'
        overlay.mkdir(parents=True, exist_ok=True)
        module = 'S_' + re.sub(r'[^A-Za-z0-9]', '_', pid)
        statement = overlay / (module + '.lean')
        shutil.copyfile(ROOT / 'statements' / (pid + '.lean'), statement)
        proof_text = (ROOT / 'proofs' / (pid + '.lean')).read_text()
        theorem = row['verification']['theorem']
        audit = directory / 'Audit.lean'
        audit.write_text(proof_text + '\n#print axioms ' + theorem + '\n')
        env = os.environ.copy()
        env['LEAN_PATH'] = os.pathsep.join(str(p) for p in [directory, *paths])
        commands = []
        if lint_script:
            for folder in ['statements', 'proofs']:
                commands.append(([sys.executable, '-I', lint_script,
                                  f'{folder}/{pid}.lean', lint_repo / 'data/catalog.json'],
                                 lint_root, None))
        commands.extend([
            ([args.lean, '-j1', ROOT / 'solutions' / (pid + '.lean')], runtime, env),
            ([args.lean, '-j1', '--root=' + str(directory), '-o',
              statement.with_suffix('.olean'), statement], runtime, env),
            ([args.lean, '-j1', '-DautoImplicit=false', audit], runtime, env),
        ])
        records = []
        for command, cwd, command_env in commands:
            record = run(command, cwd, command_env)
            records.append(record)
            (directory / 'commands.json').write_text(json.dumps(records, indent=2))
            require_ok(record)
        output = records[-1]['output']
        found = re.search(r"'" + re.escape(theorem) +
                          r"' depends on axioms: \[(.*?)\]", output, re.S)
        no_axioms = f"'{theorem}' does not depend on any axioms" in output
        axioms = sorted({x.strip() for x in found.group(1).replace('\n', ' ').split(',')
                         if x.strip()}) if found else []
        if not (found or no_axioms) or not set(axioms) <= ALLOWED_AXIOMS:
            raise RuntimeError(f'Failed axiom audit for {pid}: {output}')
        verdict = dict(id=pid, verified=True, theorem=theorem, axioms=axioms,
                       lint_rerun=bool(lint_script))
        (directory / 'result.json').write_text(json.dumps(verdict, indent=2))
        summary.append(verdict)
        print(f'PASS: {pid}; axioms={axioms}', flush=True)
    (work / 'summary.json').write_text(json.dumps(summary, indent=2))
    print(f'PASS: {len(summary)} complete developments and exact targets verified', flush=True)
    if not lint_script:
        print('Original lint records are bundled; repeat lint was not requested.', flush=True)
    return 0


if __name__ == '__main__':
    try:
        sys.exit(main())
    except (RuntimeError, OSError, subprocess.TimeoutExpired) as exc:
        print(f'FAIL: {exc}', file=sys.stderr)
        sys.exit(1)
