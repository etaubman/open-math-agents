#!/usr/bin/env python3
"""Reproduce the exact-target and standalone checks for this proof bundle."""
from pathlib import Path
import argparse
import hashlib
import json
import os
import re
import subprocess
import tempfile

parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument('--project', required=True, type=Path, help='Lake project with pinned Mathlib built')
parser.add_argument('--problem', help='Optional single problem id')
parser.add_argument('--lean', help='Lean binary, used with --lean-path for an isolated overlay')
parser.add_argument('--lean-path', help='Complete LEAN_PATH for an isolated dependency overlay')
args = parser.parse_args()
if bool(args.lean) != bool(args.lean_path):
    parser.error('--lean and --lean-path must be supplied together')
root = Path(__file__).resolve().parent
manifest = json.loads((root / 'manifest.json').read_text())
rows = [r for r in manifest['results'] if not args.problem or r['id'] == args.problem]
if not rows:
    parser.error('No such problem in this bundle')
allowed = set(manifest['allowed_axioms'])
env = dict(os.environ)
if args.lean_path:
    env['LEAN_PATH'] = args.lean_path

def check(path, target):
    cmd = ([args.lean] if args.lean else ['lake', 'env', 'lean']) + ['-j1', str(path)]
    result = subprocess.run(cmd, cwd=args.project.resolve(), env=env,
                            capture_output=True, text=True, timeout=1800)
    log = result.stdout + result.stderr
    matches = re.findall(re.escape("'" + target + "' depends on axioms:") + r'\s*\[([^\]]*)\]', log)
    axioms = {a.strip() for a in matches[-1].split(',') if a.strip()} if matches else None
    if "'" + target + "' does not depend on any axioms" in log:
        axioms = set()
    if result.returncode or axioms is None or not axioms <= allowed:
        raise RuntimeError(f'{path.name} failed\n{log}')
    return sorted(axioms)

with tempfile.TemporaryDirectory(prefix='non-oeis-lean-check-') as tmp:
    tmp = Path(tmp)
    for row in rows:
        for name, expected in row['sha256'].items():
            actual = hashlib.sha256((root / name).read_bytes()).hexdigest()
            if actual != expected:
                raise RuntimeError(f'File changed since verification: {name}')
        pid, target = row['id'], row['theorem']
        statement = (root / 'statements' / f'{pid}.lean').read_text()
        proof = (root / 'proofs' / f'{pid}.lean').read_text()
        standalone = (root / 'standalone' / f'{pid}.lean').read_text()
        modules = sorted(set(re.findall(r'^import (Mathlib(?:\.[\w.]+)*)\s*$', proof + '\n' + standalone, re.M)))
        if 'Mathlib' in modules and len(modules) > 1:
            modules.remove('Mathlib')
        body = lambda s: re.sub(r'^import [^\n]+\n', '', s, flags=re.M)
        exact = tmp / f'{pid}-exact.lean'
        exact.write_text(''.join(f'import {m}\n' for m in modules) + '\n' + body(statement)
                         + '\n' + body(proof) + '\n#print axioms ' + target + '\n')
        export = tmp / f'{pid}-standalone.lean'
        export.write_text(standalone + '\n#print axioms ' + target + '\n')
        ax = check(exact, target)
        sx = check(export, target)
        print(json.dumps({'id': pid, 'exact_target': 'passed', 'standalone': 'passed',
                          'axioms': ax, 'standalone_axioms': sx}), flush=True)
