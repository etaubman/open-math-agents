#!/usr/bin/env python3
"""Compile the delivered Lean files and audit the exported proof dependencies.

Run `lake update && lake exe cache get` once in this directory, then
`python verify.py`. Alternatively pass --project /path/to/pinned/mathlib/project.
No source checkout is modified; temporary statement modules are isolated.
"""
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
import argparse
import json
import os
import re
import subprocess
import tempfile

BASE = Path(__file__).resolve().parent
ALLOWED = {'propext', 'Classical.choice', 'Quot.sound'}
parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument('--project', type=Path, default=BASE)
parser.add_argument('--ids', help='Comma-separated problem IDs; default is every included result')
parser.add_argument('--workers', type=int, default=3)
parser.add_argument('--standalone-only', action='store_true')
args = parser.parse_args()
project = args.project.resolve()
entries = json.loads((BASE / 'status.json').read_text())
if args.ids:
    selected = set(args.ids.split(','))
    entries = [x for x in entries if x['id'] in selected]
    missing = selected - {x['id'] for x in entries}
    if missing:
        raise SystemExit(f'Unknown IDs: {sorted(missing)}')

def check_audit(output):
    reports = re.findall(r'depends on axioms: \[(.*?)\]', output, re.S)
    if not reports and 'does not depend on any axioms' not in output:
        raise RuntimeError('No axiom audit appeared in Lean output')
    used = set()
    for report in reports:
        used.update(x.strip() for x in report.split(',') if x.strip())
    if not used <= ALLOWED:
        raise RuntimeError(f'Unexpected proof dependency: {sorted(used - ALLOWED)}')
    return sorted(used)

def verify(entry):
    pid = entry['id']
    outputs = []
    checks = []
    with tempfile.TemporaryDirectory(prefix='non_oeis_') as directory:
        temp = Path(directory)
        env = os.environ.copy()
        env['LEAN_PATH'] = str(temp) + (os.pathsep + env['LEAN_PATH'] if env.get('LEAN_PATH') else '')

        def run(arguments, audit=False):
            command = ['lake', 'env', 'lean', '-DautoImplicit=false', *arguments]
            result = subprocess.run(command, cwd=project, env=env, text=True,
                                    stdout=subprocess.PIPE, stderr=subprocess.STDOUT, timeout=300)
            outputs.append(result.stdout)
            if result.returncode:
                raise RuntimeError(f'{pid}: Lean failed\n{result.stdout}')
            return check_audit(result.stdout) if audit else []

        standalone = BASE / 'solutions' / f'{pid}.lean'
        axioms = run([str(standalone)], audit=True)
        checks.append('standalone compilation and axiom audit')
        if not args.standalone_only:
            module = 'S_' + re.sub(r'[^A-Za-z0-9]', '_', pid)
            statement = temp / 'OMAStatements' / f'{module}.lean'
            statement.parent.mkdir()
            statement.write_text((BASE / 'statements' / f'{pid}.lean').read_text())
            run(['--root=' + str(temp), '-o', str(statement.with_suffix('.olean')), str(statement)])
            checks.append('separately compiled statement')
            audit = temp / 'ProofAudit.lean'
            audit.write_text((BASE / 'proofs' / f'{pid}.lean').read_text()
                             + '\n#print axioms ' + entry['theorem'] + '\n')
            axioms = run([str(audit)], audit=True)
            checks.append('exact imported proof compilation and axiom audit')
    return {'id': pid, 'verified': True, 'checks': checks, 'axioms': axioms, 'output': '\n'.join(outputs)}

results = []
with ThreadPoolExecutor(max_workers=args.workers) as executor:
    for result in executor.map(verify, entries):
        results.append(result)
        print(json.dumps({k: v for k, v in result.items() if k != 'output'}), flush=True)
print(f'PASS: {len(results)} problem developments; all audited axioms are standard.')
