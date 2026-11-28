from pathlib import Path
import argparse, hashlib, json, os, re, subprocess

ROOT = Path(__file__).resolve().parent
REPO = ROOT.parent.parent
RUNTIME = Path('/workspace/library-files/lefttosolve-runtime/formal-conjectures')
LEAN = Path('/workspace/scratch/3409b31dac3b/lean_env/lean-4.33.1-linux/bin/lean')
ALLOWED = {'propext', 'Classical.choice', 'Quot.sound'}

def run(pid):
    out = ROOT / 'verification' / pid
    overlay = out / 'overlay'
    module = 'S_' + re.sub('[^A-Za-z0-9]', '_', pid)
    target = overlay / 'OMAStatements' / (module + '.lean')
    target.parent.mkdir(parents=True, exist_ok=True)
    statement = ROOT / 'statements' / (pid + '.lean')
    proof = ROOT / 'proofs' / (pid + '.lean')
    target.write_text(statement.read_text())
    paths = [overlay, RUNTIME / '.lake/build/lib/lean']
    paths += list((RUNTIME / '.lake/packages').glob('*/.lake/build/lib/lean'))
    paths += [LEAN.parent.parent / 'lib/lean']
    env = os.environ.copy()
    env['LEAN_PATH'] = ':'.join(str(p) for p in paths)
    print(f'{pid}: starting lint',flush=True)
    record = {'problem_id': pid, 'lean': '4.33.1', 'statement_body_unchanged': True}
    for kind, path in [('statement', statement), ('proof', proof)]:
        rel = f'{kind}s/{pid}.lean'
        lint = subprocess.run(['python3', str(REPO/'tools/lint.py'), rel,
                               str(REPO/'data/catalog.json')], cwd=REPO,
                              text=True, capture_output=True)
        (out / f'{kind}-lint.json').write_text(lint.stdout)
        if lint.returncode:
            record.update(ok=False, stage=f'{kind}-lint', log=lint.stdout+lint.stderr)
            break
    else:
        print(f'{pid}: compiling statement',flush=True)
        compiled = subprocess.run([str(LEAN), '-j1', '-DautoImplicit=false', '--root', str(overlay),
                                   '-o', str(target.with_suffix('.olean')), str(target)],
                                  cwd=RUNTIME, env=env, text=True, capture_output=True, timeout=180)
        (out/'statement.log').write_text(compiled.stdout+compiled.stderr)
        if compiled.returncode:
            record.update(ok=False, stage='statement-compile', log=compiled.stdout+compiled.stderr)
        else:
            print(f'{pid}: compiling exact-target proof',flush=True)
            code = proof.read_text()
            theorem = 'OMA.disproof' if 'theorem OMA.disproof' in code else 'OMA.solution'
            audit = out/'ExactAudit.lean'
            audit.write_text(code+'\n#print axioms '+theorem+'\n')
            checked = subprocess.run([str(LEAN), '-j1', '-DautoImplicit=false', '-DwarningAsError=true', str(audit)],
                                     cwd=RUNTIME, env=env, text=True, capture_output=True, timeout=240)
            log = checked.stdout+checked.stderr
            (out/'proof.log').write_text(log)
            match = re.search(re.escape("'"+theorem+"' depends on axioms: ")+r'\[([^\]]*)\]',log,re.S)
            axioms = [x.strip() for x in match.group(1).split(',') if x.strip()] if match else None
            if ("'"+theorem+"' does not depend on any axioms") in log: axioms=[]
            record.update(ok=checked.returncode==0 and axioms is not None and set(axioms)<=ALLOWED,
                          stage='proof-audit', theorem=theorem, axioms=axioms, returncode=checked.returncode,
                          proof_sha256=hashlib.sha256(proof.read_bytes()).hexdigest(),
                          statement_sha256=hashlib.sha256(statement.read_bytes()).hexdigest())
            if not record['ok']: record['log']=log
    (out/'result.json').write_text(json.dumps(record,indent=2)+'\n')
    print(json.dumps(record),flush=True)
    return record

if __name__ == '__main__':
    parser=argparse.ArgumentParser()
    parser.add_argument('--runtime', type=Path, default=RUNTIME,
                        help='Pinned formal-conjectures checkout with built Mathlib dependencies')
    parser.add_argument('--lean', type=Path, default=LEAN,
                        help='Lean 4.33.1 executable')
    parser.add_argument('ids',nargs='+')
    args=parser.parse_args()
    RUNTIME=args.runtime.resolve()
    LEAN=args.lean.resolve()
    results=[run(pid) for pid in args.ids]
    raise SystemExit(0 if all(r['ok'] for r in results) else 1)
