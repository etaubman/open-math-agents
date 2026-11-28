#!/usr/bin/env python3
"""Compile exact original targets and audit every final theorem's axioms."""
from pathlib import Path
import argparse,hashlib,json,re,shlex,subprocess,sys,time
p=argparse.ArgumentParser()
p.add_argument('--lean-command',default='lake env lean -j1 -DautoImplicit=false')
p.add_argument('--timeout',type=int,default=1800)
a=p.parse_args()
ROOT=Path(__file__).resolve().parent.parent
manifest=json.loads((ROOT/'manifest.json').read_text())
allowed=set(manifest['allowed_axioms'])
if len(manifest['results'])!=10:raise SystemExit('Expected exactly ten problem results.')
if len({row['id'] for row in manifest['results']})!=10:
 raise SystemExit('Problem identifiers must be distinct.')
if any(not row['id'].startswith(('mo-','mse-')) for row in manifest['results']):
 raise SystemExit('Only MathOverflow and Mathematics Stack Exchange problems are included.')
imports=set(); bodies=[]
for row in manifest['results']:
 for field,hashfield in [('standalone_file','standalone_sha256'),('original_statement_file','original_statement_sha256'),('submission_file','submission_sha256')]:
  if hashlib.sha256((ROOT/row[field]).read_bytes()).hexdigest()!=row[hashfield]:
   raise SystemExit(f'Checksum mismatch: {row[field]}')
 proof=(ROOT/row['standalone_file']).read_text()
 original=(ROOT/row['original_statement_file']).read_text()
 submission=(ROOT/row['submission_file']).read_text()
 for source in [proof,submission]:
  clean=re.sub(r'/\-.*?\-/','',source,flags=re.S)
  clean=re.sub(r'--[^\n]*','',clean)
  if re.search(r'\b(sorry|admit|axiom|native_decide|unsafe|implemented_by)\b',clean):
   raise SystemExit(f'Forbidden token in complete proof for {row["id"]}.')
 imports.update(re.findall(r'^import (Mathlib(?:\.[A-Za-z0-9_]+)*)\s*$',proof+'\n'+submission,re.M))
 stripimports=lambda s:re.sub(r'^import[^\n]*\n','',s,flags=re.M)
 exact=stripimports(original)+'\n'+stripimports(submission)
 exact=exact.replace('OMA.'+row['polarity'],row['exact_theorem'])
 bodies.append(exact+'\n#print axioms '+row['exact_theorem']+'\n')
expected=''.join(f'import {m}\n' for m in sorted(imports))+'\n'+'\n'.join(bodies)
if (ROOT/'evidence/ExactAll.lean').read_text()!=expected:
 raise SystemExit('ExactAll.lean does not reproduce the original targets and submitted proofs.')
start=time.monotonic()
proc=subprocess.run(shlex.split(a.lean_command)+[str(ROOT/'evidence/ExactAll.lean')],cwd=ROOT,text=True,
                    stdout=subprocess.PIPE,stderr=subprocess.STDOUT,timeout=a.timeout)
(ROOT/'evidence/root-exact-check.log').write_text(proc.stdout)
results=[]
for row in manifest['results']:
 name=row['exact_theorem']
 m=re.search(re.escape("'"+name+"' depends on axioms: ")+r'\[([^\]]*)\]',proc.stdout,re.S)
 ax=[x.strip() for x in m.group(1).replace('\n',' ').split(',') if x.strip()] if m else None
 if re.search(re.escape("'"+name+"' does not depend on any axioms"),proc.stdout):ax=[]
 results.append({'id':row['id'],'theorem':name,'axioms':ax,'passed':proc.returncode==0 and ax is not None and set(ax)<=allowed})
report={'lean_exit_code':proc.returncode,'elapsed_seconds':round(time.monotonic()-start,2),
        'exact_source_matches_preserved_targets_and_submissions':True,
        'checked_source_sha256':hashlib.sha256((ROOT/'evidence/ExactAll.lean').read_bytes()).hexdigest(),
        'results':results,'all_ten_passed':len(results)==10 and all(r['passed'] for r in results)}
(ROOT/'evidence/root-verification.json').write_text(json.dumps(report,indent=2)+'\n')
print(json.dumps(report,indent=2))
if proc.returncode or not report['all_ten_passed']:
 print(proc.stdout,file=sys.stderr);raise SystemExit(1)
companion=ROOT/'companions/InfiniteTorusLocalChart.lean'
if companion.exists():
 start=time.monotonic()
 cp=subprocess.run(shlex.split(a.lean_command)+[str(companion)],cwd=ROOT,text=True,
                   stdout=subprocess.PIPE,stderr=subprocess.STDOUT,timeout=a.timeout)
 (ROOT/'evidence/root-local-chart-check.log').write_text(cp.stdout)
 names=['OMA.S_mo_143188.main','OMA.S_mo_143188.finiteDimensional_of_open_locallyCompact','OMA.S_mo_143188.no_local_chart']
 audits=[]
 for name in names:
  match=re.search(re.escape("'"+name+"' depends on axioms: ")+r'\[([^\]]*)\]',cp.stdout,re.S)
  axioms=[v.strip() for v in match.group(1).replace('\n',' ').split(',') if v.strip()] if match else None
  audits.append({'theorem':name,'axioms':axioms,'passed':cp.returncode==0 and axioms is not None and set(axioms)<=allowed})
 companion_report={'lean_exit_code':cp.returncode,'elapsed_seconds':round(time.monotonic()-start,2),
                   'source_sha256':hashlib.sha256(companion.read_bytes()).hexdigest(),
                   'results':audits,'all_passed':all(row['passed'] for row in audits)}
 (ROOT/'evidence/root-local-chart-verification.json').write_text(json.dumps(companion_report,indent=2)+'\n')
 print(json.dumps(companion_report,indent=2))
 if not companion_report['all_passed']:
  print(cp.stdout,file=sys.stderr);raise SystemExit(1)
