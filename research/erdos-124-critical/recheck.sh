#!/usr/bin/env bash
set -euo pipefail
if (( $# != 1 )); then
  echo "Usage: bash recheck.sh /path/to/formal-conjectures" >&2
  exit 2
fi
source_dir="$(cd "$(dirname "$0")" && pwd)"
fc_dir="$(cd "$1" && pwd)"
pin=9097e2f90e66d2f6244209cb1c07f7120d17ec53
test "$(git -C "$fc_dir" rev-parse HEAD)" = "$pin"
build_dir="$(mktemp -d)"
trap 'rm -rf "$build_dir"' EXIT
cp "$source_dir/Erdos124Case.lean" "$source_dir/ProjectInstance.lean" "$build_dir/"
cp "$source_dir/Erdos124.erdos124.ne_zero.R2.lean" "$build_dir/ModularReduction.lean"
(
  cd "$fc_dir"
  lake build 'FormalConjectures.ErdosProblems.«124»'
  lake env printenv LEAN_PATH > "$build_dir/paths"
)
cd "$build_dir"
export LEAN_PATH="$(cat paths):$build_dir"
lean --version
echo "Formal Conjectures $pin"
lean -DautoImplicit=false -o Erdos124Case.olean Erdos124Case.lean
cat >> ProjectInstance.lean <<'LEAN'
#print axioms Erdos124Case.last_gap
#print axioms Erdos124Case.all_from_cutoff
#print axioms Erdos124Case.project_membership
#print axioms Erdos124Case.exact_last_exception_upstream
LEAN
cat >> ModularReduction.lean <<'LEAN'
#print axioms OMA.R_Erdos124_erdos124_ne_zero_R2.reserve
#print axioms OMA.R_Erdos124_erdos124_ne_zero_R2.lift_class
#print axioms OMA.R_Erdos124_erdos124_ne_zero_R2.main
LEAN
lean -DautoImplicit=false ProjectInstance.lean > instance.log
lean -DautoImplicit=false ModularReduction.lean > reduction.log
cat instance.log reduction.log
python3 - <<'PY'
from pathlib import Path
import re
allowed = {"propext", "Classical.choice", "Quot.sound"}
reports = Path("instance.log").read_text() + Path("reduction.log").read_text()
matches = re.findall(r"'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)", reports)
assert len(matches) == 7, reports
for name, axioms in matches:
    assert set(filter(None, map(str.strip, axioms.split(",")))) <= allowed, (name, axioms)
print("All seven axiom audits passed.")
PY
python3 "$source_dir/verify.py"
