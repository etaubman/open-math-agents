"""Reproduce standalone and exact-target kernel checks with pinned Mathlib.

Run `lake update`, `lake exe cache get`, then `python3 verify.py`.
Alternatively supply --lean-command for an existing compatible environment.
"""
from pathlib import Path
import argparse
import concurrent.futures
import hashlib
import json
import re
import shlex
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parent
parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument("--lean-command", default="lake env lean")
parser.add_argument("--jobs", type=int, default=3)
parser.add_argument("--ids", default="", help="Comma-separated problem IDs; default all")
args = parser.parse_args()
manifest = json.loads((ROOT / "manifest.json").read_text())
allowed = set(manifest["allowed_axioms"])
selected = set(filter(None, args.ids.split(",")))
entries = [e for e in manifest["results"] if not selected or e["problem_id"] in selected]

def mathlib_imports(source):
    return re.findall(r"^import (Mathlib(?:\.[A-Za-z0-9_]+)*)\s*$", source, re.M)

def body(source):
    return re.sub(r"^import [^\n]+\n", "", source, flags=re.M)

def audit(output, theorem):
    if re.search(re.escape("'" + theorem + "' does not depend on any axioms"), output):
        return []
    match = re.search(re.escape("'" + theorem + "' depends on axioms: ") + r"\[([^\]]*)\]", output, re.S)
    return [x.strip() for x in match.group(1).split(",") if x.strip()] if match else None

def compile_file(path):
    return subprocess.run(shlex.split(args.lean_command) + [str(path)], cwd=ROOT,
                          text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)

def verify(entry):
    pid = entry["problem_id"]
    logs = ROOT / "verification" / pid
    logs.mkdir(parents=True, exist_ok=True)
    for path, expected in entry["sha256"].items():
        actual = hashlib.sha256((ROOT / path).read_bytes()).hexdigest()
        if actual != expected:
            raise ValueError(f"File hash mismatch: {pid}, {path}")
    standalone_path = ROOT / entry["standalone_file"]
    standalone = standalone_path.read_text()
    original = (ROOT / entry["original_statement_file"]).read_text()
    proof = (ROOT / entry["submission_file"]).read_text()
    modules = sorted(set(mathlib_imports(standalone) + mathlib_imports(proof)))
    # Keep the entire statement body verbatim. Replace only the broad import
    # with the solution's explicit Mathlib dependencies; prove its exact type.
    fixture = "".join(f"import {m}\n" for m in modules)
    fixture += "\n" + body(original) + "\n" + body(proof)
    fixture += "\n#print axioms " + entry["exact_theorem"] + "\n"
    standalone_proc = compile_file(standalone_path)
    (logs / "coordinator-standalone.log").write_text(standalone_proc.stdout)
    standalone_axioms = audit(standalone_proc.stdout, entry["standalone_theorem"])
    with tempfile.TemporaryDirectory(prefix=pid + "-") as temp:
        path = Path(temp) / "ExactTarget.lean"
        path.write_text(fixture)
        proc = compile_file(path)
    (logs / "coordinator-exact.log").write_text(proc.stdout)
    axioms = audit(proc.stdout, entry["exact_theorem"])
    ok = (standalone_proc.returncode == 0 and proc.returncode == 0
          and axioms is not None and standalone_axioms is not None
          and set(axioms) <= allowed and set(standalone_axioms) <= allowed)
    result = {
        "problem_id": pid, "ok": ok,
        "standalone_returncode": standalone_proc.returncode,
        "exact_returncode": proc.returncode,
        "standalone_axioms": standalone_axioms, "exact_axioms": axioms,
        "exact_fixture_sha256": hashlib.sha256(fixture.encode()).hexdigest(),
        "original_statement_body_unchanged": True,
    }
    print(json.dumps(result), flush=True)
    return result

with concurrent.futures.ThreadPoolExecutor(max_workers=max(1, args.jobs)) as pool:
    results = list(pool.map(verify, entries))
(ROOT / "verification" / "coordinator-results.json").write_text(json.dumps(results, indent=2) + "\n")
raise SystemExit(0 if results and all(result["ok"] for result in results) else 1)
