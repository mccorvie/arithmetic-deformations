"""Check the four Lean solutions and their transitive axioms."""
import json
from pathlib import Path
import subprocess

root = Path(__file__).resolve().parents[1]
config = json.loads((root / "comparator.json").read_text())
names = config["theorem_names"]
allowed = {"propext", "Classical.choice", "Quot.sound"}
if len(set(names)) != 4 or set(config["permitted_axioms"]) != allowed:
    raise SystemExit("Unexpected target configuration")
subprocess.run(["lake", "lean", "scripts/lean/KernelCheck.lean", "--", "--run", "scripts/lean/KernelCheck.lean",
                "--lib", "Masullo", "--forbid-new-axioms",
                "--module", "Statements", "--module", "Main"], cwd=root, check=True)
out = subprocess.check_output(["lake", "lean", "scripts/lean/TargetAxioms.lean", "--", "--run",
                               "scripts/lean/TargetAxioms.lean", *names],
                              cwd=root, text=True)
seen = set()
for line in out.splitlines():
    name, axioms = json.loads(line)
    if name not in names or name in seen or set(axioms) - allowed:
        raise SystemExit("Unexpected audit record " + line)
    seen.add(name)
    print(name, ", ".join(sorted(axioms)))
if seen != set(names):
    raise SystemExit("Missing audit records")
