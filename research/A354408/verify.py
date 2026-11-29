"""Check the two A354408 row bounds against this checkout with Lean and Mathlib v4.33.1.

Run under `lake env python` in the pinned Mathlib environment. All compiler
outputs are temporary. The two imported sources come directly from this repository.
"""
from pathlib import Path
import os
import re
import shutil
import subprocess
import tempfile

SOURCE = Path(__file__).resolve().parent
REPO = SOURCE.parents[1]
THEOREMS = (
    "even_spread_error", "minFac_spread_error", "spread_prime",
    "spread_four", "spread_six", "spread_nine", "small_composite",
)
STANDARD_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}


def verify():
    lean = shutil.which("lean")
    if not lean:
        raise SystemExit("Run this script under lake env in a Mathlib v4.33.1 checkout.")
    version = subprocess.check_output([lean, "--version"], encoding="utf-8")
    if not re.search(r"\bversion 4\.33\.1(?:,|\s)", version):
        raise SystemExit(f"This proof uses Lean 4.33.1. Found {version.strip()}")
    with tempfile.TemporaryDirectory() as tmp:
        work = Path(tmp)
        # lake env may give relative search paths. Preserve their meaning after
        # changing to the temporary directory needed for module-name resolution.
        inherited = [str(Path(s).resolve()) for s in os.environ.get("LEAN_PATH", "").split(os.pathsep) if s]
        env = dict(os.environ, LEAN_PATH=os.pathsep.join([str(work), *inherited]))
        sources = [
            (REPO / "statements/oeis-a354408.lean", "OMAStatements/S_oeis_a354408.lean"),
            (REPO / "proofs/oeis-a354408.lean", "proofs/oeis-a354408.lean"),
            (SOURCE / "RowSpread.lean", "RowSpread.lean"),
        ]
        for original, rel in sources:
            copied = work / rel
            copied.parent.mkdir(parents=True, exist_ok=True)
            shutil.copyfile(original, copied)
            subprocess.run([lean, "-j1", "-M", "7000", "-o", str(Path(rel).with_suffix(".olean")), rel],
                           cwd=work, env=env, check=True)
        audit = "import RowSpread\n" + "".join(f"#print axioms OMA.Spread.{n}\n" for n in THEOREMS)
        (work / "Audit.lean").write_text(audit, encoding="utf-8")
        report = subprocess.check_output([lean, "-j1", "Audit.lean"], cwd=work, env=env, encoding="utf-8")
        print(report.strip())
        entries = re.findall(r"^'OMA\.Spread\.(\w+)' depends on axioms: \[([^\]]*)\]$", report, re.M)
        if {name for name, _ in entries} != set(THEOREMS):
            raise SystemExit("Incomplete axiom audit")
        for name, axioms in entries:
            if set(axioms.split(", ")) - STANDARD_AXIOMS:
                raise SystemExit(f"Unexpected axiom in {name}")


if __name__ == "__main__":
    verify()
