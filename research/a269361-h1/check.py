"""Rebuild the pinned upstream modules, the H1 results, and the axiom audit."""

import argparse
import os
from pathlib import Path
import subprocess
import tempfile


SOURCE = Path(__file__).resolve().parent
UPSTREAM = {
    "OMAStatements/S_oeis_a269361": "ab579c42861a4c66120ff644925cbab3a768501c",
    "OMAReductions/R_oeis_a269361_R1": "fa645c0db3d02a456133e045927cd44ad03a72ae",
}
MODULES = ("Family", "Transport", "PrimeReduction", "LocalMinima", "HardFamily", "Examples",
           "SmoothDescent", "NumericalSmooth", "SmoothMersenne", "SmoothOffset", "SmoothRemainder",
           "Audit")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lean", default="lean", help="path to Lean 4.33.1")
    parser.add_argument("--formal-conjectures", type=Path, required=True,
                        help="formal-conjectures checkout with built mathlib dependencies")
    parser.add_argument("--repository", type=Path, default=SOURCE.parent.parent,
                        help="open-math-agents Git checkout containing the two pinned blobs")
    args = parser.parse_args()
    lake = args.formal_conjectures.resolve() / ".lake"
    libs = [lake / "build/lib/lean", *sorted((lake / "packages").glob("*/.lake/build/lib/lean"))]
    with tempfile.TemporaryDirectory(prefix="a269361-") as temp:
        build = Path(temp)
        env = dict(os.environ, LEAN_PATH=os.pathsep.join(str(p) for p in [build, *libs]))
        for module, blob in UPSTREAM.items():
            path = build / (module + ".lean")
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_bytes(subprocess.check_output(
                ["git", "-C", str(args.repository), "cat-file", "blob", blob]))
        for module in (*UPSTREAM, *MODULES):
            print(f"Checking {module}", flush=True)
            subprocess.run([args.lean, "-DautoImplicit=false", "-DrelaxedAutoImplicit=false",
                            "-o", str(build / (module + ".olean")), module + ".lean"],
                           cwd=build if module in UPSTREAM else SOURCE, env=env, check=True)


if __name__ == "__main__":
    main()
