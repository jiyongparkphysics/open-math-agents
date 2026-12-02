"""Compile the companion using the Lean and Mathlib selected by `lake env`."""

import argparse
import os
import re
import subprocess
import sys
import tempfile
from concurrent.futures import FIRST_COMPLETED, ThreadPoolExecutor, wait
from graphlib import TopologicalSorter
from pathlib import Path


SOURCE = Path(__file__).resolve().parent / "lean"
AUDIT = (
    "A015134.bartell2023_all",
    "A015134.nutt_verified",
    "A015134.H2.count_of_nonexceptional",
    "A015134.H2.bartell2024_iff",
    "A015134.original_iff_nonexceptional",
)


def dependencies():
    graph = {}
    for source in sorted(SOURCE.rglob("*.lean")):
        name = ".".join(source.relative_to(SOURCE).with_suffix("").parts)
        imports = re.findall(r"^import\s+([\w.]+)", source.read_text(encoding="utf-8-sig"), re.M)
        graph[name] = {item for item in imports if item.split(".")[0] != "Mathlib"}
    for name, imports in graph.items():
        missing = imports - graph.keys()
        if missing:
            raise ValueError(f"Missing dependencies of {name}: {sorted(missing)}")
    return graph


def build(output, jobs):
    env = os.environ.copy()
    paths = [str(Path(p).resolve()) for p in env.get("LEAN_PATH", "").split(os.pathsep) if p]
    env["LEAN_PATH"] = os.pathsep.join([str(output), *paths])

    def compile_module(name):
        path = Path(*name.split("."))
        target = (output / path).with_suffix(".olean")
        target.parent.mkdir(parents=True, exist_ok=True)
        subprocess.run(
            ["lean", "-o", str(target), str(path.with_suffix(".lean"))],
            cwd=SOURCE, env=env, check=True,
        )
        return name

    sorter = TopologicalSorter(dependencies())
    sorter.prepare()
    subprocess.run(["lean", "--version"], check=True)
    with ThreadPoolExecutor(max_workers=jobs) as pool:
        pending = set()
        while sorter.is_active():
            pending.update(pool.submit(compile_module, name) for name in sorter.get_ready())
            done, pending = wait(pending, return_when=FIRST_COMPLETED)
            for future in done:
                name = future.result()
                sorter.done(name)
                print(f"Checked {name}", flush=True)

    declarations = "\n".join(f"#print axioms {name}" for name in AUDIT)
    result = subprocess.run(
        ["lean", "--stdin"], cwd=SOURCE, env=env,
        input=f"import A015134Equivalence\nimport NuttVerified\n{declarations}\n",
        text=True, encoding="utf-8", stdout=subprocess.PIPE, check=True,
    )
    print(result.stdout, end="")
    allowed = {"propext", "Classical.choice", "Quot.sound"}
    for name in AUDIT:
        match = re.search(rf"'{re.escape(name)}' depends on axioms:\s*\[([^\]]*)\]", result.stdout)
        if not match or set(match[1].split(", ")) - allowed:
            raise RuntimeError(f"Unexpected axiom report for {name}")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("-j", "--jobs", type=int, default=1, help="number of concurrent Lean processes")
    args = parser.parse_args()
    if args.jobs < 1:
        parser.error("--jobs must be positive")
    try:
        with tempfile.TemporaryDirectory(prefix="a015134-") as temp:
            build(Path(temp).resolve(), args.jobs)
    except (OSError, ValueError, RuntimeError, subprocess.CalledProcessError) as error:
        sys.exit(str(error))
