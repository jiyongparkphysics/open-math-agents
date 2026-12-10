"""Build the integer tables from the subset-deletion recurrence."""
from pathlib import Path
from math import prod

root = Path(__file__).resolve().parent.parent / "lean"
exponents = [1,3,5,7,11,13]
out = ["import Mathlib.Data.Finset.Powerset", "import Mathlib.Order.Interval.Finset.Nat",
       "import Mathlib.Algebra.BigOperators.Group.Finset.Defs",
       "namespace DigitPermanent", "open Finset", "set_option maxRecDepth 4096",
       "def digits (m : ℕ) : Finset ℕ := (Icc 1 10).filter (fun d => m.testBit (d-1))",
       "def code (S : Finset ℕ) : ℕ := ∑ d ∈ S, 2^(d-1)"]
for h in exponents:
    vals = [1]
    for m in range(1, 1024):
        ds = [d for d in range(1,11) if m >> (d-1) & 1]
        v = sum(prod(t for t in ds if t != d)**h * vals[m^(1<<(d-1))] for d in ds)
        vals.append(v if len(ds) <= 8 else 0)
    for q in range(32):
        out.append(f"private def v{h}b{q} : ℕ → ℕ")
        out.extend(f"  | {r} => {v}" for r,v in enumerate(vals[32*q:32*q+32]))
        out.append("  | _ => 0")
    out.append(f"private def v{h} : ℕ → ℕ → ℕ")
    out.extend(f"  | {q} => v{h}b{q}" for q in range(32))
    out.append("  | _ => fun _ => 0")
out.append("def T (h m : ℕ) : ℕ := (match h with")
out.extend(f"  | {h} => v{h}" for h in exponents)
out.extend(["  | _ => fun _ _ => 0) (m / 32) (m % 32)", "end DigitPermanent"])
(root / "DistinctValues.lean").write_text("\n".join(out)+"\n", encoding="utf8")
