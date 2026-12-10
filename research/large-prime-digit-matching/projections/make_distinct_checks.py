"""Split the 32 independent deletion-equation batches into bounded-memory Lean files."""
from pathlib import Path

root = Path(__file__).resolve().parent.parent / "lean"
def write(name, lines):
    (root / (name+".lean")).write_text("\n".join(lines)+"\n", encoding="utf8")

for packet in range(32):
    lines = ["import DistinctRanges", "namespace DigitPermanent", "set_option maxRecDepth 32768",
             "set_option maxHeartbeats 3000000"]
    for b in [packet]:
        lines.append(f"theorem deletion{b} : batchTest {b} = true := by decide +kernel")
    lines.append("end DigitPermanent")
    write(f"DistinctChecks{packet}", lines)

lines = [f"import DistinctChecks{i}" for i in range(32)] + ["namespace DigitPermanent",
    "open Finset", "set_option maxRecDepth 32768", "set_option maxHeartbeats 3000000",
    "theorem deletions (b : Fin 32) : batchTest b.val = true := by",
    "  fin_cases b"]
lines.extend(f"  · exact deletion{i}" for i in range(32))
lines += ["theorem small_values : ∀ S ∈ (Icc 1 10).powerset, S.card ≤ 2 →",
          "    0 < T 1 (code S) ∧ T 1 (code S) < 23 := by decide +kernel",
          "end DigitPermanent"]
write("DistinctAllValues",lines)
