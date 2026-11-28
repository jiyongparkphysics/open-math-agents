import A183244.RowFormula
import A183244.Physical
import A183244.BaseSplit
import A183244.WordRanks
import A183244.RowExamples

namespace OMA.Displacement.AllRows
open Finset

/-- The same closed form as the tree formula, with all coefficients executable. -/
theorem entry_wordTail (s n : ℕ) (hn : s ≤ n) : entry (s+1) n = wordTail s n := by
  rw [tail_by_classes s n hn]
  unfold wordTail
  apply sum_congr rfl
  intro k _
  have hk := k.isLt
  rw [physical_class, blocks_base s k.val (s-k.val) (by omega), W_wordSum]

/-- Before stabilization the permutation permanent can be expanded one source at a time.
This piecewise expression covers the whole OEIS table in one-based rows and columns. -/
theorem entry_all_indices (s n : ℕ) : entry (s+1) n =
    if s ≤ n then wordTail s n
    else OMA.PermBase.expand (2*n+s) (OMA.PermBase.gap n (2*n+s)) := by
  split
  · exact entry_wordTail _ _ (by assumption)
  · exact entry_eq_expand _ _

end OMA.Displacement.AllRows
