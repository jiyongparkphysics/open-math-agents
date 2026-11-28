import A183244.RowWords
import A183244.FerrersTrees
import A183244.PrefixClosed

/-!
# A183244, fixed rows of the minimum-displacement permutation table

In row `s+1`, column `n` counts permutations of `2*n+s` positions for which
each position moves by at least `n`. The geometric formula starts at `n ≥ s`.
The coefficient `gesselStanley s k` counts labelled alternating trees on
`s+2` vertices with exactly `k+1` local maxima (OEIS A029847).
-/

namespace A183244
open Finset OMA.Displacement.AllRows

/-- The fixed-row formula with Gessel–Stanley coefficients. It includes the first row. -/
theorem fixed_row (s n : ℕ) (hn : s ≤ n) :
    entry (s+1) n =
      ∑ k : Fin (s+1),
        (k.val.factorial * (s-k.val).factorial * (gesselStanley s k.val)^2) *
        ((k.val+1)*(s-k.val+1))^(n-s) := by
  simp_rw [gesselStanley_wordSum]
  exact entry_wordTail s n hn

/-- The full table. Before the geometric tail starts, use a finite inclusion-exclusion sum. -/
theorem all_columns (s n : ℕ) : (entry (s+1) n : ℤ) =
    if s ≤ n then
      ((∑ k : Fin (s+1),
        (k.val.factorial * (s-k.val).factorial * (gesselStanley s k.val)^2) *
        ((k.val+1)*(s-k.val+1))^(n-s) : ℕ) : ℤ)
    else ∑ S : Finset (Fin (2*n+s)), (-1 : ℤ)^S.card *
      ∏ i : Fin (2*n+s), ((univ.filter fun j : Fin (2*n+s) =>
        j ∉ S ∧ (n : ℤ) ≤ |(j.val : ℤ) - i.val|).card : ℤ) := by
  split
  · exact congrArg (fun a : ℕ => (a : ℤ)) (fixed_row s n (by assumption))
  · exact entry_ryser s n

theorem first_row (n : ℕ) : entry 1 n = 1 := by
  rw [entry_wordTail 0 n (Nat.zero_le _)]
  simpa using wordTail_0 n

theorem sixth_row (t : ℕ) : entry 6 (5+t) =
    240*6^t + 798768*10^t + 20402016*12^t := by
  rw [entry_wordTail 5 (5+t) (by omega), wordTail_5]

theorem seventh_row (t : ℕ) : entry 7 (6+t) =
    1440*7^t + 24729840*12^t + 2292745824*15^t + 4543299216*16^t := by
  rw [entry_wordTail 6 (6+t) (by omega), wordTail_6]

theorem eighth_row (t : ℕ) : entry 8 (7+t) =
    10080*8^t + 851559840*14^t + 257265024480*18^t + 3262827087648*20^t := by
  rw [entry_wordTail 7 (7+t) (by omega), wordTail_7]

end A183244
