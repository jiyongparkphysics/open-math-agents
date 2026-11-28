import Mathlib

/-!
# OEIS A292035 (Salem-number divisibility sequence, parameter 7)

Colin Barker conjectured its ordinary generating function and a fourth-order
recurrence on 2017-12-17. The OEIS offset is one. The coefficient at zero of
the ordinary generating function is accordingly zero.

Source: https://oeis.org/A292035
-/

namespace OMA.S_oeis_a292035

noncomputable def alpha : ℝ :=
  (7 + Real.sqrt 29 + Real.sqrt 2 * Real.sqrt (31 + 7 * Real.sqrt 29)) / 4

noncomputable def a (n : ℕ) : ℤ := round (alpha ^ n / Real.sqrt 29)

noncomputable def ordinary : PowerSeries ℤ :=
  PowerSeries.mk (fun n => if n = 0 then 0 else a n)

open PowerSeries in
theorem main :
    ordinary * (1 - 7*X + 7*X^2 - 7*X^3 + X^4) = X*(1-X)*(1+X) ∧
    ∀ n : ℕ, 4 < n → a n = 7*a (n-1) - 7*a (n-2) + 7*a (n-3) - a (n-4) := by
  sorry

end OMA.S_oeis_a292035
