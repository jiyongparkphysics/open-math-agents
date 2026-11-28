import OMAStatements.S_oeis_a172507

open OMA.S_oeis_a172507

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a172507.main) := by
  rintro ⟨n, _, h⟩
  apply h
  have hs : scale n ≠ 0 := pow_ne_zero _ (by decide : (10 : ℕ) ≠ 0)
  simp [repeatedDecimal, clearingFactor, Rat.den_mkRat, hs, Nat.gcd_comm]
