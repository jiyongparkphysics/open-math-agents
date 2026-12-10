import OMAStatements.S_oeis_a087038

-- The cube counterexample and its cubic factor are from the existing proof.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4c3793869f50e0401bbda3b51e18e00f26cb6e7f/proofs/oeis-a087038.lean
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a087038.main) := by
  intro h
  obtain ⟨x, hx, hp⟩ := h 125 (by decide)
  have divisor := hp.eq_one_or_self_of_dvd
  rcases Nat.even_or_odd x with e | o
  · by_cases t : 3 ∣ x
    · obtain ⟨j, rfl⟩ := t
      rw [pow_mul'] at divisor
      have := Nat.le_self_pow (by decide : 3 ≠ 0) ((3 * j) ^ j)
      have := divisor _ (Odd.nat_add_dvd_pow_add_pow ((3 * j) ^ j) 5 (by decide))
      omega
    · have m : x ^ x % 3 = x ^ (x % 2) % 3 :=
        Nat.pow_totient_mod (by decide) (Nat.prime_three.coprime_iff_not_dvd.2 t).symm
      rw [Nat.even_iff.mp e, pow_zero] at m
      have := divisor 3 (by omega)
      omega
  · have := divisor 2 ((o.pow.add_odd (by decide)).two_dvd)
    omega
