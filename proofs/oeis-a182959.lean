import OMAStatements.S_oeis_a182959

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/d0295e8a4d6cc2f87080fdfd3674ff43403fc390/proofs/oeis-a182959.lean (via LTS Wiki)

open OMA.S_oeis_a182959

private lemma ratio (m : ℕ) :
    ((m + 1).centralBinom : ℚ) = 2 * (2 * (m : ℚ) + 1) * m.centralBinom / (m + 1) := by
  apply (eq_div_iff (by positivity)).2
  rw [mul_comm]
  exact_mod_cast Nat.succ_mul_centralBinom_succ m

theorem OMA.a182959_from_four : ∀ n ≥ (4 : ℕ), let x : ℚ := n
    (x + 1) * a n + (-7 * x + 3) * a (n - 1) + 4 * (-2 * x + 5) * a (n - 2) = 0 := by
  rintro (_ | _ | _ | _ | k) h <;> try omega
  simp [a]
  rw [ratio (k + 1 + 1), ratio (k + 1)]
  push_cast
  field_simp (disch := positivity)
  ring

theorem OMA.solution : type_of% @OMA.S_oeis_a182959.main := ⟨4, OMA.a182959_from_four⟩
