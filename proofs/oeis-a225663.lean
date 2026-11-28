import OMAStatements.S_oeis_a225663

open OMA.S_oeis_a225663

-- The base-5 digits of 1976724 are 1001223344.
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a225663.main) := by
  intro claim
  have h : hasPreperiod (digits 1976724) 10 := by
    unfold hasPreperiod
    decide
  have ho := claim 1976724 10 h (by decide)
  obtain ⟨k, hk⟩ := ho
  omega
