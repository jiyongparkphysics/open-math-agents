import OMAStatements.S_oeis_a225662

open OMA.S_oeis_a225662

-- The base-4 digits of 16815 are 10012233.
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a225662.main) := by
  intro claim
  have h : hasPreperiod (digits 16815) 8 := by
    unfold hasPreperiod
    decide
  have ho := claim 16815 8 h (by decide)
  obtain ⟨k, hk⟩ := ho
  omega
