import OMAStatements.S_oeis_a396804

/-!
Danial Asaria observed that the fifth term, 41005, is 1 modulo 3.
Source: https://oeis.org/A396804 . This shortens the existing Lean disproof.
-/
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a396804.main) := by
  intro h
  obtain ⟨m, e, r⟩ := h 5 (by omega)
  have t : 41005 = (m : ℚ) := Eq.trans (by decide +kernel) e
  norm_cast at t
  omega
