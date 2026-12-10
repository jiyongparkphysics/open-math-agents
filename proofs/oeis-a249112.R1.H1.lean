import OMAReductions.R_oeis_a249112_R1

-- The original finite verification is due to @josusanmartin.
-- Searching triangular indices through 22 and 55 suffices for all 200 inputs.
theorem OMA.solution : OMA.R_oeis_a249112_R1.H1 := by
  have checked : ∀ n : Fin 201, 0 < n.val → ∃ i : Fin 22,
      (n.val + (i.val + 1) * (i.val + 2) / 2).Prime ∧ ∃ j : Fin 56,
      i.val + 1 < j.val ∧ (n.val + j.val * (j.val + 1) / 2).Prime := by decide +kernel
  intro n hn hpos
  obtain ⟨i, hi, j, hij, hj⟩ := checked ⟨n, by omega⟩ hpos
  exact ⟨i.val + 1, j.val, Nat.succ_pos _, hij, hi, hj⟩
