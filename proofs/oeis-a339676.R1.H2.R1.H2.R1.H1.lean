import OMAReductions.R_oeis_a339676_R1_H2_R1_H2_R1

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_oeis_a339676_R1_H2_R1_H2_R1.H1 := by
  have table : ∀ i : Fin 15, ∀ j : Fin 10,
      let digits := Nat.digits 10 ((i.val + 26) ^ (j.val + 11))
      digits.reverse ≠ digits := by decide +kernel
  intro n k hn₁ hn₂ hk₁ hk₂
  let i : Fin 15 := ⟨n - 26, by omega⟩
  let j : Fin 10 := ⟨k - 11, by omega⟩
  have hn : i.val + 26 = n := by dsimp [i]; omega
  have hk : j.val + 11 = k := by dsimp [j]; omega
  have h := table i j
  rw [hn, hk] at h
  exact h
