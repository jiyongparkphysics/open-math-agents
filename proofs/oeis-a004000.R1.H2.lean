import OMAReductions.R_oeis_a004000_R1

/-!
# A bounded RATS trajectory repeats

The finite interval containing the orbit gives two equal values at ordered indices.
-/

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/1e2f374e81efaeaf1333d1f4bf627ff3f37977ff/proofs/oeis-a004000.R1.H2.lean (via LTS Wiki)
theorem OMA.iter_bounded_periodic (f : ℕ → ℕ) (m : ℕ) (hB : ∃ B : ℕ, ∀ i : ℕ, f^[i] m ≤ B) :
    ∃ i p : ℕ, 0 < p ∧ f^[i + p] m = f^[i] m := by
  obtain ⟨B, hB⟩ := hB
  obtain ⟨i, j, hij, heq⟩ := (Set.finite_Iic B).exists_lt_map_eq_of_forall_mem
    (f := fun i : ℕ ↦ f^[i] m) hB
  exact ⟨i, j - i, Nat.sub_pos_of_lt hij, by simpa only [Nat.add_sub_cancel' hij.le] using heq.symm⟩

theorem OMA.solution : OMA.R_oeis_a004000_R1.H2 := by
  intro m _ hB
  exact OMA.iter_bounded_periodic _ m hB
