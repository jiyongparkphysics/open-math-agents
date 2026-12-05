import OMAReductions.R_oeis_a005259_R2

namespace OMA.R_oeis_a005259_R2_H3_R1

/-- Irreducibility in degrees three times a positive power of 37. -/
def H1 : Prop :=
  ∀ a : ℕ, Irreducible (OMA.S_oeis_a005259.aperyPoly (3 * 37 ^ (a + 1)))

/-- The non-prime-power degrees outside this family. -/
def H2 : Prop :=
  ∀ n : ℕ, 1 < n → (∀ p r : ℕ, p.Prime → n ≠ p ^ (r + 1)) →
    (∀ a : ℕ, n ≠ 3 * 37 ^ (a + 1)) → Irreducible (OMA.S_oeis_a005259.aperyPoly n)

theorem main : H1 → H2 → OMA.R_oeis_a005259_R2.H3 := by
  intro family rest n hn hcomposite
  by_cases h : ∃ a : ℕ, n = 3 * 37 ^ (a + 1)
  · obtain ⟨a, rfl⟩ := h
    exact family a
  · exact rest n hn hcomposite (fun a ha => h ⟨a, ha⟩)

end OMA.R_oeis_a005259_R2_H3_R1
