import OMAReductions.R_oeis_a005259_R2

namespace OMA.R_oeis_a005259_R2_H3_R1

open Polynomial

/-- A finite test on the cubic seed suffices for the entire tower of degrees. -/
def H1 : Prop :=
  ∀ p : ℕ, p.Prime → Nat.Coprime 400 p →
    (∀ x : ZMod p, 1 + 144*x + 900*x^2 + 400*x^3 ≠ 0) →
    (let S : (ZMod (p^2))[X] := 1 + 144*X + 900*X^2 + 400*X^3
     ¬ S ∣ expand (ZMod (p^2)) p S) →
    ∀ a : ℕ, Irreducible (OMA.S_oeis_a005259.aperyPoly (3 * p ^ (a + 1)))

/-- The remaining non-prime-power degrees. -/
def H2 : Prop :=
  ∀ n : ℕ, 1 < n → (∀ p r : ℕ, p.Prime → n ≠ p ^ (r + 1)) →
    (∀ p : ℕ, p.Prime → Nat.Coprime 400 p →
      (∀ x : ZMod p, 1 + 144*x + 900*x^2 + 400*x^3 ≠ 0) →
      (let S : (ZMod (p^2))[X] := 1 + 144*X + 900*X^2 + 400*X^3
       ¬ S ∣ expand (ZMod (p^2)) p S) →
      ∀ a : ℕ, n ≠ 3 * p ^ (a + 1)) →
    Irreducible (OMA.S_oeis_a005259.aperyPoly n)

theorem main : H1 → H2 → OMA.R_oeis_a005259_R2.H3 := by
  intro family rest n hn hnp
  by_contra h
  apply h
  apply rest n hn hnp
  rintro p hp hc hnroot htest a rfl
  exact h (family p hp hc hnroot htest a)

end OMA.R_oeis_a005259_R2_H3_R1
