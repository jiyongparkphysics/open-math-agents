import Family
import LocalMinima

namespace A269361
open OMA.S_oeis_a269361

/-- Infinitely many vertices above the H1 threshold have no smaller neighbor.
For each one there is a two-edge path from the fixed vertex 9. -/
theorem hard_family (k : ℕ) :
    let y := 3 * (2^(13+6*k)-1)
    4096 < y ∧ y % 4 = 1 ∧
      (∀ z : ℕ, 0 < z → z < y → ¬ IsFibbinary (y*z)) ∧
      ∃ h : ℕ, 0 < h ∧ IsFibbinary (9*h) ∧ IsFibbinary (h*y) := by
  dsimp only
  have bound : (2:ℕ)^13 ≤ 2^(13+6*k) :=
    Nat.pow_le_pow_right (by decide) (by omega)
  change 8192 ≤ _ at bound
  have mod4 : (2:ℕ)^(13+6*k) = 8192 * 2^(6*k) := pow_add 2 13 (6*k)
  have positive := Nat.two_pow_pos (6*k)
  obtain ⟨h, hp, h9, hy⟩ := common_mersenne_neighbor 3 (13+6*k) 2
    (by decide) (by omega) (by decide)
  refine ⟨by omega, by rw [mod4]; omega, ?_, h, hp, h9, ?_⟩
  · rw [show 13+6*k = 7+6*(k+1) by omega]
    exact LocalMinima.mersenne_local_minimum (k+1)
  · simpa only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using hy

end A269361
