import NumericalSmooth
import SmoothMersenne
import SmoothOffset

namespace A269361Descent

/-- An exact residual problem. Only odd primes above the certified range and
outside the two explicit forms need to be connected. -/
theorem h1_iff_remaining_primes : OMA.R_oeis_a269361_R1.H1 ↔
    ∀ p : ℕ, p.Prime → Odd p → 8191 < p →
      (∀ k : ℕ, p ≠ 2^k-1) → (∀ k : ℕ, 4 ≤ k → p ≠ 2^k-3) →
      Path 1 (classOne p) := by
  constructor
  · intro h p prime odd _ _ _
    obtain ⟨h1,h3⟩ := h1_iff_prime_connectivity.mp h
    have parity := Nat.odd_iff.mp odd
    by_cases cls : p % 4 = 1
    · simpa only [classOne, if_pos cls] using h1 p prime cls
    · simpa only [classOne, if_neg cls] using h3 p prime (by omega)
  · intro rem
    apply h1_iff_connected_without_smooth.mpr
    intro p hp odd unavailable
    have hmin := hp.two_le
    have parity := Nat.odd_iff.mp odd
    have big : 8191 < p := by
      by_contra! small
      exact unavailable (smooth_neighbors_8191 (by omega) small odd)
    apply rem p hp odd big
    · rintro k rfl
      exact unavailable (mersenne_prime_smooth hp)
    · rintro k hk rfl
      exact unavailable (smoothNeighbor_offset_three k hk)

end A269361Descent
