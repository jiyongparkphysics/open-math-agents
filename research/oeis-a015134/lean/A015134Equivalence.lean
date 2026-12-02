import H2Conditional
import Bartell23
import NuttProof

namespace A015134
open OMA.S_oeis_a015134

/-- The unramified first-lift condition is the same with or without the prime
two, whose periods at moduli two and four are three and six. -/
theorem nonexceptional_iff_all_primes :
    H2.NoExceptional ↔ ∀ p : ℕ, p.Prime → p≠5 → pisano (p^2) ≠ pisano p := by
  constructor
  · intro h p hp h5
    by_cases ht : p=2
    · subst p
      change pisano 4 ≠ pisano 2
      rw [H2.pisano_four,H2.pisano_two]
      decide
    · exact h p hp (by have := hp.two_le; omega) h5
  · exact fun h p hp _ h5 => h p hp h5

/-- The entire original A015134 statement is equivalent to strict first
Pisano lifting at every prime other than five. -/
theorem original_iff_nonexceptional :
    (type_of% @OMA.S_oeis_a015134.main) ↔
    ∀ p : ℕ, p.Prime → p≠5 → pisano (p^2) ≠ pisano p := by
  rw [← nonexceptional_iff_all_primes]
  exact ⟨fun h => H2.bartell2024_iff.mp h.2.1,
    fun h => ⟨bartell2023_all,H2.bartell2024_iff.mpr h,nutt⟩⟩

end A015134
