import NuttShell
import NuttOrder

namespace A015134
open Function

/-- For every prime power the square of the Fibonacci move has at least as
many cycles as the modulus. -/
theorem b_power_ge (p : ℕ) [Fact p.Prime] (k : ℕ) :
    ((p^k : ℕ) : ℚ) ≤ secondCount (p^k) := by
  have hp : p.Prime := Fact.out
  induction k with
  | zero => simp [NuttPrime.secondCount_one]
  | succ k ih =>
    by_cases hf : p=5
    · subst p
      rw [NuttPrime.five_step]
      push_cast at ih ⊢
      rw [pow_succ]
      linarith
    · let L := (p+1)*p^k
      let w (t : ℕ) := (Nat.gcd t 2 : ℚ)/t
      have hw (z : GoodCount.Pairs p (k+1)) : (1:ℚ)/L ≤ w (minimalPeriod GoodCount.move z) := by
        change _ ≤ (Nat.gcd (minimalPeriod (pairMove _) z) 2 : ℚ) / minimalPeriod (pairMove _) z
        rw [← inverse_second_period]
        exact one_div_le_one_div_of_le (by exact_mod_cast second_period_pos _ z)
          (by exact_mod_cast NuttPrime.squared_period_bound hp hf k z)
      have hs := NuttPrime.weight_shell_lower p k w (1 / (L:ℚ)) hw
      change (∑ z : GoodCount.Pairs p k, (Nat.gcd (minimalPeriod (pairMove _) z) 2 : ℚ) /
          minimalPeriod (pairMove _) z) + _ ≤ ∑ z : GoodCount.Pairs p (k+1),
          (Nat.gcd (minimalPeriod (pairMove _) z) 2 : ℚ) / minimalPeriod (pairMove _) z at hs
      rw [← secondCount_eq,← secondCount_eq] at hs
      have hpos : (0:ℚ) < p := by exact_mod_cast hp.pos
      have hcalc : ((p:ℚ)^2-1)*(p:ℚ)^(2*k)*(1/(L:ℚ)) = ((p:ℚ)-1)*(p:ℚ)^k := by
        dsimp only [L]
        push_cast
        rw [two_mul k,pow_add]
        field_simp
        <;> ring
      rw [hcalc] at hs
      push_cast at ih ⊢
      rw [pow_succ]
      linarith

end A015134
