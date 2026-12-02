import ProductPeriods

namespace A015134

open Function

/-- The number of cycles of the square of the Fibonacci move, expressed as the
sum of the inverse period over all residue pairs. -/
noncomputable def secondCount (n : ℕ) [NeZero n] : ℚ :=
  ∑ z : ZMod n × ZMod n, (1:ℚ) / minimalPeriod ((pairMove n)^[2]) z

theorem pairMove_injective (n : ℕ) : Injective (pairMove n) := by
  intro x y e
  have e₂ : x.2 = y.2 := congrArg Prod.fst e
  have e₁ : x.1+x.2 = y.1+y.2 := congrArg Prod.snd e
  exact Prod.ext (add_right_cancel (e₂ ▸ e₁)) e₂

theorem pair_period_pos (n : ℕ) [NeZero n] (z : ZMod n × ZMod n) :
    0 < minimalPeriod (pairMove n) z :=
  minimalPeriod_pos_of_mem_periodicPts ((pairMove_injective n).mem_periodicPts z)

theorem second_period_pos (n : ℕ) [NeZero n] (z : ZMod n × ZMod n) :
    0 < minimalPeriod ((pairMove n)^[2]) z :=
  minimalPeriod_pos_of_mem_periodicPts (((pairMove_injective n).iterate 2).mem_periodicPts z)

theorem inverse_second_period (n : ℕ) (z : ZMod n × ZMod n) :
    (1:ℚ) / minimalPeriod ((pairMove n)^[2]) z =
      (Nat.gcd (minimalPeriod (pairMove n) z) 2 : ℚ) / minimalPeriod (pairMove n) z := by
  rw [minimalPeriod_iterate_eq_div_gcd (by decide : 2 ≠ 0), Nat.cast_div (Nat.gcd_dvd_left _ _)]
  · simp [div_eq_mul_inv, mul_comm]
  · exact_mod_cast (Nat.gcd_pos_of_pos_right (minimalPeriod (pairMove n) z) (by decide : 0<2)).ne'

theorem secondCount_eq (n : ℕ) [NeZero n] : secondCount n =
    ∑ z : ZMod n × ZMod n, (Nat.gcd (minimalPeriod (pairMove n) z) 2 : ℚ) /
      minimalPeriod (pairMove n) z :=
  Finset.sum_congr rfl (fun z _ => inverse_second_period n z)

end A015134

