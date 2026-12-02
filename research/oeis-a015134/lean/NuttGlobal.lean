import NuttCore
import Mathlib.Data.Nat.Factorization.Induction

namespace A015134
open Function OMA.S_oeis_a015134

/-- The zero cycle remains fixed under squaring. Every other cycle splits into
at most two cycles. -/
theorem secondCount_add_one_le (n : ℕ) [NeZero n] : secondCount n + 1 ≤ 2*(a n : ℚ) := by
  classical
  let L (z : ZMod n × ZMod n) := minimalPeriod (pairMove n) z
  have h0 : L 0=1 := minimalPeriod_eq_one_iff_isFixedPt.mpr (by simp [IsFixedPt,pairMove])
  calc
    _ = ∑ z : ZMod n × ZMod n, ((Nat.gcd (L z) 2 : ℚ)/(L z) + if z=0 then 1 else 0) := by
      rw [Finset.sum_add_distrib, secondCount_eq]
      simp [L]
    _ ≤ ∑ z : ZMod n × ZMod n, 2*((1:ℚ)/(L z)) := by
      apply Finset.sum_le_sum
      intro z _
      by_cases hz : z=0
      · subst z
        norm_num [h0]
      · simp only [if_neg hz, add_zero, mul_one_div]
        exact div_le_div_of_nonneg_right (by exact_mod_cast Nat.gcd_le_right (L z) (by decide : 0<2))
          (by positivity)
    _ = _ := by rw [FiveCount.a_eq_sum_inverse_period, Finset.mul_sum]

private theorem secondPeriod_pairCRT {m n : ℕ} (h : m.Coprime n) (z : ZMod (m*n) × ZMod (m*n)) :
    minimalPeriod ((pairMove (m*n))^[2]) z =
      Nat.lcm (minimalPeriod ((pairMove m)^[2]) (pairCRT h z).1)
        (minimalPeriod ((pairMove n)^[2]) (pairCRT h z).2) := by
  rw [← minimalPeriod_prodMap, minimalPeriod_eq_minimalPeriod_iff]
  have sem := (pairCRT_semiconj h).iterate_right 2
  rw [Prod.map_iterate] at sem
  intro t
  change _ = z ↔ _ = pairCRT h z
  rw [← (pairCRT h).injective.eq_iff, sem.iterate_right t z]

/-- Product cycles of lengths A and B split into gcd(A,B) cycles. In particular
the cycle count of the square is supermultiplicative on coprime moduli. -/
theorem secondCount_mul_ge {m n : ℕ} [NeZero m] [NeZero n] (h : m.Coprime n) :
    secondCount m * secondCount n ≤ secondCount (m*n) := by
  let lm (v : ZMod m × ZMod m) := minimalPeriod ((pairMove m)^[2]) v
  let ln (w : ZMod n × ZMod n) := minimalPeriod ((pairMove n)^[2]) w
  let weight (vw : (ZMod m × ZMod m) × (ZMod n × ZMod n)) :=
    (1:ℚ)/(Nat.lcm (lm vw.1) (ln vw.2) : ℕ)
  calc
    secondCount m * secondCount n =
        ∑ v : ZMod m × ZMod m, ∑ w : ZMod n × ZMod n, ((1:ℚ)/(lm v))*((1:ℚ)/(ln w)) := by
        unfold secondCount
        rw [Finset.sum_mul]
        simp_rw [Finset.mul_sum]
        rfl
    _ ≤ ∑ v : ZMod m × ZMod m, ∑ w : ZMod n × ZMod n, weight (v,w) := by
      apply Finset.sum_le_sum
      intro v _
      apply Finset.sum_le_sum
      intro w _
      have hp := second_period_pos m v
      have hq := second_period_pos n w
      have hpos : 0 < Nat.lcm (lm v) (ln w) := Nat.lcm_pos hp hq
      rw [div_mul_div_comm, one_mul]
      apply one_div_le_one_div_of_le (by exact_mod_cast hpos)
      exact_mod_cast (Nat.le_of_dvd (Nat.mul_pos hp hq)
        (Nat.lcm_dvd (Nat.dvd_mul_right _ _) (Nat.dvd_mul_left _ _)))
    _ = secondCount (m*n) := by
      unfold secondCount
      simp_rw [secondPeriod_pairCRT h]
      exact (((pairCRT h).sum_comp weight).trans (Fintype.sum_prod_type weight)).symm

/-- Nutt's bound follows from the prime-power lower bound for the square. -/
theorem nutt_of_prime_powers
    (primePower : ∀ (p : ℕ) [Fact p.Prime] (k : ℕ), ((p^k : ℕ) : ℚ) ≤ secondCount (p^k)) :
    Nutt := by
  have all_moduli : ∀ n : ℕ, ∀ [NeZero n], (n:ℚ) ≤ secondCount n := by
    apply Nat.recOnPrimeCoprime
    · intro h
      exact (h.out rfl).elim
    · intro p k hp _
      have : Fact p.Prime := ⟨hp⟩
      exact primePower p k
    · intro m n hm hn h ih₁ ih₂ _
      have : NeZero m := ⟨by omega⟩
      have : NeZero n := ⟨by omega⟩
      rw [Nat.cast_mul]
      exact (mul_le_mul ih₁ ih₂ (by positivity) ((by positivity : (0:ℚ) ≤ (m:ℚ)).trans ih₁)).trans
        (secondCount_mul_ge h)
  intro n hn
  have : NeZero n := ⟨by omega⟩
  have h := all_moduli n
  have hs := secondCount_add_one_le n
  linarith

end A015134

