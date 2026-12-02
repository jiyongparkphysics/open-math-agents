import GoodCount
import FiveSpectrum
import NuttCore

namespace A015134.NuttPrime
open Function
open GoodCount

theorem weight_shell_lower (p k : ℕ) [NeZero p] (w : ℕ → ℚ) (c : ℚ)
    (hbound : ∀ z : Pairs p (k+1), c ≤ w (minimalPeriod GoodCount.move z)) :
    (∑ z : Pairs p k, w (minimalPeriod GoodCount.move z)) + ((p:ℚ)^2-1)*(p:ℚ)^(2*k)*c
    ≤ ∑ z : Pairs p (k+1), w (minimalPeriod GoodCount.move z) := by
  classical
  have row (hi : Pairs p k) :
      w (minimalPeriod GoodCount.move hi) + ((p:ℚ)^2-1)*c ≤
      ∑ lo : ZMod p × ZMod p, w (minimalPeriod GoodCount.move (join p k lo hi)) := by
    calc
      _ = ∑ lo : ZMod p × ZMod p, ((if lo=0 then w (minimalPeriod GoodCount.move hi)-c else 0)+c) := by
        rw [Finset.sum_add_distrib]
        simp [ZMod.card]
        ring
      _ ≤ _ := by
        apply Finset.sum_le_sum
        intro lo _
        by_cases h : lo=0
        · simp [h,period_join_zero]
        · simpa [h] using hbound (join p k lo hi)
  calc
    _ = ∑ hi : Pairs p k, (w (minimalPeriod GoodCount.move hi) + ((p:ℚ)^2-1)*c) := by
      rw [Finset.sum_add_distrib]
      congr 1
      simp [Pairs,ZMod.card,pow_mul]
      ring
    _ ≤ ∑ hi : Pairs p k, ∑ lo : ZMod p × ZMod p, w (minimalPeriod GoodCount.move (join p k lo hi)) :=
      Finset.sum_le_sum (fun hi _ => row hi)
    _ = ∑ d : (ZMod p × ZMod p) × Pairs p k, w (minimalPeriod GoodCount.move (join p k d.1 d.2)) := by
      symm
      rw [Fintype.sum_prod_type, Finset.sum_comm]
    _ = _ := (GoodCount.pairDigits p k).symm.sum_comp (fun z => w (minimalPeriod GoodCount.move z))

theorem secondCount_one : secondCount 1 = 1 := by
  have per (z : ZMod 1 × ZMod 1) : minimalPeriod ((pairMove 1)^[2]) z = 1 :=
    minimalPeriod_eq_one_iff_isFixedPt.mpr (Subsingleton.elim _ _)
  unfold secondCount
  simp_rw [per]
  simp [ZMod.card]

theorem five_step (k : ℕ) :
    secondCount (5^(k+1)) = secondCount (5^k) + 4*(5:ℚ)^k := by
  let w (t:ℕ) := (Nat.gcd t 2 : ℚ)/t
  have hs := fiveSpectrum k w
  have g4 : Nat.gcd (4*5^k) 2 = 2 := Nat.gcd_eq_right (dvd_mul_of_dvd_left (by decide : 2 ∣ 4) _)
  have g20 : Nat.gcd (20*5^k) 2 = 2 := Nat.gcd_eq_right (dvd_mul_of_dvd_left (by decide : 2 ∣ 20) _)
  rw [secondCount_eq,secondCount_eq]
  change (∑ z : Pair5 (k+1), w (minimalPeriod move5 z)) = (∑ z : Pair5 k, w (minimalPeriod move5 z)) + _
  rw [hs]
  congr 1
  simp only [w,g4,g20,Nat.cast_ofNat,Nat.cast_mul,Nat.cast_pow,two_mul k,pow_add]
  field_simp <;> ring
end A015134.NuttPrime

