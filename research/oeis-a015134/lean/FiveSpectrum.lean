import FiveDigits
import FivePeriods

namespace A015134
open Function

theorem fiveSpectrum (k : ℕ) (f : ℕ → ℚ) :
    (∑ v : Pair5 (k+1), f (minimalPeriod move5 v)) =
    (∑ v : Pair5 k, f (minimalPeriod move5 v)) +
    (5:ℚ)^(2*k)*(4*f (4*5^k)+20*f (20*5^k)) := by
  classical
  let u := f (4*5^k)
  let w := f (20*5^k)
  let addWeight (lo : ZMod 5 × ZMod 5) : ℚ :=
    if lo = 0 then 0 else if lo.1+3*lo.2=0 then u else w
  have wt (hi : Pair5 k) (lo : ZMod 5 × ZMod 5) :
      f (minimalPeriod move5 (joinPair k lo hi)) =
        (if lo=0 then f (minimalPeriod move5 hi) else 0) + addWeight lo := by
    by_cases hl : lo=0
    · subst lo
      have h := invLength_join_zero k hi
      simp only [invLength,one_div,inv_inj,Nat.cast_inj] at h
      simp [addWeight,h]
    · have hn : lo.1≠0 ∨ lo.2≠0 := by by_contra! eq; exact hl (Prod.ext eq.1 eq.2)
      have h := primitive_period_five k (joinPair k lo hi) (by simpa only [joinPair,low_joinDigit] using hn)
      change minimalPeriod move5 (joinPair k lo hi) = _ at h
      simp only [joinPair,low_joinDigit] at h
      change minimalPeriod move5 (joinPair k lo hi) = _ at h
      rw [h]
      have size : 4*5^(k+1) = 20*5^k := by rw [pow_succ]; ring
      by_cases hs : lo.1+3*lo.2=0 <;> simp [addWeight,hl,hs,u,w,size]
  have row (hi : Pair5 k) : (∑ lo, f (minimalPeriod move5 (joinPair k lo hi))) =
      f (minimalPeriod move5 hi)+(4*u+20*w) := by
    simp_rw [wt hi]
    rw [Finset.sum_add_distrib]
    simp [addWeight,finiteWeights]
  calc
    _ = ∑ d : (ZMod 5 × ZMod 5) × Pair5 k, f (minimalPeriod move5 (joinPair k d.1 d.2)) :=
      ((pairDigits k).symm.sum_comp (fun v => f (minimalPeriod move5 v))).symm
    _ = ∑ hi : Pair5 k, (f (minimalPeriod move5 hi)+(4*u+20*w)) := by
      rw [Fintype.sum_prod_type, Finset.sum_comm]
      exact Finset.sum_congr rfl (fun hi _ => row hi)
    _ = _ := by rw [Finset.sum_add_distrib]; simp [Pair5,ZMod.card,u,w,two_mul,pow_add]; ring

end A015134
