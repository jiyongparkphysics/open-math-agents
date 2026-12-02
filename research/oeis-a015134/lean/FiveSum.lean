import FiveDigits

namespace A015134
open Function

noncomputable def totLength (k : ℕ) : ℚ := ∑ v : Pair5 k, invLength v

theorem totLength_step (k : ℕ) (periods : ∀ z : Pair5 (k+1),
    ((z.1.val : ZMod 5) ≠ 0 ∨ (z.2.val : ZMod 5) ≠ 0) →
    minimalPeriod move5 z = if (z.1.val : ZMod 5)+3*(z.2.val : ZMod 5)=0
      then 4*5^k else 4*5^(k+1)) :
    totLength (k+1) = totLength k + 2*5^k := by
  classical
  let u : ℚ := 1/(4*5^k)
  let w : ℚ := 1/(4*5^(k+1))
  let newWeight (lo : ZMod 5 × ZMod 5) : ℚ :=
    if lo = 0 then 0 else if lo.1+3*lo.2=0 then u else w
  have weight (hi : Pair5 k) (lo : ZMod 5 × ZMod 5) :
      invLength (joinPair k lo hi) = (if lo=0 then invLength hi else 0) + newWeight lo := by
    by_cases hl : lo=0
    · subst lo
      simp [newWeight, invLength_join_zero]
    · have hn : lo.1≠0 ∨ lo.2≠0 := by
        by_contra! eq
        exact hl (Prod.ext eq.1 eq.2)
      have h := periods (joinPair k lo hi) (by simpa only [joinPair,low_joinDigit] using hn)
      simp only [joinPair,low_joinDigit] at h
      change minimalPeriod move5 (joinPair k lo hi) = _ at h
      unfold invLength
      rw [h]
      by_cases hs : lo.1+3*lo.2=0 <;> simp [newWeight,hl,hs,u,w]
  have row (hi : Pair5 k) : (∑ lo, invLength (joinPair k lo hi)) =
      invLength hi + (4*u+20*w) := by
    simp_rw [weight hi]
    rw [Finset.sum_add_distrib]
    simp [newWeight, finiteWeights]
  calc
    totLength (k+1) = ∑ d : (ZMod 5 × ZMod 5) × Pair5 k, invLength (joinPair k d.1 d.2) :=
      ((pairDigits k).symm.sum_comp invLength).symm
    _ = ∑ hi : Pair5 k, (invLength hi + (4*u+20*w)) := by
      rw [Fintype.sum_prod_type, Finset.sum_comm]
      exact Finset.sum_congr rfl (fun hi _ => row hi)
    _ = totLength k + 2*5^k := by
      rw [Finset.sum_add_distrib]
      congr 1
      simp [Pair5, u, w, pow_succ, ZMod.card]
      field_simp
      ring

theorem totLength_zero : totLength 0 = 1 := by
  letI : Subsingleton (Pair5 0) := by
    change Subsingleton (ZMod 1 × ZMod 1)
    infer_instance
  have one (v : Pair5 0) : minimalPeriod move5 v = 1 :=
    Function.minimalPeriod_eq_one_iff_isFixedPt.mpr (Subsingleton.elim _ _)
  simp [totLength, invLength, one, Pair5]

end A015134
