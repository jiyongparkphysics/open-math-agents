import Mathlib.Data.ZMod.Basic
import Mathlib.Dynamics.PeriodicPts.Defs
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

namespace A015134
open Function

abbrev Pair5 (k : ℕ) := ZMod (5^k) × ZMod (5^k)
def move5 {k : ℕ} (v : Pair5 k) : Pair5 k := (v.2, v.1+v.2)
noncomputable def invLength {k : ℕ} (v : Pair5 k) : ℚ := 1 / (minimalPeriod move5 v : ℚ)

def joinDigit (k : ℕ) (lo : ZMod 5) (hi : ZMod (5^k)) : ZMod (5^(k+1)) :=
  ((5*hi.val+lo.val : ℕ) : ZMod (5^(k+1)))

theorem val_joinDigit (k : ℕ) (lo : ZMod 5) (hi : ZMod (5^k)) :
    (joinDigit k lo hi).val = 5*hi.val+lo.val := by
  apply ZMod.val_natCast_of_lt
  have := hi.val_lt
  have := lo.val_lt
  rw [pow_succ]
  omega

theorem low_joinDigit (k : ℕ) (lo : ZMod 5) (hi : ZMod (5^k)) :
    ((joinDigit k lo hi).val : ZMod 5) = lo := by
  rw [val_joinDigit]
  simp [show (5 : ZMod 5) = 0 by decide]

def digitEquiv (k : ℕ) : ZMod (5^(k+1)) ≃ ZMod 5 × ZMod (5^k) where
  toFun z := (z.val, (z.val / 5 : ℕ))
  invFun v := joinDigit k v.1 v.2
  left_inv z := by
    apply ZMod.val_injective
    rw [val_joinDigit, ZMod.val_natCast_of_lt, ZMod.val_natCast]
    · omega
    · have h : z.val < 5^k*5 := lt_of_lt_of_eq z.val_lt (pow_succ 5 k)
      omega
  right_inv v := by
    apply Prod.ext
    · exact low_joinDigit _ _ _
    · change (((joinDigit k v.1 v.2).val / 5 : ℕ) : ZMod (5^k)) = v.2
      rw [val_joinDigit]
      have := v.1.val_lt
      rw [show (5*v.2.val+v.1.val)/5 = v.2.val by omega]
      exact ZMod.natCast_zmod_val _

def joinPair (k : ℕ) (lo : ZMod 5 × ZMod 5) (hi : Pair5 k) : Pair5 (k+1) :=
  (joinDigit k lo.1 hi.1, joinDigit k lo.2 hi.2)

def pairDigits (k : ℕ) : Pair5 (k+1) ≃ (ZMod 5 × ZMod 5) × Pair5 k :=
  ((digitEquiv k).prodCongr (digitEquiv k)).trans (Equiv.prodProdProdComm _ _ _ _)

theorem join_zero_add (k : ℕ) (x y : ZMod (5^k)) :
    joinDigit k 0 (x+y) = joinDigit k 0 x + joinDigit k 0 y := by
  apply ZMod.val_injective
  rw [val_joinDigit, ZMod.val_add, ZMod.val_add, val_joinDigit, val_joinDigit, pow_succ]
  simp only [ZMod.val_zero, add_zero]
  rw [← Nat.mul_add, Nat.mul_comm (5^k) 5, Nat.mul_mod_mul_left]

theorem invLength_join_zero (k : ℕ) (v : Pair5 k) :
    invLength (joinPair k 0 v) = invLength v := by
  have inj : Injective (joinPair k 0) := by
    intro x y h
    exact (Prod.mk.inj ((pairDigits k).symm.injective
      (show (pairDigits k).symm (0,x) = (pairDigits k).symm (0,y) from h))).2
  have sc : Semiconj (joinPair k 0) move5 move5 :=
    fun x => Prod.ext rfl (join_zero_add k x.1 x.2)
  have hp : minimalPeriod move5 (joinPair k 0 v) = minimalPeriod move5 v := by
    apply minimalPeriod_eq_minimalPeriod_iff.mpr
    intro n
    change move5^[n] (joinPair k 0 v) = joinPair k 0 v ↔ move5^[n] v = v
    rw [← sc.iterate_right n v, inj.eq_iff]
  simp [invLength, hp]

/-- The contribution of the 24 nonzero low-digit pairs to the orbit count. -/
theorem finiteWeights (u w : ℚ) :
    (∑ v : ZMod 5 × ZMod 5, if v = 0 then 0 else
       if v.1+3*v.2 = 0 then u else w) = 4*u+20*w := by
  classical
  let s : Finset (ZMod 5 × ZMod 5) := Finset.univ.filter (fun v => v ≠ 0 ∧ v.1+3*v.2=0)
  let t : Finset (ZMod 5 × ZMod 5) := Finset.univ.filter (fun v => v ≠ 0 ∧ v.1+3*v.2≠0)
  have p (v : ZMod 5 × ZMod 5) :
      (if v = 0 then 0 else if v.1+3*v.2=0 then u else w) =
      (if v ≠ 0 ∧ v.1+3*v.2=0 then u else 0) + (if v ≠ 0 ∧ v.1+3*v.2≠0 then w else 0) := by
    by_cases h : v=0 <;> by_cases g : v.1+3*v.2=0 <;> simp [h,g]
  simp_rw [p]
  rw [Finset.sum_add_distrib, ← Finset.sum_filter, ← Finset.sum_filter]
  change (∑ _ ∈ s, u) + (∑ _ ∈ t, w) = _
  have hs : s.card = 4 := by decide +kernel
  have ht : t.card = 20 := by decide +kernel
  simp [hs, ht]

end A015134
