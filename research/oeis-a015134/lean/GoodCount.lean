import Mathlib.Data.ZMod.Basic
import Mathlib.Dynamics.PeriodicPts.Defs
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Tactic

namespace A015134
namespace GoodCount
open Function

abbrev Pairs (p k : ℕ) := ZMod (p^k) × ZMod (p^k)
abbrev move {R : Type*} [Add R] (v : R × R) : R × R := (v.2,v.1+v.2)

def digit (p k : ℕ) (lo : ZMod p) (hi : ZMod (p^k)) : ZMod (p^(k+1)) :=
  ((p*hi.val+lo.val : ℕ) : ZMod (p^(k+1)))

private theorem val_digit (p k : ℕ) [NeZero p] (lo : ZMod p) (hi : ZMod (p^k)) :
    (digit p k lo hi).val = p*hi.val+lo.val := by
  apply ZMod.val_natCast_of_lt
  calc
    _ < p*hi.val+p := Nat.add_lt_add_left lo.val_lt _
    _ = p*(hi.val+1) := (Nat.mul_succ _ _).symm
    _ ≤ p*p^k := Nat.mul_le_mul_left _ hi.val_lt
    _ = p^(k+1) := (pow_succ' _ _).symm

theorem low_digit (p k : ℕ) [NeZero p] (lo : ZMod p) (hi : ZMod (p^k)) :
    ((digit p k lo hi).val : ZMod p) = lo := by
  rw [val_digit]
  simp

def digits (p k : ℕ) [NeZero p] : ZMod (p^(k+1)) ≃ ZMod p × ZMod (p^k) where
  toFun z := (z.val, (z.val / p : ℕ))
  invFun v := digit p k v.1 v.2
  left_inv z := by
    apply ZMod.val_injective
    rw [val_digit, ZMod.val_natCast_of_lt, ZMod.val_natCast]
    · exact (Nat.div_add_mod _ _)
    · exact (Nat.div_lt_iff_lt_mul (Nat.pos_of_ne_zero (NeZero.ne p))).mpr
        ((pow_succ p k) ▸ z.val_lt)
  right_inv v := by
    apply Prod.ext
    · exact low_digit _ _ _ _
    · change (((digit p k v.1 v.2).val / p : ℕ) : ZMod (p^k)) = v.2
      rw [val_digit, Nat.mul_add_div (Nat.pos_of_ne_zero (NeZero.ne p)),
        Nat.div_eq_of_lt v.1.val_lt, Nat.add_zero, ZMod.natCast_zmod_val]

def join (p k : ℕ) (lo : ZMod p × ZMod p) (hi : Pairs p k) : Pairs p (k+1) :=
  (digit p k lo.1 hi.1,digit p k lo.2 hi.2)

def pairDigits (p k : ℕ) [NeZero p] : Pairs p (k+1) ≃ (ZMod p × ZMod p) × Pairs p k :=
  ((digits p k).prodCongr (digits p k)).trans (Equiv.prodProdProdComm _ _ _ _)

private theorem digit_zero_add (p k : ℕ) [NeZero p] (x y : ZMod (p^k)) :
    digit p k 0 (x+y) = digit p k 0 x + digit p k 0 y := by
  apply ZMod.val_injective
  rw [val_digit,ZMod.val_add,ZMod.val_add,val_digit,val_digit,pow_succ']
  simp only [ZMod.val_zero, Nat.add_zero]
  rw [← Nat.mul_add, Nat.mul_mod_mul_left]

theorem period_join_zero (p k : ℕ) [NeZero p] (v : Pairs p k) :
    minimalPeriod move (join p k 0 v) = minimalPeriod move v := by
  have inj : Injective (join p k 0) := fun x y h =>
    (Prod.mk.inj ((pairDigits p k).symm.injective
      (show (pairDigits p k).symm (0,x) = (pairDigits p k).symm (0,y) from h))).2
  have sc : Semiconj (join p k 0) move move :=
    fun x => Prod.ext rfl (digit_zero_add p k x.1 x.2)
  apply minimalPeriod_eq_minimalPeriod_iff.mpr
  intro n
  change move^[n] (join p k 0 v) = join p k 0 v ↔ move^[n] v = v
  rw [← sc.iterate_right n v, inj.eq_iff]

theorem sum_period_step (p k L : ℕ) [NeZero p] (w : ℕ → ℚ)
    (prim : ∀ z : Pairs p (k+1), ((z.1.val : ZMod p) ≠ 0 ∨ (z.2.val : ZMod p) ≠ 0) →
      minimalPeriod move z = L) :
    (∑ z : Pairs p (k+1), w (minimalPeriod move z)) =
    (∑ z : Pairs p k, w (minimalPeriod move z)) + ((p:ℚ)^2-1)*(p:ℚ)^(2*k)*w L := by
  classical
  have row (hi : Pairs p k) :
      (∑ lo : ZMod p × ZMod p, w (minimalPeriod move (join p k lo hi))) =
      w (minimalPeriod move hi) + ((p:ℚ)^2-1)*w L := by
    have value (lo : ZMod p × ZMod p) :
        w (minimalPeriod move (join p k lo hi)) =
        (if lo=0 then w (minimalPeriod move hi) - w L else 0) + w L := by
      by_cases h : lo=0
      · simp [h,period_join_zero]
      · have hn : lo.1≠0 ∨ lo.2≠0 := by
          by_contra! eq
          exact h (Prod.ext eq.1 eq.2)
        rw [prim _ (by simpa only [join, low_digit] using hn)]
        simp [h]
    simp_rw [value]
    rw [Finset.sum_add_distrib]
    simp [ZMod.card]
    ring
  calc
    _ = ∑ d : (ZMod p × ZMod p) × Pairs p k, w (minimalPeriod move (join p k d.1 d.2)) :=
      ((pairDigits p k).symm.sum_comp (fun z => w (minimalPeriod move z))).symm
    _ = ∑ hi : Pairs p k, (w (minimalPeriod move hi) + ((p:ℚ)^2-1)*w L) := by
      rw [Fintype.sum_prod_type, Finset.sum_comm]
      exact Finset.sum_congr rfl (fun hi _ => row hi)
    _ = _ := by
      rw [Finset.sum_add_distrib]
      congr 1
      simp [Pairs,ZMod.card,pow_mul]
      ring

end GoodCount
end A015134
