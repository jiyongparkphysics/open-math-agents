import GoodPeriods
import GoodCount
import FiveCount

namespace A015134
open Function OMA.S_oeis_a015134

private theorem half_count {p d : ℕ} [NeZero p] (hd : d=2*(p+1))
    (prim : ∀ k, ∀ z : GoodCount.Pairs p (k+1),
      ((z.1.val : ZMod p) ≠ 0 ∨ (z.2.val : ZMod p) ≠ 0) →
      minimalPeriod GoodCount.move z=d*p^k) (k : ℕ) :
    (a (p^k) : ℚ)=((p:ℚ)^k+1)/2 := by
  induction k with
  | zero =>
    have h : a 1 = 1 := by decide
    norm_num [h]
  | succ k ih =>
    rw [FiveCount.a_eq_sum_inverse_period] at ih ⊢
    have hstep := GoodCount.sum_period_step p k (d*p^k)
      (fun t => (1:ℚ)/t) (prim k)
    change (∑ z : GoodCount.Pairs p k, 1/(minimalPeriod GoodCount.move z : ℚ)) = _ at ih
    change (∑ z : GoodCount.Pairs p (k+1), 1/(minimalPeriod GoodCount.move z : ℚ)) = _
    rw [hstep,ih,hd]
    push_cast
    have hp : (0:ℚ)<p := by exact_mod_cast (NeZero.pos p)
    rw [show 2*k=k+k by omega, pow_add, pow_succ]
    field_simp
    ring

theorem pure_thirteen (k : ℕ) : (a (13^k) : ℚ)=((13:ℚ)^k+1)/2 :=
  half_count (d:=28) (by decide) GoodPeriods.primitive_period_thirteen k

theorem pure_seventeen (k : ℕ) : (a (17^k) : ℚ)=((17:ℚ)^k+1)/2 :=
  half_count (d:=36) (by decide) GoodPeriods.primitive_period_seventeen k

theorem pure_twentyThree (k : ℕ) : (a (23^k) : ℚ)=((23:ℚ)^k+1)/2 :=
  half_count (d:=48) (by decide) GoodPeriods.primitive_period_twentyThree k

end A015134
