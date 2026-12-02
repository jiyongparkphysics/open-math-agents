import GoodPeriods
import Mathlib.Tactic

namespace A015134.ScalarZeros

open GoodPeriods

theorem omega_im {R : Type*} [CommRing R] (t : ℕ) :
    ((w : QA R)^t).im = Nat.fib t := by
  cases t with
  | zero => simp only [pow_zero,Nat.fib_zero,Nat.cast_zero]; rfl
  | succ t => rw [w_coords]

private theorem norm_of_scalar {R : Type*} [CommRing R] (q : QA R) (hi : q.im=0) :
    q.norm = q.re^2 := by simp [QuadraticAlgebra.norm_def,hi,pow_two]

private theorem scalar_pow_two {R : Type*} [CommRing R] (q : QA R) (hi : q.im=0) :
    q^2 = algebraMap R (QA R) q.norm := by
  have h : q = algebraMap R (QA R) q.re := QuadraticAlgebra.ext rfl hi
  rw [norm_of_scalar q hi,map_pow]
  exact congrArg (·^2) h

private theorem omega_norm {R : Type*} [CommRing R] : (w : QA R).norm = -1 := by
  simp [w,QuadraticAlgebra.norm_def,QuadraticAlgebra.omega]

theorem omega_four_mul_of_fib {p : ℕ} (k : ℕ) (hk : p ∣ Nat.fib k) :
    (w : QA (ZMod p))^(4*k)=1 := by
  let q := (w : QA (ZMod p))^k
  have hi : q.im=0 := (omega_im k).trans ((ZMod.natCast_eq_zero_iff ..).mpr hk)
  have hn : q.norm^2=1 := by
    dsimp only [q]
    rw [map_pow,omega_norm,← pow_mul,mul_comm,pow_mul]
    norm_num
  rw [show 4*k=k*2*2 by omega,pow_mul,pow_mul]
  change (q^2)^2=1
  rw [scalar_pow_two q hi, ← map_pow,hn,map_one]

theorem omega_half_fib_of_even {p e : ℕ} (hp : p.Prime) (h3 : 2<p)
    (he : Even e) (hpow : (w : QA (ZMod p))^(2*e)=1) : p ∣ Nat.fib e := by
  let : Fact p.Prime := ⟨hp⟩
  let q := (w : QA (ZMod p))^e
  have hq : q*q=1 := by simpa only [q,←pow_two,←pow_mul,mul_comm e 2] using hpow
  have hn : q.norm=1 := by simp only [q,map_pow,omega_norm,he.neg_one_pow]
  have hstar : q=star q := by
    apply (isUnit_of_mul_isUnit_left (x:=q) (y:=q) (show IsUnit (q*q) from hq.symm ▸ isUnit_one)).mul_left_cancel
    rw [hq, ← QuadraticAlgebra.algebraMap_norm_eq_mul_star,hn,map_one]
  have him : q.im = -q.im := congrArg QuadraticAlgebra.im hstar
  have htwo : (2:ZMod p) ≠ 0 := by
    intro hz
    have d := (ZMod.natCast_eq_zero_iff 2 p).mp hz
    exact (not_le.mpr h3) (Nat.le_of_dvd (by decide) d)
  have hi : q.im=0 := (mul_eq_zero.mp (show (2:ZMod p)*q.im=0 by linear_combination him)).resolve_left htwo
  exact (ZMod.natCast_eq_zero_iff ..).mp ((omega_im e).symm.trans hi)

theorem omega_half_not_fib_of_odd {p e : ℕ} (_hp : p.Prime) (h3 : 2<p)
    (he : Odd e) (hpow : (w : QA (ZMod p))^(2*e)=1) : ¬ p ∣ Nat.fib e := by
  intro hd
  let q := (w : QA (ZMod p))^e
  have hq : q^2=1 := by simpa only [q,←pow_mul,mul_comm e 2] using hpow
  have hi : q.im=0 := (omega_im e).trans ((ZMod.natCast_eq_zero_iff ..).mpr hd)
  have hn : q.norm= -1 := by simp only [q,map_pow,omega_norm,he.neg_one_pow]
  rw [scalar_pow_two q hi,hn,map_neg,map_one] at hq
  have hr : -(1:ZMod p)=1 := congrArg QuadraticAlgebra.re hq
  have hz : (2:ZMod p)=0 := by linear_combination -hr
  have d := (ZMod.natCast_eq_zero_iff 2 p).mp hz
  exact (not_le.mpr h3) (Nat.le_of_dvd (by decide) d)

end A015134.ScalarZeros


