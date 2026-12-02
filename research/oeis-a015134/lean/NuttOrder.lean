import ProductPeriods
import GoodPeriods
import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic

namespace A015134.NuttPrime
open Function
open scoped QuadraticAlgebra
open GoodPeriods

private theorem encode_inj {R : Type*} [CommRing R] : Injective (encode (R := R)) :=
  fun _ _ h => Prod.ext (congrArg QuadraticAlgebra.re h) (congrArg QuadraticAlgebra.im h)
private def reduceQA (R : Type*) [CommRing R] : QA ℤ →+* QA R where
  toFun z := ⟨z.re,z.im⟩
  map_one' := by
    exact QuadraticAlgebra.ext (show ((1:ℤ):R)=1 by simp) (show ((0:ℤ):R)=0 by simp)
  map_zero' := by ext <;> simp
  map_add' x y := by ext <;> simp
  map_mul' x y := by ext <;> simp [QuadraticAlgebra.re_mul,QuadraticAlgebra.im_mul]

private theorem taylor2 {R : Type*} [CommRing R] (x : R) (n : ℕ) :
    ∃ b : R, (1+x)^n = 1+n*x+x^2*b := by
  induction n with
  | zero => exact ⟨0, by simp⟩
  | succ n ih =>
    obtain ⟨b,hb⟩ := ih
    exact ⟨b+n+b*x, by rw [pow_succ,hb,Nat.cast_succ]; ring⟩


private theorem order_mod_prime {p : ℕ} (hp : Nat.Prime p) (h5 : p ≠ 5) :
    ∃ l : ℕ, 0 < l ∧ l ≤ p+1 ∧ (w : QA (ZMod p))^(2*l) = 1 := by
  let : Fact p.Prime := ⟨hp⟩
  by_cases h2 : p=2
  · subst p
    exact ⟨3,by decide,by decide,by decide⟩
  let R := QA (ZMod p)
  let : CharP R p := charP_of_injective_algebraMap
    (QuadraticAlgebra.algebraMap_injective (a:=1) (b:=1) (R:=ZMod p)) p
  let u : R := w
  let B : R := 2*u-1
  let σ := frobenius R p
  have hu : u*u=1+u := by simp [u,R,w,QuadraticAlgebra.omega_mul_omega_eq_algebraMap]
  have hB : B^2=5 := by dsimp [B]; linear_combination 4*hu
  have uunit : IsUnit u := ⟨⟨u,u-1,by linear_combination hu, by linear_combination hu⟩,rfl⟩
  have twoUnit : IsUnit (2:R) := by
    have ht : (2:ZMod p) ≠ 0 := by
      change ((2:ℕ):ZMod p) ≠ 0
      rw [Ne,ZMod.natCast_eq_zero_iff]
      exact fun h => h2 ((Nat.dvd_prime (by decide : Nat.Prime 2)).mp h |>.resolve_left hp.ne_one)
    simpa only [map_ofNat] using (isUnit_iff_ne_zero.mpr ht).map (algebraMap (ZMod p) R)
  have hfive : (5:ZMod p) ≠ 0 := by
    change ((5:ℕ):ZMod p) ≠ 0
    rw [Ne,ZMod.natCast_eq_zero_iff]
    exact fun h => h5 ((Nat.dvd_prime (by decide : Nat.Prime 5)).mp h |>.resolve_left hp.ne_one)
  obtain ⟨k,hk⟩ := hp.odd_of_ne_two h2
  have hs : ((5:ZMod p)^k)^2 = 1 := by
    rw [← pow_mul,show k*2=p-1 by omega]
    exact ZMod.pow_card_sub_one_eq_one hfive
  have hfb : σ B = B * (5:R)^k := by
    change B^p = _
    calc B^p = B^(2*k+1) := congrArg (B^·) hk
         _ = _ := by rw [pow_succ,pow_mul,hB,mul_comm]
  have hwF : 2 * σ u - 1 = σ B := by simp only [B,map_sub,map_mul,map_ofNat,map_one]
  rcases sq_eq_one_iff.mp hs with hs | hs
  · have hsq : (5:R)^k=1 := by simpa only [map_pow,map_ofNat,map_neg,map_one] using congrArg (algebraMap (ZMod p) R) hs
    have hsU : σ u=u := twoUnit.mul_left_cancel (by rw [hsq,mul_one] at hfb; dsimp [B] at hfb; linear_combination hwF+hfb)
    have hpow : u^(p-1)=1 := by
      apply uunit.mul_right_cancel
      rw [one_mul,← pow_succ,show p-1+1=p by omega]
      exact hsU
    refine ⟨p-1,by have := hp.two_le; omega, by omega, ?_⟩
    change u^(2*(p-1))=1
    rw [mul_comm,pow_mul,hpow,one_pow]
  · have hsq : (5:R)^k= -1 := by simpa only [map_pow,map_ofNat,map_neg,map_one] using congrArg (algebraMap (ZMod p) R) hs
    have hsU : σ u=1-u := twoUnit.mul_left_cancel (by rw [hsq,mul_neg_one] at hfb; dsimp [B] at hfb; linear_combination hwF+hfb)
    have hpow : u^(p+1)= -1 := by
      rw [pow_succ, show u^p=1-u from hsU]
      linear_combination -hu
    refine ⟨p+1,by omega,le_rfl,?_⟩
    change u^(2*(p+1))=1
    rw [mul_comm,pow_mul,hpow]; norm_num

private theorem lift_base {p t : ℕ} (h : (w : QA (ZMod p))^t=1) :
    ∃ u : QA ℤ, (w : QA ℤ)^t=1+p*u := by
  let z := (w : QA ℤ)^t-1
  have hz : reduceQA (ZMod p) z=0 := by
    simp only [z,map_sub,map_pow,map_one]
    rw [show reduceQA (ZMod p) (w : QA ℤ) = w by ext <;> simp [reduceQA,w], h, sub_self]
  have hr : (z.re : ZMod p)=0 := congrArg QuadraticAlgebra.re hz
  have hi : (z.im : ZMod p)=0 := congrArg QuadraticAlgebra.im hz
  obtain ⟨x,hx⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp hr
  obtain ⟨y,hy⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp hi
  refine ⟨⟨x,y⟩,?_⟩
  have he : z=(p : QA ℤ)*⟨x,y⟩ := by
    ext <;> simp [hx,hy]
  dsimp only [z] at he
  linear_combination he

private theorem lift_power {p t : ℕ} (h : (w : QA (ZMod p))^t=1) (k : ℕ) :
    (w : QA (ZMod (p^(k+1))))^(t*p^k)=1 := by
  have cert (i : ℕ) : ∃ u : QA ℤ, (w : QA ℤ)^(t*p^i)=1+(p : QA ℤ)^(i+1)*u := by
    induction i with
    | zero => simpa using lift_base h
    | succ i ih =>
      obtain ⟨u,hu⟩ := ih
      obtain ⟨v,hv⟩ := taylor2 ((p : QA ℤ)^(i+1)*u) p
      refine ⟨u+(p : QA ℤ)^i*u^2*v,?_⟩
      rw [show t*p^(i+1)=t*p^i*p by rw [pow_succ]; ring, pow_mul,hu,hv]
      simp only [pow_succ]
      ring
  obtain ⟨u,hu⟩ := cert k
  let R := ZMod (p^(k+1))
  have hp0 : (p : QA R)^(k+1)=0 := by
    have hb : (p : R)^(k+1)=0 := by exact_mod_cast (ZMod.natCast_self (p^(k+1)))
    calc (p : QA R)^(k+1) = (algebraMap R (QA R)) ((p:R)^(k+1)) := by
           rw [map_pow]
           exact congrArg (·^(k+1)) (map_natCast (algebraMap R (QA R)) p).symm
         _ = 0 := by rw [hb,map_zero]
  have hh := congrArg (reduceQA R) hu
  simpa only [map_pow,map_one,map_natCast,map_add,map_mul,
    show reduceQA R (w : QA ℤ)=w by ext <;> simp [reduceQA,w], hp0, zero_mul,add_zero] using hh

theorem squared_period_bound {p : ℕ} (hp : Nat.Prime p) (h5 : p≠5) (k : ℕ)
    (z : ZMod (p^(k+1)) × ZMod (p^(k+1))) :
    minimalPeriod ((pairMove _)^[2]) z ≤ (p+1)*p^k := by
  obtain ⟨l,hl,hle,hh⟩ := order_mod_prime hp h5
  have hreturn : IsPeriodicPt ((pairMove _)^[2]) (l*p^k) z := by
    change ((move^[2])^[l*p^k]) z=z
    rw [← iterate_mul,← encode_inj.eq_iff, encode_iterate, ← Nat.mul_assoc,
      lift_power hh k, one_mul]
  exact (hreturn.minimalPeriod_le (Nat.mul_pos hl (pow_pos hp.pos _))).trans
    (Nat.mul_le_mul_right _ hle)

end A015134.NuttPrime


