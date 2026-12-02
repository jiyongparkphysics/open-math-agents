import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.Dynamics.PeriodicPts.Lemmas
import Mathlib.RingTheory.Nilpotent.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum.NatFib
import Mathlib.Data.Nat.Choose.Dvd

namespace A015134.GoodPeriods
open Function

abbrev QA (R : Type*) [CommRing R] := QuadraticAlgebra R (1 : R) 1
abbrev w {R : Type*} [CommRing R] : QA R := QuadraticAlgebra.omega

theorem w_coords {R : Type*} [CommRing R] (m : ℕ) : (w : QA R)^(m+1) =
    ⟨Nat.fib m, Nat.fib (m+1)⟩ := by
  induction m with
  | zero => simp [w,QuadraticAlgebra.omega]
  | succ m ih =>
    rw [pow_succ', ih]
    apply QuadraticAlgebra.ext <;>
      simp [w,QuadraticAlgebra.omega_mul_mk,Nat.fib_add_two]
abbrev move {R : Type*} [Add R] (v : R × R) : R × R := (v.2, v.1+v.2)
def encode {R : Type*} [CommRing R] (v : R × R) : QA R := ⟨v.1,v.2⟩

theorem encode_inj {R : Type*} [CommRing R] : Injective (encode (R := R)) :=
  fun _ _ h => Prod.ext (congrArg QuadraticAlgebra.re h) (congrArg QuadraticAlgebra.im h)

theorem encode_iterate {R : Type*} [CommRing R] (z : R × R) (m : ℕ) :
    encode (move^[m] z) = w^m * encode z := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [iterate_succ_apply', pow_succ', mul_assoc, ← ih]
    generalize move^[m] z = v
    simp [encode, QuadraticAlgebra.omega_mul_mk]

def reduceQA (R : Type*) [CommRing R] : QA ℤ →+* QA R where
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

def Cert (p m e : ℕ) : Prop := ∃ u v c : QA ℤ,
  w^m = 1+(p:QA ℤ)^e*u ∧ u*v = 1+(p:QA ℤ)*c

private theorem taylor3 {R : Type*} [CommRing R] (x : R) (n : ℕ) :
    ∃ b : R, (1+x)^n = 1+n*x+(n.choose 2)*x^2+x^3*b := by
  induction n with
  | zero => exact ⟨0,by simp⟩
  | succ n ih =>
    obtain ⟨b,hb⟩ := ih
    refine ⟨b+n.choose 2+b*x, ?_⟩
    rw [pow_succ,hb,Nat.cast_succ,Nat.choose_succ_succ n 1,Nat.choose_one_right,Nat.cast_add]
    ring

theorem cert_next {p d : ℕ} (hp : p.Prime) (h3 : 2<p) (h : Cert p d 1) :
    Cert p (d*p) 2 := by
  obtain ⟨u,v,c,hu,hv⟩ := h
  let P : QA ℤ := p
  obtain ⟨a,ha⟩ := hp.dvd_choose_self (by decide : 2≠0) h3
  obtain ⟨b,hb⟩ := taylor3 (P*u) p
  let j := (a : QA ℤ)*u^2+u^3*b
  refine ⟨u+P*j,v,c+j*v,?_,?_⟩
  · simp only [pow_one] at hu
    rw [pow_mul,hu]
    change (1+P*u)^p = 1+P^2*(u+P*j)
    rw [hb,ha,Nat.cast_mul]
    change 1+P*(P*u)+(P*a)*(P*u)^2+(P*u)^3*b=_
    dsimp only [j]
    ring
  · change (u+P*j)*v=1+P*(c+j*v)
    rw [add_mul,hv]
    change 1+P*c+P*j*v=_
    ring

private theorem cert_lift {p m e : ℕ} (he : 2≤e) (h : Cert p m e) :
    Cert p (m*p) (e+1) := by
  obtain ⟨u,v,c,hu,hv⟩ := h
  obtain ⟨s, rfl⟩ : ∃ s : ℕ, e=s+2 := ⟨e-2,by omega⟩
  let P : QA ℤ := p
  obtain ⟨b,hb⟩ := taylor2 (P^(s+2)*u) p
  let j := P^s*u^2*b
  refine ⟨u+P*j,v,c+j*v,?_,?_⟩
  · rw [pow_mul,hu]
    change (1+P^(s+2)*u)^p=1+P^(s+2+1)*(u+P*j)
    rw [hb]
    change 1+P*(P^(s+2)*u)+(P^(s+2)*u)^2*b=_
    simp only [pow_succ, j]
    ring
  · change (u+P*j)*v = 1+P*(c+j*v)
    rw [add_mul,hv]
    change 1+P*c+P*j*v=_
    ring

theorem cert_power {p d : ℕ} (base : Cert p d 1) (next : Cert p (d*p) 2)
    (k : ℕ) : Cert p (d*p^k) (k+1) := by
  cases k with
  | zero => simpa using base
  | succ k =>
    induction k with
    | zero => simpa using next
    | succ k ih => simpa only [pow_succ p (k+1), ← mul_assoc] using cert_lift (by omega) ih

theorem return_test {p d s m : ℕ} (hp : 0<p) (cert : Cert p d s)
    (z : ZMod (p^m) × ZMod (p^m)) :
    IsPeriodicPt move d z ↔ p^m ∣ p^s*z.1.val ∧ p^m ∣ p^s*z.2.val := by
  let R := ZMod (p^m)
  let : NeZero (p^m) := ⟨pow_ne_zero _ hp.ne'⟩
  let P : QA R := p
  have hN : IsNilpotent P := by
    refine ⟨m, ?_⟩
    have h : (p : R)^m = 0 := by
      change (p : ZMod (p^m))^m=0
      exact_mod_cast ZMod.natCast_self (p^m)
    change (algebraMap R (QA R) (p : R))^m=0
    rw [← map_pow,h,map_zero]
  let f := reduceQA R
  have fw : f w = w := by ext <;> simp [f,reduceQA,w,QuadraticAlgebra.omega]
  obtain ⟨u,v,c,hu,hv⟩ := cert
  have hu' := congrArg f hu
  have hv' := congrArg f hv
  simp only [map_pow,map_add,map_one,map_mul,map_natCast,fw] at hu' hv'
  have nil : IsNilpotent (P * f c) := by
    obtain ⟨i,hi⟩ := hN
    exact ⟨i,by rw [mul_pow,hi,zero_mul]⟩
  have unit : IsUnit (f u) := isUnit_of_mul_isUnit_left
    (show IsUnit (f u*f v) by rw [hv']; exact nil.isUnit_one_add)
  change move^[d] z=z ↔ _
  rw [← encode_inj.eq_iff,encode_iterate,hu',add_mul,one_mul,add_eq_left]
  rw [show (p : QA R)^s*f u*encode z=f u*((p : QA R)^s*encode z) by ring,
    unit.mul_right_eq_zero]
  have coeff : (p:QA R)^s = algebraMap R (QA R) ((p:R)^s) := by rw [map_pow,map_natCast]
  rw [coeff,QuadraticAlgebra.algebraMap_eq,QuadraticAlgebra.ext_iff]
  simp only [QuadraticAlgebra.re_mul,QuadraticAlgebra.im_mul,encode,
    zero_mul,mul_zero,add_zero]
  change ((p:R)^s*z.1=0 ∧ (p:R)^s*z.2=0) ↔ _
  rw [← ZMod.natCast_eq_zero_iff,← ZMod.natCast_eq_zero_iff]
  simp only [Nat.cast_mul,Nat.cast_pow,ZMod.natCast_zmod_val]

def Table (p d : ℕ) : Prop :=
  ∀ z : ZMod p × ZMod p, ∀ r : Fin d, (z.1 ≠ 0 ∨ z.2 ≠ 0) →
    move^[r.val] z=z → d ∣ r.val

private def NormTable (p d : ℕ) : Prop :=
  ∀ j : Fin (d-1), let a : ZMod p := (Nat.fastFib j.val : ZMod p) - 1
                   let b : ZMod p := Nat.fastFib (j.val+1)
                   a*a+a*b-b*b≠0

private theorem table_of_norm {p d : ℕ} (hp : p.Prime) (checks : NormTable p d) :
    Table p d := by
  let : Fact p.Prime := ⟨hp⟩
  intro z r hz he
  rcases r with ⟨r,hr⟩
  cases r with
  | zero => exact dvd_zero _
  | succ j =>
    exfalso
    have hn := checks ⟨j,by omega⟩
    have hu : IsUnit ((w : QA (ZMod p))^(j+1)-1) := by
      rw [QuadraticAlgebra.isUnit_iff_norm_isUnit, isUnit_iff_ne_zero,w_coords]
      simpa [QuadraticAlgebra.norm_def, Nat.fastFib_eq,
        show (1 : QA (ZMod p)).re = 1 from rfl,
        show (1 : QA (ZMod p)).im = 0 from rfl] using hn
    have h := congrArg encode he
    change encode (move^[j+1] z)=encode z at h
    rw [encode_iterate] at h
    have hz0 := hu.mul_right_eq_zero.mp
      (show ((w : QA (ZMod p))^(j+1)-1)*encode z=0 by rw [sub_mul,one_mul,h,sub_self])
    rcases hz with h | h
    · exact h (congrArg QuadraticAlgebra.re hz0)
    · exact h (congrArg QuadraticAlgebra.im hz0)

theorem primitive_period {p d : ℕ} (hp : p.Prime) (hd : 0<d)
    (base : Cert p d 1) (next : Cert p (d*p) 2) (table : Table p d)
    (k : ℕ) (z : ZMod (p^(k+1)) × ZMod (p^(k+1)))
    (hz : (z.1.val : ZMod p) ≠ 0 ∨ (z.2.val : ZMod p) ≠ 0) :
    minimalPeriod move z = d*p^k := by
  let t := minimalPeriod move z
  have top : IsPeriodicPt move (d*p^k) z := by
    rw [return_test hp.pos (cert_power base next k)]
    exact ⟨dvd_mul_right _ _,dvd_mul_right _ _⟩
  have ppos := hp.pos
  let : NeZero p := ⟨hp.ne_zero⟩
  let : NeZero (p^(k+1)) := ⟨pow_ne_zero _ hp.ne_zero⟩
  let f := ZMod.castHom (show p ∣ p^(k+1) from dvd_pow_self p (by omega)) (ZMod p)
  let red (v : ZMod (p^(k+1)) × ZMod (p^(k+1))) := (f v.1, f v.2)
  have hs : Semiconj red move move := fun x => Prod.ext rfl (f.map_add ..)
  have hred : IsPeriodicPt move t (red z) := (hs.iterate_right t z).symm.trans
    (congrArg red (isPeriodicPt_minimalPeriod move z))
  have hdp : IsPeriodicPt move d (red z) := by
    have hh {q : ℕ} (hq : p^1=q) (v : ZMod q × ZMod q) : IsPeriodicPt move d v := by
      subst q
      exact (return_test hp.pos base v).mpr ⟨dvd_mul_right ..,dvd_mul_right ..⟩
    exact hh (pow_one p) _
  have low := table (red z) ⟨t%d, Nat.mod_lt _ hd⟩
      (by simpa only [red,f,ZMod.castHom_apply,ZMod.cast_eq_val] using hz) (hred.mod hdp)
  change d ∣ t%d at low
  have d_t : d ∣ t := (Nat.dvd_mod_iff (dvd_refl d)).mp low
  obtain ⟨b,hb⟩ := d_t
  have ht : t ∣ d*p^k := top.minimalPeriod_dvd
  rw [hb] at ht
  obtain ⟨i,hi,hib⟩ := (Nat.dvd_prime_pow hp).mp (Nat.dvd_of_mul_dvd_mul_left hd ht)
  suffices i=k by simpa only [hib,this] using hb
  by_contra hn
  cases k with
  | zero => omega
  | succ k =>
    have l : i≤k := by omega
    have hper : IsPeriodicPt move (d*p^k) z := by
      rw [isPeriodicPt_iff_minimalPeriod_dvd]
      change t ∣ d*p^k
      rw [hb,hib]
      exact Nat.mul_dvd_mul_left _ (pow_dvd_pow _ l)
    have hh := (return_test (m := k+1+1) hp.pos (cert_power base next k) z).mp hper
    have cancel (x : ℕ) (h : p^(k+1+1) ∣ p^(k+1)*x) : p ∣ x := by
      rwa [pow_succ p (k+1),Nat.mul_dvd_mul_iff_left (pow_pos hp.pos _)] at h
    rcases hz with h | h
    · exact h ((ZMod.natCast_eq_zero_iff ..).mpr (cancel _ hh.1))
    · exact h ((ZMod.natCast_eq_zero_iff ..).mpr (cancel _ hh.2))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2500000 in
theorem primitive_period_two (k : ℕ) (z : ZMod (2^(k+1)) × ZMod (2^(k+1)))
    (hz : (z.1.val : ZMod 2) ≠ 0 ∨ (z.2.val : ZMod 2) ≠ 0) :
    minimalPeriod (fun a : ZMod (2^(k+1)) × ZMod (2^(k+1)) => (a.2,a.1+a.2)) z = 3*2^k := by
  apply primitive_period (by decide : Nat.Prime 2) (by decide : 0<3) _ _ _ k z hz
  · refine ⟨⟨0,1⟩, ⟨1,1⟩, ⟨0,1⟩, ?_, by decide⟩
    change (w : QA ℤ)^(2+1) = _
    rw [w_coords]
    apply QuadraticAlgebra.ext <;> norm_num [QuadraticAlgebra.re_mul,QuadraticAlgebra.im_mul] <;> decide
  · refine ⟨⟨1,2⟩, ⟨1,0⟩, ⟨0,1⟩, ?_, by decide⟩
    change (w : QA ℤ)^(5+1) = _
    rw [w_coords]
    apply QuadraticAlgebra.ext <;> norm_num [QuadraticAlgebra.re_mul,QuadraticAlgebra.im_mul] <;> decide
  · unfold Table
    decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2500000 in
theorem primitive_period_three (k : ℕ) (z : ZMod (3^(k+1)) × ZMod (3^(k+1)))
    (hz : (z.1.val : ZMod 3) ≠ 0 ∨ (z.2.val : ZMod 3) ≠ 0) :
    minimalPeriod (fun a : ZMod (3^(k+1)) × ZMod (3^(k+1)) => (a.2,a.1+a.2)) z = 8*3^k := by
  apply primitive_period (by decide : Nat.Prime 3) (by decide : 0<8) _ _ _ k z hz
  · refine ⟨⟨4,7⟩, ⟨2,2⟩, ⟨7,12⟩, ?_, by decide⟩
    change (w : QA ℤ)^(7+1) = _
    rw [w_coords]
    apply QuadraticAlgebra.ext <;> norm_num [QuadraticAlgebra.re_mul,QuadraticAlgebra.im_mul] <;> decide
  · refine ⟨⟨3184,5152⟩, ⟨2,2⟩, ⟨5557,8992⟩, ?_, by decide⟩
    change (w : QA ℤ)^(23+1) = _
    rw [w_coords]
    apply QuadraticAlgebra.ext <;> norm_num [QuadraticAlgebra.re_mul,QuadraticAlgebra.im_mul] <;> decide
  · unfold Table
    decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2500000 in
theorem primitive_period_seven (k : ℕ) (z : ZMod (7^(k+1)) × ZMod (7^(k+1)))
    (hz : (z.1.val : ZMod 7) ≠ 0 ∨ (z.2.val : ZMod 7) ≠ 0) :
    minimalPeriod (fun a : ZMod (7^(k+1)) × ZMod (7^(k+1)) => (a.2,a.1+a.2)) z = 16*7^k := by
  apply primitive_period (by decide : Nat.Prime 7) (by decide : 0<16) _ _ _ k z hz
  · refine ⟨⟨87,141⟩, ⟨1,5⟩, ⟨113,183⟩, ?_, by decide⟩
    change (w : QA ℤ)^(15+1) = _
    rw [w_coords]
    apply QuadraticAlgebra.ext <;> norm_num [QuadraticAlgebra.re_mul,QuadraticAlgebra.im_mul] <;> decide
  · refine ⟨⟨1438622954430390322737,2327740837264162664331⟩, ⟨1,5⟩, ⟨1868189591535886234913,3022794256533846799953⟩, ?_, by decide⟩
    change (w : QA ℤ)^(111+1) = _
    rw [w_coords]
    apply QuadraticAlgebra.ext <;> norm_num [QuadraticAlgebra.re_mul,QuadraticAlgebra.im_mul] <;> decide
  · unfold Table
    decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2500000 in
theorem primitive_period_thirteen (k : ℕ) (z : ZMod (13^(k+1)) × ZMod (13^(k+1)))
    (hz : (z.1.val : ZMod 13) ≠ 0 ∨ (z.2.val : ZMod 13) ≠ 0) :
    minimalPeriod (fun a : ZMod (13^(k+1)) × ZMod (13^(k+1)) => (a.2,a.1+a.2)) z = 28*13^k := by
  have base : Cert 13 28 1 := by
    refine ⟨⟨15109,24447⟩, ⟨7,12⟩, ⟨30702,49677⟩, ?_, by decide⟩
    change (w : QA ℤ)^(27+1) = _
    rw [w_coords]
    apply QuadraticAlgebra.ext <;> norm_num [QuadraticAlgebra.re_mul,QuadraticAlgebra.im_mul] <;> decide
  apply primitive_period (by decide : Nat.Prime 13) (by decide : 0<28) base
    (cert_next (by decide) (by decide) base) _ k z hz
  apply table_of_norm (by decide)
  unfold NormTable
  decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2500000 in
theorem primitive_period_seventeen (k : ℕ) (z : ZMod (17^(k+1)) × ZMod (17^(k+1)))
    (hz : (z.1.val : ZMod 17) ≠ 0 ∨ (z.2.val : ZMod 17) ≠ 0) :
    minimalPeriod (fun a : ZMod (17^(k+1)) × ZMod (17^(k+1)) => (a.2,a.1+a.2)) z = 36*17^k := by
  have base : Cert 17 36 1 := by
    refine ⟨⟨542792,878256⟩, ⟨10,14⟩, ⟨1042559,1686896⟩, ?_, by decide⟩
    change (w : QA ℤ)^(35+1) = _
    rw [w_coords]
    apply QuadraticAlgebra.ext <;> norm_num [QuadraticAlgebra.re_mul,QuadraticAlgebra.im_mul] <;> decide
  apply primitive_period (by decide : Nat.Prime 17) (by decide : 0<36) base
    (cert_next (by decide) (by decide) base) _ k z hz
  apply table_of_norm (by decide)
  unfold NormTable
  decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2500000 in
theorem primitive_period_twentyThree (k : ℕ) (z : ZMod (23^(k+1)) × ZMod (23^(k+1)))
    (hz : (z.1.val : ZMod 23) ≠ 0 ∨ (z.2.val : ZMod 23) ≠ 0) :
    minimalPeriod (fun a : ZMod (23^(k+1)) × ZMod (23^(k+1)) => (a.2,a.1+a.2)) z = 48*23^k := by
  have base : Cert 23 48 1 := by
    refine ⟨⟨129183264,209022912⟩, ⟨4,15⟩, ⟨158785945,256921056⟩, ?_, by decide⟩
    change (w : QA ℤ)^(47+1) = _
    rw [w_coords]
    apply QuadraticAlgebra.ext <;> norm_num [QuadraticAlgebra.re_mul,QuadraticAlgebra.im_mul] <;> decide
  apply primitive_period (by decide : Nat.Prime 23) (by decide : 0<48) base
    (cert_next (by decide) (by decide) base) _ k z hz
  apply table_of_norm (by decide)
  unfold NormTable
  decide

end A015134.GoodPeriods



