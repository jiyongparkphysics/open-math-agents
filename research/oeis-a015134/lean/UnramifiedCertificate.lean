import GoodPeriods
import Wss

namespace A015134.Unramified
open Function GoodPeriods OMA.S_oeis_a015134

theorem fw (R : Type*) [CommRing R] : reduceQA R w=w := by
  ext <;> simp [reduceQA,w,QuadraticAlgebra.omega]

theorem w_unit {R : Type*} [CommRing R] : IsUnit (w : QA R) :=
  isUnit_of_mul_isUnit_left (show IsUnit (w*(w-1) : QA R) by
    rw [mul_sub,QuadraticAlgebra.omega_mul_omega_eq_algebraMap]
    simp [w])

theorem w_norm {R : Type*} [CommRing R] : (w : QA R).norm = -1 := by
  simp [w,QuadraticAlgebra.norm_def,QuadraticAlgebra.omega]

theorem omega_period {n : ℕ} (hn : 0<n) (t : ℕ) :
    (w : QA (ZMod n))^t=1 ↔ pisano n ∣ t := by
  rw [Wss.pisano_eq_min hn, ←isPeriodicPt_iff_minimalPeriod_dvd]
  change _ ↔ move^[t] ((0:ZMod n),1)=(0,1)
  rw [←encode_inj.eq_iff,encode_iterate]
  have hw : encode ((0:ZMod n),1)=w := rfl
  rw [hw]
  constructor
  · intro h; rw [h,one_mul]
  · intro h; exact w_unit.mul_right_cancel (h.trans (one_mul _).symm)

theorem pisano_dvd_of_modulus_dvd {n m : ℕ} (hn : 0 < n) (hm : 0 < m) (h : n ∣ m) :
    pisano n ∣ pisano m := by
  have per (i : ℕ) (hi : 0 < i) (t : ℕ) : pisano i ∣ t ↔
      Nat.ModEq i (Nat.fib t) 0 ∧ Nat.ModEq i (Nat.fib (t+1)) 1 := by
    rw [Wss.pisano_eq_min hi, ← isPeriodicPt_iff_minimalPeriod_dvd, Wss.zperiodic_iff]
    simp [Nat.ModEq]
  obtain ⟨x,y⟩ := (per m hm _).mp (dvd_refl _)
  exact (per n hn _).mpr ⟨x.of_dvd h,y.of_dvd h⟩

theorem pisano_even {p : ℕ} (hp : p.Prime) (h3 : 2<p) : Even (pisano p) := by
  have hn := congrArg QuadraticAlgebra.norm ((omega_period hp.pos (pisano p)).mpr (dvd_refl _))
  rw [map_pow,w_norm,map_one] at hn
  rcases Nat.even_or_odd (pisano p) with he | ho
  · exact he
  · rw [ho.neg_one_pow] at hn
    have h2 : ((2:ℕ) : ZMod p)=0 := by
      change (2:ZMod p)=0
      linear_combination -hn
    have dvd := (ZMod.natCast_eq_zero_iff ..).mp h2
    exact False.elim ((not_le.mpr h3) (Nat.le_of_dvd (by decide) dvd))

private theorem kernel (p : ℕ) (x : QA ℤ) (h : reduceQA (ZMod p) x=0) :
    ∃ y : QA ℤ, x=p*y := by
  have hr := congrArg QuadraticAlgebra.re h
  have hi := congrArg QuadraticAlgebra.im h
  change (x.re : ZMod p)=0 at hr
  change (x.im : ZMod p)=0 at hi
  obtain ⟨a,ha⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp hr
  obtain ⟨b,hb⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp hi
  refine ⟨⟨a,b⟩, ?_⟩
  rw [← show (algebraMap ℤ (QA ℤ)) (p:ℤ) = p by simp, QuadraticAlgebra.algebraMap_eq]
  exact QuadraticAlgebra.ext (by simpa [QuadraticAlgebra.re_mul] using ha)
    (by simpa [QuadraticAlgebra.im_mul] using hb)

theorem nil_trace_norm {p : ℕ} (hp : p.Prime) (h5 : p≠5) (x : QA (ZMod p))
    (ht : 2*x.re+x.im=0) (hn : x.norm=0) : x=0 := by
  let : Fact p.Prime := ⟨hp⟩
  have ne : (5:ZMod p) ≠ 0 := by
    intro h
    have hd : p∣5 := (ZMod.natCast_eq_zero_iff 5 p).mp h
    exact h5 ((Nat.prime_five.eq_one_or_self_of_dvd p hd).resolve_left hp.ne_one)
  have hq : x.re*x.re+x.re*x.im-x.im*x.im=0 := by simpa [QuadraticAlgebra.norm_def] using hn
  have hx : x.im= -(2*x.re) := by linear_combination ht
  rw [hx] at hq
  have hz : (5:ZMod p)*(x.re*x.re)=0 := by linear_combination -hq
  have hr : x.re=0 := (mul_self_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left ne))
  exact QuadraticAlgebra.ext hr (by simp [hx,hr])

private theorem norm_expand {R : Type*} [CommRing R] (p : ℕ) (u : QA R) :
    (1+(p:QA R)*u).norm = 1+(p:R)*(2*u.re+u.im)+(p:R)^2*u.norm := by
  rw [←show algebraMap R (QA R) (p:R) = p by simp,QuadraticAlgebra.algebraMap_eq]
  simp only [QuadraticAlgebra.norm_def,QuadraticAlgebra.re_add,QuadraticAlgebra.re_mul,
    QuadraticAlgebra.im_add,QuadraticAlgebra.im_mul,show (1:QA R).re=1 from rfl,
    show (1:QA R).im=0 from rfl]
  ring

theorem good_certificate {p : ℕ} (hp : p.Prime) (h3 : 2<p) (h5 : p≠5)
    (hex : pisano (p^2) ≠ pisano p) : Cert p (pisano p) 1 := by
  let d := pisano p
  let f := reduceQA (ZMod p)
  have h0 : f ((w:QA ℤ)^d-1)=0 := by
    rw [map_sub,map_pow,map_one,fw]
    exact sub_eq_zero.mpr ((omega_period hp.pos _).mpr (dvd_refl _))
  obtain ⟨u,hu⟩ := kernel p _ h0
  have hwu : (w:QA ℤ)^d = 1+p*u := by linear_combination hu
  have hnorm : ((w:QA ℤ)^d).norm=1 := by
    rw [map_pow,w_norm,(pisano_even hp h3).neg_one_pow]
  rw [hwu,norm_expand] at hnorm
  have hpz : (p:ℤ)≠0 := by exact_mod_cast hp.ne_zero
  have ht : 2*u.re+u.im= -(p*u.norm) := by
    apply mul_left_cancel₀ hpz
    linear_combination hnorm
  have htrace : 2*(f u).re+(f u).im=0 := by
    change 2*(u.re : ZMod p)+(u.im : ZMod p)=0
    have hh := congrArg (fun x : ℤ => (x : ZMod p)) ht
    simpa only [Int.cast_add,Int.cast_mul,Int.cast_ofNat,Int.cast_neg,Int.cast_natCast,
      ZMod.natCast_self,zero_mul,neg_zero] using hh
  have nzero : f u≠0 := by
    intro h
    obtain ⟨v,hv⟩ := kernel p u h
    have hpp : 0<p^2 := pow_pos hp.pos _
    have h1 : pisano (p^2) ∣ d := by
      apply (omega_period hpp d).mp
      have hh := congrArg (reduceQA (ZMod (p^2))) hwu
      rw [hv,←mul_assoc,←pow_two,map_pow,fw,map_add,map_one,map_mul,map_pow,map_natCast] at hh
      have zero : (p:QA (ZMod (p^2)))^2=0 := by
        rw [←show algebraMap (ZMod (p^2)) (QA (ZMod (p^2))) (p:ZMod (p^2))=p by simp,←map_pow]
        rw [←Nat.cast_pow,ZMod.natCast_self,map_zero]
      simpa [zero] using hh
    exact hex (Nat.dvd_antisymm h1 (pisano_dvd_of_modulus_dvd hp.pos hpp (dvd_pow_self _ (by decide))))
  let : Fact p.Prime := ⟨hp⟩
  have fu : IsUnit (f u) := QuadraticAlgebra.isUnit_iff_norm_isUnit.mpr
    (isUnit_iff_ne_zero.mpr (fun hh => nzero (nil_trace_norm hp h5 _ htrace hh)))
  let v := (↑fu.unit⁻¹ : QA (ZMod p))
  let lift : QA ℤ := ⟨v.re.val,v.im.val⟩
  have fl : f lift=v := by
    ext <;> simp [f,lift,reduceQA]
  have hz : f (u*lift-1)=0 := by
    rw [map_sub,map_mul,map_one,fl,←fu.unit_spec]
    simp [v]
  obtain ⟨c,hc⟩ := kernel p _ hz
  exact ⟨u,lift,c,by simpa using hwu, by linear_combination hc⟩

end A015134.Unramified
