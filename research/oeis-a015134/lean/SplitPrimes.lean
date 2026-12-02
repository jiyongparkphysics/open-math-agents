import SplitDefs
import GoodPeriods
import Mathlib.Tactic.LinearCombination

namespace A015134.SplitPrimes
open Function GoodPeriods

private abbrev twice {R : Type*} [Add R] := (move (R := R))^[2]

private theorem twice_period {R : Type*} [Add R] (z : R × R) (t : ℕ) :
    IsPeriodicPt twice t z ↔ IsPeriodicPt move (2*t) z := by
  simp only [twice, IsPeriodicPt, iterate_mul]

def NormTable (p d : ℕ) : Prop :=
  ∀ j : Fin (d-1), let a : ZMod p := (Nat.fastFib (2*j.val+1) : ZMod p)-1
                   let b : ZMod p := Nat.fastFib (2*j.val+2)
                   a*a+a*b-b*b ≠ 0

private theorem base_dvd {p d : ℕ} (hp : p.Prime) (hd : 0<d) (table : NormTable p d)
    (base : Cert p (2*d) 1) (z : ZMod p × ZMod p) (hz : z.1≠0 ∨ z.2≠0)
    {t : ℕ} (h : IsPeriodicPt twice t z) : d ∣ t := by
  let : Fact p.Prime := ⟨hp⟩
  have per : IsPeriodicPt twice d z := by
    apply (twice_period ..).mpr
    have hh {q : ℕ} (hq : p^1=q) (v : ZMod q × ZMod q) : IsPeriodicPt move (2*d) v := by
      subst q
      exact (return_test hp.pos base v).mpr ⟨dvd_mul_right ..,dvd_mul_right ..⟩
    exact hh (pow_one p) _
  have hm := (twice_period ..).mp (h.mod per)
  have lt := Nat.mod_lt t hd
  generalize hr : t%d=r at hm lt
  suffices r=0 from Nat.dvd_of_mod_eq_zero (hr.trans this)
  cases r with
  | zero => rfl
  | succ j =>
    exfalso
    have hn := table ⟨j,by omega⟩
    have hu : IsUnit ((w : QA (ZMod p))^(2*(j+1))-1) := by
      rw [QuadraticAlgebra.isUnit_iff_norm_isUnit,isUnit_iff_ne_zero,
        show 2*(j+1)=2*j+1+1 by omega,w_coords]
      simpa [QuadraticAlgebra.norm_def,Nat.fastFib_eq,
        show (1 : QA (ZMod p)).re = 1 from rfl,
        show (1 : QA (ZMod p)).im = 0 from rfl] using hn
    have he := congrArg encode hm
    change encode (move^[2*(j+1)] z)=encode z at he
    rw [encode_iterate] at he
    have hz0 := hu.mul_right_eq_zero.mp
      (show ((w : QA (ZMod p))^(2*(j+1))-1)*encode z=0 by rw [sub_mul,one_mul,he,sub_self])
    rcases hz with h | h
    · exact h (congrArg QuadraticAlgebra.re hz0)
    · exact h (congrArg QuadraticAlgebra.im hz0)

private theorem primitive_twice {p d : ℕ} (hp : p.Prime) (hp3 : 2<p) (hd : 0<d)
    (base : Cert p (2*d) 1) (table : NormTable p d)
    (k : ℕ) (z : ZMod (p^(k+1)) × ZMod (p^(k+1)))
    (hz : (z.1.val : ZMod p) ≠ 0 ∨ (z.2.val : ZMod p) ≠ 0) :
    minimalPeriod twice z = d*p^k := by
  let t := minimalPeriod twice z
  have cert (i : ℕ) := cert_power base (cert_next hp hp3 base) i
  have top : IsPeriodicPt twice (d*p^k) z := by
    rw [twice_period,← mul_assoc,return_test hp.pos (cert k)]
    exact ⟨dvd_mul_right _ _,dvd_mul_right _ _⟩
  let : NeZero p := ⟨hp.ne_zero⟩
  let : NeZero (p^(k+1)) := ⟨pow_ne_zero _ hp.ne_zero⟩
  let f := ZMod.castHom (show p ∣ p^(k+1) from dvd_pow_self p (by omega)) (ZMod p)
  let red (v : ZMod (p^(k+1)) × ZMod (p^(k+1))) := (f v.1, f v.2)
  have hs : Semiconj red move move := fun x => Prod.ext rfl (f.map_add ..)
  have hs2 : Semiconj red twice twice := hs.iterate_right 2
  have hred : IsPeriodicPt twice t (red z) := (hs2.iterate_right t z).symm.trans
    (congrArg red (isPeriodicPt_minimalPeriod twice z))
  have dt := base_dvd hp hd table base (red z)
    (by simpa only [red,f,ZMod.castHom_apply,ZMod.cast_eq_val] using hz) hred
  obtain ⟨b,hb⟩ := dt
  have ht : t ∣ d*p^k := top.minimalPeriod_dvd
  rw [hb] at ht
  obtain ⟨i,hi,hib⟩ := (Nat.dvd_prime_pow hp).mp (Nat.dvd_of_mul_dvd_mul_left hd ht)
  suffices i=k by simpa only [hib,this] using hb
  by_contra hn
  cases k with
  | zero => omega
  | succ k =>
    have l : i≤k := by omega
    have hper : IsPeriodicPt twice (d*p^k) z := by
      rw [isPeriodicPt_iff_minimalPeriod_dvd]
      change t ∣ d*p^k
      rw [hb,hib]
      exact Nat.mul_dvd_mul_left _ (pow_dvd_pow _ l)
    rw [twice_period,← mul_assoc] at hper
    have hh := (return_test (m := k+1+1) hp.pos (cert k) z).mp hper
    have cancel (x : ℕ) (h : p^(k+1+1) ∣ p^(k+1)*x) : p ∣ x := by
      rwa [pow_succ p (k+1),Nat.mul_dvd_mul_iff_left (pow_pos hp.pos _)] at h
    rcases hz with h | h
    · exact h ((ZMod.natCast_eq_zero_iff ..).mpr (cancel _ hh.1))
    · exact h ((ZMod.natCast_eq_zero_iff ..).mpr (cancel _ hh.2))

private theorem involution_line {R : Type*} [CommRing R] (h2 : IsUnit (2 : R))
    (q : QA R) (hq : q^2=1) (hn : q.norm = -1) :
    ∃ c : R, ∀ x y : R, q*encode (x,y)=encode (x,y) ↔ y=c*x := by
  have qu : IsUnit q := isUnit_of_mul_isUnit_left
    (show IsUnit (q*q) by rw [← pow_two,hq]; exact isUnit_one)
  have tr := qu.mul_right_eq_zero.mp
    (show q*(q+star q)=0 by rw [mul_add,← pow_two,hq,
      ← QuadraticAlgebra.algebraMap_norm_eq_mul_star,hn,map_neg,map_one,add_neg_cancel])
  have seq := congrArg QuadraticAlgebra.re hq
  simp only [pow_two,QuadraticAlgebra.re_mul,one_mul] at seq
  have sq : q.re*q.re+q.im*q.im=1 := seq
  have trace := congrArg QuadraticAlgebra.re tr
  simp only [QuadraticAlgebra.re_add,QuadraticAlgebra.re_star,one_mul] at trace
  change q.re+(q.re+q.im)=0 at trace
  have bval : q.im= -(2*q.re) := by linear_combination trace
  have aunit : IsUnit q.re := isUnit_of_mul_isUnit_left
    (show IsUnit (q.re*(5*q.re)) by
      rw [show q.re*(5*q.re)=1 by rw [bval] at sq; linear_combination sq]
      exact isUnit_one)
  have bunit : IsUnit q.im := by rw [bval]; exact (h2.mul aunit).neg
  let b := bunit.unit
  have hb : (b : R)=q.im := bunit.unit_spec
  let c := (↑b⁻¹ : R)*(1-q.re)
  have bc : q.im*c=1-q.re := by
    dsimp only [c]
    rw [←hb,←mul_assoc]
    simp
  have norm : q.re*q.re+q.re*q.im-q.im*q.im = -1 := by
    simpa only [QuadraticAlgebra.norm_def, one_mul] using hn
  have slope : q.im+(q.re+q.im-1)*c=0 := by
    apply bunit.mul_right_eq_zero.mp
    calc
      q.im*(q.im+(q.re+q.im-1)*c) =
        q.im*q.im+(q.re+q.im-1)*(q.im*c) := by ring
      _ = 0 := by rw [bc]; linear_combination trace-norm
  refine ⟨c,fun x y => ⟨?_,?_⟩⟩
  · intro h
    have hr := congrArg QuadraticAlgebra.re h
    simp only [QuadraticAlgebra.re_mul,encode,one_mul] at hr
    apply bunit.mul_left_cancel
    rw [← mul_assoc,bc]
    linear_combination hr
  · rintro rfl
    apply QuadraticAlgebra.ext
    · simp only [QuadraticAlgebra.re_mul,encode,one_mul]
      rw [← mul_assoc,bc]
      ring
    · simp only [QuadraticAlgebra.im_mul,encode,one_mul]
      linear_combination x*slope

theorem split_spectrum {p d : ℕ} (hp : p.Prime) (hp3 : 2<p) (hd : 0<d)
    (hodd : Odd d) (base : Cert p (2*d) 1) (table : NormTable p d) : SplitSpectrum p d := by
  intro k
  let R := ZMod (p^(k+1))
  let t := d*p^k
  let q : QA R := w^t
  have cert := cert_power base (cert_next hp hp3 base) k
  have all (z : R × R) : IsPeriodicPt move (2*t) z := by
    dsimp only [t]
    rw [←mul_assoc,return_test hp.pos cert]
    exact ⟨dvd_mul_right _ _,dvd_mul_right _ _⟩
  have sq : q^2=1 := by
    have hz : encode (1,0) = (1 : QA R) := rfl
    have h := congrArg encode (all (1,0))
    change encode (move^[2*t] ((1:R),0))=encode (1,0) at h
    rw [encode_iterate,hz,mul_one, mul_comm 2 t,pow_mul] at h
    exact h
  have oddp : Odd p := hp.odd_of_ne_two (by omega)
  have norm : q.norm= -1 := by
    have hw : (w : QA R).norm= -1 := by
      simp [w,QuadraticAlgebra.norm_def,QuadraticAlgebra.omega]
    change QuadraticAlgebra.norm ((w : QA R)^t)=_
    rw [map_pow,hw,(hodd.mul (oddp.pow)).neg_one_pow]
  have h2 : IsUnit (2:R) := by
    change IsUnit ((2:ℕ) : ZMod (p^(k+1)))
    rw [ZMod.isUnit_iff_coprime]
    exact (Nat.coprime_two_left.mpr oddp).pow_right _
  obtain ⟨c,hc⟩ := involution_line h2 q sq norm
  refine ⟨c, ?_⟩
  intro z hz
  have small : minimalPeriod twice z=t := primitive_twice hp hp3 hd base table k z hz
  have pt : IsPeriodicPt move t z ↔ z.2=c*z.1 := by
    change move^[t] z=z ↔ _
    constructor
    · intro h
      apply (hc z.1 z.2).mp
      simpa only [Prod.mk.eta,encode_iterate] using congrArg encode h
    · intro h
      have hq := (hc z.1 z.2).mpr h
      apply Prod.ext
      · exact congrArg QuadraticAlgebra.re ((encode_iterate z t).trans hq)
      · exact congrArg QuadraticAlgebra.im ((encode_iterate z t).trans hq)
  have low : t ∣ minimalPeriod move z := by
    rw [←small,←isPeriodicPt_iff_minimalPeriod_dvd,twice_period,isPeriodicPt_iff_minimalPeriod_dvd]
    exact dvd_mul_left _ _
  have hi := (all z).minimalPeriod_dvd
  change minimalPeriod move z=if z.2=c*z.1 then t else 2*t
  split
  next he => exact Nat.dvd_antisymm ((pt.mpr he).minimalPeriod_dvd) low
  next he =>
    obtain ⟨b,hb⟩ := low
    rw [hb, mul_comm 2 t] at hi
    have ht : 0<t := Nat.mul_pos hd (pow_pos hp.pos _)
    have hb2 := Nat.prime_two.eq_one_or_self_of_dvd b (Nat.dvd_of_mul_dvd_mul_left ht hi)
    rcases hb2 with h1 | h2
    · exfalso
      apply he
      apply pt.mp
      rw [isPeriodicPt_iff_minimalPeriod_dvd,hb,h1,mul_one]
    · rw [hb,h2,mul_comm]

theorem spectrum_eleven : SplitSpectrum 11 5 := by
  apply split_spectrum (by decide) (by decide) (by decide) (by decide)
  · refine ⟨⟨3,5⟩, ⟨3,5⟩, ⟨3,5⟩, ?_, by decide⟩
    change (w : QA ℤ)^(9+1) = _
    rw [w_coords]
    apply QuadraticAlgebra.ext <;> norm_num [QuadraticAlgebra.re_mul,QuadraticAlgebra.im_mul] <;> decide
  · unfold NormTable
    decide

theorem spectrum_nineteen : SplitSpectrum 19 9 := by
  apply split_spectrum (by decide) (by decide) (by decide) (by decide)
  · refine ⟨⟨84,136⟩, ⟨10,18⟩, ⟨173,280⟩, ?_, by decide⟩
    change (w : QA ℤ)^(17+1) = _
    rw [w_coords]
    apply QuadraticAlgebra.ext <;> norm_num [QuadraticAlgebra.re_mul,QuadraticAlgebra.im_mul] <;> decide
  · unfold NormTable
    decide

theorem spectrum_twentyNine : SplitSpectrum 29 7 := by
  apply split_spectrum (by decide) (by decide) (by decide) (by decide)
  · refine ⟨⟨8,13⟩, ⟨8,13⟩, ⟨8,13⟩, ?_, by decide⟩
    change (w : QA ℤ)^(13+1) = _
    rw [w_coords]
    apply QuadraticAlgebra.ext <;> norm_num [QuadraticAlgebra.re_mul,QuadraticAlgebra.im_mul] <;> decide
  · unfold NormTable
    decide

end A015134.SplitPrimes

