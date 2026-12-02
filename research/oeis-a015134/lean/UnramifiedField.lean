import UnramifiedCertificate
import SplitPrimes

namespace A015134.Unramified
open Function GoodPeriods OMA.S_oeis_a015134

private theorem norm_sub_one {R : Type*} [CommRing R] (x : QA R) :
    (x-1).norm = x.norm-(2*x.re+x.im)+1 := by
  simp only [QuadraticAlgebra.norm_def,QuadraticAlgebra.re_sub,QuadraticAlgebra.im_sub,
    show (1:QA R).re=1 from rfl,show (1:QA R).im=0 from rfl]
  ring

private theorem one_of_norms {p : ℕ} (hp : p.Prime) (h5 : p ≠ 5) (x : QA (ZMod p))
    (h1 : x.norm=1) (h0 : (x-1).norm=0) : x=1 := by
  rw [←sub_eq_zero]
  apply nil_trace_norm hp h5 (x-1) _ h0
  rw [norm_sub_one,h1] at h0
  simp only [QuadraticAlgebra.re_sub,QuadraticAlgebra.im_sub,
    show (1:QA (ZMod p)).re=1 from rfl,show (1:QA (ZMod p)).im=0 from rfl]
  linear_combination -h0

private theorem square_of_norms {R : Type*} [CommRing R] (x : QA R)
    (h1 : x.norm= -1) (h0 : (x-1).norm=0) : x^2=1 := by
  rw [norm_sub_one,h1] at h0
  have ht : x.trace=0 := by
    rw [QuadraticAlgebra.trace_def,one_mul]
    linear_combination -h0
  have h := x.sq_sub_trace_smul_add_norm_eq_zero
  rw [ht,h1,zero_smul,sub_zero,map_neg,map_one] at h
  exact sub_eq_zero.mp (by simpa only [sub_eq_add_neg] using h)

theorem regular_table {p d : ℕ} (hp : p.Prime) (h5 : p≠5) (hd : pisano p=d)
    (h4 : 4 ∣ d) : GoodPeriods.Table p d := by
  let : Fact p.Prime := ⟨hp⟩
  intro z r hz hr
  have h := congrArg encode hr
  change encode (move^[r.val] z)=encode z at h
  rw [encode_iterate] at h
  let x : QA (ZMod p) := w^r.val
  have h0 : (x-1).norm=0 := by
    by_contra hn
    have hu := QuadraticAlgebra.isUnit_iff_norm_isUnit.mpr (isUnit_iff_ne_zero.mpr hn)
    have he := hu.mul_right_eq_zero.mp
      (show (x-1)*encode z=0 by rw [sub_mul,one_mul,show x*encode z=encode z from h,sub_self])
    rcases hz with hh | hh
    · exact hh (congrArg QuadraticAlgebra.re he)
    · exact hh (congrArg QuadraticAlgebra.im he)
  have hnorm : x.norm = (-1)^r.val := by rw [show x=(w:QA (ZMod p))^r.val from rfl,map_pow,w_norm]
  rcases Nat.even_or_odd r.val with even | odd
  · rw [even.neg_one_pow] at hnorm
    have ret := (omega_period hp.pos _).mp (one_of_norms hp h5 x hnorm h0)
    rwa [hd] at ret
  · rw [odd.neg_one_pow] at hnorm
    have hq := square_of_norms x hnorm h0
    change ((w : QA (ZMod p))^r.val)^2=1 at hq
    rw [←pow_mul] at hq
    have hdv := (omega_period hp.pos _).mp hq
    rw [hd] at hdv
    have hsmall := dvd_trans h4 hdv
    obtain ⟨k,hk⟩ := odd
    omega

theorem regular_spectrum {p : ℕ} (hp : p.Prime) (h3 : 2<p) (h5 : p≠5)
    (h4 : 4 ∣ pisano p) (hex : pisano (p^2) ≠ pisano p)
    (k : ℕ) (z : ZMod (p^(k+1)) × ZMod (p^(k+1)))
    (hz : (z.1.val : ZMod p) ≠ 0 ∨ (z.2.val : ZMod p) ≠ 0) :
    minimalPeriod move z=pisano p*p^k := by
  have h := good_certificate hp h3 h5 hex
  exact GoodPeriods.primitive_period hp (Wss.pisano_bounds hp.pos).1 h
    (cert_next hp h3 h) (regular_table hp h5 rfl h4) k z hz

theorem split_spectrum_generic {p e : ℕ} (hp : p.Prime) (h3 : 2<p) (h5 : p≠5)
    (he : pisano p=2*e) (ho : Odd e) (hex : pisano (p^2) ≠ pisano p) :
    SplitPrimes.SplitSpectrum p e := by
  have hb := good_certificate hp h3 h5 hex
  rw [he] at hb
  apply SplitPrimes.split_spectrum hp h3 (by obtain ⟨i,hi⟩ := ho; omega) ho hb
  intro j
  have hj := j.isLt
  let q : QA (ZMod p) := w^(2*(j.val+1))
  have h1 : q.norm=1 := by
    rw [show q=(w:QA (ZMod p))^(2*(j.val+1)) from rfl,map_pow,w_norm]
    exact (even_two.mul_right _).neg_one_pow
  dsimp only
  intro hbad
  have h0 : (q-1).norm=0 := by
    change (((w : QA (ZMod p))^(2*(j.val+1)))-1).norm=0
    rw [show 2*(j.val+1)=2*j.val+1+1 by omega,w_coords]
    simpa [QuadraticAlgebra.norm_def,Nat.fastFib_eq,show (1:QA (ZMod p)).re=1 from rfl,
      show (1:QA (ZMod p)).im=0 from rfl] using hbad
  have hd := (omega_period hp.pos _).mp (one_of_norms hp h5 q h1 h0)
  rw [he] at hd
  have le := Nat.le_of_dvd (by omega : 0<2*(j.val+1)) hd
  omega

end A015134.Unramified
