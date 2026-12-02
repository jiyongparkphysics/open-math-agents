import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Dynamics.PeriodicPts.Lemmas
import Mathlib.RingTheory.Nilpotent.Basic
import Mathlib.Tactic

namespace A015134
open Function
open scoped QuadraticAlgebra

private abbrev PairStep {R : Type*} [Add R] (z : R × R) : R × R :=
  (z.2, z.1 + z.2)

private abbrev QA (R : Type*) [CommRing R] := QuadraticAlgebra R (1 : R) 1

private def encode {R : Type*} [CommRing R] (v : R × R) : QA R := ⟨v.1, v.2⟩

private theorem encode_injective {R : Type*} [CommRing R] : Injective (encode (R := R)) :=
  fun _ _ h => Prod.ext (congrArg QuadraticAlgebra.re h) (congrArg QuadraticAlgebra.im h)

private theorem encode_iterate {R : Type*} [CommRing R] (z : R × R) (n : ℕ) :
    encode (PairStep^[n] z) = (QuadraticAlgebra.omega : QA R)^n * encode z := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [iterate_succ_apply', pow_succ', mul_assoc, ← ih]
    generalize PairStep^[n] z = v
    simp [encode, QuadraticAlgebra.omega_mul_mk]

private def delta {R : Type*} [CommRing R] : QA R := ⟨1, 3⟩

private theorem omega_four {R : Type*} [CommRing R] :
    (QuadraticAlgebra.omega : QA R)^4 = 1 + delta := by
  ext <;> norm_num [delta, pow_succ, QuadraticAlgebra.omega, QuadraticAlgebra.re_mul,
    QuadraticAlgebra.im_mul]

private theorem delta_square {R : Type*} [CommRing R] :
    (delta : QA R)^2 = 5*(1+delta) := by
  ext <;> norm_num [delta, pow_two, QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul]

private theorem fifth_expansion {R : Type*} [CommRing R] (b : R)
    (hb : b^2 = 5*(1+b)) (s : ℕ) :
    ∃ w : R, (1+b)^(5^s : ℕ) = 1 + (5:R)^s*b*(1+b*w) := by
  induction s with
  | zero => exact ⟨0, by simp⟩
  | succ s ih =>
    obtain ⟨w, hw⟩ := ih
    let c : R := 5^s
    let u := 1+b*w
    let v := 2*c*u + 2*c^2*b*u^2 + c^3*b^2*u^3 + c^4*b*(1+b)*u^4
    refine ⟨w+v+b*w*v, ?_⟩
    rw [pow_succ 5 s, pow_mul, hw, pow_succ (5:R) s]
    change (1+c*b*u)^5 = 1+(c*5)*b*(1+b*(w+v+b*w*v))
    calc
      (1+c*b*u)^5 = 1+(c*5)*b*u*(1+b*v) := by
        dsimp only [v]
        linear_combination c^5*b^3*u^5*hb
      _ = _ := by dsimp only [u]; ring

private theorem return_criterion (d s x y : ℕ) :
    IsPeriodicPt (PairStep (R := ZMod (5^d))) (4*5^s) ((x : ZMod (5^d)), y) ↔
      5^d ∣ 5^s*(x+3*y) ∧ 5^d ∣ 5^s*(3*x+4*y) := by
  let R := ZMod (5^d)
  let b : QA R := delta
  let z : R × R := (x, y)
  have hb : b^2 = 5*(1+b) := delta_square
  have hf : (5 : QA R)^d = 0 := by
    have h : (5 : R)^d = 0 := by
      change (5 : ZMod (5^d))^d = 0
      exact_mod_cast (ZMod.natCast_self (5^d))
    rw [← show (algebraMap R (QA R)) (5:R) = 5 by rfl, ← map_pow, h, map_zero]
  have hn : IsNilpotent b := ⟨2*d, by rw [pow_mul, hb, mul_pow, hf, zero_mul]⟩
  obtain ⟨w, hw⟩ := fifth_expansion b hb s
  have hnw : IsNilpotent (b*w) := by
    obtain ⟨i, hi⟩ := hn
    exact ⟨i, by rw [mul_pow, hi, zero_mul]⟩
  have hu : IsUnit (1+b*w) := hnw.isUnit_one_add
  change PairStep^[4*5^s] z = z ↔ _
  rw [← encode_injective.eq_iff, encode_iterate, pow_mul, omega_four]
  change (1+b)^(5^s : ℕ)*encode z = encode z ↔ _
  rw [hw]
  have he : (1+(5:QA R)^s*b*(1+b*w))*encode z = encode z ↔
      (5:QA R)^s*b*encode z = 0 := by
    rw [add_mul, one_mul, add_eq_left, show (5:QA R)^s*b*(1+b*w)*encode z =
      (1+b*w)*((5:QA R)^s*b*encode z) by ring, hu.mul_right_eq_zero]
  rw [he]
  have hcast : (5:QA R)^s = algebraMap R (QA R) (5^s) := by rw [map_pow]; rfl
  have coords : (5:QA R)^s*b*encode z =
      (⟨(5:R)^s*((x:R)+3*y), (5:R)^s*(3*(x:R)+4*y)⟩ : QA R) := by
    rw [hcast, QuadraticAlgebra.algebraMap_eq]
    ext <;> simp [encode, z, b, delta] <;> ring
  rw [coords, QuadraticAlgebra.ext_iff]
  change ((5 : ZMod (5^d))^s*((x : ZMod (5^d))+3*y) = 0 ∧
    (5 : ZMod (5^d))^s*(3*(x : ZMod (5^d))+4*y) = 0) ↔ _
  rw [← ZMod.natCast_eq_zero_iff, ← ZMod.natCast_eq_zero_iff]
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]


private theorem four_dvd_return (k t : ℕ) (z : ZMod (5^(k+1)) × ZMod (5^(k+1)))
    (hz : (z.1.val : ZMod 5) ≠ 0 ∨ (z.2.val : ZMod 5) ≠ 0)
    (h : IsPeriodicPt PairStep t z) : 4 ∣ t := by
  let f := ZMod.castHom (show 5 ∣ 5^(k+1) from dvd_pow_self 5 (by omega)) (ZMod 5)
  let red (v : ZMod (5^(k+1)) × ZMod (5^(k+1))) := (f v.1, f v.2)
  have hs : Semiconj red PairStep PairStep := by
    intro v
    simp [red, PairStep]
  have hred : IsPeriodicPt PairStep t (red z) := (hs.iterate_right t z).symm.trans (congrArg red h)
  have hprim : (red z).1 ≠ 0 ∨ (red z).2 ≠ 0 := by
    simpa only [red, f, ZMod.castHom_apply, ZMod.cast_eq_val] using hz
  have h20 : ∀ z : ZMod 5 × ZMod 5, PairStep^[20] z = z := by decide
  have table : ∀ z : ZMod 5 × ZMod 5, ∀ r : Fin 20, (z.1 ≠ 0 ∨ z.2 ≠ 0) →
      PairStep^[r.val] z = z → 4 ∣ r.val := by decide
  have hr : IsPeriodicPt PairStep (t % 20) (red z) := hred.mod (h20 _)
  have hd := table (red z) ⟨t % 20, Nat.mod_lt _ (by decide)⟩ hprim hr
  change 4 ∣ t % 20 at hd
  omega

private theorem period_from_layer {X : Type*} {f : X → X} {z : X} (j : ℕ)
    (four : 4 ∣ minimalPeriod f z) (top : IsPeriodicPt f (4*5^j) z)
    (lower : ∀ i, j = i+1 → ¬IsPeriodicPt f (4*5^i) z) :
    minimalPeriod f z = 4*5^j := by
  obtain ⟨m, hm⟩ := four
  have hdiv := top.minimalPeriod_dvd
  rw [hm] at hdiv
  obtain ⟨i, hij, hi⟩ := (Nat.dvd_prime_pow (by decide : Nat.Prime 5)).mp
    (Nat.dvd_of_mul_dvd_mul_left (by decide : 0<4) hdiv)
  suffices i=j by simpa [hi, this] using hm
  by_contra hn
  cases j with
  | zero => omega
  | succ j =>
    have hle : i ≤ j := by omega
    apply lower j rfl
    rw [isPeriodicPt_iff_minimalPeriod_dvd, hm, hi]
    exact Nat.mul_dvd_mul_left 4 (pow_dvd_pow 5 hle)

private theorem return_layer (s e : ℕ) (z : ZMod (5^(s+e)) × ZMod (5^(s+e))) :
    IsPeriodicPt PairStep (4*5^s) z ↔
      5^e ∣ z.1.val+3*z.2.val ∧ 5^e ∣ 3*z.1.val+4*z.2.val := by
  have h := return_criterion (s+e) s z.1.val z.2.val
  simpa only [ZMod.natCast_zmod_val, Prod.mk.eta, pow_add,
    Nat.mul_dvd_mul_iff_left (by positivity : 0 < (5:ℕ)^s)] using h

/-- The two primitive period lengths at the ramified prime are distinguished by
the kernel of the fourth iterate minus the identity modulo five. -/
theorem primitive_period_five (k : ℕ) (z : ZMod (5^(k+1)) × ZMod (5^(k+1)))
    (hz : (z.1.val : ZMod 5) ≠ 0 ∨ (z.2.val : ZMod 5) ≠ 0) :
    minimalPeriod (fun v : ZMod (5^(k+1)) × ZMod (5^(k+1)) => (v.2,v.1+v.2)) z =
      if (z.1.val : ZMod 5)+3*(z.2.val : ZMod 5)=0 then 4*5^k else 4*5^(k+1) := by
  have hfour := four_dvd_return k _ z hz (isPeriodicPt_minimalPeriod PairStep z)
  have hline : (z.1.val : ZMod 5)+3*(z.2.val : ZMod 5)=0 ↔ 5 ∣ z.1.val+3*z.2.val := by
    simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] using
      (ZMod.natCast_eq_zero_iff (z.1.val+3*z.2.val) 5)
  simp only [hline]
  split
  next hl =>
    apply period_from_layer k hfour
    · apply (return_layer k 1 z).mpr
      simp only [pow_one]
      omega
    · rintro i rfl h
      have hh := (return_layer i 2 z).mp h
      norm_num at hh
      have nonzero : ¬5 ∣ z.1.val ∨ ¬5 ∣ z.2.val := by
        simpa only [ne_eq, ZMod.natCast_eq_zero_iff] using hz
      omega
  next hl =>
    apply period_from_layer (k+1) hfour
    · exact (return_layer (k+1) 0 z).mpr (by simp)
    · rintro i hi h
      obtain rfl : k=i := by omega
      exact hl (by simpa using ((return_layer k 1 z).mp h).1)

end A015134

