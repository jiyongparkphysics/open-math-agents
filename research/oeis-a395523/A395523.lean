import Mathlib.Data.Int.Fib.Basic
import Mathlib.Data.Int.ModEq
import Mathlib.Data.Nat.ModEq
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Logic.Function.Iterate
import Mathlib.Tactic.NormNum
import Mathlib.Algebra.Group.ForwardDiff
import Mathlib.RingTheory.Polynomial.Pochhammer
import Mathlib.Data.Nat.Choose.Factorization
import Mathlib.Data.Nat.Fib.Basic
import Mathlib.Tactic
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Data.Int.Fib.Lemmas
import Mathlib.Order.Lattice.Nat
import Mathlib.Dynamics.PeriodicPts.Lemmas
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Data.Nat.Factorization.Induction
import Mathlib.Tactic.IntervalCases
import Mathlib.Algebra.Ring.Periodic
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.GCD.Prime
import Mathlib.Data.Nat.Prime.Int
import Mathlib.Tactic.LinearCombination
import Mathlib.Algebra.Divisibility.Basic
import Mathlib.Data.Nat.Prime.Basic

/-!
# The period in iteration time of the Fibonacci function

In OEIS A395523, a(n) is the least positive time shift which preserves
the functions F^[m] modulo n simultaneously at every integer input, for
all sufficiently large m. Song's two conjectures concern this same period.
The Pisano period is the least positive index at which the pair of consecutive
Fibonacci numbers returns to its initial value modulo n.

Source: https://oeis.org/A395523
-/

namespace OMA.S_oeis_a395523

def eventualPeriod (n t : ℕ) : Prop :=
  ∃ N : ℕ, ∀ m : ℕ, N ≤ m → ∀ x : ℤ,
    (Int.fib^[m+t]) x ≡ (Int.fib^[m]) x [ZMOD (n : ℤ)]

def leastPeriod (n t : ℕ) : Prop :=
  0 < t ∧ eventualPeriod n t ∧ ∀ u : ℕ, 0 < u → eventualPeriod n u → t ≤ u

noncomputable def pisano (n : ℕ) : ℕ :=
  sInf {t : ℕ | 0 < t ∧ Nat.fib t % n = 0 ∧ Nat.fib (t+1) % n = 1 % n}

def conjectureOne : Prop :=
  ∀ n : ℕ, 0 < n → n ≠ 2 → n ≠ 4 → ∃ t : ℕ, leastPeriod n t ∧ leastPeriod (pisano n) t

def conjectureTwo : Prop :=
  ∀ d e : ℕ, d ∣ 24 → 1 ≤ e → leastPeriod (d * 5^e) (4 * 5^(e-1))

end OMA.S_oeis_a395523

namespace A395523

theorem fib_period_pair (n : ℕ) :
    Nat.ModEq 24 (Nat.fib (n+24)) (Nat.fib n) ∧
    Nat.ModEq 24 (Nat.fib (n+25)) (Nat.fib (n+1)) := by
  induction n with
  | zero => decide
  | succ n ih =>
    exact ⟨ih.2, by simpa only [show n.succ+25=(n+24)+2 by omega,
      show n.succ+1=n+2 by omega, Nat.fib_add_two] using ih.1.add ih.2⟩

theorem fib_mod24 (n : ℕ) : Nat.fib n % 24 = Nat.fib (n%24) % 24 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n < 24
    · rw [Nat.mod_eq_of_lt hn]
    · obtain ⟨t, rfl⟩ : ∃ t, n = t+24 := ⟨n-24, by omega⟩
      exact (fib_period_pair t).1.trans (by simpa [Nat.ModEq] using ih t (by omega))

theorem poly_preserves {k x y : ℤ} (P : Polynomial ℤ) (h : x ≡ y [ZMOD k]) :
    P.eval x ≡ P.eval y [ZMOD k] := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq => simpa only [Polynomial.eval_add] using hp.add hq
  | monomial n c => simpa only [Polynomial.eval_monomial] using (Int.ModEq.refl c).mul (h.pow n)

theorem sample (P : Polynomial ℤ)
    (h : ∀ n : ℕ, n % 4 = 0 → P.eval (n : ℤ) ≡ (Nat.fib n : ℤ) [ZMOD 25]) :
    (fun x : ℤ => P.eval x)^[4] 1 ≡ 6 [ZMOD 25] := by
  have step (a b : ℤ) (n : ℕ) (hx : a ≡ (n : ℤ) [ZMOD 25]) (hn : n % 4 = 0)
      (hy : (Nat.fib n : ℤ) ≡ b [ZMOD 25]) : P.eval a ≡ b [ZMOD 25] :=
    (poly_preserves P hx).trans ((h n hn).trans hy)
  have h1 := step 1 7 76 (by decide) (by decide) (by decide)
  have h2 := step 7 9 32 (by decide) (by decide) (by decide)
  have h3 := step 9 13 84 (by decide) (by decide) (by decide)
  have h4 := step 13 6 88 (by decide) (by decide) (by decide)
  exact (poly_preserves P ((poly_preserves P ((poly_preserves P h1).trans h2)).trans h3)).trans h4

end A395523

namespace OMA.A395523Branch
open Polynomial Finset

def fibZ (x : ℕ) : ℤ := Nat.fib x
def diff (k x : ℕ) : ℤ := (fwdDiff (4 : ℕ))^[k] fibZ x

lemma diff_succ (k x : ℕ) : diff (k+1) x = diff k (x+4) - diff k x := by
  simp [diff, Function.iterate_succ_apply', fwdDiff]

lemma diff_two (k x : ℕ) : diff (k+2) x = 5 * diff k (x+4) := by
  induction k generalizing x with
  | zero =>
    simp only [diff_succ]
    change (Nat.fib (x+4+4) : ℤ) - Nat.fib (x+4) - (Nat.fib (x+4) - Nat.fib x) =
      5 * Nat.fib (x+4)
    have step (n : ℕ) : (Nat.fib (n+2) : ℤ) = Nat.fib n + Nat.fib (n+1) := by
      exact_mod_cast Nat.fib_add_two
    linarith [step x, step (x+1), step (x+2), step (x+3), step (x+4),
      step (x+5), step (x+6)]
  | succ k ih =>
    change diff ((k+2)+1) x = 5 * diff (k+1) (x+4)
    rw [diff_succ, ih, ih, diff_succ]; ring

lemma pow_dvd_diff (k x : ℕ) : (5:ℤ)^(k/2) ∣ diff k x := by
  induction k using Nat.twoStepInduction generalizing x with
  | zero => simp
  | one => simp
  | more k ih _ =>
    rw [diff_two, show (k+2)/2 = k/2+1 by omega, pow_succ']
    exact mul_dvd_mul_left 5 (ih (x+4))

lemma newton (t a : ℕ) : fibZ (a+4*t) = ∑ k ∈ range (t+1), (t.choose k : ℤ) * diff k a := by
  simpa [diff, nsmul_eq_mul, mul_comm] using shift_eq_sum_fwdDiff_iter 4 fibZ t a

lemma inverse_mod (u e : ℕ) (hu : Nat.Coprime 5 u) :
    ∃ v : ℤ, (u:ℤ)*v ≡ 1 [ZMOD (5:ℤ)^e] := by
  have hc := hu.symm.pow_right e
  refine ⟨Nat.gcdA u (5^e), ?_⟩
  have h := Nat.gcd_eq_gcd_ab u (5^e)
  rw [hc.gcd_eq_one] at h
  push_cast at h
  apply Int.modEq_of_dvd
  exact ⟨Nat.gcdB u (5^e), by linarith⟩

lemma choose_term (e a k : ℕ) (hk : 2 ≤ k) :
    ∃ G : Polynomial ℤ, ∀ t : ℕ, 5 * G.eval (t:ℤ) ≡ (t.choose k : ℤ) * diff k a
      [ZMOD (5:ℤ)^e] := by
  let v := (k.factorial).factorization 5
  let u := k.factorial / 5^v
  have hp : Nat.Prime 5 := by decide
  have hu : Nat.Coprime 5 u := Nat.coprime_ordCompl hp (Nat.factorial_ne_zero k)
  have hfac : 5^v * u = k.factorial := Nat.ordProj_mul_ordCompl_eq_self _ _
  have hb : v ≤ k/4 := Nat.factorization_factorial_le_div_pred hp k
  have hdiv : (5:ℤ)^(v+1) ∣ diff k a :=
    (pow_dvd_pow 5 (by omega : v+1 ≤ k/2)).trans (pow_dvd_diff k a)
  obtain ⟨b,hb'⟩ := hdiv
  obtain ⟨w, hw⟩ := inverse_mod u e hu
  refine ⟨C (b*w) * descPochhammer ℤ k, fun t => ?_⟩
  rw [eval_mul, eval_C, descPochhammer_eval_eq_descFactorial,
    Nat.descFactorial_eq_factorial_mul_choose, ← hfac, hb', pow_succ]
  push_cast
  convert hw.mul_left ((t.choose k : ℤ)*5^v*5*b) using 1 <;> ring

lemma sum_congr_mod {m : ℤ} {f g : ℕ → ℤ} (n : ℕ)
    (h : ∀ i, i < n → f i ≡ g i [ZMOD m]) :
    (∑ i ∈ range n, f i) ≡ (∑ i ∈ range n, g i) [ZMOD m] := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [sum_range_succ, sum_range_succ]
    exact (ih (fun i hi => h i (by omega))).add (h n (by omega))

lemma sum_extend {m : ℤ} (f : ℕ → ℤ) {n l : ℕ} (hnl : n ≤ l)
    (hz : ∀ i, n ≤ i → f i ≡ 0 [ZMOD m]) :
    (∑ i ∈ range l, f i) ≡ (∑ i ∈ range n, f i) [ZMOD m] := by
  induction l, hnl using Nat.le_induction with
  | base => rfl
  | succ l hl ih =>
    rw [sum_range_succ]
    simpa only [add_zero] using ih.add (hz l hl)

lemma truncation (a e t : ℕ) :
    (∑ k ∈ range (2+2*e), (t.choose k : ℤ) * diff k a) ≡ fibZ (a+4*t) [ZMOD (5:ℤ)^e] := by
  rw [newton]
  let f := fun k => (t.choose k : ℤ) * diff k a
  apply (sum_extend f (Nat.le_max_left (2+2*e) (t+1)) ?_).symm.trans
    (sum_extend f (Nat.le_max_right (2+2*e) (t+1)) ?_)
  · intro k hk
    have hd := (pow_dvd_pow (5:ℤ) (show e ≤ k/2 by omega)).trans (pow_dvd_diff k a)
    simpa [f] using (Int.modEq_zero_iff_dvd.mpr hd).mul_left (t.choose k : ℤ)
  · intro k hk
    simp [f, Nat.choose_eq_zero_of_lt (show t < k by omega)]

lemma block_poly (e a : ℕ) : ∃ G : Polynomial ℤ, ∀ t : ℕ,
    fibZ a + diff 1 a * t + 5*G.eval (t:ℤ) ≡ fibZ (a+4*t) [ZMOD (5:ℤ)^e] := by
  classical
  choose gs hs using fun i : ℕ => choose_term e a (2+i) (by omega)
  refine ⟨∑ i ∈ range (2*e), gs i, fun t => ?_⟩
  apply Int.ModEq.trans _ (truncation a e t)
  rw [sum_range_add]
  have h := sum_congr_mod (m := (5:ℤ)^e) (2*e) (fun i _ => hs i t)
  simp only [eval_finsetSum, Finset.mul_sum]
  convert h.add_left (fibZ a + diff 1 a * t) using 1
  simp [sum_range_succ, diff, mul_comm]

lemma eval_modEq (P : Polynomial ℤ) {q x y : ℤ} (h : x ≡ y [ZMOD q]) :
    P.eval x ≡ P.eval y [ZMOD q] := by
  induction P using Polynomial.induction_on' with
  | add f g hf hg => simpa using hf.add hg
  | monomial k c => simpa using (h.pow k).mul_left c

theorem branch_zero (e : ℕ) : ∃ G : Polynomial ℤ, ∀ n : ℕ, n%4=0 →
    ((2*X+5*G).eval (n:ℤ)) ≡ (Nat.fib n:ℤ) [ZMOD (5:ℤ)^e] := by
  obtain ⟨b, hb⟩ := inverse_mod 4 e (by decide)
  obtain ⟨P, hP⟩ := block_poly e 0
  let arg : Polynomial ℤ := C b * X
  refine ⟨P.comp arg - arg, fun n hn => ?_⟩
  let t := n/4
  have ht : n = 4*t := by dsimp [t]; omega
  have hn' : (n:ℤ) = 4*(t:ℤ) := by exact_mod_cast ht
  have hb' : b*(n:ℤ) ≡ (t:ℤ) [ZMOD (5:ℤ)^e] := by
    rw [hn']; convert hb.mul_right (t:ℤ) using 1 <;> ring
  have target := hP t
  change (0:ℤ) + 3 * ↑t + 5 * P.eval (t:ℤ) ≡ (Nat.fib (0+4*t):ℤ) [ZMOD (5:ℤ)^e] at target
  simp only [zero_add, ← ht] at target
  apply Int.ModEq.trans _ target
  simp only [eval_add, eval_mul, eval_ofNat, eval_X, eval_sub, eval_comp, arg, eval_C]
  have h := ((eval_modEq P hb').sub hb').mul_left 5
  convert h.add_left (2*(n:ℤ)) using 1
  rw [hn']; ring

theorem branch_one (e : ℕ) : ∃ G : Polynomial ℤ, ∀ n : ℕ, n%4=1 →
    ((X+5*G).eval (n:ℤ)) ≡ (Nat.fib n:ℤ) [ZMOD (5:ℤ)^e] := by
  obtain ⟨b, hb⟩ := inverse_mod 4 e (by decide)
  obtain ⟨P, hP⟩ := block_poly e 1
  let arg : Polynomial ℤ := C b * (X-1)
  refine ⟨P.comp arg, fun n hn => ?_⟩
  let t := n/4
  have ht : n = 1+4*t := by dsimp [t]; omega
  have hn' : (n:ℤ) = 1+4*(t:ℤ) := by exact_mod_cast ht
  have hb' : b*((n:ℤ)-1) ≡ (t:ℤ) [ZMOD (5:ℤ)^e] := by
    rw [hn']; convert hb.mul_right (t:ℤ) using 1 <;> ring
  have target := hP t
  change (1:ℤ) + 4 * ↑t + 5 * P.eval (t:ℤ) ≡ (Nat.fib (1+4*t):ℤ) [ZMOD (5:ℤ)^e] at target
  rw [← ht, ← hn'] at target
  apply Int.ModEq.trans _ target
  simpa [arg] using ((eval_modEq P hb').mul_left 5).add_left (n:ℤ)

end OMA.A395523Branch

namespace OMA.A395523Lift

open Polynomial Function

private lemma expansion_step {R : Type*} [CommRing R] (p : R[X]) (h x y i j : R)
    (hy : ∃ w, y = x + i*h*p.eval x + j*h^2*p.eval x*p.derivative.eval x + h^3*w) :
    ∃ w, y + h*p.eval y =
      x + (i+1)*h*p.eval x + (j+i)*h^2*p.eval x*p.derivative.eval x + h^3*w := by
  obtain ⟨w, hw⟩ := hy
  let t := i*p.eval x + h*(j*p.eval x*p.derivative.eval x + h*w)
  have he : y = x + h*t := by rw [hw]; dsimp [t]; ring
  obtain ⟨c, hc⟩ := p.exists_mul_sq_add_linear_part_eq_eval_add x (h*t)
  refine ⟨w + (j*p.eval x*p.derivative.eval x + h*w)*p.derivative.eval x + c*t^2, ?_⟩
  rw [he, ← hc]
  dsimp [t]
  ring

private lemma five_expansion {R : Type*} [CommRing R] (p : R[X]) (h x : R) :
    ∃ w, (fun y => y + h*p.eval y)^[5] x =
      x + 5*h*p.eval x + 10*h^2*p.eval x*p.derivative.eval x + h^3*w := by
  let f := fun y => y + h*p.eval y
  have h0 : ∃ w, x = x + 0*h*p.eval x + 0*h^2*p.eval x*p.derivative.eval x + h^3*w :=
    ⟨0, by ring⟩
  have s1 := expansion_step p h x x 0 0 h0
  have s2 := expansion_step p h x (f x) _ _ s1
  have s3 := expansion_step p h x (f (f x)) _ _ s2
  have s4 := expansion_step p h x (f (f (f x))) _ _ s3
  obtain ⟨w, hw⟩ := expansion_step p h x (f (f (f (f x)))) _ _ s4
  use w
  change f (f (f (f x))) + h*p.eval (f (f (f (f x)))) = _
  rw [hw]
  ring

noncomputable def iterPoly (p : ℤ[X]) (n : ℕ) : ℤ[X] := (fun q => p.comp q)^[n] X

lemma eval_iterPoly (p : ℤ[X]) (n : ℕ) (x : ℤ) :
    (iterPoly p n).eval x = p.eval^[n] x := by
  induction n with
  | zero => simp [iterPoly]
  | succ n ih =>
    change ((fun q => p.comp q)^[n+1] X).eval x = _
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', Polynomial.eval_comp]
    exact congrArg p.eval ih

private lemma eval_comp_step (g : ℤ[X]) (h : ℤ) (q : ℤ[X]) :
    (X + C h * g).comp q = q + C h * (g.map C).eval q := by
  rw [add_comp, mul_comp, C_comp, X_comp, eval_map]
  rfl

private lemma next_poly (g : ℤ[X]) (s : ℕ) :
    ∃ r : ℤ[X], iterPoly (X + C (5^(s+1)) * g) 5 =
      X + C (5^(s+2)) * (g + 5*r) := by
  let h : ℤ := 5^(s+1)
  let p := g.map (C : ℤ →+* ℤ[X])
  have H := five_expansion p (C h) (X : ℤ[X])
  have he : p.eval X = g := by
    change (g.map C).eval X = g
    rw [eval_map]
    exact comp_X
  obtain ⟨w, hw⟩ := H
  rw [he] at hw
  have hf : (fun q => (X+C h*g).comp q) = fun q => q+C h*p.eval q :=
    funext (eval_comp_step g h)
  change ∃ r : ℤ[X], (fun q => (X + C h*g).comp q)^[5] X = _
  rw [hf, hw]
  refine ⟨2*C ((5:ℤ)^s)*g*p.derivative.eval X + C ((5:ℤ)^(2*s))*w, ?_⟩
  simp only [h, show 2*s=s+s by omega, pow_add, map_mul, map_pow, map_ofNat, pow_one]
  ring

private lemma eval_step (g : ℤ[X]) (h : ℤ) :
    (X + C h*g).eval = fun x : ℤ => x+h*g.eval x := by
  funext x
  simp

private lemma lifted_iterate (g : ℤ[X]) (j : ℕ) :
    ∃ z : ℤ[X], (fun x : ℤ => x+5*g.eval x)^[5^j] =
       fun x => x+5^(j+1)*(g+5*z).eval x := by
  induction j with
  | zero => exact ⟨0, by simp⟩
  | succ j ih =>
    obtain ⟨z, hz⟩ := ih
    obtain ⟨r, hr⟩ := next_poly (g+5*z) j
    refine ⟨z+r, ?_⟩
    rw [pow_succ, Function.iterate_mul, hz, ← eval_step]
    funext x
    rw [← eval_iterPoly, hr]
    simp only [eval_add, eval_mul, eval_C, eval_X, eval_ofNat]
    ring

private lemma linear_iter (g : ℤ[X]) (n : ℕ) :
    ∃ z : ℤ[X], iterPoly (2*X+5*g) n = 2^n*X+5*z := by
  induction n with
  | zero => exact ⟨0, by simp [iterPoly]⟩
  | succ n ih =>
    obtain ⟨z, hz⟩ := ih
    refine ⟨2*z+g.comp (iterPoly (2*X+5*g) n), ?_⟩
    change (fun q => (2*X+5*g).comp q)^[n+1] X = _
    rw [Function.iterate_succ_apply']
    change (2*X+5*g).comp (iterPoly (2*X+5*g) n) = _
    rw [add_comp, mul_comp, mul_comp, X_comp]
    simp only [ofNat_comp, hz, pow_succ]
    ring

private lemma four_iter (p g : ℤ[X]) (hp : p = 2*X+5*g) :
    ∃ a : ℤ[X], p.eval^[4] = fun x => x+5*a.eval x := by
  obtain ⟨z, hz⟩ := linear_iter g 4
  refine ⟨3*X+z, ?_⟩
  funext x
  rw [hp, ← eval_iterPoly, hz]
  simp
  ring

private lemma upper (g : ℤ[X]) (j : ℕ) (x : ℤ) :
    (fun x : ℤ => x+5*g.eval x)^[5^j] x ≡ x [ZMOD 5^(j+1)] := by
  obtain ⟨z, hz⟩ := lifted_iterate g j
  rw [hz, Int.modEq_iff_dvd]
  exact ⟨-(g+5*z).eval x, by ring⟩

theorem upper0 (p g : ℤ[X]) (hp : p = 2*X+5*g) (j : ℕ) (x : ℤ) :
    p.eval^[4*5^j] x ≡ x [ZMOD 5^(j+1)] := by
  obtain ⟨a, ha⟩ := four_iter p g hp
  rw [Function.iterate_mul, ha]
  exact upper a j x

private lemma eval_eq_of_mod (p : ℤ[X]) {m x y : ℤ} (h : x ≡ y [ZMOD m]) :
    p.eval x ≡ p.eval y [ZMOD m] := by
  exact Int.modEq_iff_dvd.mpr (Int.modEq_iff_dvd.mp h |>.trans (p.sub_dvd_eval_sub y x))

private lemma iterate_mod (p : ℤ[X]) {m x y : ℤ} (h : x ≡ y [ZMOD m]) (n : ℕ) :
    p.eval^[n] x ≡ p.eval^[n] y [ZMOD m] := by
  induction n with
  | zero => exact h
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact eval_eq_of_mod p ih

theorem upper1 (p g : ℤ[X]) (hp : p = X+5*g) (j : ℕ) (x : ℤ) :
    p.eval^[4*5^j] x ≡ x [ZMOD 5^(j+1)] := by
  have hs (y : ℤ) : p.eval^[5^j] y ≡ y [ZMOD 5^(j+1)] := by
    rw [hp]
    change (X+C (5:ℤ)*g).eval^[5^j] y ≡ y [ZMOD 5^(j+1)]
    rw [eval_step]
    exact upper g j y
  rw [Nat.mul_comm, Function.iterate_mul]
  change p.eval^[5^j] (p.eval^[5^j] (p.eval^[5^j] (p.eval^[5^j] x))) ≡ x [ZMOD 5^(j+1)]
  exact (hs _).trans ((hs _).trans ((hs _).trans (hs _)))

private lemma increment (g : ℤ[X]) (h : ℤ) (hh : (5:ℤ) ∣ h) (n : ℕ) (x : ℤ) :
    (fun z : ℤ => z+h*g.eval z)^[n] x ≡ x+(n:ℤ)*h*g.eval x [ZMOD h*5] := by
  induction n with
  | zero => simp
  | succ n ih =>
    let y := (fun z : ℤ => z+h*g.eval z)^[n] x
    have hy : y ≡ x [ZMOD 5] := by
      apply (ih.of_dvd (dvd_mul_left 5 h)).trans
      obtain ⟨u, hu⟩ := hh
      rw [Int.modEq_iff_dvd, hu]
      exact ⟨-(n:ℤ)*u*g.eval x, by ring⟩
    have hc : h*g.eval y ≡ h*g.eval x [ZMOD h*5] := (eval_eq_of_mod g hy).mul_left'
    rw [Function.iterate_succ_apply']
    convert ih.add hc using 1
    push_cast
    ring

private lemma fixed4 (p g : ℤ[X]) (hp : p = 2*X+5*g) (n : ℕ)
    (h : p.eval^[n] 1 ≡ 1 [ZMOD 5]) : 4 ∣ n := by
  obtain ⟨a, ha⟩ := four_iter p g hp
  have hsmall : p.eval^[n%4] 1 ≡ 1 [ZMOD 5] := by
    rw [← Nat.mod_add_div n 4, Function.iterate_add_apply, Function.iterate_mul, ha] at h
    have hrep := increment a 5 (dvd_refl 5) (n/4) 1
    have h1 : (fun x : ℤ => x+5*a.eval x)^[n/4] 1 ≡ 1 [ZMOD 5] := by
      apply (hrep.of_dvd (by decide : (5:ℤ) ∣ 5*5)).trans
      rw [Int.modEq_iff_dvd]
      exact ⟨-(n/4:ℕ)*a.eval 1, by push_cast; ring⟩
    exact (iterate_mod p h1 (n%4)).symm.trans h
  have step (k : ℕ) : p.eval^[k] 1 ≡ (2:ℤ)^k [ZMOD 5] := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Function.iterate_succ_apply', pow_succ]
      apply Int.ModEq.trans (b := 2*(p.eval^[k] 1))
      · have one_step (y : ℤ) : p.eval y ≡ 2*y [ZMOD 5] := by
          rw [hp, Int.modEq_iff_dvd]
          simp only [eval_add, eval_mul, eval_ofNat, eval_X]
          exact ⟨-g.eval y, by ring⟩
        exact one_step _
      · simpa [mul_comm] using ih.mul_left 2
  have hv := (step (n%4)).symm.trans hsmall
  have hlt := Nat.mod_lt n (by decide : 0 < 4)
  have hz : n%4 = 0 := by
    rcases (show n%4=0 ∨ n%4=1 ∨ n%4=2 ∨ n%4=3 by omega) with h | h | h | h
    · exact h
    all_goals rw [h] at hv; norm_num [Int.ModEq] at hv
  exact Nat.dvd_of_mod_eq_zero hz

theorem lower0 (p g : ℤ[X]) (hp : p = 2*X+5*g)
    (hb : p.eval^[4] 1 ≡ 6 [ZMOD 25]) (j n : ℕ)
    (h : p.eval^[n] 1 ≡ 1 [ZMOD (5:ℤ)^(j+1)]) : 4*5^j ∣ n := by
  obtain ⟨a, ha⟩ := four_iter p g hp
  rw [ha] at hb
  have ha1 : a.eval 1 ≡ 1 [ZMOD 5] := by
    change (1+5*a.eval 1)%25=6%25 at hb
    change a.eval 1 % 5 = 1 % 5
    omega
  induction j with
  | zero => simpa using fixed4 p g hp n (by simpa using h)
  | succ j ih =>
    have hdiv : (5:ℤ)^(j+1) ∣ 5^(j+1+1) := ⟨5, pow_succ _ _⟩
    obtain ⟨k, hk⟩ := ih (h.of_dvd hdiv)
    obtain ⟨z, hz⟩ := lifted_iterate a j
    let b := a+5*z
    let M : ℤ := 5^(j+1)
    have hM : (5:ℤ) ∣ M := by dsimp [M]; rw [pow_succ]; exact dvd_mul_left _ _
    have h0 : M ≠ 0 := by dsimp [M]; positivity
    have hb1 : b.eval 1 ≡ 1 [ZMOD 5] := by
      apply Int.ModEq.trans (b := a.eval 1) _ ha1
      dsimp [b]
      rw [Int.modEq_iff_dvd]
      simp only [eval_add, eval_mul, eval_ofNat]
      exact ⟨-z.eval 1, by ring⟩
    have hh : (fun x : ℤ => x+M*b.eval x)^[k] 1 ≡ 1 [ZMOD M*5] := by
      rw [hk, Function.iterate_mul, Function.iterate_mul, ha, hz] at h
      simpa only [M, b, pow_succ (5:ℤ) (j+1)] using h
    have hc := (increment b M hM k 1).symm.trans hh
    have hc' : M*((k:ℤ)*b.eval 1) ≡ M*0 [ZMOD M*5] := by
      apply Int.ModEq.add_left_cancel' 1
      convert hc using 1 <;> ring
    have hk' := Int.ModEq.mul_left_cancel' h0 hc'
    have hk5 : (k:ℤ) ≡ 0 [ZMOD 5] :=
      (by simpa using (hb1.mul_left (k:ℤ)).symm : (k:ℤ) ≡ (k:ℤ)*b.eval 1 [ZMOD 5]) |>.trans hk'
    have hd : (5:ℕ) ∣ k := by
      have : (5:ℤ) ∣ (k:ℤ) := by simpa [Int.modEq_iff_dvd] using hk5.symm
      exact_mod_cast this
    obtain ⟨t, ht⟩ := hd
    exact ⟨t, by rw [hk, ht, pow_succ]; ring⟩

end OMA.A395523Lift

namespace A395523

/-- The period here is in the number of iterations, uniformly over all inputs. -/
def temporalPeriod (k t : ℕ) : Prop :=
  ∃ N, ∀ m, N ≤ m → ∀ x : ℕ, Nat.ModEq k (Nat.fib^[m+t] x) (Nat.fib^[m] x)

private def u (r : ℕ) := Nat.fib r % 24

private def stable (r : ℕ) := r = 0 ∨ r = 1 ∨ r = 5 ∨ r = 13 ∨ r = 17

private instance (r : ℕ) : Decidable (stable r) := by unfold stable; infer_instance

set_option maxRecDepth 4096 in
private theorem afterFour (r : Fin 24) : stable (u^[4] r.val) := by
  exact (by decide : ∀ i : Fin 24, stable (u^[4] i.val)) r

private theorem nextStable {r : ℕ} (h : stable r) :
    stable (u r) ∧ u r % 4 = r % 4 ∧ u (u r) = r := by
  rcases h with rfl | rfl | rfl | rfl | rfl <;> decide

private theorem alongStable {r : ℕ} (h : stable r) (i : ℕ) :
    stable (u^[i] r) ∧ (u^[i] r) % 4 = r % 4 := by
  induction i with
  | zero => exact ⟨h,rfl⟩
  | succ i ih =>
    rw [Function.iterate_succ_apply']
    exact ⟨(nextStable ih.1).1, (nextStable ih.1).2.1.trans ih.2⟩

private theorem iterMod24 (hf : ∀ n, Nat.fib n % 24 = Nat.fib (n % 24) % 24)
    (i x : ℕ) : (Nat.fib^[i] x) % 24 = u^[i] (x%24) := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', hf, ih]
    rfl

private theorem evalCong (P : Polynomial ℤ) {q a b : ℤ} (h : a ≡ b [ZMOD q]) :
    P.eval a ≡ P.eval b [ZMOD q] :=
  Int.modEq_of_dvd (h.dvd.trans (Polynomial.sub_dvd_eval_sub b a P))

private theorem intCastEq {n x y : ℕ} :
    (x : ℤ) ≡ y [ZMOD (n : ℤ)] ↔ x ≡ y [MOD n] := by
  rw [Int.modEq_iff_dvd, Nat.modEq_iff_dvd]

private theorem iterTrack {q : ℤ} {a : ℕ} (P : Polynomial ℤ)
    (spec : ∀ n : ℕ, n%4=a → P.eval n ≡ (Nat.fib n : ℤ) [ZMOD q])
    {x : ℕ} {v : ℤ} (hx : v ≡ (x : ℤ) [ZMOD q])
    (same : ∀ i, (Nat.fib^[i] x)%4=a) (i : ℕ) :
    P.eval^[i] v ≡ ((Nat.fib^[i] x : ℕ) : ℤ) [ZMOD q] := by
  induction i with
  | zero => exact hx
  | succ i ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact (evalCong P ih).trans (spec _ (same i))

private theorem periodMultiple {q : ℤ} (P : Polynomial ℤ) {t : ℕ}
    (hu : ∀ x, P.eval^[t] x ≡ x [ZMOD q]) (k : ℕ) (x : ℤ) :
    P.eval^[k*t] x ≡ x [ZMOD q] := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.succ_mul, Nat.add_comm, Function.iterate_add_apply]
    exact (hu _).trans ih

theorem dynamics (hf : ∀ n, Nat.fib n % 24 = Nat.fib (n % 24) % 24)
    (j d : ℕ) (hd : d ∣ 24) (P₀ P₁ : Polynomial ℤ)
    (s₀ : ∀ n : ℕ, n % 4 = 0 → P₀.eval n ≡ (Nat.fib n : ℤ) [ZMOD (5:ℤ)^(j+1)])
    (s₁ : ∀ n : ℕ, n % 4 = 1 → P₁.eval n ≡ (Nat.fib n : ℤ) [ZMOD (5:ℤ)^(j+1)])
    (h₀ : ∀ x, P₀.eval^[4*5^j] x ≡ x [ZMOD (5:ℤ)^(j+1)])
    (h₁ : ∀ x, P₁.eval^[4*5^j] x ≡ x [ZMOD (5:ℤ)^(j+1)])
    (low : ∀ t, P₀.eval^[t] 1 ≡ 1 [ZMOD (5:ℤ)^(j+1)] → 4*5^j ∣ t) :
    temporalPeriod (d*5^(j+1)) (4*5^j) ∧
      ∀ t, temporalPeriod (d*5^(j+1)) t → 4*5^j ∣ t := by
  let q : ℕ := 5^(j+1)
  let T : ℕ := 4*5^j
  have qcast : (q : ℤ) = (5:ℤ)^(j+1) := by simp [q]
  have hco : Nat.Coprime 24 q := (by decide : Nat.Coprime 24 5).pow_right _
  have mod4 {x : ℕ} (hs : stable (x%24)) (i : ℕ) :
      (Nat.fib^[i] x)%4 = (x%24)%4 := by
    have red := iterMod24 hf i x
    have hi := (alongStable hs i).2
    omega
  constructor
  · refine ⟨4, ?_⟩
    intro m hm x
    let y := Nat.fib^[m] x
    have hs : stable (y%24) := by
      obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hm
      change stable ((Nat.fib^[4+k] x)%24)
      rw [iterMod24 hf, Nat.add_comm, Function.iterate_add_apply]
      exact (alongStable (afterFour ⟨_, Nat.mod_lt x (by decide)⟩) k).1
    rw [Nat.add_comm m, Function.iterate_add_apply]
    change Nat.ModEq (d*q) (Nat.fib^[T] y) y
    apply (Nat.modEq_and_modEq_iff_modEq_mul (hco.coprime_dvd_left hd)).mp
    constructor
    · apply Nat.ModEq.of_dvd hd
      change _ % 24 = _
      rw [iterMod24 hf]
      have ht : T = 2 * (2*5^j) := by dsimp [T]; omega
      rw [ht, Function.iterate_mul]
      exact Function.iterate_fixed (f := u^[2]) (nextStable hs).2.2 _
    · apply intCastEq.mp
      rw [qcast]
      have ha : (y%24)%4 = 0 ∨ (y%24)%4 = 1 := by
        rcases hs with h | h | h | h | h <;> rw [h] <;> decide
      rcases ha with ha | ha
      · exact (iterTrack P₀ s₀ (Int.ModEq.refl _) (fun i => (mod4 hs i).trans ha) T).symm.trans (h₀ _)
      · exact (iterTrack P₁ s₁ (Int.ModEq.refl _) (fun i => (mod4 hs i).trans ha) T).symm.trans (h₁ _)
  · rintro t ⟨N, hp⟩
    let w := Nat.chineseRemainder hco 0 1
    let x := w.val
    have hx0 : x%24=0 := w.property.1
    have hs : stable (x%24) := Or.inl hx0
    have hx1 : (1:ℤ) ≡ (x:ℤ) [ZMOD (5:ℤ)^(j+1)] := by
      rw [← qcast]
      exact intCastEq.mpr w.property.2.symm
    have htrack := iterTrack P₀ s₀ hx1 (fun i => (mod4 hs i).trans (by rw [hx0]))
    let M := T*(N+1)
    have hpos : 0 < T := by dsimp [T]; positivity
    have hm : N ≤ M := by
      dsimp [M]
      have h := Nat.mul_le_mul_right (N+1) (show 1 ≤ T by omega)
      omega
    have hfix (v:ℤ) : P₀.eval^[M] v ≡ v [ZMOD (5:ℤ)^(j+1)] := by
      dsimp [M]
      rw [Nat.mul_comm]
      exact periodMultiple P₀ h₀ _ _
    have he := (hp M hm x).of_mul_left d
    have he' := intCastEq.mpr he
    change _ ≡ _ [ZMOD (q:ℤ)] at he'
    rw [qcast] at he'
    have htail := (htrack (M+t)).trans (he'.trans (htrack M).symm)
    rw [Function.iterate_add_apply] at htail
    exact low t ((hfix _).symm.trans (htail.trans (hfix 1)))

end A395523

namespace A395523

private theorem castIter (i x : ℕ) :
    Int.fib^[i] (x : ℤ) = ((Nat.fib^[i] x : ℕ) : ℤ) := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, Int.fib_natCast]

private lemma negativeEven (x : ℕ) (h : x % 2 = 0) :
    Int.fib (-(x : ℤ)) = -(Nat.fib x : ℤ) := by
  have he : Even (x : ℤ) := ⟨(x/2:ℕ), by omega⟩
  rw [Int.fib_neg, if_pos he, Int.fib_natCast]

private lemma negativeOdd (x : ℕ) (h : x % 2 = 1) :
    Int.fib (-(x : ℤ)) = (Nat.fib x : ℤ) := by
  have ho : ¬Even (x : ℤ) := by rintro ⟨i, hi⟩; omega
  rw [Int.fib_neg, if_neg ho, Int.fib_natCast]

private def step24 (a : ℕ) := Nat.fib a % 24

private theorem staysTwelve (x : ℕ) (hx : x % 12 = 0) : (Nat.fib x)%12 = 0 := by
  have h : x%24=0 ∨ x%24=12 := by omega
  have h24 := fib_mod24 x
  have hz : (Nat.fib x)%24 = 0 := by
    rcases h with h|h <;> rw [h24, h] <;> decide
  omega

private theorem signAtTwelve (i x : ℕ) (hx : x % 12 = 0) :
    Int.fib^[i] (-(x:ℤ)) = -((Nat.fib^[i] x : ℕ) : ℤ) := by
  induction i generalizing x with
  | zero => rfl
  | succ i ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, negativeEven x (by omega)]
    exact ih _ (staysTwelve _ hx)

set_option maxRecDepth 4096 in
private theorem oddByTwo (x : ℕ) (h : x%12 ≠ 0) :
    x%2=1 ∨ (Nat.fib x)%2=1 ∨ (Nat.fib (Nat.fib x))%2=1 := by
  have tab : ∀ r : Fin 24, r.val%12 ≠ 0 →
      r.val%2=1 ∨ step24 r.val %2=1 ∨ step24 (step24 r.val) %2=1 := by decide
  have hh := tab ⟨x%24, Nat.mod_lt _ (by decide)⟩
  change (x%24)%12 ≠ 0 → _ at hh
  have hr := hh (by omega)
  have h1 : (Nat.fib x)%24 = step24 (x%24) := fib_mod24 x
  have h2 : (Nat.fib (Nat.fib x))%24 = step24 (step24 (x%24)) := by
    rw [fib_mod24 (Nat.fib x), h1]
    rfl
  change (x%24)%2=1 ∨ step24 (x%24) %2=1 ∨ step24 (step24 (x%24))%2=1 at hr
  omega

private theorem signAfterThree (x : ℕ) (hx : x%12 ≠ 0) :
    Int.fib^[3] (-(x:ℤ)) = ((Nat.fib^[3] x : ℕ) : ℤ) := by
  change Int.fib (Int.fib (Int.fib (-(x:ℤ)))) = ((Nat.fib (Nat.fib (Nat.fib x)):ℕ):ℤ)
  by_cases e : x%2=0
  · rw [negativeEven _ e]
    by_cases e' : (Nat.fib x)%2=0
    · rw [negativeEven _ e', negativeOdd _ (by rcases oddByTwo x hx with h|h|h <;> omega)]
    · rw [negativeOdd _ (by omega), Int.fib_natCast]
  · rw [negativeOdd _ (by omega), Int.fib_natCast, Int.fib_natCast]

private theorem signOffTwelve (m x : ℕ) (hm : 3 ≤ m) (hx : x%12 ≠ 0) :
    Int.fib^[m] (-(x:ℤ)) = ((Nat.fib^[m] x : ℕ) : ℤ) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm
  rw [Nat.add_comm 3, Function.iterate_add_apply, Function.iterate_add_apply, signAfterThree x hx,
    castIter]

private theorem castEq {k a b : ℕ} :
    (a : ℤ) ≡ b [ZMOD (k : ℤ)] ↔ a ≡ b [MOD k] := by
  rw [Int.modEq_iff_dvd, Nat.modEq_iff_dvd]

theorem signed_iff (k t : ℕ) : OMA.S_oeis_a395523.eventualPeriod k t ↔ temporalPeriod k t := by
  constructor
  · rintro ⟨N,hN⟩
    refine ⟨N, fun m hm x => castEq.mp ?_⟩
    simpa only [castIter] using hN m hm (x:ℤ)
  · rintro ⟨N,hN⟩
    refine ⟨max 3 N, ?_⟩
    intro m hm x
    obtain ⟨n, h|h⟩ := x.eq_nat_or_neg
    · rw [h, castIter, castIter]
      exact castEq.mpr (hN m (by omega) n)
    · rw [h]
      have hc := castEq.mpr (hN m (by omega) n)
      by_cases hn : n%12=0
      · rw [signAtTwelve _ _ hn, signAtTwelve _ _ hn]
        exact hc.neg
      · rw [signOffTwelve _ _ (by omega) hn, signOffTwelve _ _ (by omega) hn]
        exact hc

end A395523

namespace A395523

open Polynomial OMA.S_oeis_a395523

theorem verifiedSecondConjecture : conjectureTwo := by
  intro d e hd he
  obtain ⟨j, rfl⟩ : ∃ j, e = j+1 := ⟨e-1, by omega⟩
  obtain ⟨G, hz⟩ := OMA.A395523Branch.branch_zero (j+2)
  obtain ⟨H, ho⟩ := OMA.A395523Branch.branch_one (j+1)
  let P : Polynomial ℤ := 2*X+5*G
  let R : Polynomial ℤ := X+5*H
  have hlarge : (5:ℤ)^(j+1) ∣ (5:ℤ)^(j+2) := pow_dvd_pow _ (by omega)
  have hsmall : (25:ℤ) ∣ (5:ℤ)^(j+2) := by
    change (5:ℤ)^2 ∣ (5:ℤ)^(j+2)
    exact pow_dvd_pow _ (by omega)
  have hb : P.eval^[4] 1 ≡ 6 [ZMOD 25] :=
    sample P (fun n hn => (hz n hn).of_dvd hsmall)
  obtain ⟨period, least⟩ := dynamics fib_mod24 j d hd P R
    (fun n hn => (hz n hn).of_dvd hlarge) ho
    (OMA.A395523Lift.upper0 P G rfl j) (OMA.A395523Lift.upper1 R H rfl j)
    (OMA.A395523Lift.lower0 P G rfl hb j)
  change 0 < 4*5^j ∧ eventualPeriod _ (4*5^j) ∧ _
  refine ⟨by positivity, (signed_iff _ _).2 period, ?_⟩
  intro t ht hp
  exact Nat.le_of_dvd ht (least t ((signed_iff _ _).1 hp))

end A395523

namespace A395523C1

noncomputable def rank (n : ℕ) := sInf {t : ℕ | 0 < t ∧ n ∣ Nat.fib t}

theorem rank_spec {n : ℕ} (h : ∃ t, 0 < t ∧ n ∣ Nat.fib t) :
    0 < rank n ∧ n ∣ Nat.fib (rank n) :=
  Nat.sInf_mem (s := {t : ℕ | 0 < t ∧ n ∣ Nat.fib t}) h

theorem rank_nat {n : ℕ} (h : ∃ t, 0 < t ∧ n ∣ Nat.fib t) (x : ℕ) :
    n ∣ Nat.fib x ↔ rank n ∣ x := by
  obtain ⟨hr, hd⟩ := rank_spec h
  constructor
  · intro hx
    have he : 0 < (rank n).gcd x ∧ n ∣ Nat.fib ((rank n).gcd x) :=
      ⟨Nat.gcd_pos_of_pos_left x hr, by rw [Nat.fib_gcd]; exact Nat.dvd_gcd hd hx⟩
    have hl : rank n ≤ (rank n).gcd x :=
      Nat.sInf_le (s := {t : ℕ | 0 < t ∧ n ∣ Nat.fib t}) he
    have eq := le_antisymm (Nat.gcd_le_left x hr) hl
    exact eq ▸ Nat.gcd_dvd_right (rank n) x
  · exact fun hx => hd.trans (Nat.fib_dvd _ _ hx)

theorem rank_signed {n : ℕ} (h : ∃ t, 0 < t ∧ n ∣ Nat.fib t) (x : ℤ) :
    (n:ℤ) ∣ Int.fib x ↔ (rank n : ℤ) ∣ x := by
  obtain ⟨k, rfl|rfl⟩ := x.eq_nat_or_neg
  · simpa [Int.natCast_dvd_natCast] using rank_nat h k
  · rw [Int.fib_neg]
    split <;> simp only [Int.fib_natCast, dvd_neg, Int.natCast_dvd_natCast] <;> exact rank_nat h k

theorem zero_index_four {n r : ℕ} (hd : n ∣ Nat.fib r) :
    Nat.ModEq n (Nat.fib (4*r)) 0 ∧ Nat.ModEq n (Nat.fib (4*r+1)) 1 := by
  have hz (t : ℕ) : (Nat.fib (t*r) : ℤ) ≡ 0 [ZMOD (n:ℤ)] := by
    apply Int.modEq_zero_iff_dvd.mpr
    exact_mod_cast hd.trans (Nat.fib_dvd _ _ (dvd_mul_left r t))
  have h0 : (Nat.fib r : ℤ) ≡ 0 [ZMOD (n:ℤ)] := by simpa using hz 1
  have hc := Int.fib_succ_mul_fib_pred_sub_fib_sq (r+1 : ℤ)
  have hc' : (Nat.fib (r+2):ℤ) * Nat.fib r - (Nat.fib (r+1):ℤ)^2 = (-1:ℤ)^(r+1) := by
    rw [show (r:ℤ)+1+1=((r+2:ℕ):ℤ) by omega, add_sub_cancel_right,
      show (r:ℤ)+1=((r+1:ℕ):ℤ) by omega] at hc
    simpa only [Int.fib_natCast, Int.natAbs_natCast] using hc
  have hs : (-1:ℤ)^(r+1) ≡ -(Nat.fib (r+1):ℤ)^2 [ZMOD (n:ℤ)] := by
    rw [← hc']
    simpa using ((Int.ModEq.refl (Nat.fib (r+2):ℤ)).mul h0).sub (Int.ModEq.refl ((Nat.fib (r+1):ℤ)^2))
  have hfour : (Nat.fib (r+1):ℤ)^4 ≡ 1 [ZMOD (n:ℤ)] := by
    have hh := (hs.pow 2).symm
    rw [neg_sq, ← pow_mul, ← pow_mul, Nat.mul_comm (r+1), pow_mul] at hh
    simpa [← pow_mul] using hh
  have dbl (u : ℕ) (hu : (Nat.fib u:ℤ) ≡ 0 [ZMOD (n:ℤ)]) :
      (Nat.fib (2*u+1):ℤ) ≡ (Nat.fib (u+1):ℤ)^2 [ZMOD (n:ℤ)] := by
    rw [Nat.fib_two_mul_add_one]
    push_cast
    simpa using (Int.ModEq.refl ((Nat.fib (u+1):ℤ)^2)).add (hu.pow 2)
  refine ⟨Nat.modEq_zero_iff_dvd.mpr (hd.trans (Nat.fib_dvd _ _ (dvd_mul_left r 4))), ?_⟩
  apply Int.natCast_modEq_iff.mp
  rw [show 4*r=2*(2*r) by omega]
  have final := (dbl (2*r) (hz 2)).trans ((dbl r h0).pow 2)
  rw [← pow_mul] at final
  exact final.trans hfour

end A395523C1

namespace A395523C1

open OMA.S_oeis_a395523 Function
open scoped QuadraticAlgebra

private def step (n : ℕ) (v : ZMod n × ZMod n) := (v.2, v.1+v.2)
private def orig (n : ℕ) : ZMod n × ZMod n := (0,1)

private theorem step_iterate (n t : ℕ) :
    (step n)^[t] (orig n) = ((Nat.fib t : ZMod n),(Nat.fib (t+1) : ZMod n)) := by
  induction t with
  | zero => simp [orig]
  | succ t ih =>
    rw [Function.iterate_succ_apply', ih]
    simp [step, Nat.fib_add_two]

private theorem periodic_iff (n t : ℕ) : IsPeriodicPt (step n) t (orig n) ↔
    Nat.ModEq n (Nat.fib t) 0 ∧ Nat.ModEq n (Nat.fib (t+1)) 1 := by
  change (step n)^[t] (orig n) = _ ↔ _
  rw [step_iterate, ← ZMod.natCast_eq_natCast_iff, ← ZMod.natCast_eq_natCast_iff]
  simp [orig, Prod.ext_iff]

private theorem step_inj (n : ℕ) : Injective (step n) := by
  rintro ⟨a,b⟩ ⟨c,d⟩ h
  simp only [step, Prod.mk.injEq] at h ⊢
  exact ⟨add_right_cancel (h.2.trans (by rw [h.1])),h.1⟩

private theorem pisano_eq_min {n : ℕ} (hn : 0 < n) :
    pisano n = minimalPeriod (step n) (orig n) := by
  let : NeZero n := ⟨hn.ne'⟩
  have hp := minimalPeriod_pos_of_mem_periodicPts ((step_inj n).mem_periodicPts (orig n))
  have h := (periodic_iff n _).mp (isPeriodicPt_minimalPeriod (step n) (orig n))
  let s := {t : ℕ | 0 < t ∧ Nat.fib t % n = 0 ∧ Nat.fib (t+1) % n = 1 % n}
  have hm : minimalPeriod (step n) (orig n) ∈ s := ⟨hp, by simpa [Nat.ModEq] using h.1,h.2⟩
  have hs := Nat.sInf_mem (show s.Nonempty from ⟨_,hm⟩)
  apply Nat.le_antisymm (Nat.sInf_le hm)
  apply IsPeriodicPt.minimalPeriod_le hs.1
  exact (periodic_iff _ _).mpr ⟨by simpa [Nat.ModEq] using hs.2.1,hs.2.2⟩

theorem pisano_pos {n : ℕ} (hn : 0<n) : 0<pisano n := by
  let : NeZero n := ⟨hn.ne'⟩
  rw [pisano_eq_min hn]
  exact minimalPeriod_pos_of_mem_periodicPts ((step_inj n).mem_periodicPts (orig n))

theorem pisano_dvd_iff {n t : ℕ} (hn : 0<n) : pisano n ∣ t ↔
    Nat.ModEq n (Nat.fib t) 0 ∧ Nat.ModEq n (Nat.fib (t+1)) 1 := by
  rw [pisano_eq_min hn, ← isPeriodicPt_iff_minimalPeriod_dvd, periodic_iff]

theorem pisano_mono_dvd {m n : ℕ} (hn : 0<n) (hmn : m∣n) (hm : 0<m) : pisano m ∣ pisano n := by
  obtain ⟨h₁,h₂⟩ := (pisano_dvd_iff hn).mp (dvd_refl _)
  exact (pisano_dvd_iff hm).mpr ⟨h₁.of_dvd hmn,h₂.of_dvd hmn⟩

theorem pisano_lcm {m n : ℕ} (hm : 0<m) (hn : 0<n) :
    pisano (m.lcm n) = (pisano m).lcm (pisano n) := by
  have hl := Nat.lcm_pos hm hn
  apply Nat.dvd_antisymm _ (Nat.lcm_dvd (pisano_mono_dvd hl (Nat.dvd_lcm_left ..) hm)
      (pisano_mono_dvd hl (Nat.dvd_lcm_right ..) hn))
  apply (pisano_dvd_iff hl).mpr
  obtain ⟨h₁,h₂⟩ := (pisano_dvd_iff hm).mp (Nat.dvd_lcm_left (pisano m) (pisano n))
  obtain ⟨h₃,h₄⟩ := (pisano_dvd_iff hn).mp (Nat.dvd_lcm_right (pisano m) (pisano n))
  simp only [Nat.modEq_iff_dvd, Int.natCast_dvd] at *
  exact ⟨Nat.lcm_dvd h₁ h₃, Nat.lcm_dvd h₂ h₄⟩

abbrev FibAlg (R : Type*) [CommRing R] := QuadraticAlgebra R (1 : R) 1

theorem omega_coords {R : Type*} [CommRing R] (t : ℕ) :
    ((QuadraticAlgebra.omega : FibAlg R)^t).im = (Nat.fib t : R) ∧
    ((QuadraticAlgebra.omega : FibAlg R)^t).re + ((QuadraticAlgebra.omega : FibAlg R)^t).im =
      (Nat.fib (t+1) : R) := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [pow_succ]
    simp only [QuadraticAlgebra.im_mul, QuadraticAlgebra.omega_re, QuadraticAlgebra.omega_im,
      QuadraticAlgebra.re_mul, mul_one, one_mul, mul_zero, zero_add, add_zero]
    exact ⟨ih.2, by rw [show t.succ+1=t+2 by omega,Nat.fib_add_two,Nat.cast_add,←ih.2,←ih.1]⟩

theorem pisano_dvd_iff_pow {n t : ℕ} (hn : 0<n) :
    pisano n ∣ t ↔ (QuadraticAlgebra.omega : FibAlg (ZMod n))^t = 1 := by
  rw [pisano_dvd_iff hn, ← ZMod.natCast_eq_natCast_iff, ← ZMod.natCast_eq_natCast_iff]
  obtain ⟨h₁,h₂⟩ := omega_coords (R := ZMod n) t
  rw [←h₁,←h₂,Nat.cast_one,Nat.cast_zero]
  constructor
  · rintro ⟨a,b⟩
    rw [a, add_zero] at b
    exact QuadraticAlgebra.ext b a
  · intro h; simp [h]

theorem pisano_prime_dvd {p : ℕ} (hp : p.Prime) (h5 : 5<p) :
    pisano p ∣ (p-1)*(p+1) := by
  let : Fact p.Prime := ⟨hp⟩
  let R := FibAlg (ZMod p)
  let : CharP R p := charP_of_injective_algebraMap
    (QuadraticAlgebra.algebraMap_injective (a:=1) (b:=1) (R:=ZMod p)) p
  let w : R := QuadraticAlgebra.omega
  let B : R := 2*w-1
  have hw : w*w = 1+w := by
    dsimp [w,R]; simp [QuadraticAlgebra.omega_mul_omega_eq_algebraMap]
  have hB : B^2=5 := by dsimp [B]; linear_combination 4 * hw
  let σ := frobenius R p
  have hφ5 : (5 : R)^(p-1)=1 := by
    have hv : (5 : ZMod p) ≠ 0 := by
      change ((5:ℕ):ZMod p) ≠ 0
      rw [Ne, ZMod.natCast_eq_zero_iff]
      exact Nat.not_dvd_of_pos_of_lt (by decide) h5
    simpa only [map_pow,map_one,map_ofNat] using congrArg (algebraMap (ZMod p) R) (ZMod.pow_card_sub_one_eq_one hv)
  have hodd := hp.odd_of_ne_two (by omega)
  obtain ⟨k,hk⟩ := hodd
  have hexp : p*p = (2*(p-1))*(k+1)+1 := by
    rw [hk]; simp; ring
  have hB' : σ (σ B) = B := by
    change (B^p)^p=B
    rw [←pow_mul,hexp,pow_succ,pow_mul,pow_mul,hB,hφ5,one_pow,one_mul]
  have hw' : σ (σ w) = w := by
    have h₂ : IsUnit (2:R) := by
      have hn : (2:ZMod p) ≠ 0 := by
        change ((2:ℕ):ZMod p) ≠ 0
        rw [Ne, ZMod.natCast_eq_zero_iff]
        exact Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
      simpa only [map_ofNat] using (isUnit_iff_ne_zero.mpr hn).map (algebraMap (ZMod p) R)
    apply h₂.mul_left_cancel
    dsimp only [B] at hB'
    simpa only [map_sub,map_mul,map_ofNat,map_one,sub_left_inj] using hB'
  have hunit : IsUnit w := ⟨⟨w,w-1, by linear_combination hw, by linear_combination hw⟩,rfl⟩
  apply (pisano_dvd_iff_pow hp.pos).mpr
  change w^((p-1)*(p+1))=1
  apply hunit.mul_right_cancel
  rw [one_mul, ←pow_succ]
  have he : (p-1)*(p+1)+1 = p*p := by rw [hk]; simp; ring
  rw [he,pow_mul]; exact hw'

private theorem lift_witness {m t : ℕ} (hm : 0<m) : pisano m ∣ t ↔
    ∃ z : FibAlg ℤ, (QuadraticAlgebra.omega : FibAlg ℤ)^t=1+(m: FibAlg ℤ)*z := by
  rw [pisano_dvd_iff hm]
  obtain ⟨him,hre⟩ := omega_coords (R:=ℤ) t
  simp only [Nat.modEq_iff_dvd, Nat.cast_zero,Nat.cast_one,zero_sub]
  constructor
  · rintro ⟨⟨i,hi⟩,⟨j,hj⟩⟩
    use ⟨i-j,-i⟩
    ext <;> simp
    · linear_combination hre - him - hj + hi
    · linear_combination him - hi
  · rintro ⟨z,hz⟩
    rw [hz] at him hre
    simp [QuadraticAlgebra.re_mul,QuadraticAlgebra.im_mul] at him hre
    exact ⟨⟨-z.im, by linear_combination him⟩,
      ⟨-(z.re+z.im), by linear_combination hre⟩⟩

theorem pisano_power_bound {p t : ℕ} (hp : 0<p) (ht : pisano p ∣ t) (k : ℕ) :
    pisano (p^(k+1)) ∣ t*p^k := by
  induction k with
  | zero => simpa using ht
  | succ k ih =>
    obtain ⟨z, hz⟩ := (lift_witness (pow_pos hp _) ).mp ih
    apply (lift_witness (pow_pos hp _) ).mpr
    let P := (Polynomial.X : Polynomial (FibAlg ℤ)) ^ p
    let h : FibAlg ℤ := p^(k+1)
    obtain ⟨c,hc⟩ := P.exists_mul_sq_add_linear_part_eq_eval_add 1 (h*z)
    simp [P,Polynomial.derivative_X_pow] at hc
    refine ⟨z + c*(p:FibAlg ℤ)^k*z^2, ?_⟩
    rw [show t*p^(k+1)=(t*p^k)*p by rw [pow_succ]; ring, pow_mul,hz,Nat.cast_pow]
    change (1+h*z)^p = _
    rw [← hc]
    norm_cast at *
    simp only [h,Nat.cast_pow,Nat.cast_mul,pow_succ]
    ring

theorem terminal_closed (e : ℕ) : pisano (24*5^e) ∣ 24*5^e := by
  have h24 : pisano 24 ∣ 24 := (pisano_dvd_iff (by decide)).mpr (by decide)
  have h5 : pisano 5 ∣ 20 := (pisano_dvd_iff (by decide)).mpr (by decide)
  have hcop := (show Nat.Coprime 24 5 by decide).pow_right e
  rw [←hcop.lcm_eq_mul, pisano_lcm (by decide) (by positivity),hcop.lcm_eq_mul]
  apply Nat.lcm_dvd (h24.trans (dvd_mul_right ..))
  cases e with
  | zero =>
    have h : pisano 1 ∣ 1 := (pisano_dvd_iff (by decide)).mpr (by decide)
    simpa using h.trans (show 1∣24 by decide)
  | succ k =>
    apply (pisano_power_bound (by decide) h5 k).trans
    exact ⟨6, by rw [pow_succ]; ring⟩

theorem iter_pisano_pos {n : ℕ} (hn : 0<n) (h : ℕ) : 0<pisano^[h] n := by
  induction h with
  | zero => exact hn
  | succ h ih => rw [iterate_succ_apply']; exact pisano_pos ih

theorem iter_pisano_dvd {m n : ℕ} (hm : 0<m) (hn : 0<n) (h : m∣n) (k : ℕ) :
    pisano^[k] m ∣ pisano^[k] n := by
  induction k with
  | zero => exact h
  | succ k ih =>
    rw [iterate_succ_apply',iterate_succ_apply']
    exact pisano_mono_dvd (iter_pisano_pos hn _) ih (iter_pisano_pos hm _)

private theorem iter_lcm {m n : ℕ} (hm : 0<m) (hn : 0<n) (k : ℕ) :
    pisano^[k] (m.lcm n) = (pisano^[k] m).lcm (pisano^[k] n) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [iterate_succ_apply',ih,pisano_lcm (iter_pisano_pos hm _) (iter_pisano_pos hn _)]

theorem terminal_extend {n e : ℕ} (hn : 0<n) (h : n ∣ 24*5^e) (k : ℕ) :
    pisano^[k] n ∣ 24*5^e := by
  induction k with
  | zero => exact h
  | succ k ih =>
    rw [iterate_succ_apply']
    exact (pisano_mono_dvd (by positivity) ih (iter_pisano_pos hn _)).trans (terminal_closed e)

def TowerGood (n : ℕ) := ∃ k e : ℕ, pisano^[k] n ∣ 24*5^e

private theorem good_base {n e : ℕ} (h : n ∣ 24*5^e) : TowerGood n := ⟨0,e,h⟩

private theorem good_dvd {m n : ℕ} (hm : 0<m) (hn : 0<n) (h : m∣n) (hg : TowerGood n) :
    TowerGood m := by
  obtain ⟨k,e,hk⟩ := hg
  exact ⟨k,e,(iter_pisano_dvd hm hn h k).trans hk⟩

private theorem good_prev {n : ℕ} (h : TowerGood (pisano n)) : TowerGood n := by
  obtain ⟨k,e,hk⟩ := h
  exact ⟨k+1,e,by rwa [iterate_succ_apply]⟩

private theorem good_lcm {m n : ℕ} (hm : 0<m) (hn : 0<n) (gm : TowerGood m) (gn : TowerGood n) :
    TowerGood (m.lcm n) := by
  obtain ⟨a,b,hab⟩ := gm
  obtain ⟨c,d,hcd⟩ := gn
  use a+c,b+d
  rw [iter_lcm hm hn]
  apply Nat.lcm_dvd
  · rw [Nat.add_comm a c,iterate_add_apply]
    apply (terminal_extend (iter_pisano_pos hm _) hab c).trans
    exact ⟨5^d, by rw [pow_add]; ring⟩
  · rw [iterate_add_apply]
    apply (terminal_extend (iter_pisano_pos hn _) hcd a).trans
    exact ⟨5^b, by rw [pow_add]; ring⟩

private theorem good_coprime {a b : ℕ} (ha : 0<a) (hb : 0<b) (hc : Nat.Coprime a b)
    (ga : TowerGood a) (gb : TowerGood b) : TowerGood (a*b) := by
  rw [←hc.lcm_eq_mul]; exact good_lcm ha hb ga gb

private theorem good_prime_powers_of_bound {p b : ℕ} (hp : p.Prime) (hb : 0<b)
    (hcop : Nat.Coprime p b) (hbound : pisano p ∣ b) (hgood : TowerGood b)
    (k : ℕ) : TowerGood (p^k) := by
  induction k with
  | zero => exact good_base (e:=0) (by simp)
  | succ k ih =>
    apply good_prev
    apply good_dvd (pisano_pos (pow_pos hp.pos _)) (Nat.mul_pos hb (pow_pos hp.pos _))
      (pisano_power_bound hp.pos hbound k)
    exact good_coprime hb (pow_pos hp.pos _) (hcop.symm.pow_right k) hgood ih

private theorem good_from_factors {n : ℕ} (hn : 0<n)
    (h : ∀ p : ℕ, p.Prime → p∣n → ∀ k : ℕ, TowerGood (p^k)) : TowerGood n := by
  induction n using Nat.recOnPrimeCoprime with
  | zero => omega
  | prime_pow p k hp =>
    cases k with
    | zero => exact good_base (e:=0) (by simp)
    | succ k => exact h p hp (by rw [pow_succ]; exact dvd_mul_left ..) _
  | coprime a b ha hb hc ia ib =>
    apply good_coprime (by omega) (by omega) hc
    · exact ia (by omega) (fun p hp hd => h p hp (hd.trans (dvd_mul_right ..)))
    · exact ib (by omega) (fun p hp hd => h p hp (hd.trans (dvd_mul_left ..)))

private theorem good_prime (p : ℕ) (hp : p.Prime) (k : ℕ) : TowerGood (p^k) := by
  induction p using Nat.strong_induction_on generalizing k with
  | h p ih =>
    by_cases h2 : p=2
    · subst p
      exact good_prime_powers_of_bound hp (b:=3) (by decide) (by decide)
        ((pisano_dvd_iff (by decide)).mpr (by decide)) (good_base (e:=0) (by decide)) k
    by_cases h3 : p=3
    · subst p
      exact good_prime_powers_of_bound hp (b:=8) (by decide) (by decide)
        ((pisano_dvd_iff (by decide)).mpr (by decide)) (good_base (e:=0) (by decide)) k
    by_cases h5 : p=5
    · subst p; exact good_base (dvd_mul_left ..)
    have hgt : 5<p := by
      have := hp.two_le
      obtain ⟨v,hv⟩ := hp.odd_of_ne_two h2
      omega
    have hless : ∀ q : ℕ, q.Prime → q∣(p-1)*(p+1) → q<p := by
      intro q hq hd
      rcases hq.dvd_mul.mp hd with h | h
      · have := Nat.le_of_dvd (show 0<p-1 by omega) h; omega
      · obtain ⟨v,hv⟩ := hp.odd_of_ne_two h2
        have h' : p+1=2*(v+1) := by omega
        rw [h'] at h
        rcases hq.dvd_mul.mp h with small | small
        · have := Nat.le_of_dvd (show 0<2 by decide) small; omega
        · have := Nat.le_of_dvd (Nat.succ_pos v) small; omega
    have hcop : Nat.Coprime p ((p-1)*(p+1)) :=
      hp.coprime_iff_not_dvd.mpr (fun h => (Nat.lt_irrefl p) (hless p hp h))
    have hpos : 0<(p-1)*(p+1) := Nat.mul_pos (by omega) (by omega)
    exact good_prime_powers_of_bound hp hpos hcop (pisano_prime_dvd hp hgt)
      (good_from_factors hpos (fun q hq hq' k => ih q (hless q hq hq') hq k)) k

theorem tower_exists {n : ℕ} (hn : 0<n) : ∃ h e : ℕ, pisano^[h] n ∣ 24*5^e :=
  good_from_factors hn (fun p hp _ k => good_prime p hp k)

end A395523C1

namespace A395523C1

open OMA.S_oeis_a395523

theorem oneTransfer {n p : ℕ} (h0 : Nat.fib p ≡ 0 [MOD n])
    (h1 : Nat.fib (p+1) ≡ 1 [MOD n]) {x y : ℤ} (he : x ≡ y [ZMOD (p:ℤ)]) :
    Int.fib x ≡ Int.fib y [ZMOD (n:ℤ)] := by
  have h0' : Int.fib (p:ℤ) ≡ 0 [ZMOD (n:ℤ)] := Int.natCast_modEq_iff.mpr h0
  have h1' : Int.fib ((p:ℤ)+1) ≡ 1 [ZMOD (n:ℤ)] := Int.natCast_modEq_iff.mpr h1
  have per : Function.Periodic (fun v : ℤ => Int.fib v % (n:ℤ)) (p:ℤ) := by
    intro a
    change Int.fib (a+p) ≡ Int.fib a [ZMOD (n:ℤ)]
    rw [Int.fib_add]
    simpa using ((Int.ModEq.refl (Int.fib (a-1))).mul h0').add ((Int.ModEq.refl (Int.fib a)).mul h1')
  obtain ⟨z,hz⟩ := Int.modEq_iff_dvd.mp he
  have hy : y=x+z*p := by linear_combination hz
  rw [hy]
  exact (per.int_mul z x).symm

def towerEnds (n D : ℕ) : Prop := ∃ h : ℕ, pisano^[h] n ∣ D

theorem transferIter (hpos : ∀ n, 0<n → 0<pisano n)
    (hret : ∀ n, 0<n → Nat.ModEq n (Nat.fib (pisano n)) 0 ∧
      Nat.ModEq n (Nat.fib (pisano n+1)) 1) (h : ℕ) (n : ℕ) (hn : 0<n) {x y : ℤ}
    (he : x ≡ y [ZMOD ((pisano^[h] n : ℕ):ℤ)]) :
    Int.fib^[h] x ≡ Int.fib^[h] y [ZMOD (n:ℤ)] := by
  induction h generalizing n with
  | zero => exact he
  | succ h ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply']
    exact oneTransfer (hret n hn).1 (hret n hn).2 (ih (pisano n) (hpos n hn) he)

theorem fromTerminal (hpos : ∀ n, 0<n → 0<pisano n)
    (hret : ∀ n, 0<n → Nat.ModEq n (Nat.fib (pisano n)) 0 ∧
      Nat.ModEq n (Nat.fib (pisano n+1)) 1) {n D : ℕ} (hn : 0<n) (h : towerEnds n D) :
    ∃ l : ℕ, ∀ x y : ℤ, x ≡ y [ZMOD (D:ℤ)] → Int.fib^[l] x ≡ Int.fib^[l] y [ZMOD (n:ℤ)] := by
  obtain ⟨l,hl⟩ := h
  exact ⟨l, fun x y hxy => transferIter hpos hret l n hn (hxy.of_dvd (Int.ofNat_dvd.mpr hl))⟩

theorem periodDown {n D t : ℕ}
    (h : ∃ l : ℕ, ∀ x y : ℤ, x ≡ y [ZMOD (D:ℤ)] → Int.fib^[l] x ≡ Int.fib^[l] y [ZMOD (n:ℤ)])
    (period : eventualPeriod D t) : eventualPeriod n t := by
  obtain ⟨l,hl⟩ := h
  obtain ⟨N,hN⟩ := period
  refine ⟨N+l, ?_⟩
  intro m hm x
  obtain ⟨b,hb⟩ : ∃ b, m=l+b := ⟨m-l, by omega⟩
  have h' := hl _ _ (hN b (by omega) x)
  simpa only [hb, Nat.add_assoc, Function.iterate_add_apply] using h'

end A395523C1

namespace A395523C1
open OMA.S_oeis_a395523 Function

theorem pisano_one : pisano 1 = 1 := Nat.dvd_one.mp
  ((pisano_dvd_iff (by decide)).mpr (by decide))

theorem pisano_nonexceptional {n : ℕ} (hn : 1<n) :
    1<pisano n ∧ pisano n≠2 ∧ pisano n≠4 := by
  have hp := pisano_pos (Nat.zero_lt_of_lt hn)
  obtain ⟨ha,hb⟩ := (pisano_dvd_iff (Nat.zero_lt_of_lt hn)).mp (dvd_refl _)
  have h₁ : ¬ n∣1 := fun hd => by have := Nat.le_of_dvd (by decide) hd; omega
  have h₁' : pisano n ≠ 1 := by
    intro h
    rw [h,Nat.fib_one,Nat.modEq_zero_iff_dvd] at ha
    exact h₁ ha
  refine ⟨by omega, ?_, ?_⟩
  · intro h
    rw [h, Nat.fib_two,Nat.modEq_zero_iff_dvd] at ha
    exact h₁ ha
  · intro h
    rw [h, show Nat.fib 4=3 by decide,Nat.modEq_zero_iff_dvd] at ha
    rw [h, show Nat.fib (4+1)=5 by decide,Nat.modEq_iff_dvd] at hb
    have hd : (n:ℤ) ∣ 3 := by exact_mod_cast ha
    have hb' : (n:ℤ) ∣ 4 := by simpa using (dvd_neg.mpr hb)
    have : (n:ℤ) ∣ 1 := (show (n:ℤ) ∣ 4-3 from dvd_sub hb' hd)
    apply h₁
    exact Int.natCast_dvd_natCast.mp this

theorem pisano_two : pisano 2 = 3 := by
  have h : pisano 2 ∣ 3 := (pisano_dvd_iff (by decide)).mpr (by decide)
  rcases (Nat.dvd_prime (by decide : Nat.Prime 3)).mp h with k | k
  · have hp := (pisano_nonexceptional (by decide : 1<2)).1; omega
  · exact k

theorem rank_three_of_spec {r : ℕ} (h : ∀ n, 3∣Nat.fib n ↔ r∣n) : r=4 := by
  have h4 := (h 4).mp (by decide)
  have hs := Nat.le_of_dvd (by decide : 0<4) h4
  obtain h0|h1|h2|h3|h4' : r=0 ∨ r=1 ∨ r=2 ∨ r=3 ∨ r=4 := by omega
  · subst r; exact (by decide : ¬0∣4).elim h4
  · subst r; exact (by decide : ¬3∣Nat.fib 1).elim ((h 1).mpr (dvd_refl _))
  · subst r; exact (by decide : ¬3∣Nat.fib 2).elim ((h 2).mpr (dvd_refl _))
  · subst r; exact (by decide : ¬3∣4).elim h4
  · exact h4'

theorem rank_five_of_spec {r : ℕ} (h : ∀ n, 5∣Nat.fib n ↔ r∣n) : r=5 := by
  have h5 := (h 5).mp (by decide)
  rcases (Nat.dvd_prime (by decide : Nat.Prime 5)).mp h5 with h1 | h5'
  · subst r; exact (by decide : ¬5∣Nat.fib 1).elim ((h 1).mpr (dvd_refl _))
  · exact h5'

theorem rank_three : rank 3=4 :=
  rank_three_of_spec (rank_nat ⟨4,by decide,by decide⟩)

theorem rank_five : rank 5=5 :=
  rank_five_of_spec (rank_nat ⟨5,by decide,by decide⟩)

theorem five_dvd_pisano_five : 5∣pisano 5 := by
  have h20 : pisano 5 ∣ 20 := (pisano_dvd_iff (by decide)).mpr (by decide)
  have hp := pisano_pos (n:=5) (by decide)
  have hr := (pisano_dvd_iff (n:=5) (by decide)).mp (dvd_refl (pisano 5))
  generalize hh : pisano 5 = t at *
  have ht := Nat.le_of_dvd (by decide : 0<20) h20
  interval_cases t <;> revert h20 hp hr <;> decide

end A395523C1

namespace A395523C1

def HasWitness (e : ℕ) (B : ℕ → Prop) (n : ℕ) : Prop :=
  5^e ∣ n ∨ ∃ p, p ∣ n ∧ B p

lemma witness_mono {e a b : ℕ} {B : ℕ → Prop} (hab : a ∣ b) :
    HasWitness e B a → HasWitness e B b := by
  rintro (h|⟨p,h,hp⟩)
  · exact Or.inl (h.trans hab)
  · exact Or.inr ⟨p,h.trans hab,hp⟩

lemma pow5_lcm {e a b : ℕ} (ha : 0<a) (hb : 0<b) :
    5^e ∣ a.lcm b → 5^e ∣ a ∨ 5^e ∣ b := by
  have p : Nat.Prime 5 := by decide
  rw [p.pow_dvd_iff_le_factorization (Nat.lcm_ne_zero ha.ne' hb.ne'),
    Nat.factorization_lcm ha.ne' hb.ne', p.pow_dvd_iff_le_factorization ha.ne',
    p.pow_dvd_iff_le_factorization hb.ne']
  exact le_max_iff.mp

lemma prime_witness {e : ℕ} {B : ℕ → Prop} {pi z : ℕ → ℕ}
    (primeB : ∀ p, B p → Nat.Prime p ∧ Odd p) (no3 : ¬ B 3)
    (baseB : ∀ p, Nat.Prime p → Odd p → 5^e ∣ z p → B p)
    (stepB : ∀ p r, Nat.Prime p → Odd p → r ∣ z p → B r → B p)
    (liftPow : ∀ p a, Nat.Prime p → pi (p^(a+1)) ∣ p^a*pi p)
    (rankBound : ∀ p, Nat.Prime p → pi p ∣ 4*z p) (pi2 : pi 2 = 3)
    (z5 : z 5 = 5) {p a : ℕ} (hp : Nat.Prime p) (he : 0<e) :
    HasWitness e B (pi (p^(a+1))) → HasWitness e B (p^(a+1)) := by
  intro h
  have h₂ := witness_mono (liftPow p a hp) h
  have four (r : ℕ) (hr : Nat.Prime r) (ho : Odd r) : ¬ r ∣ 4 := by
    intro hd
    have : r ∣ 2 := hr.dvd_of_dvd_pow (show r ∣ 2^2 from hd)
    have := (Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp this
    obtain ⟨k,hk⟩ := ho
    omega
  have pdiv : p ∣ p^(a+1) := dvd_pow_self _ (by omega)
  by_cases h2 : p=2
  · subst p
    rw [pi2] at h₂
    rcases h₂ with h|⟨r,hr,hb⟩
    · have c : Nat.Coprime (5^e) (2^a) := (show Nat.Coprime 5 2 by decide).pow _ _
      have h3 := c.dvd_of_dvd_mul_left h
      have hi := (dvd_pow_self 5 he.ne').trans h3
      omega
    · rcases (primeB r hb).1.dvd_mul.mp hr with ht|ht
      · exact Or.inr ⟨r,((primeB r hb).1.dvd_of_dvd_pow ht).trans pdiv,hb⟩
      · have eq := (Nat.prime_dvd_prime_iff_eq (primeB r hb).1 Nat.prime_three).mp ht
        exact False.elim (no3 (eq ▸ hb))
  have ho := hp.odd_of_ne_two h2
  have h₃ := witness_mono (Nat.mul_dvd_mul_left (p^a) (rankBound p hp)) h₂
  rcases h₃ with h|⟨r,hr,hb⟩
  · by_cases h5 : p=5
    · subst p
      rw [z5] at h
      have hw : 5^e ∣ 4*5^(a+1) := by
        rw [show 4*5^(a+1) = 5^a*(4*5) by rw [pow_succ]; ac_rfl]
        exact h
      exact Or.inl (((show Nat.Coprime 5 4 by decide).pow_left e).dvd_of_dvd_mul_left hw)
    · have c : Nat.Coprime 5 p := (Nat.coprime_primes (by decide) hp).mpr (Ne.symm h5)
      have hz := (c.pow e a).dvd_of_dvd_mul_left h
      have hz' := ((show Nat.Coprime 5 4 by decide).pow_left e).dvd_of_dvd_mul_left hz
      exact Or.inr ⟨p,pdiv,baseB p hp ho hz'⟩
  · have rp := (primeB r hb).1
    rcases rp.dvd_mul.mp hr with ha | h4
    · exact Or.inr ⟨r,(rp.dvd_of_dvd_pow ha).trans pdiv,hb⟩
    · have hz := (rp.dvd_mul.mp h4).resolve_left (four r rp (primeB r hb).2)
      exact Or.inr ⟨p,pdiv,stepB p r hp ho hz hb⟩

theorem witness_back {e : ℕ} {B : ℕ → Prop} {pi : ℕ → ℕ}
    (primeB : ∀ p, B p → Nat.Prime p) (pi1 : pi 1 = 1)
    (piPos : ∀ n, 0<n → 0<pi n)
    (mulRule : ∀ a b, 0<a → 0<b → Nat.Coprime a b → pi (a*b) ∣ (pi a).lcm (pi b))
    (powerRule : ∀ p a, Nat.Prime p → HasWitness e B (pi (p^(a+1))) → HasWitness e B (p^(a+1))) :
    ∀ n, 0<n → HasWitness e B (pi n) → HasWitness e B n := by
  intro n
  induction n using Nat.recOnPosPrimePosCoprime with
  | zero => omega
  | one => simp [pi1]
  | prime_pow p b hp hb =>
    obtain ⟨a,rfl⟩ : ∃ a, b=a+1 := ⟨b-1,by omega⟩
    exact fun _ => powerRule p a hp
  | coprime a b ha hb hc ia ib =>
    intro _ h
    have ha' : 0<a := by omega
    have hb' : 0<b := by omega
    have hw := witness_mono (mulRule a b ha' hb' hc) h
    have choice : HasWitness e B (pi a) ∨ HasWitness e B (pi b) := by
      rcases hw with hz|⟨p,hp,hB⟩
      · exact (pow5_lcm (piPos a ha') (piPos b hb') hz).imp Or.inl Or.inl
      · rcases (primeB p hB).dvd_lcm.mp hp with h|h
        · exact Or.inl (Or.inr ⟨p,h,hB⟩)
        · exact Or.inr (Or.inr ⟨p,h,hB⟩)
    exact choice.elim (fun h => witness_mono (dvd_mul_right a b) (ia ha' h))
      (fun h => witness_mono (dvd_mul_left b a) (ib hb' h))

end A395523C1

namespace A395523.Pos

open Polynomial

/-- A path down prime divisors of Fibonacci ranks ending at the specified modulus. -/
inductive Reaches (q : ℕ) (rank : ℕ → ℕ) : ℕ → ℕ → Prop
  | base {p : ℕ} : p.Prime → Odd p → q ∣ rank p → Reaches q rank p 1
  | step {p b s : ℕ} : p.Prime → Odd p → b ∣ rank p →
      Reaches q rank b s → Reaches q rank p (s+1)

def SignedEq (q : ℕ) (x y : ℤ) := x ≡ y [ZMOD (q:ℤ)] ∨ x ≡ -y [ZMOD (q:ℤ)]

private theorem reduceSign {k m : ℕ} (hm : k ∣ m) {x y : ℤ}
    (h : SignedEq m x y) : SignedEq k x y := by
  rcases h with h|h
  · exact Or.inl (Int.ModEq.of_dvd (Int.ofNat_dvd.mpr hm) h)
  · exact Or.inr (Int.ModEq.of_dvd (Int.ofNat_dvd.mpr hm) h)

private def luc (b : ℤ) := 2*Int.fib (b+1)-Int.fib b

private lemma diffFactor (a b : ℤ) (h : Even a) :
    Int.fib (a+b) - Int.fib (b-a) = Int.fib a * luc b := by
  have hn : ¬Even (a-1) := by rcases h with ⟨v,hv⟩; rintro ⟨w,hw⟩; omega
  have hab := Int.fib_add a b
  have hba := Int.fib_add b (-a)
  rw [← sub_eq_add_neg, Int.fib_neg, if_pos h,
    show -a+1=-(a-1) by ring, Int.fib_neg, if_neg hn] at hba
  have hrec := Int.fib_add_two (b-1)
  rw [show b-1+2=b+1 by ring, show b-1+1=b by ring] at hrec
  dsimp [luc]
  rw [hab, hba]
  rw [hrec]
  ring

private lemma pullSame {p : ℕ} (hp : p.Prime) {r : ℕ}
    (rankSpec : ∀ z : ℤ, (p:ℤ) ∣ Int.fib z ↔ (r:ℤ) ∣ z)
    {x y : ℤ} (hx : (4:ℤ) ∣ x) (hy : (4:ℤ) ∣ y)
    (h : Int.fib x ≡ Int.fib y [ZMOD (p:ℤ)]) : SignedEq r x y := by
  obtain ⟨i, rfl⟩ := hx
  obtain ⟨j, rfl⟩ := hy
  let a := 2*(i-j)
  let b := 2*(i+j)
  have ha : Even a := ⟨i-j, by dsimp [a]; ring⟩
  have hdiff := diffFactor a b ha
  rw [show a+b=4*i by dsimp [a,b]; ring, show b-a=4*j by dsimp [a,b]; ring] at hdiff
  have hdiv := h.symm.dvd
  rw [hdiff] at hdiv
  rcases (Nat.prime_iff_prime_int.mp hp).dvd_or_dvd hdiv with h1 | h2
  · apply Or.inl
    apply Int.modEq_of_dvd
    obtain ⟨v,hv⟩ := (rankSpec a).mp h1
    exact ⟨-2*v, by dsimp [a] at hv; linear_combination -2*hv⟩
  · apply Or.inr
    apply Int.modEq_of_dvd
    have hf : (p:ℤ) ∣ Int.fib (2*b) := by rw [Int.fib_two_mul]; exact dvd_mul_of_dvd_right h2 _
    obtain ⟨v,hv⟩ := (rankSpec (2*b)).mp hf
    exact ⟨-v, by dsimp [b] at hv; linear_combination -hv⟩

private lemma pullSigned {p : ℕ} (hp : p.Prime) {r : ℕ}
    (rankSpec : ∀ z : ℤ, (p:ℤ) ∣ Int.fib z ↔ (r:ℤ) ∣ z)
    {x y : ℤ} (hx : (4:ℤ) ∣ x) (hy : (4:ℤ) ∣ y)
    (h : SignedEq p (Int.fib x) (Int.fib y)) : SignedEq r x y := by
  rcases h with h|h
  · exact pullSame hp rankSpec hx hy h
  · have he : Even y := by obtain ⟨z,hz⟩ := hy; exact ⟨2*z,by omega⟩
    have hn : Int.fib (-y) = -Int.fib y := by rw [Int.fib_neg, if_pos he]
    rw [← hn] at h
    rcases pullSame hp rankSpec hx (dvd_neg.mpr hy) h with h'|h'
    · exact Or.inr h'
    · exact Or.inl (by simpa using h')

theorem fiber24 {x : ℤ} (h : (24:ℤ) ∣ x) (m : ℕ) : (24:ℤ) ∣ Int.fib^[m] x := by
  induction m with
  | zero => exact h
  | succ m ih =>
    rw [Function.iterate_succ_apply']
    exact (show (24:ℤ) ∣ Int.fib 24 by decide).trans (Int.fib_dvd _ _ ih)

theorem reachesPull {q : ℕ} {rank : ℕ → ℕ}
    (spec : ∀ b : ℕ, 0 < b → ∀ z : ℤ, (b:ℤ) ∣ Int.fib z ↔ (rank b:ℤ) ∣ z)
    {p s : ℕ} (path : Reaches q rank p s) {x y : ℤ}
    (hx : (24:ℤ) ∣ x) (hy : (24:ℤ) ∣ y)
    (h : SignedEq p (Int.fib^[s] x) (Int.fib^[s] y)) : SignedEq q x y := by
  have h4 : (4:ℤ) ∣ 24 := by decide
  induction path with
  | base hp _ hq => exact reduceSign hq (pullSigned hp (spec _ hp.pos) (h4.trans hx) (h4.trans hy) h)
  | step hp _ hd _ ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply'] at h
    exact ih (reduceSign hd (pullSigned hp (spec _ hp.pos)
      (h4.trans (fiber24 hx _)) (h4.trans (fiber24 hy _)) h))

private lemma nonnegOrbit {x : ℤ} (hx : 0 ≤ x) (n : ℕ) : 0 ≤ Int.fib^[n] x := by
  induction n with
  | zero => exact hx
  | succ n ih => rw [Function.iterate_succ_apply', Int.fib_of_nonneg ih]; positivity

private lemma negOrbit {x : ℤ} (hx : (24:ℤ) ∣ x) (n : ℕ) :
    Int.fib^[n] (-x) = -Int.fib^[n] x := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have h := fiber24 hx n
    obtain ⟨b,hb⟩ := h
    have he : Even (Int.fib^[n] x) := ⟨12*b,by omega⟩
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, Int.fib_neg, if_pos he]

private theorem seed (j : ℕ) : ∃ x : ℤ, (24 : ℤ) ∣ x ∧
    (∀ m r : ℕ, Int.fib^[m*(4*5^j)+r] x ≡ Int.fib^[r] x [ZMOD (5:ℤ)^(j+1)]) ∧
    (∀ t, Int.fib^[t] x ≡ x [ZMOD (5:ℤ)^(j+1)] → 4*5^j ∣ t) ∧
    (∀ m, ¬(5:ℤ) ∣ Int.fib^[m] x) := by
  obtain ⟨G,hz⟩ := OMA.A395523Branch.branch_zero (j+2)
  let P : Polynomial ℤ := 2*X+5*G
  let T := 4*5^j
  let q : ℤ := 5^(j+1)
  have hc : Nat.Coprime 24 (5^(j+1)) := (by decide : Nat.Coprime 24 5).pow_right _
  let w := Nat.chineseRemainder hc 0 1
  let x : ℤ := w.val
  have h24 : (24:ℤ) ∣ x := Int.ofNat_dvd.mpr (Nat.modEq_zero_iff_dvd.mp w.property.1)
  have hx : (1:ℤ) ≡ x [ZMOD q] := by
    have h := Nat.modEq_iff_dvd.mp w.property.2.symm
    apply Int.modEq_of_dvd
    simpa [x,q] using h
  have hsmall : (25:ℤ) ∣ (5:ℤ)^(j+2) := pow_dvd_pow 5 (show 2 ≤ j+2 by omega)
  have hbig : q ∣ (5:ℤ)^(j+2) := pow_dvd_pow _ (show j+1 ≤ j+2 by omega)
  have h5 : (5:ℤ) ∣ q := dvd_pow_self _ (show j+1 ≠ 0 by omega)
  have hb := A395523.sample P (fun n hn => (hz n hn).of_dvd hsmall)
  have hu := OMA.A395523Lift.upper0 P G rfl j
  have hlo := OMA.A395523Lift.lower0 P G rfl hb j
  have track (i : ℕ) : P.eval^[i] 1 ≡ Int.fib^[i] x [ZMOD q] := by
    induction i with
    | zero => exact hx
    | succ i ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      apply (A395523.poly_preserves P ih).trans
      let z := Int.fib^[i] x
      have hpos : 0 ≤ z := nonnegOrbit (show 0 ≤ x by dsimp [x]; positivity) _
      have hc24 := fiber24 h24 i
      have castz : (z.toNat:ℤ)=z := Int.toNat_of_nonneg hpos
      obtain ⟨c, hc'⟩ := hc24
      have hm : z.toNat%4=0 := by dsimp [z] at *; omega
      have h := (hz _ hm).of_dvd hbig
      rw [← Int.fib_natCast, castz] at h
      exact h
  refine ⟨x,h24,?_,?_,?_⟩
  · intro m r
    have h : P.eval^[m*T+r] 1 ≡ P.eval^[r] 1 [ZMOD q] := by
      induction m with
      | zero => simp
      | succ m ih =>
        rw [Nat.succ_mul, show m*T+T+r=T+(m*T+r) by omega, Function.iterate_add_apply]
        exact (hu _).trans ih
    exact (track _).symm.trans (h.trans (track _))
  · intro t h
    exact hlo t ((track _).trans (h.trans hx.symm))
  · have unit (m : ℕ) : ¬(5:ℤ) ∣ P.eval^[m] 1 := by
      induction m with
      | zero => change ¬(5:ℤ) ∣ 1; decide
      | succ m ih =>
        rw [Function.iterate_succ_apply']
        let v := P.eval^[m] 1
        change ¬(5:ℤ) ∣ v at ih
        change ¬(5:ℤ) ∣ (2*X+5*G).eval v
        simp only [Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_ofNat,Polynomial.eval_X]
        intro hv
        have hh : (5:ℤ) ∣ 2*v := (dvd_add_left (dvd_mul_right 5 (G.eval v))).mp hv
        apply ih
        omega
    intro m hm
    have h := ((track m).of_dvd h5).dvd
    exact unit m (by omega)

theorem lower {n t j : ℕ} {rank : ℕ → ℕ}
    (spec : ∀ b : ℕ, 0 < b → ∀ z : ℤ, (b:ℤ) ∣ Int.fib z ↔ (rank b:ℤ) ∣ z)
    (pathOrDvd : 5^(j+1) ∣ n ∨ ∃ p s, p ∣ n ∧ Reaches (5^(j+1)) rank p s)
    (transfer : ∃ L : ℕ, ∀ x y : ℤ, x ≡ y [ZMOD ((24*5^(j+1):ℕ):ℤ)] →
      Int.fib^[L] x ≡ Int.fib^[L] y [ZMOD (n:ℤ)])
    (hp : OMA.S_oeis_a395523.eventualPeriod n t) : 4*5^j ∣ t := by
  let T := 4*5^j
  let q : ℕ := 5^(j+1)
  have castq : (q:ℤ)=(5:ℤ)^(j+1) := by simp [q]
  have hT : 0<T := by dsimp [T]; positivity
  obtain ⟨x,hx,per,least,unit⟩ := seed j
  change ∀ m r, Int.fib^[m*T+r] x ≡ Int.fib^[r] x [ZMOD (5:ℤ)^(j+1)] at per
  rw [←castq] at per least
  obtain ⟨N,hN⟩ := hp
  rcases pathOrDvd with hd | ⟨p,s,hpn,path⟩
  · let M := N*T
    have hm : N ≤ M := by
      have h := Nat.mul_le_mul_left N (show 1 ≤ T by omega)
      simpa [M] using h
    apply least t
    have h := (hN M hm x).of_dvd (Int.ofNat_dvd.mpr hd)
    exact (per N t).symm.trans (h.trans (by simpa [M,q] using per N 0))
  · obtain ⟨L,hL⟩ := transfer
    let M := (N+s)*T
    have hm : N+s ≤ M := by
      have h := Nat.mul_le_mul_left (N+s) (show 1 ≤ T by omega)
      simpa [M] using h
    let a := Int.fib^[M+t] x
    let b := Int.fib^[M] x
    have ha : (24:ℤ) ∣ a := fiber24 hx _
    have hb : (24:ℤ) ∣ b := fiber24 hx _
    have hpair : SignedEq p (Int.fib^[s] a) (Int.fib^[s] b) := by
      apply Or.inl
      dsimp [a,b]
      rw [←Function.iterate_add_apply, ←Function.iterate_add_apply, ← Nat.add_assoc]
      exact (hN (s+M) (by omega) x).of_dvd (Int.ofNat_dvd.mpr hpn)
    rcases reachesPull spec path ha hb hpair with he|he
    · apply least t
      exact (per (N+s) t).symm.trans (he.trans (by simpa [b,M,q] using per (N+s) 0))
    · have c : Nat.Coprime 24 q := (by decide : Nat.Coprime 24 5).pow_right _
      have hD : a ≡ -b [ZMOD ((24*q:ℕ):ℤ)] := by
        rw [Int.natCast_mul]
        apply (Int.modEq_and_modEq_iff_modEq_mul (by simpa using c)).mp
        exact ⟨(Int.modEq_zero_iff_dvd.mpr ha).trans
            (Int.modEq_zero_iff_dvd.mpr (dvd_neg.mpr hb)).symm, he⟩
      have hOpp := hL a (-b) hD
      rw [negOrbit hb] at hOpp
      have hEq : Int.fib^[L] a ≡ Int.fib^[L] b [ZMOD (n:ℤ)] := by
        dsimp [a,b]
        rw [←Function.iterate_add_apply, ←Function.iterate_add_apply, ← Nat.add_assoc]
        exact hN (L+M) (by omega) x
      have hz := (hOpp.symm.trans hEq).of_dvd (Int.ofNat_dvd.mpr hpn)
      have h2 : (p:ℤ) ∣ 2*(Int.fib^[L] b) := by
        simpa only [two_mul,sub_neg_eq_add] using hz.dvd
      have hprime : p.Prime := by cases path <;> assumption
      have hodd : Odd p := by cases path <;> assumption
      rcases (Nat.prime_iff_prime_int.mp hprime).dvd_or_dvd h2 with hbad|hzp
      · have hle := Nat.le_of_dvd (by decide : 0<2) (Int.ofNat_dvd.mp hbad)
        have hlo := hprime.two_le
        rcases hodd with ⟨i,hi⟩
        omega
      · let r := L+M-s
        have hlen : s+r = L+M := by dsimp [r]; omega
        let z := Int.fib^[r] x
        have hzero : Int.fib^[s] (0:ℤ) = 0 := Function.iterate_fixed Int.fib_zero _
        have hLast : SignedEq p (Int.fib^[s] z) (Int.fib^[s] 0) := by
          apply Or.inl
          rw [hzero]
          apply Int.modEq_zero_iff_dvd.mpr
          dsimp [z]
          rw [←Function.iterate_add_apply, hlen, Function.iterate_add_apply]
          exact hzp
        have hd : (q:ℤ) ∣ z := by
          rcases reachesPull spec path (fiber24 hx r) (dvd_zero 24) hLast with h|h
          · exact Int.modEq_zero_iff_dvd.mp h
          · exact Int.modEq_zero_iff_dvd.mp (by simpa [z,q] using h : z ≡ 0 [ZMOD (q:ℤ)])
        have h5 : (5:ℤ) ∣ (q:ℤ) := by rw [castq]; exact dvd_pow_self _ (by omega)
        exact False.elim (unit r (h5.trans hd))

end A395523.Pos

namespace A395523C1

open OMA.S_oeis_a395523 A395523.Pos

private theorem zeroExists {b : ℕ} (hb : 0<b) :
    ∃ k, 0<k ∧ b ∣ Nat.fib k := by
  exact ⟨pisano b, pisano_pos hb, Nat.modEq_zero_iff_dvd.mp
    ((pisano_dvd_iff hb).mp (dvd_refl _)).1⟩

private theorem piOne : pisano 1 = 1 := by
  apply Nat.dvd_antisymm _ (one_dvd _)
  exact (pisano_dvd_iff (by decide)).mpr (by decide)

private theorem markedPrime {q p s : ℕ} (h : Reaches q rank p s) : p.Prime ∧ Odd p := by
  cases h <;> exact ⟨by assumption,by assumption⟩

private theorem threeUnmarked (hr : rank 3 = 4) (j : ℕ) :
    ¬∃s, Reaches (5^(j+1)) rank 3 s := by
  rintro ⟨s,h⟩
  cases h with
  | base _ _ h =>
    rw [hr] at h
    have h5 : 5 ∣ 5^(j+1) := dvd_pow_self _ (by omega)
    have hno : ¬ (5:ℕ) ∣ 4 := by decide
    exact hno (h5.trans h)
  | step _ _ hd ht =>
    obtain ⟨hp,ho⟩ := markedPrime ht
    rw [hr] at hd
    have hb := hp.dvd_of_dvd_pow (show _ ∣ 2^2 from hd)
    have he := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hb
    obtain ⟨v,hv⟩ := ho
    omega

/-- A full time period at n retains all factors from a positive terminal 5-part. -/
theorem positive_lower (hpi : pisano 2 = 3) (hr3 : rank 3 = 4) (hr5 : rank 5 = 5)
    {n j h : ℕ} (hn : 0<n) (hq : 5^(j+1) ∣ pisano^[h] n)
    (transfer : ∃ L : ℕ, ∀ x y : ℤ, x ≡ y [ZMOD ((24*5^(j+1):ℕ):ℤ)] →
      Int.fib^[L] x ≡ Int.fib^[L] y [ZMOD (n:ℤ)]) :
    ∀ t, eventualPeriod n t → 4*5^j ∣ t := by
  let B : ℕ → Prop := fun p => ∃ s, Reaches (5^(j+1)) rank p s
  have hB (p : ℕ) (h : B p) : p.Prime ∧ Odd p := by
    obtain ⟨_,hp⟩ := h
    exact markedPrime hp
  have powRule (p a : ℕ) (hp : p.Prime) :
      HasWitness (j+1) B (pisano (p^(a+1))) → HasWitness (j+1) B (p^(a+1)) := by
    apply prime_witness (z:=rank) hB (threeUnmarked hr3 j)
      (fun p hp ho hd => ⟨1,.base hp ho hd⟩)
      (fun p r hp ho hd hr => ⟨hr.choose+1,.step hp ho hd hr.choose_spec⟩)
    · intro p a hp
      simpa only [Nat.mul_comm] using pisano_power_bound hp.pos (dvd_refl (pisano p)) a
    · intro p hp
      exact (pisano_dvd_iff hp.pos).mpr (zero_index_four (rank_spec (zeroExists hp.pos)).2)
    · exact hpi
    · exact hr5
    · exact hp
    · omega
  have backward : ∀ k, 0<k → HasWitness (j+1) B (pisano k) → HasWitness (j+1) B k := by
    apply witness_back (fun p hp => (hB p hp).1) piOne (fun _ => pisano_pos) _ powRule
    intro a b ha hb hc
    rw [←hc.lcm_eq_mul, pisano_lcm ha hb]
  have iterateBack (depth k : ℕ) (hk : 0<k) :
      HasWitness (j+1) B (pisano^[depth] k) → HasWitness (j+1) B k := by
    induction depth generalizing k with
    | zero => exact id
    | succ i ih =>
      rw [Function.iterate_succ_apply]
      exact fun h => backward k hk (ih (pisano k) (pisano_pos hk) h)
  have witness := iterateBack h n hn (Or.inl hq)
  have mark : 5^(j+1) ∣ n ∨ ∃ p s, p∣n ∧ Reaches (5^(j+1)) rank p s := by
    rcases witness with hd|⟨p,hd,s,hs⟩
    · exact Or.inl hd
    · exact Or.inr ⟨p,s,hd,hs⟩
  exact fun _ hp => A395523.Pos.lower (fun b hb z => rank_signed (zeroExists hb) z) mark transfer hp

end A395523C1

namespace OMA.A395523Zero

def luc (n : ℕ) := 2 * Nat.fib (n+1) - Nat.fib n

private lemma luc_coeff (n : ℕ) : (luc n : ℤ) = 2*Int.fib ((n:ℤ)+1)-Int.fib n := by
  have h := Nat.fib_le_fib_succ (n := n)
  rw [luc, Nat.cast_sub (by omega)]
  push_cast
  rfl

lemma luc_dvd_double (n : ℕ) : luc n ∣ Nat.fib (2*n) := by
  have h := Int.fib_two_mul (n:ℤ)
  rw [← luc_coeff] at h
  have h' : Nat.fib (2*n) = Nat.fib n * luc n := by
    apply Nat.cast_injective (R := ℤ)
    simpa only [Nat.cast_mul, ← Int.fib_natCast, Nat.cast_ofNat] using h
  exact h' ▸ dvd_mul_left _ _

private lemma fib_luc_ids (a b : ℕ) (ha : a%2=0) (hle : a ≤ b) :
    Nat.fib (b+a) = Nat.fib (b-a) + Nat.fib a * luc b ∧
    Nat.fib (b+a) + Nat.fib (b-a) = Nat.fib b * luc a := by
  have he : Even (a:ℤ) := ⟨(a/2:ℕ), by omega⟩
  have ho : ¬ Even ((a:ℤ)-1) := by rintro ⟨i, hi⟩; omega
  have h₁ := Int.fib_add (b:ℤ) (a:ℤ)
  have h₂ := Int.fib_add (b:ℤ) (-(a:ℤ))
  rw [Int.fib_neg, if_pos he, show -(a:ℤ)+1 = -((a:ℤ)-1) by ring, Int.fib_neg, if_neg ho] at h₂
  have fib_next (x : ℤ) : Int.fib (x+1) = Int.fib (x-1) + Int.fib x := by
    simpa only [show x-1+2=x+1 by ring, show x-1+1=x by ring] using Int.fib_add_two (x-1)
  have castFib (t : ℕ) : (Nat.fib t : ℤ) = Int.fib (t:ℤ) := rfl
  constructor
  · zify [hle]
    simp only [castFib, Nat.cast_add, Nat.cast_sub hle, luc_coeff, sub_eq_add_neg]
    linear_combination h₁ - h₂ + (Int.fib (b:ℤ))* (fib_next a) - 2 * Int.fib (a:ℤ) * (fib_next b)
  · zify [hle]
    simp only [castFib, Nat.cast_add, Nat.cast_sub hle, luc_coeff, sub_eq_add_neg]
    linear_combination h₁ + h₂ - (Int.fib (b:ℤ)) * (fib_next a)

private lemma fib9pair (n : ℕ) :
    Nat.ModEq 9 (Nat.fib (n+24)) (Nat.fib n) ∧
    Nat.ModEq 9 (Nat.fib (n+25)) (Nat.fib (n+1)) := by
  induction n with
  | zero => decide
  | succ n ih =>
    exact ⟨ih.2, by simpa only [show n.succ+25=(n+24)+2 by omega,
      show n.succ+1=n+2 by omega, Nat.fib_add_two] using ih.1.add ih.2⟩

private lemma fib9 (n : ℕ) : Nat.fib n % 9 = Nat.fib (n%24) % 9 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n<24
    · rw [Nat.mod_eq_of_lt hn]
    · obtain ⟨t,rfl⟩ : ∃ t, n=t+24 := ⟨n-24, by omega⟩
      exact (fib9pair t).1.trans (by simpa [Nat.ModEq] using ih t (by omega))

private lemma luc9 (n : ℕ) (hr : n%24=2 ∨ n%24=10 ∨ n%24=14 ∨ n%24=22) :
    luc n % 9 = 3 ∨ luc n % 9 = 6 := by
  have h := fib9 n
  have hs := fib9 (n+1)
  have hle := Nat.fib_le_fib_succ (n := n)
  unfold luc
  rcases hr with h'|h'|h'|h'
  all_goals
    rw [h'] at h
    rw [Nat.add_mod, h'] at hs
    norm_num [Nat.fib_add_two] at h hs
    omega

private lemma prod9 (a b : ℕ) (ha : a%12=2 ∨ a%12=10) (hb : b%12=3) :
    ¬9 ∣ Nat.fib b * luc a := by
  have hl := luc9 a (by omega)
  have hf := fib9 b
  have hr : b%24=3 ∨ b%24=15 := by omega
  rcases hr with h'|h' <;> rw [h'] at hf
  all_goals
    norm_num [Nat.fib_add_two] at hf
    intro hd
    have h := Nat.dvd_iff_mod_eq_zero.mp hd
    rw [Nat.mul_mod, hf] at h
    rcases hl with hh|hh <;> rw [hh] at h <;> norm_num at h

private def good (C : ℕ → Prop) (a b : ℕ) : Prop :=
  (∀ p, p.Prime → p ≠ 2 → C p → ¬p ∣ a) ∧
  (∀ p, p.Prime → p ≠ 2 → C p → p ∣ b → p = 3) ∧ ¬9 ∣ b

private lemma good_initial (C : ℕ → Prop) (h5 : ¬C 5) : good C 2 15 := by
  refine ⟨fun p hp h _ hd => h ((Nat.dvd_prime (by decide : Nat.Prime 2)).mp hd |>.resolve_left hp.ne_one),
    ?_, by decide⟩
  intro p hp _ hc hd
  change p ∣ 3*5 at hd
  rcases hp.dvd_mul.mp hd with h|h
  · exact ((Nat.dvd_prime (by decide : Nat.Prime 3)).mp h).resolve_left hp.ne_one
  · exact False.elim (h5 (((Nat.dvd_prime (by decide : Nat.Prime 5)).mp h |>.resolve_left hp.ne_one) ▸ hc))

private lemma good_step {C : ℕ → Prop} {z : ℕ → ℕ}
    (rank : ∀ p, p.Prime → ∀ n, p ∣ Nat.fib n ↔ z p ∣ n)
    (cl : ∀ p, p.Prime → C p → ∀ q, q.Prime → q ∣ z p → q ≠ 2 → C q)
    {a b a' b' : ℕ} (ab : good C a b) (ha : a%12=2 ∨ a%12=10) (hb : b%12=3)
    (hA : 2*a'=Nat.fib a*luc b) (hB : 2*b'=Nat.fib b*luc a) : good C a' b' := by
  have cut (p : ℕ) (hp : p.Prime) (hc : C p) :
      (∀ u, z p ∣ u*a → z p ∣ u*2) ∧ (∀ u, z p ∣ u*b → z p ∣ u*3) := by
    have oddA : ¬2 ∣ a/2 := by omega
    have oddB : ¬2 ∣ b/3 := by omega
    have ha' : a=2*(a/2) := by omega
    have hb' : b=3*(b/3) := by omega
    have ca : Nat.Coprime (z p) (a/2) := by
      by_contra hh
      obtain ⟨q,hq,hr,hs⟩ := Nat.Prime.not_coprime_iff_dvd.mp hh
      have hn : q≠2 := by rintro rfl; exact oddA hs
      exact ab.1 q hq hn (cl p hp hc q hq hr hn) (hs.trans ⟨2,by omega⟩)
    have cb : Nat.Coprime (z p) (b/3) := by
      by_contra hh
      obtain ⟨q,hq,hr,hs⟩ := Nat.Prime.not_coprime_iff_dvd.mp hh
      have hn : q≠2 := by rintro rfl; exact oddB hs
      have eq := ab.2.1 q hq hn (cl p hp hc q hq hr hn) (hs.trans ⟨3,by omega⟩)
      subst q
      exact ab.2.2 (by omega)
    exact ⟨fun u hu => ca.dvd_of_dvd_mul_right (by simpa only [Nat.mul_assoc, ← ha'] using hu),
      fun u hu => cb.dvd_of_dvd_mul_right (by simpa only [Nat.mul_assoc, ← hb'] using hu)⟩
  constructor
  · intro p hp hn hc hd
    have hx : p ∣ Nat.fib a * luc b := hA ▸ dvd_mul_of_dvd_right hd 2
    rcases hp.dvd_mul.mp hx with hf|hl
    · have hz := (cut p hp hc).1 1 (by simpa using (rank p hp a).mp hf)
      have h := (rank p hp 2).mpr (by simpa using hz)
      exact hp.not_dvd_one (by simpa using h)
    · have hz := (cut p hp hc).2 2 ((rank p hp (2*b)).mp (hl.trans (luc_dvd_double b)))
      have hd8 : p ∣ 2^3 := (rank p hp 6).mpr hz
      have hd2 := hp.dvd_of_dvd_pow hd8
      exact hn ((Nat.dvd_prime (by decide : Nat.Prime 2)).mp hd2 |>.resolve_left hp.ne_one)
  constructor
  · intro p hp hn hc hd
    have hx : p ∣ Nat.fib b * luc a := hB ▸ dvd_mul_of_dvd_right hd 2
    rcases hp.dvd_mul.mp hx with hf|hl
    · have hz := (cut p hp hc).2 1 (by simpa using (rank p hp b).mp hf)
      have hd2 : p ∣ 2 := (rank p hp 3).mpr (by simpa using hz)
      exact False.elim (hn ((Nat.dvd_prime (by decide : Nat.Prime 2)).mp hd2 |>.resolve_left hp.ne_one))
    · have hz := (cut p hp hc).1 2 ((rank p hp (2*a)).mp (hl.trans (luc_dvd_double a)))
      have hd3 : p ∣ 3 := (rank p hp 4).mpr hz
      exact ((Nat.dvd_prime (by decide : Nat.Prime 3)).mp hd3).resolve_left hp.ne_one
  · intro hd
    apply prod9 a b ha hb
    rw [← hB]
    exact dvd_mul_of_dvd_right hd 2

private def labels (x y : ℕ) : Prop :=
  (x%24=13 ∧ y%24=17) ∨ (x%24=17 ∧ y%24=13)

private lemma next_labels {x y : ℕ} (h : labels x y) : labels (Nat.fib x) (Nat.fib y) := by
  unfold labels at *
  rw [A395523.fib_mod24 x, A395523.fib_mod24 y]
  rcases h with ⟨hx,hy⟩|⟨hx,hy⟩ <;> rw [hx,hy] <;> decide

private lemma orbit_good {C : ℕ → Prop} {z : ℕ → ℕ} (h5 : ¬ C 5)
    (rank : ∀ p, p.Prime → ∀ n, p ∣ Nat.fib n ↔ z p ∣ n)
    (cl : ∀ p, p.Prime → C p → ∀ q, q.Prime → q ∣ z p → q ≠ 2 → C q)
    (m : ℕ) :
    let x := Nat.fib^[m] 13
    let y := Nat.fib^[m] 17
    labels x y ∧ ∃ a b, x+a=b ∧ b+a=y ∧ good C a b := by
  induction m with
  | zero => exact ⟨Or.inl ⟨rfl,rfl⟩,2,15,rfl,rfl,good_initial C h5⟩
  | succ m ih =>
    let x := Nat.fib^[m] 13
    let y := Nat.fib^[m] 17
    obtain ⟨hlab,a,b,hx,hy,hab⟩ := ih
    change x+a=b at hx
    change b+a=y at hy
    change labels x y at hlab
    simp only [Function.iterate_succ_apply']
    change labels (Nat.fib x) (Nat.fib y) ∧ _
    have hn := next_labels hlab
    refine ⟨hn, (Nat.fib y-Nat.fib x)/2, (Nat.fib y+Nat.fib x)/2, ?_⟩
    have hh : x≤y := by omega
    have hh' := Nat.fib_mono hh
    unfold labels at hn hlab
    have xa : a%12=2 ∨ a%12=10 := by omega
    have xb : b%12=3 := by omega
    have ⟨hA,hB⟩ := fib_luc_ids a b (by omega) (by omega)
    rw [hy, show b-a=x by omega] at hA hB
    change Nat.fib x + _ = _ ∧ _ + _ = Nat.fib y ∧ _
    refine ⟨by omega,by omega,good_step rank cl hab xa xb ?_ ?_⟩ <;> omega

/-- Distinct outputs on the two interchanged labels at every iteration,
for any class of odd primes closed under odd prime factors of apparition ranks
and excluding five. -/
theorem zeroDetect {C : ℕ → Prop} {z : ℕ → ℕ} (h5 : ¬ C 5)
    (rank : ∀ p, p.Prime → ∀ n, p ∣ Nat.fib n ↔ z p ∣ n)
    (cl : ∀ p, p.Prime → C p → ∀ q, q.Prime → q ∣ z p → q ≠ 2 → C q)
    {p : ℕ} (hp : p.Prime) (hn : p ≠ 2) (hc : C p) (m : ℕ) :
    ¬ Nat.ModEq p (Nat.fib^[m] 17) (Nat.fib^[m] 13) := by
  obtain ⟨_,a,b,hx,hy,hab⟩ := orbit_good h5 rank cl m
  intro he
  have hd : p ∣ Nat.fib^[m] 17 - Nat.fib^[m] 13 :=
    (Nat.modEq_iff_dvd' (by omega)).mp he.symm
  rw [show Nat.fib^[m] 17 - Nat.fib^[m] 13=2*a by omega] at hd
  rcases hp.dvd_mul.mp hd with h|h
  · exact hn ((Nat.dvd_prime (by decide : Nat.Prime 2)).mp h |>.resolve_left hp.ne_one)
  · exact hab.1 p hp hn hc h

theorem zeroDetectEight (m : ℕ) :
    ¬ Nat.ModEq 8 (Nat.fib^[m] 17) (Nat.fib^[m] 13) := by
  have h : labels (Nat.fib^[m] 13) (Nat.fib^[m] 17) := by
    induction m with
    | zero => exact Or.inl ⟨rfl,rfl⟩
    | succ m ih => simpa only [Function.iterate_succ_apply'] using next_labels ih
  unfold labels at h
  change ¬ (_ % 8 = _ % 8)
  omega

end OMA.A395523Zero

namespace OMA.A395523Zero
open OMA.S_oeis_a395523

private lemma castIter (m x : ℕ) : Int.fib^[m] (x:ℤ) = ((Nat.fib^[m] x:ℕ):ℤ) := by
  induction m with
  | zero => rfl
  | succ m ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, Int.fib_natCast]

private lemma swap13 (N : ℕ) :
    (Nat.fib^[2*N] 13) % 24 = 13 ∧ (Nat.fib^[2*N+1] 13) % 24 = 17 := by
  induction N with
  | zero => decide
  | succ N ih =>
    rw [show 2*(N+1)=(2*N+1)+1 by omega]
    have he : (Nat.fib^[(2*N+1)+1] 13) % 24 = 13 := by
      rw [Function.iterate_succ_apply', A395523.fib_mod24, ih.2]; decide
    exact ⟨he, by rw [Function.iterate_succ_apply', A395523.fib_mod24, he]; decide⟩

theorem obstruction {n : ℕ} (hn : 1<n) (hn2 : n≠2) (hn4 : n≠4) :
    8∣n ∨ ∃ p : ℕ, p.Prime ∧ p≠2 ∧ p∣n := by
  by_cases hd : 8∣n
  · exact Or.inl hd
  right
  obtain ⟨s,u,hu,eq⟩ := Nat.exists_eq_pow_mul_and_not_dvd (by omega : n≠0) 2 (by decide)
  by_cases u1 : u=1
  · subst u
    rw [mul_one] at eq
    have hs : s<3 := by
      by_contra! hs
      exact hd (eq ▸ (pow_dvd_pow 2 hs))
    interval_cases s <;> norm_num at eq <;> omega
  · exact ⟨u.minFac,Nat.minFac_prime u1, fun h => hu (h ▸ Nat.minFac_dvd u),
      (Nat.minFac_dvd u).trans (eq ▸ dvd_mul_left _ _)⟩

theorem zeroBridge {C : ℕ → Prop} {z : ℕ → ℕ} (h5 : ¬C 5)
    (rank : ∀ p, p.Prime → ∀ n, p ∣ Nat.fib n ↔ z p ∣ n)
    (cl : ∀ p, p.Prime → C p → ∀ q, q.Prime → q ∣ z p → q≠2 → C q)
    {n : ℕ} (hn : 1<n) (hn2 : n≠2) (hn4 : n≠4)
    (cf : ∀ p, p.Prime → p∣n → C p)
    (transfer : ∃ l : ℕ, ∀ x y : ℤ, x ≡ y [ZMOD 24] →
      Int.fib^[l] x ≡ Int.fib^[l] y [ZMOD (n:ℤ)])
    (upper : eventualPeriod n 2) : leastPeriod n 2 := by
  refine ⟨by decide,upper,?_⟩
  intro t ht hp
  by_contra! small
  have et : t=1 := by omega
  subst t
  obtain ⟨l,hl⟩ := transfer
  obtain ⟨N,hN⟩ := hp
  obtain ⟨he,ho⟩ := swap13 N
  have even24 : Int.fib^[2*N] (13:ℤ) ≡ 13 [ZMOD 24] := by
    rw [show Int.fib^[2*N] (13:ℤ) = ((Nat.fib^[2*N] 13:ℕ):ℤ) by simpa using castIter (2*N) 13]
    exact Int.natCast_modEq_iff.mpr (show Nat.ModEq 24 _ 13 from he)
  have odd24 : Int.fib^[2*N+1] (13:ℤ) ≡ 17 [ZMOD 24] := by
    rw [show Int.fib^[2*N+1] (13:ℤ) = ((Nat.fib^[2*N+1] 13:ℕ):ℤ) by simpa using castIter (2*N+1) 13]
    exact Int.natCast_modEq_iff.mpr (show Nat.ModEq 24 _ 17 from ho)
  have contraEq := hN (l+2*N) (by omega) 13
  rw [Nat.add_assoc] at contraEq
  conv_lhs at contraEq => rw [Function.iterate_add_apply]
  conv_rhs at contraEq => rw [Function.iterate_add_apply]
  have collapse := ((hl _ _ odd24).symm.trans contraEq).trans (hl _ _ even24)
  rw [show Int.fib^[l] (17:ℤ) = ((Nat.fib^[l] 17:ℕ):ℤ) by simpa using castIter l 17,
    show Int.fib^[l] (13:ℤ) = ((Nat.fib^[l] 13:ℕ):ℤ) by simpa using castIter l 13] at collapse
  have hnEq := Int.natCast_modEq_iff.mp collapse
  rcases obstruction hn hn2 hn4 with hd|⟨p,hp,hn',hd⟩
  · exact zeroDetectEight l (hnEq.of_dvd hd)
  · exact zeroDetect h5 rank cl hp hn' (cf p hp hd) l (hnEq.of_dvd hd)

private def smallStep (x : ℕ) := Nat.fib x % 24

private lemma track24 (i : ℕ) (x : ℤ) (r : ℕ) (h : x ≡ (r:ℤ) [ZMOD 24]) :
    Int.fib^[i] x ≡ ((smallStep^[i] r:ℕ):ℤ) [ZMOD 24] := by
  induction i with
  | zero => exact h
  | succ i ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply']
    have hh := A395523C1.oneTransfer (p:=24) (n:=24) (by decide) (by decide) ih
    apply hh.trans
    rw [Int.fib_natCast]
    apply Int.natCast_modEq_iff.mpr
    simp [smallStep, Nat.ModEq]

set_option maxRecDepth 4096 in
theorem period24 : eventualPeriod 24 2 := by
  have check : ∀ r : Fin 24, smallStep^[6] r.val = smallStep^[4] r.val := by decide
  refine ⟨4,?_⟩
  intro m hm x
  obtain ⟨s,hs⟩ : ∃ s, m=4+s := ⟨m-4,by omega⟩
  let y := Int.fib^[s] x
  let r : Fin 24 := ⟨(y%24).toNat,by omega⟩
  have he : y ≡ (r.val:ℤ) [ZMOD 24] := by
    change y%24 = (((y%24).toNat:ℤ)%24)
    omega
  rw [hs, show 4+s+2=6+s by omega, Function.iterate_add_apply, Function.iterate_add_apply]
  exact (track24 6 y r.val he).trans ((check r) ▸ (track24 4 y r.val he).symm)

end OMA.A395523Zero

namespace A395523C1
open OMA.S_oeis_a395523

private lemma zr {n : ℕ} (h : 0<n) : ∃ t, 0<t ∧ n∣Nat.fib t :=
  ⟨pisano n,pisano_pos h,Nat.modEq_zero_iff_dvd.mp ((pisano_dvd_iff h).mp (dvd_refl _)).1⟩

private lemma iterPos {n : ℕ} (h : 0<n) (i : ℕ) : 0<pisano^[i] n := by
  induction i with
  | zero => exact h
  | succ i ih => rw [Function.iterate_succ_apply']; exact pisano_pos ih

private lemma iterDiv {p n : ℕ} (hp : 0<p) (hn : 0<n) (h : p∣n) (i : ℕ) :
    pisano^[i] p ∣ pisano^[i] n := by
  induction i with
  | zero => exact h
  | succ i ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply']
    exact pisano_mono_dvd (iterPos hn i) ih (iterPos hp i)

private lemma downClass {x y : ℕ} (hx : 0<x) (hy : 0<y) (h : x∣y)
    (cy : towerEnds y 24) : towerEnds x 24 := by
  obtain ⟨i,hi⟩ := cy
  exact ⟨i,(iterDiv hx hy h i).trans hi⟩

private lemma nextClass {x : ℕ} (hx : 0<x) (cx : towerEnds x 24) : towerEnds (pisano x) 24 := by
  obtain ⟨i,hi⟩ := cx
  refine ⟨i,?_⟩
  rw [← Function.iterate_succ_apply, Function.iterate_succ_apply']
  apply (pisano_mono_dvd (by decide : 0<24) hi (iterPos hx i)).trans
  exact (pisano_dvd_iff (by decide : 0<24)).mpr (by decide)

private lemma fiveOutside : ¬towerEnds 5 24 := by
  have rs := rank_spec (zr (by decide : 0<5))
  have r5 : rank 5 = 5 := by
    have hd := (rank_nat (zr (by decide : 0<5)) 5).mp (by decide)
    apply ((Nat.dvd_prime (by decide : Nat.Prime 5)).mp hd).resolve_left
    intro he
    have h := rs.2
    rw [he] at h
    exact (by decide : ¬5∣Nat.fib 1) h
  have h5 : 5∣pisano 5 := by
    have h := (rank_nat (zr (by decide : 0<5)) _).mp
      (Nat.modEq_zero_iff_dvd.mp ((pisano_dvd_iff (by decide : 0<5)).mp (dvd_refl _)).1)
    rwa [r5] at h
  have h (i : ℕ) : 5∣pisano^[i] 5 := by
    induction i with
    | zero => exact dvd_refl 5
    | succ j ih =>
      rw [Function.iterate_succ_apply']
      exact h5.trans (pisano_mono_dvd (iterPos (by decide : 0<5) j) ih (by decide))
  intro ⟨i,hi⟩
  exact (by decide : ¬5∣24) ((h i).trans hi)

theorem zeroFinish {n : ℕ} (hn : 1<n) (hn2 : n≠2) (hn4 : n≠4) (ht : towerEnds n 24) :
    leastPeriod n 2 := by
  have hn' : 0<n := by omega
  have tr := fromTerminal (fun _ => pisano_pos) (fun _ h => (pisano_dvd_iff h).mp (dvd_refl _)) hn' ht
  apply OMA.A395523Zero.zeroBridge (C := fun x => towerEnds x 24) (z := rank) fiveOutside
    (fun _ hp => rank_nat (zr hp.pos)) ?_ hn hn2 hn4
    (fun _ hp hd => downClass hp.pos hn' hd ht) tr (periodDown tr OMA.A395523Zero.period24)
  intro p hp hc q hq hd _
  have hdiv : rank p ∣ pisano p :=
    (rank_nat (zr hp.pos) _).mp (Nat.modEq_zero_iff_dvd.mp ((pisano_dvd_iff hp.pos).mp (dvd_refl _)).1)
  exact downClass hq.pos (pisano_pos hp.pos) (hd.trans hdiv) (nextClass hp.pos hc)

end A395523C1

namespace A395523C1
open OMA.S_oeis_a395523

/-- Two successive moduli have a common iterate m dividing 24 times a power of five.
Take the full power of five occurring in m, so that the lower bound can also
be propagated back along each of the two towers. -/
theorem commonEnd {n : ℕ} (hn : 0<n) : ∃ l j : ℕ,
    (pisano^[l] (pisano n)) ∣ 24*5^j ∧ 5^j ∣ pisano^[l] (pisano n) := by
  obtain ⟨l,e,h⟩ := tower_exists (pisano_pos hn)
  obtain ⟨a,b,ha,hb,heq⟩ := exists_dvd_and_dvd_of_dvd_mul h
  obtain ⟨j,_,rfl⟩ := (Nat.dvd_prime_pow (by decide : Nat.Prime 5)).mp hb
  exact ⟨l,j,heq ▸ mul_dvd_mul_right ha _,heq ▸ dvd_mul_left _ _⟩

theorem transferAt {n k : ℕ} (hn : 0<n) (h : towerEnds n k) :
    ∃ l : ℕ, ∀ x y : ℤ, x ≡ y [ZMOD (k:ℤ)] →
      Int.fib^[l] x ≡ Int.fib^[l] y [ZMOD (n:ℤ)] :=
  fromTerminal (fun _ hp => pisano_pos hp) (fun _ hp => (pisano_dvd_iff hp).mp dvd_rfl) hn h

theorem leastFrom {n j l : ℕ} (hn : 1<n)
    (hd : pisano^[l] n ∣ 24*5^j) (hv : 5^j ∣ pisano^[l] n)
    (zeroCase : towerEnds n 24 → leastPeriod n 2)
    (positiveCase : ∀ i, 5^(i+1) ∣ pisano^[l] n →
      (∃ b : ℕ, ∀ x y : ℤ, x ≡ y [ZMOD ((24*5^(i+1):ℕ):ℤ)] →
        Int.fib^[b] x ≡ Int.fib^[b] y [ZMOD (n:ℤ)]) →
      ∀ t, eventualPeriod n t → 4*5^i ∣ t) :
    leastPeriod n (if j=0 then 2 else 4*5^(j-1)) := by
  cases j with
  | zero => exact zeroCase ⟨l,by simpa using hd⟩
  | succ i =>
    have tr := transferAt (n:=n) (k:=24*5^(i+1)) (by omega) ⟨l,hd⟩
    have large := A395523.verifiedSecondConjecture 24 (i+1) dvd_rfl (by omega)
    change leastPeriod n (4*5^i)
    exact ⟨by positivity, periodDown tr large.2.1,
      fun t ht hp => Nat.le_of_dvd ht (positiveCase i hv tr t hp)⟩

theorem commonFirst
    (exc : ∀ {n}, 1<n → 1<pisano n ∧ pisano n ≠ 2 ∧ pisano n ≠ 4)
    (pi1 : pisano 1 = 1)
    (zeroCase : ∀ {n}, 1<n → n≠2 → n≠4 → towerEnds n 24 → leastPeriod n 2)
    (positiveCase : ∀ {n}, 0<n → ∀ l i, 5^(i+1) ∣ pisano^[l] n →
      (∃ b : ℕ, ∀ x y : ℤ, x ≡ y [ZMOD ((24*5^(i+1):ℕ):ℤ)] →
        Int.fib^[b] x ≡ Int.fib^[b] y [ZMOD (n:ℤ)]) →
      ∀ t, eventualPeriod n t → 4*5^i ∣ t) : conjectureOne := by
  intro n hn hn2 hn4
  by_cases h1 : n=1
  · subst n
    have h : leastPeriod 1 1 :=
      ⟨by decide, ⟨0,fun _ _ _ => by simp [Int.ModEq]⟩,fun _ ht _ => ht⟩
    exact ⟨1,h,by simpa only [pi1] using h⟩
  have hgt : 1<n := by omega
  obtain ⟨hpg,hp2,hp4⟩ := exc hgt
  obtain ⟨l,j,hd,hv⟩ := commonEnd hn
  have hd' : pisano^[l+1] n ∣ 24*5^j := hd
  have hv' : 5^j ∣ pisano^[l+1] n := hv
  exact ⟨_,leastFrom hgt hd' hv' (zeroCase hgt hn2 hn4) (positiveCase hn (l+1)),
    leastFrom hpg hd hv (zeroCase hpg hp2 hp4) (positiveCase (pisano_pos hn) l)⟩

end A395523C1

namespace A395523C1
open OMA.S_oeis_a395523

theorem verifiedFirstConjecture : conjectureOne :=
  commonFirst pisano_nonexceptional pisano_one zeroFinish (fun hn l i =>
    positive_lower pisano_two rank_three rank_five (h:=l) (j:=i) hn)

end A395523C1

theorem OMA.solution : OMA.S_oeis_a395523.conjectureOne ∧ OMA.S_oeis_a395523.conjectureTwo := by
  exact ⟨A395523C1.verifiedFirstConjecture, A395523.verifiedSecondConjecture⟩
