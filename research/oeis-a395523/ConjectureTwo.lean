import Mathlib.Data.Int.Fib.Basic
import Mathlib.Data.Int.ModEq
import Mathlib.Order.Lattice.Nat
import Mathlib.Logic.Function.Iterate
import Mathlib.Data.Nat.ModEq
import Mathlib.Algebra.Polynomial.Eval.Defs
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

/-! A395523, Jianing Song’s second conjecture. Checked with Lean 4.33.1. -/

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
