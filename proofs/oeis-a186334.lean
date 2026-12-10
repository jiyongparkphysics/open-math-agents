import OMAStatements.S_oeis_a186334

/-!
Mathar's recurrence for OEIS A186334 follows from a polynomial identity.
The Catalan moment annihilates the differential operator below by the ratio
of successive Catalan numbers. The identity itself follows by two-step
induction on the profile polynomials.

The first accepted proof uses the same moment identity with formal power
series: https://github.com/lefttosolve2/open-math-agents/pull/30841.
-/

namespace CatalanTransform

open Polynomial Finset
open OMA.S_oeis_a186334

private noncomputable def geometric (n : ℕ) : Polynomial ℚ[X] := ∑ k ∈ range n, stepPoly^k

private lemma geometricStep (n : ℕ) :
    geometric (n+1) = 1 + stepPoly * geometric n := by
  simp only [geometric, sum_range_succ', pow_succ', pow_zero, mul_sum, add_comm]

private lemma profileStep (n : ℕ) : profile (n+2) = profile (n+1)+(1+X)*profile n := by
  have hx : (stepPoly^(n+1)).coeff n = 0 := by
    simp [stepPoly, mul_pow, coeff_mul_X_pow']
  have tailCoeff : (geometric (n+2)).coeff n = profile n := by
    simp only [geometric, profile, sum_range_succ (n:=n+1), coeff_add, hx, add_zero]
  have splitStep : stepPoly * geometric (n+2) =
      geometric (n+2)*X + (C (1+(X:ℚ[X]))*geometric (n+2))*X^2 := by
    unfold stepPoly
    ring
  change (geometric ((n+2)+1)).coeff (n+2) = _
  rw [geometricStep, splitStep, coeff_add, coeff_one, if_neg (by omega),
    zero_add, coeff_add, coeff_mul_X, coeff_mul_X_pow, coeff_C_mul, tailCoeff]
  rfl

private lemma profileZero : profile 0 = 1 := by
  norm_num [profile, stepPoly, sum_range_succ]

private lemma profileOne : profile 1 = 1 := by
  norm_num [profile, stepPoly, sum_range_succ, coeff_mul_X, coeff_one]

/-- The Catalan moment sends this polynomial to zero. -/
noncomputable def catalanOp (f : ℚ[X]) : ℚ[X] := (4*X-X^2)*f.derivative + (2-2*X)*f

/-- Adding two moment-zero terms to the conjectured recurrence gives a polynomial identity. -/
noncomputable def cert (m : ℕ) : ℚ[X] :=
  ((m:ℚ[X])+6)*profile (m+4) + 2*(-(m:ℚ[X])-5)*profile (m+3)
  + (-5*(m:ℚ[X])-16)*profile (m+2) + 2*(3*(m:ℚ[X])+8)*profile (m+1)
  + 5*((m:ℚ[X])+2)*profile m + 2*catalanOp (profile (m+2)) - catalanOp (profile (m+1))

lemma cert_zero (n : ℕ) : cert n = 0 := by
  induction n using Nat.twoStepInduction with
  | zero =>
    norm_num [cert, profileStep, profileZero, profileOne, catalanOp, derivative_add, derivative_mul]
    ring
  | one =>
    norm_num [cert, profileStep, profileZero, profileOne, catalanOp, derivative_add, derivative_mul]
    ring
  | more n h0 h1 =>
    have eqn : cert (n+2) = cert (n+1)+(1+X)*cert n := by
      simp only [cert, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat,
        Nat.add_assoc, Nat.reduceAdd]
      simp only [profileStep (n+4), profileStep (n+3), profileStep (n+2),
        profileStep (n+1), profileStep n,
        catalanOp, derivative_mul, derivative_add, derivative_one, derivative_X]
      ring
    simp [eqn,h0,h1]

private lemma catalanRatio (k : ℕ) :
    ((k:ℚ)+2)*(catalan (k+1):ℚ) = (4*(k:ℚ)+2)*(catalan k:ℚ) := by
  have hn : (k+2)*catalan (k+1) = (4*k+2)*catalan k := by
    apply Nat.eq_of_mul_eq_mul_left (Nat.succ_pos k)
    calc
      (k+1)*((k+2)*catalan (k+1)) = (k+1)*(k+1).centralBinom := by
        rw [← succ_mul_catalan_eq_centralBinom (k+1)]
      _ = 2*(2*k+1)*k.centralBinom := Nat.succ_mul_centralBinom_succ k
      _ = (k+1)*((4*k+2)*catalan k) := by
        rw [← succ_mul_catalan_eq_centralBinom k]
        ring
  exact_mod_cast hn

noncomputable abbrev mom := moment (fun j => (catalan j : ℚ))

private lemma momMonomial (j : ℕ) (r : ℚ) :
    mom (C r * X^j) = r*(catalan j:ℚ) := by
  rw [C_mul_X_pow_eq_monomial]
  simp [mom, moment, lsum_apply, sum_monomial_index, mul_comm]

private lemma moment_catalanOp (f : ℚ[X]) : mom (catalanOp f) = 0 := by
  induction f using Polynomial.induction_on' with
  | add u v hu hv =>
    have hadd : catalanOp (u+v) = catalanOp u + catalanOp v := by
      simp only [catalanOp, derivative_add]
      ring
    rw [hadd, map_add, hu, hv, add_zero]
  | monomial k r =>
    rw [← C_mul_X_pow_eq_monomial]
    have hd : X * derivative (C r * X^k) = C (r*(k:ℚ))*X^k := by
      cases k with
      | zero => simp
      | succ k =>
        rw [derivative_C_mul_X_pow, Nat.succ_sub_one, pow_succ]
        ring
    have hpear : catalanOp (C r*X^k) =
        C ((4*(k:ℚ)+2)*r)*X^k - C (((k:ℚ)+2)*r)*X^(k+1) := by
      unfold catalanOp
      rw [show 4*X-X^2 = (4-X)*(X : ℚ[X]) by ring, mul_assoc, hd, pow_succ]
      simp only [map_mul, map_add, map_ofNat]
      ring
    rw [hpear, map_sub, momMonomial, momMonomial]
    linear_combination -r * catalanRatio k

private lemma seqMom (n : ℕ) : OMA.S_oeis_a186334.sequence n = mom (profile n) := rfl

private lemma momentCert (m : ℕ) :
    ((m:ℚ)+6)*mom (profile (m+4))+2*(-(m:ℚ)-5)*mom (profile (m+3))
    + (-5*(m:ℚ)-16)*mom (profile (m+2)) + 2*(3*(m:ℚ)+8)*mom (profile (m+1))
    + 5*((m:ℚ)+2)*mom (profile m)=0 := by
  have h : ((m:ℚ)+6) • profile (m+4) + (2*(-(m:ℚ)-5)) • profile (m+3)
      + (-5*(m:ℚ)-16) • profile (m+2) + (2*(3*(m:ℚ)+8)) • profile (m+1)
      + (5*((m:ℚ)+2)) • profile m + (2:ℚ) • catalanOp (profile (m+2)) - catalanOp (profile (m+1)) = 0 := by
    simpa only [cert, smul_eq_C_mul, map_add, map_mul, map_sub, map_neg, map_natCast, map_ofNat]
      using cert_zero m
  have h' := congrArg (fun f => mom f) h
  simpa only [map_add, map_sub, map_smul, map_zero, moment_catalanOp, smul_eq_mul, mul_zero,
    add_zero, sub_zero] using h'

end CatalanTransform

open CatalanTransform OMA.S_oeis_a186334

theorem OMA.solution : type_of% @OMA.S_oeis_a186334.main := by
  intro m
  dsimp only
  simp only [seqMom]
  linear_combination momentCert m
