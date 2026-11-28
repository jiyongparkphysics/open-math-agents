import OMAStatements.S_oeis_a373783
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! The factorial series counts the orders of the seated people. Substitution counts the
short and long internal gaps. Differentiate and extract coefficients to obtain the recurrence. -/

namespace OMA.S_oeis_a373783

open PowerSeries

noncomputable def B : PowerSeries ℤ := PowerSeries.mk (fun j => ((j+1).factorial : ℤ))
noncomputable def U : PowerSeries ℤ := X^3 + X^4
noncomputable def C : PowerSeries ℤ := X*(1+X+X^2)^2
noncomputable def A : PowerSeries ℤ := C * B.subst U

private lemma factorial_ode :
    (X : PowerSeries ℤ)^2 * derivative ℤ B + (2*X-1)*B + 1 = 0 := by
  rw [sub_mul, one_mul, mul_assoc]
  ext n
  cases n with
  | zero =>
    simp [coeff_zero_eq_constantCoeff_apply, B, PowerSeries.constantCoeff_mk]
  | succ n =>
    cases n with
    | zero =>
      rw [show (2 : PowerSeries ℤ)*(X*B) = X*B + X*B by ring]
      simp [show (X : PowerSeries ℤ)^2 = X*X by ring, mul_assoc,
        coeff_succ_X_mul, coeff_one, coeff_zero_eq_constantCoeff_apply, B]
    | succ k =>
      simp only [map_add, map_sub, map_zero, coeff_one, Nat.succ_ne_zero, if_false, add_zero]
      rw [show (X : PowerSeries ℤ)^2 * derivative ℤ B = X * (X * derivative ℤ B) by ring,
        coeff_succ_X_mul, coeff_succ_X_mul, coeff_derivative]
      rw [show (2 : PowerSeries ℤ)*(X*B) = X*B + X*B by ring, map_add, coeff_succ_X_mul]
      simp only [B, coeff_mk]
      rw [Nat.factorial_succ ((k+1)+1), Nat.cast_mul, Nat.cast_succ]
      push_cast
      ring

theorem seating_ode :
    (X^4+3*X^5+4*X^6+3*X^7+X^8) * derivative ℤ A +
    (-3-7*X-7*X^2+X^3+15*X^4+16*X^5+9*X^6+3*X^7)*A +
    X*(3+4*X)*(1+X+X^2)^3 = 0 := by
  have hs : HasSubst U := HasSubst.of_constantCoeff_zero' (by simp [U])
  have hb := congrArg (substAlgHom (R := ℤ) hs) factorial_ode
  simp only [map_add, map_sub, map_mul, map_pow, map_ofNat, map_one, map_zero,
    substAlgHom_X] at hb
  rw [coe_substAlgHom] at hb
  change U^2 * (derivative ℤ B).subst U + (2*U-1)*B.subst U + 1 = 0 at hb
  rw [A, Derivation.leibniz, derivative_subst hs]
  simp only [C, U, Derivation.leibniz, map_add, derivative_one, derivative_X,
    derivative_pow, smul_eq_mul] at *
  linear_combination (X*(3+4*X)*(1+X+X^2)^3) * hb

private lemma gapFactor : U = X ^ 3 * (1 + X) := by
  unfold U
  ring

private lemma endpointPoly : (∑ l : Fin 3, (X : PowerSeries ℤ) ^ l.val) = 1+X+X^2 := by
  simp [Fin.sum_univ_succ]
  ring

private lemma layerExpansion (k : ℕ) :
    C * U^k = ∑ l : Fin 3, ∑ r : Fin 3, ∑ j ∈ Finset.range (k+1),
      PowerSeries.C (k.choose j : ℤ) * X^(1+3*k+l.val+r.val+j) := by
  calc
    C * U^k = (∑ l : Fin 3, X^l.val) * ((∑ r : Fin 3, X^r.val) *
          (X^(1+3*k) * (X+1)^k)) := by
      rw [endpointPoly, gapFactor, mul_pow, ← pow_mul, C, pow_add, pow_one, add_comm X 1]
      ring
    _ = _ := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl (fun l _ => ?_)
      rw [Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun r _ => ?_)
      rw [add_pow, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      simp only [one_pow, mul_one, map_natCast, pow_add, pow_one]
      ring

private lemma layerCount (n k : ℕ) :
    coeff n (C * U^k) = ∑ l : Fin 3, ∑ r : Fin 3, ∑ j ∈ Finset.range (k+1),
      if n = 1+3*k+l.val+r.val+j then (k.choose j : ℤ) else 0 := by
  rw [layerExpansion]
  simp only [map_sum, coeff_C_mul, coeff_X_pow]
  simp only [mul_ite, mul_one, mul_zero]

private lemma coeffCut (n d : ℕ) (hd : d ≤ n) :
    coeff d (B.subst U) = coeff d (∑ k ∈ Finset.range (n+1),
      PowerSeries.C ((k+1).factorial : ℤ) * U^k) := by
  have hu : HasSubst U := HasSubst.of_constantCoeff_zero' (by simp [U])
  rw [coeff_subst' hu, map_sum]
  calc
    _ = ∑ k ∈ Finset.range (n+1), coeff k B • coeff d (U^k) := by
      apply finsum_eq_sum_of_support_subset
      intro k hk
      by_contra h
      have hk' : n < k := by simpa using h
      have hz : coeff d (U^k) = 0 := by
        rw [gapFactor, mul_pow, ← pow_mul, coeff_X_pow_mul', if_neg (by omega)]
      exact hk (by simp [hz])
    _ = _ := by
      refine Finset.sum_congr rfl (fun k _ => ?_)
      rw [coeff_C_mul]
      simp [B]

theorem seating_coeff (n : ℕ) : coeff n A = (a n : ℤ) := by
  have cut : coeff n A = coeff n (C * (∑ k ∈ Finset.range (n+1),
      PowerSeries.C ((k+1).factorial : ℤ) * U^k)) := by
    rw [A, coeff_mul, coeff_mul]
    refine Finset.sum_congr rfl (fun p hp => ?_)
    have hsum := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
    rw [coeffCut n p.2 (by omega)]
  rw [cut, Finset.mul_sum, map_sum]
  simp_rw [show ∀ k : ℕ, C * (PowerSeries.C ((k+1).factorial : ℤ) * U^k) =
      PowerSeries.C ((k+1).factorial : ℤ) * (C * U^k) by intro k; ring,
    coeff_C_mul, layerCount]
  rw [Finset.sum_range_succ]
  have ht : ∀ (l r : Fin 3) (j : ℕ), n ≠ 1+3*n+l.val+r.val+j := by intros; omega
  simp only [ht, if_false, Finset.sum_const_zero, mul_zero, add_zero]
  simp [a, Nat.cast_ite]

/-- Beyond degree eight the polynomial forcing term vanishes. The remaining
coefficients of the first-order equation give von Brömssen's recurrence. -/
theorem recurrence_of_ode {K : Type*} [CommRing K] (A : PowerSeries K)
    (h : (X^4+3*X^5+4*X^6+3*X^7+X^8) * derivative K A +
      (-3-7*X-7*X^2+X^3+15*X^4+16*X^5+9*X^6+3*X^7)*A +
      X*(3+4*X)*(1+X+X^2)^3 = 0)
    (n : ℕ) (hn : 9 ≤ n) :
    3 * coeff n A = -7 * coeff (n-1) A - 7 * coeff (n-2) A +
      ((n : K)-2) * coeff (n-3) A + 3*((n : K)+1) * coeff (n-4) A +
      4*((n : K)-1) * coeff (n-5) A + 3*((n : K)-3) * coeff (n-6) A +
      ((n : K)-4) * coeff (n-7) A := by
  let D := derivative K A
  have hP : (X^4+3*X^5+4*X^6+3*X^7+X^8)*D =
      X^4*D + 3 • (X^5*D) + 4 • (X^6*D) + 3 • (X^7*D) + X^8*D := by
    simp only [nsmul_eq_mul]; ring
  have hQ : (-3-7*X-7*X^2+X^3+15*X^4+16*X^5+9*X^6+3*X^7)*A =
      -(3 • A) - 7 • (X^1*A) - 7 • (X^2*A) + X^3*A + 15 • (X^4*A) +
      16 • (X^5*A) + 9 • (X^6*A) + 3 • (X^7*A) := by
    simp only [nsmul_eq_mul]; ring
  have hR : (X*(3+4*X)*(1+X+X^2)^3 : PowerSeries K) = 3 • X^1 + 13 • X^2 + 30 • X^3 +
      45 • X^4 + 46 • X^5 + 33 • X^6 + 15 • X^7 + 4 • (X^8 : PowerSeries K) := by
    simp only [nsmul_eq_mul]; ring
  change _ * D + _ + _ = 0 at h
  rw [hP, hQ, hR] at h
  have hc := congrArg (coeff n (R := K)) h
  simp only [map_add, map_sub, map_neg, map_nsmul, map_zero] at hc
  simp (disch := omega) only [coeff_X_pow_mul', coeff_X_pow, if_pos, if_neg, D,
    coeff_derivative, nsmul_eq_mul, Nat.cast_ofNat, mul_zero, add_zero] at hc
  simp (disch := omega) only [Nat.cast_sub, Nat.cast_ofNat] at hc
  simp only [show n-4+1 = n-3 by omega, show n-5+1 = n-4 by omega,
    show n-6+1 = n-5 by omega, show n-7+1 = n-6 by omega, show n-8+1 = n-7 by omega] at hc
  linear_combination -hc

end OMA.S_oeis_a373783

open OMA.S_oeis_a373783 in
theorem OMA.solution : type_of% @OMA.S_oeis_a373783.main := by
  intro n hn
  simpa only [seating_coeff] using recurrence_of_ode A seating_ode n hn
