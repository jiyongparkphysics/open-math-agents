import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.RingTheory.PowerSeries.WellKnown
import Mathlib.RingTheory.PowerSeries.NoZeroDivisors
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.RingTheory.PowerSeries.Catalan
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Int.ModEq
import Mathlib.RingTheory.PowerSeries.Expand
import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.Algebra.CharP.Algebra

/-!
# A219197 and the odd-indexed terms of A183161

For every natural number n, A219197(n) is congruent modulo eight to
A183161(2n+1). The main theorem is
`OddEight.Canonical.a219197_odd_a183161_mod8`. Its sequences are the unique
normalized integral square roots of the two explicit binomial sums. The
universal formulation is `OddEight.a219197_odd_a183161_mod8`.

The first part adapts CubeJerry's ternary-series, Fibonacci-polynomial
and integral Lagrange-inversion lemmas from Left to Solve PR 33262:
https://github.com/lefttosolve2/open-math-agents/blob/b7b3c323529f5dc783e5d465ba314166a4485490/proofs/oeis-a219197.lean
Chain.Ren's proof for A183161 supplies historical context for the common
generating function:
https://github.com/Asakitan/oeis-a183161/blob/c5d741da486316dae89469804fd65b47b905ce38/PROOF.md
Sequence definitions: https://oeis.org/A219197 and https://oeis.org/A183161.

Modulo-eight comparison and verification by jiyongparkphysics with Codex (GPT-6).
Checked with Lean 4.33.1 and Mathlib 0df444a360eaa60ab8c11dca51a86af692955474.
From a Mathlib v4.33.1 project run `lake env lean OddSubsequence.lean`.
-/

section

/-!
The ternary-series, Fibonacci-polynomial, and integral Lagrange inversion
lemmas in this file are due to @CubeJerry, from Left to Solve submission #33262,
the original proof of the A219197 residue problem. The related A183161
result is due to Chain.Ren (github.com/Asakitan/oeis-a183161).
-/
open PowerSeries

namespace A219197Ternary

noncomputable def F : PowerSeries ℤ := X * (1 - X) ^ 2

lemma F_zero : constantCoeff F = 0 := by simp [F]

lemma F_one : coeff 1 F = 1 := by
  change coeff (0 + 1) (X * (1 - X) ^ 2 : PowerSeries ℤ) = 1
  rw [coeff_succ_X_mul]
  simp

noncomputable def U : PowerSeries ℤ :=
  F.substInvOfIsUnit (by rw [F_one]; exact isUnit_one)

lemma U_zero : constantCoeff U = 0 := by simp [U]

lemma U_hasSubst : HasSubst U := by
  exact HasSubst.substInvOfIsUnit _ _

lemma F_subst_U : F.subst U = X := by
  exact subst_substInvOfIsUnit_right F F_zero _

lemma U_subst_F : U.subst F = X := by
  exact subst_substInvOfIsUnit_left F F_zero _

lemma U_eq : U * (1 - U) ^ 2 = X := by
  have h := subst_substInvOfIsUnit_right F F_zero
    (show IsUnit (coeff 1 F) by rw [F_one]; exact isUnit_one)
  change F.subst U = X at h
  rw [← coe_substAlgHom U_hasSubst] at h
  change substAlgHom U_hasSubst (X * (1 - X) ^ 2 : PowerSeries ℤ) = X at h
  simpa only [map_mul, map_pow, map_sub, map_one, substAlgHom_X] using h

noncomputable def G : PowerSeries ℤ := (1 - U).invOfUnit 1

lemma G_zero : constantCoeff G = 1 := by simp [G]

lemma G_inverse : (1 - U) * G = 1 := by
  exact mul_invOfUnit _ 1 (by simp [U_zero])

lemma G_eq : G = 1 + X * G ^ 3 := by
  have hx : X * G ^ 3 = U * G := by
    rw [← U_eq]
    calc
      U * (1 - U) ^ 2 * G ^ 3 = U * G * ((1 - U) * G) ^ 2 := by ring
      _ = U * G := by rw [G_inverse]; ring
  rw [hx]
  linear_combination G_inverse

end A219197Ternary

open Finset PowerSeries
namespace A219197Binomial

lemma coeff_X_mul (p : PowerSeries ℤ) (n : ℕ) : coeff (n + 1) (X * p) = coeff n p := by
  simpa only [pow_one] using coeff_X_pow_mul p 1 n

lemma coeff_mul_X (p : PowerSeries ℤ) (n : ℕ) : coeff (n + 1) (p * X) = coeff n p := by
  simpa only [pow_one] using coeff_mul_X_pow p 1 n

noncomputable def fib : ℕ → PowerSeries ℤ
  | 0 => 1
  | 1 => 1
  | n + 2 => fib (n + 1) + X * fib n

lemma fib_zero : fib 0 = 1 := rfl
lemma fib_one : fib 1 = 1 := rfl
lemma fib_add_two (n : ℕ) : fib (n + 2) = fib (n + 1) + X * fib n := rfl

lemma fib_coeff (m k : ℕ) : coeff k (fib m) = ((m - k).choose k : ℤ) := by
  induction m using Nat.twoStepInduction generalizing k with
  | zero =>
    cases k <;> simp [fib]
  | one =>
    cases k with
    | zero => simp [fib]
    | succ k => cases k <;> simp [fib]
  | more m ih₀ ih₁ =>
    cases k with
    | zero =>
      rw [fib_add_two, map_add, coeff_zero_X_mul, add_zero, ih₁]
      simp
    | succ k =>
      rw [fib_add_two, map_add, coeff_X_mul, ih₁, ih₀]
      by_cases hk : k ≤ m
      · have h₁ : m + 1 - (k + 1) = m - k := by omega
        have h₂ : m + 2 - (k + 1) = m - k + 1 := by omega
        rw [h₁, h₂, Nat.choose_succ_succ, Nat.cast_add]
        ring
      · have h₁ : m - k = 0 := by omega
        have h₂ : m + 1 - (k + 1) = 0 := by omega
        have h₃ : m + 2 - (k + 1) < k + 1 := by omega
        rw [h₁, h₂, Nat.choose_zero_succ, Nat.choose_eq_zero_of_lt h₃]
        have hk₀ : 0 < k := by omega
        rw [Nat.choose_eq_zero_of_lt hk₀]
        norm_num

lemma fib_add (m n : ℕ) :
    fib (m + n + 2) = fib (m + 1) * fib (n + 1) + X * fib m * fib n := by
  induction n using Nat.twoStepInduction with
  | zero => simp [fib_add_two, fib_zero, fib_one]
  | one =>
    simp only [fib_add_two, fib_one, fib_zero]
    norm_num [fib_one]
    ring
  | more n ih₀ ih₁ =>
    have h : m + (n + 2) + 2 = (m + n + 2) + 2 := by omega
    rw [h, fib_add_two]
    have h' : m + n + 2 + 1 = m + (n + 1) + 2 := by omega
    rw [h', ih₁, ih₀]
    simp only [show n + 1 + 1 = n + 2 from by omega,
      show n + 2 + 1 = (n + 1) + 2 from by omega, fib_add_two]
    ring

noncomputable def geo : PowerSeries ℤ := PowerSeries.mk 1
noncomputable def evenGeo : PowerSeries ℤ := PowerSeries.subst (X ^ 2) geo

lemma geo_mul : geo * (1 - X) = 1 := mk_one_mul_one_sub_eq_one ℤ

lemma evenGeo_mul : evenGeo * (1 - X ^ 2) = 1 := by
  have hx : HasSubst (X ^ 2 : PowerSeries ℤ) := HasSubst.X_pow (by decide)
  have h := congrArg (PowerSeries.substAlgHom (R := ℤ) hx) geo_mul
  simpa only [map_mul, map_sub, map_one, substAlgHom_X, coe_substAlgHom, evenGeo] using h

lemma evenGeo_add : evenGeo * (1 + X) = geo := by
  calc
    evenGeo * (1 + X) = evenGeo * (1 - X ^ 2) * geo := by
      calc
        _ = evenGeo * (1 + X) * (geo * (1 - X)) := by rw [geo_mul, mul_one]
        _ = _ := by ring
    _ = geo := by rw [evenGeo_mul, one_mul]

lemma constant_evenGeo : constantCoeff evenGeo = 1 := by
  have h := congrArg constantCoeff evenGeo_mul
  simpa using h

lemma coeff_geo_pow (q n : ℕ) : coeff n (geo ^ (q + 1)) = ((q + n).choose n : ℤ) := by
  rw [geo, mk_one_pow_eq_mk_choose_add, coeff_mk]
  congr 1
  exact Nat.choose_symm_add

lemma coeff_diagonal (q n : ℕ) :
    coeff n ((fib (q + n)) ^ 2) = coeff n (evenGeo * geo ^ (2 * q)) := by
  induction n with
  | zero =>
    simp only [coeff_zero_eq_constantCoeff_apply, map_pow, map_mul, constant_evenGeo,
      one_mul, Nat.add_zero]
    rw [← coeff_zero_eq_constantCoeff_apply, fib_coeff]
    simp [geo]
  | succ n ih =>
    have h := congrArg (coeff (n + 1)) (fib_add (q + n) (q + n))
    have hi : q + n + (q + n) + 2 = 2 * (q + n + 1) := by omega
    rw [hi, map_add] at h
    simp only [mul_assoc, ← sq, coeff_X_mul, fib_coeff] at h
    have hs : 2 * (q + n + 1) - (n + 1) = 2 * q + n + 1 := by omega
    rw [hs] at h
    have hg : (evenGeo * geo ^ (2 * q)) * (1 + X) = geo ^ (2 * q + 1) := by
      calc
        _ = (evenGeo * (1 + X)) * geo ^ (2 * q) := by ring
        _ = _ := by rw [evenGeo_add, pow_succ']
    have hgc := congrArg (coeff (n + 1)) hg
    rw [mul_add, mul_one, map_add, coeff_mul_X, coeff_geo_pow] at hgc
    rw [ih] at h
    have hn : q + (n + 1) = q + n + 1 := by omega
    rw [hn]
    simp only [Nat.add_assoc] at h hgc ⊢
    linarith

lemma finite_bridge (n : ℕ) :
    coeff n (evenGeo * geo ^ (2 * n + 2)) =
      ((∑ k ∈ range (n + 1), (n + k + 1).choose (n - k) *
        (2 * n - k + 1).choose k : ℕ) : ℤ) := by
  have h := coeff_diagonal (n + 1) n
  have h₁ : n + 1 + n = 2 * n + 1 := by omega
  have h₂ : 2 * (n + 1) = 2 * n + 2 := by omega
  rw [h₁, h₂] at h
  rw [← h, sq, coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  push_cast
  apply sum_congr rfl
  intro k hk
  simp only [fib_coeff]
  have hk' : k ≤ n := by simpa only [mem_range, Nat.lt_succ_iff] using hk
  have ha : 2 * n + 1 - (n - k) = n + k + 1 := by omega
  have hb : 2 * n + 1 - k = 2 * n - k + 1 := by omega
  rw [ha, hb]
  ring

end A219197Binomial

open PowerSeries
open scoped PowerSeries

namespace A219197Lagrange

abbrev PS := PowerSeries ℤ

lemma inverse_power_derivative (h : PSˣ) (m : ℕ) :
    derivative ℤ ((↑h⁻¹ : PS) ^ (m + 1)) =
      -((m + 1 : ℕ) : PS) * (↑h⁻¹ : PS) ^ (m + 2) * derivative ℤ (↑h : PS) := by
  rw [derivative_pow, derivative_inv]
  simp only [Nat.add_sub_cancel]
  push_cast
  ring

lemma unit_residue_zero (h : PSˣ) (m : ℕ) :
    coeff (m + 1) ((↑h⁻¹ : PS) ^ (m + 1)) +
      coeff m ((↑h⁻¹ : PS) ^ (m + 2) * derivative ℤ (↑h : PS)) = 0 := by
  have hd := congrArg (coeff m) (inverse_power_derivative h m)
  rw [coeff_derivative] at hd
  have hc : coeff m
      (-((m + 1 : ℕ) : PS) * (↑h⁻¹ : PS) ^ (m + 2) * derivative ℤ (↑h : PS)) =
      -((m + 1 : ℕ) : ℤ) *
        coeff m ((↑h⁻¹ : PS) ^ (m + 2) * derivative ℤ (↑h : PS)) := by
    rw [mul_assoc, ← map_natCast (C (R := ℤ)), ← map_neg, coeff_C_mul]
  rw [hc] at hd
  have hn : ((m + 1 : ℕ) : ℤ) ≠ 0 := by omega
  apply (mul_eq_zero.mp (show ((m + 1 : ℕ) : ℤ) *
      (coeff (m + 1) ((↑h⁻¹ : PS) ^ (m + 1)) +
        coeff m ((↑h⁻¹ : PS) ^ (m + 2) * derivative ℤ (↑h : PS))) = 0 by
    push_cast at hd ⊢
    linear_combination hd)).resolve_left hn

lemma unit_kernel (h : PSˣ) (m : ℕ) :
    coeff m (((↑h : PS) + X * derivative ℤ (↑h : PS)) * (↑h⁻¹ : PS) ^ (m + 1)) =
      if m = 0 then 1 else 0 := by
  have heq : ((↑h : PS) + X * derivative ℤ (↑h : PS)) * (↑h⁻¹ : PS) ^ (m + 1) =
      (↑h⁻¹ : PS) ^ m +
        X * ((↑h⁻¹ : PS) ^ (m + 1) * derivative ℤ (↑h : PS)) := by
    rw [add_mul, pow_succ]
    have hinv : (↑h : PS) * (↑h⁻¹ : PS) = 1 := h.val_inv
    calc
      _ = (↑h⁻¹ : PS) ^ m * ((↑h : PS) * (↑h⁻¹ : PS)) +
          X * ((↑h⁻¹ : PS) ^ m * (↑h⁻¹ : PS) * derivative ℤ (↑h : PS)) := by ring
      _ = _ := by rw [hinv]; ring
  rw [heq]
  cases m with
  | zero => simp
  | succ m =>
    rw [map_add]
    rw [mul_comm X, coeff_succ_mul_X]
    simpa only [Nat.succ_eq_add_one, Nat.add_assoc, Nat.reduceAdd,
      Nat.add_eq_zero_iff, one_ne_zero, and_false, if_false] using unit_residue_zero h m

lemma kernel_monomial (h : PSˣ) (n k : ℕ) :
    coeff n ((X * (↑h : PS)) ^ k * derivative ℤ (X * (↑h : PS)) *
      (↑h⁻¹ : PS) ^ (n + 1)) = if n = k then 1 else 0 := by
  have hd : derivative ℤ (X * (↑h : PS)) = (↑h : PS) + X * derivative ℤ (↑h : PS) := by
    simp only [Derivation.leibniz, derivative_X, smul_eq_mul]
    ring
  rw [hd, mul_pow]
  by_cases hkn : k ≤ n
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hkn
    have hp : (↑h : PS)^k * (↑h⁻¹ : PS)^(k + m + 1) = (↑h⁻¹ : PS)^(m+1) := by
      have hinv : (↑h : PS) * (↑h⁻¹ : PS) = 1 := h.val_inv
      rw [Nat.add_assoc, pow_add]
      rw [← mul_assoc, ← mul_pow, hinv, one_pow, one_mul]
    have heq : X^k * (↑h : PS)^k * ((↑h : PS) + X * derivative ℤ (↑h : PS)) *
        (↑h⁻¹ : PS)^(k + m + 1) =
        X^k * (((↑h : PS) + X * derivative ℤ (↑h : PS)) * (↑h⁻¹ : PS)^(m+1)) := by
      calc
        _ = X^k * (((↑h : PS) + X * derivative ℤ (↑h : PS)) *
            ((↑h : PS)^k * (↑h⁻¹ : PS)^(k+m+1))) := by ring
        _ = _ := by rw [hp]
    rw [heq, Nat.add_comm k m, coeff_X_pow_mul, unit_kernel]
    simp only [Nat.add_eq_right]
  · rw [show X^k * (↑h : PS)^k * ((↑h : PS) + X * derivative ℤ (↑h : PS)) *
        (↑h⁻¹ : PS)^(n+1) = X^k *
        ((↑h : PS)^k * ((↑h : PS) + X * derivative ℤ (↑h : PS)) * (↑h⁻¹ : PS)^(n+1)) by ring,
      coeff_X_pow_mul', if_neg hkn, if_neg (by omega)]

lemma coeff_subst_bounded (g H : PS) (n i : ℕ) (hi : i ≤ n) :
    coeff i (g.subst (X * H)) =
      coeff i (∑ k ∈ Finset.range (n+1), C (coeff k g) * (X * H)^k) := by
  have hF : HasSubst (X * H) := PowerSeries.HasSubst.of_constantCoeff_zero
    (show constantCoeff (X * H) = 0 by simp)
  rw [coeff_subst' hF]
  simp only [smul_eq_mul, map_sum, coeff_C_mul]
  apply finsum_eq_sum_of_support_subset
  intro k hk
  change coeff k g * coeff i ((X * H)^k) ≠ 0 at hk
  simp only [Finset.mem_coe, Finset.mem_range]
  by_contra hkn
  have hki : ¬ k ≤ i := by omega
  simp [mul_pow, coeff_X_pow_mul', hki] at hk

lemma coeff_mul_congr_bounded (f g K : PS) (n : ℕ)
    (h : ∀ i ≤ n, coeff i f = coeff i g) :
    coeff n (f*K) = coeff n (g*K) := by
  rw [coeff_mul, coeff_mul]
  apply Finset.sum_congr rfl
  rintro ⟨i,j⟩ hij
  rw [h i (by have := Finset.HasAntidiagonal.mem_antidiagonal.mp hij; omega)]

lemma lagrange_coefficient (g : PS) (h : PSˣ) (n : ℕ) :
    coeff n (g.subst (X * (↑h : PS)) * derivative ℤ (X * (↑h : PS)) *
      (↑h⁻¹ : PS)^(n+1)) = coeff n g := by
  let T : PS := ∑ k ∈ Finset.range (n+1), C (coeff k g) * (X * (↑h : PS))^k
  have ht : coeff n (g.subst (X * (↑h : PS)) *
      (derivative ℤ (X * (↑h : PS)) * (↑h⁻¹ : PS)^(n+1))) =
      coeff n (T * (derivative ℤ (X * (↑h : PS)) * (↑h⁻¹ : PS)^(n+1))) := by
    apply coeff_mul_congr_bounded
    intro i hi
    exact coeff_subst_bounded g (↑h : PS) n i hi
  rw [mul_assoc, ht]
  simp only [T, Finset.sum_mul, map_sum, mul_assoc, coeff_C_mul]
  simp_rw [← mul_assoc ((X * (↑h : PS))^_) (derivative ℤ (X * (↑h : PS)))
      ((↑h⁻¹ : PS)^(n+1)), kernel_monomial]
  simp

theorem lagrange_diagonal (P U : PS) (h : PSˣ)
    (hU : constantCoeff U = 0)
    (hUF : U.subst (X * (↑h : PS)) = X) (n : ℕ) :
    coeff n (P.subst U * derivative ℤ U) =
      coeff n (P * (↑h⁻¹ : PS)^(n+1)) := by
  have hUs : HasSubst U := PowerSeries.HasSubst.of_constantCoeff_zero hU
  have hFs : HasSubst (X * (↑h : PS)) := PowerSeries.HasSubst.of_constantCoeff_zero
    (show constantCoeff (X * (↑h : PS)) = 0 by simp)
  have hdiff : (derivative ℤ U).subst (X * (↑h : PS)) *
      derivative ℤ (X * (↑h : PS)) = 1 := by
    rw [← derivative_subst hFs, hUF, derivative_X]
  have hcomp : PowerSeries.subst ((X : PS) * (↑h : PS))
      ((P.subst U : PS) * derivative ℤ U) *
      derivative ℤ (X * (↑h : PS)) = P := by
    rw [subst_mul hFs, subst_comp_subst_apply hUs hFs, hUF, X_subst,
      mul_assoc, hdiff, mul_one]
  have hlag := lagrange_coefficient (P.subst U * derivative ℤ U) h n
  rw [hcomp] at hlag
  exact hlag.symm

noncomputable def oneMinusXUnit : PSˣ :=
  Units.mkOfMulEqOne (1-X) (PowerSeries.mk 1) (by
    rw [mul_comm]
    exact mk_one_mul_one_sub_eq_one ℤ)

@[simp] lemma oneMinusXUnit_val : (oneMinusXUnit : PS) = 1-X := rfl
@[simp] lemma oneMinusXUnit_inv_val : (↑oneMinusXUnit⁻¹ : PS) = PowerSeries.mk 1 := rfl

noncomputable def evenGeo : PS := (PowerSeries.mk 1 : PS).subst (X^2)

lemma evenGeo_mul (U : PS) (hU : constantCoeff U = 0) :
    evenGeo.subst U * (1-U^2) = 1 := by
  have hUs : HasSubst U := PowerSeries.HasSubst.of_constantCoeff_zero hU
  have hX2 : HasSubst ((X : PS)^2) := .X_pow (by decide)
  have hbase : evenGeo * (1-X^2) = 1 := by
    have hh := congrArg (substAlgHom (R := ℤ) hX2) (mk_one_mul_one_sub_eq_one ℤ)
    simpa only [map_mul, map_sub, map_one, substAlgHom_X, coe_substAlgHom, evenGeo] using hh
  have hh := congrArg (substAlgHom (R := ℤ) hUs) hbase
  simpa only [map_mul, map_sub, map_one, map_pow, substAlgHom_X, coe_substAlgHom] using hh

theorem diagonal_formula (U : PS) (hU : constantCoeff U = 0)
    (hUF : U.subst ((X : PS)*(1-X)^2) = X) (n : ℕ) :
    coeff n (evenGeo.subst U * derivative ℤ U) =
      coeff n (evenGeo * (PowerSeries.mk 1 : PS)^(2*n+2)) := by
  have hh := lagrange_diagonal evenGeo U (oneMinusXUnit^2) hU (by
    simpa only [Units.val_pow_eq_pow_val, oneMinusXUnit_val] using hUF) n
  simpa only [Units.inv_pow_eq_pow_inv, oneMinusXUnit_inv_val,
    ← pow_mul, Nat.mul_add, Nat.mul_one] using hh

theorem diagonal_series_identity (U G D : PS)
    (hU : constantCoeff U = 0)
    (hUF : U.subst ((X : PS)*(1-X)^2) = X)
    (hFU : PowerSeries.subst U ((X : PS)*(1-X)^2) = X)
    (hG : G*(1-U) = 1)
    (hD : ∀ n, coeff n D = coeff n (evenGeo * (PowerSeries.mk 1 : PS)^(2*n+2))) :
    D * (1 - 4*(G-1)^2) = G^4 := by
  have hUs : HasSubst U := PowerSeries.HasSubst.of_constantCoeff_zero hU
  have hseries : D = evenGeo.subst U * derivative ℤ U := by
    ext n
    rw [hD, diagonal_formula U hU hUF]
  have hFder : derivative ℤ ((X : PS)*(1-X)^2) = (1-X)*(1-3*X) := by
    simp only [Derivation.leibniz, map_sub, derivative_one, derivative_X,
      derivative_pow, smul_eq_mul]
    norm_num
    ring
  have hdiff : derivative ℤ U * ((1-U)*(1-3*U)) = 1 := by
    have hh := congrArg (derivative ℤ) hFU
    rw [derivative_subst hUs, hFder, derivative_X] at hh
    have hs : PowerSeries.subst U ((1-X)*(1-3*X) : PS) = (1-U)*(1-3*U) := by
      rw [← coe_substAlgHom hUs]
      simp only [map_mul, map_sub, map_one, map_ofNat, substAlgHom_X]
    rw [hs, mul_comm] at hh
    exact hh
  have hdenom : D * ((1-U)^2*(1+U)*(1-3*U)) = 1 := by
    calc
      _ = (evenGeo.subst U * (1-U^2)) *
          (derivative ℤ U * ((1-U)*(1-3*U))) := by rw [hseries]; ring
      _ = 1 := by rw [evenGeo_mul U hU, hdiff, one_mul]
  have hsmall : (G-1)*(1-U) = U := by linear_combination hG
  have hcancel : (1 - 4*(G-1)^2)*(1-U)^2 = (1+U)*(1-3*U) := by
    calc
      _ = (1-U)^2 - 4*((G-1)*(1-U))^2 := by ring
      _ = _ := by rw [hsmall]; ring
  have hG4 : (1-U)^4*G^4 = 1 := by
    rw [← mul_pow, mul_comm (1-U), hG, one_pow]
  calc
    D * (1 - 4*(G-1)^2) = (D * (1 - 4*(G-1)^2)) * ((1-U)^4*G^4) := by
      rw [hG4, mul_one]
    _ = (D*(1-U)^2*((1-4*(G-1)^2)*(1-U)^2))*G^4 := by ring
    _ = (D*((1-U)^2*(1+U)*(1-3*U)))*G^4 := by rw [hcancel]; ring
    _ = G^4 := by rw [hdenom, one_mul]

end A219197Lagrange

end

section

/-!
The original A183161 and A219197 self-convolutions select two positive
constant-term square roots. They share the series G and its normalized
factor C. The shifted Fibonacci diagonal and integral Lagrange formula in
AlgebraicBase are due to CubeJerry, Left to Solve submission 33262.
-/

open Finset PowerSeries

namespace OddEight.Sources

abbrev PS := PowerSeries ℤ

def originalSource (n : ℕ) : ℕ :=
  ∑ k ∈ range (n + 1), (n + k).choose (n - k) * (2*n-k).choose k

def shiftedSource (n : ℕ) : ℕ :=
  ∑ k ∈ range (n + 1), (n + k + 1).choose (n - k) * (2*n-k+1).choose k

lemma finite_bridge_original (n : ℕ) :
    coeff n (A219197Binomial.evenGeo * A219197Binomial.geo^(2*n)) = (originalSource n : ℤ) := by
  have h := A219197Binomial.coeff_diagonal n n
  rw [show n + n = 2*n by omega] at h
  rw [← h, sq, coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ_mk, originalSource]
  push_cast
  apply sum_congr rfl
  intro k hk
  simp only [A219197Binomial.fib_coeff]
  have hk' : k ≤ n := by simpa only [mem_range, Nat.lt_succ_iff] using hk
  rw [show 2*n - (n-k) = n+k by omega]
  ring

lemma diagonal_original (U : PS) (hU : constantCoeff U = 0)
    (hUF : U.subst ((X : PS)*(1-X)^2) = X) (n : ℕ) :
    coeff n ((1-U)^2 * (A219197Lagrange.evenGeo.subst U * derivative ℤ U)) =
      coeff n (A219197Lagrange.evenGeo * (PowerSeries.mk 1 : PS)^(2*n)) := by
  let P : PS := (1-X)^2 * A219197Lagrange.evenGeo
  have hUs : HasSubst U := PowerSeries.HasSubst.of_constantCoeff_zero hU
  have hs : P.subst U = (1-U)^2 * A219197Lagrange.evenGeo.subst U := by
    rw [← coe_substAlgHom hUs]
    simp only [P, map_mul, map_pow, map_sub, map_one, substAlgHom_X, coe_substAlgHom]
  have hh := A219197Lagrange.lagrange_diagonal P U (A219197Lagrange.oneMinusXUnit^2) hU (by
    simpa only [Units.val_pow_eq_pow_val, A219197Lagrange.oneMinusXUnit_val] using hUF) n
  rw [hs, mul_assoc] at hh
  simp only [Units.inv_pow_eq_pow_inv, A219197Lagrange.oneMinusXUnit_inv_val,
    ← pow_mul, Nat.mul_add, Nat.mul_one] at hh
  rw [hh]
  apply congrArg (coeff n)
  calc
    P * (PowerSeries.mk 1 : PS) ^ (2 * n + 2) =
        (A219197Lagrange.evenGeo * (PowerSeries.mk 1 : PS)^(2*n)) *
          ((PowerSeries.mk 1 : PS) * (1-X))^2 := by dsimp [P]; rw [pow_add]; ring
    _ = _ := by rw [mk_one_mul_one_sub_eq_one, one_pow, mul_one]

lemma coeff_square (a : ℕ → ℤ) (n : ℕ) :
    coeff n ((PowerSeries.mk a)^2) = ∑ k ∈ range (n+1), a (n-k) * a k := by
  rw [sq, coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp only [coeff_mk, mul_comm]

theorem normalize (a b : ℕ → ℤ) (ha0 : a 0 = 1) (hb0 : b 0 = 1)
    (ha : ∀ n, ∑ k ∈ range (n+1), a (n-k) * a k = (originalSource n : ℤ))
    (hb : ∀ n, ∑ k ∈ range (n+1), b (n-k) * b k = (shiftedSource n : ℤ)) :
    ∃ g c : PS, g = 1 + X*g^3 ∧ constantCoeff g = 1 ∧ constantCoeff c = 1 ∧
      c^2*(1-4*(g-1)^2) = 1 ∧ PowerSeries.mk a = g*c ∧ PowerSeries.mk b = g^2*c := by
  let U := A219197Ternary.U
  let G := A219197Ternary.G
  let H : PS := 1-U
  let A := PowerSeries.mk a
  let B := PowerSeries.mk b
  have hU : constantCoeff U = 0 := A219197Ternary.U_zero
  have hH0 : constantCoeff H = 1 := by simp [H, hU]
  have hAB0 : constantCoeff A = 1 := ha0
  have hB0 : constantCoeff B = 1 := hb0
  have hGH : G * H = 1 := by simpa only [mul_comm] using A219197Ternary.G_inverse
  have hBcoeff : ∀ n, coeff n (B^2) =
      coeff n (A219197Lagrange.evenGeo * (PowerSeries.mk 1 : PS)^(2*n+2)) := by
    intro n
    exact (coeff_square b n).trans ((hb n).trans (A219197Binomial.finite_bridge n).symm)
  have hBsq : B^2 = A219197Lagrange.evenGeo.subst U * derivative ℤ U := by
    ext n
    rw [hBcoeff, A219197Lagrange.diagonal_formula U hU A219197Ternary.U_subst_F]
  have hAsq : A^2 = (H*B)^2 := by
    rw [mul_pow, hBsq]
    ext n
    change coeff n ((PowerSeries.mk a)^2) = _
    rw [coeff_square, ha, ← finite_bridge_original]
    exact (diagonal_original U hU A219197Ternary.U_subst_F n).symm
  have hAB : A = H*B := by
    have hprod : (A - H*B) * (A + H*B) = 0 := by
      linear_combination hAsq
    rcases mul_eq_zero.mp hprod with h | h
    · exact sub_eq_zero.mp h
    · have hh := congrArg (constantCoeff (R := ℤ)) h
      simp only [map_add, map_mul, map_zero, hAB0, hH0, hB0, one_mul] at hh
      omega
  have hBs : B ^ 2 * (1-4*(G-1)^2) = G^4 :=
    A219197Lagrange.diagonal_series_identity U G (B^2) hU A219197Ternary.U_subst_F
      A219197Ternary.F_subst_U hGH hBcoeff
  let c : PS := B*H^2
  refine ⟨G, c, A219197Ternary.G_eq, A219197Ternary.G_zero, ?_, ?_, ?_, ?_⟩
  · simp [c, hB0, hH0]
  · calc
      c^2*(1-4*(G-1)^2) = (B^2*(1-4*(G-1)^2))*H^4 := by dsimp [c]; ring
      _ = G^4*H^4 := by rw [hBs]
      _ = 1 := by rw [← mul_pow, hGH, one_pow]
  · change A = G*c
    calc
      A = H*B := hAB
      _ = (G*H)*(H*B) := by rw [hGH, one_mul]
      _ = G*c := by dsimp [c]; ring
  · change B = G^2*c
    calc
      B = B * (G*H)^2 := by rw [hGH, one_pow, mul_one]
      _ = G^2*c := by dsimp [c]; ring

end OddEight.Sources

end

section

namespace OddEight.Sources

open PowerSeries Finset

/-- The two unit-constant integral square roots of the original convolutions exist. -/
theorem roots_exist :
    ∃ a b : ℕ → ℤ, a 0 = 1 ∧ b 0 = 1 ∧
      (∀ n, ∑ k ∈ range (n+1), a (n-k)*a k = (originalSource n : ℤ)) ∧
      (∀ n, ∑ k ∈ range (n+1), b (n-k)*b k = (shiftedSource n : ℤ)) := by
  let U := A219197Ternary.U
  let G := A219197Ternary.G
  let H : PS := 1-U
  let Z : PS := (G-1)^2
  let Q : PS := A219197Lagrange.evenGeo.subst U * derivative ℤ U
  have hG : constantCoeff G = 1 := A219197Ternary.G_zero
  have hU : constantCoeff U = 0 := A219197Ternary.U_zero
  have hH : constantCoeff H = 1 := by simp [H,hU]
  have hZ : constantCoeff Z = 0 := by simp [Z,hG]
  have hGH : G*H = 1 := by simpa only [mul_comm] using A219197Ternary.G_inverse
  have hsub := PowerSeries.HasSubst.of_constantCoeff_zero hZ
  let m := PowerSeries.map (Nat.castRingHom ℤ)
  let T := (m catalanSeries).subst Z
  have hT : T^2*Z+1 = T := by
    have hh := congrArg ((substAlgHom (R := ℤ) hsub).toRingHom.comp m)
      catalanSeries_sq_mul_X_add_one
    simpa only [RingHom.comp_apply, map_add, map_mul, map_one, map_pow,
      PowerSeries.map_X, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, substAlgHom_X,
      coe_substAlgHom, T, m] using hh
  let D : PS := 1-2*Z*T
  have hD : D^2 = 1-4*Z := by
    dsimp [D]
    linear_combination 4 * Z * hT
  have hD0 : constantCoeff D = 1 := by simp [D,hZ]
  let c := D.invOfUnit 1
  have hcD : D*c=1 := mul_invOfUnit _ _ hD0
  have hc0 : constantCoeff c = 1 := by simp [c]
  have hc : c^2*(1-4*Z) = 1 := by rw [← hD, ← mul_pow, mul_comm c D, hcD, one_pow]
  have hQ : Q * (1-4*Z) = G^4 :=
    A219197Lagrange.diagonal_series_identity U G Q hU A219197Ternary.U_subst_F
      A219197Ternary.F_subst_U hGH (A219197Lagrange.diagonal_formula U hU A219197Ternary.U_subst_F)
  let B := G^2*c
  let A := H*B
  have hB : B^2=Q := by
    calc
      B^2 = G^4*c^2 := by dsimp [B]; ring
      _ = Q * (c^2*(1-4*Z)) := by rw [← hQ]; ring
      _ = Q := by rw [hc,mul_one]
  let a (n : ℕ) := coeff n A
  let b (n : ℕ) := coeff n B
  have hAeq : PowerSeries.mk a = A := by ext n; simp [a]
  have hBeq : PowerSeries.mk b = B := by ext n; simp [b]
  refine ⟨a,b,?_,?_,?_,?_⟩
  · change coeff 0 A = 1
    simp [coeff_zero_eq_constantCoeff_apply,A,B,hH,hG,hc0]
  · change coeff 0 B = 1
    simp [coeff_zero_eq_constantCoeff_apply,B,hG,hc0]
  · intro n
    rw [← coeff_square, hAeq, show A^2 = H^2*Q by rw [show A=H*B from rfl,mul_pow,hB]]
    exact (diagonal_original U hU A219197Ternary.U_subst_F n).trans (finite_bridge_original n)
  · intro n
    rw [← coeff_square, hBeq, hB]
    exact (A219197Lagrange.diagonal_formula U hU A219197Ternary.U_subst_F n).trans
      (A219197Binomial.finite_bridge n)

end OddEight.Sources

end

section

open Finset

namespace Odd8

def squareCoeff (a : ℕ → ℤ) (n : ℕ) : ℤ :=
  ∑ k ∈ range (n+1), a k * a (n-k)

theorem root_lift (a b : ℕ → ℤ) (ha : a 0 = 1) (hb : b 0 = 1)
    (hs : ∀ n, squareCoeff a n ≡ squareCoeff b n [ZMOD 16]) :
    ∀ n, 8 ∣ a n - b n := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    let d := fun j => a j - b j
    have dz : d 0 = 0 := by simp [d, ha, hb]
    have mid : 8 ∣ ∑ j ∈ range n, d j * b (n-j) := by
      apply Finset.dvd_sum
      intro j hj
      exact dvd_mul_of_dvd_left (ih j (mem_range.mp hj)) _
    have cross : 16 ∣ ∑ j ∈ range (n+1), d j * d (n-j) := by
      apply Finset.dvd_sum
      intro j hj
      have hjn := mem_range.mp hj
      by_cases h0 : j = 0
      · simp [h0, dz]
      by_cases hn : j = n
      · simp [hn, dz]
      obtain ⟨t, ht⟩ := ih j (by omega)
      obtain ⟨u, hu⟩ := ih (n-j) (by omega)
      refine ⟨4*t*u, ?_⟩
      dsimp [d]
      rw [ht, hu]
      ring
    have reflect :
        (∑ j ∈ range (n+1), b j * d (n-j)) = ∑ j ∈ range (n+1), d j * b (n-j) := by
      calc
        _ = ∑ j ∈ range (n+1), d (n-j) * b (n-(n-j)) := by
          apply sum_congr rfl
          intro j hj
          have := mem_range.mp hj
          rw [show n-(n-j)=j by omega, mul_comm]
        _ = _ := by simpa using sum_range_reflect (fun j => d j * b (n-j)) (n+1)
    have diff : squareCoeff a n - squareCoeff b n =
        2 * (∑ j ∈ range (n+1), d j * b (n-j)) +
          ∑ j ∈ range (n+1), d j * d (n-j) := by
      calc
        _ = ∑ j ∈ range (n+1), (d j * b (n-j) + b j * d (n-j) + d j * d (n-j)) := by
          unfold squareCoeff
          rw [← sum_sub_distrib]
          apply sum_congr rfl
          intro j _
          dsimp [d]
          ring
        _ = _ := by rw [sum_add_distrib, sum_add_distrib, reflect, two_mul]
    obtain ⟨t, ht⟩ := mid
    obtain ⟨u, hu⟩ := cross
    obtain ⟨w, hw⟩ := Int.modEq_iff_dvd.mp (hs n).symm
    rw [diff, hu, sum_range_succ, ht, Nat.sub_self, hb, mul_one] at hw
    exact ⟨w-t-u, by change d n = _; omega⟩

end Odd8

end

section

namespace Odd8

open PowerSeries
noncomputable section

private abbrev PS := PowerSeries ℤ

private def sectionSeries (A : PS) (r : ℕ) : PS :=
  PowerSeries.mk fun n => coeff (2*n+r) A

private abbrev doubleSeries := PowerSeries.expand (R := ℤ) 2 (by decide)

def oddEliminant (S V : PowerSeries ℤ) : PowerSeries ℤ :=
  (S - rescale (-1) S)^2 - 8*X^2*(S + rescale (-1) S)*doubleSeries V
    + 16*X^4*(doubleSeries V)^2

private theorem odd_zero (F : PS) (j : ℕ) :
    coeff (2*j+1) (doubleSeries F) = 0 :=
  coeff_expand_of_not_dvd _ _ _ (by omega)

private theorem even_X_double (F : PS) (j : ℕ) :
    coeff (2*j) (X*doubleSeries F) = 0 := by
  cases j with
  | zero => simp
  | succ j =>
    rw [show 2*(j+1) = (2*j+1)+1 by omega, coeff_succ_X_mul, odd_zero]

private theorem section_decomposition (A : PS) :
    A = doubleSeries (sectionSeries A 0) + X*doubleSeries (sectionSeries A 1) := by
  ext k
  obtain ⟨j, rfl | rfl⟩ := Nat.even_or_odd' k
  · rw [map_add, even_X_double, add_zero, coeff_expand_mul]
    simp [sectionSeries]
  · rw [map_add, odd_zero, zero_add, coeff_succ_X_mul, coeff_expand_mul]
    simp [sectionSeries]

private theorem rescale_double (F : PS) : rescale (-1) (doubleSeries F) = doubleSeries F := by
  ext k
  rw [coeff_rescale]
  obtain ⟨j, rfl | rfl⟩ := Nat.even_or_odd' k
  · simp [pow_mul]
  · rw [odd_zero, mul_zero]

private theorem coeff_square (A : PS) (n : ℕ) :
    squareCoeff (fun k => coeff k A) n = coeff n (A^2) := by
  rw [pow_two, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  rfl

private theorem series_dvd_const_mul (F : PS) (t : ℤ) (h : ∀ n, t ∣ coeff n F) :
    (C t : PS) ∣ F := by
  choose q hq using h
  refine ⟨PowerSeries.mk q, ?_⟩
  ext n
  rw [coeff_C_mul, coeff_mk, hq]

theorem odd_congr_of_eliminant_dvd (A B : PowerSeries ℤ)
    (hA0 : coeff 0 A = 1) (hA1 : coeff 1 A = 1) (hB0 : coeff 0 B = 1)
    (h : ∀ n, (256:ℤ) ∣ coeff n (oddEliminant (A^2) (B^2))) :
    ∀ n, coeff n B ≡ coeff (2*n+1) A [ZMOD 8] := by
  let e := sectionSeries A 0
  let o := sectionSeries A 1
  let E := doubleSeries e
  let O := doubleSeries o
  let V := doubleSeries (B^2)
  let F := doubleSeries (o^2-B^2)
  let G := E^2-X^2*V
  have hplus : A = E+X*O := section_decomposition A
  have hminus : rescale (-1) A = E-X*O := by
    calc rescale (-1) A = rescale (-1) (E+X*O) := congrArg _ hplus
         _ = _ := by rw [map_add, map_mul, rescale_neg_one_X, rescale_double, rescale_double]; ring
  have hfactor : oddEliminant (A^2) (B^2) = X^2*(C (16:ℤ) * (F*G)) := by
    have hf : F = O^2-V := by simp [F,O,V]
    have h16 : (C (16:ℤ) : PS) = 16 := by norm_num
    unfold oddEliminant
    rw [map_pow, hminus, hplus, hf, h16]
    change ((E+X*O)^2-(E-X*O)^2)^2 - 8*X^2*((E+X*O)^2+(E-X*O)^2)*V
      + 16*X^4*V^2 = X^2*(16*((O^2-V)*(E^2-X^2*V)))
    ring
  have hfg : (C (16:ℤ) : PS) ∣ F*G := by
    apply series_dvd_const_mul
    intro n
    have hz := h (n+2)
    rw [hfactor, coeff_X_pow_mul, coeff_C_mul] at hz
    omega
  have hu : IsUnit G := by
    apply PowerSeries.isUnit_iff_constantCoeff.mpr
    have he : constantCoeff E = 1 := by
      simpa [E,e,sectionSeries] using hA0
    simp [G, he]
  obtain ⟨u, hu⟩ := hu
  obtain ⟨z, hz⟩ := hfg
  have hF : F = C (16:ℤ)*(z*↑(u⁻¹)) := by
    calc F = (F*G)*↑(u⁻¹) := by rw [← hu, mul_assoc, Units.mul_inv, mul_one]
         _ = _ := by rw [hz, mul_assoc]
  have hsq (n : ℕ) :
      squareCoeff (fun k => coeff k o) n ≡ squareCoeff (fun k => coeff k B) n [ZMOD 16] := by
    rw [coeff_square, coeff_square]
    apply Int.ModEq.symm
    apply Int.modEq_iff_dvd.mpr
    have hf := congrArg (coeff (2*n)) hF
    change coeff (2*n) (doubleSeries (o^2-B^2)) = _ at hf
    rw [coeff_expand_mul, map_sub, coeff_C_mul] at hf
    exact ⟨_, hf⟩
  have ho : coeff 0 o = 1 := by simpa [o,sectionSeries] using hA1
  intro n
  apply Int.modEq_iff_dvd.mpr
  simpa only [o, sectionSeries, coeff_mk] using
    root_lift (fun k => coeff k o) (fun k => coeff k B) ho hB0 hsq n

theorem odd_congr_of_eliminant_map (A B : PowerSeries ℤ)
    (hA0 : coeff 0 A = 1) (hA1 : coeff 1 A = 1) (hB0 : coeff 0 B = 1)
    (h : PowerSeries.map (Int.castRingHom (ZMod 256)) (oddEliminant (A^2) (B^2)) = 0) :
    ∀ n, coeff n B ≡ coeff (2*n+1) A [ZMOD 8] := by
  apply odd_congr_of_eliminant_dvd A B hA0 hA1 hB0
  intro n
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 256).mp
  have hcoeff := congrArg (coeff n) h
  simpa only [coeff_map, Int.coe_castRingHom, map_zero] using hcoeff

end
end Odd8

end

section

namespace OddCert

abbrev R := PowerSeries (ZMod 256)

def ev {S : Type*} [CommRing S] (t : S) : List Nat → S
  | [] => 0
  | h::tail => h + t * ev t tail

def norm : List Nat → List Nat
  | [] => []
  | h::tail =>
    let r := norm tail
    if h=0 ∧ r=[] then [] else h::r

def plus : List Nat → List Nat → List Nat
  | [], b => b
  | a, [] => a
  | h::t, k::s => (h+k)%256 :: plus t s

def times (m : Nat) (b : List Nat) := b.map (fun v => (m*v)%256)

def prod : List Nat → List Nat → List Nat
  | [], _ => []
  | h::t, b => plus (times h b) (0::prod t b)

variable {S : Type*} [CommRing S] [CharP S 256]

theorem cast_modulus (x : Nat) : ((x%256 : Nat) : S) = x := by
  have h := congrArg (fun n : Nat => (n : S)) (Nat.mod_add_div x 256)
  simpa only [Nat.cast_add, Nat.cast_mul, CharP.cast_eq_zero S 256, zero_mul, add_zero] using h

omit [CharP S 256] in
theorem ev_norm (t : S) (p : List Nat) : ev t (norm p) = ev t p := by
  induction p with
  | nil => rfl
  | cons h tail ih =>
    simp only [norm]
    split
    · rename_i he
      obtain ⟨rfl,ht⟩ := he
      rw [ht] at ih
      simp only [ev] at ih ⊢
      simp [← ih]
    · simp only [ev, ih]

theorem ev_plus (t : S) (p q : List Nat) : ev t (plus p q) = ev t p + ev t q := by
  induction p generalizing q with
  | nil => simp [plus, ev]
  | cons a as ih =>
    cases q with
    | nil => simp [plus, ev]
    | cons b bs =>
      simp only [plus, ev, cast_modulus, Nat.cast_add, ih]
      ring

theorem ev_times (t : S) (m : Nat) (q : List Nat) : ev t (times m q) = m * ev t q := by
  induction q with
  | nil => simp [times, ev]
  | cons b bs ih =>
    change ((m*b%256 : Nat) : S) + t * ev t (times m bs) = _
    rw [ih, cast_modulus, Nat.cast_mul, ev]
    ring

theorem ev_prod (t : S) (p q : List Nat) : ev t (prod p q) = ev t p * ev t q := by
  induction p with
  | nil => simp [prod, ev]
  | cons h s ih =>
    simp only [prod, ev_plus, ev_times, ev, Nat.cast_zero, zero_add, ih]
    ring

def minus (a b : List Nat) := plus a (times 255 b)

theorem ev_minus (t : S) (p q : List Nat) : ev t (minus p q) = ev t p - ev t q := by
  have hn : (255:S) = -1 := by
    have h : (256:S) = 0 := CharP.cast_eq_zero S 256
    linear_combination h
  rw [minus, ev_plus, ev_times]
  push_cast
  rw [hn]
  ring

end OddCert

end

section

namespace OddCert

def vn : List Nat := [0, 255, 24, 249, 128, 218, 16, 174, 0, 237, 72, 35, 0, 92, 96, 180, 0, 233, 40, 175, 128, 42, 144, 190, 0, 203, 120, 21]

def vd : List Nat := [1, 236, 167, 176, 246, 152, 210, 176, 99, 212, 157, 96, 68, 80, 204, 224, 55, 84, 241, 240, 102, 152, 66, 112, 197, 108, 235]

def wn : List Nat := [0, 0, 1, 252, 212, 252, 39, 16, 96, 144, 94, 88, 120, 216, 170, 16, 192, 144, 155, 100, 92, 228, 165, 32, 64, 32, 212, 80, 80, 80, 188, 160, 0, 160, 39, 132, 204, 132, 1, 208, 96, 80, 238, 216, 184, 88, 250, 80, 64, 208, 29, 156, 132, 28, 211]

def wd : List Nat := [1, 0, 204, 64, 135, 224, 48, 96, 30, 96, 184, 224, 138, 160, 112, 32, 27, 32, 84, 224, 101, 192, 96, 192, 84, 192, 144, 192, 124, 64, 96, 64, 39, 64, 52, 0, 225, 96, 112, 224, 174, 224, 56, 96, 90, 32, 48, 160, 157, 160, 44, 224, 211]

end OddCert

end

section

namespace OddCert

/-- Reflection of polynomial arithmetic in characteristic 256. Coefficient
lists are in increasing degree order. The product verifier is convolution. -/
inductive Expr where
  | lit (coefficients : List Nat)
  | add (p q : Expr)
  | sub (p q : Expr)
  | mul (p q : Expr)
  | scale (k : Nat) (p : Expr)

namespace Expr

def coefficients : Expr → List Nat
  | lit p => p
  | add a b => norm (plus a.coefficients b.coefficients)
  | sub a b => norm (minus a.coefficients b.coefficients)
  | mul a b => norm (prod a.coefficients b.coefficients)
  | scale k a => norm (times k a.coefficients)

def eval {S : Type*} [CommRing S] (t : S) : Expr → S
  | lit p => ev t p
  | add p q => eval t p + eval t q
  | sub p q => eval t p - eval t q
  | mul p q => eval t p * eval t q
  | scale k p => k * eval t p

theorem sound {S : Type*} [CommRing S] [CharP S 256] (t : S) (p : Expr) :
    eval t p = ev t p.coefficients := by
  induction p <;> simp_all only [eval, coefficients, ev_norm, ev_plus, ev_minus, ev_prod, ev_times]

end Expr
end OddCert

end

section

namespace OddCert.Fast

open Expr
set_option maxRecDepth 200000
set_option maxHeartbeats 100000000


def e0 := lit [0,1]
theorem h0 : e0.coefficients = [0,1] := rfl
def e1 := lit [1]
theorem h1 : e1.coefficients = [1] := rfl
def e2 := Expr.sub e1 e0
theorem h2 : e2.coefficients = [1,255] := by
  calc _ = norm (minus [1] [0,1]) := congrArg₂ (fun u v => norm (minus u v)) h1 h0
       _ = _ := by decide +kernel

def e3 := Expr.mul e2 e2
theorem h3 : e3.coefficients = [1,254,1] := by
  calc _ = norm (prod [1,255] [1,255]) := congrArg₂ (fun u v => norm (prod u v)) h2 h2
       _ = _ := by decide +kernel

def e4 := Expr.mul e0 e3
theorem h4 : e4.coefficients = [0,1,254,1] := by
  calc _ = norm (prod [0,1] [1,254,1]) := congrArg₂ (fun u v => norm (prod u v)) h0 h3
       _ = _ := by decide +kernel

def e5 := lit [0,255,24,249,128,218,16,174,0,237,72,35,0,92,96,180,0,233,40,175,128,42,144,190,0,203,120,21]
theorem h5 : e5.coefficients = [0,255,24,249,128,218,16,174,0,237,72,35,0,92,96,180,0,233,40,175,128,42,144,190,0,203,120,21] := rfl
def e6 := lit [1,236,167,176,246,152,210,176,99,212,157,96,68,80,204,224,55,84,241,240,102,152,66,112,197,108,235]
theorem h6 : e6.coefficients = [1,236,167,176,246,152,210,176,99,212,157,96,68,80,204,224,55,84,241,240,102,152,66,112,197,108,235] := rfl
def e7 := lit [0,0,1,252,212,252,39,16,96,144,94,88,120,216,170,16,192,144,155,100,92,228,165,32,64,32,212,80,80,80,188,160,0,160,39,132,204,132,1,208,96,80,238,216,184,88,250,80,64,208,29,156,132,28,211]
theorem h7 : e7.coefficients = [0,0,1,252,212,252,39,16,96,144,94,88,120,216,170,16,192,144,155,100,92,228,165,32,64,32,212,80,80,80,188,160,0,160,39,132,204,132,1,208,96,80,238,216,184,88,250,80,64,208,29,156,132,28,211] := rfl
def e8 := lit [1,0,204,64,135,224,48,96,30,96,184,224,138,160,112,32,27,32,84,224,101,192,96,192,84,192,144,192,124,64,96,64,39,64,52,0,225,96,112,224,174,224,56,96,90,32,48,160,157,160,44,224,211]
theorem h8 : e8.coefficients = [1,0,204,64,135,224,48,96,30,96,184,224,138,160,112,32,27,32,84,224,101,192,96,192,84,192,144,192,124,64,96,64,39,64,52,0,225,96,112,224,174,224,56,96,90,32,48,160,157,160,44,224,211] := rfl
def e9 := Expr.sub e6 e5
theorem h9 : e9.coefficients = [1,237,143,183,118,190,194,2,99,231,85,61,68,244,108,44,55,107,201,65,230,110,178,178,197,161,115,235] := by
  calc _ = norm (minus [1,236,167,176,246,152,210,176,99,212,157,96,68,80,204,224,55,84,241,240,102,152,66,112,197,108,235] [0,255,24,249,128,218,16,174,0,237,72,35,0,92,96,180,0,233,40,175,128,42,144,190,0,203,120,21]) := congrArg₂ (fun u v => norm (minus u v)) h6 h5
       _ = _ := by decide +kernel

def e10 := Expr.mul e9 e9
theorem h10 : e10.coefficients = [1,218,135,52,163,106,245,48,62,220,178,72,242,108,30,48,91,142,253,44,25,78,175,96,20,40,140,112,108,72,244,224,39,214,145,204,37,230,131,112,206,60,162,200,130,140,14,240,93,130,11,84,63,34,185] := by
  calc _ = norm (prod [1,237,143,183,118,190,194,2,99,231,85,61,68,244,108,44,55,107,201,65,230,110,178,178,197,161,115,235] [1,237,143,183,118,190,194,2,99,231,85,61,68,244,108,44,55,107,201,65,230,110,178,178,197,161,115,235]) := congrArg₂ (fun u v => norm (prod u v)) h9 h9
       _ = _ := by decide +kernel

def e11 := Expr.mul e5 e10
theorem h11 : e11.coefficients = [0,255,62,226,254,102,166,202,70,76,10,182,138,154,242,190,18,49,184,200,184,24,216,232,88,128,136,120,136,8,40,152,168,6,4,188,132,244,180,108,116,56,140,244,140,44,188,228,124,18,88,40,88,184,248,200,120,96,168,88,168,168,200,248,72,139,174,114,110,214,214,26,118,156,58,134,186,138,98,206,130,45] := by
  calc _ = norm (prod [0,255,24,249,128,218,16,174,0,237,72,35,0,92,96,180,0,233,40,175,128,42,144,190,0,203,120,21] [1,218,135,52,163,106,245,48,62,220,178,72,242,108,30,48,91,142,253,44,25,78,175,96,20,40,140,112,108,72,244,224,39,214,145,204,37,230,131,112,206,60,162,200,130,140,14,240,93,130,11,84,63,34,185]) := congrArg₂ (fun u v => norm (prod u v)) h5 h10
       _ = _ := by decide +kernel

def e12 := Expr.mul e6 e6
theorem h12 : e12.coefficients = [1,216,222,72,93,96,216,32,166,176,28,144,102,224,184,160,163,168,34,56,127,192,176,64,228,160,8,224,196,192,48,64,247,168,2,56,75,224,120,160,150,176,156,144,246,96,24,32,69,216,62,72,185] := by
  calc _ = norm (prod [1,236,167,176,246,152,210,176,99,212,157,96,68,80,204,224,55,84,241,240,102,152,66,112,197,108,235] [1,236,167,176,246,152,210,176,99,212,157,96,68,80,204,224,55,84,241,240,102,152,66,112,197,108,235]) := congrArg₂ (fun u v => norm (prod u v)) h6 h6
       _ = _ := by decide +kernel

def e13 := Expr.mul e12 e6
theorem h13 : e13.coefficients = [1,196,165,136,5,220,233,176,43,156,87,136,31,196,171,128,36,16,52,160,244,112,4,64,252,48,236,32,76,80,188,128,62,248,246,112,246,200,46,32,218,8,66,240,114,56,26,128,212,208,164,32,228,176,180,64,108,240,28,160,124,144,172,128,201,100,141,72,45,60,49,176,147,60,95,200,167,36,211] := by
  calc _ = norm (prod [1,216,222,72,93,96,216,32,166,176,28,144,102,224,184,160,163,168,34,56,127,192,176,64,228,160,8,224,196,192,48,64,247,168,2,56,75,224,120,160,150,176,156,144,246,96,24,32,69,216,62,72,185] [1,236,167,176,246,152,210,176,99,212,157,96,68,80,204,224,55,84,241,240,102,152,66,112,197,108,235]) := congrArg₂ (fun u v => norm (prod u v)) h12 h6
       _ = _ := by decide +kernel

def e14 := Expr.mul e4 e13
theorem h14 : e14.coefficients = [0,1,194,30,2,154,90,54,186,180,246,74,118,102,14,66,238,207,72,56,72,232,40,24,168,128,120,136,120,248,216,104,88,250,252,68,124,12,76,148,140,200,116,12,116,212,68,28,132,238,168,216,168,72,8,56,136,160,88,168,88,88,56,8,184,117,82,142,146,42,42,230,138,100,198,122,70,118,158,50,126,211] := by
  calc _ = norm (prod [0,1,254,1] [1,196,165,136,5,220,233,176,43,156,87,136,31,196,171,128,36,16,52,160,244,112,4,64,252,48,236,32,76,80,188,128,62,248,246,112,246,200,46,32,218,8,66,240,114,56,26,128,212,208,164,32,228,176,180,64,108,240,28,160,124,144,172,128,201,100,141,72,45,60,49,176,147,60,95,200,167,36,211]) := congrArg₂ (fun u v => norm (prod u v)) h4 h13
       _ = _ := by decide +kernel

def e15 := Expr.add e11 e14
theorem h15 : e15.coefficients = [] := by
  calc _ = norm (plus [0,255,62,226,254,102,166,202,70,76,10,182,138,154,242,190,18,49,184,200,184,24,216,232,88,128,136,120,136,8,40,152,168,6,4,188,132,244,180,108,116,56,140,244,140,44,188,228,124,18,88,40,88,184,248,200,120,96,168,88,168,168,200,248,72,139,174,114,110,214,214,26,118,156,58,134,186,138,98,206,130,45] [0,1,194,30,2,154,90,54,186,180,246,74,118,102,14,66,238,207,72,56,72,232,40,24,168,128,120,136,120,248,216,104,88,250,252,68,124,12,76,148,140,200,116,12,116,212,68,28,132,238,168,216,168,72,8,56,136,160,88,168,88,88,56,8,184,117,82,142,146,42,42,230,138,100,198,122,70,118,158,50,126,211]) := congrArg₂ (fun u v => norm (plus u v)) h11 h14
       _ = _ := by decide +kernel

def e16 := Expr.sub e8 e7
theorem h16 : e16.coefficients = [1,0,203,68,179,228,9,80,190,208,90,136,18,200,198,16,91,144,185,124,9,220,187,160,20,160,188,112,44,240,164,160,39,160,13,124,21,220,111,16,78,144,74,136,162,200,54,80,93,208,15,68,79,228,45] := by
  calc _ = norm (minus [1,0,204,64,135,224,48,96,30,96,184,224,138,160,112,32,27,32,84,224,101,192,96,192,84,192,144,192,124,64,96,64,39,64,52,0,225,96,112,224,174,224,56,96,90,32,48,160,157,160,44,224,211] [0,0,1,252,212,252,39,16,96,144,94,88,120,216,170,16,192,144,155,100,92,228,165,32,64,32,212,80,80,80,188,160,0,160,39,132,204,132,1,208,96,80,238,216,184,88,250,80,64,208,29,156,132,28,211]) := congrArg₂ (fun u v => norm (minus u v)) h8 h7
       _ = _ := by decide +kernel

def e17 := Expr.mul e16 e16
theorem h17 : e17.coefficients = [1,0,150,136,95,160,4,80,11,32,46,200,229,0,16,192,190,0,68,48,2,192,8,32,34,192,100,112,254,0,208,192,155,0,2,152,133,224,60,48,209,96,122,152,255,0,32,128,20,0,152,32,108,128,112,192,140,128,152,160,52,0,32,128,167,0,186,56,249,96,188,176,125,224,194,120,19,0,208,192,78,0,228,176,114,192,8,32,50,192,196,240,238,0,16,192,157,0,238,168,67,32,132,208,199,160,214,40,233] := by
  calc _ = norm (prod [1,0,203,68,179,228,9,80,190,208,90,136,18,200,198,16,91,144,185,124,9,220,187,160,20,160,188,112,44,240,164,160,39,160,13,124,21,220,111,16,78,144,74,136,162,200,54,80,93,208,15,68,79,228,45] [1,0,203,68,179,228,9,80,190,208,90,136,18,200,198,16,91,144,185,124,9,220,187,160,20,160,188,112,44,240,164,160,39,160,13,124,21,220,111,16,78,144,74,136,162,200,54,80,93,208,15,68,79,228,45]) := congrArg₂ (fun u v => norm (prod u v)) h16 h16
       _ = _ := by decide +kernel

def e18 := Expr.mul e7 e17
theorem h18 : e18.coefficients = [0,0,1,252,106,44,158,124,74,236,50,44,210,156,38,236,210,156,188,84,142,100,106,84,110,36,206,68,86,148,50,4,150,20,199,112,232,48,56,112,104,48,72,48,8,240,216,48,8,240,160,16,88,80,8,16,216,80,24,208,120,16,40,208,120,16,90,8,172,168,68,8,236,40,220,168,92,200,180,40,92,200,184,152,196,120,204,152,4,248,132,184,52,24,60,56,180,24,126,176,200,112,216,176,72,112,40,112,104,48,248,112,104,48,64,80,184,144,40,80,56,144,248,16,88,80,200,16,88,80,85,220,58,140,14,92,26,76,130,140,98,124,86,76,98,124,172,180,158,68,154,180,126,4,158,36,166,244,162,228,230,116,11] := by
  calc _ = norm (prod [0,0,1,252,212,252,39,16,96,144,94,88,120,216,170,16,192,144,155,100,92,228,165,32,64,32,212,80,80,80,188,160,0,160,39,132,204,132,1,208,96,80,238,216,184,88,250,80,64,208,29,156,132,28,211] [1,0,150,136,95,160,4,80,11,32,46,200,229,0,16,192,190,0,68,48,2,192,8,32,34,192,100,112,254,0,208,192,155,0,2,152,133,224,60,48,209,96,122,152,255,0,32,128,20,0,152,32,108,128,112,192,140,128,152,160,52,0,32,128,167,0,186,56,249,96,188,176,125,224,194,120,19,0,208,192,78,0,228,176,114,192,8,32,50,192,196,240,238,0,16,192,157,0,238,168,67,32,132,208,199,160,214,40,233]) := congrArg₂ (fun u v => norm (prod u v)) h7 h17
       _ = _ := by decide +kernel

def e19 := Expr.mul e4 e4
theorem h19 : e19.coefficients = [0,0,1,252,6,252,1] := by
  calc _ = norm (prod [0,1,254,1] [0,1,254,1]) := congrArg₂ (fun u v => norm (prod u v)) h4 h4
       _ = _ := by decide +kernel

def e20 := Expr.mul e8 e8
theorem h20 : e20.coefficients = [1,0,152,128,158,192,136,64,237,0,224,0,248,0,32,0,198,0,176,0,188,128,16,128,102,0,96,0,152,0,160,0,3,0,104,128,66,64,248,192,15,0,192,0,240,0,64,0,36,0,160,0,72,0,224,0,68,0,192,0,240,0,64,0,183,0,232,128,2,64,248,192,251,0,96,0,24,0,160,0,54,0,176,0,188,128,16,128,118,0,224,0,120,0,32,0,37,0,24,128,94,192,136,64,233] := by
  calc _ = norm (prod [1,0,204,64,135,224,48,96,30,96,184,224,138,160,112,32,27,32,84,224,101,192,96,192,84,192,144,192,124,64,96,64,39,64,52,0,225,96,112,224,174,224,56,96,90,32,48,160,157,160,44,224,211] [1,0,204,64,135,224,48,96,30,96,184,224,138,160,112,32,27,32,84,224,101,192,96,192,84,192,144,192,124,64,96,64,39,64,52,0,225,96,112,224,174,224,56,96,90,32,48,160,157,160,44,224,211]) := congrArg₂ (fun u v => norm (prod u v)) h8 h8
       _ = _ := by decide +kernel

def e21 := Expr.mul e20 e8
theorem h21 : e21.coefficients = [1,0,100,192,69,160,200,160,61,224,156,32,65,192,48,192,91,64,60,128,167,160,200,160,119,224,196,160,35,0,128,0,164,0,144,0,52,128,160,128,84,128,112,128,228,0,64,0,60,0,176,0,172,128,32,128,172,128,80,128,156,0,128,0,190,0,184,128,54,192,240,192,6,64,72,192,254,128,32,128,250,128,200,0,34,192,112,192,194,64,56,192,42,0,128,0,84,0,80,0,164,128,32,128,196,128,176,128,20,0,64,0,172,0,112,0,220,128,160,128,92,128,144,128,12,0,128,0,73,0,4,192,173,160,136,160,165,224,252,32,201,192,48,192,195,64,220,128,175,160,8,160,191,224,36,160,11] := by
  calc _ = norm (prod [1,0,152,128,158,192,136,64,237,0,224,0,248,0,32,0,198,0,176,0,188,128,16,128,102,0,96,0,152,0,160,0,3,0,104,128,66,64,248,192,15,0,192,0,240,0,64,0,36,0,160,0,72,0,224,0,68,0,192,0,240,0,64,0,183,0,232,128,2,64,248,192,251,0,96,0,24,0,160,0,54,0,176,0,188,128,16,128,118,0,224,0,120,0,32,0,37,0,24,128,94,192,136,64,233] [1,0,204,64,135,224,48,96,30,96,184,224,138,160,112,32,27,32,84,224,101,192,96,192,84,192,144,192,124,64,96,64,39,64,52,0,225,96,112,224,174,224,56,96,90,32,48,160,157,160,44,224,211]) := congrArg₂ (fun u v => norm (prod u v)) h20 h8
       _ = _ := by decide +kernel

def e22 := Expr.mul e19 e21
theorem h22 : e22.coefficients = [0,0,1,252,106,44,158,124,74,236,50,44,210,156,38,236,210,156,188,84,142,100,106,84,110,36,206,68,86,148,50,4,150,20,199,112,232,48,56,112,104,48,72,48,8,240,216,48,8,240,160,16,88,80,8,16,216,80,24,208,120,16,40,208,120,16,90,8,172,168,68,8,236,40,220,168,92,200,180,40,92,200,184,152,196,120,204,152,4,248,132,184,52,24,60,56,180,24,126,176,200,112,216,176,72,112,40,112,104,48,248,112,104,48,64,80,184,144,40,80,56,144,248,16,88,80,200,16,88,80,85,220,58,140,14,92,26,76,130,140,98,124,86,76,98,124,172,180,158,68,154,180,126,4,158,36,166,244,162,228,230,116,11] := by
  calc _ = norm (prod [0,0,1,252,6,252,1] [1,0,100,192,69,160,200,160,61,224,156,32,65,192,48,192,91,64,60,128,167,160,200,160,119,224,196,160,35,0,128,0,164,0,144,0,52,128,160,128,84,128,112,128,228,0,64,0,60,0,176,0,172,128,32,128,172,128,80,128,156,0,128,0,190,0,184,128,54,192,240,192,6,64,72,192,254,128,32,128,250,128,200,0,34,192,112,192,194,64,56,192,42,0,128,0,84,0,80,0,164,128,32,128,196,128,176,128,20,0,64,0,172,0,112,0,220,128,160,128,92,128,144,128,12,0,128,0,73,0,4,192,173,160,136,160,165,224,252,32,201,192,48,192,195,64,220,128,175,160,8,160,191,224,36,160,11]) := congrArg₂ (fun u v => norm (prod u v)) h19 h21
       _ = _ := by decide +kernel

def e23 := Expr.sub e18 e22
theorem h23 : e23.coefficients = [] := by
  calc _ = norm (minus [0,0,1,252,106,44,158,124,74,236,50,44,210,156,38,236,210,156,188,84,142,100,106,84,110,36,206,68,86,148,50,4,150,20,199,112,232,48,56,112,104,48,72,48,8,240,216,48,8,240,160,16,88,80,8,16,216,80,24,208,120,16,40,208,120,16,90,8,172,168,68,8,236,40,220,168,92,200,180,40,92,200,184,152,196,120,204,152,4,248,132,184,52,24,60,56,180,24,126,176,200,112,216,176,72,112,40,112,104,48,248,112,104,48,64,80,184,144,40,80,56,144,248,16,88,80,200,16,88,80,85,220,58,140,14,92,26,76,130,140,98,124,86,76,98,124,172,180,158,68,154,180,126,4,158,36,166,244,162,228,230,116,11] [0,0,1,252,106,44,158,124,74,236,50,44,210,156,38,236,210,156,188,84,142,100,106,84,110,36,206,68,86,148,50,4,150,20,199,112,232,48,56,112,104,48,72,48,8,240,216,48,8,240,160,16,88,80,8,16,216,80,24,208,120,16,40,208,120,16,90,8,172,168,68,8,236,40,220,168,92,200,180,40,92,200,184,152,196,120,204,152,4,248,132,184,52,24,60,56,180,24,126,176,200,112,216,176,72,112,40,112,104,48,248,112,104,48,64,80,184,144,40,80,56,144,248,16,88,80,200,16,88,80,85,220,58,140,14,92,26,76,130,140,98,124,86,76,98,124,172,180,158,68,154,180,126,4,158,36,166,244,162,228,230,116,11]) := congrArg₂ (fun u v => norm (minus u v)) h18 h22
       _ = _ := by decide +kernel

def e24 := Expr.mul e0 e0
theorem h24 : e24.coefficients = [0,0,1] := by
  calc _ = norm (prod [0,1] [0,1]) := congrArg₂ (fun u v => norm (prod u v)) h0 h0
       _ = _ := by decide +kernel

def e25 := Expr.scale 4 e24
theorem h25 : e25.coefficients = [0,0,4] := by
  calc _ = norm (times 4 [0,0,1]) := congrArg (fun u => norm (times 4 u)) h24
       _ = _ := by decide +kernel

def e26 := Expr.sub e3 e25
theorem h26 : e26.coefficients = [1,254,253] := by
  calc _ = norm (minus [1,254,1] [0,0,4]) := congrArg₂ (fun u v => norm (minus u v)) h3 h25
       _ = _ := by decide +kernel

def e27 := Expr.mul e5 e5
theorem h27 : e27.coefficients = [0,0,1,208,78,176,125,192,184,192,70,32,156,96,70,192,88,192,3,176,18,80,191,128,112,128,36,192,136,64,132,128,112,128,183,48,82,80,235,192,216,192,182,32,156,96,86,192,56,192,37,80,142,176,185] := by
  calc _ = norm (prod [0,255,24,249,128,218,16,174,0,237,72,35,0,92,96,180,0,233,40,175,128,42,144,190,0,203,120,21] [0,255,24,249,128,218,16,174,0,237,72,35,0,92,96,180,0,233,40,175,128,42,144,190,0,203,120,21]) := congrArg₂ (fun u v => norm (prod u v)) h5 h5
       _ = _ := by decide +kernel

def e28 := Expr.scale 4 e27
theorem h28 : e28.coefficients = [0,0,4,64,56,192,244,0,224,0,24,128,112,128,24,0,96,0,12,192,72,64,252,0,192,0,144,0,32,0,16,0,192,0,220,192,72,64,172,0,96,0,216,128,112,128,88,0,224,0,148,64,56,192,228] := by
  calc _ = norm (times 4 [0,0,1,208,78,176,125,192,184,192,70,32,156,96,70,192,88,192,3,176,18,80,191,128,112,128,36,192,136,64,132,128,112,128,183,48,82,80,235,192,216,192,182,32,156,96,86,192,56,192,37,80,142,176,185]) := congrArg (fun u => norm (times 4 u)) h27
       _ = _ := by decide +kernel

def e29 := Expr.sub e10 e28
theorem h29 : e29.coefficients = [1,218,131,244,107,170,1,48,94,220,154,200,130,236,6,48,251,142,241,108,209,14,179,96,84,40,252,112,76,72,228,224,103,214,181,12,221,166,215,112,110,60,202,72,18,12,182,240,125,130,119,20,7,98,213] := by
  calc _ = norm (minus [1,218,135,52,163,106,245,48,62,220,178,72,242,108,30,48,91,142,253,44,25,78,175,96,20,40,140,112,108,72,244,224,39,214,145,204,37,230,131,112,206,60,162,200,130,140,14,240,93,130,11,84,63,34,185] [0,0,4,64,56,192,244,0,224,0,24,128,112,128,24,0,96,0,12,192,72,64,252,0,192,0,144,0,32,0,16,0,192,0,220,192,72,64,172,0,96,0,216,128,112,128,88,0,224,0,148,64,56,192,228]) := congrArg₂ (fun u v => norm (minus u v)) h10 h28
       _ = _ := by decide +kernel

def e30 := Expr.mul e7 e7
theorem h30 : e30.coefficients = [0,0,0,0,1,248,184,88,254,72,232,104,173,32,160,160,56,96,224,224,134,48,48,240,60,208,16,16,166,32,160,160,88,96,224,224,67,72,8,232,34,248,88,216,143,64,64,64,112,192,192,192,164,160,160,32,72,96,224,224,196,64,64,64,112,192,192,192,55,8,72,168,34,184,24,152,187,160,32,32,88,224,96,96,246,48,48,240,60,208,16,16,182,160,32,32,56,224,96,96,101,184,248,24,254,8,168,40,233] := by
  calc _ = norm (prod [0,0,1,252,212,252,39,16,96,144,94,88,120,216,170,16,192,144,155,100,92,228,165,32,64,32,212,80,80,80,188,160,0,160,39,132,204,132,1,208,96,80,238,216,184,88,250,80,64,208,29,156,132,28,211] [0,0,1,252,212,252,39,16,96,144,94,88,120,216,170,16,192,144,155,100,92,228,165,32,64,32,212,80,80,80,188,160,0,160,39,132,204,132,1,208,96,80,238,216,184,88,250,80,64,208,29,156,132,28,211]) := congrArg₂ (fun u v => norm (prod u v)) h7 h7
       _ = _ := by decide +kernel

def e31 := Expr.scale 4 e30
theorem h31 : e31.coefficients = [0,0,0,0,4,224,224,96,248,32,160,160,180,128,128,128,224,128,128,128,24,192,192,192,240,64,64,64,152,128,128,128,96,128,128,128,12,32,32,160,136,224,96,96,60,0,0,0,192,0,0,0,144,128,128,128,32,128,128,128,16,0,0,0,192,0,0,0,220,32,32,160,136,224,96,96,236,128,128,128,96,128,128,128,216,192,192,192,240,64,64,64,216,128,128,128,224,128,128,128,148,224,224,96,248,32,160,160,164] := by
  calc _ = norm (times 4 [0,0,0,0,1,248,184,88,254,72,232,104,173,32,160,160,56,96,224,224,134,48,48,240,60,208,16,16,166,32,160,160,88,96,224,224,67,72,8,232,34,248,88,216,143,64,64,64,112,192,192,192,164,160,160,32,72,96,224,224,196,64,64,64,112,192,192,192,55,8,72,168,34,184,24,152,187,160,32,32,88,224,96,96,246,48,48,240,60,208,16,16,182,160,32,32,56,224,96,96,101,184,248,24,254,8,168,40,233]) := congrArg (fun u => norm (times 4 u)) h30
       _ = _ := by decide +kernel

def e32 := Expr.sub e17 e31
theorem h32 : e32.coefficients = [1,0,150,136,91,192,36,240,19,0,142,40,49,128,144,64,222,128,196,176,234,0,72,96,50,128,36,48,102,128,80,64,59,128,130,24,121,192,28,144,73,128,26,56,195,0,32,128,84,0,152,32,220,0,240,64,108,0,24,32,36,0,32,128,231,0,186,56,29,64,156,16,245,0,98,24,39,128,80,64,238,128,100,48,154,0,72,96,66,128,132,176,22,128,144,64,189,128,110,40,175,64,164,112,207,128,54,136,69] := by
  calc _ = norm (minus [1,0,150,136,95,160,4,80,11,32,46,200,229,0,16,192,190,0,68,48,2,192,8,32,34,192,100,112,254,0,208,192,155,0,2,152,133,224,60,48,209,96,122,152,255,0,32,128,20,0,152,32,108,128,112,192,140,128,152,160,52,0,32,128,167,0,186,56,249,96,188,176,125,224,194,120,19,0,208,192,78,0,228,176,114,192,8,32,50,192,196,240,238,0,16,192,157,0,238,168,67,32,132,208,199,160,214,40,233] [0,0,0,0,4,224,224,96,248,32,160,160,180,128,128,128,224,128,128,128,24,192,192,192,240,64,64,64,152,128,128,128,96,128,128,128,12,32,32,160,136,224,96,96,60,0,0,0,192,0,0,0,144,128,128,128,32,128,128,128,16,0,0,0,192,0,0,0,220,32,32,160,136,224,96,96,236,128,128,128,96,128,128,128,216,192,192,192,240,64,64,64,216,128,128,128,224,128,128,128,148,224,224,96,248,32,160,160,164]) := congrArg₂ (fun u v => norm (minus u v)) h17 h31
       _ = _ := by decide +kernel

def e33 := Expr.mul e17 e32
theorem h33 : e33.coefficients = [1,0,44,16,158,192,100,80,83,0,24,160,196,128,232,160,115,0,12,16,166,192,36,208,153,0,224,128,16,0,32,128,94,0,200,96,180,128,24,224,250,0,176,64,136,0,80,64,242,0,168,224,180,128,120,96,214,0,96,128,208,0,160,128,187,0,68,48,90,64,236,240,161,0,232,96,124,128,24,96,233,0,196,176,226,64,204,240,123,0,192,0,32,0,64,0,84,0,176,64,56,0,144,64,60,0,160,128,112,0,96,128,236,0,112,64,120,0,80,64,196,0,192,0,32,0,64,0,231,0,244,112,242,64,252,48,229,0,104,96,252,128,152,96,149,0,212,112,138,64,124,176,127,0,96,128,208,0,160,128,110,0,8,96,212,128,216,224,42,0,176,64,136,0,80,64,2,0,104,224,148,128,184,96,6,0,224,128,16,0,32,128,61,0,28,80,86,192,52,144,199,0,152,160,68,128,104,160,47,0,220,208,46,192,20,144,205] := by
  calc _ = norm (prod [1,0,150,136,95,160,4,80,11,32,46,200,229,0,16,192,190,0,68,48,2,192,8,32,34,192,100,112,254,0,208,192,155,0,2,152,133,224,60,48,209,96,122,152,255,0,32,128,20,0,152,32,108,128,112,192,140,128,152,160,52,0,32,128,167,0,186,56,249,96,188,176,125,224,194,120,19,0,208,192,78,0,228,176,114,192,8,32,50,192,196,240,238,0,16,192,157,0,238,168,67,32,132,208,199,160,214,40,233] [1,0,150,136,91,192,36,240,19,0,142,40,49,128,144,64,222,128,196,176,234,0,72,96,50,128,36,48,102,128,80,64,59,128,130,24,121,192,28,144,73,128,26,56,195,0,32,128,84,0,152,32,220,0,240,64,108,0,24,32,36,0,32,128,231,0,186,56,29,64,156,16,245,0,98,24,39,128,80,64,238,128,100,48,154,0,72,96,66,128,132,176,22,128,144,64,189,128,110,40,175,64,164,112,207,128,54,136,69]) := congrArg₂ (fun u v => norm (prod u v)) h17 h32
       _ = _ := by decide +kernel

def e34 := Expr.mul e20 e20
theorem h34 : e34.coefficients = [1,0,48,0,124,128,176,128,222,0,16,0,188,128,16,128,21,0,64,0,16,0,64,0,184,0,192,0,208,0,192,0,230,0,224,0,152,0,224,0,124,0,160,0,216,0,160,0,182,0,64,0,16,0,64,0,216,0,192,0,80,0,192,0,163,0,80,0,164,128,208,128,194,0,112,0,164,128,112,128,103,0,128,0,32,0,128,0,112,0,128,0,160,0,128,0,100,0,64,0,208,0,64,0,200,0,192,0,80,0,192,0,164,0,128,0,160,0,128,0,112,0,128,0,32,0,128,0,247,0,208,0,132,128,80,128,66,0,240,0,196,128,240,128,83,0,64,0,208,0,64,0,216,0,192,0,144,0,192,0,214,0,224,0,24,0,224,0,124,0,160,0,88,0,160,0,198,0,64,0,80,0,64,0,184,0,192,0,144,0,192,0,69,0,176,0,220,128,48,128,94,0,144,0,92,128,144,128,17] := by
  calc _ = norm (prod [1,0,152,128,158,192,136,64,237,0,224,0,248,0,32,0,198,0,176,0,188,128,16,128,102,0,96,0,152,0,160,0,3,0,104,128,66,64,248,192,15,0,192,0,240,0,64,0,36,0,160,0,72,0,224,0,68,0,192,0,240,0,64,0,183,0,232,128,2,64,248,192,251,0,96,0,24,0,160,0,54,0,176,0,188,128,16,128,118,0,224,0,120,0,32,0,37,0,24,128,94,192,136,64,233] [1,0,152,128,158,192,136,64,237,0,224,0,248,0,32,0,198,0,176,0,188,128,16,128,102,0,96,0,152,0,160,0,3,0,104,128,66,64,248,192,15,0,192,0,240,0,64,0,36,0,160,0,72,0,224,0,68,0,192,0,240,0,64,0,183,0,232,128,2,64,248,192,251,0,96,0,24,0,160,0,54,0,176,0,188,128,16,128,118,0,224,0,120,0,32,0,37,0,24,128,94,192,136,64,233]) := congrArg₂ (fun u v => norm (prod u v)) h20 h20
       _ = _ := by decide +kernel

def e35 := Expr.mul e26 e12
theorem h35 : e35.coefficients = [1,214,43,4,51,206,1,80,222,4,202,72,242,100,198,144,59,130,233,252,169,26,179,160,84,24,28,240,236,152,100,160,231,250,205,60,213,162,215,16,238,164,122,72,2,196,118,208,189,238,191,68,111,182,213] := by
  calc _ = norm (prod [1,254,253] [1,216,222,72,93,96,216,32,166,176,28,144,102,224,184,160,163,168,34,56,127,192,176,64,228,160,8,224,196,192,48,64,247,168,2,56,75,224,120,160,150,176,156,144,246,96,24,32,69,216,62,72,185]) := congrArg₂ (fun u v => norm (prod u v)) h26 h12
       _ = _ := by decide +kernel

def e36 := Expr.sub e29 e35
theorem h36 : e36.coefficients = [0,4,88,240,56,220,0,224,128,216,208,128,144,136,64,160,192,12,8,112,40,244,0,192,0,16,224,128,96,176,128,64,128,220,232,208,8,4,0,96,128,152,80,0,16,72,64,32,192,148,184,208,152,172] := by
  calc _ = norm (minus [1,218,131,244,107,170,1,48,94,220,154,200,130,236,6,48,251,142,241,108,209,14,179,96,84,40,252,112,76,72,228,224,103,214,181,12,221,166,215,112,110,60,202,72,18,12,182,240,125,130,119,20,7,98,213] [1,214,43,4,51,206,1,80,222,4,202,72,242,100,198,144,59,130,233,252,169,26,179,160,84,24,28,240,236,152,100,160,231,250,205,60,213,162,215,16,238,164,122,72,2,196,118,208,189,238,191,68,111,182,213]) := congrArg₂ (fun u v => norm (minus u v)) h29 h35
       _ = _ := by decide +kernel

def e37 := Expr.mul e36 e33
theorem h37 : e37.coefficients = [0,4,88,160,152,20,240,224,112,172,56,128,120,60,0,0,0,64,128,0,128,64,0,0,0,192,128,0,128,192,0,0,0,96,64,0,64,224,128,0,128,32,64,0,64,160,0,0,0,192,128,0,128,192,0,0,0,64,128,0,128,64,0,0,0,240,160,128,160,176,64,128,64,80,32,0,32,16,0,0,0,64,128,0,128,64,0,0,0,192,128,0,128,192,0,0,0,160,192,0,192,32,128,0,128,224,192,0,192,96,0,0,0,192,128,0,128,192,0,0,0,64,128,0,128,64,0,0,0,152,16,192,144,248,160,64,160,136,80,0,208,232,0,0,0,192,128,0,128,192,0,0,0,64,128,0,128,64,0,0,0,160,192,0,192,32,128,0,128,224,192,0,192,96,0,0,0,64,128,0,128,64,0,0,0,192,128,0,128,192,0,0,0,240,160,128,160,176,64,128,64,80,32,0,32,16,0,0,0,192,128,0,128,192,0,0,0,64,128,0,128,64,0,0,0,96,64,0,64,224,128,0,128,32,64,0,64,160,0,0,0,64,128,0,128,64,0,0,0,192,128,0,128,192,0,0,0,132,88,160,152,148,240,224,112,44,56,128,120,188] := by
  calc _ = norm (prod [0,4,88,240,56,220,0,224,128,216,208,128,144,136,64,160,192,12,8,112,40,244,0,192,0,16,224,128,96,176,128,64,128,220,232,208,8,4,0,96,128,152,80,0,16,72,64,32,192,148,184,208,152,172] [1,0,44,16,158,192,100,80,83,0,24,160,196,128,232,160,115,0,12,16,166,192,36,208,153,0,224,128,16,0,32,128,94,0,200,96,180,128,24,224,250,0,176,64,136,0,80,64,242,0,168,224,180,128,120,96,214,0,96,128,208,0,160,128,187,0,68,48,90,64,236,240,161,0,232,96,124,128,24,96,233,0,196,176,226,64,204,240,123,0,192,0,32,0,64,0,84,0,176,64,56,0,144,64,60,0,160,128,112,0,96,128,236,0,112,64,120,0,80,64,196,0,192,0,32,0,64,0,231,0,244,112,242,64,252,48,229,0,104,96,252,128,152,96,149,0,212,112,138,64,124,176,127,0,96,128,208,0,160,128,110,0,8,96,212,128,216,224,42,0,176,64,136,0,80,64,2,0,104,224,148,128,184,96,6,0,224,128,16,0,32,128,61,0,28,80,86,192,52,144,199,0,152,160,68,128,104,160,47,0,220,208,46,192,20,144,205]) := congrArg₂ (fun u v => norm (prod u v)) h36 h33
       _ = _ := by decide +kernel

def e38 := Expr.mul e29 e34
theorem h38 : e38.coefficients = [1,218,179,212,119,130,53,32,80,0,240,96,80,192,112,160,96,32,32,32,192,96,192,32,16,128,48,96,144,64,48,160,232,240,56,192,248,112,232,32,80,0,240,96,80,192,112,160,192,224,64,160,96,32,160,32,16,128,48,96,144,64,48,160,12,152,100,144,180,184,92,160,144,0,176,224,144,192,48,32,32,32,96,160,128,96,0,160,80,128,240,224,208,64,240,32,120,16,232,128,104,16,56,160,144,0,176,224,144,192,48,32,0,224,0,32,160,32,96,160,80,128,240,224,208,64,240,32,246,92,2,216,250,12,78,96,240,0,208,32,240,64,80,224,160,96,224,96,192,32,192,96,48,128,144,32,176,192,144,224,152,144,72,192,8,16,24,96,240,0,208,32,240,64,80,224,192,160,64,224,160,96,96,96,48,128,144,32,176,192,144,224,236,24,4,80,20,184,124,224,48,0,144,160,48,64,16,96,224,96,160,224,0,32,128,224,112,128,80,160,240,192,80,96,136,112,24,0,24,112,72,224,48,0,144,160,48,64,16,96,128,160,128,96,96,96,160,224,112,128,80,160,240,192,80,96,145,26,99,116,71,2,37] := by
  calc _ = norm (prod [1,218,131,244,107,170,1,48,94,220,154,200,130,236,6,48,251,142,241,108,209,14,179,96,84,40,252,112,76,72,228,224,103,214,181,12,221,166,215,112,110,60,202,72,18,12,182,240,125,130,119,20,7,98,213] [1,0,48,0,124,128,176,128,222,0,16,0,188,128,16,128,21,0,64,0,16,0,64,0,184,0,192,0,208,0,192,0,230,0,224,0,152,0,224,0,124,0,160,0,216,0,160,0,182,0,64,0,16,0,64,0,216,0,192,0,80,0,192,0,163,0,80,0,164,128,208,128,194,0,112,0,164,128,112,128,103,0,128,0,32,0,128,0,112,0,128,0,160,0,128,0,100,0,64,0,208,0,64,0,200,0,192,0,80,0,192,0,164,0,128,0,160,0,128,0,112,0,128,0,32,0,128,0,247,0,208,0,132,128,80,128,66,0,240,0,196,128,240,128,83,0,64,0,208,0,64,0,216,0,192,0,144,0,192,0,214,0,224,0,24,0,224,0,124,0,160,0,88,0,160,0,198,0,64,0,80,0,64,0,184,0,192,0,144,0,192,0,69,0,176,0,220,128,48,128,94,0,144,0,92,128,144,128,17]) := congrArg₂ (fun u v => norm (prod u v)) h29 h34
       _ = _ := by decide +kernel

def e39 := Expr.mul e26 e38
theorem h39 : e39.coefficients = [1,216,252,224,182,24,204,48,113,0,0,128,192,0,0,128,208,128,192,128,32,128,192,128,144,0,0,128,64,0,0,128,24,64,160,128,208,64,32,0,88,0,0,128,192,0,0,128,48,128,64,128,96,128,64,128,240,0,0,128,64,0,0,128,60,160,16,0,104,160,208,192,60,0,0,128,192,0,0,128,80,128,192,128,32,128,192,128,16,0,0,128,64,0,0,128,104,192,96,128,176,192,224,0,168,0,0,128,192,0,0,128,48,128,64,128,96,128,64,128,240,0,0,128,64,0,0,128,230,16,104,192,68,144,72,160,70,0,0,128,64,0,0,128,240,128,64,128,96,128,64,128,48,0,0,128,192,0,0,128,40,192,96,128,176,192,224,0,232,0,0,128,64,0,0,128,16,128,192,128,32,128,192,128,80,0,0,128,192,0,0,128,124,160,16,0,104,160,208,192,252,0,0,128,64,0,0,128,240,128,64,128,96,128,64,128,48,0,0,128,192,0,0,128,216,64,160,128,208,64,32,0,152,0,0,128,64,0,0,128,144,128,192,128,32,128,192,128,208,0,0,128,192,0,0,128,225,216,124,96,54,24,76,176,145] := by
  calc _ = norm (prod [1,254,253] [1,218,179,212,119,130,53,32,80,0,240,96,80,192,112,160,96,32,32,32,192,96,192,32,16,128,48,96,144,64,48,160,232,240,56,192,248,112,232,32,80,0,240,96,80,192,112,160,192,224,64,160,96,32,160,32,16,128,48,96,144,64,48,160,12,152,100,144,180,184,92,160,144,0,176,224,144,192,48,32,32,32,96,160,128,96,0,160,80,128,240,224,208,64,240,32,120,16,232,128,104,16,56,160,144,0,176,224,144,192,48,32,0,224,0,32,160,32,96,160,80,128,240,224,208,64,240,32,246,92,2,216,250,12,78,96,240,0,208,32,240,64,80,224,160,96,224,96,192,32,192,96,48,128,144,32,176,192,144,224,152,144,72,192,8,16,24,96,240,0,208,32,240,64,80,224,192,160,64,224,160,96,96,96,48,128,144,32,176,192,144,224,236,24,4,80,20,184,124,224,48,0,144,160,48,64,16,96,224,96,160,224,0,32,128,224,112,128,80,160,240,192,80,96,136,112,24,0,24,112,72,224,48,0,144,160,48,64,16,96,128,160,128,96,96,96,160,224,112,128,80,160,240,192,80,96,145,26,99,116,71,2,37]) := congrArg₂ (fun u v => norm (prod u v)) h26 h38
       _ = _ := by decide +kernel

def e40 := Expr.mul e19 e39
theorem h40 : e40.coefficients = [0,0,1,212,162,252,191,104,44,152,207,68,178,236,49,0,128,0,144,64,160,192,112,128,64,128,48,64,32,192,208,0,128,0,88,224,48,160,168,192,160,64,232,96,48,32,24,0,128,0,240,192,96,64,16,128,192,128,208,192,224,64,48,0,128,0,124,176,248,16,132,96,208,160,4,240,56,80,252,0,128,0,16,64,160,192,240,128,64,128,176,64,32,192,80,0,128,0,168,32,208,96,88,64,96,192,152,160,208,224,104,0,128,0,240,192,96,64,16,128,192,128,208,192,224,64,48,0,128,0,38,120,140,104,90,112,8,144,122,24,108,8,134,0,128,0,48,192,224,64,208,128,192,128,16,192,96,64,240,0,128,0,232,32,80,96,24,64,96,192,216,160,80,224,40,0,128,0,80,64,32,192,176,128,64,128,240,64,160,192,16,0,128,0,60,176,120,16,196,96,208,160,196,240,184,80,60,0,128,0,48,192,224,64,208,128,192,128,16,192,96,64,240,0,128,0,152,224,176,160,104,192,160,64,40,96,176,32,216,0,128,0,208,64,32,192,48,128,64,128,112,64,160,192,144,0,128,0,161,84,98,124,31,104,44,152,111,196,242,108,145] := by
  calc _ = norm (prod [0,0,1,252,6,252,1] [1,216,252,224,182,24,204,48,113,0,0,128,192,0,0,128,208,128,192,128,32,128,192,128,144,0,0,128,64,0,0,128,24,64,160,128,208,64,32,0,88,0,0,128,192,0,0,128,48,128,64,128,96,128,64,128,240,0,0,128,64,0,0,128,60,160,16,0,104,160,208,192,60,0,0,128,192,0,0,128,80,128,192,128,32,128,192,128,16,0,0,128,64,0,0,128,104,192,96,128,176,192,224,0,168,0,0,128,192,0,0,128,48,128,64,128,96,128,64,128,240,0,0,128,64,0,0,128,230,16,104,192,68,144,72,160,70,0,0,128,64,0,0,128,240,128,64,128,96,128,64,128,48,0,0,128,192,0,0,128,40,192,96,128,176,192,224,0,232,0,0,128,64,0,0,128,16,128,192,128,32,128,192,128,80,0,0,128,192,0,0,128,124,160,16,0,104,160,208,192,252,0,0,128,64,0,0,128,240,128,64,128,96,128,64,128,48,0,0,128,192,0,0,128,216,64,160,128,208,64,32,0,152,0,0,128,64,0,0,128,144,128,192,128,32,128,192,128,208,0,0,128,192,0,0,128,225,216,124,96,54,24,76,176,145]) := congrArg₂ (fun u v => norm (prod u v)) h19 h39
       _ = _ := by decide +kernel

def e41 := Expr.add e29 e35
theorem h41 : e41.coefficients = [2,176,174,248,158,120,2,128,60,224,100,16,116,80,204,192,54,16,218,104,122,40,102,0,168,64,24,96,56,224,72,128,78,208,130,72,178,72,174,128,92,224,68,144,20,208,44,192,58,112,54,88,118,24,170] := by
  calc _ = norm (plus [1,218,131,244,107,170,1,48,94,220,154,200,130,236,6,48,251,142,241,108,209,14,179,96,84,40,252,112,76,72,228,224,103,214,181,12,221,166,215,112,110,60,202,72,18,12,182,240,125,130,119,20,7,98,213] [1,214,43,4,51,206,1,80,222,4,202,72,242,100,198,144,59,130,233,252,169,26,179,160,84,24,28,240,236,152,100,160,231,250,205,60,213,162,215,16,238,164,122,72,2,196,118,208,189,238,191,68,111,182,213]) := congrArg₂ (fun u v => norm (plus u v)) h29 h35
       _ = _ := by decide +kernel

def e42 := Expr.mul e41 e33
theorem h42 : e42.coefficients = [2,176,6,88,194,24,214,240,54,224,194,56,6,216,98,0,32,0,96,128,32,128,96,0,224,0,160,128,224,128,160,0,176,128,16,64,176,64,144,128,16,0,48,64,144,64,48,0,224,0,160,128,224,128,160,0,32,0,96,128,32,128,96,0,248,64,232,160,248,160,168,64,168,128,120,32,104,160,248,0,32,0,96,128,32,128,96,0,224,0,160,128,224,128,160,0,80,128,240,192,80,192,112,128,240,0,208,192,112,192,208,0,224,0,160,128,224,128,160,0,32,0,96,128,32,128,96,0,76,32,228,16,204,144,196,160,132,64,76,80,100,16,12,0,96,0,32,128,96,128,32,0,160,0,224,128,160,128,224,0,208,128,112,192,208,192,240,128,112,0,80,192,240,192,80,0,160,0,224,128,160,128,224,0,96,0,32,128,96,128,32,0,120,64,104,160,120,160,40,64,40,128,248,32,232,160,120,0,96,0,32,128,96,128,32,0,160,0,224,128,160,128,224,0,48,128,144,64,48,64,16,128,144,0,176,64,16,64,176,0,160,0,224,128,160,128,224,0,96,0,32,128,96,128,32,0,66,176,198,88,2,24,150,240,118,224,130,56,70,216,34] := by
  calc _ = norm (prod [2,176,174,248,158,120,2,128,60,224,100,16,116,80,204,192,54,16,218,104,122,40,102,0,168,64,24,96,56,224,72,128,78,208,130,72,178,72,174,128,92,224,68,144,20,208,44,192,58,112,54,88,118,24,170] [1,0,44,16,158,192,100,80,83,0,24,160,196,128,232,160,115,0,12,16,166,192,36,208,153,0,224,128,16,0,32,128,94,0,200,96,180,128,24,224,250,0,176,64,136,0,80,64,242,0,168,224,180,128,120,96,214,0,96,128,208,0,160,128,187,0,68,48,90,64,236,240,161,0,232,96,124,128,24,96,233,0,196,176,226,64,204,240,123,0,192,0,32,0,64,0,84,0,176,64,56,0,144,64,60,0,160,128,112,0,96,128,236,0,112,64,120,0,80,64,196,0,192,0,32,0,64,0,231,0,244,112,242,64,252,48,229,0,104,96,252,128,152,96,149,0,212,112,138,64,124,176,127,0,96,128,208,0,160,128,110,0,8,96,212,128,216,224,42,0,176,64,136,0,80,64,2,0,104,224,148,128,184,96,6,0,224,128,16,0,32,128,61,0,28,80,86,192,52,144,199,0,152,160,68,128,104,160,47,0,220,208,46,192,20,144,205]) := congrArg₂ (fun u v => norm (prod u v)) h41 h33
       _ = _ := by decide +kernel

def e43 := Expr.mul e37 e37
theorem h43 : e43.coefficients = [0,0,16,192,64,192,32,64,64,64,240,128,128,128,192,128,128,128,240,192,64,192,32,64,64,64,16,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,128,0,0,0,0,0,0,0,128,0,0,0,0,0,0,0,128,0,0,0,0,0,0,0,128,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,192,0,0,0,128,0,0,0,64,0,0,0,0,0,0,0,64,0,0,0,128,0,0,0,192,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,128,0,0,0,0,0,0,0,128,0,0,0,0,0,0,0,128,0,0,0,0,0,0,0,128,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,96,128,128,128,192,128,128,128,160,0,0,0,128,0,0,0,160,128,128,128,192,128,128,128,96,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,128,0,0,0,0,0,0,0,128,0,0,0,0,0,0,0,128,0,0,0,0,0,0,0,128,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,192,0,0,0,128,0,0,0,64,0,0,0,0,0,0,0,64,0,0,0,128,0,0,0,192,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,128,0,0,0,0,0,0,0,128,0,0,0,0,0,0,0,128,0,0,0,0,0,0,0,128,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,16,192,64,192,32,64,64,64,240,128,128,128,192,128,128,128,240,192,64,192,32,64,64,64,16] := by
  calc _ = norm (prod [0,4,88,160,152,20,240,224,112,172,56,128,120,60,0,0,0,64,128,0,128,64,0,0,0,192,128,0,128,192,0,0,0,96,64,0,64,224,128,0,128,32,64,0,64,160,0,0,0,192,128,0,128,192,0,0,0,64,128,0,128,64,0,0,0,240,160,128,160,176,64,128,64,80,32,0,32,16,0,0,0,64,128,0,128,64,0,0,0,192,128,0,128,192,0,0,0,160,192,0,192,32,128,0,128,224,192,0,192,96,0,0,0,192,128,0,128,192,0,0,0,64,128,0,128,64,0,0,0,152,16,192,144,248,160,64,160,136,80,0,208,232,0,0,0,192,128,0,128,192,0,0,0,64,128,0,128,64,0,0,0,160,192,0,192,32,128,0,128,224,192,0,192,96,0,0,0,64,128,0,128,64,0,0,0,192,128,0,128,192,0,0,0,240,160,128,160,176,64,128,64,80,32,0,32,16,0,0,0,192,128,0,128,192,0,0,0,64,128,0,128,64,0,0,0,96,64,0,64,224,128,0,128,32,64,0,64,160,0,0,0,64,128,0,128,64,0,0,0,192,128,0,128,192,0,0,0,132,88,160,152,148,240,224,112,44,56,128,120,188] [0,4,88,160,152,20,240,224,112,172,56,128,120,60,0,0,0,64,128,0,128,64,0,0,0,192,128,0,128,192,0,0,0,96,64,0,64,224,128,0,128,32,64,0,64,160,0,0,0,192,128,0,128,192,0,0,0,64,128,0,128,64,0,0,0,240,160,128,160,176,64,128,64,80,32,0,32,16,0,0,0,64,128,0,128,64,0,0,0,192,128,0,128,192,0,0,0,160,192,0,192,32,128,0,128,224,192,0,192,96,0,0,0,192,128,0,128,192,0,0,0,64,128,0,128,64,0,0,0,152,16,192,144,248,160,64,160,136,80,0,208,232,0,0,0,192,128,0,128,192,0,0,0,64,128,0,128,64,0,0,0,160,192,0,192,32,128,0,128,224,192,0,192,96,0,0,0,64,128,0,128,64,0,0,0,192,128,0,128,192,0,0,0,240,160,128,160,176,64,128,64,80,32,0,32,16,0,0,0,192,128,0,128,192,0,0,0,64,128,0,128,64,0,0,0,96,64,0,64,224,128,0,128,32,64,0,64,160,0,0,0,64,128,0,128,64,0,0,0,192,128,0,128,192,0,0,0,132,88,160,152,148,240,224,112,44,56,128,120,188]) := congrArg₂ (fun u v => norm (prod u v)) h37 h37
       _ = _ := by decide +kernel

def e44 := Expr.mul e40 e42
theorem h44 : e44.coefficients = [0,0,2,88,10,168,44,120,108,216,166,96,174,16,136,240,72,48,238,24,134,200,12,24,12,120,42,176,130,0,0,0,0,0,32,128,160,128,192,128,192,128,96,0,224,0,128,0,128,0,96,128,224,128,192,128,192,128,32,0,160,0,0,0,0,0,176,64,112,192,32,64,32,64,16,0,208,128,192,128,192,128,80,64,144,192,32,64,32,64,240,128,48,0,0,0,0,0,224,128,96,128,64,128,64,128,160,0,32,0,128,0,128,0,160,128,32,128,64,128,64,128,224,0,96,0,0,0,0,0,248,160,216,96,80,32,80,160,104,128,72,192,224,64,224,64,200,160,104,224,208,160,208,32,216,64,120,0,0,0,0,0,32,128,160,128,192,128,192,128,96,0,224,0,128,0,128,0,96,128,224,128,192,128,192,128,32,0,160,0,0,0,0,0,80,192,144,64,224,192,224,192,240,0,48,128,64,128,64,128,176,192,112,64,224,192,224,192,16,128,208,0,0,0,0,0,224,128,96,128,64,128,64,128,160,0,32,0,128,0,128,0,160,128,32,128,64,128,64,128,224,0,96,0,0,0,0,0,76,16,124,240,136,208,8,16,164,64,212,96,48,160,176,32,212,144,100,176,200,144,200,208,188,32,204,0,0,0,0,0,96,128,224,128,64,128,64,128,32,0,160,0,128,0,128,0,32,128,160,128,64,128,64,128,96,0,224,0,0,0,0,0,208,192,16,64,224,192,224,192,112,0,176,128,64,128,64,128,48,192,240,64,224,192,224,192,144,128,80,0,0,0,0,0,160,128,32,128,192,128,192,128,224,0,96,0,128,0,128,0,224,128,96,128,192,128,192,128,160,0,32,0,0,0,0,0,120,160,88,96,80,32,80,160,232,128,200,192,224,64,224,64,72,160,232,224,208,160,208,32,88,64,248,0,0,0,0,0,96,128,224,128,64,128,64,128,32,0,160,0,128,0,128,0,32,128,160,128,64,128,64,128,96,0,224,0,0,0,0,0,48,64,240,192,32,64,32,64,144,0,80,128,192,128,192,128,208,64,16,192,32,64,32,64,112,128,176,0,0,0,0,0,160,128,32,128,192,128,192,128,224,0,96,0,128,0,128,0,224,128,96,128,192,128,192,128,160,0,32,0,0,0,0,0,66,88,74,168,172,120,236,216,102,96,110,16,136,240,72,48,46,24,198,200,140,24,140,120,234,176,66] := by
  calc _ = norm (prod [0,0,1,212,162,252,191,104,44,152,207,68,178,236,49,0,128,0,144,64,160,192,112,128,64,128,48,64,32,192,208,0,128,0,88,224,48,160,168,192,160,64,232,96,48,32,24,0,128,0,240,192,96,64,16,128,192,128,208,192,224,64,48,0,128,0,124,176,248,16,132,96,208,160,4,240,56,80,252,0,128,0,16,64,160,192,240,128,64,128,176,64,32,192,80,0,128,0,168,32,208,96,88,64,96,192,152,160,208,224,104,0,128,0,240,192,96,64,16,128,192,128,208,192,224,64,48,0,128,0,38,120,140,104,90,112,8,144,122,24,108,8,134,0,128,0,48,192,224,64,208,128,192,128,16,192,96,64,240,0,128,0,232,32,80,96,24,64,96,192,216,160,80,224,40,0,128,0,80,64,32,192,176,128,64,128,240,64,160,192,16,0,128,0,60,176,120,16,196,96,208,160,196,240,184,80,60,0,128,0,48,192,224,64,208,128,192,128,16,192,96,64,240,0,128,0,152,224,176,160,104,192,160,64,40,96,176,32,216,0,128,0,208,64,32,192,48,128,64,128,112,64,160,192,144,0,128,0,161,84,98,124,31,104,44,152,111,196,242,108,145] [2,176,6,88,194,24,214,240,54,224,194,56,6,216,98,0,32,0,96,128,32,128,96,0,224,0,160,128,224,128,160,0,176,128,16,64,176,64,144,128,16,0,48,64,144,64,48,0,224,0,160,128,224,128,160,0,32,0,96,128,32,128,96,0,248,64,232,160,248,160,168,64,168,128,120,32,104,160,248,0,32,0,96,128,32,128,96,0,224,0,160,128,224,128,160,0,80,128,240,192,80,192,112,128,240,0,208,192,112,192,208,0,224,0,160,128,224,128,160,0,32,0,96,128,32,128,96,0,76,32,228,16,204,144,196,160,132,64,76,80,100,16,12,0,96,0,32,128,96,128,32,0,160,0,224,128,160,128,224,0,208,128,112,192,208,192,240,128,112,0,80,192,240,192,80,0,160,0,224,128,160,128,224,0,96,0,32,128,96,128,32,0,120,64,104,160,120,160,40,64,40,128,248,32,232,160,120,0,96,0,32,128,96,128,32,0,160,0,224,128,160,128,224,0,48,128,144,64,48,64,16,128,144,0,176,64,16,64,176,0,160,0,224,128,160,128,224,0,96,0,32,128,96,128,32,0,66,176,198,88,2,24,150,240,118,224,130,56,70,216,34]) := congrArg₂ (fun u v => norm (prod u v)) h40 h42
       _ = _ := by decide +kernel

def e45 := Expr.scale 8 e44
theorem h45 : e45.coefficients = [0,0,16,192,80,64,96,192,96,192,48,0,112,128,64,128,64,128,112,192,48,64,96,192,96,192,80,128,16,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,128,0,128,0,0,0,0,0,128,0,128,0,0,0,0,0,128,0,128,0,0,0,0,0,128,0,128,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,192,0,192,0,128,0,128,0,64,0,64,0,0,0,0,0,64,0,64,0,128,0,128,0,192,0,192,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,128,0,128,0,0,0,0,0,128,0,128,0,0,0,0,0,128,0,128,0,0,0,0,0,128,0,128,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,96,128,224,128,64,128,64,128,32,0,160,0,128,0,128,0,160,128,32,128,64,128,64,128,224,0,96,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,128,0,128,0,0,0,0,0,128,0,128,0,0,0,0,0,128,0,128,0,0,0,0,0,128,0,128,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,192,0,192,0,128,0,128,0,64,0,64,0,0,0,0,0,64,0,64,0,128,0,128,0,192,0,192,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,128,0,128,0,0,0,0,0,128,0,128,0,0,0,0,0,128,0,128,0,0,0,0,0,128,0,128,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,16,192,80,64,96,192,96,192,48,0,112,128,64,128,64,128,112,192,48,64,96,192,96,192,80,128,16] := by
  calc _ = norm (times 8 [0,0,2,88,10,168,44,120,108,216,166,96,174,16,136,240,72,48,238,24,134,200,12,24,12,120,42,176,130,0,0,0,0,0,32,128,160,128,192,128,192,128,96,0,224,0,128,0,128,0,96,128,224,128,192,128,192,128,32,0,160,0,0,0,0,0,176,64,112,192,32,64,32,64,16,0,208,128,192,128,192,128,80,64,144,192,32,64,32,64,240,128,48,0,0,0,0,0,224,128,96,128,64,128,64,128,160,0,32,0,128,0,128,0,160,128,32,128,64,128,64,128,224,0,96,0,0,0,0,0,248,160,216,96,80,32,80,160,104,128,72,192,224,64,224,64,200,160,104,224,208,160,208,32,216,64,120,0,0,0,0,0,32,128,160,128,192,128,192,128,96,0,224,0,128,0,128,0,96,128,224,128,192,128,192,128,32,0,160,0,0,0,0,0,80,192,144,64,224,192,224,192,240,0,48,128,64,128,64,128,176,192,112,64,224,192,224,192,16,128,208,0,0,0,0,0,224,128,96,128,64,128,64,128,160,0,32,0,128,0,128,0,160,128,32,128,64,128,64,128,224,0,96,0,0,0,0,0,76,16,124,240,136,208,8,16,164,64,212,96,48,160,176,32,212,144,100,176,200,144,200,208,188,32,204,0,0,0,0,0,96,128,224,128,64,128,64,128,32,0,160,0,128,0,128,0,32,128,160,128,64,128,64,128,96,0,224,0,0,0,0,0,208,192,16,64,224,192,224,192,112,0,176,128,64,128,64,128,48,192,240,64,224,192,224,192,144,128,80,0,0,0,0,0,160,128,32,128,192,128,192,128,224,0,96,0,128,0,128,0,224,128,96,128,192,128,192,128,160,0,32,0,0,0,0,0,120,160,88,96,80,32,80,160,232,128,200,192,224,64,224,64,72,160,232,224,208,160,208,32,88,64,248,0,0,0,0,0,96,128,224,128,64,128,64,128,32,0,160,0,128,0,128,0,32,128,160,128,64,128,64,128,96,0,224,0,0,0,0,0,48,64,240,192,32,64,32,64,144,0,80,128,192,128,192,128,208,64,16,192,32,64,32,64,112,128,176,0,0,0,0,0,160,128,32,128,192,128,192,128,224,0,96,0,128,0,128,0,224,128,96,128,192,128,192,128,160,0,32,0,0,0,0,0,66,88,74,168,172,120,236,216,102,96,110,16,136,240,72,48,46,24,198,200,140,24,140,120,234,176,66]) := congrArg (fun u => norm (times 8 u)) h44
       _ = _ := by decide +kernel

def e46 := Expr.sub e43 e45
theorem h46 : e46.coefficients = [0,0,0,0,240,128,192,128,224,128,192,128,16,0,128,0,64,0,128,0,16,128,192,128,224,128,192,128,240,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,128,0,0,0,0,0,0,0,128,0,0,0,0,0,0,0,128,0,0,0,0,0,0,0,128,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,64,0,0,0,128,0,0,0,192,0,0,0,0,0,0,0,192,0,0,0,128,0,0,0,64,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,128,0,0,0,0,0,0,0,128,0,0,0,0,0,0,0,128,0,0,0,0,0,0,0,128,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,160,0,128,0,64,0,128,0,96,0,0,0,128,0,0,0,96,0,128,0,64,0,128,0,160,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,128,0,0,0,0,0,0,0,128,0,0,0,0,0,0,0,128,0,0,0,0,0,0,0,128,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,64,0,0,0,128,0,0,0,192,0,0,0,0,0,0,0,192,0,0,0,128,0,0,0,64,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,128,0,0,0,0,0,0,0,128,0,0,0,0,0,0,0,128,0,0,0,0,0,0,0,128,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,240,128,192,128,224,128,192,128,16,0,128,0,64,0,128,0,16,128,192,128,224,128,192,128,240] := by
  calc _ = norm (minus [0,0,16,192,64,192,32,64,64,64,240,128,128,128,192,128,128,128,240,192,64,192,32,64,64,64,16,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,128,0,0,0,0,0,0,0,128,0,0,0,0,0,0,0,128,0,0,0,0,0,0,0,128,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,192,0,0,0,128,0,0,0,64,0,0,0,0,0,0,0,64,0,0,0,128,0,0,0,192,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,128,0,0,0,0,0,0,0,128,0,0,0,0,0,0,0,128,0,0,0,0,0,0,0,128,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,96,128,128,128,192,128,128,128,160,0,0,0,128,0,0,0,160,128,128,128,192,128,128,128,96,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,128,0,0,0,0,0,0,0,128,0,0,0,0,0,0,0,128,0,0,0,0,0,0,0,128,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,192,0,0,0,128,0,0,0,64,0,0,0,0,0,0,0,64,0,0,0,128,0,0,0,192,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,128,0,0,0,0,0,0,0,128,0,0,0,0,0,0,0,128,0,0,0,0,0,0,0,128,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,16,192,64,192,32,64,64,64,240,128,128,128,192,128,128,128,240,192,64,192,32,64,64,64,16] [0,0,16,192,80,64,96,192,96,192,48,0,112,128,64,128,64,128,112,192,48,64,96,192,96,192,80,128,16,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,128,0,128,0,0,0,0,0,128,0,128,0,0,0,0,0,128,0,128,0,0,0,0,0,128,0,128,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,192,0,192,0,128,0,128,0,64,0,64,0,0,0,0,0,64,0,64,0,128,0,128,0,192,0,192,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,128,0,128,0,0,0,0,0,128,0,128,0,0,0,0,0,128,0,128,0,0,0,0,0,128,0,128,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,96,128,224,128,64,128,64,128,32,0,160,0,128,0,128,0,160,128,32,128,64,128,64,128,224,0,96,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,128,0,128,0,0,0,0,0,128,0,128,0,0,0,0,0,128,0,128,0,0,0,0,0,128,0,128,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,192,0,192,0,128,0,128,0,64,0,64,0,0,0,0,0,64,0,64,0,128,0,128,0,192,0,192,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,128,0,128,0,0,0,0,0,128,0,128,0,0,0,0,0,128,0,128,0,0,0,0,0,128,0,128,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,16,192,80,64,96,192,96,192,48,0,112,128,64,128,64,128,112,192,48,64,96,192,96,192,80,128,16]) := congrArg₂ (fun u v => norm (minus u v)) h43 h45
       _ = _ := by decide +kernel

def e47 := Expr.mul e40 e40
theorem h47 : e47.coefficients = [0,0,0,0,1,168,212,72,98,24,100,184,79,144,40,208,92,48,232,112,79,72,132,104,162,56,52,88,193,0,0,0,128,0,0,0,144,128,64,128,160,128,64,128,112,0,128,0,64,0,128,0,48,128,64,128,32,128,64,128,208,0,0,0,128,0,0,0,88,192,224,192,48,64,96,64,40,128,192,128,32,128,192,128,232,192,96,192,176,64,224,64,152,0,0,0,128,0,0,0,240,128,192,128,96,128,192,128,16,0,128,0,192,0,128,0,208,128,192,128,224,128,192,128,48,0,0,0,128,0,0,0,124,96,176,224,248,160,112,32,68,192,96,192,16,64,96,64,4,224,240,96,120,32,48,160,188,0,0,0,128,0,0,0,16,128,64,128,160,128,64,128,240,0,128,0,64,0,128,0,176,128,64,128,32,128,64,128,80,0,0,0,128,0,0,0,168,64,32,64,208,192,160,192,216,128,64,128,224,128,64,128,152,64,160,64,80,192,32,192,232,0,0,0,128,0,0,0,240,128,192,128,96,128,192,128,16,0,128,0,192,0,128,0,208,128,192,128,224,128,192,128,48,0,0,0,128,0,0,0,38,240,120,176,12,144,216,80,186,96,240,224,40,32,112,160,122,176,152,112,12,80,184,16,230,0,0,0,128,0,0,0,48,128,192,128,224,128,192,128,208,0,128,0,192,0,128,0,16,128,192,128,96,128,192,128,240,0,0,0,128,0,0,0,232,64,32,64,80,192,160,192,152,128,64,128,224,128,64,128,216,64,160,64,208,192,32,192,168,0,0,0,128,0,0,0,80,128,64,128,32,128,64,128,176,0,128,0,64,0,128,0,240,128,64,128,160,128,64,128,16,0,0,0,128,0,0,0,60,96,176,224,120,160,112,32,132,192,96,192,16,64,96,64,196,224,240,96,248,32,48,160,252,0,0,0,128,0,0,0,48,128,192,128,224,128,192,128,208,0,128,0,192,0,128,0,16,128,192,128,96,128,192,128,240,0,0,0,128,0,0,0,152,192,224,192,176,64,96,64,232,128,192,128,32,128,192,128,40,192,96,192,48,64,224,64,88,0,0,0,128,0,0,0,208,128,64,128,32,128,64,128,48,0,128,0,64,0,128,0,112,128,64,128,160,128,64,128,144,0,0,0,128,0,0,0,161,168,84,72,34,24,228,184,175,144,40,208,92,48,232,112,239,72,4,104,226,56,180,88,33] := by
  calc _ = norm (prod [0,0,1,212,162,252,191,104,44,152,207,68,178,236,49,0,128,0,144,64,160,192,112,128,64,128,48,64,32,192,208,0,128,0,88,224,48,160,168,192,160,64,232,96,48,32,24,0,128,0,240,192,96,64,16,128,192,128,208,192,224,64,48,0,128,0,124,176,248,16,132,96,208,160,4,240,56,80,252,0,128,0,16,64,160,192,240,128,64,128,176,64,32,192,80,0,128,0,168,32,208,96,88,64,96,192,152,160,208,224,104,0,128,0,240,192,96,64,16,128,192,128,208,192,224,64,48,0,128,0,38,120,140,104,90,112,8,144,122,24,108,8,134,0,128,0,48,192,224,64,208,128,192,128,16,192,96,64,240,0,128,0,232,32,80,96,24,64,96,192,216,160,80,224,40,0,128,0,80,64,32,192,176,128,64,128,240,64,160,192,16,0,128,0,60,176,120,16,196,96,208,160,196,240,184,80,60,0,128,0,48,192,224,64,208,128,192,128,16,192,96,64,240,0,128,0,152,224,176,160,104,192,160,64,40,96,176,32,216,0,128,0,208,64,32,192,48,128,64,128,112,64,160,192,144,0,128,0,161,84,98,124,31,104,44,152,111,196,242,108,145] [0,0,1,212,162,252,191,104,44,152,207,68,178,236,49,0,128,0,144,64,160,192,112,128,64,128,48,64,32,192,208,0,128,0,88,224,48,160,168,192,160,64,232,96,48,32,24,0,128,0,240,192,96,64,16,128,192,128,208,192,224,64,48,0,128,0,124,176,248,16,132,96,208,160,4,240,56,80,252,0,128,0,16,64,160,192,240,128,64,128,176,64,32,192,80,0,128,0,168,32,208,96,88,64,96,192,152,160,208,224,104,0,128,0,240,192,96,64,16,128,192,128,208,192,224,64,48,0,128,0,38,120,140,104,90,112,8,144,122,24,108,8,134,0,128,0,48,192,224,64,208,128,192,128,16,192,96,64,240,0,128,0,232,32,80,96,24,64,96,192,216,160,80,224,40,0,128,0,80,64,32,192,176,128,64,128,240,64,160,192,16,0,128,0,60,176,120,16,196,96,208,160,196,240,184,80,60,0,128,0,48,192,224,64,208,128,192,128,16,192,96,64,240,0,128,0,152,224,176,160,104,192,160,64,40,96,176,32,216,0,128,0,208,64,32,192,48,128,64,128,112,64,160,192,144,0,128,0,161,84,98,124,31,104,44,152,111,196,242,108,145]) := congrArg₂ (fun u v => norm (prod u v)) h40 h40
       _ = _ := by decide +kernel

def e48 := Expr.scale 16 e47
theorem h48 : e48.coefficients = [0,0,0,0,16,128,64,128,32,128,64,128,240,0,128,0,192,0,128,0,240,128,64,128,32,128,64,128,16,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,128,0,0,0,0,0,0,0,128,0,0,0,0,0,0,0,128,0,0,0,0,0,0,0,128,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,192,0,0,0,128,0,0,0,64,0,0,0,0,0,0,0,64,0,0,0,128,0,0,0,192,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,128,0,0,0,0,0,0,0,128,0,0,0,0,0,0,0,128,0,0,0,0,0,0,0,128,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,96,0,128,0,192,0,128,0,160,0,0,0,128,0,0,0,160,0,128,0,192,0,128,0,96,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,128,0,0,0,0,0,0,0,128,0,0,0,0,0,0,0,128,0,0,0,0,0,0,0,128,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,192,0,0,0,128,0,0,0,64,0,0,0,0,0,0,0,64,0,0,0,128,0,0,0,192,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,128,0,0,0,0,0,0,0,128,0,0,0,0,0,0,0,128,0,0,0,0,0,0,0,128,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,16,128,64,128,32,128,64,128,240,0,128,0,192,0,128,0,240,128,64,128,32,128,64,128,16] := by
  calc _ = norm (times 16 [0,0,0,0,1,168,212,72,98,24,100,184,79,144,40,208,92,48,232,112,79,72,132,104,162,56,52,88,193,0,0,0,128,0,0,0,144,128,64,128,160,128,64,128,112,0,128,0,64,0,128,0,48,128,64,128,32,128,64,128,208,0,0,0,128,0,0,0,88,192,224,192,48,64,96,64,40,128,192,128,32,128,192,128,232,192,96,192,176,64,224,64,152,0,0,0,128,0,0,0,240,128,192,128,96,128,192,128,16,0,128,0,192,0,128,0,208,128,192,128,224,128,192,128,48,0,0,0,128,0,0,0,124,96,176,224,248,160,112,32,68,192,96,192,16,64,96,64,4,224,240,96,120,32,48,160,188,0,0,0,128,0,0,0,16,128,64,128,160,128,64,128,240,0,128,0,64,0,128,0,176,128,64,128,32,128,64,128,80,0,0,0,128,0,0,0,168,64,32,64,208,192,160,192,216,128,64,128,224,128,64,128,152,64,160,64,80,192,32,192,232,0,0,0,128,0,0,0,240,128,192,128,96,128,192,128,16,0,128,0,192,0,128,0,208,128,192,128,224,128,192,128,48,0,0,0,128,0,0,0,38,240,120,176,12,144,216,80,186,96,240,224,40,32,112,160,122,176,152,112,12,80,184,16,230,0,0,0,128,0,0,0,48,128,192,128,224,128,192,128,208,0,128,0,192,0,128,0,16,128,192,128,96,128,192,128,240,0,0,0,128,0,0,0,232,64,32,64,80,192,160,192,152,128,64,128,224,128,64,128,216,64,160,64,208,192,32,192,168,0,0,0,128,0,0,0,80,128,64,128,32,128,64,128,176,0,128,0,64,0,128,0,240,128,64,128,160,128,64,128,16,0,0,0,128,0,0,0,60,96,176,224,120,160,112,32,132,192,96,192,16,64,96,64,196,224,240,96,248,32,48,160,252,0,0,0,128,0,0,0,48,128,192,128,224,128,192,128,208,0,128,0,192,0,128,0,16,128,192,128,96,128,192,128,240,0,0,0,128,0,0,0,152,192,224,192,176,64,96,64,232,128,192,128,32,128,192,128,40,192,96,192,48,64,224,64,88,0,0,0,128,0,0,0,208,128,64,128,32,128,64,128,48,0,128,0,64,0,128,0,112,128,64,128,160,128,64,128,144,0,0,0,128,0,0,0,161,168,84,72,34,24,228,184,175,144,40,208,92,48,232,112,239,72,4,104,226,56,180,88,33]) := congrArg (fun u => norm (times 16 u)) h47
       _ = _ := by decide +kernel

def e49 := Expr.add e46 e48
theorem h49 : e49.coefficients = [] := by
  calc _ = norm (plus [0,0,0,0,240,128,192,128,224,128,192,128,16,0,128,0,64,0,128,0,16,128,192,128,224,128,192,128,240,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,128,0,0,0,0,0,0,0,128,0,0,0,0,0,0,0,128,0,0,0,0,0,0,0,128,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,64,0,0,0,128,0,0,0,192,0,0,0,0,0,0,0,192,0,0,0,128,0,0,0,64,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,128,0,0,0,0,0,0,0,128,0,0,0,0,0,0,0,128,0,0,0,0,0,0,0,128,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,160,0,128,0,64,0,128,0,96,0,0,0,128,0,0,0,96,0,128,0,64,0,128,0,160,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,128,0,0,0,0,0,0,0,128,0,0,0,0,0,0,0,128,0,0,0,0,0,0,0,128,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,64,0,0,0,128,0,0,0,192,0,0,0,0,0,0,0,192,0,0,0,128,0,0,0,64,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,128,0,0,0,0,0,0,0,128,0,0,0,0,0,0,0,128,0,0,0,0,0,0,0,128,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,240,128,192,128,224,128,192,128,16,0,128,0,64,0,128,0,16,128,192,128,224,128,192,128,240] [0,0,0,0,16,128,64,128,32,128,64,128,240,0,128,0,192,0,128,0,240,128,64,128,32,128,64,128,16,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,128,0,0,0,0,0,0,0,128,0,0,0,0,0,0,0,128,0,0,0,0,0,0,0,128,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,192,0,0,0,128,0,0,0,64,0,0,0,0,0,0,0,64,0,0,0,128,0,0,0,192,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,128,0,0,0,0,0,0,0,128,0,0,0,0,0,0,0,128,0,0,0,0,0,0,0,128,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,96,0,128,0,192,0,128,0,160,0,0,0,128,0,0,0,160,0,128,0,192,0,128,0,96,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,128,0,0,0,0,0,0,0,128,0,0,0,0,0,0,0,128,0,0,0,0,0,0,0,128,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,192,0,0,0,128,0,0,0,64,0,0,0,0,0,0,0,64,0,0,0,128,0,0,0,192,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,128,0,0,0,0,0,0,0,128,0,0,0,0,0,0,0,128,0,0,0,0,0,0,0,128,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,16,128,64,128,32,128,64,128,240,0,128,0,192,0,128,0,240,128,64,128,32,128,64,128,16]) := congrArg₂ (fun u v => norm (plus u v)) h46 h48
       _ = _ := by decide +kernel

theorem v_zero : e15.coefficients=[] := h15
theorem w_zero : e23.coefficients=[] := h23
theorem final_zero : e49.coefficients=[] := h49

end OddCert.Fast

end

section

namespace OddCert

noncomputable section

local instance : CharP R 256 := charP_of_injective_ringHom (PowerSeries.C_injective (R := ZMod 256)) 256

def P (t : R) := t*(1-t)^2
def K (n d : R) := (d-n)^2 - 4*n^2
def VN (t : R) := ev t vn
def VD (t : R) := ev t vd
def WN (t : R) := ev t wn
def WD (t : R) := ev t wd
def A (t : R) := K t 1
def BP (t : R) := K (VN t) (VD t)
def BD (t : R) := (VD t)^2
def CP (t : R) := (WD t-WN t)^2*K (WN t) (WD t)
def CD (t : R) := (WD t)^4

theorem vc_num (t : R) (ht : PowerSeries.constantCoeff t=0) : PowerSeries.constantCoeff (VN t)=0 := by
  rw [VN, vn, ev]
  simp [ht]
theorem vc_den (t : R) (ht : PowerSeries.constantCoeff t=0) : PowerSeries.constantCoeff (VD t)=1 := by
  rw [VD, vd, ev]
  simp [ht]
theorem wc_num (t : R) (ht : PowerSeries.constantCoeff t=0) : PowerSeries.constantCoeff (WN t)=0 := by
  rw [WN, wn, ev]
  simp [ht]
theorem wc_den (t : R) (ht : PowerSeries.constantCoeff t=0) : PowerSeries.constantCoeff (WD t)=1 := by
  rw [WD, wd, ev]
  simp [ht]

namespace Check
open Expr
def x := lit [0,1]
def one := lit [1]
def square (a : Expr) := mul a a
def cube (a : Expr) := mul (square a) a
def p := mul x (square (sub one x))
def k (n d : Expr) := sub (square (sub d n)) (scale 4 (square n))
def v := lit vn
def d := lit vd
def w := lit wn
def e := lit wd
def vCheck := add (mul v (square (sub d v))) (mul p (cube d))
def wCheck := sub (mul w (square (sub e w))) (mul (square p) (cube e))
def a := k x one
def bp := k v d
def bd := square d
def cp := mul (square (sub e w)) (k w e)
def cd := square (square e)
def t1 := mul (sub bp (mul a bd)) cp
def t2 := mul (square p) (mul a (mul bp cd))
def t3 := mul (add bp (mul a bd)) cp
def finalCheck := add (sub (square t1) (scale 8 (mul t2 t3))) (scale 16 (square t2))

set_option maxRecDepth 100000
set_option maxHeartbeats 100000000
theorem v_zero : vCheck.coefficients = [] := Fast.v_zero
theorem w_zero : wCheck.coefficients = [] := Fast.w_zero
theorem final_zero : finalCheck.coefficients = [] := Fast.final_zero

end Check

open Check
theorem v_lift (t : R) : VN t*(VD t-VN t)^2 = -(P t)*(VD t)^3 := by
  have h := (Expr.sound t vCheck).trans (congrArg (ev t) v_zero)
  change _ = 0 at h
  simp only [vCheck,Check.p,x,one,v,d,square,cube,Expr.eval,ev,Nat.cast_one,
    Nat.cast_zero,mul_zero,add_zero,mul_one,zero_add] at h
  unfold P VN VD
  linear_combination h

theorem w_lift (t : R) : WN t*(WD t-WN t)^2 = (P t)^2*(WD t)^3 := by
  have h := (Expr.sound t wCheck).trans (congrArg (ev t) w_zero)
  change _ = 0 at h
  simp only [wCheck,Check.p,x,one,w,e,square,cube,Expr.eval,ev,Nat.cast_one,
    Nat.cast_zero,mul_zero,add_zero,mul_one,zero_add] at h
  unfold P WN WD
  linear_combination h

theorem cleared (t : R) :
    (BP t-A t*BD t)^2*(CP t)^2-8*(P t)^2*(A t*BD t+BP t)*A t*BP t*CP t*CD t
      +16*(P t)^4*(A t)^2*(BP t)^2*(CD t)^2=0 := by
  have h := (Expr.sound t finalCheck).trans (congrArg (ev t) final_zero)
  change _ = 0 at h
  have hx : Expr.eval t x=t := by simp [x, Expr.eval, ev]
  have ho : Expr.eval t one=1 := by simp [one, Expr.eval, ev]
  have hs (z : Expr) : Expr.eval t (square z)=(Expr.eval t z)^2 := by simp [square,Expr.eval,pow_two]
  have hk (z y : Expr) : Expr.eval t (k z y)=K (Expr.eval t z) (Expr.eval t y) := by
    simp [k, Expr.eval, hs, K]
  have hp : Expr.eval t Check.p=P t := by simp [Check.p,Expr.eval,hs,hx,ho,P]
  have ha : Expr.eval t a=A t := by simp [a,hk,hx,ho,A]
  have hb : Expr.eval t bp=BP t := by rw [bp,hk]; rfl
  have hd : Expr.eval t bd=BD t := by rw [bd,hs]; rfl
  have hc : Expr.eval t cp=CP t := by simp only [cp,Expr.eval,hs,hk]; rfl
  have he : Expr.eval t cd=CD t := by
    simp only [cd,hs]; change ((WD t)^2)^2=(WD t)^4; ring
  simp only [finalCheck,t1,t2,t3,Expr.eval,hs,hp,ha,hb,hd,hc,he,Nat.cast_ofNat] at h
  linear_combination h

end
end OddCert

end

section

namespace OddSemantic

abbrev S := PowerSeries (ZMod 256)

/-- A unit with zero product may be canceled even over a ring with zero divisors. -/
theorem cancel_zero {R : Type*} [CommRing R] {a u : R}
    (hu : IsUnit u) (h : a*u=0) : a=0 := by
  exact hu.mul_right_cancel (show a*u=0*u by simpa using h)

/-- Uniqueness of the root of the cubic with zero constant term, in homogeneous
coordinates. The second factor of the difference of the two cubics has
constant coefficient one. -/
theorem identify (v n d : S) (v0 : PowerSeries.constantCoeff v=0)
    (n0 : PowerSeries.constantCoeff n=0) (d0 : PowerSeries.constantCoeff d=1)
    (eqn : n*(d-n)^2 = v*(1-v)^2*d^3) : v*d=n := by
  let u := d^2-2*d*(v*d+n)+(v*d)^2+v*d*n+n^2
  have hu : IsUnit u := by
    apply PowerSeries.isUnit_iff_constantCoeff.mpr
    simp [u,v0,n0,d0]
  apply sub_eq_zero.mp
  apply cancel_zero hu
  calc
    (v*d-n)*u = v*(1-v)^2*d^3-n*(d-n)^2 := by dsimp [u]; ring
    _ = 0 := sub_eq_zero.mpr eqn.symm

def k {R : Type*} [CommRing R] (n d : R) := (d-n)^2 - 4*n^2

theorem k_homogeneous {R : Type*} [CommRing R] (y d : R) :
    k (y*d) d = k y 1*d^2 := by unfold k; ring

theorem c_homogeneous {R : Type*} [CommRing R] (y d : R) :
    (d-y*d)^2*k (y*d) d = ((1-y)^2*k y 1)*d^4 := by unfold k; ring

def cleared {R : Type*} [CommRing R] (x a b bd c cd : R) : R :=
  (b-a*bd)^2*c^2 - 8*x^2*(a*bd+b)*a*b*c*cd + 16*x^4*a^2*b^2*cd^2

def relation {R : Type*} [CommRing R] (x m n l : R) : R :=
  (m-n)^2 - 8*x^2*(m+n)*l + 16*x^4*l^2

theorem unscale {R : Type*} [CommRing R] (x a b c bd cd : R)
    (hbd : IsUnit bd) (hcd : IsUnit cd) (h : cleared x a (b*bd) bd (c*cd) cd=0) :
    cleared x a b 1 c 1=0 := by
  apply cancel_zero ((hbd.pow 2).mul (hcd.pow 2))
  calc
    cleared x a b 1 c 1 * (bd^2*cd^2) = cleared x a (b*bd) bd (c*cd) cd := by unfold cleared; ring
    _ = 0 := h

theorem remove_denominators {R : Type*} [CommRing R] (x a b c m n l : R)
    (hm : a*m=1) (hn : b*n=1) (hl : c*l=1) (h : cleared x a b 1 c 1=0) :
    relation x m n l=0 := by
  have d : (b-a)*(m*n) = m-n := by
    calc _ = (b*n)*m-(a*m)*n := by ring
         _ = _ := by rw [hm, hn, one_mul, one_mul]
  have s : (a+b)*a*b*(m*n)^2 = m+n := by
    calc _ = ((a*m)*(b*n))*((b*n)*m+(a*m)*n) := by ring
         _ = _ := by rw [hm,hn]; ring
  calc
    relation x m n l =
        ((b-a)*(m*n))^2*(c*l)^2 - 8*x^2*((a+b)*a*b*(m*n)^2)*(c*l)*l +
          16*x^4*((a*m)*(b*n))^2*l^2 := by rw [s,d,hm,hn,hl]; unfold relation; ring
    _ = cleared x a b 1 c 1 * (m*n*l)^2 := by unfold cleared; ring
    _ = 0 := by rw [h,zero_mul]

/-- Convert any normalized polynomial verification for the cubic substitutions
into the relation between the three inverse series. -/
theorem sound (x t v w vn vd wn wd m n l : S)
    (v0 : PowerSeries.constantCoeff v=0) (w0 : PowerSeries.constantCoeff w=0)
    (vn0 : PowerSeries.constantCoeff vn=0) (vd0 : PowerSeries.constantCoeff vd=1)
    (wn0 : PowerSeries.constantCoeff wn=0) (wd0 : PowerSeries.constantCoeff wd=1)
    (vsub : vn*(vd-vn)^2 = v*(1-v)^2*vd^3)
    (wsub : wn*(wd-wn)^2 = w*(1-w)^2*wd^3)
    (cert : cleared x (k t 1) (k vn vd) (vd^2) ((wd-wn)^2*k wn wd) (wd^4)=0)
    (hm : k t 1*m=1) (hn : k v 1*n=1) (hl : ((1-w)^2*k w 1)*l=1) :
    relation x m n l=0 := by
  have ev := identify v vn vd v0 vn0 vd0 vsub
  have ew := identify w wn wd w0 wn0 wd0 wsub
  have vdunit : IsUnit vd := PowerSeries.isUnit_iff_constantCoeff.mpr (by rw [vd0]; exact isUnit_one)
  have wdunit : IsUnit wd := PowerSeries.isUnit_iff_constantCoeff.mpr (by rw [wd0]; exact isUnit_one)
  rw [← ev, ← ew, k_homogeneous, c_homogeneous] at cert
  exact remove_denominators _ _ _ _ _ _ _ hm hn hl (unscale _ _ _ _ _ _ (vdunit.pow 2) (wdunit.pow 4) cert)

end OddSemantic

end

section

namespace OddSemantic

/-- The cleared polynomial certificate, evaluated at the three normalized
branches of the Catalan cubic, gives an identity of power series modulo 256. -/
theorem inverse_relation (t v w m n l : S)
    (ht : PowerSeries.constantCoeff t = 0)
    (hv : PowerSeries.constantCoeff v = 0)
    (hw : PowerSeries.constantCoeff w = 0)
    (tx : OddCert.P t = PowerSeries.X)
    (vx : OddCert.P v = -PowerSeries.X)
    (wx : OddCert.P w = PowerSeries.X^2)
    (hm : OddCert.K t 1*m=1)
    (hn : OddCert.K v 1*n=1)
    (hl : ((1-w)^2*OddCert.K w 1)*l=1) :
    (m-n)^2 - 8*PowerSeries.X^2*(m+n)*l + 16*PowerSeries.X^4*l^2 = 0 := by
  apply sound PowerSeries.X t v w (OddCert.VN t) (OddCert.VD t)
    (OddCert.WN t) (OddCert.WD t) m n l hv hw
    (OddCert.vc_num t ht) (OddCert.vc_den t ht)
    (OddCert.wc_num t ht) (OddCert.wc_den t ht)
  · change _ = OddCert.P v * _
    rw [OddCert.v_lift, tx, vx]
  · change _ = OddCert.P w * _
    rw [OddCert.w_lift, tx, wx]
  · rw [← tx]
    exact OddCert.cleared t
  · exact hm
  · exact hn
  · exact hl

#print axioms inverse_relation

end OddSemantic

end

section

open PowerSeries

namespace OddEight

abbrev S256 := PowerSeries (ZMod 256)

/-- Semantic conclusion of the finite polynomial identity evaluated on the three
branches corresponding to X, -X and X². -/
def BranchIdentity : Prop :=
  ∀ t v w m n l : S256,
    constantCoeff t = 0 → constantCoeff v = 0 → constantCoeff w = 0 →
    t*(1-t)^2 = X → v*(1-v)^2 = -X → w*(1-w)^2 = X^2 →
    ((1-t)^2-4*t^2)*m=1 → ((1-v)^2-4*v^2)*n=1 →
    ((1-w)^2*((1-w)^2-4*w^2))*l=1 →
    (m-n)^2 - 8*X^2*(m+n)*l + 16*X^4*l^2 = 0

theorem transport (certificate : BranchIdentity)
    (g c A B : PowerSeries ℤ) (hg : g=1+X*g^3)
    (hc : c^2*(1-4*(g-1)^2)=1) (hA : A=g*c) (hB : B=g^2*c) :
    PowerSeries.map (Int.castRingHom (ZMod 256)) (Odd8.oddEliminant (A^2) (B^2)) = 0 := by
  let U : PowerSeries ℤ := X*g^2
  have hG : g*(1-U) = 1 := by dsimp [U]; linear_combination hg
  have hGU : g*U = g-1 := by linear_combination -hG
  have hX : U*(1-U)^2 = X := by
    calc U*(1-U)^2 = X*(g*(1-U))^2 := by dsimp [U]; ring
         _ = X := by rw [hG, one_pow, mul_one]
  have hK : g^2*((1-U)^2-4*U^2) = 1-4*(g-1)^2 := by
    calc _ = (g*(1-U))^2-4*(g*U)^2 := by ring
         _ = _ := by rw [hG,hGU,one_pow]
  have hM : ((1-U)^2-4*U^2)*A^2 = 1 := by
    calc _ = c^2*(g^2*((1-U)^2-4*U^2)) := by rw [hA]; ring
         _ = 1 := by rw [hK,hc]
  have hL : ((1-U)^2*((1-U)^2-4*U^2))*B^2 = 1 := by
    calc _ = (g*(1-U))^2 * (c^2*(g^2*((1-U)^2-4*U^2))) := by rw [hB]; ring
         _ = 1 := by rw [hG,hK,hc,one_pow,one_mul]
  let F := PowerSeries.map (Int.castRingHom (ZMod 256))
  let J := F.comp (rescale (-1 : ℤ))
  let E := F.comp (PowerSeries.expand (R := ℤ) 2 (by decide)).toRingHom
  have hFX : F X = X := PowerSeries.map_X _
  have hJX : J X = -X := by simp [J, F]
  have hEX : E X = X^2 := by simp [E, F, expand_X]
  have ht : constantCoeff (F U) = 0 := by simp [U,map_mul,hFX]
  have hv : constantCoeff (J U) = 0 := by simp [U,map_mul,hJX]
  have hw : constantCoeff (E U) = 0 := by simp [U,map_mul,hEX]
  have hz := certificate (F U) (J U) (E U) (F (A^2)) (J (A^2)) (E (B^2)) ht hv hw
    (by simpa only [map_mul,map_pow,map_sub,map_one,hFX] using congrArg F hX)
    (by simpa only [map_mul,map_pow,map_sub,map_one,hJX] using congrArg J hX)
    (by simpa only [map_mul,map_pow,map_sub,map_one,hEX] using congrArg E hX)
    (by simpa only [map_mul,map_pow,map_sub,map_one,map_ofNat] using congrArg F hM)
    (by simpa only [map_mul,map_pow,map_sub,map_one,map_ofNat] using congrArg J hM)
    (by simpa only [map_mul,map_pow,map_sub,map_one,map_ofNat] using congrArg E hL)
  change F ((A^2-rescale (-1) (A^2))^2 - 8*X^2*(A^2+rescale (-1) (A^2))*
      expand 2 (by decide) (B^2) + 16*X^4*(expand 2 (by decide) (B^2))^2) = 0
  simpa only [map_add,map_sub,map_pow,map_mul,map_ofNat,hFX,J,E,RingHom.comp_apply,
    AlgHom.toRingHom_eq_coe,RingHom.coe_coe] using hz

theorem congr_of_certificate (certificate : BranchIdentity) (a b : ℕ → ℤ)
    (ha0 : a 0 = 1) (hb0 : b 0 = 1)
    (ha : ∀ n, ∑ k ∈ Finset.range (n+1), a (n-k)*a k = (Sources.originalSource n : ℤ))
    (hb : ∀ n, ∑ k ∈ Finset.range (n+1), b (n-k)*b k = (Sources.shiftedSource n : ℤ)) :
    ∀ n, b n ≡ a (2*n+1) [ZMOD 8] := by
  obtain ⟨g,c,hg,_,_,hc,hA,hB⟩ := Sources.normalize a b ha0 hb0 ha hb
  have h1 := ha 1
  norm_num [Finset.sum_range_succ, Sources.originalSource,ha0] at h1
  have hA1 : a 1 = 1 := by omega
  simpa only [coeff_mk] using Odd8.odd_congr_of_eliminant_map (PowerSeries.mk a) (PowerSeries.mk b)
    (by simpa only [coeff_mk] using ha0) (by simpa only [coeff_mk] using hA1)
    (by simpa only [coeff_mk] using hb0) (transport certificate g c _ _ hg hc hA hB)

end OddEight

end

section

namespace OddEight.Canonical

open PowerSeries Finset
open OddEight.Sources

/-- The integral sequence with constant coefficient one and the original
binomial self-convolution. Uniqueness is proved below. -/
noncomputable def A183161 : ℕ → ℤ := roots_exist.choose

/-- The integral sequence with constant coefficient one and the shifted
binomial self-convolution. -/
noncomputable def A219197 : ℕ → ℤ := roots_exist.choose_spec.choose

theorem A183161_zero : A183161 0=1 := roots_exist.choose_spec.choose_spec.1
theorem A219197_zero : A219197 0=1 := roots_exist.choose_spec.choose_spec.2.1

theorem A183161_convolution (n : ℕ) :
    ∑ k ∈ range (n+1), A183161 (n-k)*A183161 k = (originalSource n : ℤ) :=
  roots_exist.choose_spec.choose_spec.2.2.1 n

theorem A219197_convolution (n : ℕ) :
    ∑ k ∈ range (n+1), A219197 (n-k)*A219197 k = (shiftedSource n : ℤ) :=
  roots_exist.choose_spec.choose_spec.2.2.2 n

/-- A unit-constant formal square root is unique over the integers. -/
theorem convolution_unique (s a b : ℕ → ℤ) (ha : a 0=1) (hb : b 0=1)
    (has : ∀ n, ∑ k ∈ range (n+1), a (n-k)*a k = s n)
    (hbs : ∀ n, ∑ k ∈ range (n+1), b (n-k)*b k = s n) : a=b := by
  let f := PowerSeries.mk a
  let g := PowerSeries.mk b
  have h : f^2=g^2 := by
    ext n
    exact (coeff_square a n).trans ((has n).trans ((hbs n).symm.trans (coeff_square b n).symm))
  have hfg : (f-g)*(f+g)=0 := by linear_combination h
  rcases mul_eq_zero.mp hfg with e | e
  · have eqn := sub_eq_zero.mp e
    funext n
    simpa only [f, g, coeff_mk] using congrArg (coeff n) eqn
  · have hh := congrArg (constantCoeff (R := ℤ)) e
    have hf : constantCoeff f = 1 := ha
    have hg : constantCoeff g = 1 := hb
    rw [map_add, hf, hg, map_zero] at hh
    omega

theorem A183161_unique (a : ℕ → ℤ) (ha : a 0=1)
    (h : ∀ n, ∑ k ∈ range (n+1), a (n-k)*a k = (originalSource n : ℤ)) : a=A183161 :=
  convolution_unique _ _ _ ha A183161_zero h A183161_convolution

theorem A219197_unique (b : ℕ → ℤ) (hb : b 0=1)
    (h : ∀ n, ∑ k ∈ range (n+1), b (n-k)*b k = (shiftedSource n : ℤ)) : b=A219197 :=
  convolution_unique _ _ _ hb A219197_zero h A219197_convolution

end OddEight.Canonical

end

section

/-!
# The odd-index congruence between A219197 and A183161

A183161 is the integral square root of the A183160 generating function
with constant term one. A219197 is the same normalization of the square
root of A199033. The two convolution hypotheses below write their defining
binomial sums in full. The existence theorem constructs both sequences.
-/

open Finset

namespace OddEight

theorem a219197_odd_a183161_mod8 (a b : ℕ → ℤ)
    (ha0 : a 0 = 1) (hb0 : b 0 = 1)
    (ha : ∀ n, ∑ k ∈ range (n+1), a (n-k)*a k =
      ((∑ k ∈ range (n+1), (n+k).choose (n-k) * (2*n-k).choose k : ℕ) : ℤ))
    (hb : ∀ n, ∑ k ∈ range (n+1), b (n-k)*b k =
      ((∑ k ∈ range (n+1), (n+k+1).choose (n-k) * (2*n-k+1).choose k : ℕ) : ℤ)) :
    ∀ n, b n ≡ a (2*n+1) [ZMOD 8] := by
  apply congr_of_certificate _ a b ha0 hb0 ha hb
  exact OddSemantic.inverse_relation

theorem a219197_odd_a183161_exists :
    ∃ a b : ℕ → ℤ, a 0 = 1 ∧ b 0 = 1 ∧
      (∀ n, ∑ k ∈ range (n+1), a (n-k)*a k = (Sources.originalSource n : ℤ)) ∧
      (∀ n, ∑ k ∈ range (n+1), b (n-k)*b k = (Sources.shiftedSource n : ℤ)) ∧
      ∀ n, b n ≡ a (2*n+1) [ZMOD 8] := by
  obtain ⟨a,b,ha0,hb0,ha,hb⟩ := Sources.roots_exist
  exact ⟨a,b,ha0,hb0,ha,hb,a219197_odd_a183161_mod8 a b ha0 hb0 ha hb⟩

#print axioms a219197_odd_a183161_mod8
#print axioms a219197_odd_a183161_exists

end OddEight

end

section

namespace OddEight.Canonical

/-- The odd-indexed terms of A183161 are congruent to A219197 modulo eight. -/
theorem a219197_odd_a183161_mod8 (n : ℕ) :
    A219197 n ≡ A183161 (2*n+1) [ZMOD 8] :=
  OddEight.a219197_odd_a183161_mod8 A183161 A219197 A183161_zero A219197_zero
    A183161_convolution A219197_convolution n

#print axioms a219197_odd_a183161_mod8

end OddEight.Canonical

end

section

namespace OddEight.Canonical

open OddEight.Sources Finset

/-- The comparison at n=1 gives a difference of 24. -/
theorem sharpness_terms : A219197 1=2 ∧ A183161 3=26 := by
  have a1 := A183161_convolution 1
  have a2 := A183161_convolution 2
  have a3 := A183161_convolution 3
  have b1 := A219197_convolution 1
  norm_num [sum_range_succ, originalSource, shiftedSource, A183161_zero, A219197_zero,
    Nat.choose] at a1 a2 a3 b1
  have h1 : A183161 1=1 := by omega
  rw [h1] at a2 a3
  have h2 : A183161 2=5 := by linarith
  rw [h2] at a3
  constructor <;> linarith

theorem fails_mod_sixteen : ¬ A219197 1 ≡ A183161 (2*1+1) [ZMOD 16] := by
  change ¬ A219197 1 ≡ A183161 3 [ZMOD 16]
  rw [sharpness_terms.1, sharpness_terms.2]
  decide

/-- A second difference removes the odd factor in 24. -/
theorem second_terms : A219197 2=9 ∧ A183161 5=841 := by
  have a1 := A183161_convolution 1
  have a2 := A183161_convolution 2
  have a4 := A183161_convolution 4
  have a5 := A183161_convolution 5
  have b2 := A219197_convolution 2
  norm_num [sum_range_succ, originalSource, shiftedSource, A183161_zero,
    A219197_zero, sharpness_terms.1, sharpness_terms.2, Nat.choose] at a1 a2 a4 a5 b2
  have h1 : A183161 1=1 := by omega
  rw [h1] at a2 a4 a5
  have h2 : A183161 2=5 := by linarith
  rw [h2] at a4 a5
  have h4 : A183161 4=145 := by linarith
  rw [h4] at a5
  constructor <;> linarith

/-- Every integer modulus valid for the whole comparison divides eight. -/
theorem common_modulus_dvd_eight (d : ℤ)
    (h : ∀ n, A219197 n ≡ A183161 (2*n+1) [ZMOD d]) : d ∣ 8 := by
  have h24 := Int.modEq_iff_dvd.mp (h 1)
  have h832 := Int.modEq_iff_dvd.mp (h 2)
  change d ∣ A183161 3 - A219197 1 at h24
  change d ∣ A183161 5 - A219197 2 at h832
  rw [sharpness_terms.2, sharpness_terms.1] at h24
  rw [second_terms.2, second_terms.1] at h832
  obtain ⟨q, hq⟩ := h24
  obtain ⟨r, hr⟩ := h832
  refine ⟨35*q-r, ?_⟩
  linear_combination 35*hq - hr

end OddEight.Canonical

end

#print axioms OddEight.Canonical.fails_mod_sixteen
#print axioms OddEight.Canonical.common_modulus_dvd_eight
