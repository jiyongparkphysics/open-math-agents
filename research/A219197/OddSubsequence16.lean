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
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Nat.Bitwise

/-!
# When A219197 differs from the odd-indexed terms of A183161 modulo 16

`Odd16.difference_mod16` gives the exact remainder. The theorem
`Odd16.exception_iff` identifies every index at which the residues differ:
these are exactly 8k+1 where k has no consecutive ones in base two (A003714).
Both sequences are the unique normalized integer square roots of their OEIS
binomial self-convolutions. No finite truncation assumption enters the proof.

The earlier modulo-eight comparison and its credits are at
https://github.com/jiyongparkphysics/open-math-agents/blob/177ac5457e4cca5b06e9b49574619c958347deea/research/A219197/OddSubsequence.lean .
The first sections reuse integral Lagrange inversion, ternary series and
Fibonacci-polynomial results from CubeJerry's A219197 solution:
https://github.com/lefttosolve2/open-math-agents/pull/33262 .
For the generating function of A183161 see Paul Hanna's OEIS entry and Chain.Ren's proof:
https://oeis.org/A183161 and https://github.com/Asakitan/oeis-a183161 .
The second sequence and the binary set are https://oeis.org/A219197 and https://oeis.org/A003714 .

Modulo-sixteen classification by jiyongparkphysics with Codex (GPT-6).
Reproduce with Lean 4.33.1 and Mathlib 0df444a360eaa60ab8c11dca51a86af692955474:
`lake env lean OddSubsequence16.lean`.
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

open Finset

namespace Odd16

def squareCoeff (a : ℕ → ℤ) (n : ℕ) : ℤ :=
  ∑ k ∈ range (n+1), a k * a (n-k)

theorem root_lift (a b : ℕ → ℤ) (ha : a 0 = 1) (hb : b 0 = 1)
    (hs : ∀ n, squareCoeff a n ≡ squareCoeff b n [ZMOD 32]) :
    ∀ n, 16 ∣ a n - b n := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    let d := fun j => a j - b j
    have dz : d 0 = 0 := by simp [d, ha, hb]
    have mid : 16 ∣ ∑ j ∈ range n, d j * b (n-j) := by
      apply Finset.dvd_sum
      intro j hj
      exact dvd_mul_of_dvd_left (ih j (mem_range.mp hj)) _
    have cross : 32 ∣ ∑ j ∈ range (n+1), d j * d (n-j) := by
      apply Finset.dvd_sum
      intro j hj
      have hjn := mem_range.mp hj
      by_cases h0 : j = 0
      · simp [h0, dz]
      by_cases hn : j = n
      · simp [hn, dz]
      obtain ⟨t, ht⟩ := ih j (by omega)
      obtain ⟨u, hu⟩ := ih (n-j) (by omega)
      refine ⟨8*t*u, ?_⟩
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

end Odd16

end

section

namespace Odd16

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
    (h : ∀ n, (512:ℤ) ∣ coeff n (oddEliminant (A^2) (B^2))) :
    ∀ n, coeff n B ≡ coeff (2*n+1) A [ZMOD 16] := by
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
  have hfg : (C (32:ℤ) : PS) ∣ F*G := by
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
  have hF : F = C (32:ℤ)*(z*↑(u⁻¹)) := by
    calc F = (F*G)*↑(u⁻¹) := by rw [← hu, mul_assoc, Units.mul_inv, mul_one]
         _ = _ := by rw [hz, mul_assoc]
  have hsq (n : ℕ) :
      squareCoeff (fun k => coeff k o) n ≡ squareCoeff (fun k => coeff k B) n [ZMOD 32] := by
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
    (h : PowerSeries.map (Int.castRingHom (ZMod 512)) (oddEliminant (A^2) (B^2)) = 0) :
    ∀ n, coeff n B ≡ coeff (2*n+1) A [ZMOD 16] := by
  apply odd_congr_of_eliminant_dvd A B hA0 hA1 hB0
  intro n
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 512).mp
  have hcoeff := congrArg (coeff n) h
  simpa only [coeff_map, Int.coe_castRingHom, map_zero] using hcoeff

end
end Odd16

end

section

namespace Odd16Cert

abbrev R := PowerSeries (ZMod 512)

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
  | h::t, k::s => (h+k)%512 :: plus t s

def times (m : Nat) (b : List Nat) := b.map (fun v => (m*v)%512)

def prod : List Nat → List Nat → List Nat
  | [], _ => []
  | h::t, b => plus (times h b) (0::prod t b)

variable {S : Type*} [CommRing S] [CharP S 512]

theorem cast_modulus (x : Nat) : ((x%512 : Nat) : S) = x := by
  have h := congrArg (fun n : Nat => (n : S)) (Nat.mod_add_div x 512)
  simpa only [Nat.cast_add, Nat.cast_mul, CharP.cast_eq_zero S 512, zero_mul, add_zero] using h

omit [CharP S 512] in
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
    change ((m*b%512 : Nat) : S) + t * ev t (times m bs) = _
    rw [ih, cast_modulus, Nat.cast_mul, ev]
    ring

theorem ev_prod (t : S) (p q : List Nat) : ev t (prod p q) = ev t p * ev t q := by
  induction p with
  | nil => simp [prod, ev]
  | cons h s ih =>
    simp only [prod, ev_plus, ev_times, ev, Nat.cast_zero, zero_add, ih]
    ring

def minus (a b : List Nat) := plus a (times 511 b)

theorem ev_minus (t : S) (p q : List Nat) : ev t (minus p q) = ev t p - ev t q := by
  have hn : (511:S) = -1 := by
    have h : (512:S) = 0 := CharP.cast_eq_zero S 512
    linear_combination h
  rw [minus, ev_plus, ev_times]
  push_cast
  rw [hn]
  ring

end Odd16Cert

end

section

namespace Odd16Cert

def vn : List Nat := [0,511,18,349,12,47,374,405,232,277,254,143,460,61,186,511]

def vd : List Nat := [1,498,91,148,489,46,443,152,443,46,489,148,91,498,1]

def wn : List Nat := [0,0,1,488,278,480,125,384,360,96,482,208,356,352,322,192,40,288,349,264,502,320,1]

def wd : List Nat := [1,492,190,396,237,368,360,304,18,488,436,488,18,304,360,368,237,396,190,492,1]

end Odd16Cert

end

section

namespace Odd16Cert

/-- Reflection of polynomial arithmetic in characteristic 512. Coefficient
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

theorem sound {S : Type*} [CommRing S] [CharP S 512] (t : S) (p : Expr) :
    eval t p = ev t p.coefficients := by
  induction p <;> simp_all only [eval, coefficients, ev_norm, ev_plus, ev_minus, ev_prod, ev_times]

end Expr
end Odd16Cert

end

section

/-! Generated local certificates. Each concrete convolution is checked by the Lean kernel. -/
namespace Odd16Cert.Reflect

open Expr
set_option maxRecDepth 200000
set_option maxHeartbeats 100000000

def c0 : List Nat := [0,1]
def e0 := lit c0
theorem h0 : e0.coefficients = c0 := rfl

def c1 : List Nat := [1]
def e1 := lit c1
theorem h1 : e1.coefficients = c1 := rfl

def c2 : List Nat := [1,511]
def e2 := Expr.sub e1 e0
theorem h2 : e2.coefficients = c2 := by
  calc _ = norm (minus c1 c0) := congrArg₂ (fun u v => norm (minus u v)) h1 h0
       _ = _ := by decide +kernel

def c3 : List Nat := [1,510,1]
def e3 := Expr.mul e2 e2
theorem h3 : e3.coefficients = c3 := by
  calc _ = norm (prod c2 c2) := congrArg₂ (fun u v => norm (prod u v)) h2 h2
       _ = _ := by decide +kernel

def c4 : List Nat := [0,1,510,1]
def e4 := Expr.mul e0 e3
theorem h4 : e4.coefficients = c4 := by
  calc _ = norm (prod c0 c3) := congrArg₂ (fun u v => norm (prod u v)) h0 h3
       _ = _ := by decide +kernel

def c5 : List Nat := vn
def e5 := lit c5
theorem h5 : e5.coefficients = c5 := rfl

def c6 : List Nat := vd
def e6 := lit c6
theorem h6 : e6.coefficients = c6 := rfl

def c7 : List Nat := wn
def e7 := lit c7
theorem h7 : e7.coefficients = c7 := rfl

def c8 : List Nat := wd
def e8 := lit c8
theorem h8 : e8.coefficients = c8 := rfl

def c9 : List Nat := [1,499,73,311,477,511,69,259,211,281,235,5,143,437,327,1]
def e9 := Expr.sub e6 e5
theorem h9 : e9.coefficients = c9 := by
  calc _ = norm (minus c6 c5) := congrArg₂ (fun u v => norm (minus u v)) h6 h5
       _ = _ := by decide +kernel

def c10 : List Nat := [1,486,315,260,245,234,127,360,269,102,15,444,65,474,307,176,51,482,161,60,239,430,269,360,383,210,341,388,283,142,1]
def e10 := Expr.mul e9 e9
theorem h10 : e10.coefficients = c10 := by
  calc _ = norm (prod c9 c9) := congrArg₂ (fun u v => norm (prod u v)) h9 h9
       _ = _ := by decide +kernel

def c11 : List Nat := [0,511,44,78,444,441,56,404,440,269,460,182,508,267,288,240,32,358,344,252,248,202,208,248,208,202,248,252,344,358,32,240,288,267,508,182,460,269,440,404,56,441,444,78,44,511]
def e11 := Expr.mul e5 e10
theorem h11 : e11.coefficients = c11 := by
  calc _ = norm (prod c5 c10) := congrArg₂ (fun u v => norm (prod u v)) h5 h10
       _ = _ := by decide +kernel

def c12 : List Nat := [1,484,378,308,507,24,420,216,265,492,38,124,251,400,376,400,251,124,38,492,265,216,420,24,507,308,378,484,1]
def e12 := Expr.mul e6 e6
theorem h12 : e12.coefficients = c12 := by
  calc _ = norm (prod c6 c6) := congrArg₂ (fun u v => norm (prod u v)) h6 h6
       _ = _ := by decide +kernel

def c13 : List Nat := [1,470,349,296,314,276,346,488,361,286,29,288,280,496,472,416,2,268,282,48,124,504,124,48,282,268,2,416,472,496,280,288,29,286,361,488,346,276,314,296,349,470,1]
def e13 := Expr.mul e12 e6
theorem h13 : e13.coefficients = c13 := by
  calc _ = norm (prod c12 c6) := congrArg₂ (fun u v => norm (prod u v)) h12 h6
       _ = _ := by decide +kernel

def c14 : List Nat := [0,1,468,434,68,71,456,108,72,243,52,330,4,245,224,272,480,154,168,260,264,310,304,264,304,310,264,260,168,154,480,272,224,245,4,330,52,243,72,108,456,71,68,434,468,1]
def e14 := Expr.mul e4 e13
theorem h14 : e14.coefficients = c14 := by
  calc _ = norm (prod c4 c13) := congrArg₂ (fun u v => norm (prod u v)) h4 h13
       _ = _ := by decide +kernel

def c15 : List Nat := []
def e15 := Expr.add e11 e14
theorem h15 : e15.coefficients = c15 := by
  calc _ = norm (plus c11 c14) := congrArg₂ (fun u v => norm (plus u v)) h11 h14
       _ = _ := by decide +kernel

def c16 : List Nat := [1,492,189,420,471,400,235,432,170,392,466,280,174,464,38,176,197,108,353,228,11,192,511]
def e16 := Expr.sub e8 e7
theorem h16 : e16.coefficients = c16 := by
  calc _ = norm (minus c8 c7) := congrArg₂ (fun u v => norm (minus u v)) h8 h7
       _ = _ := by decide +kernel

def c17 : List Nat := [1,472,266,448,407,432,476,192,483,344,162,0,309,448,80,384,346,304,436,256,406,416,424,256,86,240,116,384,474,192,80,128,181,504,66,320,451,48,476,64,439,184,490,128,1]
def e17 := Expr.mul e16 e16
theorem h17 : e17.coefficients = c17 := by
  calc _ = norm (prod c16 c16) := congrArg₂ (fun u v => norm (prod u v)) h16 h16
       _ = _ := by decide +kernel

def c18 : List Nat := [0,0,1,448,480,320,496,192,160,64,120,448,352,320,464,192,32,64,284,192,96,64,240,448,32,320,328,192,480,64,336,448,416,320,70,320,416,448,336,64,480,192,328,320,32,448,240,64,96,192,284,64,32,192,464,320,352,448,120,64,160,192,496,320,480,448,1]
def e18 := Expr.mul e7 e17
theorem h18 : e18.coefficients = c18 := by
  calc _ = norm (prod c7 c17) := congrArg₂ (fun u v => norm (prod u v)) h7 h17
       _ = _ := by decide +kernel

def c19 : List Nat := [0,0,1,508,6,508,1]
def e19 := Expr.mul e4 e4
theorem h19 : e19.coefficients = c19 := by
  calc _ = norm (prod c4 c4) := congrArg₂ (fun u v => norm (prod u v)) h4 h4
       _ = _ := by decide +kernel

def c20 : List Nat := [1,472,268,360,254,424,428,408,237,352,496,416,104,288,432,480,18,336,424,48,308,48,424,336,18,480,432,288,104,416,496,352,237,408,428,424,254,360,268,472,1]
def e20 := Expr.mul e8 e8
theorem h20 : e20.coefficients = c20 := by
  calc _ = norm (prod c8 c8) := congrArg₂ (fun u v => norm (prod u v)) h8 h8
       _ = _ := by decide +kernel

def c21 : List Nat := [1,452,234,84,211,504,500,312,173,252,46,396,47,496,200,240,445,324,506,148,183,456,332,8,9,28,238,364,467,32,496,32,467,364,238,28,9,8,332,456,183,148,506,324,445,240,200,496,47,396,46,252,173,312,500,504,211,84,234,452,1]
def e21 := Expr.mul e20 e8
theorem h21 : e21.coefficients = c21 := by
  calc _ = norm (prod c20 c8) := congrArg₂ (fun u v => norm (prod u v)) h20 h8
       _ = _ := by decide +kernel

def c22 : List Nat := [0,0,1,448,480,320,496,192,160,64,120,448,352,320,464,192,32,64,284,192,96,64,240,448,32,320,328,192,480,64,336,448,416,320,70,320,416,448,336,64,480,192,328,320,32,448,240,64,96,192,284,64,32,192,464,320,352,448,120,64,160,192,496,320,480,448,1]
def e22 := Expr.mul e19 e21
theorem h22 : e22.coefficients = c22 := by
  calc _ = norm (prod c19 c21) := congrArg₂ (fun u v => norm (prod u v)) h19 h21
       _ = _ := by decide +kernel

def c23 : List Nat := []
def e23 := Expr.sub e18 e22
theorem h23 : e23.coefficients = c23 := by
  calc _ = norm (minus c18 c22) := congrArg₂ (fun u v => norm (minus u v)) h18 h22
       _ = _ := by decide +kernel

def c24 : List Nat := [0,0,1]
def e24 := Expr.mul e0 e0
theorem h24 : e24.coefficients = c24 := by
  calc _ = norm (prod c0 c0) := congrArg₂ (fun u v => norm (prod u v)) h0 h0
       _ = _ := by decide +kernel

def c25 : List Nat := [0,0,4]
def e25 := Expr.scale 4 e24
theorem h25 : e25.coefficients = c25 := by
  calc _ = norm (times 4 c24) := congrArg (fun u => norm (times 4 u)) h24
       _ = _ := by decide +kernel

def c26 : List Nat := [1,510,509]
def e26 := Expr.sub e3 e25
theorem h26 : e26.coefficients = c26 := by
  calc _ = norm (minus c3 c25) := congrArg₂ (fun u v => norm (minus u v)) h3 h25
       _ = _ := by decide +kernel

def c27 : List Nat := [0,0,1,476,138,252,283,104,36,328,105,212,182,404,59,368,248,304,443,196,342,356,169,424,420,264,475,268,170,140,1]
def e27 := Expr.mul e5 e5
theorem h27 : e27.coefficients = c27 := by
  calc _ = norm (prod c5 c5) := congrArg₂ (fun u v => norm (prod u v)) h5 h5
       _ = _ := by decide +kernel

def c28 : List Nat := [0,0,4,368,40,496,108,416,144,288,420,336,216,80,236,448,480,192,236,272,344,400,164,160,144,32,364,48,168,48,4]
def e28 := Expr.scale 4 e27
theorem h28 : e28.coefficients = c28 := by
  calc _ = norm (times 4 c27) := congrArg (fun u => norm (times 4 u)) h27
       _ = _ := by decide +kernel

def c29 : List Nat := [1,486,311,404,205,250,19,456,125,326,107,108,361,394,71,240,83,290,437,300,407,30,105,200,239,178,489,340,115,94,509]
def e29 := Expr.sub e10 e28
theorem h29 : e29.coefficients = c29 := by
  calc _ = norm (minus c10 c28) := congrArg₂ (fun u v => norm (minus u v)) h10 h28
       _ = _ := by decide +kernel

def c30 : List Nat := [1,432,84,96,402,304,132,256,7,96,8,448,492,480,264,256,307,176,116,96,362,432,260,256,501,128,480,256,272,128,224,0,410,352,168,192,452,96,136,0,438,64,176,128,8,320,432,0,182,224,136,448,324,224,424,0,410,128,224,256,272,128,480,0,501,240,388,224,170,112,116,256,179,96,136,448,492,480,136,256,135,112,132,480,338,368,468,256,1]
def e30 := Expr.mul e17 e17
theorem h30 : e30.coefficients = c30 := by
  calc _ = norm (prod c17 c17) := congrArg₂ (fun u v => norm (prod u v)) h17 h17
       _ = _ := by decide +kernel

def c31 : List Nat := [1,352,424,64,180,32,216,128,498,32,56,64,292,96,328,0,327,192,336,128,136,64,432,256,492,320,176,128,8,448,80,0,499,352,296,64,20,32,344,128,138,288,120,64,228,352,264,0,245,256,192,0,480,256,320,0,272,256,320,0,224,256,192,0,154,192,80,128,104,64,176,256,388,64,112,128,200,192,144,0,310,128,224,256,432,384,288,0,8,384,288,256,432,128,224,0,310,448,144,128,456,320,112,256,388,320,176,128,360,448,80,0,154,256,192,0,224,256,320,0,272,256,320,0,480,256,192,0,245,480,264,320,356,416,376,128,138,416,88,320,404,224,296,0,499,192,80,128,264,64,176,256,492,320,432,128,392,448,336,0,327,224,328,320,420,160,312,128,498,416,472,320,52,224,424,0,1]
def e31 := Expr.mul e30 e30
theorem h31 : e31.coefficients = c31 := by
  calc _ = norm (prod c30 c30) := congrArg₂ (fun u v => norm (prod u v)) h30 h30
       _ = _ := by decide +kernel

def c32 : List Nat := [1,312,434,384,219,464,212,384,209,104,94,0,467,480,312,384,471,296,262,0,349,272,420,256,319,312,266,128,205,384,480,0,494,144,156,256,90,224,120,256,366,48,324,0,330,448,368,256,186,240,356,0,510,480,56,0,266,336,252,256,446,384,96,0,267,488,326,128,297,368,252,128,283,504,362,0,305,32,328,128,453,248,242,0,23,432,12,256,477,40,318,384,7,256,448,0,116,96,232,0,188,320,208,0,244,32,88,0,476,128,32,0,220,416,472,0,116,320,208,0,316,480,104,0,116,256,448,0,7,392,30,128,381,432,140,128,247,472,82,0,5,32,328,128,241,152,394,0,187,368,124,256,265,8,486,384,11,384,96,0,190,16,188,256,330,480,312,256,190,176,36,0,58,448,368,256,458,112,132,0,174,224,376,0,26,464,220,256,238,384,480,0,461,88,170,384,31,272,292,384,509,200,38,0,407,480,312,384,19,72,190,0,177,464,340,256,379,408,402,128,1]
def e32 := Expr.mul e31 e17
theorem h32 : e32.coefficients = c32 := by
  calc _ = norm (prod c31 c17) := congrArg₂ (fun u v => norm (prod u v)) h31 h17
       _ = _ := by decide +kernel

def c33 : List Nat := [0,0,0,0,1,464,108,416,222,16,76,0,173,192,48,256,168,448,240,384,210,480,168,320,308,352,40,384,338,192,368,0,40,448,176,128,301,208,332,32,286,272,492,128,1]
def e33 := Expr.mul e7 e7
theorem h33 : e33.coefficients = c33 := by
  calc _ = norm (prod c7 c7) := congrArg₂ (fun u v => norm (prod u v)) h7 h7
       _ = _ := by decide +kernel

def c34 : List Nat := [0,0,0,0,4,320,432,128,376,64,304,0,180,256,192,0,160,256,448,0,328,384,160,256,208,384,160,0,328,256,448,0,160,256,192,0,180,320,304,128,120,64,432,0,4]
def e34 := Expr.scale 4 e33
theorem h34 : e34.coefficients = c34 := by
  calc _ = norm (times 4 c33) := congrArg (fun u => norm (times 4 u)) h33
       _ = _ := by decide +kernel

def c35 : List Nat := [1,472,266,448,403,112,44,64,107,280,370,0,129,192,400,384,186,48,500,256,78,32,264,0,390,368,468,384,146,448,144,128,21,248,386,320,271,240,172,448,319,120,58,128,509]
def e35 := Expr.sub e17 e34
theorem h35 : e35.coefficients = c35 := by
  calc _ = norm (minus c17 c34) := congrArg₂ (fun u v => norm (minus u v)) h17 h34
       _ = _ := by decide +kernel

def c36 : List Nat := [1,272,508,416,354,432,452,0,221,0,448,256,64,0,448,256,80,256,384,256,352,256,0,256,464,0,192,256,448,0,192,256,152,384,352,0,368,128,32,256,248,0,448,256,320,0,448,256,432,256,0,256,288,256,384,256,432,0,192,256,192,0,192,256,188,448,208,128,56,320,432,256,12,0,192,256,320,0,192,256,464,256,128,256,352,256,256,256,80,0,448,256,192,0,448,256,232,128,288,0,272,384,96,256,264,0,192,256,64,0,192,256,432,256,256,256,32,256,128,256,176,0,448,256,448,0,448,256,358,96,296,192,76,32,216,256,462,0,320,256,192,0,320,256,112,256,128,256,288,256,0,256,240,0,64,256,320,0,64,256,424,128,160,0,16,384,480,256,328,0,320,256,448,0,320,256,144,256,0,256,96,256,128,256,144,0,64,256,64,0,64,256,508,448,336,128,312,320,48,256,460,0,64,256,448,0,64,256,368,256,384,256,32,256,256,256,240,0,320,256,64,0,320,256,88,384,224,0,112,128,416,256,56,0,64,256,192,0,64,256,16,256,256,256,96,256,384,256,272,0,320,256,320,0,320,256,97,272,188,160,482,432,388,256,509]
def e36 := Expr.mul e32 e35
theorem h36 : e36.coefficients = c36 := by
  calc _ = norm (prod c32 c35) := congrArg₂ (fun u v => norm (prod u v)) h32 h35
       _ = _ := by decide +kernel

def c37 : List Nat := [1,432,88,272,12,432,232,400,254,16,296,304,172,400,24,304,237,192,352,64,496,192,416,64,104,320,288,448,432,320,480,448,18,160,80,480,424,160,304,224,308,224,304,160,424,480,80,160,18,448,480,320,432,448,288,320,104,64,416,192,496,64,352,192,237,304,24,400,172,304,296,16,254,400,232,432,12,272,88,432,1]
def e37 := Expr.mul e20 e20
theorem h37 : e37.coefficients = c37 := by
  calc _ = norm (prod c20 c20) := congrArg₂ (fun u v => norm (prod u v)) h20 h20
       _ = _ := by decide +kernel

def c38 : List Nat := [1,272,0,464,128,144,384,80,480,272,128,464,256,144,256,80,496,16,256,208,384,400,128,336,160,16,384,208,0,400,0,336,120,400,0,80,128,272,384,208,352,400,128,80,256,272,256,208,464,144,256,336,384,16,128,464,32,144,384,336,0,16,0,464,284,80,0,16,128,464,384,144,96,80,128,16,256,464,256,144,240,336,256,272,384,208,128,400,32,336,384,272,0,208,0,400,328,464,0,400,128,336,384,16,480,464,128,400,256,336,256,16,336,208,256,144,384,80,128,272,416,208,384,144,0,80,0,272,70,304,0,368,384,432,128,240,416,304,384,368,256,432,256,240,336,48,256,112,128,176,384,496,480,48,128,112,0,176,0,496,328,176,0,240,384,304,128,112,32,176,384,240,256,304,256,112,240,432,256,496,128,48,384,368,96,432,128,496,0,48,0,368,284,368,0,176,384,496,128,48,32,368,384,176,256,496,256,48,464,112,256,432,128,240,384,304,352,112,128,432,0,240,0,304,120,496,0,304,384,112,128,176,160,496,384,304,256,112,256,176,496,240,256,48,128,368,384,432,480,240,128,48,0,368,0,432,1]
def e38 := Expr.mul e37 e31
theorem h38 : e38.coefficients = c38 := by
  calc _ = norm (prod c37 c31) := congrArg₂ (fun u v => norm (prod u v)) h37 h31
       _ = _ := by decide +kernel

def c39 : List Nat := [1,352,432,288,88,224,272,160,12,480,432,160,232,352,400,32,254,288,16,96,296,416,304,224,172,416,400,480,24,32,304,96,237,384,192,128,352,384,64,128,496,384,192,128,416,384,64,128,104,128,320,384,288,128,448,384,432,128,320,384,480,128,448,384,18,320,160,448,80,64,480,192,424,64,160,192,304,320,224,448,308,448,224,320,304,192,160,64,424,192,480,64,80,448,160,320,18,384,448,128,480,384,320,128,432,384,448,128,288,384,320,128,104,128,64,384,416,128,192,384,496,128,64,384,352,128,192,384,237,96,304,32,24,480,400,416,172,224,304,416,296,96,16,288,254,32,400,352,232,160,432,480,12,160,272,224,88,288,432,352,1]
def e39 := Expr.mul e37 e37
theorem h39 : e39.coefficients = c39 := by
  calc _ = norm (prod c37 c37) := congrArg₂ (fun u v => norm (prod u v)) h37 h37
       _ = _ := by decide +kernel

def c40 : List Nat := [1,312,444,392,406,264,124,440,329,320,288,192,176,448,160,64,284,480,240,288,312,32,368,224,396,448,96,64,336,320,480,192,442,496,440,400,300,400,184,496,26,448,352,64,400,320,480,192,412,352,432,416,88,160,304,96,108,320,288,192,112,448,416,64,471,456,68,376,266,248,4,72,319,128,320,384,480,384,64,128,248,448,480,64,112,64,224,448,88,384,448,128,32,128,192,384,460,288,272,480,104,480,272,288,460,384,192,128,32,128,448,384,88,448,224,64,112,64,480,448,248,128,64,384,480,384,320,128,319,72,4,248,266,376,68,456,471,64,416,448,112,192,288,320,108,96,304,160,88,416,432,352,412,192,480,320,400,64,352,448,26,496,184,400,300,400,440,496,442,192,480,320,336,64,96,448,396,224,368,32,312,288,240,480,284,64,160,448,176,192,288,320,329,440,124,264,406,392,444,312,1]
def e40 := Expr.mul e39 e20
theorem h40 : e40.coefficients = c40 := by
  calc _ = norm (prod c39 c20) := congrArg₂ (fun u v => norm (prod u v)) h39 h20
       _ = _ := by decide +kernel

def c41 : List Nat := [1,272,6,24,321,384,184,96,190,288,444,48,86,256,24,224,247,432,242,392,383,256,400,320,460,64,56,96,220,0,16,320,453,208,270,184,117,128,456,416,26,96,468,16,322,256,40,32,363,112,26,168,355,0,288,128,120,128,432,448,408,0,288,128,109,208,110,184,397,384,440,96,334,32,28,432,358,256,408,224,27,496,74,232,419,256,240,192,52,448,328,416,164,0,368,192,305,144,310,88,385,128,392,160,122,96,84,16,226,256,104,288,111,176,498,8,167,0,448,256,144,256,416,128,80,0,448,256,115,48,242,456,115,128,488,32,266,96,84,272,402,256,8,416,21,16,54,24,493,256,112,192,372,448,328,416,100,0,496,192,159,368,330,168,239,384,24,480,478,32,28,176,22,256,312,352,145,80,366,120,441,0,288,128,376,128,432,448,152,0,288,128,479,496,282,360,383,128,424,288,234,96,468,272,178,256,72,160,281,80,14,376,305,256,272,320,12,64,56,96,412,0,144,320,427,304,498,72,91,384,152,480,398,288,444,304,454,256,56,352,341,144,262,216,509]
def e41 := Expr.mul e40 e35
theorem h41 : e41.coefficients = c41 := by
  calc _ = norm (prod c40 c35) := congrArg₂ (fun u v => norm (prod u v)) h40 h35
       _ = _ := by decide +kernel

def c42 : List Nat := [0,0,1,268,460,92,198,4,484,404,207,264,232,360,60,248,280,344,93,436,148,228,322,28,348,140,427,336,144,272,376,48,496,496,1,252,380,396,110,404,180,100,191,280,56,56,148,360,328,136,285,484,132,340,266,108,236,284,155,288,416,160,304,480,352,352,197,412,220,172,110,180,148,260,427,456,424,296,28,312,344,152,401,356,324,468,26,172,364,348,119,176,368,240,264,464,16,16,373,140,140,220,86,68,100,468,171,152,184,440,404,232,456,8,321,276,436,452,482,124,380,364,439,448,192,192,160,64,320,320,323,356,164,84,178,460,108,380,109,472,120,504,212,40,392,72,343,92,508,236,166,276,468,356,257,432,112,496,8,208,272,272,419,436,52,100,234,508,92,364,477,264,360,360,348,120,280,216,119,108,332,444,446,132,260,404,497,288,416,160,304,480,352,352,311,244,436,420,154,124,28,236,473,344,248,376,212,424,8,456,251,396,300,348,382,292,100,436,157,80,400,16,120,304,240,240,423,452,196,52,466,300,396,348,505,328,424,168,124,312,472,152,235,412,380,44,470,404,404,228,509]
def e42 := Expr.mul e19 e41
theorem h42 : e42.coefficients = c42 := by
  calc _ = norm (prod c19 c41) := congrArg₂ (fun u v => norm (prod u v)) h19 h41
       _ = _ := by decide +kernel

def c43 : List Nat := [0,0,16,192,192,448,96,64,64,320,240,128,128,128,448,384,384,384,464,320,320,64,32,448,448,192,176,256,256,256,384,256,256,256,16,448,448,192,224,320,320,64,496,384,384,384,320,128,128,128,464,64,64,320,160,192,192,448,432,0,0,0,256,0,0,0,80,448,448,192,224,320,320,64,176,128,128,128,448,384,384,384,272,64,64,320,416,192,192,448,368,256,256,256,128,256,256,256,336,192,192,448,352,64,64,320,176,384,384,384,320,128,128,128,16,320,320,64,32,448,448,192,368,0,0,0,0,0,0,0,48,64,64,320,288,192,192,448,208,384,384,384,320,128,128,128,368,448,448,192,96,320,320,64,16,256,256,256,128,256,256,256,48,320,320,64,160,448,448,192,464,128,128,128,448,384,384,384,368,192,192,448,480,64,64,320,272,0,0,0,256,0,0,0,368,320,320,64,416,448,448,192,400,384,384,384,320,128,128,128,432,192,192,448,480,64,64,320,464,256,256,256,384,256,256,256,112,64,64,320,288,192,192,448,400,128,128,128,448,384,384,384,176,448,448,192,352,320,320,64,464]
def e43 := Expr.scale 16 e42
theorem h43 : e43.coefficients = c43 := by
  calc _ = norm (times 16 c42) := congrArg (fun u => norm (times 16 u)) h42
       _ = _ := by decide +kernel

def c44 : List Nat := [1,272,16,144,320,80,480,144,32,80,368,80,384,272,192,464,368,400,208,16,192,464,160,272,96,208,48,464,256,144,384,80,376,144,16,16,64,464,96,16,160,464,112,464,128,144,64,336,80,272,208,400,448,336,288,144,224,80,304,336,0,16,256,464,284,80,80,464,64,144,96,464,416,144,304,144,384,80,192,16,112,208,16,336,448,16,32,80,224,272,240,16,256,464,128,144,72,208,336,80,320,272,224,80,32,272,304,272,128,208,64,144,464,336,272,464,192,144,160,208,352,400,240,144,0,80,0,272,70,304,48,432,448,240,416,432,96,240,80,240,128,304,64,368,464,176,112,48,64,368,480,304,288,112,144,368,256,432,128,240,72,432,48,48,192,368,288,48,480,368,336,368,384,432,192,496,112,304,112,176,320,496,352,432,160,240,400,496,0,48,256,368,284,368,368,496,192,48,32,496,480,48,272,48,128,368,64,176,80,240,176,112,320,176,352,368,416,432,80,176,256,496,384,48,376,240,112,368,448,432,416,368,352,432,272,432,384,240,192,48,368,112,432,496,64,48,224,240,288,304,80,48,0,368,0,432,1]
def e44 := Expr.add e38 e43
theorem h44 : e44.coefficients = c44 := by
  calc _ = norm (plus c38 c43) := congrArg₂ (fun u v => norm (plus u v)) h38 h43
       _ = _ := by decide +kernel

def c45 : List Nat := [1,482,431,148,293,134,387,328,109,338,307,108,401,38,359,496,371,470,61,44,191,258,217,72,223,246,289,340,459,82,509]
def e45 := Expr.mul e26 e12
theorem h45 : e45.coefficients = c45 := by
  calc _ = norm (prod c26 c12) := congrArg₂ (fun u v => norm (prod u v)) h26 h12
       _ = _ := by decide +kernel

def c46 : List Nat := [0,4,392,256,424,116,144,128,16,500,312,0,472,356,224,256,224,332,376,256,216,284,400,128,16,444,200,0,168,12]
def e46 := Expr.sub e29 e45
theorem h46 : e46.coefficients = c46 := by
  calc _ = norm (minus c29 c45) := congrArg₂ (fun u v => norm (minus u v)) h29 h45
       _ = _ := by decide +kernel

def c47 : List Nat := [0,4,456,368,8,380,0,320,192,80,32,128,480,368,384,64,320,504,112,480,432,200,256,448,320,144,160,256,480,176,384,192,192,324,328,176,200,380,0,0,0,128,256,0,256,384,0,0,0,320,128,256,128,192,0,0,0,128,256,0,256,384,0,0,0,208,160,192,416,304,0,256,256,448,384,0,128,320,0,256,256,288,64,128,320,480,0,256,256,192,384,0,128,64,0,256,256,144,32,192,32,112,0,0,0,384,256,0,256,128,0,0,0,192,384,256,384,320,0,0,0,384,256,0,256,128,0,0,0,184,496,32,368,72,0,384,128,224,192,256,320,416,256,384,384,464,160,320,32,176,0,128,384,96,448,0,320,288,256,128,128,248,112,160,368,392,0,0,0,384,256,0,256,128,0,0,0,192,384,256,384,320,0,0,0,384,256,0,256,128,0,0,0,272,288,448,32,240,0,256,256,448,384,0,128,320,0,256,256,288,64,128,320,480,0,256,256,192,384,0,128,64,0,256,256,80,416,448,416,176,0,0,0,128,256,0,256,384,0,0,0,320,128,256,128,192,0,0,0,128,256,0,256,384,0,0,0,356,136,496,200,28,0,320,192,336,32,128,480,112,384,64,320,504,112,480,432,200,256,448,320,400,160,256,480,432,384,192,192,228,136,48,8,476]
def e47 := Expr.mul e46 e36
theorem h47 : e47.coefficients = c47 := by
  calc _ = norm (prod c46 c36) := congrArg₂ (fun u v => norm (prod u v)) h46 h36
       _ = _ := by decide +kernel

def c48 : List Nat := [1,246,423,244,29,202,67,232,493,342,203,364,393,410,455,304,67,306,85,460,503,46,73,488,47,194,473,340,451,46,77,256,392,432,440,160,104,80,152,64,360,432,88,96,72,464,56,128,248,464,200,224,280,304,232,320,344,336,488,32,120,48,8,256,460,264,20,368,28,504,100,480,348,136,324,272,428,184,20,320,324,24,220,272,308,104,460,224,340,472,12,112,452,360,252,256,88,400,360,224,504,112,264,192,504,400,328,32,408,240,488,384,232,368,88,160,328,400,184,448,264,496,184,96,104,144,280,256,118,100,250,376,350,28,226,496,190,420,18,200,166,252,58,288,322,76,462,136,186,500,198,240,10,428,166,56,194,244,158,256,248,336,456,352,24,176,232,448,280,336,296,416,56,304,328,384,8,48,56,288,488,208,24,192,424,176,280,480,136,464,248,256,428,72,308,240,124,184,4,224,188,456,228,400,396,376,52,320,164,88,124,144,276,40,492,480,308,24,300,240,36,296,156,256,168,112,408,288,264,400,504,320,264,112,440,480,360,272,280,128,152,400,40,352,56,368,456,64,120,272,456,416,280,112,360,256,145,86,407,308,109,362,499,104,445,438,123,300,281,58,311,304,19,274,261,12,135,78,441,104,191,162,201,276,275,334,509]
def e48 := Expr.mul e29 e44
theorem h48 : e48.coefficients = c48 := by
  calc _ = norm (prod c29 c44) := congrArg₂ (fun u v => norm (prod u v)) h29 h44
       _ = _ := by decide +kernel

def c49 : List Nat := [1,244,440,196,320,436,88,4,340,196,88,468,80,68,504,212,142,284,296,396,352,220,8,204,388,172,456,348,400,172,168,476,161,416,448,32,0,416,192,32,288,32,192,160,128,32,448,160,336,96,64,480,256,96,320,480,32,224,320,96,128,224,64,96,436,112,160,48,256,368,32,304,112,48,32,240,448,48,416,240,136,464,224,272,128,208,352,16,48,144,96,208,192,144,224,208,356,480,320,352,0,480,64,352,352,352,64,224,384,352,320,224,48,288,192,416,256,288,448,416,352,160,448,288,384,160,192,288,302,120,208,88,384,248,144,472,56,88,144,440,224,344,80,440,84,104,368,8,64,232,176,392,472,200,304,488,96,200,112,232,286,96,64,480,0,96,320,480,224,480,320,352,384,480,64,352,304,416,448,32,256,416,192,32,480,288,192,416,384,288,448,416,196,496,416,432,256,240,288,176,240,432,288,112,448,432,160,112,392,336,480,144,128,80,96,400,432,16,352,80,192,16,480,80,212,32,192,160,0,32,448,160,160,160,448,288,128,160,192,288,80,224,320,96,256,224,64,96,160,352,64,224,128,352,320,224,89,52,312,260,320,244,472,68,276,260,472,276,336,132,376,20,14,348,168,204,352,284,392,12,196,492,328,412,144,492,40,28,9]
def e49 := Expr.mul e26 e48
theorem h49 : e49.coefficients = c49 := by
  calc _ = norm (prod c26 c48) := congrArg₂ (fun u v => norm (prod u v)) h26 h48
       _ = _ := by decide +kernel

def c50 : List Nat := [0,0,1,240,494,408,177,352,432,160,452,480,392,448,340,352,464,288,78,64,180,48,62,288,464,480,116,32,264,256,420,32,432,96,1,80,62,56,33,256,384,256,160,256,320,0,288,256,128,256,336,0,480,128,208,256,128,256,416,256,64,0,288,256,384,256,180,448,472,480,500,128,64,384,432,128,352,256,112,128,448,384,392,256,176,320,200,384,448,128,368,384,96,0,432,384,64,128,484,64,440,224,484,256,128,256,480,256,448,0,352,256,384,256,48,0,288,384,176,256,384,256,480,256,192,0,96,256,128,256,46,32,68,80,78,64,288,448,472,320,432,128,56,64,480,192,212,384,312,288,372,192,480,320,120,192,432,0,152,192,288,64,350,96,68,400,414,256,128,256,352,256,192,0,224,256,384,256,304,0,288,384,432,256,384,256,96,256,448,0,224,256,128,256,452,192,440,352,260,128,64,384,48,128,96,256,240,128,448,384,136,256,176,320,456,384,448,128,240,384,352,0,304,384,64,128,340,320,472,352,84,256,384,256,32,256,64,0,160,256,128,256,80,0,480,128,464,256,128,256,32,256,320,0,416,256,384,256,345,112,62,216,9,352,176,160,132,480,264,448,276,352,208,288,462,64,180,48,190,288,208,480,180,32,392,256,228,32,176,96,361,464,494,504,9]
def e50 := Expr.mul e19 e49
theorem h50 : e50.coefficients = c50 := by
  calc _ = norm (prod c19 c49) := congrArg₂ (fun u v => norm (prod u v)) h19 h49
       _ = _ := by decide +kernel

def c51 : List Nat := [2,456,230,40,498,384,406,272,234,152,414,216,250,432,430,224,454,248,498,344,86,288,322,272,462,424,266,168,62,176,506]
def e51 := Expr.add e29 e45
theorem h51 : e51.coefficients = c51 := by
  calc _ = norm (plus c29 c45) := congrArg₂ (fun u v => norm (plus u v)) h29 h45
       _ = _ := by decide +kernel

def c52 : List Nat := [2,488,350,168,158,432,482,64,392,96,56,96,344,384,232,448,92,240,36,368,196,224,380,448,104,96,472,96,312,256,392,64,194,424,94,104,510,112,66,0,320,256,192,256,448,0,64,0,160,128,352,128,96,256,416,0,320,256,192,256,448,0,64,0,360,288,24,32,24,448,488,256,352,128,416,128,288,0,480,256,16,64,496,64,368,128,400,256,224,128,32,128,160,0,96,256,200,416,440,160,312,448,456,0,448,256,64,256,320,0,192,0,96,384,416,384,160,256,352,0,448,256,64,256,320,0,192,0,92,432,228,48,356,416,412,384,432,64,208,64,400,256,496,128,40,416,216,160,152,320,232,128,496,64,400,64,464,0,176,384,316,432,132,48,68,288,316,0,192,256,320,256,64,0,448,0,96,384,416,384,160,256,352,0,192,256,320,256,64,0,448,0,392,416,504,160,504,192,8,256,96,128,160,128,32,0,224,256,16,64,496,64,368,128,400,256,480,128,288,128,416,0,352,256,424,288,216,32,88,192,168,0,64,256,448,256,192,0,320,0,160,128,352,128,96,256,416,0,64,256,448,256,192,0,320,0,178,424,430,104,494,48,146,64,264,96,184,96,472,384,104,448,348,240,292,368,452,224,124,448,232,96,344,96,184,256,8,64,402,488,142,168,46,496,18]
def e52 := Expr.mul e51 e36
theorem h52 : e52.coefficients = c52 := by
  calc _ = norm (prod c51 c36) := congrArg₂ (fun u v => norm (prod u v)) h51 h36
       _ = _ := by decide +kernel

def c53 : List Nat := [0,0,16,64,448,320,352,192,192,448,144,0,0,0,256,0,0,0,320,256,256,256,128,256,256,256,64,0,0,0,256,0,0,0,480,384,128,384,64,128,128,128,480,0,0,0,256,0,0,0,64,256,256,256,128,256,256,256,320,0,0,0,256,0,0,0,272,64,448,320,96,192,192,448,144,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,256,0,0,0,0,0,0,0,256,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,320,256,256,256,384,256,256,256,320,0,0,0,0,0,0,0,256,0,0,0,0,0,0,0,256,0,0,0,0,0,0,0,128,0,0,0,256,0,0,0,128,0,0,0,0,0,0,0,256,0,0,0,0,0,0,0,256,0,0,0,0,0,0,0,64,256,256,256,384,256,256,256,64,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,256,0,0,0,0,0,0,0,256,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,224,384,128,384,320,128,128,128,480,0,0,0,0,0,0,0,384,0,0,0,256,0,0,0,384,0,0,0,0,0,0,0,320,256,256,256,384,256,256,256,320,0,0,0,0,0,0,0,384,0,0,0,256,0,0,0,384,0,0,0,0,0,0,0,480,384,128,384,320,128,128,128,224,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,256,0,0,0,0,0,0,0,256,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,64,256,256,256,384,256,256,256,64,0,0,0,0,0,0,0,256,0,0,0,0,0,0,0,256,0,0,0,0,0,0,0,128,0,0,0,256,0,0,0,128,0,0,0,0,0,0,0,256,0,0,0,0,0,0,0,256,0,0,0,0,0,0,0,320,256,256,256,384,256,256,256,320,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,256,0,0,0,0,0,0,0,256,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,400,64,448,320,96,192,192,448,16,0,0,0,256,0,0,0,320,256,256,256,128,256,256,256,64,0,0,0,256,0,0,0,480,384,128,384,64,128,128,128,480,0,0,0,256,0,0,0,64,256,256,256,128,256,256,256,320,0,0,0,256,0,0,0,400,64,448,320,352,192,192,448,272]
def e53 := Expr.mul e47 e47
theorem h53 : e53.coefficients = c53 := by
  calc _ = norm (prod c47 c47) := congrArg₂ (fun u v => norm (prod u v)) h47 h47
       _ = _ := by decide +kernel

def c54 : List Nat := [0,0,2,456,186,424,164,504,484,440,394,288,402,320,352,192,96,192,360,352,72,224,112,416,112,160,488,320,136,448,416,64,160,64,252,176,12,240,152,464,280,80,460,256,444,192,416,320,160,320,136,96,488,480,368,160,368,416,328,448,104,64,352,448,96,448,34,8,474,488,4,440,68,376,202,480,338,0,256,0,256,0,64,256,320,256,384,256,384,256,64,0,320,0,256,0,256,0,416,128,288,128,64,384,64,384,288,0,416,0,256,0,256,0,64,256,320,256,384,256,384,256,64,0,320,0,256,0,256,0,104,160,456,32,80,96,336,352,264,128,168,256,128,256,128,256,480,128,96,128,320,384,320,384,480,256,352,256,384,256,384,256,400,320,336,64,160,192,160,192,80,0,144,256,384,256,384,256,96,128,224,128,320,384,320,384,352,256,224,256,128,256,128,256,328,288,296,160,144,480,400,224,488,384,264,0,256,0,256,0,192,256,448,256,128,256,128,256,192,0,448,0,256,0,256,0,352,384,480,384,448,128,448,128,480,0,352,0,256,0,256,0,192,256,448,256,128,256,128,256,192,0,448,0,256,0,256,0,348,496,108,48,120,144,504,272,204,448,60,384,64,128,64,128,240,64,48,320,416,448,416,448,496,384,432,128,448,384,448,384,488,32,72,416,400,224,144,480,200,0,104,128,448,384,448,384,176,64,240,320,416,448,416,448,304,128,496,384,64,128,64,128,380,240,268,304,120,400,504,16,44,64,28,0,256,0,256,0,448,256,192,256,128,256,128,256,448,0,192,0,256,0,256,0,352,384,480,384,448,128,448,128,480,0,352,0,256,0,256,0,448,256,192,256,128,256,128,256,448,0,192,0,256,0,256,0,136,288,360,160,144,480,400,224,424,128,456,256,128,256,128,256,224,128,352,128,320,384,320,384,224,256,96,256,384,256,384,256,400,320,336,64,160,192,160,192,80,0,144,256,384,256,384,256,352,128,480,128,320,384,320,384,96,256,480,256,128,256,128,256,40,160,136,32,80,96,336,352,72,384,232,0,256,0,256,0,320,256,64,256,384,256,384,256,320,0,64,0,256,0,256,0,416,128,288,128,64,384,64,384,288,0,416,0,256,0,256,0,320,256,64,256,384,256,384,256,320,0,64,0,256,0,256,0,434,136,426,360,4,312,324,248,250,32,450,320,352,192,96,192,232,352,456,224,368,416,368,160,360,320,8,448,416,64,160,64,508,176,268,240,152,464,280,80,204,256,188,192,416,320,160,320,264,96,104,480,112,160,112,416,456,448,232,64,352,448,96,448,242,328,362,40,164,120,228,56,218,224,162]
def e54 := Expr.mul e50 e52
theorem h54 : e54.coefficients = c54 := by
  calc _ = norm (prod c50 c52) := congrArg₂ (fun u v => norm (prod u v)) h50 h52
       _ = _ := by decide +kernel

def c55 : List Nat := [0,0,16,64,464,320,288,448,288,448,80,256,144,0,256,0,256,0,320,256,64,256,384,256,384,256,320,0,64,0,256,0,256,0,480,384,96,384,192,128,192,128,96,0,480,0,256,0,256,0,64,256,320,256,384,256,384,256,64,0,320,0,256,0,256,0,272,64,208,320,32,448,32,448,80,256,144,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,256,0,256,0,0,0,0,0,256,0,256,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,320,256,64,256,128,256,128,256,64,0,320,0,0,0,0,0,256,0,256,0,0,0,0,0,256,0,256,0,0,0,0,0,128,0,128,0,256,0,256,0,128,0,128,0,0,0,0,0,256,0,256,0,0,0,0,0,256,0,256,0,0,0,0,0,64,256,320,256,128,256,128,256,320,0,64,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,256,0,256,0,0,0,0,0,256,0,256,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,224,384,352,384,448,128,448,128,96,0,480,0,0,0,0,0,384,0,384,0,256,0,256,0,384,0,384,0,0,0,0,0,320,256,64,256,128,256,128,256,64,0,320,0,0,0,0,0,384,0,384,0,256,0,256,0,384,0,384,0,0,0,0,0,480,384,96,384,448,128,448,128,352,0,224,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,256,0,256,0,0,0,0,0,256,0,256,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,64,256,320,256,128,256,128,256,320,0,64,0,0,0,0,0,256,0,256,0,0,0,0,0,256,0,256,0,0,0,0,0,128,0,128,0,256,0,256,0,128,0,128,0,0,0,0,0,256,0,256,0,0,0,0,0,256,0,256,0,0,0,0,0,320,256,64,256,128,256,128,256,64,0,320,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,256,0,256,0,0,0,0,0,256,0,256,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,400,64,336,320,32,448,32,448,464,256,16,0,256,0,256,0,320,256,64,256,384,256,384,256,320,0,64,0,256,0,256,0,480,384,96,384,192,128,192,128,96,0,480,0,256,0,256,0,64,256,320,256,384,256,384,256,64,0,320,0,256,0,256,0,400,64,336,320,288,448,288,448,208,256,272]
def e55 := Expr.scale 8 e54
theorem h55 : e55.coefficients = c55 := by
  calc _ = norm (times 8 c54) := congrArg (fun u => norm (times 8 u)) h54
       _ = _ := by decide +kernel

def c56 : List Nat := [0,0,0,0,496,0,64,256,416,0,64,256,368,0,0,0,256,0,0,0,192,0,256,0,384,0,256,0,448,0,0,0,256,0,0,0,32,0,384,0,448,0,384,0,32,0,0,0,256,0,0,0,448,0,256,0,384,0,256,0,192,0,0,0,256,0,0,0,240,0,64,256,160,0,64,256,368,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,256,0,0,0,0,0,0,0,256,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,192,0,256,0,128,0,256,0,192,0,0,0,0,0,0,0,256,0,0,0,0,0,0,0,256,0,0,0,0,0,0,0,384,0,0,0,256,0,0,0,384,0,0,0,0,0,0,0,256,0,0,0,0,0,0,0,256,0,0,0,0,0,0,0,448,0,256,0,128,0,256,0,448,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,256,0,0,0,0,0,0,0,256,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,288,0,384,0,192,0,384,0,32,0,0,0,0,0,0,0,128,0,0,0,256,0,0,0,128,0,0,0,0,0,0,0,192,0,256,0,128,0,256,0,192,0,0,0,0,0,0,0,128,0,0,0,256,0,0,0,128,0,0,0,0,0,0,0,32,0,384,0,192,0,384,0,288,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,256,0,0,0,0,0,0,0,256,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,448,0,256,0,128,0,256,0,448,0,0,0,0,0,0,0,256,0,0,0,0,0,0,0,256,0,0,0,0,0,0,0,384,0,0,0,256,0,0,0,384,0,0,0,0,0,0,0,256,0,0,0,0,0,0,0,256,0,0,0,0,0,0,0,192,0,256,0,128,0,256,0,192,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,256,0,0,0,0,0,0,0,256,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,112,0,64,256,160,0,64,256,496,0,0,0,256,0,0,0,192,0,256,0,384,0,256,0,448,0,0,0,256,0,0,0,32,0,384,0,448,0,384,0,32,0,0,0,256,0,0,0,448,0,256,0,384,0,256,0,192,0,0,0,256,0,0,0,112,0,64,256,416,0,64,256,240]
def e56 := Expr.sub e53 e55
theorem h56 : e56.coefficients = c56 := by
  calc _ = norm (minus c53 c55) := congrArg₂ (fun u v => norm (minus u v)) h53 h55
       _ = _ := by decide +kernel

def c57 : List Nat := [0,0,0,0,1,480,220,368,422,320,188,496,297,128,224,256,400,384,352,256,148,0,464,192,488,128,464,192,228,128,416,0,240,384,32,0,158,192,424,32,260,256,104,288,382,384,288,256,496,128,160,256,356,256,336,448,360,384,80,448,404,384,96,0,144,128,480,0,497,352,316,368,310,448,156,496,169,0,256,0,128,0,256,0,288,0,128,0,64,0,128,0,416,0,256,0,384,0,256,0,464,0,448,256,352,0,448,256,464,0,256,0,384,0,256,0,288,0,128,0,320,0,128,0,160,0,256,0,128,0,256,0,52,384,432,192,312,256,304,192,212,0,128,0,192,0,128,0,368,0,448,256,480,0,448,256,304,0,384,0,320,0,384,0,328,256,96,384,368,0,352,384,200,0,384,0,320,0,384,0,176,0,448,256,224,0,448,256,240,0,128,0,192,0,128,0,292,384,112,448,152,256,496,448,388,0,256,0,384,0,256,0,352,0,384,0,192,0,384,0,224,0,256,0,128,0,256,0,432,0,64,256,416,0,64,256,432,0,256,0,128,0,256,0,96,0,384,0,448,0,384,0,224,0,256,0,384,0,256,0,174,64,136,32,340,384,200,288,350,256,320,0,96,256,64,0,440,0,480,128,496,256,480,128,152,256,448,0,160,256,192,0,436,128,496,192,280,0,112,192,500,256,192,0,160,256,448,0,280,0,224,128,496,256,224,128,312,256,64,0,96,256,320,0,510,320,264,288,340,128,72,32,270,0,256,0,384,0,256,0,224,0,384,0,448,0,384,0,96,0,256,0,128,0,256,0,176,0,64,256,416,0,64,256,176,0,256,0,128,0,256,0,224,0,384,0,192,0,384,0,352,0,256,0,384,0,256,0,68,384,368,448,152,256,240,448,100,0,128,0,192,0,128,0,496,0,448,256,224,0,448,256,432,0,384,0,320,0,384,0,72,256,96,384,368,0,352,384,456,0,384,0,320,0,384,0,48,0,448,256,480,0,448,256,112,0,128,0,192,0,128,0,148,384,176,192,312,256,48,192,116,0,256,0,128,0,256,0,160,0,128,0,320,0,128,0,288,0,256,0,384,0,256,0,208,0,448,256,352,0,448,256,208,0,256,0,384,0,256,0,416,0,128,0,64,0,128,0,288,0,256,0,128,0,256,0,217,224,380,496,310,320,92,112,65,128,224,256,144,384,352,256,84,0,208,192,360,128,208,192,420,128,416,0,496,384,32,0,286,192,424,32,260,256,104,288,254,384,288,256,240,128,160,256,164,256,80,448,488,384,336,448,468,384,96,0,400,128,480,0,89,96,156,240,422,448,252,368,81]
def e57 := Expr.mul e50 e50
theorem h57 : e57.coefficients = c57 := by
  calc _ = norm (prod c50 c50) := congrArg₂ (fun u v => norm (prod u v)) h50 h50
       _ = _ := by decide +kernel

def c58 : List Nat := [0,0,0,0,16,0,448,256,96,0,448,256,144,0,0,0,256,0,0,0,320,0,256,0,128,0,256,0,64,0,0,0,256,0,0,0,480,0,128,0,64,0,128,0,480,0,0,0,256,0,0,0,64,0,256,0,128,0,256,0,320,0,0,0,256,0,0,0,272,0,448,256,352,0,448,256,144,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,256,0,0,0,0,0,0,0,256,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,320,0,256,0,384,0,256,0,320,0,0,0,0,0,0,0,256,0,0,0,0,0,0,0,256,0,0,0,0,0,0,0,128,0,0,0,256,0,0,0,128,0,0,0,0,0,0,0,256,0,0,0,0,0,0,0,256,0,0,0,0,0,0,0,64,0,256,0,384,0,256,0,64,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,256,0,0,0,0,0,0,0,256,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,224,0,128,0,320,0,128,0,480,0,0,0,0,0,0,0,384,0,0,0,256,0,0,0,384,0,0,0,0,0,0,0,320,0,256,0,384,0,256,0,320,0,0,0,0,0,0,0,384,0,0,0,256,0,0,0,384,0,0,0,0,0,0,0,480,0,128,0,320,0,128,0,224,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,256,0,0,0,0,0,0,0,256,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,64,0,256,0,384,0,256,0,64,0,0,0,0,0,0,0,256,0,0,0,0,0,0,0,256,0,0,0,0,0,0,0,128,0,0,0,256,0,0,0,128,0,0,0,0,0,0,0,256,0,0,0,0,0,0,0,256,0,0,0,0,0,0,0,320,0,256,0,384,0,256,0,320,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,256,0,0,0,0,0,0,0,256,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,400,0,448,256,352,0,448,256,16,0,0,0,256,0,0,0,320,0,256,0,128,0,256,0,64,0,0,0,256,0,0,0,480,0,128,0,64,0,128,0,480,0,0,0,256,0,0,0,64,0,256,0,128,0,256,0,320,0,0,0,256,0,0,0,400,0,448,256,96,0,448,256,272]
def e58 := Expr.scale 16 e57
theorem h58 : e58.coefficients = c58 := by
  calc _ = norm (times 16 c57) := congrArg (fun u => norm (times 16 u)) h57
       _ = _ := by decide +kernel

def c59 : List Nat := []
def e59 := Expr.add e56 e58
theorem h59 : e59.coefficients = c59 := by
  calc _ = norm (plus c56 c58) := congrArg₂ (fun u v => norm (plus u v)) h56 h58
       _ = _ := by decide +kernel

theorem v_zero : e15.coefficients = [] := h15
theorem w_zero : e23.coefficients = [] := h23
theorem final_zero : e59.coefficients = [] := h59

end Odd16Cert.Reflect

end

section

namespace Odd16Cert

noncomputable section

local instance : CharP R 512 := charP_of_injective_ringHom (PowerSeries.C_injective (R := ZMod 512)) 512

def P (t : R) := t*(1-t)^2
def K (n d : R) := (d-n)^2 - 4*n^2
def VN (t : R) := ev t vn
def VD (t : R) := ev t vd
def WN (t : R) := ev t wn
def WD (t : R) := ev t wd
def A (t : R) := K t 1
def BP (t : R) := K (VN t) (VD t)
def BD (t : R) := (VD t)^2
def CP (t : R) := (WD t-WN t)^10*K (WN t) (WD t)
def CD (t : R) := (WD t)^4*(WD t-WN t)^8+16*(P t)^2*(WD t)^10*K (WN t) (WD t)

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
def fourth (a : Expr) := square (square a)
def eighth (a : Expr) := square (fourth a)
def tenth (a : Expr) := mul (eighth a) (square a)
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
def cp := mul (tenth (sub e w)) (k w e)
def cd := add (mul (fourth e) (eighth (sub e w))) (scale 16 (mul (square p) (mul (tenth e) (k w e))))
def t1 := mul (sub bp (mul a bd)) cp
def t2 := mul (square p) (mul a (mul bp cd))
def t3 := mul (add bp (mul a bd)) cp
def finalCheck := add (sub (square t1) (scale 8 (mul t2 t3))) (scale 16 (square t2))

set_option maxRecDepth 100000
set_option maxHeartbeats 100000000
theorem v_zero : vCheck.coefficients = [] := Reflect.v_zero
theorem w_zero : wCheck.coefficients = [] := Reflect.w_zero
theorem final_zero : finalCheck.coefficients = [] := Reflect.final_zero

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
  have hf (z : Expr) : Expr.eval t (fourth z)=(Expr.eval t z)^4 := by
    simp only [fourth,hs]; ring
  have h8 (z : Expr) : Expr.eval t (eighth z)=(Expr.eval t z)^8 := by
    simp only [eighth,hs,hf]; ring
  have h10 (z : Expr) : Expr.eval t (tenth z)=(Expr.eval t z)^10 := by
    simp only [tenth,Expr.eval,hs,h8]; ring
  have hc : Expr.eval t cp=CP t := by simp only [cp,Expr.eval,h10,hk]; rfl
  have he : Expr.eval t cd=CD t := by
    simp only [cd,Expr.eval,hf,h8,hs,h10,hp,hk,Nat.cast_ofNat]
    change (WD t)^4*(WD t-WN t)^8 + 16*((P t)^2*((WD t)^10*K (WN t) (WD t)))=_
    unfold CD
    ring
  simp only [finalCheck,t1,t2,t3,Expr.eval,hs,hp,ha,hb,hd,hc,he,Nat.cast_ofNat] at h
  linear_combination h

end
end Odd16Cert

end

section

namespace OddSemantic512

abbrev S := PowerSeries (ZMod 512)

theorem cancel_unit {R : Type*} [CommRing R] {a u : R} (hu : IsUnit u) (h : a*u=0) : a=0 :=
  hu.mul_right_cancel (show a*u=0*u by simpa using h)

/-- At constant term zero the homogeneous cubic has a unique normalized root.
The quotient of its difference at two arguments has invertible constant term. -/
theorem identify (v n d : S) (v0 : PowerSeries.constantCoeff v=0)
    (n0 : PowerSeries.constantCoeff n=0) (d0 : PowerSeries.constantCoeff d=1)
    (eqn : n*(d-n)^2 = v*(1-v)^2*d^3) : v*d=n := by
  let u := d^2-2*d*(v*d+n)+(v*d)^2+v*d*n+n^2
  have hu : IsUnit u := by
    apply PowerSeries.isUnit_iff_constantCoeff.mpr
    simp [u,v0,n0,d0]
  apply sub_eq_zero.mp
  apply cancel_unit hu
  calc
    (v*d-n)*u = v*(1-v)^2*d^3-n*(d-n)^2 := by dsimp [u]; ring
    _ = 0 := sub_eq_zero.mpr eqn.symm

def k {R : Type*} [CommRing R] (n d : R) : R := (d-n)^2-4*n^2

theorem k_homogeneous {R : Type*} [CommRing R] (y d : R) :
    k (y*d) d = k y 1*d^2 := by unfold k; ring

def cleared {R : Type*} [CommRing R] (x a b bd c cd : R) : R :=
  (b-a*bd)^2*c^2 - 8*x^2*(a*bd+b)*a*b*c*cd + 16*x^4*a^2*b^2*cd^2

def relation {R : Type*} [CommRing R] (x m n l : R) : R :=
  (m-n)^2 - 8*x^2*(m+n)*l + 16*x^4*l^2

/-- Clear the common denominators of l and its correction using (1-w)g=1. -/
theorem corrected_fraction {R : Type*} [CommRing R] (x w d l g : R)
    (hl : ((1-w)^2*k w 1)*l=1) (hg : (1-w)*g=1) :
    (d-w*d)^10*k (w*d) d*(l+16*x^2*g^10) =
      d^4*(d-w*d)^8 + 16*x^2*d^10*k (w*d) d := by
  rw [show d-w*d=(1-w)*d by ring, k_homogeneous]
  calc
    _ = d^12*(1-w)^8*(((1-w)^2*k w 1)*l) +
          16*x^2*d^12*k w 1*((1-w)*g)^10 := by ring
    _ = _ := by rw [hl, hg]; ring

theorem remove_denominators {R : Type*} [CommRing R] (x a b bd c m n l : R)
    (hm : a*m=1) (hn : b*n=1) (hu : IsUnit bd) (hc : IsUnit c)
    (h : cleared x a (b*bd) bd c (c*l)=0) : relation x m n l=0 := by
  have d : (b-a)*(m*n) = m-n := by
    calc _ = (b*n)*m-(a*m)*n := by ring
         _ = _ := by rw [hm,hn,one_mul,one_mul]
  have s : (a+b)*a*b*(m*n)^2 = m+n := by
    calc _ = ((a*m)*(b*n))*((b*n)*m+(a*m)*n) := by ring
         _ = _ := by rw [hm,hn]; ring
  apply cancel_unit ((hu.pow 2).mul (hc.pow 2))
  calc
    relation x m n l*(bd^2*c^2) =
        (((b-a)*(m*n))^2 - 8*x^2*((a+b)*a*b*(m*n)^2)*l +
          16*x^4*((a*m)*(b*n))^2*l^2)*(bd^2*c^2) := by
      rw [d,s,hm,hn]; unfold relation; ring
    _ = cleared x a (b*bd) bd c (c*l)*(m*n)^2 := by unfold cleared; ring
    _ = 0 := by rw [h, zero_mul]

/-- A polynomial verification on the two cubic substitutions implies the
corrected relation on the branches with zero constant term. -/
theorem sound (x t v w vn vd wn wd m n l g : S)
    (v0 : PowerSeries.constantCoeff v=0) (w0 : PowerSeries.constantCoeff w=0)
    (vn0 : PowerSeries.constantCoeff vn=0) (vd0 : PowerSeries.constantCoeff vd=1)
    (wn0 : PowerSeries.constantCoeff wn=0) (wd0 : PowerSeries.constantCoeff wd=1)
    (vsub : vn*(vd-vn)^2 = v*(1-v)^2*vd^3)
    (wsub : wn*(wd-wn)^2 = w*(1-w)^2*wd^3)
    (cert : cleared x (k t 1) (k vn vd) (vd^2) ((wd-wn)^10*k wn wd)
      (wd^4*(wd-wn)^8 + 16*x^2*wd^10*k wn wd)=0)
    (hm : k t 1*m=1) (hn : k v 1*n=1) (hl : ((1-w)^2*k w 1)*l=1)
    (hg : (1-w)*g=1) :
    relation x m n (l+16*x^2*g^10)=0 := by
  have ev := identify v vn vd v0 vn0 vd0 vsub
  have ew := identify w wn wd w0 wn0 wd0 wsub
  have vdunit : IsUnit vd := PowerSeries.isUnit_iff_constantCoeff.mpr (by rw [vd0]; exact isUnit_one)
  have cpunit : IsUnit ((wd-wn)^10*k wn wd) := by
    apply PowerSeries.isUnit_iff_constantCoeff.mpr
    simp [k,wn0,wd0]
  have equation := corrected_fraction x w wd l g hl hg
  rw [ew] at equation
  rw [← equation, ← ev, k_homogeneous] at cert
  exact remove_denominators _ _ _ _ _ _ _ _ hm hn (vdunit.pow 2) cpunit cert

end OddSemantic512

end

section

namespace OddSemantic512

/-- Evaluation of the polynomial certificate gives the corrected relation
for the three inverse cubic branches, as power series over ℤ/512ℤ. -/
theorem inverse_relation (t v w m n l g : S)
    (ht : PowerSeries.constantCoeff t = 0)
    (hv : PowerSeries.constantCoeff v = 0)
    (hw : PowerSeries.constantCoeff w = 0)
    (tx : Odd16Cert.P t = PowerSeries.X)
    (vx : Odd16Cert.P v = -PowerSeries.X)
    (wx : Odd16Cert.P w = PowerSeries.X^2)
    (hm : Odd16Cert.K t 1*m=1)
    (hn : Odd16Cert.K v 1*n=1)
    (hl : ((1-w)^2*Odd16Cert.K w 1)*l=1)
    (hg : (1-w)*g=1) :
    (m-n)^2 - 8*PowerSeries.X^2*(m+n)*(l+16*PowerSeries.X^2*g^10) +
      16*PowerSeries.X^4*(l+16*PowerSeries.X^2*g^10)^2 = 0 := by
  apply sound PowerSeries.X t v w (Odd16Cert.VN t) (Odd16Cert.VD t)
    (Odd16Cert.WN t) (Odd16Cert.WD t) m n l g hv hw
    (Odd16Cert.vc_num t ht) (Odd16Cert.vc_den t ht)
    (Odd16Cert.wc_num t ht) (Odd16Cert.wc_den t ht)
  · change _ = Odd16Cert.P v * _
    rw [Odd16Cert.v_lift, tx, vx]
  · change _ = Odd16Cert.P w * _
    rw [Odd16Cert.w_lift, tx, wx]
  · rw [← tx]
    exact Odd16Cert.cleared t
  · exact hm
  · exact hn
  · exact hl
  · exact hg

#print axioms inverse_relation

end OddSemantic512

end

section

open PowerSeries

namespace Odd16

abbrev S512 := PowerSeries (ZMod 512)

/-- The rational identity tested on the three branches at x, −x, and x². -/
def BranchIdentity : Prop :=
  ∀ t v w m n l g : S512,
    constantCoeff t = 0 → constantCoeff v = 0 → constantCoeff w = 0 →
    t*(1-t)^2 = X → v*(1-v)^2 = -X → w*(1-w)^2 = X^2 →
    ((1-t)^2-4*t^2)*m=1 → ((1-v)^2-4*v^2)*n=1 →
    ((1-w)^2*((1-w)^2-4*w^2))*l=1 → (1-w)*g=1 →
    (m-n)^2 - 8*X^2*(m+n)*(l+16*X^2*g^10) + 16*X^4*(l+16*X^2*g^10)^2 = 0

private theorem even_factor (c g : PowerSeries ℤ) (hc : c^2*(1-4*(g-1)^2)=1) :
    ∃ r, c=1+2*r := by
  let R := PowerSeries (ZMod 2)
  let F := PowerSeries.map (Int.castRingHom (ZMod 2))
  let : CharP R 2 := charP_of_injective_ringHom (PowerSeries.C_injective (R := ZMod 2)) 2
  have hz : (2:R)=0 := CharP.cast_eq_zero R 2
  have h4 : (4:R)=0 := by linear_combination 2*hz
  have hn : (-1:R)=1 := by linear_combination -hz
  have hs : (F c)^2=1 := by
    simpa only [map_mul,map_pow,map_sub,map_one,map_ofNat,h4,zero_mul,sub_zero,mul_one] using congrArg F hc
  have hc1 : F c = 1 := (sq_eq_one_iff.mp hs).elim id (fun h => h.trans hn)
  have hh : F (c-1)=0 := by rw [map_sub,hc1,map_one,sub_self]
  have hd (n : ℕ) : (2:ℤ) ∣ coeff n (c-1) := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp
    simpa only [F,coeff_map, Int.coe_castRingHom, map_zero] using congrArg (coeff n) hh
  choose r hr using hd
  refine ⟨PowerSeries.mk r, sub_eq_iff_eq_add'.mp ?_⟩
  ext n
  rw [show (2 : PowerSeries ℤ)=C (2:ℤ) by norm_num,coeff_C_mul,coeff_mk,hr]

private theorem even_rescale_sum (s : PowerSeries ℤ) :
    ∃ u : PowerSeries ℤ, s + rescale (-1) s = 2*u := by
  refine ⟨PowerSeries.mk (fun n => if Even n then coeff n s else 0), ?_⟩
  ext n
  rw [map_add,coeff_rescale,show (2 : PowerSeries ℤ)=C (2:ℤ) by norm_num,
    coeff_C_mul,coeff_mk,neg_one_pow_eq_ite]
  split_ifs <;> ring

private theorem perturb (m n x l d u : S512) (he : m+n=2*u) :
    (m-n)^2-8*x^2*(m+n)*(l+32*d)+16*x^4*(l+32*d)^2 =
    (m-n)^2-8*x^2*(m+n)*l+16*x^4*l^2 := by
  let : CharP S512 512 := charP_of_injective_ringHom (PowerSeries.C_injective (R := ZMod 512)) 512
  have hz : (512:S512)=0 := CharP.cast_eq_zero _ 512
  rw [he]
  linear_combination (-x^2*u*d+2*x^4*l*d+32*x^4*d^2)*hz

/-- The corrected integer root is B + 8xG⁸. Its square, substituted at x²,
differs from the simpler expression in the certificate by a multiple of 32.
The parity of A(x)²+A(−x)² makes that error disappear in the eliminant. -/
theorem transport (certificate : BranchIdentity)
    (g c A B : PowerSeries ℤ) (hg : g=1+X*g^3)
    (hc : c^2*(1-4*(g-1)^2)=1) (hA : A=g*c) (hB : B=g^2*c) :
    PowerSeries.map (Int.castRingHom (ZMod 512))
      (oddEliminant (A^2) ((B+8*X*g^8)^2)) = 0 := by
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
  let F := PowerSeries.map (Int.castRingHom (ZMod 512))
  let J := F.comp (rescale (-1 : ℤ))
  let E := F.comp (PowerSeries.expand (R := ℤ) 2 (by decide)).toRingHom
  have hFX : F X = X := PowerSeries.map_X _
  have hJX : J X = -X := by simp [J, F]
  have hEX : E X = X^2 := by simp [E, F, expand_X]
  have ht : constantCoeff (F U) = 0 := by simp [U,map_mul,hFX]
  have hv : constantCoeff (J U) = 0 := by simp [U,map_mul,hJX]
  have hw : constantCoeff (E U) = 0 := by simp [U,map_mul,hEX]
  have hi : (1-U)*g=1 := (mul_comm _ _).trans hG
  have hrel := certificate (F U) (J U) (E U) (F (A^2)) (J (A^2)) (E (B^2)) (E g) ht hv hw
    (by simpa only [map_mul,map_pow,map_sub,map_one,hFX] using congrArg F hX)
    (by simpa only [map_mul,map_pow,map_sub,map_one,hJX] using congrArg J hX)
    (by simpa only [map_mul,map_pow,map_sub,map_one,hEX] using congrArg E hX)
    (by simpa only [map_mul,map_pow,map_sub,map_one,map_ofNat] using congrArg F hM)
    (by simpa only [map_mul,map_pow,map_sub,map_one,map_ofNat] using congrArg J hM)
    (by simpa only [map_mul,map_pow,map_sub,map_one,map_ofNat] using congrArg E hL)
    (by simpa only [map_mul,map_sub,map_one] using congrArg E hi)
  obtain ⟨r,hr⟩ := even_factor c g hc
  let d : PowerSeries ℤ := X*g^10*r + 2*X^2*g^16
  have hs : (B+8*X*g^8)^2=B^2+16*X*g^10+32*d := by rw [hB,hr]; dsimp [d]; ring
  obtain ⟨u,hu⟩ := even_rescale_sum (A^2)
  have he : F (A^2)+J (A^2)=2*F u := by
    simpa only [J,RingHom.comp_apply,map_add,map_mul,map_ofNat] using congrArg F hu
  have hadj : E ((B+8*X*g^8)^2) = E (B^2)+16*X^2*(E g)^10+32*E d := by
    simpa only [map_add,map_mul,map_pow,map_ofNat,hEX] using congrArg E hs
  have hpert := perturb _ _ X (E (B^2)+16*X^2*(E g)^10) (E d) (F u) he
  rw [← hadj] at hpert
  have h := hpert.trans hrel
  change F ((A^2-rescale (-1) (A^2))^2 - 8*X^2*(A^2+rescale (-1) (A^2))*
      expand 2 (by decide) ((B+8*X*g^8)^2) + 16*X^4*(expand 2 (by decide) ((B+8*X*g^8)^2))^2) = 0
  simpa only [map_add,map_sub,map_pow,map_mul,map_ofNat,hFX,J,E,RingHom.comp_apply,
    AlgHom.toRingHom_eq_coe,RingHom.coe_coe] using h

end Odd16

end

section

namespace Odd16

open PowerSeries
noncomputable section

private abbrev ModTwo := PowerSeries (ZMod 2)

private theorem and_even (k n : ℕ) : (2*k) &&& n = 2*(k &&& (n/2)) := by
  obtain ⟨j, rfl | rfl⟩ := Nat.even_or_odd' n
  · rw [show (2*j)/2=j by omega]
    simpa [Nat.bit_val] using Nat.land_bit false k false j
  · rw [show (2*j+1)/2=j by omega]
    simpa [Nat.bit_val] using Nat.land_bit false k true j

private theorem good_even (k : ℕ) :
    ((2*k) &&& ((2*k)/2) = 0) ↔ (k &&& (k/2) = 0) := by
  rw [show (2*k)/2=k by omega, and_even]
  omega

private theorem good_one (k : ℕ) :
    ((4*k+1) &&& ((4*k+1)/2) = 0) ↔ (k &&& (k/2) = 0) := by
  have h := Nat.land_bit true (2*k) false k
  have hl : (4*k+1) &&& (2*k) = 2*((2*k) &&& k) := by
    simpa [Nat.bit_val, show 2*(2*k)=4*k by omega] using h
  rw [show (4*k+1)/2=2*k by omega, hl, and_even]
  omega

private theorem bad_three (k : ℕ) :
    ((4*k+3) &&& ((4*k+3)/2)) ≠ 0 := by
  have h := Nat.land_bit true (2*k+1) true k
  have hl : (4*k+3) &&& (2*k+1) = 2*((2*k+1) &&& k)+1 := by
    simpa [Nat.bit_val, show 2*(2*k+1)+1=4*k+3 by omega] using h
  rw [show (4*k+3)/2=2*k+1 by omega, hl]
  omega

/- The Frobenius calculation in CubeJerry's A219197 proof, PR #33262. -/
private theorem frob_two (q : ModTwo) : q^2 = expand 2 (by decide) q := by
  have hf : frobenius (ZMod 2) 2 = RingHom.id (ZMod 2) := by
    ext a
    change a^2=a
    exact (by decide : ∀ a : ZMod 2, a^2=a) a
  have h := MvPowerSeries.map_frobenius_expand (R := ZMod 2)
    (σ := Unit) 2 (by decide) (f := q)
  rw [hf] at h
  simpa only [PowerSeries.expand, MvPowerSeries.map_id, RingHom.id_apply] using h.symm

private theorem frob_four (q : ModTwo) : q^4 = expand 4 (by decide) q := by
  change q^(2*2)=_
  rw [pow_mul, frob_two (q^2), frob_two, ← expand_mul]

private theorem frob_eight (q : ModTwo) : q^8 = expand 8 (by decide) q := by
  change q^(4*2)=_
  rw [pow_mul, frob_two (q^4), frob_four, ← expand_mul]

private theorem sections (q : ModTwo) (hc : q = 1+X*q^3) :
    q = expand 2 (by decide) q + X*(expand 4 (by decide) q) := by
  rw [← frob_two, ← frob_four]
  have h2 : (2:ModTwo)=0 := by
    have hc2 := congrArg (C (R := ZMod 2)) (show (2:ZMod 2)=0 by decide)
    simpa only [map_ofNat, map_zero] using hc2
  linear_combination -q*hc - (X*q^4)*h2

private theorem section_coeffs (q : ModTwo) (hc : q = 1+X*q^3) :
    (∀ k, coeff (2*k) q=coeff k q) ∧
    (∀ k, coeff (4*k+1) q=coeff k q) ∧
    (∀ k, coeff (4*k+3) q=0) := by
  have sec := sections q hc
  refine ⟨?_,?_,?_⟩
  · intro k
    have hh := congrArg (coeff (2*k)) sec
    rw [map_add, coeff_expand_mul] at hh
    cases k with
    | zero => rfl
    | succ j =>
      rw [show 2*(j+1)=(2*j+1)+1 by omega, coeff_succ_X_mul,
        coeff_expand_of_not_dvd _ _ _ (by omega), add_zero] at hh
      simpa only [show 2*(j+1)=(2*j+1)+1 by omega] using hh
  · intro k
    have hh := congrArg (coeff (4*k+1)) sec
    rwa [map_add, coeff_expand_of_not_dvd 2 _ _ (by omega), zero_add,
      coeff_succ_X_mul, coeff_expand_mul] at hh
  · intro k
    have hh := congrArg (coeff (4*k+3)) sec
    rwa [map_add, coeff_expand_of_not_dvd 2 _ _ (by omega), zero_add,
      show 4*k+3=(4*k+2)+1 by omega, coeff_succ_X_mul,
      coeff_expand_of_not_dvd 4 _ _ (by omega)] at hh

private theorem digits (q : ModTwo) (hc : q = 1+X*q^3) (k : ℕ) :
    coeff k q = if k &&& (k/2) = 0 then 1 else 0 := by
  obtain ⟨he, h1, h3⟩ := section_coeffs q hc
  induction k using Nat.strong_induction_on with
  | h k ih =>
    by_cases hk : k=0
    · subst k
      have hh := congrArg (coeff 0) hc
      simpa using hh
    obtain ⟨j, rfl | rfl⟩ := Nat.even_or_odd' k
    · rw [he, ih j (by omega)]
      simp only [good_even]
    · obtain ⟨m,rfl | rfl⟩ := Nat.even_or_odd' j
      · rw [show 2*(2*m)+1=4*m+1 by omega, h1, ih m (by omega)]
        simp only [good_one]
      · rw [show 2*(2*m+1)+1=4*m+3 by omega, h3, if_neg (bad_three m)]

theorem correction_coeff (G : PowerSeries ℤ) (hG : G=1+X*G^3) (n : ℕ) :
    coeff n (8*X*G^8) ≡ (if n%8=1 ∧ ((n/8) &&& ((n/8)/2))=0 then 8 else 0) [ZMOD 16] := by
  let q := PowerSeries.map (Int.castRingHom (ZMod 2)) G
  have hq : q=1+X*q^3 := by
    have h := congrArg (PowerSeries.map (Int.castRingHom (ZMod 2))) hG
    simpa only [map_add, map_one, map_mul, PowerSeries.map_X, map_pow, q] using h
  let v : ℤ := if n%8=1 ∧ ((n/8) &&& ((n/8)/2))=0 then 1 else 0
  have hcoef : ((coeff n (X*G^8) : ℤ) : ZMod 2) = v := by
    have hm : ((coeff n (X*G^8) : ℤ) : ZMod 2) = coeff n (X*q^8) := by
      rw [← PowerSeries.map_X (Int.castRingHom (ZMod 2)), ← map_pow, ← map_mul, coeff_map]
      rfl
    rw [hm, frob_eight]
    cases n with
    | zero => simp [v]
    | succ m =>
      rw [coeff_succ_X_mul, coeff_expand]
      by_cases h : 8 ∣ m
      · obtain ⟨k,rfl⟩ := h
        rw [if_pos (dvd_mul_right 8 k), show 8*k/8=k by omega, digits q hq]
        simp [v, show (8*k+1)%8=1 by omega, show (8*k+1)/8=k by omega, apply_ite]
      · rw [if_neg h]
        simp [v, show (m+1)%8≠1 by omega]
  have hmod := (ZMod.intCast_eq_intCast_iff _ _ 2).mp hcoef
  have h8 : (C (8:ℤ) : PowerSeries ℤ) = 8 := by norm_num
  rw [mul_assoc, ← h8, coeff_C_mul]
  convert (Int.ModEq.mul_left' (c:=8) hmod) using 1
  all_goals first | rfl | (by_cases hv : n%8=1 ∧ ((n/8) &&& ((n/8)/2))=0 <;> simp [v,hv])

end
end Odd16

end

section

namespace Odd16

theorem no_adjacent_ones_iff (k : ℕ) : (k &&& (k/2) = 0) ↔
    ∀ j, ¬(k.testBit j = true ∧ k.testBit (j+1) = true) := by
  constructor
  · intro h j ⟨hj, hj1⟩
    have hz := congrArg (fun z : ℕ => z.testBit j) h
    simp [Nat.testBit_div_two, hj, hj1] at hz
  · intro h
    apply Nat.eq_of_testBit_eq
    intro j
    simp only [Nat.testBit_land, Nat.testBit_div_two, Nat.zero_testBit]
    have hj := h j
    cases ha : k.testBit j <;> cases hb : k.testBit (j+1) <;> simp_all

theorem exception_index_iff (n : ℕ) :
    (n%8=1 ∧ ((n/8) &&& ((n/8)/2))=0) ↔
      ∃ k, n=8*k+1 ∧ (∀ j, ¬(k.testBit j = true ∧ k.testBit (j+1) = true)) := by
  constructor
  · rintro ⟨hr,hk⟩
    exact ⟨n/8, by omega, (no_adjacent_ones_iff _).mp hk⟩
  · rintro ⟨k,rfl,hk⟩
    exact ⟨by omega, by simpa only [show (8*k+1)/8=k by omega] using
      (no_adjacent_ones_iff k).mpr hk⟩

end Odd16

end

section

open PowerSeries Finset
open OddEight.Sources OddEight.Canonical

namespace Odd16

/-- The two hypotheses are the defining binomial self-convolutions of
A183161 and A219197, with the square roots normalized at index zero. -/
theorem difference_of_convolutions (a b : ℕ → ℤ)
    (ha0 : a 0=1) (hb0 : b 0=1)
    (ha : ∀ n, ∑ k ∈ range (n+1), a (n-k)*a k = (originalSource n : ℤ))
    (hb : ∀ n, ∑ k ∈ range (n+1), b (n-k)*b k = (shiftedSource n : ℤ)) (n : ℕ) :
    a (2*n+1) - b n ≡ (if n%8=1 ∧ ((n/8) &&& ((n/8)/2))=0 then 8 else 0) [ZMOD 16] := by
  obtain ⟨g,c,hg,_,_,hc,hA,hB⟩ := normalize a b ha0 hb0 ha hb
  have h1 := ha 1
  norm_num [Finset.sum_range_succ, originalSource,ha0] at h1
  have ha1 : a 1 = 1 := by omega
  have hb' : coeff 0 (PowerSeries.mk b + 8*X*g^8)=1 := by
    simp [coeff_zero_eq_constantCoeff_apply,hb0]
  have hz := odd_congr_of_eliminant_map (PowerSeries.mk a) (PowerSeries.mk b + 8*X*g^8)
    (by simpa only [coeff_mk] using ha0) (by simpa only [coeff_mk] using ha1) hb'
    (transport OddSemantic512.inverse_relation g c _ _ hg hc hA hB) n
  simp only [map_add,coeff_mk] at hz
  have hrest := Int.modEq_iff_dvd.mp (correction_coeff g hg n)
  have hsum := Int.modEq_iff_dvd.mp hz
  apply Int.modEq_iff_dvd.mpr
  omega

/-- An explicit remainder for each index, in the interval from zero to fifteen. -/
theorem difference_mod16 (n : ℕ) :
    (A183161 (2*n+1) - A219197 n) % 16 =
      (if n%8=1 ∧ ((n/8) &&& ((n/8)/2))=0 then 8 else 0) := by
  have h := difference_of_convolutions A183161 A219197 A183161_zero A219197_zero
    A183161_convolution A219197_convolution n
  unfold Int.ModEq at h
  split_ifs at h ⊢ <;> exact h

/-- Inequality of residues is equivalent to an index 8k+1 for which no pair
of consecutive binary digits of k are both equal to one. -/
theorem exception_iff (n : ℕ) :
    (¬ A183161 (2*n+1) ≡ A219197 n [ZMOD 16]) ↔
      ∃ k : ℕ, n=8*k+1 ∧ ∀ j : ℕ, ¬(k.testBit j = true ∧ k.testBit (j+1) = true) := by
  rw [← exception_index_iff]
  have h := difference_mod16 n
  rw [Int.modEq_iff_dvd]
  split_ifs at h <;> omega

#print axioms difference_mod16
#print axioms exception_iff

end Odd16

end

#print axioms Odd16Cert.Reflect.final_zero
