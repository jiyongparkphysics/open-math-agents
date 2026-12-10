import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Data.Fintype.Perm
import Mathlib.Tactic

/-! The additive transversal theorem for fewer than characteristic-many entries,
as in Noga Alon, Additive Latin Transversals, Israel J. Math. 117 (2000).
The proof alternates translated Vandermonde determinants over all assignments. -/
namespace MatchingPeeling
open Finset Matrix Polynomial Equiv
variable {K : Type*} [Field K] {n : ℕ}

private lemma translated_powers (a b : Fin n → K) (τ : Equiv.Perm (Fin n)) :
    (Matrix.of (fun i j : Fin n => (a j + b i) ^ (τ j).val)).det =
      ((Equiv.Perm.sign τ : ℤ) : K) * (Matrix.vandermonde b).det := by
  let P (j : Fin n) : K[X] := (X + C (a (τ.symm j))) ^ j.val
  let M : Matrix (Fin n) (Fin n) K := Matrix.of (fun i j => (P j).eval (b i))
  have hM : M.det = (Matrix.vandermonde b).det :=
    (Matrix.det_eval_matrixOfPolynomials_eq_det_vandermonde b P
      (by intro j; simp [P])
      (by intro j; exact (monic_X_add_C _).pow j.val)).symm
  have permute : Matrix.of (fun i j : Fin n => (a j + b i) ^ (τ j).val) = M.submatrix id τ := by
    ext i j
    simp [M, P, Matrix.submatrix_apply,add_comm]
  rw [permute, Matrix.det_permute', hM]

/-- One list may have repeated entries. The other list consists of distinct field elements. -/
theorem additive_transversal (a b : Fin n → K) (hb : Function.Injective b)
    (hn : (n.factorial : K) ≠ 0) :
    ∃ σ : Equiv.Perm (Fin n), Function.Injective (fun i => a i + b (σ i)) := by
  classical
  let sign (σ : Equiv.Perm (Fin n)) : K := ((Equiv.Perm.sign σ : ℤ) : K)
  let term (σ τ : Equiv.Perm (Fin n)) : K := ∏ i, (a i + b (σ i)) ^ (τ i).val
  have row (σ : Equiv.Perm (Fin n)) :
      (Matrix.vandermonde (fun i => a i + b (σ i))).det = ∑ τ, sign τ * term σ τ := by
    rw [← Matrix.det_transpose, Matrix.det_apply']
    rfl
  have col (τ : Equiv.Perm (Fin n)) :
      ∑ σ, sign σ * term σ τ = sign τ * (Matrix.vandermonde b).det := by
    calc
      _ = (Matrix.of (fun i j : Fin n => (a j + b i) ^ (τ j).val)).det := by
        rw [Matrix.det_apply']
        rfl
      _ = _ := translated_powers a b τ
  have sq (τ : Equiv.Perm (Fin n)) : sign τ * sign τ = 1 := by
    unfold sign
    have h := congrArg (fun z : ℤˣ => (z : ℤ)) (Int.units_mul_self (Equiv.Perm.sign τ))
    have hi : ((Equiv.Perm.sign τ : ℤ) * (Equiv.Perm.sign τ : ℤ)) = 1 := h
    rw [← Int.cast_mul, hi, Int.cast_one]
  by_contra bad
  push Not at bad
  have van (σ : Equiv.Perm (Fin n)) :
      (Matrix.vandermonde (fun i => a i + b (σ i))).det = 0 := by
    by_contra h
    exact bad σ (Matrix.det_vandermonde_ne_zero_iff.mp h)
  have iden :
      (∑ σ, sign σ * (Matrix.vandermonde (fun i => a i + b (σ i))).det) =
        (n.factorial : K) * (Matrix.vandermonde b).det := by
    calc
      _ = ∑ σ, ∑ τ, sign τ * (sign σ * term σ τ) := by
        simp_rw [row, Finset.mul_sum]
        exact Finset.sum_congr rfl (fun σ _ => Finset.sum_congr rfl (fun τ _ => mul_left_comm _ _ _))
      _ = ∑ τ, sign τ * (∑ σ, sign σ * term σ τ) := by
        rw [Finset.sum_comm]
        simp_rw [Finset.mul_sum]
      _ = _ := by
        simp_rw [col, ← mul_assoc, sq, one_mul]
        simp [Fintype.card_perm]
  simp only [van,mul_zero,Finset.sum_const_zero] at iden
  exact (mul_ne_zero hn (Matrix.det_vandermonde_ne_zero_iff.mpr hb)) iden.symm

end MatchingPeeling
