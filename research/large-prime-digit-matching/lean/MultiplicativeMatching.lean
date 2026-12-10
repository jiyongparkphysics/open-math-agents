import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Data.Fintype.Perm
import Mathlib.Tactic

/-! The permanent criterion for Latin transversals of Dasgupta, Károlyi,
Serra and Szegedy, specialized to geometric-progression columns. -/
namespace MatchingPeeling
open Finset Matrix Equiv
variable {K : Type*} [Field K] {k : ℕ}

/-- A nonzero permanent of the row powers gives an injective product matching
for every list of distinct field elements in the columns. -/
theorem multiplicative_transversal (a b : Fin k → K) (hb : Function.Injective b)
    (hn : (∑ τ : Equiv.Perm (Fin k), ∏ i, (a i) ^ (τ i).val) ≠ 0) :
    ∃ σ : Equiv.Perm (Fin k), Function.Injective (fun i => a i * b (σ i)) := by
  classical
  let sign (σ : Equiv.Perm (Fin k)) : K := ((Equiv.Perm.sign σ : ℤ) : K)
  let weight (τ : Equiv.Perm (Fin k)) := ∏ i, (a i) ^ (τ i).val
  let bt (σ τ : Equiv.Perm (Fin k)) := ∏ i, (b (σ i)) ^ (τ i).val
  have row (σ : Equiv.Perm (Fin k)) :
      (Matrix.vandermonde (fun i => a i * b (σ i))).det =
        ∑ τ, sign τ * (weight τ * bt σ τ) := by
    rw [← Matrix.det_transpose, Matrix.det_apply']
    apply Finset.sum_congr rfl
    intro τ _
    simp only [Matrix.transpose_apply,Matrix.vandermonde_apply,mul_pow,
      Finset.prod_mul_distrib,sign,weight,bt]
  have col (τ : Equiv.Perm (Fin k)) :
      ∑ σ, sign σ * bt σ τ = sign τ * (Matrix.vandermonde b).det := by
    calc
      _ = ((Matrix.vandermonde b).submatrix id τ).det := by
        rw [Matrix.det_apply']
        rfl
      _ = _ := Matrix.det_permute' _ _
  have sq (τ : Equiv.Perm (Fin k)) : sign τ * sign τ = 1 := by
    unfold sign
    have u := congrArg (fun z : ℤˣ => (z : ℤ)) (Int.units_mul_self (Equiv.Perm.sign τ))
    have h : ((Equiv.Perm.sign τ : ℤ) * (Equiv.Perm.sign τ : ℤ)) = 1 := u
    rw [← Int.cast_mul,h,Int.cast_one]
  by_contra bad
  push Not at bad
  have van (σ : Equiv.Perm (Fin k)) :
      (Matrix.vandermonde (fun i => a i * b (σ i))).det = 0 := by
    by_contra nonzero
    exact bad σ (Matrix.det_vandermonde_ne_zero_iff.mp nonzero)
  have iden : (∑ σ, sign σ * (Matrix.vandermonde (fun i => a i * b (σ i))).det) =
      (∑ τ, weight τ) * (Matrix.vandermonde b).det := by
    calc
      _ = ∑ σ, ∑ τ, (weight τ * sign τ) * (sign σ * bt σ τ) := by
        simp_rw [row,Finset.mul_sum]
        exact Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun τ _ => by ring
      _ = ∑ τ, (weight τ * sign τ) * (∑ σ, sign σ * bt σ τ) := by
        rw [Finset.sum_comm]
        simp_rw [Finset.mul_sum]
      _ = _ := by
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro τ _
        rw [col]
        calc
          _ = weight τ * (sign τ * sign τ) * (Matrix.vandermonde b).det := by ring
          _ = _ := by rw [sq,mul_one]
  simp only [van,mul_zero,Finset.sum_const_zero] at iden
  exact (mul_ne_zero hn (Matrix.det_vandermonde_ne_zero_iff.mpr hb)) iden.symm

end MatchingPeeling
