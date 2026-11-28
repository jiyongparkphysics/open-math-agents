import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Real.Basic
import Mathlib.Data.Fin.SuccPred
import Mathlib.LinearAlgebra.Matrix.Determinant.Misc
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.LinearAlgebra.Matrix.Symmetric
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

set_option autoImplicit false
set_option linter.unnecessarySimpa false

/-!
# Standard linear-algebra ingredients

This file is the home for the general-purpose algebraic facts used by the proof.

The current Stage 5 content packages the determinant correction
`det (L + cJ)` in the one-dimensional constant direction when `L` is symmetric
and each of its row sums is zero.
-/

open scoped BigOperators Matrix
open Matrix

namespace FerrersBound.LinearAlgebra

noncomputable section

variable {m : ℕ}

/-- The constant matrix all of whose entries are `c`. -/
def constantMatrix (c : ℝ) : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
  Matrix.of fun _ _ => c

@[simp]
theorem constantMatrix_apply (c : ℝ) (i j : Fin (m + 1)) :
    constantMatrix (m := m) c i j = c := by
  simp [constantMatrix]

/-- A determinant-`1` row operator that replaces the constant direction by the first row and
removes it from the remaining rows. -/
def constantDirectionEliminator : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
  updateRow
    ((1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) -
      (1 / ((m + 1 : ℕ) : ℝ)) • constantMatrix (m := m) 1)
    0
    (fun _ => 1)

@[simp]
theorem constantDirectionEliminator_apply_zero (j : Fin (m + 1)) :
    constantDirectionEliminator (m := m) 0 j = 1 := by
  simp [constantDirectionEliminator]

@[simp]
theorem constantDirectionEliminator_apply_succ (i : Fin m) (j : Fin (m + 1)) :
    constantDirectionEliminator (m := m) i.succ j =
      (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) i.succ j - 1 / ((m + 1 : ℕ) : ℝ) := by
  simp [constantDirectionEliminator, constantMatrix, Fin.succ_ne_zero]

theorem constantDirectionEliminator_submatrix_eq :
    (constantDirectionEliminator (m := m)).submatrix Fin.succ Fin.succ
      =
      (1 : Matrix (Fin m) (Fin m) ℝ)
        + Matrix.replicateCol Unit (fun _ : Fin m => -(1 / ((m + 1 : ℕ) : ℝ))) *
            Matrix.replicateRow Unit (fun _ : Fin m => (1 : ℝ)) := by
  ext i j
  by_cases hij : i = j
  · subst hij
    simp [constantDirectionEliminator, constantMatrix, Matrix.mul_apply, sub_eq_add_neg]
  · simp [constantDirectionEliminator, constantMatrix, Matrix.mul_apply, sub_eq_add_neg, hij]

theorem det_constantDirectionEliminator :
    (constantDirectionEliminator (m := m)).det = 1 := by
  let p : ℝ := (m + 1 : ℕ)
  have hp : p ≠ 0 := by
    show ((m + 1 : ℕ) : ℝ) ≠ 0
    exact_mod_cast Nat.succ_ne_zero m
  have hrows :
      ∀ i : Fin (m + 1), i ≠ 0 →
        (∑ j, constantDirectionEliminator (m := m) i j) = 0 := by
    intro i hi
    obtain ⟨k, rfl⟩ := Fin.eq_succ_of_ne_zero hi
    calc
      ∑ j, constantDirectionEliminator (m := m) k.succ j
          = ∑ j, ((1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) k.succ j - 1 / p) := by
              refine Finset.sum_congr rfl ?_
              intro j hj
              simp [constantDirectionEliminator, constantMatrix, p, Fin.succ_ne_zero]
      _ = (∑ j, (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) k.succ j) - ∑ j, (1 / p) := by
            rw [Finset.sum_sub_distrib]
      _ = 1 - (m + 1 : ℝ) * (1 / p) := by
            simp [Matrix.one_apply, p]
      _ = 0 := by
            field_simp [hp]
            norm_num [p]
  have hminor :
      ((constantDirectionEliminator (m := m)).submatrix (Fin.succAbove 0) (Fin.succAbove 0)).det
        = 1 / p := by
    rw [show (Fin.succAbove 0 : Fin m → Fin (m + 1)) = Fin.succ by
      funext i
      simp [Fin.succAbove]]
    rw [constantDirectionEliminator_submatrix_eq]
    rw [Matrix.det_one_add_replicateCol_mul_replicateRow]
    simp [dotProduct, p]
    field_simp [hp]
    ring_nf
  have hdet :=
    Matrix.det_eq_sum_row_mul_submatrix_succAbove_succAbove_det
      (M := constantDirectionEliminator (m := m)) 0 0 hrows
  calc
    (constantDirectionEliminator (m := m)).det
        = (∑ j, constantDirectionEliminator (m := m) 0 j) *
            ((constantDirectionEliminator (m := m)).submatrix (Fin.succAbove 0) (Fin.succAbove 0)).det := by
              simpa using hdet
    _ = p * (1 / p) := by
          rw [hminor]
          simp [p]
    _ = 1 := by
          field_simp [hp]

theorem det_add_constantMatrix_eq_sq_card_mul_det_submatrix_of_isSymm_of_rowSum_zero
    (L : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)
    (hLsymm : L.IsSymm)
    (hLrow : ∀ i, (∑ j, L i j) = 0)
    (c : ℝ) :
    (L + constantMatrix (m := m) c).det =
      (((m + 1 : ℕ) : ℝ) ^ 2 * c) * (L.submatrix Fin.succ Fin.succ).det := by
  let p : ℝ := (m + 1 : ℕ)
  let q : ℝ := 1 / p
  have hp : p ≠ 0 := by
    show ((m + 1 : ℕ) : ℝ) ≠ 0
    exact_mod_cast Nat.succ_ne_zero m
  have hLcol : ∀ j, (∑ i, L i j) = 0 := by
    intro j
    calc
      ∑ i, L i j = ∑ i, L j i := by
        refine Finset.sum_congr rfl ?_
        intro i hi
        simpa using (hLsymm.apply i j).symm
      _ = 0 := hLrow j
  have hsumCol : ∀ j, (∑ i, (L + constantMatrix (m := m) c) i j) = p * c := by
    intro j
    calc
      ∑ i, (L + constantMatrix (m := m) c) i j
          = ∑ i, (L i j + c) := by
              refine Finset.sum_congr rfl ?_
              intro i hi
              simp [constantMatrix]
      _ = (∑ i, L i j) + ∑ i, c := by
            rw [Finset.sum_add_distrib]
      _ = p * c := by
            simp [hLcol j, p, mul_comm]
  have hmul :
      constantDirectionEliminator (m := m) * (L + constantMatrix (m := m) c)
        = updateRow L 0 (fun _ => p * c) := by
    ext i j
    obtain rfl | ⟨i, rfl⟩ := i.eq_zero_or_eq_succ
    · calc
        (constantDirectionEliminator (m := m) * (L + constantMatrix (m := m) c)) 0 j
            = ∑ k, (L + constantMatrix (m := m) c) k j := by
                simp [Matrix.mul_apply, constantDirectionEliminator]
        _ = p * c := hsumCol j
        _ = updateRow L 0 (fun _ => p * c) 0 j := by simp
    · calc
        (constantDirectionEliminator (m := m) * (L + constantMatrix (m := m) c)) i.succ j
            = ∑ k, (((1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) i.succ k) - q) *
                (L + constantMatrix (m := m) c) k j := by
                  simp [Matrix.mul_apply, constantDirectionEliminator, constantMatrix, q, p,
                    Fin.succ_ne_zero]
        _ = ∑ k, ((1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) i.succ k *
                (L + constantMatrix (m := m) c) k j -
              q * (L + constantMatrix (m := m) c) k j) := by
                refine Finset.sum_congr rfl ?_
                intro k hk
                ring
        _ = (∑ k, (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) i.succ k *
                (L + constantMatrix (m := m) c) k j) -
              q * ∑ k, (L + constantMatrix (m := m) c) k j := by
                rw [Finset.sum_sub_distrib, Finset.mul_sum]
        _ = (L + constantMatrix (m := m) c) i.succ j - q * (p * c) := by
              rw [hsumCol j]
              simp [Matrix.one_apply]
        _ = L i.succ j := by
              have hqp : q * p = 1 := by
                dsimp [q]
                field_simp [hp]
              calc
                (L + constantMatrix (m := m) c) i.succ j - q * (p * c)
                    = (L i.succ j + c) - ((q * p) * c) := by
                        simp [constantMatrix, mul_assoc]
                _ = L i.succ j := by
                        rw [hqp]
                        ring
        _ = updateRow L 0 (fun _ => p * c) i.succ j := by
              simp
  have hdetUpdate :=
    Matrix.det_eq_sum_row_mul_submatrix_succAbove_succAbove_det
      (M := updateRow L 0 (fun _ => p * c)) 0 0
      (by
        intro i hi
        obtain ⟨k, rfl⟩ := Fin.eq_succ_of_ne_zero hi
        simpa using hLrow k.succ)
  calc
    (L + constantMatrix (m := m) c).det
        = (constantDirectionEliminator (m := m) * (L + constantMatrix (m := m) c)).det := by
            rw [Matrix.det_mul, det_constantDirectionEliminator, one_mul]
    _ = (updateRow L 0 (fun _ => p * c)).det := by rw [hmul]
    _ = (∑ j, updateRow L 0 (fun _ => p * c) 0 j) *
          ((updateRow L 0 (fun _ => p * c)).submatrix (Fin.succAbove 0) (Fin.succAbove 0)).det := by
            simpa using hdetUpdate
    _ = (p * (p * c)) * (L.submatrix Fin.succ Fin.succ).det := by
          rw [show (Fin.succAbove 0 : Fin m → Fin (m + 1)) = Fin.succ by
            funext i
            simp [Fin.succAbove]]
          have hsub :
              (updateRow L 0 (fun _ => p * c)).submatrix Fin.succ Fin.succ = L.submatrix Fin.succ Fin.succ := by
            ext i j
            simp
          rw [hsub]
          simp [p]
    _ = (p ^ 2 * c) * (L.submatrix Fin.succ Fin.succ).det := by
          ring
    _ = (((m + 1 : ℕ) : ℝ) ^ 2 * c) * (L.submatrix Fin.succ Fin.succ).det := by
          simp [p]

theorem trace_mul_diagonal_eq_sum_diag_mul
    (A : Matrix (Fin m) (Fin m) ℝ) (d : Fin m → ℝ) :
    Matrix.trace (A * Matrix.diagonal d) = ∑ i, A i i * d i := by
  rw [Matrix.trace]
  refine Finset.sum_congr rfl ?_
  intro i hi
  calc
    ∑ j, A i j * Matrix.diagonal d j i = A i i * Matrix.diagonal d i i := by
      refine Finset.sum_eq_single i ?_ ?_
      · intro j hj hij
        rw [Matrix.diagonal_apply_ne _ hij]
        simp
      · intro hnot
        exact (hnot (Finset.mem_univ i)).elim
    _ = A i i * d i := by simp

theorem diag_eq_sum_sq_of_isSymm_of_mul_self_eq_self
    (P : Matrix (Fin m) (Fin m) ℝ) (hPsymm : P.IsSymm) (hPidem : P * P = P) (i : Fin m) :
    P i i = ∑ j, (P i j) ^ 2 := by
  calc
    P i i = (P * P) i i := by
      simpa using congrArg (fun M => M i i) hPidem.symm
    _ = ∑ j, (P i j) ^ 2 := by
      simp [Matrix.mul_apply, hPsymm.apply, pow_two]

theorem diag_nonneg_of_isSymm_of_mul_self_eq_self
    (P : Matrix (Fin m) (Fin m) ℝ) (hPsymm : P.IsSymm) (hPidem : P * P = P) (i : Fin m) :
    0 ≤ P i i := by
  rw [diag_eq_sum_sq_of_isSymm_of_mul_self_eq_self P hPsymm hPidem i]
  exact Finset.sum_nonneg fun j _ => sq_nonneg (P i j)

theorem diag_le_one_of_isSymm_of_mul_self_eq_self
    (P : Matrix (Fin m) (Fin m) ℝ) (hPsymm : P.IsSymm) (hPidem : P * P = P) (i : Fin m) :
    P i i ≤ 1 := by
  have hnonneg : 0 ≤ P i i := diag_nonneg_of_isSymm_of_mul_self_eq_self P hPsymm hPidem i
  have hdecomp :
      P i i = (P i i) ^ 2 + Finset.sum (Finset.univ.erase i) (fun j => (P i j) ^ 2) := by
    calc
      P i i = ∑ j, (P i j) ^ 2 :=
        diag_eq_sum_sq_of_isSymm_of_mul_self_eq_self P hPsymm hPidem i
      _ = (P i i) ^ 2 + Finset.sum (Finset.univ.erase i) (fun j => (P i j) ^ 2) := by
            simpa [add_comm] using
              (Finset.add_sum_erase (Finset.univ : Finset (Fin m)) (fun j => (P i j) ^ 2)
                (Finset.mem_univ i)).symm
  have hrest_nonneg : 0 ≤ Finset.sum (Finset.univ.erase i) (fun j => (P i j) ^ 2) := by
    exact Finset.sum_nonneg fun j _ => sq_nonneg (P i j)
  have hsq_le : (P i i) ^ 2 ≤ P i i := by
    linarith
  nlinarith

end

end FerrersBound.LinearAlgebra
