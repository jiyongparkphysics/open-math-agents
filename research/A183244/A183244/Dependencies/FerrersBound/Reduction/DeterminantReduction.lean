import A183244.Dependencies.FerrersBound.Graph.LaplacianBlockForm
import A183244.Dependencies.FerrersBound.LinearAlgebra.StandardFacts
import A183244.Dependencies.FerrersBound.Reduction.CompressedMatrix

set_option autoImplicit false

/-!
# Determinant reduction

This file packages the determinant-reduction layer by combining the
Schur-complement step for the deleted block Laplacian with the
zero-eigenvalue correction

`M = L_X + (n / m) J`

as an honest determinant formula for the deleted `X`-minor of `L_X`.

The outcome is a theorem equivalent to the manuscript's main bound in
determinant form. A later graph-theoretic wrapper can identify the deleted
Laplacian determinant with a spanning-tree count.
-/

open scoped Matrix BigOperators
open Matrix

namespace FerrersBound.Graph

namespace BipartiteData

open FerrersBound.LinearAlgebra

variable {m n : ℕ}

noncomputable section

/-- Delete the first `X`-row and `X`-column from `L_X`. -/
def compressedMatrixMinor (G : BipartiteData (m + 1) n) : Matrix (Fin m) (Fin m) ℝ :=
  G.compressedMatrix.submatrix Fin.succ Fin.succ

/-- Delete the first `X`-row and `X`-column from the block Laplacian. -/
def xDeletedBlockLaplacianMinor (G : BipartiteData (m + 1) n) :
    Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) ℝ :=
  G.blockLaplacianMatrix.submatrix (Sum.elim (fun i : Fin m => Sum.inl i.succ) Sum.inr)
    (Sum.elim (fun i : Fin m => Sum.inl i.succ) Sum.inr)

@[simp]
theorem compressedMatrixMinor_apply (G : BipartiteData (m + 1) n) (i k : Fin m) :
    G.compressedMatrixMinor i k = G.compressedMatrix i.succ k.succ := by
  simp [compressedMatrixMinor]

theorem xDeletedBlockLaplacianMinor_eq_fromBlocks (G : BipartiteData (m + 1) n) :
    G.xDeletedBlockLaplacianMinor =
      Matrix.fromBlocks
        (G.xDegreeMatrix.submatrix Fin.succ Fin.succ)
        (-(G.biadjacencyMatrix.submatrix Fin.succ id))
        (-(G.biadjacencyMatrix.submatrix Fin.succ id)ᵀ)
        G.yDegreeMatrix := by
  ext i j
  rcases i with i | i <;> rcases j with j | j <;>
    simp [xDeletedBlockLaplacianMinor, blockLaplacianMatrix]

def yDegreeFunctionInvertible (G : BipartiteData (m + 1) n) (hY : G.HasPositiveYDegree) :
    Invertible (fun j : Fin n => (G.yDegree j : ℝ)) where
  invOf j := 1 / (G.yDegree j : ℝ)
  invOf_mul_self := by
    funext j
    have hj : (G.yDegree j : ℝ) ≠ 0 := by
      exact_mod_cast Nat.ne_of_gt (hY j)
    change (1 / (G.yDegree j : ℝ)) * (G.yDegree j : ℝ) = 1
    field_simp [hj]
  mul_invOf_self := by
    funext j
    have hj : (G.yDegree j : ℝ) ≠ 0 := by
      exact_mod_cast Nat.ne_of_gt (hY j)
    change (G.yDegree j : ℝ) * (1 / (G.yDegree j : ℝ)) = 1
    field_simp [hj]

theorem det_yDegreeMatrix_eq_prod_yDegrees (G : BipartiteData (m + 1) n) :
    G.yDegreeMatrix.det = ∏ j, (G.yDegree j : ℝ) := by
  simp [yDegreeMatrix, Matrix.det_diagonal]

theorem compressedMatrixMinor_eq_submatrix_xDegreeMatrix_sub_deletedBiadjacency
    (G : BipartiteData (m + 1) n) :
    G.compressedMatrixMinor =
      G.xDegreeMatrix.submatrix Fin.succ Fin.succ -
        (G.biadjacencyMatrix.submatrix Fin.succ id) * G.yDegreeInverseMatrix *
          (G.biadjacencyMatrix.submatrix Fin.succ id)ᵀ := by
  ext i k
  simp [compressedMatrixMinor, compressedMatrix, Matrix.mul_apply]

theorem correctedMatrix_eq_compressedMatrix_add_constantMatrix (G : BipartiteData (m + 1) n) :
    G.correctedMatrix =
      G.compressedMatrix +
        FerrersBound.LinearAlgebra.constantMatrix (m := m) ((n : ℝ) / ((m + 1 : ℕ) : ℝ)) := by
  ext i k
  simp [correctedMatrix, FerrersBound.Reduction.allOnesMatrix,
    FerrersBound.LinearAlgebra.constantMatrix]

theorem rowSum_compressedMatrix_eq_zero (G : BipartiteData (m + 1) n) (i : Fin (m + 1)) :
    (∑ j, G.compressedMatrix i j) = 0 := by
  have h :=
    congrArg (fun v : Fin (m + 1) → ℝ => v i) (G.compressedMatrix_mul_ones_eq_zero)
  simpa [Matrix.mulVec, dotProduct, Matrix.mul_apply] using h

theorem det_xDeletedBlockLaplacianMinor_eq_prod_yDegrees_mul_det_compressedMatrixMinor
    (G : BipartiteData (m + 1) n) (hY : G.HasPositiveYDegree) :
    G.xDeletedBlockLaplacianMinor.det =
      (∏ j, (G.yDegree j : ℝ)) * G.compressedMatrixMinor.det := by
  let D : Matrix (Fin n) (Fin n) ℝ := Matrix.diagonal (fun j : Fin n => (G.yDegree j : ℝ))
  let S : Matrix (Fin m) (Fin n) ℝ := G.biadjacencyMatrix.submatrix Fin.succ id
  letI := G.yDegreeFunctionInvertible hY
  letI : Invertible D := by
    simpa [D] using
      (Matrix.diagonalInvertible (v := fun j : Fin n => (G.yDegree j : ℝ)))
  have hfrom :
      G.xDeletedBlockLaplacianMinor =
        Matrix.fromBlocks
          (G.xDegreeMatrix.submatrix Fin.succ Fin.succ)
          (-S)
          (-Sᵀ)
          D := by
    simpa [D, S, yDegreeMatrix] using G.xDeletedBlockLaplacianMinor_eq_fromBlocks
  have hInv : ⅟ D = G.yDegreeInverseMatrix := by
    calc
      ⅟ D = Matrix.diagonal (⅟ fun j : Fin n => (G.yDegree j : ℝ)) := by
        simpa [D] using
          (Matrix.invOf_diagonal_eq (v := fun j : Fin n => (G.yDegree j : ℝ)))
      _ = Matrix.diagonal (fun j : Fin n => 1 / (G.yDegree j : ℝ)) := by
        rfl
      _ = G.yDegreeInverseMatrix := by
        rfl
  have hschur :
      G.xDegreeMatrix.submatrix Fin.succ Fin.succ - (-S) * ⅟ D * (-Sᵀ) =
        G.compressedMatrixMinor := by
    rw [hInv, G.compressedMatrixMinor_eq_submatrix_xDegreeMatrix_sub_deletedBiadjacency]
    simp [S]
  rw [hfrom, Matrix.det_fromBlocks₂₂]
  rw [hschur]
  simp [D, Matrix.det_diagonal]

theorem det_correctedMatrix_eq_card_mul_det_compressedMatrixMinor
    (G : BipartiteData (m + 1) n) :
    G.correctedMatrix.det = (((m + 1 : ℕ) : ℝ) * n) * G.compressedMatrixMinor.det := by
  have hdet :=
    FerrersBound.LinearAlgebra.det_add_constantMatrix_eq_sq_card_mul_det_submatrix_of_isSymm_of_rowSum_zero
      (L := G.compressedMatrix)
      (hLsymm := G.compressedMatrix_isSymm)
      (hLrow := G.rowSum_compressedMatrix_eq_zero)
      (c := (n : ℝ) / ((m + 1 : ℕ) : ℝ))
  calc
    G.correctedMatrix.det
        = (G.compressedMatrix +
            FerrersBound.LinearAlgebra.constantMatrix (m := m) ((n : ℝ) / ((m + 1 : ℕ) : ℝ))).det := by
              rw [G.correctedMatrix_eq_compressedMatrix_add_constantMatrix]
    _ 
        = ((((m + 1 : ℕ) : ℝ) ^ 2) * (((n : ℝ) / ((m + 1 : ℕ) : ℝ))) *
            G.compressedMatrixMinor.det) := by
              simpa [compressedMatrixMinor, pow_two, mul_assoc] using hdet
    _ = (((m + 1 : ℕ) : ℝ) * n) * G.compressedMatrixMinor.det := by
          have hm : (((m + 1 : ℕ) : ℝ)) ≠ 0 := by
            exact_mod_cast Nat.succ_ne_zero m
          field_simp [hm]

theorem det_xDeletedBlockLaplacianMinor_eq_prod_yDegrees_div_card_mul_det_correctedMatrix
    (G : BipartiteData (m + 1) n) (hY : G.HasPositiveYDegree) (hn : n ≠ 0) :
    G.xDeletedBlockLaplacianMinor.det =
      ((∏ j, (G.yDegree j : ℝ)) / ((((m + 1 : ℕ) : ℝ) * n))) * G.correctedMatrix.det := by
  rw [G.det_xDeletedBlockLaplacianMinor_eq_prod_yDegrees_mul_det_compressedMatrixMinor hY,
    G.det_correctedMatrix_eq_card_mul_det_compressedMatrixMinor]
  have hm : (((m + 1 : ℕ) : ℝ)) ≠ 0 := by
    exact_mod_cast Nat.succ_ne_zero m
  have hnR : (n : ℝ) ≠ 0 := by
    exact_mod_cast hn
  field_simp [hm, hnR]

/-- Cross-multiplied determinant reduction in the manuscript's external shape. -/
theorem card_mul_det_xDeletedBlockLaplacianMinor_eq_prod_yDegrees_mul_det_correctedMatrix
    (G : BipartiteData (m + 1) n) (hY : G.HasPositiveYDegree) :
    ((((m + 1 : ℕ) : ℝ) * n) * G.xDeletedBlockLaplacianMinor.det) =
      (∏ j, (G.yDegree j : ℝ)) * G.correctedMatrix.det := by
  rw [G.det_xDeletedBlockLaplacianMinor_eq_prod_yDegrees_mul_det_compressedMatrixMinor hY,
    G.det_correctedMatrix_eq_card_mul_det_compressedMatrixMinor]
  ring

/-- Determinant-only reduction of the Ferrers bound before the Kirchhoff wrapper. -/
theorem xDeletedBlockLaplacianBound_iff_det_correctedMatrix_le_prod_xDegrees
    (G : BipartiteData (m + 1) n) (hY : G.HasPositiveYDegree) (hn : n ≠ 0) :
    G.xDeletedBlockLaplacianMinor.det ≤
      ((∏ j, (G.yDegree j : ℝ)) / ((((m + 1 : ℕ) : ℝ) * n))) * ∏ i, (G.xDegree i : ℝ)
      ↔
        G.correctedMatrix.det ≤ ∏ i, (G.xDegree i : ℝ) := by
  rw [G.det_xDeletedBlockLaplacianMinor_eq_prod_yDegrees_div_card_mul_det_correctedMatrix hY hn]
  have hm : 0 < (((m + 1 : ℕ) : ℝ) * n) := by
    have hm' : 0 < (((m + 1 : ℕ) : ℝ)) := by
      exact_mod_cast Nat.succ_pos m
    have hn' : 0 < (n : ℝ) := by
      exact_mod_cast Nat.pos_iff_ne_zero.mpr hn
    exact mul_pos hm' hn'
  have hfacPos : 0 < (∏ j, (G.yDegree j : ℝ)) / ((((m + 1 : ℕ) : ℝ) * n)) := by
    have hy : 0 < ∏ j, (G.yDegree j : ℝ) := by
      refine Finset.prod_pos ?_
      intro j hj
      exact_mod_cast hY j
    exact div_pos hy hm
  simpa [mul_assoc, mul_left_comm, mul_comm] using
    (mul_le_mul_iff_right₀ hfacPos :
      ((∏ j, (G.yDegree j : ℝ)) / ((((m + 1 : ℕ) : ℝ) * n))) * G.correctedMatrix.det ≤
        ((∏ j, (G.yDegree j : ℝ)) / ((((m + 1 : ℕ) : ℝ) * n))) * ∏ i, (G.xDegree i : ℝ) ↔
          G.correctedMatrix.det ≤ ∏ i, (G.xDegree i : ℝ))

/-- The determinant reduction theorem suggested in the roadmap and theorem inventory. -/
theorem main_bound_iff_det_correctedMatrix_le_prod_xDegrees
    (G : BipartiteData (m + 1) n) (hY : G.HasPositiveYDegree) :
    ((((m + 1 : ℕ) : ℝ) * n) * G.xDeletedBlockLaplacianMinor.det ≤
        (∏ j, (G.yDegree j : ℝ)) * ∏ i, (G.xDegree i : ℝ))
      ↔
        G.correctedMatrix.det ≤ ∏ i, (G.xDegree i : ℝ) := by
  rw [G.card_mul_det_xDeletedBlockLaplacianMinor_eq_prod_yDegrees_mul_det_correctedMatrix hY]
  have hy : 0 < ∏ j, (G.yDegree j : ℝ) := by
    refine Finset.prod_pos ?_
    intro j hj
    exact_mod_cast hY j
  simpa [mul_assoc, mul_left_comm, mul_comm] using
    (mul_le_mul_iff_right₀ hy :
      (∏ j, (G.yDegree j : ℝ)) * G.correctedMatrix.det ≤
        (∏ j, (G.yDegree j : ℝ)) * ∏ i, (G.xDegree i : ℝ) ↔
          G.correctedMatrix.det ≤ ∏ i, (G.xDegree i : ℝ))

end

end BipartiteData

end FerrersBound.Graph
