import A183244.Dependencies.FerrersBound.Graph.BipartiteData
import Mathlib.Data.Matrix.Block
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Symmetric

set_option autoImplicit false

/-!
# Laplacian block form

This file packages the graph-side matrices attached to a bundled bipartite graph:

- the biadjacency matrix `B`
- the degree matrices `A` and `C`
- the inverse-degree matrix on the `Y`-side
- the block Laplacian matrix
-/

open Matrix

namespace FerrersBound.Graph

namespace BipartiteData

variable {m n : ℕ}

noncomputable section

/-- The real biadjacency matrix of a bipartite graph. -/
def biadjacencyMatrix (G : BipartiteData m n) : Matrix (Fin m) (Fin n) ℝ :=
  Matrix.of fun i j => if G.adj i j then 1 else 0

/-- The diagonal degree matrix on the `X`-side. -/
def xDegreeMatrix (G : BipartiteData m n) : Matrix (Fin m) (Fin m) ℝ :=
  Matrix.diagonal fun i => (G.xDegree i : ℝ)

/-- The diagonal degree matrix on the `Y`-side. -/
def yDegreeMatrix (G : BipartiteData m n) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.diagonal fun j => (G.yDegree j : ℝ)

/-- The diagonal matrix with entries `1 / deg(y_j)`. -/
def yDegreeInverseMatrix (G : BipartiteData m n) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.diagonal fun j => 1 / (G.yDegree j : ℝ)

/-- The all-ones matrix on the `X`-side. -/
def xAllOnesMatrix : Matrix (Fin m) (Fin m) ℝ :=
  Matrix.of fun _ _ => 1

/-- The block Laplacian matrix of the associated bipartite graph. -/
def blockLaplacianMatrix (G : BipartiteData m n) : Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) ℝ :=
  Matrix.fromBlocks G.xDegreeMatrix (-G.biadjacencyMatrix) (-G.biadjacencyMatrixᵀ) G.yDegreeMatrix

@[simp]
theorem biadjacencyMatrix_apply (G : BipartiteData m n) (i : Fin m) (j : Fin n) :
    G.biadjacencyMatrix i j = if G.adj i j then 1 else 0 := by
  simp [biadjacencyMatrix]

@[simp]
theorem xDegreeMatrix_apply (G : BipartiteData m n) (i k : Fin m) :
    G.xDegreeMatrix i k = if i = k then (G.xDegree i : ℝ) else 0 := by
  by_cases hik : i = k <;> simp [xDegreeMatrix, hik]

@[simp]
theorem yDegreeMatrix_apply (G : BipartiteData m n) (j l : Fin n) :
    G.yDegreeMatrix j l = if j = l then (G.yDegree j : ℝ) else 0 := by
  by_cases hjl : j = l <;> simp [yDegreeMatrix, hjl]

@[simp]
theorem yDegreeInverseMatrix_apply (G : BipartiteData m n) (j l : Fin n) :
    G.yDegreeInverseMatrix j l = if j = l then 1 / (G.yDegree j : ℝ) else 0 := by
  by_cases hjl : j = l <;> simp [yDegreeInverseMatrix, hjl]

@[simp]
theorem xAllOnesMatrix_apply (i k : Fin m) :
    xAllOnesMatrix (m := m) i k = 1 := by
  simp [xAllOnesMatrix]

@[simp]
theorem biadjacencyMatrix_transpose_apply (G : BipartiteData m n) (j : Fin n) (i : Fin m) :
    G.biadjacencyMatrixᵀ j i = if G.adj i j then 1 else 0 := by
  simp [biadjacencyMatrix]

@[simp]
theorem blockLaplacianMatrix_apply_inl_inl (G : BipartiteData m n) (i k : Fin m) :
    G.blockLaplacianMatrix (Sum.inl i) (Sum.inl k) = G.xDegreeMatrix i k := by
  simp [blockLaplacianMatrix]

@[simp]
theorem blockLaplacianMatrix_apply_inl_inr (G : BipartiteData m n) (i : Fin m) (j : Fin n) :
    G.blockLaplacianMatrix (Sum.inl i) (Sum.inr j) = -G.biadjacencyMatrix i j := by
  simp [blockLaplacianMatrix]

@[simp]
theorem blockLaplacianMatrix_apply_inr_inl (G : BipartiteData m n) (j : Fin n) (i : Fin m) :
    G.blockLaplacianMatrix (Sum.inr j) (Sum.inl i) = -G.biadjacencyMatrixᵀ j i := by
  simp [blockLaplacianMatrix]

@[simp]
theorem blockLaplacianMatrix_apply_inr_inr (G : BipartiteData m n) (j l : Fin n) :
    G.blockLaplacianMatrix (Sum.inr j) (Sum.inr l) = G.yDegreeMatrix j l := by
  simp [blockLaplacianMatrix]

theorem xDegreeMatrix_isSymm (G : BipartiteData m n) :
    G.xDegreeMatrix.IsSymm := by
  simp [xDegreeMatrix]

theorem yDegreeMatrix_isSymm (G : BipartiteData m n) :
    G.yDegreeMatrix.IsSymm := by
  simp [yDegreeMatrix]

theorem xAllOnesMatrix_isSymm :
    (xAllOnesMatrix (m := m)).IsSymm := by
  refine Matrix.IsSymm.ext ?_
  intro i k
  simp [xAllOnesMatrix]

theorem blockLaplacianMatrix_isSymm (G : BipartiteData m n) :
    G.blockLaplacianMatrix.IsSymm := by
  simpa [blockLaplacianMatrix] using
    Matrix.IsSymm.fromBlocks (G.xDegreeMatrix_isSymm) (by simp) (G.yDegreeMatrix_isSymm)

end

end BipartiteData

end FerrersBound.Graph
