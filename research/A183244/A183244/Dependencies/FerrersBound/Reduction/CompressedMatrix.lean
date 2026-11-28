import A183244.Dependencies.FerrersBound.Graph.BipartiteData
import A183244.Dependencies.FerrersBound.Graph.LaplacianBlockForm
import A183244.Dependencies.FerrersBound.Reduction.NeighborhoodMatrices
import Mathlib.Analysis.Matrix.Order
import Mathlib.LinearAlgebra.Matrix.ToLin

set_option autoImplicit false

/-!
# The compressed matrix layer

This file introduces the `X`-side compressed matrix

`L_X = A - B C⁻¹ Bᵀ`

and the corrected matrix

`M = L_X + (n / m) J`.

The main result proved here is the manuscript's first structural identity
`L_X = ∑ P_{T_j}`.
-/

open scoped BigOperators
open Matrix
open FerrersBound.Reduction

namespace FerrersBound.Graph

namespace BipartiteData

variable {m n : ℕ}

noncomputable section

/-- The compressed matrix `L_X = A - B C⁻¹ Bᵀ`. -/
def compressedMatrix (G : BipartiteData m n) : Matrix (Fin m) (Fin m) ℝ :=
  G.xDegreeMatrix - G.biadjacencyMatrix * G.yDegreeInverseMatrix * G.biadjacencyMatrixᵀ

/-- The corrected matrix `M = L_X + (n / m) J`. -/
def correctedMatrix (G : BipartiteData m n) : Matrix (Fin m) (Fin m) ℝ :=
  G.compressedMatrix + ((n : ℝ) / (m : ℝ)) • allOnesMatrix

theorem xDegreeMatrix_eq_sum_diagIndicator (G : BipartiteData m n) :
    G.xDegreeMatrix = ∑ j, diagIndicator (G.neighborSet j) := by
  ext i k
  rw [Matrix.sum_apply]
  by_cases hik : i = k
  · subst k
    calc
      G.xDegreeMatrix i i = (G.xDegree i : ℝ) := by
        simp [xDegreeMatrix]
      _ = (G.neighborFiber i).sum (fun _ => (1 : ℝ)) := by
        rw [xDegree]
        simpa only [Nat.cast_sum, Nat.cast_one] using
          congrArg (fun k : ℕ => (k : ℝ)) (Finset.card_eq_sum_ones (G.neighborFiber i))
      _ = ∑ j, if G.adj i j then (1 : ℝ) else 0 := by
        rw [neighborFiber, Finset.bipartiteAbove, Finset.sum_filter]
      _ = ∑ j, diagIndicator (G.neighborSet j) i i := by
        simp [diagIndicator, indicatorVec, mem_neighborSet_iff]
  · calc
      G.xDegreeMatrix i k = 0 := by
        simp [xDegreeMatrix, hik]
      _ = ∑ j, diagIndicator (G.neighborSet j) i k := by
        simp [diagIndicator, hik]

@[simp]
theorem biadjacencyMatrix_mul_yDegreeInverseMatrix_apply (G : BipartiteData m n)
    (i : Fin m) (j : Fin n) :
    (G.biadjacencyMatrix * G.yDegreeInverseMatrix) i j =
      G.biadjacencyMatrix i j * (1 / (G.yDegree j : ℝ)) := by
  simp [yDegreeInverseMatrix]

theorem biadjacency_mul_yDegreeInverse_mul_transpose_eq_sum_rankOneAllOnes
    (G : BipartiteData m n) :
    G.biadjacencyMatrix * G.yDegreeInverseMatrix * G.biadjacencyMatrixᵀ =
      ∑ j, (1 / (G.yDegree j : ℝ)) • rankOneAllOnes (G.neighborSet j) := by
  ext i k
  calc
    (G.biadjacencyMatrix * G.yDegreeInverseMatrix * G.biadjacencyMatrixᵀ) i k
        = ∑ j, ((G.biadjacencyMatrix * G.yDegreeInverseMatrix) i j) * G.biadjacencyMatrixᵀ j k := by
          simp [Matrix.mul_apply]
    _ = ∑ j, (G.biadjacencyMatrix i j * (1 / (G.yDegree j : ℝ))) * G.biadjacencyMatrixᵀ j k := by
          simp [biadjacencyMatrix_mul_yDegreeInverseMatrix_apply]
    _ = ∑ j,
          (1 / (G.yDegree j : ℝ)) *
            (indicatorVec (G.neighborSet j) i * indicatorVec (G.neighborSet j) k) := by
          refine Finset.sum_congr rfl ?_
          intro j hj
          simp [biadjacencyMatrix, indicatorVec, mem_neighborSet_iff]
    _ = (∑ j, (1 / (G.yDegree j : ℝ)) • rankOneAllOnes (G.neighborSet j)) i k := by
          rw [Matrix.sum_apply]
          simp [rankOneAllOnes, smul_eq_mul, mul_comm]

theorem compressedMatrix_eq_sum_fluctuationProj (G : BipartiteData m n) :
    G.compressedMatrix = ∑ j, fluctuationProj (G.neighborSet j) := by
  rw [compressedMatrix, G.xDegreeMatrix_eq_sum_diagIndicator,
    G.biadjacency_mul_yDegreeInverse_mul_transpose_eq_sum_rankOneAllOnes,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl ?_
  intro j hj
  simp [fluctuationProj]

theorem compressedMatrix_isSymm (G : BipartiteData m n) :
    G.compressedMatrix.IsSymm := by
  rw [G.compressedMatrix_eq_sum_fluctuationProj]
  refine Matrix.IsSymm.ext ?_
  intro i k
  rw [Matrix.sum_apply, Matrix.sum_apply]
  refine Finset.sum_congr rfl ?_
  intro j hj
  simpa using (fluctuationProj_isSymm (G.neighborSet j)).apply i k

theorem compressedMatrix_isPosSemidef (G : BipartiteData m n) :
    G.compressedMatrix.PosSemidef := by
  rw [G.compressedMatrix_eq_sum_fluctuationProj]
  simpa using Matrix.posSemidef_sum (s := (Finset.univ : Finset (Fin n)))
    (x := fun j : Fin n => fluctuationProj (G.neighborSet j))
    (h := fun j _ => fluctuationProj_posSemidef (G.neighborSet j))

@[simp]
theorem compressedMatrix_mul_allOnesMatrix (G : BipartiteData m n) :
    G.compressedMatrix * allOnesMatrix = 0 := by
  rw [G.compressedMatrix_eq_sum_fluctuationProj, Finset.sum_mul]
  refine Finset.sum_eq_zero ?_
  intro j hj
  exact fluctuationProj_mul_allOnesMatrix (T := G.neighborSet j)

@[simp]
theorem allOnesMatrix_mul_compressedMatrix (G : BipartiteData m n) :
    allOnesMatrix * G.compressedMatrix = 0 := by
  rw [G.compressedMatrix_eq_sum_fluctuationProj, Finset.mul_sum]
  refine Finset.sum_eq_zero ?_
  intro j hj
  exact allOnesMatrix_mul_fluctuationProj (T := G.neighborSet j)

@[simp]
theorem compressedMatrix_mul_ones_eq_zero (G : BipartiteData m n) :
    G.compressedMatrix *ᵥ (1 : Fin m → ℝ) = 0 := by
  ext i
  have h :=
    congrArg (fun M : Matrix (Fin m) (Fin m) ℝ => M i i)
      (G.compressedMatrix_mul_allOnesMatrix)
  simpa [Matrix.mulVec, dotProduct, Matrix.mul_apply, allOnesMatrix] using h

theorem fluctuationProj_mulVec_eq_zero_of_compressedMatrix_mulVec_eq_zero
    (G : BipartiteData m n) {u : Fin m → ℝ} (hu : G.compressedMatrix *ᵥ u = 0) (j : Fin n) :
    fluctuationProj (G.neighborSet j) *ᵥ u = 0 := by
  have hsum :
      ∑ k, star u ⬝ᵥ (fluctuationProj (G.neighborSet k) *ᵥ u) = 0 := by
    calc
      ∑ k, star u ⬝ᵥ (fluctuationProj (G.neighborSet k) *ᵥ u)
          = ∑ k, ∑ x, u x * (fluctuationProj (G.neighborSet k) *ᵥ u) x := by
              simp [dotProduct]
      _ = ∑ x, ∑ k, u x * (fluctuationProj (G.neighborSet k) *ᵥ u) x := by
            rw [Finset.sum_comm]
      _ = ∑ x, u x * ∑ k, (fluctuationProj (G.neighborSet k) *ᵥ u) x := by
            refine Finset.sum_congr rfl ?_
            intro x hx
            rw [Finset.mul_sum]
      _ = ∑ x, u x * (((∑ k, fluctuationProj (G.neighborSet k)) *ᵥ u) x) := by
            refine Finset.sum_congr rfl ?_
            intro x hx
            congr 1
            calc
              ∑ k, (fluctuationProj (G.neighborSet k) *ᵥ u) x
                  = ∑ k, ∑ y, fluctuationProj (G.neighborSet k) x y * u y := by
                      simp [Matrix.mulVec, dotProduct]
              _ = ∑ y, ∑ k, fluctuationProj (G.neighborSet k) x y * u y := by
                    rw [Finset.sum_comm]
              _ = ∑ y, (∑ k, fluctuationProj (G.neighborSet k) x y) * u y := by
                    refine Finset.sum_congr rfl ?_
                    intro y hy
                    rw [Finset.sum_mul]
              _ = (((∑ k, fluctuationProj (G.neighborSet k)) *ᵥ u) x) := by
                    simp [Matrix.mulVec, dotProduct, Matrix.sum_apply]
      _ = star u ⬝ᵥ ((∑ k, fluctuationProj (G.neighborSet k)) *ᵥ u) := by
            simp [dotProduct]
      _ = star u ⬝ᵥ (G.compressedMatrix *ᵥ u) := by
            rw [← G.compressedMatrix_eq_sum_fluctuationProj]
      _ = 0 := by
            simp [hu]
  have hterm :
      star u ⬝ᵥ (fluctuationProj (G.neighborSet j) *ᵥ u) = 0 := by
    refine (Finset.sum_eq_zero_iff_of_nonneg ?_).1 hsum j (by simp)
    intro k hk
    exact (fluctuationProj_posSemidef (G.neighborSet k)).dotProduct_mulVec_nonneg u
  exact ((fluctuationProj_posSemidef (G.neighborSet j)).dotProduct_mulVec_zero_iff u).1 hterm

theorem eq_of_xStep_of_compressedMatrix_mulVec_eq_zero
    (G : BipartiteData m n) {u : Fin m → ℝ} (hu : G.compressedMatrix *ᵥ u = 0)
    {i k : Fin m} (hstep : G.XStep i k) :
    u i = u k := by
  rcases G.xStep_nonempty_neighborSet hstep with ⟨j, hi, hk⟩
  exact eq_of_mem_of_fluctuationProj_mulVec_eq_zero
    (T := G.neighborSet j) hi hk
    (G.fluctuationProj_mulVec_eq_zero_of_compressedMatrix_mulVec_eq_zero hu j)

theorem eq_of_xReachable_of_compressedMatrix_mulVec_eq_zero
    (G : BipartiteData m n) {u : Fin m → ℝ}
    (hu : G.compressedMatrix *ᵥ u = 0) {i k : Fin m}
    (hik : Relation.ReflTransGen G.XStep i k) :
    u i = u k := by
  induction hik with
  | refl =>
      rfl
  | @tail b c hab hbc ih =>
      exact ih.trans (G.eq_of_xStep_of_compressedMatrix_mulVec_eq_zero hu hbc)

theorem ker_compressedMatrix_eq_span_ones_of_xConnected
    (G : BipartiteData m n) (hX : G.XConnected) :
    LinearMap.ker G.compressedMatrix.mulVecLin =
      Submodule.span ℝ ({(1 : Fin m → ℝ)} : Set (Fin m → ℝ)) := by
  ext u
  simp only [LinearMap.mem_ker, Matrix.mulVecLin_apply]
  constructor
  · intro hu
    by_cases hm : m = 0
    · subst hm
      have hu1 : u = (1 : Fin 0 → ℝ) := by
        funext i
        exact Fin.elim0 i
      rw [hu1]
      exact Submodule.subset_span (by simp)
    · let i0 : Fin m := ⟨0, Nat.pos_of_ne_zero hm⟩
      have hconst : ∀ i : Fin m, u i = u i0 := by
        intro i
        exact G.eq_of_xReachable_of_compressedMatrix_mulVec_eq_zero hu (hX i i0)
      refine Submodule.mem_span_singleton.2 ⟨u i0, ?_⟩
      funext i
      simp [hconst i]
  · intro hu
    rcases Submodule.mem_span_singleton.1 hu with ⟨c, rfl⟩
    change G.compressedMatrix *ᵥ (c • (1 : Fin m → ℝ)) = 0
    rw [Matrix.mulVec_smul, G.compressedMatrix_mul_ones_eq_zero]
    simp

theorem ker_compressedMatrix_eq_span_ones
    (G : BipartiteData m n) (hG : G.Connected) :
    LinearMap.ker G.compressedMatrix.mulVecLin =
      Submodule.span ℝ ({(1 : Fin m → ℝ)} : Set (Fin m → ℝ)) :=
  G.ker_compressedMatrix_eq_span_ones_of_xConnected hG.2

end

end BipartiteData

end FerrersBound.Graph
