import A183244.Dependencies.FerrersBound.Graph.SimpleGraphBridge
import A183244.Dependencies.FerrersBound.Graph.KirchhoffMatrixTreeCore
import Mathlib.Data.Fin.SuccPred
import Mathlib.LinearAlgebra.Matrix.Reindex
import Mathlib.Logic.Equiv.Set

set_option autoImplicit false

/-!
# Kirchhoff matrix-tree bridge

This file connects the generic `SimpleGraph` matrix-tree theorem to the
Ferrers-bound project's bundled `BipartiteData` graph wrapper.
-/

namespace FerrersBound.Graph

namespace BipartiteData

variable {m n : ℕ}

noncomputable section

/-- The deleted first `X`-vertex in the Ferrers project. -/
abbrev deleteFirstXVertex : Fin (m + 1) ⊕ Fin n :=
  Sum.inl 0

/-- Reindex the deleted-vertex subtype by the project's preferred
`Fin m ⊕ Fin n` indexing. -/
noncomputable def deleteFirstXEquiv (G : BipartiteData (m + 1) n) :
    G.toSimpleGraph.DelVert deleteFirstXVertex ≃ Fin m ⊕ Fin n where
  toFun
    | ⟨Sum.inl i, hv⟩ =>
        if hi : i = 0 then
          False.elim <| hv <| by simp [deleteFirstXVertex, hi]
        else
          Sum.inl (i.pred hi)
    | ⟨Sum.inr j, _hv⟩ => Sum.inr j
  invFun v :=
    ⟨deleteFirstXEmbedding (m := m) (n := n) v, by
      cases v with
      | inl i => simp [deleteFirstXVertex, deleteFirstXEmbedding]
      | inr j => simp [deleteFirstXVertex, deleteFirstXEmbedding]⟩
  left_inv v := by
    rcases v with ⟨w, hw⟩
    cases w with
    | inl i =>
        have hi : i ≠ 0 := by
          intro h0
          exact hw (by simp [deleteFirstXVertex, h0])
        apply Subtype.ext
        simp [deleteFirstXEmbedding, hi, Fin.succ_pred]
    | inr j =>
        rfl
  right_inv v := by
    cases v with
    | inl i =>
        simp [deleteFirstXEmbedding]
    | inr j =>
        rfl

@[simp]
theorem deleteFirstXEquiv_symm_apply_coe (G : BipartiteData (m + 1) n) (v : Fin m ⊕ Fin n) :
    (((G.deleteFirstXEquiv).symm v : G.toSimpleGraph.DelVert deleteFirstXVertex) :
      Fin (m + 1) ⊕ Fin n) =
      deleteFirstXEmbedding (m := m) (n := n) v := by
  cases v <;> rfl

/-- The project's algebraic deleted cofactor agrees with the generic reduced
Laplacian determinant at the deleted first `X`-vertex. -/
theorem det_reducedLaplacian_eq_kirchhoffCofactor (G : BipartiteData (m + 1) n) :
    (G.toSimpleGraph.reducedLaplacian ℝ deleteFirstXVertex).det = G.kirchhoffCofactor := by
  let e := G.deleteFirstXEquiv
  have hmat :
      Matrix.reindex e e
        (G.toSimpleGraph.reducedLaplacian ℝ deleteFirstXVertex) =
          (G.toSimpleGraph.lapMatrix ℝ).submatrix
            (deleteFirstXEmbedding (m := m) (n := n))
            (deleteFirstXEmbedding (m := m) (n := n)) := by
    ext u v
    simp [SimpleGraph.reducedLaplacian, e]
  calc
    (G.toSimpleGraph.reducedLaplacian ℝ deleteFirstXVertex).det
        = (Matrix.reindex e e
            (G.toSimpleGraph.reducedLaplacian ℝ deleteFirstXVertex)).det := by
              symm
              exact Matrix.det_reindex_self e
                (G.toSimpleGraph.reducedLaplacian ℝ deleteFirstXVertex)
    _ = ((G.toSimpleGraph.lapMatrix ℝ).submatrix
          (deleteFirstXEmbedding (m := m) (n := n))
          (deleteFirstXEmbedding (m := m) (n := n))).det := by
            rw [hmat]
    _ = G.kirchhoffCofactor := by
          rw [kirchhoffCofactor]

/-- The generic `SimpleGraph` spanning-tree count agrees definitionally with the
project's existing bundled count. -/
@[simp]
theorem toSimpleGraph_spanningTreeCount_eq (G : BipartiteData m n) :
    G.toSimpleGraph.spanningTreeCount = G.spanningTreeCount := rfl

/-- The current algebraic count equals the genuine combinatorial spanning-tree count. -/
theorem algebraicSpanningTreeCount_eq_spanningTreeCount (G : BipartiteData (m + 1) n) :
    G.algebraicSpanningTreeCount = (G.spanningTreeCount : ℝ) := by
  rw [algebraicSpanningTreeCount]
  rw [← G.det_reducedLaplacian_eq_kirchhoffCofactor]
  rw [SimpleGraph.kirchhoff_matrix_tree (G := G.toSimpleGraph) (q := deleteFirstXVertex)]
  rw [G.toSimpleGraph_spanningTreeCount_eq]

end

end BipartiteData

end FerrersBound.Graph
