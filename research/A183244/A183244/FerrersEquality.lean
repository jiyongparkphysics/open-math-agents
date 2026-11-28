import A183244.Dependencies.FerrersBound.Graph.Ferrers
import A183244.Dependencies.FerrersBound.Graph.KirchhoffMatrixTree
import A183244.Dependencies.FerrersBound.Proof.EqualityCase

set_option autoImplicit false

/-! The equality direction of the Ferrers spanning-tree bound, adapted from Ho Boon Suan's FerrersBound. -/

namespace FerrersBound.Proof

open scoped BigOperators

open FerrersBound.Graph

variable {m n : ℕ}

noncomputable section

theorem hasPositiveYDegree_relabel
    (G : BipartiteData m n) (σX : Equiv.Perm (Fin m)) (σY : Equiv.Perm (Fin n))
    (hY : G.HasPositiveYDegree) :
    (G.relabel σX σY).HasPositiveYDegree := by
  intro j
  rw [Graph.BipartiteData.yDegree_relabel]
  exact hY (σY j)

theorem relabel_correctedMatrix_apply
    (G : BipartiteData m n) (σX : Equiv.Perm (Fin m)) (σY : Equiv.Perm (Fin n))
    (i k : Fin m) :
    (G.relabel σX σY).correctedMatrix i k = G.correctedMatrix (σX i) (σX k) := by
  rw [(G.relabel σX σY).correctedMatrix_eq_sum_restoredProj,
    G.correctedMatrix_eq_sum_restoredProj]
  rw [Matrix.sum_apply, Matrix.sum_apply]
  calc
    ∑ j, FerrersBound.Reduction.restoredProj ((G.relabel σX σY).neighborSet j) i k
        = ∑ j, FerrersBound.Reduction.restoredProj (G.neighborSet (σY j)) (σX i) (σX k) := by
            refine Finset.sum_congr rfl ?_
            intro j hj
            have hcardNat :
                ((G.relabel σX σY).neighborSet j).card = (G.neighborSet (σY j)).card := by
              simpa using
                (Graph.BipartiteData.yDegree_relabel (G := G) (σX := σX) (σY := σY) j)
            by_cases hik : i = k
            · subst k
              by_cases hij : G.adj (σX i) (σY j)
              · simp [Graph.BipartiteData.relabel, FerrersBound.Reduction.restoredProj,
                  FerrersBound.Reduction.fluctuationProj, FerrersBound.Reduction.diagIndicator_apply,
                  FerrersBound.Reduction.rankOneAllOnes_apply,
                  FerrersBound.Reduction.indicatorVec, hij]
                exact hcardNat
              · simp [Graph.BipartiteData.relabel, FerrersBound.Reduction.restoredProj,
                  FerrersBound.Reduction.fluctuationProj, FerrersBound.Reduction.diagIndicator_apply,
                  FerrersBound.Reduction.rankOneAllOnes_apply,
                  FerrersBound.Reduction.indicatorVec, hij]
            · have hsik : σX i ≠ σX k := fun hEq => hik (σX.injective hEq)
              by_cases hkj : G.adj (σX k) (σY j)
              · by_cases hij : G.adj (σX i) (σY j)
                · simp [Graph.BipartiteData.relabel, FerrersBound.Reduction.restoredProj,
                    FerrersBound.Reduction.fluctuationProj,
                    FerrersBound.Reduction.diagIndicator_apply,
                    FerrersBound.Reduction.rankOneAllOnes_apply,
                    FerrersBound.Reduction.indicatorVec, hik, hsik, hkj, hij]
                  exact hcardNat
                · simp [Graph.BipartiteData.relabel, FerrersBound.Reduction.restoredProj,
                    FerrersBound.Reduction.fluctuationProj,
                    FerrersBound.Reduction.diagIndicator_apply,
                    FerrersBound.Reduction.rankOneAllOnes_apply,
                    FerrersBound.Reduction.indicatorVec, hik, hsik, hkj, hij]
              · simp [Graph.BipartiteData.relabel, FerrersBound.Reduction.restoredProj,
                  FerrersBound.Reduction.fluctuationProj,
                  FerrersBound.Reduction.diagIndicator_apply,
                  FerrersBound.Reduction.rankOneAllOnes_apply,
                  FerrersBound.Reduction.indicatorVec, hik, hsik, hkj]
    _ = ∑ j, FerrersBound.Reduction.restoredProj (G.neighborSet j) (σX i) (σX k) := by
          exact Fintype.sum_equiv σY
            (fun j => FerrersBound.Reduction.restoredProj (G.neighborSet (σY j)) (σX i) (σX k))
            (fun j => FerrersBound.Reduction.restoredProj (G.neighborSet j) (σX i) (σX k))
            (fun _ => rfl)

theorem det_correctedMatrix_relabel_eq
    (G : BipartiteData m n) (σX : Equiv.Perm (Fin m)) (σY : Equiv.Perm (Fin n)) :
    (G.relabel σX σY).correctedMatrix.det = G.correctedMatrix.det := by
  have hmat :
      (G.relabel σX σY).correctedMatrix = G.correctedMatrix.reindex σX.symm σX.symm := by
    ext i k
    simp [Matrix.reindex_apply, relabel_correctedMatrix_apply]
  rw [hmat]
  exact Matrix.det_reindex_self σX.symm G.correctedMatrix

theorem prod_xDegree_relabel_eq
    (G : BipartiteData m n) (σX : Equiv.Perm (Fin m)) (σY : Equiv.Perm (Fin n)) :
    ∏ i, (((G.relabel σX σY).xDegree i : ℕ) : ℝ) = ∏ i, (G.xDegree i : ℝ) := by
  calc
    ∏ i, (((G.relabel σX σY).xDegree i : ℕ) : ℝ) = ∏ i, (G.xDegree (σX i) : ℝ) := by
          refine Finset.prod_congr rfl ?_
          intro i hi
          exact congrArg (fun t : ℕ => (t : ℝ))
            (Graph.BipartiteData.xDegree_relabel (G := G) (σX := σX) (σY := σY) i)
    _ = ∏ i, (G.xDegree i : ℝ) := by
          have hperm :
              (∏ i, (G.xDegree i : ℝ)) = ∏ i, (G.xDegree (σX i) : ℝ) := by
            exact Fintype.prod_equiv σX.symm
              (fun i => (G.xDegree i : ℝ))
              (fun i => (G.xDegree (σX i) : ℝ))
              (fun i => by simp)
          exact hperm.symm

theorem prod_yDegree_relabel_eq
    (G : BipartiteData m n) (σX : Equiv.Perm (Fin m)) (σY : Equiv.Perm (Fin n)) :
    ∏ j, (((G.relabel σX σY).yDegree j : ℕ) : ℝ) = ∏ j, (G.yDegree j : ℝ) := by
  calc
    ∏ j, (((G.relabel σX σY).yDegree j : ℕ) : ℝ) = ∏ j, (G.yDegree (σY j) : ℝ) := by
          refine Finset.prod_congr rfl ?_
          intro j hj
          exact congrArg (fun t : ℕ => (t : ℝ))
            (Graph.BipartiteData.yDegree_relabel (G := G) (σX := σX) (σY := σY) j)
    _ = ∏ j, (G.yDegree j : ℝ) := by
          have hperm :
              (∏ j, (G.yDegree j : ℝ)) = ∏ j, (G.yDegree (σY j) : ℝ) := by
            exact Fintype.prod_equiv σY.symm
              (fun j => (G.yDegree j : ℝ))
              (fun j => (G.yDegree (σY j) : ℝ))
              (fun j => by simp)
          exact hperm.symm

theorem isFerrers_implies_det_correctedMatrix_eq_prod_xDegrees
    (G : BipartiteData (m + 1) n) (hFerrers : G.IsFerrers) (hY : G.HasPositiveYDegree) :
    G.correctedMatrix.det = ∏ i, (G.xDegree i : ℝ) := by
  rcases hFerrers with ⟨σX, σY, hOrd⟩
  let H : BipartiteData (m + 1) n := G.relabel σX σY
  have hHY : H.HasPositiveYDegree := hasPositiveYDegree_relabel G σX σY hY
  have hH :
      H.correctedMatrix.det = ∏ i, (H.xDegree i : ℝ) :=
    isFerrersInCurrentOrder_implies_det_correctedMatrix_eq_prod_xDegrees
      (m := m) (G := H) hOrd hHY
  calc
    G.correctedMatrix.det = H.correctedMatrix.det := by
          symm
          simpa [H] using det_correctedMatrix_relabel_eq (G := G) (σX := σX) (σY := σY)
    _ = ∏ i, (H.xDegree i : ℝ) := hH
    _ = ∏ i, (G.xDegree i : ℝ) := by
          simpa [H] using prod_xDegree_relabel_eq (G := G) (σX := σX) (σY := σY)

theorem algebraicSpanningTreeCount_eq_xDeletedBlockLaplacianMinor_det
    (G : BipartiteData (m + 1) n) :
    G.algebraicSpanningTreeCount = G.xDeletedBlockLaplacianMinor.det := by
  rw [Graph.BipartiteData.algebraicSpanningTreeCount, Graph.BipartiteData.kirchhoffCofactor]
  rw [G.toSimpleGraph_lapMatrix_eq_blockLaplacianMatrix]
  rfl

/-- Ferrers graphs attain equality in the connected determinant-form bound. -/
theorem isFerrers_implies_eq_case
    (G : BipartiteData (m + 1) n) (hFerrers : G.IsFerrers) (hY : G.HasPositiveYDegree) :
    ((((m + 1 : ℕ) : ℝ) * n) * G.xDeletedBlockLaplacianMinor.det =
      (∏ j, (G.yDegree j : ℝ)) * ∏ i, (G.xDegree i : ℝ)) := by
  calc
    ((((m + 1 : ℕ) : ℝ) * n) * G.xDeletedBlockLaplacianMinor.det)
        = (∏ j, (G.yDegree j : ℝ)) * G.correctedMatrix.det :=
          G.card_mul_det_xDeletedBlockLaplacianMinor_eq_prod_yDegrees_mul_det_correctedMatrix hY
    _ = (∏ j, (G.yDegree j : ℝ)) * ∏ i, (G.xDegree i : ℝ) := by
          rw [isFerrers_implies_det_correctedMatrix_eq_prod_xDegrees G hFerrers hY]

/-- Ferrers graphs attain equality in the connected algebraic-count bound. -/
theorem isFerrers_implies_eq_case_algebraic
    (G : BipartiteData (m + 1) n) (hFerrers : G.IsFerrers) (hY : G.HasPositiveYDegree) :
    ((((m + 1 : ℕ) : ℝ) * n) * G.algebraicSpanningTreeCount =
      (∏ j, (G.yDegree j : ℝ)) * ∏ i, (G.xDegree i : ℝ)) := by
  simpa [algebraicSpanningTreeCount_eq_xDeletedBlockLaplacianMinor_det (G := G)] using
    isFerrers_implies_eq_case G hFerrers hY

end
end FerrersBound.Proof

namespace FerrersBound
open scoped BigOperators

/-- The equality direction of the Ferrers spanning-tree theorem, with natural-number counts. -/
theorem ferrers_eq {m n : ℕ} (G : Graph.BipartiteData (m+1) n)
    (hF : G.IsFerrers) (hY : G.HasPositiveYDegree) :
    (m+1)*n*G.spanningTreeCount = (∏ j, G.yDegree j)*(∏ i, G.xDegree i) := by
  have h := Proof.isFerrers_implies_eq_case_algebraic G hF hY
  rw [Graph.BipartiteData.algebraicSpanningTreeCount_eq_spanningTreeCount] at h
  exact_mod_cast h

end FerrersBound
