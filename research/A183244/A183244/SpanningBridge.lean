import A183244.OrderedTrees
import A183244.WordGraph
import A183244.Dependencies.FerrersBound.Graph.SimpleGraphBridge

namespace OMA.Displacement.AllRows
open Finset FerrersBound.Graph

private theorem pair_adj {s : ℕ} (w : Fin s → Bool) (x y : Vertex w) :
    (wordGraph w).toSimpleGraph.Adj x y ↔ (allowedGraph w).Adj (vertexEquiv w x) (vertexEquiv w y) := by
  rcases x with x|x <;> rcases y with y|y <;>
    simp [allowedGraph,wordGraph,BipartiteData.toSimpleGraph] <;> rfl

private theorem partition_le {s : ℕ} (w : Fin s → Bool) (T : SimpleGraph (Vertex w)) :
    T ≤ (wordGraph w).toSimpleGraph ↔ (vertexEquiv w).simpleGraph T ≤ allowedGraph w := by
  constructor
  · intro h x y hxy
    obtain ⟨a,rfl⟩ := (vertexEquiv w).surjective x
    obtain ⟨b,rfl⟩ := (vertexEquiv w).surjective y
    apply (pair_adj w a b).mp
    apply h
    simpa [Equiv.simpleGraph,SimpleGraph.comap_adj] using hxy
  · intro h x y hxy
    apply (pair_adj w x y).mpr
    apply h
    simpa [Equiv.simpleGraph,SimpleGraph.comap_adj] using hxy

private theorem partition_tree {s : ℕ} (w : Fin s → Bool) (T : SimpleGraph (Vertex w)) :
    T.IsTree ↔ ((vertexEquiv w).simpleGraph T).IsTree :=
  (SimpleGraph.Iso.comap (vertexEquiv w).symm T).isTree_iff.symm

noncomputable def treeRelabel {s : ℕ} (w : Fin s → Bool) :
    (wordGraph w).SpanningTree ≃ OrderedSpanning w := by
  apply (vertexEquiv w).simpleGraph.subtypeEquiv
  intro T
  exact and_congr (partition_le w T) (partition_tree w T)

theorem gesselStanley_eq_graph (s k : ℕ) :
    gesselStanley s k = ∑ w : WithWeight s k, (wordGraph w.val).spanningTreeCount := by
  classical
  unfold gesselStanley
  rw [Nat.card_congr (altDecompose s k).symm, Nat.card_sigma]
  apply sum_congr rfl
  intro w _
  exact Nat.card_congr (treeRelabel w.val).symm

end OMA.Displacement.AllRows
