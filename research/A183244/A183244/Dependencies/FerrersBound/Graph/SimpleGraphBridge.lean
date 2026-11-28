import A183244.Dependencies.FerrersBound.Graph.LaplacianBlockForm
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.LapMatrix
import Mathlib.Data.Fin.Embedding

set_option autoImplicit false

/-!
# Simple-graph bridge

This file packages the graph-theoretic wrapper around the bundled bipartite data:

- the associated simple graph on `Fin m ⊕ Fin n`
- the combinatorial type of spanning trees
- the fixed deleted Laplacian cofactor used by Kirchhoff's theorem

The actual matrix-tree theorem bridge is still separate. This file only aligns
the project-local block Laplacian with the standard `SimpleGraph.lapMatrix`
interface and exposes the finite spanning-tree count on the same vertex set.
-/

namespace FerrersBound.Graph

namespace BipartiteData

open scoped Matrix
open Matrix

variable {m n : ℕ}

noncomputable section

private def sumInlEmbedding : Fin m ↪ Fin m ⊕ Fin n where
  toFun := Sum.inl
  inj' := by
    intro i k h
    cases h
    rfl

private def sumInrEmbedding : Fin n ↪ Fin m ⊕ Fin n where
  toFun := Sum.inr
  inj' := by
    intro j l h
    cases h
    rfl

/-- The simple graph underlying the bipartite data. -/
def toSimpleGraph (G : BipartiteData m n) : SimpleGraph (Fin m ⊕ Fin n) where
  Adj u v :=
    match u, v with
    | Sum.inl i, Sum.inr j => G.adj i j
    | Sum.inr j, Sum.inl i => G.adj i j
    | _, _ => False
  symm := by
    constructor
    intro u v
    cases u <;> cases v <;> simp
  loopless := by
    refine ⟨?_⟩
    intro u
    cases u <;> simp

instance (G : BipartiteData m n) : DecidableRel G.toSimpleGraph.Adj := by
  intro u v
  cases u with
  | inl i =>
      cases v with
      | inl k => exact isFalse (by simp [toSimpleGraph])
      | inr j => simpa [toSimpleGraph] using (G.decAdj i j)
  | inr j =>
      cases v with
      | inl i => simpa [toSimpleGraph] using (G.decAdj i j)
      | inr l => exact isFalse (by simp [toSimpleGraph])

@[simp]
theorem toSimpleGraph_adj_inl_inr_iff (G : BipartiteData m n) (i : Fin m) (j : Fin n) :
    G.toSimpleGraph.Adj (Sum.inl i) (Sum.inr j) ↔ G.adj i j := Iff.rfl

@[simp]
theorem toSimpleGraph_adj_inr_inl_iff (G : BipartiteData m n) (j : Fin n) (i : Fin m) :
    G.toSimpleGraph.Adj (Sum.inr j) (Sum.inl i) ↔ G.adj i j := Iff.rfl

@[simp]
theorem toSimpleGraph_not_adj_inl_inl (G : BipartiteData m n) (i k : Fin m) :
    ¬ G.toSimpleGraph.Adj (Sum.inl i) (Sum.inl k) := by
  simp [toSimpleGraph]

@[simp]
theorem toSimpleGraph_not_adj_inr_inr (G : BipartiteData m n) (j l : Fin n) :
    ¬ G.toSimpleGraph.Adj (Sum.inr j) (Sum.inr l) := by
  simp [toSimpleGraph]

@[simp]
theorem toSimpleGraph_neighborFinset_inl (G : BipartiteData m n) (i : Fin m) :
    G.toSimpleGraph.neighborFinset (Sum.inl i) =
      Finset.map sumInrEmbedding (G.neighborFiber i) := by
  ext u
  rw [SimpleGraph.mem_neighborFinset, Finset.mem_map]
  change G.toSimpleGraph.Adj (.inl i) u ↔ ∃ a ∈ G.neighborFiber i, Sum.inr a = u
  cases u <;> simp

@[simp]
theorem toSimpleGraph_neighborFinset_inr (G : BipartiteData m n) (j : Fin n) :
    G.toSimpleGraph.neighborFinset (Sum.inr j) =
      Finset.map sumInlEmbedding (G.neighborSet j) := by
  ext u
  rw [SimpleGraph.mem_neighborFinset, Finset.mem_map]
  change G.toSimpleGraph.Adj (.inr j) u ↔ ∃ a ∈ G.neighborSet j, Sum.inl a = u
  cases u <;> simp

@[simp]
theorem toSimpleGraph_degree_inl (G : BipartiteData m n) (i : Fin m) :
    G.toSimpleGraph.degree (Sum.inl i) = G.xDegree i := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, G.toSimpleGraph_neighborFinset_inl]
  simp [BipartiteData.xDegree]

@[simp]
theorem toSimpleGraph_degree_inr (G : BipartiteData m n) (j : Fin n) :
    G.toSimpleGraph.degree (Sum.inr j) = G.yDegree j := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, G.toSimpleGraph_neighborFinset_inr]
  simp [BipartiteData.yDegree]

theorem toSimpleGraph_lapMatrix_eq_blockLaplacianMatrix (G : BipartiteData m n) :
    G.toSimpleGraph.lapMatrix ℝ = G.blockLaplacianMatrix := by
  ext u v
  cases u with
  | inl i =>
      cases v with
      | inl k =>
          by_cases hik : i = k
          · subst k
            simpa [SimpleGraph.lapMatrix, SimpleGraph.degMatrix, SimpleGraph.adjMatrix,
              blockLaplacianMatrix, xDegreeMatrix, toSimpleGraph] using
              (G.toSimpleGraph_degree_inl i : G.toSimpleGraph.degree (Sum.inl i) = G.xDegree i)
          · simp [SimpleGraph.lapMatrix, SimpleGraph.degMatrix, SimpleGraph.adjMatrix,
              blockLaplacianMatrix, xDegreeMatrix, toSimpleGraph, hik]
      | inr j =>
          simp [SimpleGraph.lapMatrix, SimpleGraph.degMatrix, SimpleGraph.adjMatrix,
            blockLaplacianMatrix, biadjacencyMatrix, toSimpleGraph]
  | inr j =>
      cases v with
      | inl i =>
          simp [SimpleGraph.lapMatrix, SimpleGraph.degMatrix, SimpleGraph.adjMatrix,
            blockLaplacianMatrix, biadjacencyMatrix, toSimpleGraph]
      | inr l =>
          by_cases hjl : j = l
          · subst l
            simpa [SimpleGraph.lapMatrix, SimpleGraph.degMatrix, SimpleGraph.adjMatrix,
              blockLaplacianMatrix, yDegreeMatrix, toSimpleGraph] using
              (G.toSimpleGraph_degree_inr j : G.toSimpleGraph.degree (Sum.inr j) = G.yDegree j)
          · simp [SimpleGraph.lapMatrix, SimpleGraph.degMatrix, SimpleGraph.adjMatrix,
              blockLaplacianMatrix, yDegreeMatrix, toSimpleGraph, hjl]

theorem toSimpleGraph_reachable_inl_inl_of_xStep (G : BipartiteData m n) {i k : Fin m}
    (h : G.XStep i k) :
    G.toSimpleGraph.Reachable (Sum.inl i) (Sum.inl k) := by
  rcases h with ⟨j, hij, hkj⟩
  exact (SimpleGraph.Adj.reachable (by simpa using hij :
      G.toSimpleGraph.Adj (Sum.inl i) (Sum.inr j))).trans
    (SimpleGraph.Adj.reachable (by simpa using hkj :
      G.toSimpleGraph.Adj (Sum.inr j) (Sum.inl k)))

theorem toSimpleGraph_reachable_inl_inl_of_xConnected (G : BipartiteData m n) {i k : Fin m}
    (h : Relation.ReflTransGen G.XStep i k) :
    G.toSimpleGraph.Reachable (Sum.inl i) (Sum.inl k) := by
  induction h with
  | refl =>
      exact ⟨SimpleGraph.Walk.nil⟩
  | @tail b c hab hbc ih =>
      exact ih.trans (G.toSimpleGraph_reachable_inl_inl_of_xStep hbc)

theorem toSimpleGraph_connected_of_connected (G : BipartiteData (m + 1) n) (hG : G.Connected) :
    G.toSimpleGraph.Connected := by
  constructor
  intro u v
  cases u with
  | inl i =>
      cases v with
      | inl k =>
          exact G.toSimpleGraph_reachable_inl_inl_of_xConnected (hG.2 i k)
      | inr j =>
          rcases G.connected_neighborSet_nonempty hG j with ⟨k, hk⟩
          exact (G.toSimpleGraph_reachable_inl_inl_of_xConnected (hG.2 i k)).trans
            (SimpleGraph.Adj.reachable (by simpa using hk :
              G.toSimpleGraph.Adj (Sum.inl k) (Sum.inr j)))
  | inr j =>
      cases v with
      | inl i =>
          rcases G.connected_neighborSet_nonempty hG j with ⟨k, hk⟩
          exact (SimpleGraph.Adj.reachable (by simpa using hk :
              G.toSimpleGraph.Adj (Sum.inr j) (Sum.inl k))).trans
            (G.toSimpleGraph_reachable_inl_inl_of_xConnected (hG.2 k i))
      | inr l =>
          rcases G.connected_neighborSet_nonempty hG j with ⟨i, hij⟩
          rcases G.connected_neighborSet_nonempty hG l with ⟨k, hkl⟩
          exact (SimpleGraph.Adj.reachable (by simpa using hij :
              G.toSimpleGraph.Adj (Sum.inr j) (Sum.inl i))).trans <|
            (G.toSimpleGraph_reachable_inl_inl_of_xConnected (hG.2 i k)).trans
              (SimpleGraph.Adj.reachable (by simpa using hkl :
                G.toSimpleGraph.Adj (Sum.inl k) (Sum.inr l)))

/-- Any walk in the bipartite simple graph can be compressed to the corresponding
`XStep` data when it ends on the `X`-side. -/
theorem walk_toSimpleGraph_data
    (G : BipartiteData (m + 1) n) {u : Fin (m + 1) ⊕ Fin n} {k : Fin (m + 1)}
    (p : G.toSimpleGraph.Walk u (Sum.inl k)) :
    match u with
    | Sum.inl i => Relation.ReflTransGen G.XStep i k
    | Sum.inr j => ∃ i, G.adj i j ∧ Relation.ReflTransGen G.XStep i k := by
  let rec go {u : Fin (m + 1) ⊕ Fin n} {k : Fin (m + 1)}
      (q : G.toSimpleGraph.Walk u (Sum.inl k)) :
      match u with
      | Sum.inl i => Relation.ReflTransGen G.XStep i k
      | Sum.inr j => ∃ i, G.adj i j ∧ Relation.ReflTransGen G.XStep i k :=
    match q with
    | .nil' (Sum.inl i) =>
        Relation.ReflTransGen.refl
    | .cons' (Sum.inl i) (Sum.inl l) (Sum.inl k) huv q' =>
        False.elim ((G.toSimpleGraph_not_adj_inl_inl i l) huv)
    | .cons' (Sum.inl i) (Sum.inr j) (Sum.inl k) huv q' =>
        have hij : G.adj i j := by
          simpa using huv
        let hrec : ∃ i', G.adj i' j ∧ Relation.ReflTransGen G.XStep i' k := go q'
        let ⟨i', hi'j, hi'k⟩ := hrec
        (Relation.ReflTransGen.single ⟨j, hij, hi'j⟩).trans hi'k
    | .cons' (Sum.inr j) (Sum.inr l) (Sum.inl k) huv q' =>
        False.elim ((G.toSimpleGraph_not_adj_inr_inr j l) huv)
    | .cons' (Sum.inr j) (Sum.inl i) (Sum.inl k) huv q' =>
        have hij : G.adj i j := by
          simpa using huv
        ⟨i, hij, go q'⟩
  exact go p

/-- A walk in the bipartite simple graph from `X` to `X` induces an `XStep`-path. -/
theorem xConnected_of_toSimpleGraph_walk_inl_inl
    (G : BipartiteData (m + 1) n) {i k : Fin (m + 1)}
    (p : G.toSimpleGraph.Walk (Sum.inl i) (Sum.inl k)) :
    Relation.ReflTransGen G.XStep i k := by
  simpa using G.walk_toSimpleGraph_data (p := p)

/-- A walk from `Y` to `X` starts by crossing to some `X`-neighbor of the initial `Y`-vertex. -/
theorem firstX_of_toSimpleGraph_walk_inr_inl
    (G : BipartiteData (m + 1) n) {j : Fin n} {k : Fin (m + 1)}
    (p : G.toSimpleGraph.Walk (Sum.inr j) (Sum.inl k)) :
    ∃ i, G.adj i j ∧ Relation.ReflTransGen G.XStep i k := by
  simpa using G.walk_toSimpleGraph_data (p := p)

/-- Standard graph connectedness forces every `Y`-vertex to have positive degree. -/
theorem hasPositiveYDegree_of_toSimpleGraph_connected
    (G : BipartiteData (m + 1) n) (hG : G.toSimpleGraph.Connected) :
    G.HasPositiveYDegree := by
  intro j
  rcases hG (Sum.inr j) (Sum.inl 0) with ⟨p⟩
  rcases firstX_of_toSimpleGraph_walk_inr_inl (G := G) (p := p) with ⟨i, hij, -⟩
  rw [BipartiteData.yDegree]
  exact Finset.card_pos.mpr ⟨i, by simpa using hij⟩

/-- Standard graph connectedness forces `XConnected` for the compressed-matrix layer. -/
theorem xConnected_of_toSimpleGraph_connected
    (G : BipartiteData (m + 1) n) (hG : G.toSimpleGraph.Connected) :
    G.XConnected := by
  intro i k
  rcases hG (Sum.inl i) (Sum.inl k) with ⟨p⟩
  exact xConnected_of_toSimpleGraph_walk_inl_inl (G := G) (p := p)

/-- The project-local connectedness package is equivalent to standard connectedness
of the associated simple graph. -/
theorem connected_of_toSimpleGraph_connected
    (G : BipartiteData (m + 1) n) (hG : G.toSimpleGraph.Connected) :
    G.Connected := by
  exact ⟨G.hasPositiveYDegree_of_toSimpleGraph_connected hG,
    G.xConnected_of_toSimpleGraph_connected hG⟩

theorem connected_iff_toSimpleGraph_connected
    (G : BipartiteData (m + 1) n) :
    G.Connected ↔ G.toSimpleGraph.Connected := by
  constructor
  · exact G.toSimpleGraph_connected_of_connected
  · exact G.connected_of_toSimpleGraph_connected

/-- The type of spanning trees of the associated simple graph. -/
def SpanningTree (G : BipartiteData m n) :=
  {T : SimpleGraph (Fin m ⊕ Fin n) // T ≤ G.toSimpleGraph ∧ T.IsTree}

instance instFiniteSpanningTree (G : BipartiteData m n) : Finite G.SpanningTree := by
  classical
  refine Finite.of_injective (fun T : G.SpanningTree => T.1) ?_
  intro T S h
  exact Subtype.ext h

/-- The combinatorial spanning-tree count of the associated simple graph. -/
def spanningTreeCount (G : BipartiteData m n) : ℕ :=
  Nat.card G.SpanningTree

theorem spanningTreeCount_pos_of_toSimpleGraph_connected (G : BipartiteData m n)
    (hG : G.toSimpleGraph.Connected) :
    0 < G.spanningTreeCount := by
  obtain ⟨T, hle, hTree⟩ := hG.exists_isTree_le
  exact Nat.card_pos_iff.mpr ⟨⟨T, ⟨hle, hTree⟩⟩, inferInstance⟩

theorem spanningTreeCount_pos_of_connected (G : BipartiteData (m + 1) n) (hG : G.Connected) :
    0 < G.spanningTreeCount := by
  exact G.spanningTreeCount_pos_of_toSimpleGraph_connected
    (G.toSimpleGraph_connected_of_connected hG)

theorem spanningTreeCount_eq_zero_of_not_toSimpleGraph_connected (G : BipartiteData m n)
    (hG : ¬ G.toSimpleGraph.Connected) :
    G.spanningTreeCount = 0 := by
  apply Nat.eq_zero_of_not_pos
  intro hpos
  rcases Nat.card_pos_iff.mp hpos with ⟨⟨T, hT⟩, _⟩
  exact hG (SimpleGraph.Connected.mono hT.1 hT.2.connected)

theorem toSimpleGraph_connected_of_spanningTreeCount_pos (G : BipartiteData m n)
    (hG : 0 < G.spanningTreeCount) :
    G.toSimpleGraph.Connected := by
  rcases Nat.card_pos_iff.mp hG with ⟨⟨T, hT⟩, _⟩
  exact SimpleGraph.Connected.mono hT.1 hT.2.connected

theorem spanningTreeCount_pos_iff_toSimpleGraph_connected (G : BipartiteData m n) :
    0 < G.spanningTreeCount ↔ G.toSimpleGraph.Connected := by
  constructor
  · exact G.toSimpleGraph_connected_of_spanningTreeCount_pos
  · exact G.spanningTreeCount_pos_of_toSimpleGraph_connected

theorem spanningTreeCount_eq_zero_iff_not_toSimpleGraph_connected (G : BipartiteData m n) :
    G.spanningTreeCount = 0 ↔ ¬ G.toSimpleGraph.Connected := by
  constructor
  · intro hzero hconn
    exact (Nat.ne_of_gt (G.spanningTreeCount_pos_of_toSimpleGraph_connected hconn)) hzero
  · exact G.spanningTreeCount_eq_zero_of_not_toSimpleGraph_connected

/-- The embedding that deletes the first `X`-vertex from `Fin (m + 1) ⊕ Fin n`. -/
def deleteFirstXEmbedding : (Fin m ⊕ Fin n) ↪ (Fin (m + 1) ⊕ Fin n) :=
  Function.Embedding.sumMap (Fin.succEmb m) (Function.Embedding.refl _)

/-- The fixed deleted Laplacian cofactor of the associated simple graph. -/
def kirchhoffCofactor (G : BipartiteData (m + 1) n) : ℝ :=
  ((G.toSimpleGraph.lapMatrix ℝ).submatrix deleteFirstXEmbedding deleteFirstXEmbedding).det

/-- The algebraic spanning-tree count currently used by the project. -/
def algebraicSpanningTreeCount (G : BipartiteData (m + 1) n) : ℝ :=
  G.kirchhoffCofactor

theorem kirchhoffCofactor_eq_blockLaplacianSubmatrix_det (G : BipartiteData (m + 1) n) :
    G.kirchhoffCofactor =
      (G.blockLaplacianMatrix.submatrix deleteFirstXEmbedding deleteFirstXEmbedding).det := by
  rw [kirchhoffCofactor, G.toSimpleGraph_lapMatrix_eq_blockLaplacianMatrix]

end

end BipartiteData

end FerrersBound.Graph
