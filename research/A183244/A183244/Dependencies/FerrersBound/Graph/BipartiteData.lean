import Mathlib.Combinatorics.Enumerative.DoubleCounting
import Mathlib.Logic.Relation

set_option autoImplicit false

/-!
# Bipartite data

This file defines the bundled finite bipartite object used throughout the
project, together with the basic neighborhood, degree, and counting API.

The core object keeps the two sides indexed explicitly by `Fin m` and `Fin n`,
matching the matrix indexing used in the manuscript.
-/

open scoped BigOperators

namespace FerrersBound.Graph

/-- Bundled finite bipartite data with `X = Fin m` and `Y = Fin n`. -/
structure BipartiteData (m n : ℕ) where
  adj : Fin m → Fin n → Prop
  decAdj : DecidableRel adj

namespace BipartiteData

variable {m n : ℕ}

instance (G : BipartiteData m n) : DecidableRel G.adj := G.decAdj

/-- The neighborhood in `X` of a vertex on the `Y`-side. This is the manuscript's `T_j`. -/
def neighborSet (G : BipartiteData m n) (j : Fin n) : Finset (Fin m) :=
  Finset.univ.bipartiteBelow G.adj j

/-- The neighbors in `Y` of a vertex on the `X`-side. -/
def neighborFiber (G : BipartiteData m n) (i : Fin m) : Finset (Fin n) :=
  Finset.univ.bipartiteAbove G.adj i

@[simp]
theorem mem_neighborSet_iff (G : BipartiteData m n) {i : Fin m} {j : Fin n} :
    i ∈ G.neighborSet j ↔ G.adj i j := by
  simp [neighborSet]

@[simp]
theorem mem_neighborFiber_iff (G : BipartiteData m n) {i : Fin m} {j : Fin n} :
    j ∈ G.neighborFiber i ↔ G.adj i j := by
  simp [neighborFiber]

theorem bipartiteBelow_eq_inter_neighborSet (G : BipartiteData m n) (S : Finset (Fin m))
    (j : Fin n) : S.bipartiteBelow G.adj j = S ∩ G.neighborSet j := by
  ext i
  simp [neighborSet]

theorem bipartiteAbove_eq_inter_neighborFiber (G : BipartiteData m n) (T : Finset (Fin n))
    (i : Fin m) : T.bipartiteAbove G.adj i = T ∩ G.neighborFiber i := by
  ext j
  simp [neighborFiber]

/-- Degree of a vertex on the `X`-side. -/
def xDegree (G : BipartiteData m n) (i : Fin m) : ℕ :=
  (G.neighborFiber i).card

/-- Degree of a vertex on the `Y`-side. -/
def yDegree (G : BipartiteData m n) (j : Fin n) : ℕ :=
  (G.neighborSet j).card

@[simp]
theorem xDegree_eq_card_neighborFiber (G : BipartiteData m n) (i : Fin m) :
    G.xDegree i = (G.neighborFiber i).card := rfl

@[simp]
theorem yDegree_eq_card_neighborSet (G : BipartiteData m n) (j : Fin n) :
    G.yDegree j = (G.neighborSet j).card := rfl

theorem card_neighborSet_eq_yDegree (G : BipartiteData m n) (j : Fin n) :
    (G.neighborSet j).card = G.yDegree j := by
  rw [yDegree_eq_card_neighborSet]

theorem card_neighborFiber_eq_xDegree (G : BipartiteData m n) (i : Fin m) :
    (G.neighborFiber i).card = G.xDegree i := by
  rw [xDegree_eq_card_neighborFiber]

/-- A single `X`-side step through a common `Y`-neighbor. -/
def XStep (G : BipartiteData m n) (i k : Fin m) : Prop :=
  ∃ j, G.adj i j ∧ G.adj k j

/-- Every pair of `X`-vertices can be joined by an alternating `X-Y-X-...-X` path. -/
def XConnected (G : BipartiteData m n) : Prop :=
  ∀ i k, Relation.ReflTransGen G.XStep i k

/-- Every `Y`-vertex has positive degree. -/
def HasPositiveYDegree (G : BipartiteData m n) : Prop :=
  ∀ j, 0 < G.yDegree j

/-- The project-local connectedness package used by the compressed-matrix layer. -/
def Connected (G : BipartiteData m n) : Prop :=
  G.HasPositiveYDegree ∧ G.XConnected

theorem xStep_comm (G : BipartiteData m n) {i k : Fin m} :
    G.XStep i k ↔ G.XStep k i := by
  constructor
  · rintro ⟨j, hij, hkj⟩
    exact ⟨j, hkj, hij⟩
  · rintro ⟨j, hkj, hij⟩
    exact ⟨j, hij, hkj⟩

theorem xStep_nonempty_neighborSet (G : BipartiteData m n) {i k : Fin m} (h : G.XStep i k) :
    ∃ j, i ∈ G.neighborSet j ∧ k ∈ G.neighborSet j := by
  rcases h with ⟨j, hij, hkj⟩
  exact ⟨j, by simpa, by simpa⟩

theorem hasPositiveYDegree_iff_neighborSet_nonempty (G : BipartiteData m n) :
    G.HasPositiveYDegree ↔ ∀ j, (G.neighborSet j).Nonempty := by
  constructor
  · intro h j
    exact Finset.card_ne_zero.mp (Nat.pos_iff_ne_zero.mp (h j))
  · intro h j
    exact Nat.pos_iff_ne_zero.mpr (Finset.card_ne_zero.mpr (h j))

theorem connected_neighborSet_nonempty (G : BipartiteData m n) (hG : G.Connected) (j : Fin n) :
    (G.neighborSet j).Nonempty :=
  (G.hasPositiveYDegree_iff_neighborSet_nonempty.mp hG.1) j

theorem xDegree_pos_of_adj (G : BipartiteData m n) {i : Fin m} {j : Fin n}
    (hij : G.adj i j) : 0 < G.xDegree i := by
  rw [xDegree]
  exact Finset.card_pos.mpr ⟨j, by simpa using hij⟩

theorem xDegree_pos_of_mem_neighborSet (G : BipartiteData m n) {i : Fin m} {j : Fin n}
    (hi : i ∈ G.neighborSet j) : 0 < G.xDegree i := by
  exact G.xDegree_pos_of_adj ((mem_neighborSet_iff (G := G)).mp hi)

theorem xDegree_pos_of_xStep_right (G : BipartiteData m n) {i k : Fin m}
    (hstep : G.XStep i k) : 0 < G.xDegree k := by
  rcases hstep with ⟨j, _, hkj⟩
  exact G.xDegree_pos_of_adj hkj

theorem xDegree_pos_of_xReachable_of_xDegree_pos (G : BipartiteData m n) {i k : Fin m}
    (hik : Relation.ReflTransGen G.XStep i k) (hi : 0 < G.xDegree i) :
    0 < G.xDegree k := by
  induction hik with
  | refl =>
      exact hi
  | @tail b c hab hbc ih =>
      exact G.xDegree_pos_of_xStep_right hbc

theorem xDegree_pos_of_connected (G : BipartiteData m n) (hG : G.Connected) (hn : 0 < n)
    (i : Fin m) : 0 < G.xDegree i := by
  let j0 : Fin n := ⟨0, hn⟩
  rcases G.connected_neighborSet_nonempty hG j0 with ⟨i0, hi0⟩
  have hi0pos : 0 < G.xDegree i0 := G.xDegree_pos_of_mem_neighborSet hi0
  exact G.xDegree_pos_of_xReachable_of_xDegree_pos (hG.2 i0 i) hi0pos

/-- The number of edges, counted from the `Y`-side. -/
def edgeCount (G : BipartiteData m n) : ℕ :=
  ∑ j, G.yDegree j

@[simp]
theorem sum_yDegree_eq_edgeCount (G : BipartiteData m n) :
    (∑ j, G.yDegree j) = G.edgeCount := rfl

theorem sum_xDegree_eq_sum_yDegree (G : BipartiteData m n) :
    (∑ i, G.xDegree i) = ∑ j, G.yDegree j := by
  simpa [xDegree, yDegree, neighborSet, neighborFiber] using
    (Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
      (r := G.adj) (s := (Finset.univ : Finset (Fin m))) (t := (Finset.univ : Finset (Fin n))))

theorem sum_xDegree_eq_edgeCount (G : BipartiteData m n) :
    (∑ i, G.xDegree i) = G.edgeCount := by
  rw [sum_xDegree_eq_sum_yDegree, sum_yDegree_eq_edgeCount]

theorem edgeCount_eq_sum_xDegree (G : BipartiteData m n) :
    G.edgeCount = ∑ i, G.xDegree i := by
  symm
  exact G.sum_xDegree_eq_edgeCount

theorem edgeCount_eq_sum_yDegree (G : BipartiteData m n) :
    G.edgeCount = ∑ j, G.yDegree j := by
  symm
  exact G.sum_yDegree_eq_edgeCount

end BipartiteData
end FerrersBound.Graph
