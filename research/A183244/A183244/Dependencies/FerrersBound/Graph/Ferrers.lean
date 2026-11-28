import Mathlib.Data.Fin.Embedding
import Mathlib.Data.Fin.Tuple.Sort
import A183244.Dependencies.FerrersBound.Graph.BipartiteData

set_option autoImplicit false

/-!
# Ferrers graphs

This file introduces the ordered Ferrers condition used internally in the
manuscript, together with a permutation-invariant wrapper.
-/

namespace FerrersBound.Graph

namespace BipartiteData

variable {m n : ℕ}

/-- The initial segment `{x_0, ..., x_{t-1}}` of the `X`-side. -/
def xInitialSegment (m : ℕ) (t : ℕ) : Finset (Fin m) :=
  Finset.univ.filter fun i => i.1 < t

@[simp]
theorem mem_xInitialSegment_iff {t : ℕ} {i : Fin m} :
    i ∈ xInitialSegment m t ↔ i.1 < t := by
  simp [xInitialSegment]

theorem xInitialSegment_subset_xInitialSegment {s t : ℕ} (hst : s ≤ t) :
    xInitialSegment m s ⊆ xInitialSegment m t := by
  intro i hi
  simp [mem_xInitialSegment_iff, lt_of_lt_of_le (by simpa using hi) hst]

theorem xInitialSegment_eq_univ :
    xInitialSegment m m = (Finset.univ : Finset (Fin m)) := by
  ext i
  simp [mem_xInitialSegment_iff]

theorem xInitialSegment_eq_univ_of_ge {k : ℕ} (hk : m ≤ k) :
    xInitialSegment m k = (Finset.univ : Finset (Fin m)) := by
  ext i
  simp [mem_xInitialSegment_iff, lt_of_lt_of_le i.is_lt hk]

theorem xInitialSegment_eq_map_castLEEmb {k : ℕ} (hk : k ≤ m) :
    xInitialSegment m k = Finset.map (Fin.castLEEmb hk) (Finset.univ : Finset (Fin k)) := by
  ext i
  constructor
  · intro hi
    refine Finset.mem_map.mpr ?_
    refine ⟨Fin.castLT i (by simpa [mem_xInitialSegment_iff] using hi), Finset.mem_univ _, ?_⟩
    ext
    simp
  · intro hi
    rcases Finset.mem_map.mp hi with ⟨j, -, rfl⟩
    simp [mem_xInitialSegment_iff]

theorem card_xInitialSegment {k : ℕ} (hk : k ≤ m) :
    (xInitialSegment m k).card = k := by
  rw [xInitialSegment_eq_map_castLEEmb (m := m) hk, Finset.card_map, Finset.card_univ, Fintype.card_fin]

theorem xInitialSegment_nonempty {k : ℕ} (hk : 0 < k) (hkm : k ≤ m) :
    (xInitialSegment m k).Nonempty := by
  refine ⟨⟨0, lt_of_lt_of_le hk hkm⟩, ?_⟩
  simp [mem_xInitialSegment_iff, hk]

/-- Ordered Ferrers condition: each `Y`-neighborhood is an initial segment of `X`,
and these initial segments are weakly decreasing in the current `Y`-order. -/
def IsFerrersInCurrentOrder (G : BipartiteData m n) : Prop :=
  ∃ t : Fin n → ℕ, Antitone t ∧ ∀ j, G.neighborSet j = xInitialSegment m (t j)

/-- Neighborhoods on the `Y`-side are nested in the current `Y`-order. -/
def NeighborhoodsNestedInCurrentOrder (G : BipartiteData m n) : Prop :=
  ∀ ⦃j k : Fin n⦄, j ≤ k → G.neighborSet k ⊆ G.neighborSet j

theorem IsFerrersInCurrentOrder.neighborhoods_nested {G : BipartiteData m n}
    (hG : G.IsFerrersInCurrentOrder) : G.NeighborhoodsNestedInCurrentOrder := by
  rcases hG with ⟨t, ht, hsets⟩
  intro j k hjk
  rw [hsets j, hsets k]
  exact xInitialSegment_subset_xInitialSegment (m := m) (ht hjk)

/-- In Ferrers order, each neighborhood is the initial segment cut out by its own cardinality. -/
theorem IsFerrersInCurrentOrder.neighborSet_eq_xInitialSegment_yDegree {G : BipartiteData m n}
    (hG : G.IsFerrersInCurrentOrder) :
    ∀ j, G.neighborSet j = xInitialSegment m (G.yDegree j) := by
  rcases hG with ⟨t, _, hsets⟩
  intro j
  rw [hsets j]
  by_cases htj : t j ≤ m
  · rw [G.yDegree_eq_card_neighborSet, hsets j, card_xInitialSegment (m := m) htj]
  · have hm : m ≤ t j := Nat.le_of_not_ge htj
    rw [xInitialSegment_eq_univ_of_ge (m := m) hm, G.yDegree_eq_card_neighborSet, hsets j,
      xInitialSegment_eq_univ_of_ge (m := m) hm, Finset.card_univ]
    simpa using (xInitialSegment_eq_univ (m := m)).symm

/-- Relabel the two sides of a bipartite graph by permutations. -/
def relabel (G : BipartiteData m n) (σX : Equiv.Perm (Fin m)) (σY : Equiv.Perm (Fin n)) :
    BipartiteData m n where
  adj i j := G.adj (σX i) (σY j)
  decAdj := by
    intro i j
    infer_instance

@[simp]
theorem relabel_adj_iff (G : BipartiteData m n) (σX : Equiv.Perm (Fin m))
    (σY : Equiv.Perm (Fin n)) {i : Fin m} {j : Fin n} :
    (G.relabel σX σY).adj i j ↔ G.adj (σX i) (σY j) := Iff.rfl

@[simp]
theorem mem_neighborSet_relabel_iff (G : BipartiteData m n) (σX : Equiv.Perm (Fin m))
    (σY : Equiv.Perm (Fin n)) {i : Fin m} {j : Fin n} :
    i ∈ (G.relabel σX σY).neighborSet j ↔ G.adj (σX i) (σY j) := by
  simp [relabel]

@[simp]
theorem mem_neighborFiber_relabel_iff (G : BipartiteData m n) (σX : Equiv.Perm (Fin m))
    (σY : Equiv.Perm (Fin n)) {i : Fin m} {j : Fin n} :
    j ∈ (G.relabel σX σY).neighborFiber i ↔ G.adj (σX i) (σY j) := by
  exact BipartiteData.mem_neighborFiber_iff _

@[simp]
theorem xDegree_relabel (G : BipartiteData m n) (σX : Equiv.Perm (Fin m))
    (σY : Equiv.Perm (Fin n)) (i : Fin m) :
    (G.relabel σX σY).xDegree i = G.xDegree (σX i) := by
  rw [BipartiteData.xDegree, BipartiteData.xDegree]
  refine Finset.card_bij (fun j _ => σY j) ?_ ?_ ?_
  · intro j hj
    simpa [BipartiteData.mem_neighborFiber_iff] using
      ((mem_neighborFiber_relabel_iff (G := G) (σX := σX) (σY := σY)).mp hj)
  · intro j₁ j₂ _ _ h
    exact σY.injective h
  · intro j hj
    refine ⟨σY.symm j, ?_, by simp⟩
    simpa [BipartiteData.mem_neighborFiber_iff] using hj

@[simp]
theorem yDegree_relabel (G : BipartiteData m n) (σX : Equiv.Perm (Fin m))
    (σY : Equiv.Perm (Fin n)) (j : Fin n) :
    (G.relabel σX σY).yDegree j = G.yDegree (σY j) := by
  rw [BipartiteData.yDegree, BipartiteData.yDegree]
  refine Finset.card_bij (fun i _ => σX i) ?_ ?_ ?_
  · intro i hi
    simpa [BipartiteData.mem_neighborSet_iff] using
      ((mem_neighborSet_relabel_iff (G := G) (σX := σX) (σY := σY)).mp hi)
  · intro i₁ i₂ _ _ h
    exact σX.injective h
  · intro i hi
    refine ⟨σX.symm i, ?_, by simp⟩
    simpa [BipartiteData.mem_neighborSet_iff] using hi

/-- Permutation-invariant Ferrers condition. -/
def IsFerrers (G : BipartiteData m n) : Prop :=
  ∃ σX : Equiv.Perm (Fin m), ∃ σY : Equiv.Perm (Fin n),
    (G.relabel σX σY).IsFerrersInCurrentOrder

/-- The permutation of `Y` that orders the `Y`-degrees in weakly decreasing order. -/
def yDegreeSortingPerm (G : BipartiteData m n) : Equiv.Perm (Fin n) :=
  Tuple.sort (fun j : Fin n => OrderDual.toDual (G.yDegree j))

theorem yDegree_sorted_antitone (G : BipartiteData m n) :
    Antitone fun j => G.yDegree (yDegreeSortingPerm G j) := by
  intro j k hjk
  simpa [yDegreeSortingPerm] using
    (Tuple.monotone_sort (fun a : Fin n => OrderDual.toDual (G.yDegree a)) hjk)

/-- If every `Y`-neighborhood is the initial segment of `X` cut out by its size, then
sorting `Y` by decreasing neighborhood size puts the graph in Ferrers form. -/
theorem isFerrers_of_neighborSet_eq_xInitialSegment_yDegree
    (G : BipartiteData m n)
    (hsets : ∀ j, G.neighborSet j = xInitialSegment m (G.yDegree j)) :
    G.IsFerrers := by
  let σY := yDegreeSortingPerm G
  refine ⟨Equiv.refl _, σY, ?_⟩
  refine ⟨fun j => G.yDegree (σY j), yDegree_sorted_antitone G, ?_⟩
  intro j
  ext i
  rw [mem_neighborSet_relabel_iff (G := G) (σX := Equiv.refl _) (σY := σY)]
  rw [← mem_neighborSet_iff, hsets (σY j)]
  simp

theorem IsFerrersInCurrentOrder.isFerrers {G : BipartiteData m n}
    (hG : G.IsFerrersInCurrentOrder) : G.IsFerrers := by
  refine ⟨Equiv.refl _, Equiv.refl _, ?_⟩
  have he : G.relabel (Equiv.refl _) (Equiv.refl _) = G := by cases G; rfl
  rwa [he]

end BipartiteData

end FerrersBound.Graph
