import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.SimpleGraph.Bipartite
import Mathlib.Data.Fin.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Sigma
import Mathlib.Tactic.Linarith

/-!
# Bipartization of pentagon blow-ups with arbitrary part sizes

Companion lemma for Erdős problem 23. For a five-cycle whose independent parts
have natural sizes, the minimum number of edges that must be deleted to obtain
a bipartite graph is the minimum product of two adjacent part sizes. Empty
parts are allowed. The instance with part sizes (4, 5, 4, 5, 5) has 23 vertices
and 105 edges and requires exactly 20 edge deletions.

The lower bound rounds a split part to one color without increasing the number
of monochromatic edges. A coloring that alternates around all but the lightest
link attains the bound.
-/

namespace Erdos23.UnequalPentagon

namespace CutBridge

/-- Removing at most k edges to obtain a bipartite spanning graph produces a
cut with at most k monochromatic edges in the original graph. -/
theorem of_bipartite_subgraph {V : Type*} [Fintype V] [DecidableEq V]
    (G H : SimpleGraph V) [DecidableRel G.Adj] [DecidableRel H.Adj]
    (sub : H ≤ G) (bip : H.IsBipartite) {k : ℕ}
    (budget : G.edgeFinset.card - H.edgeFinset.card ≤ k) :
    ∃ S : Finset V, (G.edgeFinset.filter (fun e => ∀ x ∈ e, ∀ y ∈ e,
      (x ∈ S ↔ y ∈ S))).card ≤ k := by
  classical
  obtain ⟨c⟩ := bip
  let S := Finset.univ.filter (fun x : V => c x = 0)
  refine ⟨S, ?_⟩
  have contained : G.edgeFinset.filter (fun e => ∀ x ∈ e, ∀ y ∈ e, (x ∈ S ↔ y ∈ S))
      ⊆ G.edgeFinset \ H.edgeFinset := by
    intro e
    induction e using Sym2.inductionOn with
    | _ x y =>
      intro h
      obtain ⟨hg, same⟩ := Finset.mem_filter.mp h
      refine Finset.mem_sdiff.mpr ⟨hg, ?_⟩
      intro hh
      have colors := same x (Sym2.mem_mk_left x y) y (Sym2.mem_mk_right x y)
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at colors
      have distinct := c.valid (show H.Adj x y from SimpleGraph.mem_edgeFinset.mp hh)
      exact distinct ((by decide : ∀ a b : Fin 2, (a = 0 ↔ b = 0) → a = b) _ _ colors)
  have bound := Finset.card_le_card contained
  rw [Finset.card_sdiff_of_subset (SimpleGraph.edgeFinset_mono sub)] at bound
  exact bound.trans budget

/-- Edge-set-difference form of the deletion budget used in the original problem. -/
theorem of_deleted_edges {V : Type*} [Fintype V] [DecidableEq V]
    (G H : SimpleGraph V) [DecidableRel G.Adj] [DecidableRel H.Adj]
    (sub : H ≤ G) (bip : H.IsBipartite) {k : ℕ}
    (budget : (G.edgeFinset \ H.edgeFinset).card ≤ k) :
    ∃ S : Finset V, (G.edgeFinset.filter (fun e => ∀ x ∈ e, ∀ y ∈ e,
      (x ∈ S ↔ y ∈ S))).card ≤ k := by
  apply of_bipartite_subgraph G H sub bip
  rwa [Finset.card_sdiff_of_subset (SimpleGraph.edgeFinset_mono sub)] at budget

open scoped Classical in
/-- Conversely, keeping precisely the crossing edges converts a cut into
a bipartite spanning subgraph with the same deletion budget. -/
theorem cut_iff_deletion {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) :
    (∃ S : Finset V, (G.edgeFinset.filter (fun e => ∀ x ∈ e, ∀ y ∈ e,
      (x ∈ S ↔ y ∈ S))).card ≤ k) ↔
    ∃ H : SimpleGraph V, H ≤ G ∧ H.IsBipartite ∧
      (G.edgeFinset \ H.edgeFinset).card ≤ k := by
  classical
  constructor
  · rintro ⟨S, budget⟩
    let H := G.between (S : Set V) (S : Set V)ᶜ
    let decH : DecidableRel H.Adj := fun _ _ => Classical.propDecidable _
    refine ⟨H, SimpleGraph.between_le, SimpleGraph.between_isBipartite disjoint_compl_right, ?_⟩
    refine (Finset.card_le_card ?_).trans budget
    intro e
    induction e using Sym2.inductionOn with
    | _ a b =>
      intro he
      obtain ⟨hg, omitted⟩ := Finset.mem_sdiff.mp he
      refine Finset.mem_filter.mpr ⟨hg, ?_⟩
      have adj : G.Adj a b := SimpleGraph.mem_edgeFinset.mp hg
      have noCross : ¬ H.Adj a b := fun h => omitted (SimpleGraph.mem_edgeFinset.mpr h)
      change ¬ (G.Adj a b ∧ (a ∈ S ∧ b ∉ S ∨ a ∉ S ∧ b ∈ S)) at noCross
      have same : a ∈ S ↔ b ∈ S := by tauto
      intro x hx y hy
      rcases Sym2.mem_iff.mp hx with rfl | rfl <;>
        rcases Sym2.mem_iff.mp hy with rfl | rfl <;> tauto
  · rintro ⟨H, sub, bip, budget⟩
    exact of_deleted_edges G H sub bip budget

end CutBridge

section PentagonGraph

open Finset SimpleGraph

/-- The vertices in part `i` are numbered by `Fin (s i)`. -/
abbrev Vertex (s : Fin 5 → ℕ) := (i : Fin 5) × Fin (s i)

/-- Consecutive parts of the pentagon are joined by a complete bipartite graph. -/
def graph (s : Fin 5 → ℕ) : SimpleGraph (Vertex s) where
  Adj u v := u.1 + 1 = v.1 ∨ v.1 + 1 = u.1
  symm := ⟨fun _ _ => Or.symm⟩
  loopless := ⟨fun u h => (by decide : ∀ i : Fin 5, i + 1 ≠ i) u.1 (h.elim id id)⟩

instance (s : Fin 5 → ℕ) : DecidableRel (graph s).Adj :=
  fun _ _ => instDecidableOr

def inside (s : Fin 5 → ℕ) (S : Finset (Vertex s)) (i : Fin 5) : ℕ :=
  (univ.filter fun a : Fin (s i) => (⟨i, a⟩ : Vertex s) ∈ S).card

def outside (s : Fin 5 → ℕ) (S : Finset (Vertex s)) (i : Fin 5) : ℕ :=
  (univ.filter fun a : Fin (s i) => (⟨i, a⟩ : Vertex s) ∉ S).card

theorem inside_add_outside (s : Fin 5 → ℕ) (S : Finset (Vertex s)) (i : Fin 5) :
    inside s S i + outside s S i = s i := by
  simpa [inside, outside] using
    (card_filter_add_card_filter_not (s := univ) (fun a : Fin (s i) => (⟨i, a⟩ : Vertex s) ∈ S))

private abbrev EdgeIndex (s : Fin 5 → ℕ) :=
  (i : Fin 5) × (Fin (s i) × Fin (s (i + 1)))

private def edgeOf (s : Fin 5 → ℕ) (p : EdgeIndex s) : Sym2 (Vertex s) :=
  s((⟨p.1, p.2.1⟩ : Vertex s), (⟨p.1 + 1, p.2.2⟩ : Vertex s))

private theorem edgeOf_injective (s : Fin 5 → ℕ) : Function.Injective (edgeOf s) := by
  rintro ⟨i, a, b⟩ ⟨j, c, d⟩ h
  rcases Sym2.eq_iff.mp h with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
  · have ij : i = j := congrArg Sigma.fst h₁
    subst j
    have ac : a = c := (Sigma.mk.inj_iff.mp h₁).2 |> eq_of_heq
    have bd : b = d := (Sigma.mk.inj_iff.mp h₂).2 |> eq_of_heq
    simp [ac, bd]
  · have ij : i = j + 1 := congrArg Sigma.fst h₁
    have ji : i + 1 = j := congrArg Sigma.fst h₂
    exact False.elim ((by decide : ∀ i j : Fin 5, i = j + 1 → i + 1 ≠ j) i j ij ji)

private theorem same_side_pair {V : Type*} (S : Finset V) (u v : V) :
    (∀ x ∈ s(u,v), ∀ y ∈ s(u,v), (x ∈ S ↔ y ∈ S)) ↔ ((u ∈ S) = (v ∈ S)) := by
  constructor
  · intro h
    exact propext (h u (Sym2.mem_mk_left _ _) v (Sym2.mem_mk_right _ _))
  · intro h x hx y hy
    rcases Sym2.mem_iff.mp hx with rfl | rfl <;> rcases Sym2.mem_iff.mp hy with rfl | rfl <;>
      simp_all

/-- Each edge has a unique orientation from part `i` to part `i+1`.
Monochromatic edges on that link are counted by two Cartesian products. -/
theorem mono_count (s : Fin 5 → ℕ) (S : Finset (Vertex s)) :
    ((graph s).edgeFinset.filter (fun e => ∀ x ∈ e, ∀ y ∈ e,
      (x ∈ S ↔ y ∈ S))).card =
    ∑ i : Fin 5, (inside s S i * inside s S (i + 1) +
      outside s S i * outside s S (i + 1)) := by
  let mono (e : Sym2 (Vertex s)) := ∀ x ∈ e, ∀ y ∈ e, (x ∈ S ↔ y ∈ S)
  have split {dec : DecidablePred mono} {e : Sym2 (Vertex s)} :
      e ∈ @Finset.filter _ mono dec (graph s).edgeFinset ↔
        e ∈ (graph s).edgeFinset ∧ mono e := @mem_filter _ mono dec _ _
  let pairs (i : Fin 5) : Finset (Fin (s i) × Fin (s (i + 1))) :=
    (univ ×ˢ univ).filter fun p => ((⟨i, p.1⟩ : Vertex s) ∈ S) =
      ((⟨i + 1, p.2⟩ : Vertex s) ∈ S)
  have mem_pairs (i : Fin 5) (a : Fin (s i)) (b : Fin (s (i + 1))) :
      (a,b) ∈ pairs i ↔ ((⟨i,a⟩ : Vertex s) ∈ S) = ((⟨i+1,b⟩ : Vertex s) ∈ S) := by
    simp [pairs]
  calc
    _ = (univ.sigma pairs).card := by
      symm
      apply Finset.card_bij (fun p _ => edgeOf s p)
      · rintro ⟨i,a,b⟩ hp
        apply split.mpr
        refine ⟨mem_edgeFinset.mpr (Or.inl rfl), (same_side_pair S _ _).2 ?_⟩
        exact (mem_pairs i a b).mp (mem_sigma.mp hp).2
      · exact fun _ _ _ _ h => edgeOf_injective s h
      · intro e
        induction e using Sym2.inductionOn with
        | _ u v =>
          rcases u with ⟨i,a⟩
          rcases v with ⟨j,b⟩
          intro he
          obtain ⟨hadj, hsame⟩ := split.mp he
          have same := (same_side_pair S _ _).mp hsame
          rcases mem_edgeFinset.mp hadj with ij | ji
          · change i + 1 = j at ij
            subst j
            exact ⟨⟨i,a,b⟩, mem_sigma.mpr ⟨mem_univ _, (mem_pairs i a b).mpr same⟩, rfl⟩
          · change j + 1 = i at ji
            subst i
            exact ⟨⟨j,b,a⟩, mem_sigma.mpr ⟨mem_univ _, (mem_pairs j b a).mpr same.symm⟩,
              Sym2.eq_swap⟩
    _ = _ := by
      rw [card_sigma]
      apply sum_congr rfl
      intro i _
      exact filter_product_card univ univ
        (fun a : Fin (s i) => (⟨i,a⟩ : Vertex s) ∈ S)
        (fun b : Fin (s (i + 1)) => (⟨i+1,b⟩ : Vertex s) ∈ S)

end PentagonGraph

section PentagonRounding

private abbrev Split := ℕ × ℕ

/-- Number of same-color edges across a complete bipartite pair of parts. -/
private def pairCost (u v : Split) := u.1 * v.1 + u.2 * v.2

private def solid (color : Bool) (u : Split) : Split :=
  if color then (u.1 + u.2, 0) else (0, u.1 + u.2)

/-- Putting the whole part on its cheaper side never increases the cost. -/
private theorem chooseSide (l u r : Split) :
    ∃ color, pairCost l (solid color u) + pairCost (solid color u) r ≤
      pairCost l u + pairCost u r := by
  by_cases h : l.1 + r.1 ≤ l.2 + r.2
  · refine ⟨true, ?_⟩
    simp only [solid, if_true, pairCost, mul_zero, zero_mul, add_zero]
    nlinarith only [Nat.mul_le_mul_left u.2 h]
  · refine ⟨false, ?_⟩
    simp only [solid, Bool.false_eq_true, if_false, pairCost, mul_zero, zero_mul, zero_add]
    nlinarith only [Nat.mul_le_mul_left u.1 (Nat.le_of_not_ge h)]

private theorem sumFive (f : Fin 5 → ℕ) :
    ∑ i, f i = f 0 + f 1 + f 2 + f 3 + f 4 := by
  simp [Fin.sum_univ_succ, add_assoc]

private def cycleCost (a b c d e : Split) :=
  pairCost a b + pairCost b c + pairCost c d + pairCost d e + pairCost e a

private theorem roundCycle (p : Fin 5 → Split) :
    ∃ c : Fin 5 → Bool,
      (∑ i : Fin 5, pairCost (solid (c i) (p i)) (solid (c (i+1)) (p (i+1)))) ≤
        ∑ i : Fin 5, pairCost (p i) (p (i+1)) := by
  obtain ⟨c₀, h₀⟩ := chooseSide (p 4) (p 0) (p 1)
  obtain ⟨c₁, h₁⟩ := chooseSide (solid c₀ (p 0)) (p 1) (p 2)
  obtain ⟨c₂, h₂⟩ := chooseSide (solid c₁ (p 1)) (p 2) (p 3)
  obtain ⟨c₃, h₃⟩ := chooseSide (solid c₂ (p 2)) (p 3) (p 4)
  obtain ⟨c₄, h₄⟩ := chooseSide (solid c₃ (p 3)) (p 4) (solid c₀ (p 0))
  refine ⟨![c₀, c₁, c₂, c₃, c₄], ?_⟩
  simp only [sumFive]
  change cycleCost (solid c₀ (p 0)) (solid c₁ (p 1)) (solid c₂ (p 2))
    (solid c₃ (p 3)) (solid c₄ (p 4)) ≤ cycleCost (p 0) (p 1) (p 2) (p 3) (p 4)
  unfold cycleCost
  omega

/-- Every two-coloring of the five parts, including ones that split parts,
has at least the minimum adjacent product in same-color edges. -/
theorem mono_lower (x y : Fin 5 → ℕ) (k : ℕ)
    (h : ∀ i, k ≤ (x i + y i) * (x (i+1) + y (i+1))) :
    k ≤ ∑ i : Fin 5, (x i * x (i+1) + y i * y (i+1)) := by
  let p : Fin 5 → Split := fun i => (x i, y i)
  obtain ⟨c, hc⟩ := roundCycle p
  obtain ⟨i, hi⟩ := (by decide : ∀ c : Fin 5 → Bool, ∃ i, c i = c (i+1)) c
  have same : pairCost (solid (c i) (p i)) (solid (c (i+1)) (p (i+1))) =
      (x i + y i) * (x (i+1) + y (i+1)) := by
    rw [← hi]
    cases c i <;> simp [p, solid, pairCost]
  apply (h i).trans
  rw [← same]
  exact (Finset.single_le_sum (f := fun j : Fin 5 =>
    pairCost (solid (c j) (p j)) (solid (c (j+1)) (p (j+1))))
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans hc

end PentagonRounding

section PentagonPattern

/-- An alternating coloring of the five-cycle can have its only monochromatic
edge at any prescribed position. -/
theorem single_mono_pattern : ∀ t : Fin 5, ∃ b : Fin 5 → Bool,
    ∀ i, b i = b (i + 1) ↔ i = t := by decide

/-- Coloring each whole part together attains the product at the chosen edge. -/
theorem pure_pattern_cost (s : Fin 5 → ℕ) (t : Fin 5) :
    ∃ b : Fin 5 → Bool, (∑ i : Fin 5,
      ((if b i = true then s i else 0) * (if b (i+1) = true then s (i+1) else 0) +
      (if b i = true then 0 else s i) * (if b (i+1) = true then 0 else s (i+1)))) =
        s t * s (t+1) := by
  obtain ⟨b, hb⟩ := single_mono_pattern t
  refine ⟨b, ?_⟩
  calc
    _ = ∑ i : Fin 5, if i = t then s i * s (i+1) else 0 := by
      apply Finset.sum_congr rfl
      intro i _
      have hi := hb i
      cases h : b i <;> cases h' : b (i+1) <;>
        simp [h, h'] at hi <;> simp [hi]
    _ = _ := by simp

end PentagonPattern

section PentagonMinimum

/-- The lightest of the five links, including the link from part 4 to part 0. -/
def minAdjacent (s : Fin 5 → ℕ) : ℕ :=
  let weights := Finset.univ.image (fun i : Fin 5 => s i * s (i + 1))
  weights.min' (Finset.univ_nonempty.image _)

private theorem minAdjacent_le (s : Fin 5 → ℕ) (i : Fin 5) :
    minAdjacent s ≤ s i * s (i + 1) :=
  Finset.min'_le _ _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))

private theorem minAdjacent_attained (s : Fin 5 → ℕ) :
    ∃ t, s t * s (t + 1) = minAdjacent s := by
  have h := Finset.min'_mem (Finset.univ.image (fun i : Fin 5 => s i * s (i + 1)))
    (Finset.univ_nonempty.image _)
  obtain ⟨t, _, ht⟩ := Finset.mem_image.mp h
  exact ⟨t, ht⟩

private theorem count_with (s : Fin 5 → ℕ) (S : Finset (Vertex s))
    (d : DecidablePred (fun e : Sym2 (Vertex s) => ∀ x ∈ e, ∀ y ∈ e, (x ∈ S ↔ y ∈ S))) :
    (@Finset.filter _ _ d (graph s).edgeFinset).card = ∑ i : Fin 5,
      (inside s S i * inside s S (i + 1) + outside s S i * outside s S (i + 1)) := by
  convert mono_count s S using 1
  congr 2

open scoped Classical

/-- All deletion counts attainable by bipartite spanning subgraphs. -/
def deletionCounts (s : Fin 5 → ℕ) : Set ℕ :=
  {d | ∃ H : SimpleGraph (Vertex s), H ≤ graph s ∧ H.IsBipartite ∧
    ((graph s).edgeFinset \ H.edgeFinset).card = d}

/-- A bipartite spanning subgraph within budget `k` exists precisely when
the budget covers the lightest link. -/
theorem deletion_budget_iff (s : Fin 5 → ℕ) (k : ℕ) :
    (∃ H : SimpleGraph (Vertex s), H ≤ graph s ∧ H.IsBipartite ∧
      ((graph s).edgeFinset \ H.edgeFinset).card ≤ k) ↔ minAdjacent s ≤ k := by
  classical
  rw [← CutBridge.cut_iff_deletion (graph s) k]
  constructor
  · rintro ⟨S, hS⟩
    rw [count_with s S] at hS
    refine le_trans ?_ hS
    apply mono_lower (inside s S) (outside s S) (minAdjacent s)
    intro i
    simpa only [inside_add_outside] using minAdjacent_le s i
  · intro hk
    obtain ⟨t, ht⟩ := minAdjacent_attained s
    obtain ⟨b, hb⟩ := pure_pattern_cost s t
    let S := Finset.univ.filter (fun v : Vertex s => b v.1 = true)
    have hin (i : Fin 5) : inside s S i = if b i = true then s i else 0 := by
      cases hi : b i <;> simp [inside, S, hi]
    have hout (i : Fin 5) : outside s S i = if b i = true then 0 else s i := by
      cases hi : b i <;> simp [outside, S, hi]
    refine ⟨S, ?_⟩
    rw [count_with s S]
    simpa only [hin, hout, hb, ht] using hk

/-- The smallest attainable deletion count, over *all* bipartite spanning
subgraphs, is the minimum product of the sizes of adjacent parts. -/
theorem minimum_deletions (s : Fin 5 → ℕ) : IsLeast (deletionCounts s) (minAdjacent s) := by
  constructor
  · obtain ⟨H, hsub, hbip, hcost⟩ := (deletion_budget_iff s _).2 le_rfl
    refine ⟨H, hsub, hbip, le_antisymm hcost ?_⟩
    exact (deletion_budget_iff s _).1 ⟨H, hsub, hbip, le_rfl⟩
  · rintro d ⟨H, hsub, hbip, hd⟩
    exact (deletion_budget_iff s d).1 ⟨H, hsub, hbip, hd.le⟩

end PentagonMinimum

section PentagonExample

def exampleSizes : Fin 5 → ℕ := ![4, 5, 4, 5, 5]

/-- Put parts 0, 1 and 3 on one side, and parts 2 and 4 on the other. -/
def exampleCut : Finset (Vertex exampleSizes) :=
  Finset.univ.filter (fun v => v.1 = 0 ∨ v.1 = 1 ∨ v.1 = 3)

/-- These are the vertex count and the undirected edge count of the actual graph. -/
theorem example_order_and_size :
    Fintype.card (Vertex exampleSizes) = 23 ∧ (graph exampleSizes).edgeFinset.card = 105 := by
  classical
  constructor
  · rw [show Fintype.card (Vertex exampleSizes) = ∑ i, exampleSizes i by
      simp [Vertex]]
    decide
  · calc
      (graph exampleSizes).edgeFinset.card = ∑ i, exampleSizes i * exampleSizes (i + 1) := by
        simpa [inside, outside] using mono_count exampleSizes Finset.univ
      _ = 105 := by decide

/-- The only edges lying on the same side of this cut join parts 0 and 1. -/
theorem example_cut_cost :
    ((graph exampleSizes).edgeFinset.filter (fun e => ∀ x ∈ e, ∀ y ∈ e,
      (x ∈ exampleCut ↔ y ∈ exampleCut))).card = 20 := by
  rw [mono_count]
  decide

/-- Twenty is attained, and every bipartite spanning subgraph needs at least twenty deletions. -/
theorem example_minimum_deletions : IsLeast (deletionCounts exampleSizes) 20 := by
  have h : minAdjacent exampleSizes = 20 := by decide
  rw [← h]
  exact minimum_deletions exampleSizes

end PentagonExample

end Erdos23.UnequalPentagon
