import Mathlib.SetTheory.Cardinal.Regular

/-!
# A possible characterization of weakly compact cardinals

Source: https://mathoverflow.net/questions/273242
Credit: @jiyongparkphysics

The question asks whether each of four partition properties characterizes weak
compactness among strongly inaccessible cardinals. We use the classical
two-color partition characterization of weak compactness on this domain.
-/

namespace OMA.S_mo_273242

universe u

abbrev Points (κ : Cardinal.{u}) := κ.ord.ToType

/-- Each two-element subset has exactly one increasing enumeration. -/
abbrev IncreasingPair (κ : Cardinal.{u}) :=
  {p : Points κ × Points κ // p.1 < p.2}

/-- The colors taken on the two-element subsets of a single full-sized set. -/
def PairPartition (κ : Cardinal.{u}) (C : Type) (allowed : Set C → Prop) : Prop :=
  ∀ f : IncreasingPair κ → C, ∃ A : Set (Points κ), Cardinal.mk A = κ ∧
    allowed (f '' {p : IncreasingPair κ | p.val.1 ∈ A ∧ p.val.2 ∈ A})

/-- The colors taken on a full rectangle, with no ordering or disjointness restriction. -/
def RectanglePartition (κ : Cardinal.{u}) (allowed : Set ℕ → Prop) : Prop :=
  ∀ f : Points κ × Points κ → ℕ, ∃ A B : Set (Points κ),
    Cardinal.mk A = κ ∧ Cardinal.mk B = κ ∧ allowed (f '' (A ×ˢ B))

/-- The ordinary homogeneous-pair property with two colors. -/
def WeakCompactPartition (κ : Cardinal.{u}) : Prop :=
  PairPartition κ Bool (fun colors => colors.Subsingleton)

theorem main :
    ∀ κ : Cardinal.{u}, κ.IsInaccessible →
      (RectanglePartition κ Set.Finite ↔ WeakCompactPartition κ) ∧
      (RectanglePartition κ (fun colors => ∃ i j : ℕ, colors ⊆ {i, j}) ↔
        WeakCompactPartition κ) ∧
      (PairPartition κ ℕ (fun colors => ∃ i : ℕ, i ∉ colors) ↔ WeakCompactPartition κ) ∧
      (PairPartition κ ℕ Set.Finite ↔ WeakCompactPartition κ) := by
  sorry

end OMA.S_mo_273242
