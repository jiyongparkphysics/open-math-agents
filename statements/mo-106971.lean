import Mathlib

/-!
# Homotopy type of TOP(4)/PL(4)

Source: Ricardo Andrade, https://mathoverflow.net/questions/106971 (CC BY-SA).

The author asks whether TOP(4)/PL(4) fails to have the homotopy type of
K(ℤ/2, 3). We use the author's simplicial model: realize the quotient of
the singular group of TOP(4) by the simplicial group of fibre-preserving
PL homeomorphisms. The previously known facts in other dimensions and the
connectivity bound in dimension four are background to the question.
-/

namespace OMA.S_mo_106971

abbrev E := Fin 4 → ℝ
abbrev Delta (k : ℕ) := ↥(stdSimplex ℝ (Fin (k + 1)))
abbrev Prism (k : ℕ) := Delta k × E
abbrev Ambient (k : ℕ) := (Fin (k + 1) → ℝ) × E

def coords {k : ℕ} (z : Prism k) : Ambient k := (z.1.val, z.2)

/-- A simplex of the singular group of TOP(4), in its adjoint description. -/
abbrev Family (k : ℕ) :=
  {f : Prism k ≃ₜ Prism k // ∀ z, (f z).1 = z.1}

/-- A closed convex polyhedron in the ambient affine space. -/
def IsPolyhedron {k : ℕ} (P : Set (Ambient k)) : Prop :=
  ∃ (m : ℕ) (a : Fin m → Ambient k →ᵃ[ℝ] ℝ), P = {x | ∀ i, a i x ≤ 0}

/-- Near every point a fibre map is affine on finitely many polyhedral pieces.
Only its Euclidean coordinate needs testing, since its simplex coordinate is
the identity. The neighbourhoods are relative to the prism, also at its boundary. -/
def IsPiecewiseAffine {k : ℕ} (f : Prism k → Prism k) : Prop :=
  ∀ z, ∃ U : Set (Prism k), IsOpen U ∧ z ∈ U ∧
    ∃ (m : ℕ) (P : Fin m → Set (Ambient k)) (a : Fin m → Ambient k →ᵃ[ℝ] E),
      (∀ i, IsPolyhedron (P i)) ∧
      (∀ w ∈ U, ∃ i, coords w ∈ P i) ∧
      ∀ i, ∀ w ∈ U, coords w ∈ P i → (f w).2 = a i (coords w)

/-- Two singular simplices give the same coset if f⁻¹ ∘ g is a PL
homeomorphism of the prism over the simplex. -/
def SameCoset {k : ℕ} (f g : Family k) : Prop :=
  let h := g.val.trans f.val.symm
  IsPiecewiseAffine h ∧ IsPiecewiseAffine h.symm

/-- Before gluing, each labelled simplex is a separate topological summand. -/
abbrev Raw := Σ k : ℕ, Σ _ : Family k, Delta k

/-- Generators for the identifications in the realization. The second clause
identifies a point of a pulled-back family with its image in the original
simplex, for every face, degeneracy, and composite simplex map. -/
def Glue (x y : Raw) : Prop :=
  (∃ (k : ℕ) (f g : Family k) (t : Delta k),
    SameCoset f g ∧ x = ⟨k, f, t⟩ ∧ y = ⟨k, g, t⟩) ∨
  ∃ (k l : ℕ) (θ : Fin (k + 1) →o Fin (l + 1))
    (f : Family k) (g : Family l) (t : Delta k),
    (∀ (s : Delta k) (v : E), (f.val (s, v)).2 = (g.val (stdSimplex.map θ s, v)).2) ∧
    x = ⟨k, f, t⟩ ∧ y = ⟨l, g, stdSimplex.map θ t⟩

/-- The disjoint union and quotient carry their usual topologies from Mathlib. -/
abbrev TOPoverPL := Quot Glue

/-- For a CW complex, these homotopy groups characterize K(ℤ/2, 3)
up to homotopy equivalence. A geometric realization has CW type. -/
def HasKZ2Type (X : Type) [TopologicalSpace X] : Prop :=
  PathConnectedSpace X ∧
  (∀ x : X, Nonempty (HomotopyGroup.Pi 3 X x ≃* Multiplicative (ZMod 2))) ∧
  ∀ (j : ℕ) (x : X), 0 < j → j ≠ 3 → Subsingleton (HomotopyGroup.Pi j X x)

theorem main : ¬ HasKZ2Type TOPoverPL := by
  sorry

end OMA.S_mo_106971
