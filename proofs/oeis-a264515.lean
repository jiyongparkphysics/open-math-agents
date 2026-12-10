import OMAStatements.S_oeis_a264515
import Mathlib.GroupTheory.Perm.Finite
import Mathlib.Data.Fin.Basic
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Sum.Basic
import Mathlib.Logic.Equiv.Set

/-!
We reuse the disjoint-union argument from our A264273 proof (signed revision
4e2f136543f3d67c8099c46d9cfdb3b2856a4ff6). Each of the two column parities
becomes the directed board defining A264507 after exchanging the axes and
reflecting the long coordinate.
-/

namespace OMA.PermBlocks

variable {V W α β : Type*}

def Legal (R : V → V → Prop) := {σ : Equiv.Perm V // ∀ x, R x (σ x)}

def sumRel (R : α → α → Prop) (S : β → β → Prop) : α ⊕ β → α ⊕ β → Prop
  | .inl a, .inl b => R a b
  | .inr a, .inr b => S a b
  | _, _ => False

def transport (e : V ≃ W) (R : V → V → Prop) (S : W → W → Prop)
    (h : ∀ x y, R x y ↔ S (e x) (e y)) : Legal R ≃ Legal S :=
  e.permCongr.subtypeEquiv (fun σ => by
    constructor
    · intro hσ w
      simpa using (h (e.symm w) (σ (e.symm w))).mp (hσ (e.symm w))
    · intro hσ x
      apply (h x (σ x)).mpr
      simpa using hσ (e x))

/-- A legal permutation of the disjoint union is a pair of legal permutations. -/
noncomputable def split [Finite α] [Finite β] (R : α → α → Prop) (S : β → β → Prop) :
    Legal (sumRel R S) ≃ (Legal R × Legal S) := by
  let join : Legal R × Legal S → Legal (sumRel R S) := fun p =>
    ⟨Equiv.sumCongr p.1.val p.2.val, fun x => by cases x with
      | inl x => exact p.1.property x
      | inr x => exact p.2.property x⟩
  have hinj : Function.Injective join := by
    intro p q h
    apply Subtype.val_injective.prodMap Subtype.val_injective
    exact Equiv.Perm.sumCongrHom_injective (congrArg Subtype.val h)
  have hsurj : Function.Surjective join := by
    rintro ⟨σ, hσ⟩
    have left : Set.MapsTo σ (Set.range Sum.inl) (Set.range Sum.inl) := by
      rintro _ ⟨a, rfl⟩
      have h := hσ (.inl a)
      cases hv : σ (.inl a) with
      | inl b => exact ⟨b, rfl⟩
      | inr b => simp [hv, sumRel] at h
    obtain ⟨⟨l, r⟩, rfl⟩ := Equiv.Perm.mem_sumCongrHom_range_of_perm_mapsTo_inl left
    exact ⟨(⟨l, fun a => hσ (.inl a)⟩, ⟨r, fun b => hσ (.inr b)⟩), rfl⟩
  exact (Equiv.ofBijective join ⟨hinj, hsurj⟩).symm

end OMA.PermBlocks

namespace OMA.S_oeis_a264515

private def classify {n : ℕ} (u : Wide n) : Narrow n ⊕ Narrow n :=
  let v : Narrow n := (⟨u.2.val / 2, by have := u.2.isLt; omega⟩, u.1.rev)
  if u.2.val % 2 = 0 then .inl v else .inr v

private def restore {n : ℕ} : Narrow n ⊕ Narrow n → Wide n
  | .inl (j, k) => (k.rev, ⟨2 * j.val, by have := j.isLt; omega⟩)
  | .inr (j, k) => (k.rev, ⟨2 * j.val + 1, by have := j.isLt; omega⟩)

/-- The column parity picks a component. Its coordinates are the half-column
and the reflected original row. -/
private def boards (n : ℕ) : Wide n ≃ Narrow n ⊕ Narrow n where
  toFun := classify
  invFun := restore
  left_inv := by
    rintro ⟨i, c⟩
    by_cases hc : c.val % 2 = 0 <;> simp [classify, restore, hc, Fin.ext_iff] <;> omega
  right_inv := by
    rintro (⟨j, k⟩ | ⟨j, k⟩)
    · have h : (2 * j.val) % 2 = 0 := by omega
      simp [classify, restore, h]
    · simp [classify, restore, Fin.ext_iff]
      omega

private theorem boards_move (n : ℕ) (u v : Wide n) :
    wideMove u v ↔ OMA.PermBlocks.sumRel narrowMove narrowMove (boards n u) (boards n v) := by
  rcases u with ⟨i, c⟩
  rcases v with ⟨j, d⟩
  have hi := i.isLt
  have hj := j.isLt
  by_cases hc : c.val % 2 = 0 <;> by_cases hd : d.val % 2 = 0 <;>
    simp [boards, classify, hc, hd, OMA.PermBlocks.sumRel, wideMove, narrowMove] <;> omega

end OMA.S_oeis_a264515

open OMA.S_oeis_a264515 OMA.PermBlocks in
theorem OMA.solution : type_of% @OMA.S_oeis_a264515.main := by
  intro n _
  let e := (transport (boards n) wideMove (sumRel narrowMove narrowMove) (boards_move n)).trans
    (split narrowMove narrowMove)
  simpa only [a515, a507, pow_two, Legal] using (Nat.card_congr e).trans (Nat.card_prod _ _)
