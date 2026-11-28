import A183244.BlockDef
import Mathlib.Data.Fin.Rev
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Logic.Equiv.Sum

namespace OMA.Displacement.AllRows
open Finset Equiv Function

abbrev EmptySlot {s : ℕ} (f : Fin s ↪ Outer s) (b : Bool) :=
  {j : Fin s // outerSide b j ∉ Set.range f}

abbrev ArmSlots {s : ℕ} (f : Fin s ↪ Outer s) :=
  Fin s ⊕ (EmptySlot f true ⊕ EmptySlot f false)

def slotValue {s : ℕ} (f : Fin s ↪ Outer s) : ArmSlots f → Outer s
  | .inl i => f i
  | .inr (.inl x) => .inl x.val
  | .inr (.inr x) => .inr x.val

noncomputable def slotEquiv {s : ℕ} (f : Fin s ↪ Outer s) : ArmSlots f ≃ Outer s := by
  classical
  apply Equiv.ofBijective (slotValue f)
  constructor
  · rintro (i|⟨j⟩|⟨j⟩) (t|⟨u⟩|⟨u⟩) h <;> dsimp [slotValue] at h
    · simp [f.injective h]
    · exact False.elim (u.property ⟨i,h⟩)
    · exact False.elim (u.property ⟨i,h⟩)
    · exact False.elim (j.property ⟨t,h.symm⟩)
    · simp_all [Subtype.ext_iff]
    · cases h
    · exact False.elim (j.property ⟨t,h.symm⟩)
    · cases h
    · simp_all [Subtype.ext_iff]
  · intro o
    by_cases h : o ∈ Set.range f
    · obtain ⟨i,rfl⟩ := h
      exact ⟨.inl i,rfl⟩
    · cases o with
      | inl j => exact ⟨.inr (.inl ⟨j,h⟩),rfl⟩
      | inr j => exact ⟨.inr (.inr ⟨j,h⟩),rfl⟩

private def leftAt {s : ℕ} (f : Fin s ↪ Outer s) (i : {i // (f i).isLeft}) : Fin s :=
  (f i.val).getLeft i.property

private theorem leftAt_spec {s : ℕ} (f : Fin s ↪ Outer s) (i : {i // (f i).isLeft}) :
    Sum.inl (leftAt f i) = f i.val := by
  exact Sum.inl_getLeft _ _

theorem card_slots {s : ℕ} (f : Fin s ↪ Outer s) :
    Nat.card (EmptySlot f true) + leftCount f = s ∧
    Nat.card (EmptySlot f false) = leftCount f := by
  classical
  let used := {i : Fin s // (f i).isLeft}
  let take : used ⊕ EmptySlot f true → Fin s := Sum.elim (leftAt f) Subtype.val
  have htake : Bijective take := by
    constructor
    · rintro (i|j) (t|u) h
      · have eq := congrArg (Sum.inl (β := Fin s)) h
        change Sum.inl (leftAt f i) = Sum.inl (leftAt f t) at eq
        rw [leftAt_spec, leftAt_spec] at eq
        exact congrArg Sum.inl (Subtype.ext (f.injective eq))
      · have eq := congrArg (Sum.inl (β := Fin s)) h
        change Sum.inl (leftAt f i) = Sum.inl u.val at eq
        rw [leftAt_spec] at eq
        exact False.elim (u.property ⟨_,eq⟩)
      · have eq := congrArg (Sum.inl (β := Fin s)) h
        change Sum.inl j.val = Sum.inl (leftAt f t) at eq
        rw [leftAt_spec] at eq
        exact False.elim (j.property ⟨_,eq.symm⟩)
      · exact congrArg Sum.inr (Subtype.ext h)
    · intro j
      by_cases h : outerSide true j ∈ Set.range f
      · obtain ⟨i,hi⟩ := h
        let x : used := ⟨i,by simp [hi,outerSide]⟩
        refine ⟨.inl x, Sum.inl.inj (β := Fin s) ?_⟩
        exact (leftAt_spec f x).trans hi
      · exact ⟨.inr ⟨j,h⟩,rfl⟩
  have total := Nat.card_congr (slotEquiv f)
  have left := Nat.card_congr (Equiv.ofBijective take htake)
  have usedCount : Nat.card used = leftCount f := by
    simp [used, leftCount, Nat.card_eq_fintype_card, Fintype.card_subtype]
  change Nat.card (Fin s ⊕ (EmptySlot f true ⊕ EmptySlot f false)) =
    Nat.card (Fin s ⊕ Fin s) at total
  simp only [Nat.card_sum, Nat.card_fin] at total left
  omega

end OMA.Displacement.AllRows
