import A183244.BlockDef
import A183244.Board.ClassDef
import Mathlib.Data.Fintype.BigOperators
import Mathlib.SetTheory.Cardinal.Finite

namespace OMA.Displacement.AllRows
open Finset

private def encode (s : ℕ) : Blocks s → Fin (2*s+s)
  | .inl i => ⟨s+i.val, by have := i.isLt; omega⟩
  | .inr (.inl i) => ⟨i.val, by have := i.isLt; omega⟩
  | .inr (.inr i) => ⟨s+s+i.val, by have := i.isLt; omega⟩

private def decode (s : ℕ) (i : Fin (2*s+s)) : Blocks s :=
  if h : i.val < s then .inr (.inl ⟨i.val,h⟩)
  else if h' : i.val < s+s then .inl ⟨i.val-s, by omega⟩
  else .inr (.inr ⟨i.val-(s+s), by have := i.isLt; omega⟩)

private def position (s : ℕ) : Blocks s ≃ Fin (2*s+s) where
  toFun := encode s
  invFun := decode s
  left_inv x := by
    rcases x with i | (i|i) <;> have hi := i.isLt <;>
      simp only [decode, encode] <;> split_ifs <;> simp_all <;> omega
  right_inv i := by
    apply Fin.ext
    unfold decode
    split_ifs <;> simp only [encode] <;> omega

private theorem numbered_edge (s : ℕ) (x y : Blocks s) :
    blockEdge x y ↔ (s : ℤ) ≤ |(((position s y).val : ℤ) - (position s x).val)| := by
  rcases x with i | (i|i) <;> rcases y with j | (j|j) <;>
    have hi := i.isLt <;> have hj := j.isLt <;>
    simp [blockEdge, Allowed, position, encode, le_abs] <;> omega

private theorem numbered_left (s : ℕ) (x : Blocks s) :
    (position s x).val < s ↔ onSide true x := by
  rcases x with i | (i|i) <;> have := i.isLt <;> simp [position, encode, onSide] <;> omega

private theorem numbered_right (s : ℕ) (x : Blocks s) :
    s+s ≤ (position s x).val ↔ onSide false x := by
  rcases x with i | (i|i) <;> have := i.isLt <;> simp [position, encode, onSide] <;> omega

private theorem numbered_legal (s : ℕ) (p : Equiv.Perm (Blocks s)) :
    gapOK ((position s).permCongr p) ↔ blocksLegal p := by
  constructor
  · intro h x
    apply (numbered_edge s x (p x)).mpr
    simpa only [Equiv.permCongr_apply, Equiv.symm_apply_apply] using h (position s x)
  · intro h i
    obtain ⟨x,rfl⟩ := (position s).surjective i
    simpa only [Equiv.permCongr_apply, Equiv.symm_apply_apply] using
      (numbered_edge s x (p x)).mp (h x)

private theorem numbered_NE (s : ℕ) (p : Equiv.Perm (Blocks s)) :
    northEast s s ((position s).permCongr p) = crossCount p true := by
  classical
  unfold northEast crossCount
  rw [card_filter, card_filter, ← Equiv.sum_comp (position s)]
  simp only [Equiv.permCongr_apply, Equiv.symm_apply_apply, numbered_left, numbered_right,
    Fintype.sum_sum_type]
  simp [onSide, outerSide]

private theorem numbered_SW (s : ℕ) (p : Equiv.Perm (Blocks s)) :
    southWest s s ((position s).permCongr p) = crossCount p false := by
  classical
  unfold southWest crossCount
  rw [card_filter, card_filter, ← Equiv.sum_comp (position s)]
  simp only [Equiv.permCongr_apply, Equiv.symm_apply_apply, numbered_left, numbered_right,
    Fintype.sum_sum_type]
  simp [onSide, outerSide]

theorem physical_class (s k l : ℕ) :
    classCount s s k l = Nat.card {p : Equiv.Perm (Blocks s) //
      blocksLegal p ∧ crossCount p true = k ∧ crossCount p false = l} := by
  classical
  unfold classCount
  rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
  symm
  apply Nat.card_congr
  apply (position s).permCongr.subtypeEquiv
  intro p
  rw [numbered_legal, numbered_NE, numbered_SW]

end OMA.Displacement.AllRows
