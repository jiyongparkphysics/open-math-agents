import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.BigOperators
import Mathlib.GroupTheory.Perm.Option
import Mathlib.Algebra.BigOperators.Ring.Finset

namespace OMA.Displacement
open Finset Equiv

variable {α : Type*} [DecidableEq α]

def tag (onNew : Prop) (old : α → Prop) : Option α → Prop
  | none => onNew
  | some a => old a

def insertBoard (R : α → α → Prop) (L H : α → Prop) : Option α → Option α → Prop
  | none, none => True
  | none, some y => H y
  | some x, none => L x
  | some x, some y => R x y

def valid (R : α → α → Prop) (p : Perm α) := ∀ x, R x (p x)

def grow (p : Perm α) (x : Option α) : Perm (Option α) :=
  Perm.decomposeOption.symm (x.map p, p)

@[simp] theorem grow_none (p : Perm α) (z : Option α) : grow p none z = z.map p := by
  exact Perm.decomposeOption_symm_of_none_apply p z

@[simp] theorem grow_some_none (p : Perm α) (x : α) : grow p (some x) none = some (p x) := by
  simp [grow, Perm.decomposeOption_symm_apply]

@[simp] theorem grow_some_some (p : Perm α) (x z : α) :
    grow p (some x) (some z) = if z = x then none else some (p z) := by
  by_cases h : z = x
  · subst z; simp [grow, Perm.decomposeOption_symm_apply]
  · have hh : some (p z) ≠ some (p x) := by simpa using h
    simp [grow, Perm.decomposeOption_symm_apply, h, Equiv.swap_apply_of_ne_of_ne, hh]

def grow_bij : (Perm α × Option α) ≃ Perm (Option α) :=
  (show (Perm α × Option α) ≃ (Option α × Perm α) from {
    toFun := fun ⟨p,x⟩ => (x.map p,p)
    invFun := fun ⟨x,p⟩ => (p,x.map p.symm)
    left_inv := by rintro ⟨p, _ | x⟩ <;> simp
    right_inv := by rintro ⟨_ | x, p⟩ <;> simp
  }).trans Perm.decomposeOption.symm

theorem insert_valid {R : α → α → Prop} {L H : α → Prop}
    (hf : ∀ x y, L x → H y → R x y) (p : Perm α) (z : Option α) :
    valid (insertBoard R L H) (grow p z) ↔
      valid R p ∧ tag True (fun x => L x ∧ H (p x)) z := by
  cases z with
  | none =>
    constructor
    · intro h
      exact ⟨fun x => by simpa [insertBoard] using h (some x), trivial⟩
    · rintro ⟨h, _⟩ ( _ | x)
      · trivial
      · simpa [insertBoard] using h x
  | some a =>
    constructor
    · intro h
      have hH : H (p a) := by simpa [insertBoard] using h none
      have hL : L a := by simpa [insertBoard] using h (some a)
      refine ⟨fun j => ?_, hL, hH⟩
      by_cases hj : j = a
      · subst j; exact hf a _ hL hH
      · simpa [hj, insertBoard] using h (some j)
    · rintro ⟨h, hL, hH⟩ ( _ | j)
      · simpa [insertBoard] using hH
      · by_cases hj : j = a
        · subst j; simpa [insertBoard] using hL
        · simpa [hj, insertBoard] using h j

noncomputable def rect [Fintype α] (L H : α → Prop) (p : Perm α) : ℕ := by
  classical
  exact ∑ x : α, if L x ∧ H (p x) then 1 else 0

omit [DecidableEq α] in
theorem rect_symm [Fintype α] (L H : α → Prop) (p : Perm α) :
    rect L H p = rect H L p.symm := by
  classical
  unfold rect
  rw [← Equiv.sum_comp p (fun y => if H y ∧ L (p.symm y) then (1:ℕ) else 0)]
  simp [and_comm]

theorem grow_inv (p : Perm α) (o : Option α) :
    (grow p o).symm = grow p.symm (o.map p) := by
  apply Equiv.ext
  intro i
  apply (grow p o).injective
  rw [Equiv.apply_symm_apply]
  cases o with
  | none => cases i <;> simp
  | some a =>
    cases i with
    | none => simp
    | some b =>
      by_cases hb : b = p a
      · subst b; simp
      · have hs : p.symm b ≠ a := fun h => hb (by simpa using congrArg p h)
        simp [hb, hs]

theorem rect_target [Fintype α] (L H : α → Prop) (p : Perm α) (o : Option α)
    (ho : tag True (fun x => L x ∧ H (p x)) o) :
    rect (tag False L) (tag True H) (grow p o) = rect L H p := by
  classical
  unfold rect
  rw [Fintype.sum_option]
  simp only [tag, false_and, if_false, zero_add]
  apply sum_congr rfl
  intro x _
  cases o with
  | none => simp
  | some a =>
    by_cases hx : x = a
    · subst x
      change L a ∧ H (p a) at ho
      simp [ho.1, ho.2]
    · simp [hx]

theorem rect_source [Fintype α] (L H : α → Prop) (p : Perm α) (o : Option α)
    (ho : tag True (fun x => L x ∧ H (p x)) o) :
    rect (tag True L) (tag False H) (grow p o) = rect L H p := by
  rw [rect_symm, grow_inv, rect_target, ← rect_symm]
  cases o with
  | none => trivial
  | some x =>
    change L x ∧ H (p x) at ho
    simpa [tag] using And.intro ho.2 ho.1

theorem rect_untouched [Fintype α] {L H C D : α → Prop}
    (hc : ∀ x, L x → ¬C x) (p : Perm α) (o : Option α)
    (ho : tag True (fun x => L x ∧ H (p x)) o) :
    rect (tag False C) (tag False D) (grow p o) = rect C D p := by
  classical
  unfold rect
  rw [Fintype.sum_option]
  simp only [tag, false_and, if_false, zero_add]
  apply sum_congr rfl
  intro x _
  cases o with
  | none => simp
  | some a =>
    by_cases hx : x = a
    · subst x
      change L a ∧ H (p a) at ho
      simp [hc a ho.1]
    · simp [hx]

end OMA.Displacement
