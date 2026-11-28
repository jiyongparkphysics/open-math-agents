import A183244.ArmDef
import A183244.WordDef
import A183244.WordDown
import Mathlib.Logic.Equiv.Sum

namespace OMA.Displacement.AllRows

open Finset

private abbrev Fixed {s : ℕ} (w : Fin s → Bool) :=
  {f : Fin s ↪ Outer s // (∀ i, Allowed i (f i)) ∧ ∀ i, (f i).isLeft = w i}

private abbrev Up {α : Type*} [LE α] (p : α → Prop) :=
  {f : {x // p x} ↪ α // ∀ i, i.val ≤ f i}

private theorem up_count {α : Type*} [Fintype α] [LinearOrder α] (p : α → Prop) [DecidablePred p] :
    Nat.card (Up p) = ∏ x : Subtype p, (1 + (univ.filter (fun y : α => x.val < y ∧ ¬ p y)).card) := by
  exact down_count (α := αᵒᵈ) (p := fun x => p (OrderDual.ofDual x))

private abbrev Pieces {s : ℕ} (w : Fin s → Bool) :=
  (Down (fun i => w i = true)) ×
    (Up (fun i => ¬ w i = true))

private def lowerPart {s : ℕ} {w : Fin s → Bool} (f : Fixed w) : Down (fun i => w i = true) := by
  let g (i : {i // w i = true}) := (f.val i).getLeft ((f.property.2 i).trans i.property)
  have hg (i : {i // w i = true}) : Sum.inl (g i) = f.val i := Sum.inl_getLeft _ _
  refine ⟨⟨g,fun i j h => Subtype.ext (f.val.injective ((hg i).symm.trans ((congrArg Sum.inl h).trans (hg j))))⟩, ?_⟩
  intro i
  have h := f.property.1 i
  rw [← hg i] at h
  exact h

private def upperPart {s : ℕ} {w : Fin s → Bool} (f : Fixed w) :
    Up (fun i => ¬ w i = true) := by
  let g (i : {i // ¬ w i = true}) := (f.val i).getRight (Sum.isLeft_eq_false.mp ((f.property.2 i).trans (by simpa using i.property)))
  have hg (i : {i // ¬ w i = true}) : Sum.inr (g i) = f.val i := Sum.inr_getRight _ _
  refine ⟨⟨g,fun i j h => Subtype.ext (f.val.injective ((hg i).symm.trans ((congrArg Sum.inr h).trans (hg j))))⟩, ?_⟩
  intro i
  have h := f.property.1 i
  rw [← hg i] at h
  exact h

private def glue {s : ℕ} {w : Fin s → Bool} (p : Pieces w) : Fixed w := by
  let g (i : Fin s) : Outer s := if h : w i = true then Sum.inl (p.1.val ⟨i,h⟩)
    else Sum.inr (p.2.val ⟨i,h⟩)
  have hi : Function.Injective g := by
    intro i j hij
    by_cases a : w i = true <;> by_cases b : w j = true
    · rw [show g i = Sum.inl (p.1.val ⟨i,a⟩) from dif_pos a,
          show g j = Sum.inl (p.1.val ⟨j,b⟩) from dif_pos b] at hij
      exact congrArg Subtype.val (p.1.val.injective (Sum.inl.inj hij))
    · simp [g,a,b] at hij
    · simp [g,a,b] at hij
    · rw [show g i = Sum.inr (p.2.val ⟨i,a⟩) from dif_neg a,
          show g j = Sum.inr (p.2.val ⟨j,b⟩) from dif_neg b] at hij
      exact congrArg Subtype.val (p.2.val.injective (Sum.inr.inj hij))
  refine ⟨⟨g,hi⟩, ?_, ?_⟩
  · intro i
    change Allowed i (g i)
    by_cases h : w i = true
    · rw [show g i = Sum.inl (p.1.val ⟨i,h⟩) from dif_pos h]
      exact p.1.property ⟨i,h⟩
    · rw [show g i = Sum.inr (p.2.val ⟨i,h⟩) from dif_neg h]
      exact p.2.property ⟨i,h⟩
  · intro i
    change (g i).isLeft = w i
    cases h : w i <;> simp [g,h]

private def fixedEquiv {s : ℕ} (w : Fin s → Bool) : Fixed w ≃ Pieces w where
  toFun f := (lowerPart f,upperPart f)
  invFun := glue
  left_inv f := by
    apply Subtype.ext
    apply Function.Embedding.ext
    intro i
    change (if h : w i = true then Sum.inl ((lowerPart f).val ⟨i,h⟩) else Sum.inr ((upperPart f).val ⟨i,h⟩)) = f.val i
    split
    · exact Sum.inl_getLeft _ _
    · exact Sum.inr_getRight _ _
  right_inv p := by
    apply Prod.ext <;> apply Subtype.ext <;> apply Function.Embedding.ext
    · intro i
      simp [lowerPart,glue,i.property]
    · intro i
      simp [upperPart,glue,i.property]

private theorem fixedCard {s : ℕ} (w : Fin s → Bool) : Nat.card (Fixed w) = wordWeight w := by
  classical
  rw [Nat.card_congr (fixedEquiv w),Nat.card_prod,down_count,up_count]
  unfold wordWeight
  rw [← Fintype.prod_subtype_mul_prod_subtype (fun i => w i = true) (wordDegree w)]
  congr 1
  · apply prod_congr rfl
    intro i _
    simp [wordDegree,i.property]
  · apply prod_congr rfl
    intro i _
    simp [wordDegree,i.property]

private abbrev Words (s k : ℕ) :=
  {w : Fin s → Bool // (univ.filter (fun i : Fin s => w i = true)).card = k}

private noncomputable def armWord {s k : ℕ} (f : Arm s k) : Words s k :=
  ⟨fun i => (f.val i).isLeft, f.property.2⟩

private def fiberEquiv {s k : ℕ} (w : Words s k) : {f : Arm s k // armWord f = w} ≃ Fixed w.val where
  toFun f := ⟨f.val.val, f.val.property.1, fun i => congrFun (congrArg Subtype.val f.property) i⟩
  invFun f := by
    have hw : (fun i => (f.val i).isLeft) = w.val := funext f.property.2
    have hk : leftCount f.val = k := by
      unfold leftCount
      simpa only [← hw] using w.property
    exact ⟨⟨f.val,f.property.1,hk⟩,Subtype.ext hw⟩
  left_inv := fun _ => rfl
  right_inv := fun _ => rfl

theorem W_wordSum (s k : ℕ) : W s k = wordSum s k := by
  classical
  unfold W wordSum
  rw [Nat.card_congr (Equiv.sigmaFiberEquiv (@armWord s k)).symm,Nat.card_sigma]
  apply sum_congr rfl
  intro w _
  exact (Nat.card_congr (fiberEquiv w)).trans (fixedCard w.val)

end OMA.Displacement.AllRows
