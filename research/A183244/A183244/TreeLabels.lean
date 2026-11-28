import A183244.OrderedWord
import Mathlib.Combinatorics.SimpleGraph.Acyclic

namespace OMA.Displacement.AllRows
open Finset

def treeColor {s : ℕ} (w : Fin s → Bool) (x : Fin (s+2)) : Bool :=
  if x.val=0 then false else if h : x.val-1 < s then w ⟨x.val-1,h⟩ else true

abbrev Vertex {s : ℕ} (w : Fin s → Bool) := SideIndex w false ⊕ SideIndex w true

noncomputable def natLabel {s : ℕ} (w : Fin s → Bool) (b : Bool) (i : SideIndex w b) : Fin (s+2) :=
  ⟨label w b i,by
    induction i using Fin.cases with
    | zero => cases b <;> simp [label]
    | succ i => have := (point w b i).val.isLt; simp only [label,Fin.cases_succ]; omega⟩

@[simp] theorem color_label {s : ℕ} (w : Fin s → Bool) (b : Bool) (i : SideIndex w b) :
    treeColor w (natLabel w b i) = b := by
  induction i using Fin.cases with
  | zero =>
    cases b <;> simp [treeColor,natLabel,label]
  | succ i =>
    have hi := (point w b i).val.isLt
    have hc := (mem_filter.mp (point w b i).property).2
    simpa [treeColor,natLabel,label,hi] using hc

private theorem sameLabel {s : ℕ} (w : Fin s → Bool) (b : Bool) : Function.Injective (natLabel w b) := by
  intro x y h
  have hv := congrArg Fin.val h
  induction x using Fin.cases with
  | zero =>
    induction y using Fin.cases with
    | zero => rfl
    | succ j =>
      have hj := (point w b j).val.isLt
      cases b <;> (simp [natLabel,label] at hv; try omega)
  | succ i =>
    induction y using Fin.cases with
    | zero =>
      have hi := (point w b i).val.isLt
      cases b <;> (simp [natLabel,label] at hv; try omega)
    | succ j =>
      apply congrArg Fin.succ
      apply (point w b).injective
      apply Subtype.ext
      apply Fin.ext
      simpa [natLabel,label] using hv

theorem labelSurj {s : ℕ} (w : Fin s → Bool) (x : Fin (s+2)) :
    ∃ i : SideIndex w (treeColor w x), natLabel w (treeColor w x) i = x := by
  by_cases h0 : x.val=0
  · have hc : treeColor w x = false := by simp [treeColor,h0]
    rw [hc]
    exact ⟨0,Fin.ext (by simp [natLabel,label,h0])⟩
  by_cases hi : x.val-1 < s
  · let a : Fin s := ⟨x.val-1,hi⟩
    have hc : treeColor w x = w a := by simp [treeColor,h0,hi,a]
    rw [hc]
    let t : ↥(side w (w a)) := ⟨a,by simp [side]⟩
    refine ⟨((point w (w a)).symm t).succ,Fin.ext ?_⟩
    simp [natLabel,label,t,a]
    omega
  · have hc : treeColor w x = true := by simp [treeColor,h0,hi]
    rw [hc]
    have hx := x.isLt
    refine ⟨0, Fin.ext ?_⟩
    simp only [natLabel,label,Fin.cases_zero,if_true]
    omega

noncomputable def vertexEquiv {s : ℕ} (w : Fin s → Bool) : Vertex w ≃ Fin (s+2) :=
  Equiv.ofBijective (Sum.elim (natLabel w false) (natLabel w true)) (by
    constructor
    · intro x y h
      rcases x with x | x <;> rcases y with y | y
      · exact congrArg Sum.inl (sameLabel w false h)
      · have hh := congrArg (treeColor w) h
        simp at hh
      · have hh := congrArg (treeColor w) h
        simp at hh
      · exact congrArg Sum.inr (sameLabel w true h)
    · intro y
      obtain ⟨i,hi⟩ := labelSurj w y
      by_cases hc : treeColor w y = true
      · revert i
        rw [hc]
        intro i hi
        exact ⟨Sum.inr i,hi⟩
      · have hf : treeColor w y = false := Bool.eq_false_of_not_eq_true hc
        revert i
        rw [hf]
        intro i hi
        exact ⟨Sum.inl i,hi⟩)

@[simp] theorem vertex_inl {s : ℕ} (w : Fin s → Bool) (i : SideIndex w false) :
    vertexEquiv w (Sum.inl i) = natLabel w false i := rfl
@[simp] theorem vertex_inr {s : ℕ} (w : Fin s → Bool) (j : SideIndex w true) :
    vertexEquiv w (Sum.inr j) = natLabel w true j := rfl

end OMA.Displacement.AllRows
