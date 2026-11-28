import A183244.WordDef
import Mathlib.Data.Finset.Sort
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Order.Interval.Finset.Fin

namespace OMA.Displacement.AllRows
open Finset

def side {s : ℕ} (w : Fin s → Bool) (b : Bool) : Finset (Fin s) := univ.filter (fun i => w i = b)

abbrev SideIndex {s : ℕ} (w : Fin s → Bool) (b : Bool) := Fin ((side w b).card + 1)

noncomputable def point {s : ℕ} (w : Fin s → Bool) (b : Bool) : Fin (side w b).card ≃o (side w b) :=
  (side w b).orderIsoOfFin rfl

/-- Each side's index zero is its distinguished endpoint, with labels 0 and s+1. -/
noncomputable def label {s : ℕ} (w : Fin s → Bool) (b : Bool) : SideIndex w b → ℕ :=
  Fin.cases (if b then s+1 else 0) (fun j => ((point w b j).val : ℕ) + 1)

theorem label_false_mono {s : ℕ} (w : Fin s → Bool) : Monotone (label w false) := by
  intro i j h
  induction i using Fin.cases with
  | zero => simp [label]
  | succ i =>
    induction j using Fin.cases with
    | zero => exact (Nat.not_succ_le_zero i h).elim
    | succ j =>
      exact Nat.add_le_add_right ((point w false).monotone (Fin.succ_le_succ_iff.mp h)) 1

theorem label_lt_top {s : ℕ} (w : Fin s → Bool) (i : SideIndex w false) :
    label w false i < s+1 := by
  induction i using Fin.cases with
  | zero => simp [label]
  | succ i => simp [label]

theorem label_true_pos {s : ℕ} (w : Fin s → Bool) (i : SideIndex w true) :
    0 < label w true i := by
  induction i using Fin.cases <;> simp [label]

private theorem card_satisfying_side {s : ℕ} (w : Fin s → Bool) (b : Bool)
    (P : Fin s → Prop) [DecidablePred P] :
    (univ.filter (fun i : Fin (side w b).card => P (point w b i).val)).card =
      (univ.filter (fun j : Fin s => P j ∧ w j = b)).card := by
  apply card_bij (fun i _ => (point w b i).val)
  · intro i hi
    exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hi).2,
      (mem_filter.mp (point w b i).property).2⟩
  · intro i _ j _ h
    exact (point w b).injective (Subtype.ext h)
  · intro j hj
    let v : ↥(side w b) := ⟨j,mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hj).2.2⟩⟩
    refine ⟨(point w b).symm v,mem_filter.mpr ⟨mem_univ _, ?_⟩,?_⟩
    · simpa [v] using (mem_filter.mp hj).2.1
    · simp [v]

private theorem card_succ_cases {n : ℕ} (P : Fin (n+1) → Prop) [DecidablePred P] (h : P 0) :
    (univ.filter P).card = 1 + (univ.filter (fun i : Fin n => P i.succ)).card := by
  rw [card_filter, Fin.sum_univ_succ, card_filter]
  simp [h]

theorem degree_left {s : ℕ} (w : Fin s → Bool) (i : Fin (side w false).card) :
    (univ.filter (fun j : SideIndex w true => label w false i.succ < label w true j)).card =
      wordDegree w (point w false i).val := by
  classical
  rw [card_succ_cases _ (by simp [label])]
  have h := (mem_filter.mp (point w false i).property).2
  simp only [label, Fin.cases_succ, Nat.add_lt_add_iff_right]
  simp only [wordDegree,h,Bool.false_eq_true,if_false]
  exact congrArg (1 + ·)
    (card_satisfying_side w true (fun z : Fin s => (point w false i).val < z))

theorem degree_right {s : ℕ} (w : Fin s → Bool) (j : Fin (side w true).card) :
    (univ.filter (fun i : SideIndex w false => label w false i < label w true j.succ)).card =
      wordDegree w (point w true j).val := by
  classical
  rw [card_succ_cases _ (by simp [label])]
  have h := (mem_filter.mp (point w true j).property).2
  simp only [label, Fin.cases_succ, Nat.add_lt_add_iff_right]
  simp only [wordDegree,h,if_true]
  exact congrArg (1 + ·)
    (card_satisfying_side w false (fun z : Fin s => z < (point w true j).val))

theorem prod_side {s : ℕ} (w : Fin s → Bool) (b : Bool) (f : Fin s → ℕ) :
    (∏ i, f (point w b i).val) = ∏ i ∈ side w b, f i := by
  classical
  calc
    _ = ∏ i : ↥(side w b), f i.val := Equiv.prod_comp (point w b).toEquiv _
    _ = _ := (side w b).prod_attach f

theorem prod_sides {s : ℕ} (w : Fin s → Bool) (f : Fin s → ℕ) :
    (∏ i ∈ side w true, f i) * (∏ i ∈ side w false, f i) = ∏ i, f i := by
  classical
  simpa [side] using (prod_filter_mul_prod_filter_not (s := (univ : Finset (Fin s)))
    (p := fun i => w i = true) (f := f))

end OMA.Displacement.AllRows
