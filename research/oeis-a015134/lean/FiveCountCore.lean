import Mathlib.Dynamics.PeriodicPts.Lemmas
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.NormNum

open Function Finset

namespace FiveCount

noncomputable def cycleSet {α : Type*} [DecidableEq α] (f : α → α) (x : α) : Finset α :=
  (range (minimalPeriod f x)).image fun i => f^[i] x

private theorem cycleSet_eq {α : Type*} [DecidableEq α] (f : α → α) (x : α) :
    cycleSet f x = (periodicOrbit f x).toFinset := by
  ext z
  simp [cycleSet, periodicOrbit]

theorem cycleSet_card {α : Type*} [DecidableEq α] (f : α → α) (x : α) :
    (cycleSet f x).card = minimalPeriod f x := by
  unfold cycleSet
  rw [card_image_of_injOn, card_range]
  simpa using (iterate_injOn_Iio_minimalPeriod (f := f) (x := x))

theorem cycleSet_weight {α : Type*} [Fintype α] [DecidableEq α] (f : α → α)
    (hf : Injective f) :
    (((univ.image (cycleSet f)).card : ℕ) : ℚ) =
      ∑ x : α, (1 : ℚ) / minimalPeriod f x := by
  classical
  have per (x : α) : x ∈ periodicPts f := by
    rw [injective_iff_periodicPts_eq_univ.mp hf]; trivial
  have self (x : α) : x ∈ cycleSet f x :=
    mem_image.mpr ⟨0, mem_range.mpr (minimalPeriod_pos_of_mem_periodicPts (per x)), rfl⟩
  have same {x y : α} (hy : y ∈ cycleSet f x) : cycleSet f y = cycleSet f x := by
    obtain ⟨i,_,rfl⟩ := mem_image.mp hy
    simp only [cycleSet_eq, periodicOrbit_apply_iterate_eq (per x) i]
  let orbit := cycleSet f
  have fiber (x : α) : univ.filter (fun y => orbit y = orbit x) = orbit x := by
    ext y
    simp only [mem_filter, mem_univ, true_and]
    exact ⟨fun h => h ▸ self y, fun h => same h⟩
  calc
    _ = ∑ _c ∈ univ.image orbit, (1 : ℚ) := by simp [orbit]
    _ = ∑ c ∈ univ.image orbit, ∑ y ∈ univ.filter (fun y => orbit y = c),
          (1 : ℚ) / minimalPeriod f y := by
      apply sum_congr rfl
      intro c hc
      obtain ⟨x,_,rfl⟩ := mem_image.mp hc
      rw [fiber]
      have eqterm {y : α} (hy : y ∈ orbit x) : minimalPeriod f y = minimalPeriod f x := by
        simpa only [← cycleSet_card] using congrArg Finset.card (same hy)
      calc
        1 = (orbit x).card * ((1:ℚ) / minimalPeriod f x) := by
          have hp := minimalPeriod_pos_of_mem_periodicPts (per x)
          simp [orbit, cycleSet_card, ne_of_gt hp]
        _ = ∑ y ∈ orbit x, (1:ℚ) / minimalPeriod f y := by
          rw [← nsmul_eq_mul, ← sum_const]
          exact sum_congr rfl (fun y hy => by rw [eqterm hy])
    _ = _ := by
      exact sum_fiberwise_of_maps_to (fun x hx => mem_image_of_mem orbit hx) _
end FiveCount