import A183244.Board.ClassDef
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.Group.Abs

namespace OMA.Displacement

open Finset

theorem northEast_symm (s n : ℕ) (p : BoardPerm s n) :
    northEast s n p.symm = southWest s n p := by
  classical
  unfold northEast southWest
  rw [card_filter, card_filter]
  rw [← Equiv.sum_comp p (fun i => if i.val < s ∧ n+s ≤ (p.symm i).val then (1:ℕ) else 0)]
  simp [and_comm]

theorem southWest_symm (s n : ℕ) (p : BoardPerm s n) :
    southWest s n p.symm = northEast s n p := by
  simpa only [Equiv.symm_symm] using (northEast_symm s n p.symm).symm

theorem gapOK_symm {s n : ℕ} (p : BoardPerm s n) : gapOK p.symm ↔ gapOK p := by
  constructor
  · intro h i
    rw [abs_sub_comm]
    simpa only [Equiv.symm_apply_apply] using h (p i)
  · intro h i
    rw [abs_sub_comm]
    simpa only [Equiv.apply_symm_apply] using h (p.symm i)

/-- Inverting the permutation interchanges the two distinguished rectangles. -/
theorem classCount_symm (s n k l : ℕ) : classCount s n k l = classCount s n l k := by
  classical
  unfold classCount
  apply card_bij (fun p _ => p.symm)
  · intro p hp
    simpa only [mem_filter, mem_univ, true_and, gapOK_symm, northEast_symm,
      southWest_symm, and_left_comm, and_comm, and_assoc] using hp
  · intro a _ b _ ab
    simpa only [Equiv.symm_symm] using congrArg Equiv.symm ab
  · intro p hp
    refine ⟨p.symm, ?_, by simp⟩
    simpa only [mem_filter, mem_univ, true_and, gapOK_symm, northEast_symm,
      southWest_symm, and_left_comm, and_comm, and_assoc] using hp

private def middle (s : ℕ) (x : Fin (2*s+s)) : Prop := s ≤ x.val ∧ x.val < s+s
private instance (s : ℕ) (x : Fin (2*s+s)) : Decidable (middle s x) :=
  inferInstanceAs (Decidable (s ≤ x.val ∧ x.val < s+s))

private theorem middle_sum (s : ℕ) :
    ∑ i : Fin (2*s+s), (if middle s i then (1:ℕ) else 0) = s := by
  rw [← card_filter]
  calc
    _ = (range s).card := by
      apply card_bij (fun i _ => i.val - s)
      · intro i hi
        have hm := (mem_filter.mp hi).2
        dsimp [middle] at hm
        exact mem_range.mpr (by omega)
      · intro i hi j hj e
        have hi' := (mem_filter.mp hi).2
        have hj' := (mem_filter.mp hj).2
        dsimp [middle] at hi' hj'
        apply Fin.ext
        omega
      · intro y hy
        have ly := mem_range.mp hy
        refine ⟨⟨s+y, by omega⟩, mem_filter.mpr ⟨mem_univ _, ?_⟩, ?_⟩
        · change s ≤ s+y ∧ s+y < s+s
          omega
        · change s+y-s=y
          omega
    _ = _ := card_range s

theorem diagonal_occupancy (s : ℕ) (p : BoardPerm s s) (hp : gapOK p) :
    northEast s s p + southWest s s p = s := by
  classical
  have unit (i : Fin (2*s+s)) :
      (if i.val < s ∧ s+s ≤ (p i).val then 1 else 0) +
      (if s+s ≤ i.val ∧ (p i).val < s then 1 else 0) +
      (if middle s i then 1 else 0) + (if middle s (p i) then 1 else 0) = (1:ℕ) := by
    have h := hp i
    have hi := i.isLt
    have hj := (p i).isLt
    have hor : (s : ℤ) ≤ ((p i).val : ℤ) - i.val ∨
        (s : ℤ) ≤ (i.val : ℤ) - (p i).val := by
      by_cases hsign : 0 ≤ ((p i).val : ℤ) - i.val
      · exact Or.inl (by simpa only [abs_of_nonneg hsign] using h)
      · rw [abs_of_neg (lt_of_not_ge hsign)] at h
        exact Or.inr (by omega)
    by_cases h1 : i.val < s ∧ s+s ≤ (p i).val <;>
      by_cases h2 : s+s ≤ i.val ∧ (p i).val < s <;>
      by_cases h3 : middle s i <;>
      by_cases h4 : middle s (p i) <;>
      simp [h1,h2,h3,h4] <;> dsimp [middle] at h3 h4 <;> omega
  have t := congrArg (fun f : Fin (2*s+s) → ℕ => ∑ i, f i) (funext unit)
  simp only [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at t
  have hperm := Equiv.sum_comp p (fun i => if middle s i then (1:ℕ) else 0)
  rw [hperm, middle_sum] at t
  unfold northEast southWest
  rw [card_filter, card_filter]
  omega

/-- At the base, the three consecutive intervals have size s. No legal edge
stays inside an interval. Exactly s edges can therefore connect the two
outer intervals without meeting the middle interval. -/
theorem base_offdiag (s k l : ℕ) (h : k+l ≠ s) : classCount s s k l = 0 := by
  classical
  unfold classCount
  rw [card_eq_zero, filter_eq_empty_iff]
  intro p _ hp
  exact h (hp.2.1 ▸ hp.2.2 ▸ diagonal_occupancy s p hp.1)

end OMA.Displacement
