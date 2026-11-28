import A183244.Board.ClassDef
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace OMA.Displacement

open Finset

theorem northEast_le (s n : ℕ) (p : BoardPerm s n) : northEast s n p ≤ s := by
  unfold northEast
  conv_rhs => rw [← card_range s]
  apply card_le_card_of_injOn (fun i : Fin (2*n+s) => i.val)
  · intro i hi
    exact mem_range.mpr (mem_filter.mp hi).2.1
  · exact Fin.val_injective.injOn

theorem southWest_le (s n : ℕ) (p : BoardPerm s n) : southWest s n p ≤ s := by
  unfold southWest
  conv_rhs => rw [← card_range s]
  apply card_le_card_of_injOn (fun i : Fin (2*n+s) => (p i).val)
  · intro i hi
    exact mem_range.mpr (mem_filter.mp hi).2.2
  · exact (Fin.val_injective.comp p.injective).injOn

/-- Partition all legal permutations by the two rectangle occupancies. -/
theorem board_partition (s n : ℕ) :
    boardCount s n = ∑ k : Fin (s+1), ∑ l : Fin (s+1), classCount s n k l := by
  classical
  let key (p : BoardPerm s n) : Fin (s+1) × Fin (s+1) :=
    (⟨northEast s n p, Nat.lt_succ_of_le (northEast_le _ _ _)⟩,
     ⟨southWest s n p, Nat.lt_succ_of_le (southWest_le _ _ _)⟩)
  unfold boardCount
  rw [card_eq_sum_card_fiberwise (t := univ) (f := key) (fun _ _ => mem_univ _),
    Fintype.sum_prod_type]
  apply sum_congr rfl
  intro k _
  apply sum_congr rfl
  intro l _
  unfold classCount
  congr 1
  ext p
  simp [key, Fin.ext_iff]

/-- Each class grows geometrically from the square base board. -/
theorem board_tail (s t : ℕ)
    (step : ∀ n k l : ℕ, s ≤ n → classCount s (n+1) k l =
      ((k+1)*(l+1))*classCount s n k l) :
    boardCount s (t+s) = ∑ k : Fin (s+1), ∑ l : Fin (s+1),
      ((k.val+1)*(l.val+1))^t * classCount s s k l := by
  have iter (u k l : ℕ) : classCount s (u+s) k l =
      ((k+1)*(l+1))^u * classCount s s k l := by
    induction u with
    | zero => simp
    | succ u ih =>
      rw [Nat.succ_add, step (u+s) k l (by omega), ih, pow_succ]
      ring
  simp_rw [board_partition, iter]

end OMA.Displacement
