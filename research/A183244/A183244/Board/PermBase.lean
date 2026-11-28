import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Data.Fintype.Perm
import Mathlib.Tactic.NormNum

namespace OMA.PermBase
open Finset

/-- Expand a board permanent one source at a time, removing its possible target. -/
def expand : (n : ℕ) → (Fin n → Fin n → Bool) → ℕ
  | 0, _ => 1
  | n+1, r => ∑ j : Fin (n+1), if r 0 j then
      expand n (fun x y => r x.succ (Equiv.swap 0 j y.succ)) else 0

def count (n : ℕ) (r : Fin n → Fin n → Bool) :=
  ((Finset.univ : Finset (Equiv.Perm (Fin n))).filter (fun p => ∀ i, r i (p i) = true)).card

theorem count_expand (n : ℕ) (r : Fin n → Fin n → Bool) : count n r = expand n r := by
  classical
  induction n with
  | zero => simp [count, expand]
  | succ n ih =>
    rw [count, Finset.card_filter, expand]
    let R := fun p : Equiv.Perm (Fin (n+1)) => if ∀ i, r i (p i) = true then (1 : ℕ) else 0
    change (∑ p, R p) = _
    rw [← Equiv.Perm.decomposeFin.symm.sum_comp R, Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro j _
    by_cases hj : r 0 j = true
    · rw [if_pos hj, ← ih, count, Finset.card_filter]
      apply Finset.sum_congr rfl
      intro p _
      simp [R, Fin.forall_fin_succ, Equiv.Perm.decomposeFin_symm_apply_zero,
        Equiv.Perm.decomposeFin_symm_apply_succ, hj]
    · simp [R, Fin.forall_fin_succ, Equiv.Perm.decomposeFin_symm_apply_zero, hj]

def gap (n k : ℕ) (i j : Fin k) : Bool :=
  decide ((n : ℤ) ≤ |(j.val : ℤ) - (i.val : ℤ)|)

end OMA.PermBase
