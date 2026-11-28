import Mathlib.Algebra.Order.Group.Abs
import Mathlib.Data.Fintype.Perm
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

namespace OMA.Displacement

open Finset

abbrev BoardPerm (s n : ℕ) := Equiv.Perm (Fin (2 * n + s))

def gapOK {s n : ℕ} (p : BoardPerm s n) : Prop :=
  ∀ i, (n : ℤ) ≤ |((p i).val : ℤ) - (i.val : ℤ)|

def northEast (s n : ℕ) (p : BoardPerm s n) : ℕ :=
  (univ.filter (fun i : Fin (2*n+s) => i.val < s ∧ n+s ≤ (p i).val)).card

def southWest (s n : ℕ) (p : BoardPerm s n) : ℕ :=
  (univ.filter (fun i : Fin (2*n+s) => n+s ≤ i.val ∧ (p i).val < s)).card

instance (s n : ℕ) (p : BoardPerm s n) : Decidable (gapOK p) :=
  inferInstanceAs (Decidable (∀ i, (n : ℤ) ≤ |((p i).val : ℤ) - (i.val : ℤ)|))

def classCount (s n k l : ℕ) : ℕ :=
  ((univ : Finset (BoardPerm s n)).filter
    (fun p => gapOK p ∧ northEast s n p = k ∧ southWest s n p = l)).card

def boardCount (s n : ℕ) : ℕ :=
  ((univ : Finset (BoardPerm s n)).filter (fun p => gapOK p)).card

end OMA.Displacement
