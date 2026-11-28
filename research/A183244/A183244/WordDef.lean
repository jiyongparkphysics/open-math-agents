import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.BigOperators

namespace OMA.Displacement.AllRows

def wordDegree {s : ℕ} (w : Fin s → Bool) (i : Fin s) : ℕ :=
  if w i then 1 + (Finset.univ.filter (fun j : Fin s => j < i ∧ w j = false)).card
  else 1 + (Finset.univ.filter (fun j : Fin s => i < j ∧ w j = true)).card

def wordWeight {s : ℕ} (w : Fin s → Bool) := ∏ i, wordDegree w i

def wordSum (s k : ℕ) :=
  ∑ w : {w : Fin s → Bool // (Finset.univ.filter (fun i : Fin s => w i = true)).card = k},
    wordWeight w.val

end OMA.Displacement.AllRows
