import Mathlib.Data.Fintype.Perm
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Data.Fintype.Sum

namespace OMA.Displacement.AllRows

abbrev Outer (s : ℕ) := Fin s ⊕ Fin s

def Allowed {s : ℕ} (i : Fin s) : Outer s → Prop :=
  Sum.elim (fun j => j.val ≤ i.val) (fun j => i.val ≤ j.val)

noncomputable def leftCount {s : ℕ} (f : Fin s ↪ Outer s) : ℕ := by
  classical
  exact (Finset.univ.filter (fun i : Fin s => (f i).isLeft)).card

abbrev Arm (s k : ℕ) :=
  {f : Fin s ↪ Outer s // (∀ i, Allowed i (f i)) ∧ leftCount f = k}

noncomputable def W (s k : ℕ) := Nat.card (Arm s k)

end OMA.Displacement.AllRows
