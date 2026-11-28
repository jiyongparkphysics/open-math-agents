import A183244.ArmDef
namespace OMA.Displacement.AllRows

abbrev Blocks (s : ℕ) := Fin s ⊕ Outer s

def blockEdge {s : ℕ} : Blocks s → Blocks s → Prop
  | .inl _, .inl _ => False
  | .inl i, .inr o => Allowed i o
  | .inr o, .inl i => Allowed i o
  | .inr a, .inr b => a.isLeft ≠ b.isLeft

def blocksLegal {s : ℕ} (p : Equiv.Perm (Blocks s)) : Prop := ∀ x, blockEdge x (p x)

def outerSide {s : ℕ} (b : Bool) (i : Fin s) : Outer s := if b then .inl i else .inr i

def onSide {s : ℕ} (b : Bool) : Blocks s → Prop
  | .inl _ => False
  | .inr a => a.isLeft = b

noncomputable def crossCount {s : ℕ} (p : Equiv.Perm (Blocks s)) (b : Bool) : ℕ := by
  classical
  exact (Finset.univ.filter (fun i : Fin s => onSide (!b) (p (.inr (outerSide b i))))).card

end OMA.Displacement.AllRows
