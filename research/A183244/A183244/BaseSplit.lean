import A183244.BasePacking
import A183244.ArmSymm

namespace OMA.Displacement.AllRows

theorem blocks_base (s k l : ℕ) (h : k+l=s) :
    Nat.card {p : Equiv.Perm (Blocks s) //
      blocksLegal p ∧ crossCount p true = k ∧ crossCount p false = l} =
    k.factorial * l.factorial * W s k ^ 2 := by
  rw [pack_card s k l h, ← W_symm s k l h, pow_two, Nat.mul_assoc]

end OMA.Displacement.AllRows
