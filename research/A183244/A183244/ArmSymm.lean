import A183244.ArmDef
import Mathlib.Data.Fin.Rev
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Data.Fintype.BigOperators

namespace OMA.Displacement.AllRows
open Finset

private def mirrorOuter {s : ℕ} : Outer s → Outer s
  | .inl x => .inr x.rev
  | .inr x => .inl x.rev

private theorem mirror_twice {s : ℕ} (a : Outer s) : mirrorOuter (mirrorOuter a) = a := by
  cases a <;> simp [mirrorOuter]

private def mirrorArm {s : ℕ} (f : Fin s ↪ Outer s) : Fin s ↪ Outer s where
  toFun i := mirrorOuter (f i.rev)
  inj' := fun _ _ h => Fin.rev_injective (f.injective (by
    simpa only [mirror_twice] using congrArg mirrorOuter h))

private theorem mirror_count {s : ℕ} (f : Fin s ↪ Outer s) :
    leftCount f + leftCount (mirrorArm f) = s := by
  classical
  unfold leftCount
  rw [card_filter, card_filter]
  rw [← Equiv.sum_comp (Fin.revPerm (n := s))
    (fun i => if (mirrorArm f i).isLeft = true then (1:ℕ) else 0)]
  rw [← sum_add_distrib]
  trans ∑ _i : Fin s, (1:ℕ)
  · apply sum_congr rfl
    intro i _
    change (if (f i).isLeft = true then 1 else 0) + (if (mirrorOuter (f i.rev.rev)).isLeft = true then 1 else 0) = (1:ℕ)
    rw [Fin.rev_rev]
    cases f i <;> rfl
  · simp

private def mirror {s k l : ℕ} (h : k+l=s) (a : Arm s k) : Arm s l := by
  refine ⟨mirrorArm a.val, ?_, ?_⟩
  · intro i
    have hfit := a.property.1 i.rev
    change Allowed i (mirrorOuter (a.val i.rev))
    cases e : a.val i.rev with
    | inl j =>
      rw [e] at hfit
      change j.val ≤ s-(i.val+1) at hfit
      change i.val ≤ s-(j.val+1)
      have := i.isLt
      have := j.isLt
      omega
    | inr j =>
      rw [e] at hfit
      change s-(i.val+1) ≤ j.val at hfit
      change s-(j.val+1) ≤ i.val
      have := i.isLt
      have := j.isLt
      omega
  · have hcount := mirror_count a.val
    rw [a.property.2] at hcount
    omega

theorem W_symm (s k l : ℕ) (h : k + l = s) : W s k = W s l := by
  have h' : l + k = s := by omega
  apply Nat.card_congr
  exact {
    toFun := mirror h, invFun := mirror h'
    left_inv := fun a => Subtype.ext (Function.Embedding.ext (fun x => by
      change mirrorOuter (mirrorOuter (a.val x.rev.rev)) = a.val x
      simp [mirror_twice]))
    right_inv := fun a => Subtype.ext (Function.Embedding.ext (fun x => by
      change mirrorOuter (mirrorOuter (a.val x.rev.rev)) = a.val x
      simp [mirror_twice]))
  }

end OMA.Displacement.AllRows
