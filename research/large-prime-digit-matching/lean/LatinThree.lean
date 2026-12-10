import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic.FinCases

namespace MatchingPeeling

private theorem inj_three {C : Type*} (c : Fin 3 → C)
    (ab : c 0 ≠ c 1) (ac : c 0 ≠ c 2) (bc : c 1 ≠ c 2) : Function.Injective c := by
  intro i j h
  fin_cases i <;> fin_cases j
  all_goals first
    | rfl
    | exact (ab h).elim
    | exact (ab h.symm).elim
    | exact (ac h).elim
    | exact (ac h.symm).elim
    | exact (bc h).elim
    | exact (bc h.symm).elim

/-- Every Latin array of order three has a transversal, even with more than three symbols. -/
theorem latin_three {C : Type*} (P : Fin 3 → Fin 3 → C)
    (row : ∀ i, Function.Injective (P i)) (col : ∀ j, Function.Injective (fun i => P i j)) :
    ∃ f : Fin 3 → Fin 3, Function.Injective f ∧ Function.Injective (fun i => P i (f i)) := by
  classical
  by_contra bad
  have clash (x y z : Fin 3) (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z) :
      P 0 x = P 1 y ∨ P 0 x = P 2 z ∨ P 1 y = P 2 z := by
    by_cases h₁ : P 0 x = P 1 y
    · exact Or.inl h₁
    by_cases h₂ : P 0 x = P 2 z
    · exact Or.inr (Or.inl h₂)
    by_cases h₃ : P 1 y = P 2 z
    · exact Or.inr (Or.inr h₃)
    exact (bad ⟨![x,y,z],inj_three _ xy xz yz,inj_three _ h₁ h₂ h₃⟩).elim
  have row001 : P 0 0 ≠ P 0 1 := fun he => (by decide : (0 : Fin 3) ≠ 1) (row 0 he)
  have col001 : P 0 0 ≠ P 1 0 := fun he => (by decide : (0 : Fin 3) ≠ 1) (col 0 he)
  have row002 : P 0 0 ≠ P 0 2 := fun he => (by decide : (0 : Fin 3) ≠ 2) (row 0 he)
  have col002 : P 0 0 ≠ P 2 0 := fun he => (by decide : (0 : Fin 3) ≠ 2) (col 0 he)
  have row012 : P 0 1 ≠ P 0 2 := fun he => (by decide : (1 : Fin 3) ≠ 2) (row 0 he)
  have col012 : P 1 0 ≠ P 2 0 := fun he => (by decide : (1 : Fin 3) ≠ 2) (col 0 he)
  have row101 : P 1 0 ≠ P 1 1 := fun he => (by decide : (0 : Fin 3) ≠ 1) (row 1 he)
  have col101 : P 0 1 ≠ P 1 1 := fun he => (by decide : (0 : Fin 3) ≠ 1) (col 1 he)
  have row102 : P 1 0 ≠ P 1 2 := fun he => (by decide : (0 : Fin 3) ≠ 2) (row 1 he)
  have col102 : P 0 1 ≠ P 2 1 := fun he => (by decide : (0 : Fin 3) ≠ 2) (col 1 he)
  have row112 : P 1 1 ≠ P 1 2 := fun he => (by decide : (1 : Fin 3) ≠ 2) (row 1 he)
  have col112 : P 1 1 ≠ P 2 1 := fun he => (by decide : (1 : Fin 3) ≠ 2) (col 1 he)
  have row201 : P 2 0 ≠ P 2 1 := fun he => (by decide : (0 : Fin 3) ≠ 1) (row 2 he)
  have col201 : P 0 2 ≠ P 1 2 := fun he => (by decide : (0 : Fin 3) ≠ 1) (col 2 he)
  have row202 : P 2 0 ≠ P 2 2 := fun he => (by decide : (0 : Fin 3) ≠ 2) (row 2 he)
  have col202 : P 0 2 ≠ P 2 2 := fun he => (by decide : (0 : Fin 3) ≠ 2) (col 2 he)
  have row212 : P 2 1 ≠ P 2 2 := fun he => (by decide : (1 : Fin 3) ≠ 2) (row 2 he)
  have col212 : P 1 2 ≠ P 2 2 := fun he => (by decide : (1 : Fin 3) ≠ 2) (col 2 he)
  have c0 := clash 0 1 2 (by decide) (by decide) (by decide)
  have c1 := clash 0 2 1 (by decide) (by decide) (by decide)
  have c2 := clash 1 0 2 (by decide) (by decide) (by decide)
  have c3 := clash 1 2 0 (by decide) (by decide) (by decide)
  have c4 := clash 2 0 1 (by decide) (by decide) (by decide)
  have c5 := clash 2 1 0 (by decide) (by decide) (by decide)
  grind (splits := 12)

end MatchingPeeling
