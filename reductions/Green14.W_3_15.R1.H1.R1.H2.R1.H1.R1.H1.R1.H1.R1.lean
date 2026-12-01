import OMAReductions.R_Green14_W_3_15_R1_H1_R1_H2_R1_H1_R1_H1_R1
import Mathlib

/-!
# Four remaining cases for the red 109 and 131 extension

If any of 1, 45, 163 and 174 is red, an explicit three-term progression ends at the
new red cell 217. Positions 85 and 87 must be blue by the existing red triples.
Of the remaining colourings we group by the first red cell in three successive
sets. When all seven cells are blue, the odd progression from 59 to 87 forces a
red cell in the eleven-element list of the last hypothesis.
-/

namespace OMA.R_Green14_W_3_15_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1

def H1 : Prop :=
  ∀ r : Fin 217 → Bool, r 108 = true → r 109 = true → r 131 = true →
    (∀ a d : Fin 217, 0 < d.val → a.val + 2 * d.val < 217 →
      ¬ ∀ t : Fin 3, r (Fin.ofNat 217 (a.val + t.val * d.val)) = true) →
    (∀ a d : Fin 217, 0 < d.val → a.val + 14 * d.val < 217 →
      ¬ ∀ t : Fin 15, r (Fin.ofNat 217 (a.val + t.val * d.val)) = false) →
    (∀ x ∈ ([1, 45, 85, 87, 163, 174] : List (Fin 217)), r x = false) →
    (r 71 = true ∨ r 57 = true) →
    ∃ d : Fin 109, 0 < d.val ∧ ∀ t : Fin 2,
      r (Fin.ofNat 217 (217 - (2 - t.val) * d.val)) = true

def H2 : Prop :=
  ∀ r : Fin 217 → Bool, r 108 = true → r 109 = true → r 131 = true →
    (∀ a d : Fin 217, 0 < d.val → a.val + 2 * d.val < 217 →
      ¬ ∀ t : Fin 3, r (Fin.ofNat 217 (a.val + t.val * d.val)) = true) →
    (∀ a d : Fin 217, 0 < d.val → a.val + 14 * d.val < 217 →
      ¬ ∀ t : Fin 15, r (Fin.ofNat 217 (a.val + t.val * d.val)) = false) →
    (∀ x ∈ ([1, 45, 85, 87, 163, 174] : List (Fin 217)), r x = false) →
    (r 71 = false ∧ r 57 = false) →
    (r 160 = true ∨ r 146 = true) →
    ∃ d : Fin 109, 0 < d.val ∧ ∀ t : Fin 2,
      r (Fin.ofNat 217 (217 - (2 - t.val) * d.val)) = true

def H3 : Prop :=
  ∀ r : Fin 217 → Bool, r 108 = true → r 109 = true → r 131 = true →
    (∀ a d : Fin 217, 0 < d.val → a.val + 2 * d.val < 217 →
      ¬ ∀ t : Fin 3, r (Fin.ofNat 217 (a.val + t.val * d.val)) = true) →
    (∀ a d : Fin 217, 0 < d.val → a.val + 14 * d.val < 217 →
      ¬ ∀ t : Fin 15, r (Fin.ofNat 217 (a.val + t.val * d.val)) = false) →
    (∀ x ∈ ([1, 45, 85, 87, 163, 174] : List (Fin 217)), r x = false) →
    (r 71 = false ∧ r 57 = false) →
    (r 160 = false ∧ r 146 = false) →
    (r 150 = true ∨ r 80 = true ∨ r 75 = true) →
    ∃ d : Fin 109, 0 < d.val ∧ ∀ t : Fin 2,
      r (Fin.ofNat 217 (217 - (2 - t.val) * d.val)) = true

def H4 : Prop :=
  ∀ r : Fin 217 → Bool, r 108 = true → r 109 = true → r 131 = true →
    (∀ a d : Fin 217, 0 < d.val → a.val + 2 * d.val < 217 →
      ¬ ∀ t : Fin 3, r (Fin.ofNat 217 (a.val + t.val * d.val)) = true) →
    (∀ a d : Fin 217, 0 < d.val → a.val + 14 * d.val < 217 →
      ¬ ∀ t : Fin 15, r (Fin.ofNat 217 (a.val + t.val * d.val)) = false) →
    (∀ x ∈ ([1, 45, 85, 87, 163, 174] : List (Fin 217)), r x = false) →
    (r 71 = false ∧ r 57 = false) →
    (r 160 = false ∧ r 146 = false) →
    (r 150 = false ∧ r 80 = false ∧ r 75 = false) →
    (∃ x ∈ ([59, 61, 63, 65, 67, 69, 73, 77, 79, 81, 83] : List (Fin 217)), r x = true) →
    ∃ d : Fin 109, 0 < d.val ∧ ∀ t : Fin 2,
      r (Fin.ofNat 217 (217 - (2 - t.val) * d.val)) = true

theorem main : H1 → H2 → H3 → H4 → OMA.R_Green14_W_3_15_R1_H1_R1_H2_R1_H1_R1_H1_R1.H1 := by
  intro part1 part2 part3 part4 r h108 h109 _ h131 nr nb
  by_cases solved : ∃ d : Fin 109, 0 < d.val ∧ ∀ t : Fin 2,
      r (Fin.ofNat 217 (217 - (2 - t.val) * d.val)) = true
  · exact solved
  have b1 : r 1 = false := by
    apply Bool.eq_false_iff.mpr
    intro h
    apply solved
    refine ⟨108, by decide, ?_⟩
    intro t
    fin_cases t <;> first | exact h | exact h109
  have b45 : r 45 = false := by
    apply Bool.eq_false_iff.mpr
    intro h
    apply solved
    refine ⟨86, by decide, ?_⟩
    intro t
    fin_cases t <;> first | exact h | exact h131
  have b163 : r 163 = false := by
    apply Bool.eq_false_iff.mpr
    intro h
    apply solved
    refine ⟨54, by decide, ?_⟩
    intro t
    fin_cases t <;> first | exact h | exact h109
  have b174 : r 174 = false := by
    apply Bool.eq_false_iff.mpr
    intro h
    apply solved
    refine ⟨43, by decide, ?_⟩
    intro t
    fin_cases t <;> first | exact h | exact h131
  have b85 : r 85 = false := by
    apply Bool.eq_false_iff.mpr
    intro h
    apply nr 85 23 (by decide) (by decide)
    intro t
    fin_cases t <;> first | exact h | exact h108 | exact h131
  have b87 : r 87 = false := by
    apply Bool.eq_false_iff.mpr
    intro h
    apply nr 87 22 (by decide) (by decide)
    intro t
    fin_cases t <;> first | exact h | exact h109 | exact h131
  have forced : ∀ x ∈ ([1, 45, 85, 87, 163, 174] : List (Fin 217)), r x = false := by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
  by_cases g1 : r 71 = true ∨ r 57 = true
  · exact part1 r h108 h109 h131 nr nb forced g1
  have none1 : r 71 = false ∧ r 57 = false := by
    push Not at g1
    exact ⟨Bool.eq_false_iff.mpr g1.1, Bool.eq_false_iff.mpr g1.2⟩
  by_cases g2 : r 160 = true ∨ r 146 = true
  · exact part2 r h108 h109 h131 nr nb forced none1 g2
  have none2 : r 160 = false ∧ r 146 = false := by
    push Not at g2
    exact ⟨Bool.eq_false_iff.mpr g2.1, Bool.eq_false_iff.mpr g2.2⟩
  by_cases g3 : r 150 = true ∨ r 80 = true ∨ r 75 = true
  · exact part3 r h108 h109 h131 nr nb forced none1 none2 g3
  have none3 : r 150 = false ∧ r 80 = false ∧ r 75 = false := by
    push Not at g3
    exact ⟨Bool.eq_false_iff.mpr g3.1, Bool.eq_false_iff.mpr g3.2.1, Bool.eq_false_iff.mpr g3.2.2⟩
  apply part4 r h108 h109 h131 nr nb forced none1 none2 none3
  by_contra empty
  have blue (x : Fin 217) (hx : x ∈ ([59, 61, 63, 65, 67, 69, 73, 77, 79, 81, 83] : List (Fin 217))) : r x = false :=
    Bool.eq_false_iff.mpr (fun h => empty ⟨x, hx, h⟩)
  apply nb 59 2 (by decide) (by decide)
  intro t
  fin_cases t <;> first
    | exact none1.1
    | exact none3.2.2
    | exact b85
    | exact b87
    | exact blue _ (by decide)

end OMA.R_Green14_W_3_15_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1
