import Mathlib

/-!
# The worst-case distance of the 6 × 6 WrapSlide puzzle

Source: https://mathoverflow.net/questions/185090
Credit: @jiyongparkphysics

Alewyn Burger asks for the exact worst-case number of moves and reports the
bounds 21 and 31. The witness `d` is the requested number. Each of the twenty
slides costs one move, including a shift by more than one cell.
-/

namespace OMA.S_mo_185090

abbrev Board := Fin 6 → Fin 6 → Fin 4

inductive Half where
  | top | bottom | left | right

abbrev Move := Half × Fin 5

/-- A slide reads the displaced tiles cyclically. The five positive offsets
give both directions on a line of length six. -/
def slide (b : Board) (m : Move) : Board := fun r c =>
  let s : Fin 6 := ⟨m.2.val + 1, by omega⟩
  match m.1 with
  | .top    => if r.val < 3 then b r (c + s) else b r c
  | .bottom => if r.val < 3 then b r c else b r (c + s)
  | .left   => if c.val < 3 then b (r + s) c else b r c
  | .right  => if c.val < 3 then b r c else b (r + s) c

def quadrant (r c : Fin 6) : Fin 4 :=
  if r.val < 3 then (if c.val < 3 then 0 else 1)
  else (if c.val < 3 then 2 else 3)

/-- Each quadrant has its own colour. Any permutation of the four colours wins. -/
def Unmixed (b : Board) : Prop :=
  ∃ colours : Equiv.Perm (Fin 4), ∀ r c, b r c = colours (quadrant r c)

def Reachable (b : Board) : Prop :=
  ∃ (start : Board) (moves : List Move), Unmixed start ∧ moves.foldl slide start = b

def SolvableWithin (b : Board) (k : ℕ) : Prop :=
  ∃ moves : List Move, moves.length ≤ k ∧ Unmixed (moves.foldl slide b)

/-- Exactly the budgets at or above God's number suffice for every scramble. -/
theorem main :
    ∃ d : ℕ, 21 ≤ d ∧ d ≤ 31 ∧
      ∀ k : ℕ, (∀ b : Board, Reachable b → SolvableWithin b k) ↔ d ≤ k := by
  sorry

end OMA.S_mo_185090
