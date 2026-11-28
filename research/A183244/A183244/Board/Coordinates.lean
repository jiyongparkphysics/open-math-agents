import A183244.Board.Extend
import A183244.Board.ClassDef
namespace OMA.Displacement
open Equiv Finset
abbrev Cells (s n : ℕ) := Fin (2*n+s)

def early (s n : ℕ) (x : Cells s n) : Prop := x.val < s
def high (s n : ℕ) (x : Cells s n) : Prop := n+s ≤ x.val
def travel (s n : ℕ) (x y : Cells s n) : Prop :=
  n + x.val ≤ y.val ∨ n + y.val ≤ x.val

private def embedVal (s n x : ℕ) := if x < s then x else if x < n+s then x+1 else x+2

def row (s n : ℕ) : Option (Option (Cells s n)) → Cells s (n+1)
  | none => ⟨n+s+1, by omega⟩
  | some none => ⟨s, by omega⟩
  | some (some x) => ⟨embedVal s n x.val, by
      have := x.isLt
      unfold embedVal
      split_ifs <;> omega⟩

def swapSlots {α : Type*} : Option (Option α) → Option (Option α)
  | none => some none
  | some none => none
  | some (some x) => some (some x)

def col (s n : ℕ) (x : Option (Option (Cells s n))) : Cells s (n+1) := row s n (swapSlots x)

private def decode (s n : ℕ) (x : Cells s (n+1)) : Option (Option (Cells s n)) :=
  if hx : x.val = n+s+1 then none else if hy : x.val = s then some none else
    some (some ⟨if x.val < s then x.val else if x.val < n+s+1 then x.val-1 else x.val-2, by
      have := x.isLt
      split_ifs <;> omega⟩)

set_option maxHeartbeats 2000000 in
def rowEquiv (s n : ℕ) : Option (Option (Cells s n)) ≃ Cells s (n+1) where
  toFun := row s n
  invFun := decode s n
  left_inv := by
    rintro (_ | (_ | x))
    · simp [row,decode]
    · simp [row,decode, show s ≠ n+s+1 by omega]
    · have hx := x.isLt
      simp only [row,decode,embedVal]
      split_ifs <;> simp_all [Fin.ext_iff] <;> omega
  right_inv x := by
    have hx := x.isLt
    apply Fin.ext
    unfold decode
    split_ifs <;> simp only [row,embedVal] <;> (try split_ifs) <;> omega

def colEquiv (s n : ℕ) : Option (Option (Cells s n)) ≃ Cells s (n+1) :=
  (show Option (Option (Cells s n)) ≃ Option (Option (Cells s n)) from {
    toFun := swapSlots
    invFun := swapSlots
    left_inv := by rintro (_ | (_ | x)) <;> rfl
    right_inv := by rintro (_ | (_ | x)) <;> rfl
  }).trans (rowEquiv s n)

theorem early_row (s n : ℕ) (x : Option (Option (Cells s n))) :
    early s (n+1) (rowEquiv s n x) ↔ tag False (tag False (early s n)) x := by
  change early s (n+1) (row s n x) ↔ _
  rcases x with _ | (_ | x) <;>
    simp [early,tag,row,embedVal] <;> (try split_ifs) <;> omega

theorem early_col (s n : ℕ) (x : Option (Option (Cells s n))) :
    early s (n+1) (colEquiv s n x) ↔ tag False (tag False (early s n)) x := by
  change early s (n+1) (col s n x) ↔ _
  rcases x with _ | (_ | x) <;>
    simp [early,tag,col,swapSlots,row,embedVal] <;> (try split_ifs) <;> omega

theorem high_row (s n : ℕ) (x : Option (Option (Cells s n))) :
    high s (n+1) (rowEquiv s n x) ↔ tag True (tag False (high s n)) x := by
  change high s (n+1) (row s n x) ↔ _
  rcases x with _ | (_ | x) <;>
    simp [high,tag,row,embedVal] <;> (try split_ifs) <;> omega

theorem high_col (s n : ℕ) (x : Option (Option (Cells s n))) :
    high s (n+1) (colEquiv s n x) ↔ tag False (tag True (high s n)) x := by
  change high s (n+1) (col s n x) ↔ _
  rcases x with _ | (_ | x) <;>
    simp [high,tag,col,swapSlots,row,embedVal] <;> (try split_ifs) <;> omega

set_option maxHeartbeats 5000000 in
theorem travel_grow (s n : ℕ) (hn : s ≤ n)
    (x y : Option (Option (Cells s n))) :
    travel s (n+1) (rowEquiv s n x) (colEquiv s n y) ↔
      insertBoard (insertBoard (travel s n) (early s n) (high s n))
        (tag False (high s n)) (tag False (early s n)) x y := by
  change travel s (n+1) (row s n x) (col s n y) ↔ _
  rcases x with _ | (_ | x) <;> rcases y with _ | (_ | y) <;>
    simp [travel,early,high,col,swapSlots,row,insertBoard,tag,embedVal] <;>
    (try split_ifs) <;> omega

end OMA.Displacement
