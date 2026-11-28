import A183244.Board.Coordinates
import A183244.Board.ClassGrow
namespace OMA.Displacement
open Finset Equiv

private theorem valid_iff_gap {s n : ℕ} (p : BoardPerm s n) :
    valid (travel s n) p ↔ gapOK p := by
  have h (x : Cells s n) :
      travel s n x (p x) ↔ (n : ℤ) ≤ |((p x).val : ℤ) - (x.val : ℤ)| := by
    unfold travel
    by_cases hh : x.val ≤ (p x).val
    · rw [abs_of_nonneg (by omega)]
      omega
    · rw [abs_of_nonpos (by omega)]
      omega
  exact forall_congr' h

private theorem rect_ne (s n : ℕ) (p : BoardPerm s n) :
    rect (early s n) (high s n) p = northEast s n p := by
  classical
  unfold rect northEast early high
  rw [card_eq_sum_ones, sum_filter]
  apply sum_congr rfl
  intro x _
  by_cases h : x.val < s ∧ n+s ≤ (p x).val <;> simp [h]

private theorem rect_sw (s n : ℕ) (p : BoardPerm s n) :
    rect (high s n) (early s n) p = southWest s n p := by
  classical
  unfold rect southWest early high
  rw [card_eq_sum_ones, sum_filter]
  apply sum_congr rfl
  intro x _
  by_cases h : n+s ≤ x.val ∧ (p x).val < s <;> simp [h]

theorem count_eq (s n k l : ℕ) :
    classCount s n k l = countBoard (travel s n) (early s n) (high s n)
      (high s n) (early s n) k l := by
  classical
  unfold classCount countBoard
  rw [sum_boole]
  congr 1
  ext p
  simp only [mem_filter,mem_univ,true_and,selected,valid_iff_gap,rect_ne,rect_sw]

theorem classCount_step (s n k l : ℕ) (hn : s ≤ n) :
    classCount s (n+1) k l = ((k+1)*(l+1))*classCount s n k l := by
  let L := early s n
  let H := high s n
  let R := travel s n
  let R1 := insertBoard R L H
  let L1 := tag False L
  let Hs := tag False H
  let Hd := tag True H
  let R2 := insertBoard R1 Hs L1
  have hR (x y : Cells s n) (hx : L x) (hy : H y) : R x y := by
    change x.val < s at hx
    change n+s ≤ y.val at hy
    exact Or.inl (by omega)
  have hdis (x : Cells s n) (hx : L x) : ¬H x := by
    change x.val < s at hx
    change ¬n+s ≤ x.val
    omega
  have hR1 (x y : Option (Cells s n)) (hx : Hs x) (hy : L1 y) : R1 x y := by
    rcases x with _ | x
    · exact hx.elim
    rcases y with _ | y
    · exact hy.elim
    change n+s ≤ x.val at hx
    change y.val < s at hy
    exact Or.inr (by omega)
  have hdis1 (x : Option (Cells s n)) (hx : Hs x) : ¬L1 x := by
    rcases x with _ | x
    · exact hx.elim
    exact fun hl => hdis x hl hx
  have h1 : countBoard R1 L1 Hd Hs L1 k l = (k+1)*countBoard R L H H L k l := by
    simpa [L1,Hd,Hs,R1] using grow_count R L H H L k l false hR hdis
  have h2 : countBoard R2 (tag True Hs) (tag False L1) (tag False L1) (tag False Hd) l k =
        (l+1)*countBoard R1 Hs L1 L1 Hd l k := by
    simpa [R2] using grow_count R1 Hs L1 L1 Hd l k true hR1 hdis1
  calc
    classCount s (n+1) k l = countBoard R2 (tag False L1) (tag False Hd)
        (tag True Hs) (tag False L1) k l := by
      rw [count_eq]
      exact transport_count (rowEquiv s n) (colEquiv s n) R2 (travel s (n+1))
        (tag False L1) (tag False Hd) (tag True Hs) (tag False L1)
        (early s (n+1)) (high s (n+1)) (high s (n+1)) (early s (n+1))
        (travel_grow s n hn) (early_row s n) (high_col s n)
        (high_row s n) (early_col s n) k l
    _ = (l+1)*countBoard R1 Hs L1 L1 Hd l k := (exchange _ _ _ _ _ _ _).trans h2
    _ = ((k+1)*(l+1))*classCount s n k l := by
      rw [exchange R1 Hs L1 L1 Hd l k, h1, count_eq]
      ac_rfl

end OMA.Displacement
