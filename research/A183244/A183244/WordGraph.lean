import A183244.OrderedWord
import A183244.Dependencies.FerrersBound.Graph.Ferrers

namespace OMA.Displacement.AllRows
open Finset FerrersBound.Graph

/-- The Ferrers graph for the prescribed local minima and maxima, in increasing label order. -/
noncomputable def wordGraph {s : ℕ} (w : Fin s → Bool) :
    BipartiteData ((side w false).card+1) ((side w true).card+1) where
  adj i j := label w false i < label w true j
  decAdj := fun _ _ => inferInstance

private theorem lower_card {m : ℕ} (a : Finset (Fin m))
    (low : ∀ {i j}, i ≤ j → j ∈ a → i ∈ a) (i : Fin m) : i ∈ a ↔ i.val < a.card := by
  constructor
  · intro hi
    have h : Iic i ⊆ a := fun j hj => low (mem_Iic.mp hj) hi
    have hh := card_le_card h
    rw [Fin.card_Iic] at hh
    omega
  · intro h
    by_contra hi
    have hs : a ⊆ Iio i := by
      intro j hj
      exact mem_Iio.mpr (lt_of_not_ge fun hij => hi (low hij hj))
    have hh := card_le_card hs
    rw [Fin.card_Iio] at hh
    omega

theorem wordGraph_ferrers {s : ℕ} (w : Fin s → Bool) : (wordGraph w).IsFerrers := by
  apply BipartiteData.isFerrers_of_neighborSet_eq_xInitialSegment_yDegree
  intro j
  ext i
  rw [BipartiteData.mem_xInitialSegment_iff]
  apply lower_card
  intro x y hxy hy
  rw [BipartiteData.mem_neighborSet_iff] at hy ⊢
  exact lt_of_le_of_lt (label_false_mono w hxy) hy

theorem wordGraph_positive {s : ℕ} (w : Fin s → Bool) : (wordGraph w).HasPositiveYDegree := by
  intro j
  apply card_pos.mpr
  refine ⟨0, (BipartiteData.mem_neighborSet_iff _).mpr ?_⟩
  simpa [wordGraph,label] using label_true_pos w j

private theorem nbhd_left {s : ℕ} (w : Fin s → Bool) (i : SideIndex w false) :
    (wordGraph w).neighborFiber i = univ.filter (fun j => label w false i < label w true j) := by
  ext j
  simp [wordGraph]

private theorem nbhd_right {s : ℕ} (w : Fin s → Bool) (j : SideIndex w true) :
    (wordGraph w).neighborSet j = univ.filter (fun i => label w false i < label w true j) := by
  ext i
  simp [wordGraph]

theorem wordGraph_xDegree {s : ℕ} (w : Fin s → Bool) (i : Fin (side w false).card) :
    (wordGraph w).xDegree i.succ = wordDegree w (point w false i).val := by
  rw [BipartiteData.xDegree,nbhd_left]
  exact degree_left w i

theorem wordGraph_yDegree {s : ℕ} (w : Fin s → Bool) (j : Fin (side w true).card) :
    (wordGraph w).yDegree j.succ = wordDegree w (point w true j).val := by
  rw [BipartiteData.yDegree,nbhd_right]
  exact degree_right w j

theorem wordGraph_xZero {s : ℕ} (w : Fin s → Bool) :
    (wordGraph w).xDegree 0 = (side w true).card+1 := by
  rw [BipartiteData.xDegree, nbhd_left]
  have h (j : SideIndex w true) : label w false 0 < label w true j := label_true_pos w j
  simp [h]

theorem wordGraph_yZero {s : ℕ} (w : Fin s → Bool) :
    (wordGraph w).yDegree 0 = (side w false).card+1 := by
  rw [BipartiteData.yDegree,nbhd_right]
  have h (i : SideIndex w false) : label w false i < label w true 0 := label_lt_top w i
  simp [h]

theorem wordGraph_degree_product {s : ℕ} (w : Fin s → Bool) :
    (∏ j, (wordGraph w).yDegree j) * (∏ i, (wordGraph w).xDegree i) =
      ((side w false).card+1)*((side w true).card+1)* wordWeight w := by
  rw [Fin.prod_univ_succ, Fin.prod_univ_succ (fun i => (wordGraph w).xDegree i)]
  simp_rw [wordGraph_xDegree,wordGraph_yDegree]
  rw [wordGraph_xZero,wordGraph_yZero,prod_side,prod_side]
  unfold wordWeight
  rw [← prod_sides w (wordDegree w)]
  ac_rfl

end OMA.Displacement.AllRows
