import A183244.Dependencies.FerrersBound.Graph.Ferrers
import A183244.Dependencies.FerrersBound.Reduction.ProjectionIdentities
import A183244.Dependencies.FerrersBound.Reduction.DeterminantReduction
import Mathlib.Data.Finset.Max

set_option autoImplicit false
set_option linter.unnecessarySimpa false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

/-!
# Equality case

This file carries out Step 3 of the manuscript's proof.

Main targets:

- equality implies zero overlap defect
- zero overlap defect forces comparability with all initial segments
- hence each neighborhood is an initial segment
- conclude Ferrers form
- prove the converse for Ferrers graphs via the flag-adapted orthonormal basis argument

It may be wise to prove the converse first for `IsFerrersInCurrentOrder` and only
then transfer to the permutation-invariant public notion.
-/

namespace FerrersBound.Proof

open scoped BigOperators

open FerrersBound.Graph
open FerrersBound.LinearAlgebra
open FerrersBound.Reduction

variable {m n : ℕ}

noncomputable section

/-- The nonconstant flag vector supported on the first `r+2` coordinates. -/
def ferrersFlagDiffVec (r : Fin m) : Fin (m + 1) → ℝ :=
  fun i =>
    indicatorVec (BipartiteData.xInitialSegment (m + 1) (r.1 + 2)) i
      - ((r.1 + 2 : ℝ) * if i = Fin.succ r then 1 else 0)

/-- The explicit flag-adapted basis used in the Ferrers converse. -/
def ferrersFlagVec : Fin (m + 1) → Fin (m + 1) → ℝ
  := Fin.cases (fun _ => 1) (fun r => ferrersFlagDiffVec r)

def ferrersFlagNormSq : Fin (m + 1) → ℝ
  := Fin.cases (motive := fun _ => ℝ) (m + 1 : ℝ)
      (fun r => ((r.1 + 1 : ℝ) * (r.1 + 2 : ℝ)))

def ferrersFlagMatrix : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
  Matrix.of fun i k => ferrersFlagVec k i

@[simp]
theorem ferrersFlagMatrix_col (k : Fin (m + 1)) :
    (ferrersFlagMatrix (m := m)).col k = ferrersFlagVec (m := m) k := by
  ext i
  simp [ferrersFlagMatrix, Matrix.col]

@[simp]
theorem ferrersFlagDiffVec_apply_of_mem_smallPrefix {r : Fin m} {i : Fin (m + 1)}
    (hi : i ∈ BipartiteData.xInitialSegment (m + 1) (r.1 + 1)) :
    ferrersFlagDiffVec (m := m) r i = 1 := by
  have hi_ne : i ≠ Fin.succ r := by
    intro h
    apply Nat.not_lt_zero (r.1 + 1)
    simp [h, BipartiteData.mem_xInitialSegment_iff] at hi
  have hi' : i ∈ BipartiteData.xInitialSegment (m + 1) (r.1 + 2) :=
    BipartiteData.xInitialSegment_subset_xInitialSegment (m := m + 1) (Nat.le_succ _) hi
  simp [ferrersFlagDiffVec, indicatorVec, hi', hi_ne]

@[simp]
theorem ferrersFlagDiffVec_apply_succ (r : Fin m) :
    ferrersFlagDiffVec (m := m) r (Fin.succ r) = -((r.1 + 1 : ℝ)) := by
  have hmem : Fin.succ r ∈ BipartiteData.xInitialSegment (m + 1) (r.1 + 2) := by
    simp [BipartiteData.mem_xInitialSegment_iff]
  have : (1 : ℝ) - (r.1 + 2 : ℝ) = -((r.1 + 1 : ℝ)) := by
    ring
  simp [ferrersFlagDiffVec, indicatorVec, hmem, this]

@[simp]
theorem ferrersFlagDiffVec_apply_of_not_mem_prefix {r : Fin m} {i : Fin (m + 1)}
    (hi : i ∉ BipartiteData.xInitialSegment (m + 1) (r.1 + 2)) :
    ferrersFlagDiffVec (m := m) r i = 0 := by
  have hi_ne : i ≠ Fin.succ r := by
    intro h
    apply hi
    simp [h, BipartiteData.mem_xInitialSegment_iff]
  simp [ferrersFlagDiffVec, indicatorVec, hi, hi_ne]

@[simp]
theorem sum_ferrersFlagDiffVec (r : Fin m) :
    (∑ i, ferrersFlagDiffVec (m := m) r i) = 0 := by
  calc
    (∑ i, ferrersFlagDiffVec (m := m) r i)
        = (∑ i, indicatorVec (BipartiteData.xInitialSegment (m + 1) (r.1 + 2)) i)
            - ∑ i, ((r.1 + 2 : ℝ) * if i = Fin.succ r then 1 else 0) := by
              simp [ferrersFlagDiffVec, Finset.sum_sub_distrib]
    _ = (r.1 + 2 : ℝ) - (r.1 + 2 : ℝ) := by
          rw [sum_indicatorVec]
          have hcard : r.1 + 2 ≤ m + 1 := Nat.succ_le_succ r.is_lt
          simp [BipartiteData.card_xInitialSegment (m := m + 1) hcard]
    _ = 0 := by ring

theorem sum_xInitialSegment_ferrersFlagDiffVec (r : Fin m) :
    (BipartiteData.xInitialSegment (m + 1) (r.1 + 2)).sum (ferrersFlagDiffVec (m := m) r) = 0 := by
  calc
    (BipartiteData.xInitialSegment (m + 1) (r.1 + 2)).sum (ferrersFlagDiffVec (m := m) r)
        = ∑ i, ferrersFlagDiffVec (m := m) r i := by
            rw [← Finset.sum_subset (Finset.subset_univ _)]
            intro i _ hi
            exact ferrersFlagDiffVec_apply_of_not_mem_prefix (m := m) hi
    _ = 0 := sum_ferrersFlagDiffVec (m := m) r

theorem sum_xInitialSegment_ferrersFlagDiffVec_of_lt {r : Fin m} {t : ℕ}
    (hrt : r.1 + 1 < t) :
    (BipartiteData.xInitialSegment (m + 1) t).sum (ferrersFlagDiffVec (m := m) r) = 0 := by
  have hsub :
      BipartiteData.xInitialSegment (m + 1) (r.1 + 2) ⊆
        BipartiteData.xInitialSegment (m + 1) t :=
    BipartiteData.xInitialSegment_subset_xInitialSegment (m := m + 1) (Nat.succ_le_of_lt hrt)
  calc
    (BipartiteData.xInitialSegment (m + 1) t).sum (ferrersFlagDiffVec (m := m) r)
        = (BipartiteData.xInitialSegment (m + 1) (r.1 + 2)).sum
            (ferrersFlagDiffVec (m := m) r) := by
              rw [← Finset.sum_subset hsub]
              intro i _ hi
              exact ferrersFlagDiffVec_apply_of_not_mem_prefix (m := m) hi
    _ = 0 := sum_xInitialSegment_ferrersFlagDiffVec (m := m) r

theorem ferrersFlagDiffVec_mem_meanZeroSupportedSubspace_of_lt {r : Fin m} {t : ℕ}
    (hrt : r.1 + 1 < t) :
    ferrersFlagDiffVec (m := m) r ∈
      meanZeroSupportedSubspace (BipartiteData.xInitialSegment (m + 1) t) := by
  constructor
  · intro i hi
    have hi' : i ∉ BipartiteData.xInitialSegment (m + 1) (r.1 + 2) := by
      intro his
      exact hi ((BipartiteData.xInitialSegment_subset_xInitialSegment (m := m + 1)
        (Nat.succ_le_of_lt hrt)) his)
    exact ferrersFlagDiffVec_apply_of_not_mem_prefix (m := m) hi'
  · exact sum_xInitialSegment_ferrersFlagDiffVec_of_lt (m := m) hrt

@[simp]
theorem allOnesMatrix_mul_ferrersFlagDiffVec_eq_zero (r : Fin m) :
    Matrix.mulVec (allOnesMatrix (m := m + 1)) (ferrersFlagDiffVec (m := m) r) = 0 := by
  ext i
  rw [allOnesMatrix_mulVec_apply]
  simpa using sum_ferrersFlagDiffVec (m := m) r

theorem fluctuationProj_xInitialSegment_mul_ferrersFlagDiffVec_eq_zero_of_le {r : Fin m} {t : ℕ}
    (ht : t ≤ r.1 + 1) :
    Matrix.mulVec (fluctuationProj (BipartiteData.xInitialSegment (m + 1) t))
      (ferrersFlagDiffVec (m := m) r) = 0 := by
  ext i
  by_cases hi : i ∈ BipartiteData.xInitialSegment (m + 1) t
  · have hsmall : i ∈ BipartiteData.xInitialSegment (m + 1) (r.1 + 1) :=
      (BipartiteData.xInitialSegment_subset_xInitialSegment (m := m + 1) ht) hi
    have ht_le : t ≤ m + 1 :=
      Nat.le_trans (Nat.le_trans ht (Nat.succ_le_of_lt r.is_lt)) (Nat.le_succ _)
    have hsum :
        (BipartiteData.xInitialSegment (m + 1) t).sum (ferrersFlagDiffVec (m := m) r) = t := by
      calc
        (BipartiteData.xInitialSegment (m + 1) t).sum (ferrersFlagDiffVec (m := m) r)
            = ∑ x ∈ BipartiteData.xInitialSegment (m + 1) t, (1 : ℝ) := by
                refine Finset.sum_congr rfl ?_
                intro x hx
                exact ferrersFlagDiffVec_apply_of_mem_smallPrefix (m := m)
                  ((BipartiteData.xInitialSegment_subset_xInitialSegment (m := m + 1) ht) hx)
        _ = t := by
              simp [BipartiteData.card_xInitialSegment (m := m + 1) ht_le]
    have ht_pos : 0 < t := by
      exact lt_of_le_of_lt (Nat.zero_le _) (by simpa [BipartiteData.mem_xInitialSegment_iff] using hi)
    have htR : (t : ℝ) ≠ 0 := by
      exact_mod_cast ht_pos.ne'
    rw [fluctuationProj_mulVec_apply, indicatorVec_apply_of_mem hi, hsum]
    rw [BipartiteData.card_xInitialSegment (m := m + 1) ht_le]
    rw [ferrersFlagDiffVec_apply_of_mem_smallPrefix (m := m) hsmall]
    field_simp [htR]
    ring_nf
    simp [Pi.zero_apply]
  · rw [fluctuationProj_mulVec_apply, indicatorVec_apply_of_not_mem hi]
    simp

theorem restoredProj_xInitialSegment_mul_ferrersFlagDiffVec_eq_zero_of_le {r : Fin m} {t : ℕ}
    (ht : t ≤ r.1 + 1) :
    Matrix.mulVec (restoredProj (BipartiteData.xInitialSegment (m + 1) t))
      (ferrersFlagDiffVec (m := m) r) = 0 := by
  rw [restoredProj, Matrix.add_mulVec, Matrix.smul_mulVec,
    allOnesMatrix_mul_ferrersFlagDiffVec_eq_zero (m := m) r,
    fluctuationProj_xInitialSegment_mul_ferrersFlagDiffVec_eq_zero_of_le (m := m) ht]
  simp

theorem restoredProj_xInitialSegment_mul_ferrersFlagDiffVec_eq_self_of_lt {r : Fin m} {t : ℕ}
    (hrt : r.1 + 1 < t) :
    Matrix.mulVec (restoredProj (BipartiteData.xInitialSegment (m + 1) t))
      (ferrersFlagDiffVec (m := m) r) = ferrersFlagDiffVec (m := m) r := by
  have hmem :
      ferrersFlagDiffVec (m := m) r ∈
        meanZeroSupportedSubspace (BipartiteData.xInitialSegment (m + 1) t) :=
    ferrersFlagDiffVec_mem_meanZeroSupportedSubspace_of_lt (m := m) hrt
  rw [restoredProj, Matrix.add_mulVec, Matrix.smul_mulVec,
    allOnesMatrix_mul_ferrersFlagDiffVec_eq_zero (m := m) r,
    fluctuationProj_mulVec_eq_self_of_mem_meanZeroSupportedSubspace
      (T := BipartiteData.xInitialSegment (m + 1) t) hmem]
  simp

theorem restoredProj_xInitialSegment_mul_ferrersFlagVec {t : ℕ}
    (ht : 0 < t) (hmt : t ≤ m + 1) (k : Fin (m + 1)) :
    Matrix.mulVec (restoredProj (BipartiteData.xInitialSegment (m + 1) t))
      (ferrersFlagVec (m := m) k) =
      if k.1 < t then ferrersFlagVec (m := m) k else 0 := by
  refine Fin.cases ?_ ?_ k
  · have hzero : ferrersFlagVec (m := m) 0 = (1 : Fin (m + 1) → ℝ) := by
        ext i
        simp [ferrersFlagVec]
    rw [hzero]
    simp [ht]
  · intro r
    by_cases hrt : r.1 + 1 < t
    · simpa [ferrersFlagVec, hrt] using
        restoredProj_xInitialSegment_mul_ferrersFlagDiffVec_eq_self_of_lt (m := m) hrt
    · have htle : t ≤ r.1 + 1 := Nat.le_of_not_gt hrt
      simpa [ferrersFlagVec, hrt] using
        restoredProj_xInitialSegment_mul_ferrersFlagDiffVec_eq_zero_of_le (m := m) htle

theorem xDegree_eq_card_filter_yDegree_of_neighborSet_eq_xInitialSegment_yDegree
    (G : BipartiteData (m + 1) n)
    (hsets : ∀ j, G.neighborSet j = BipartiteData.xInitialSegment (m + 1) (G.yDegree j))
    (i : Fin (m + 1)) :
    G.xDegree i = (Finset.univ.filter fun j : Fin n => i.1 < G.yDegree j).card := by
  rw [BipartiteData.xDegree]
  have hfiber :
      G.neighborFiber i = Finset.univ.filter fun j : Fin n => i.1 < G.yDegree j := by
    ext j
    rw [BipartiteData.mem_neighborFiber_iff, ← BipartiteData.mem_neighborSet_iff,
      hsets j, BipartiteData.mem_xInitialSegment_iff]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  rw [hfiber]

theorem correctedMatrix_mul_ferrersFlagVec_eq_xDegree_smul
    (G : BipartiteData (m + 1) n) (hFerrers : G.IsFerrersInCurrentOrder)
    (hY : G.HasPositiveYDegree) (k : Fin (m + 1)) :
    Matrix.mulVec G.correctedMatrix (ferrersFlagVec (m := m) k) =
      (G.xDegree k : ℝ) • ferrersFlagVec (m := m) k := by
  have hsets :
      ∀ j, G.neighborSet j = BipartiteData.xInitialSegment (m + 1) (G.yDegree j) :=
    hFerrers.neighborSet_eq_xInitialSegment_yDegree
  have hcard :
      ∀ j, G.yDegree j ≤ m + 1 := by
        intro j
        rw [G.yDegree_eq_card_neighborSet]
        simpa using Finset.card_le_univ (s := G.neighborSet j)
  have hproj :
      ∀ j, Matrix.mulVec (restoredProj (G.neighborSet j)) (ferrersFlagVec (m := m) k) =
        if k.1 < G.yDegree j then ferrersFlagVec (m := m) k else 0 := by
          intro j
          rw [hsets j]
          exact restoredProj_xInitialSegment_mul_ferrersFlagVec (m := m) (hY j) (hcard j) k
  ext i
  calc
    (Matrix.mulVec G.correctedMatrix (ferrersFlagVec (m := m) k)) i
        = (Matrix.mulVec (∑ j, restoredProj (G.neighborSet j)) (ferrersFlagVec (m := m) k)) i := by
            rw [G.correctedMatrix_eq_sum_restoredProj]
    _ = ∑ x, ((∑ j, restoredProj (G.neighborSet j)) i x) * ferrersFlagVec (m := m) k x := by
          simp [Matrix.mulVec, dotProduct]
    _ = ∑ x, (∑ j, restoredProj (G.neighborSet j) i x) * ferrersFlagVec (m := m) k x := by
          simp [Matrix.sum_apply]
    _ = ∑ x, ∑ j, restoredProj (G.neighborSet j) i x * ferrersFlagVec (m := m) k x := by
          refine Finset.sum_congr rfl ?_
          intro x hx
          rw [Finset.sum_mul]
    _ = ∑ j, ∑ x, restoredProj (G.neighborSet j) i x * ferrersFlagVec (m := m) k x := by
          rw [Finset.sum_comm]
    _ = (∑ j, (Matrix.mulVec (restoredProj (G.neighborSet j)) (ferrersFlagVec (m := m) k)) i) := by
          simp [Matrix.mulVec, dotProduct]
    _ = (∑ j, (if k.1 < G.yDegree j then ferrersFlagVec (m := m) k else 0) i) := by
          refine Finset.sum_congr rfl ?_
          intro j hj
          exact congrFun (hproj j) i
    _ = ∑ j, if k.1 < G.yDegree j then ferrersFlagVec (m := m) k i else 0 := by
          refine Finset.sum_congr rfl ?_
          intro j hj
          by_cases hkj' : k.1 < (G.neighborSet j).card
          · simp [hkj']
          · simp [hkj']
    _ = ∑ j, (if k.1 < G.yDegree j then (1 : ℝ) else 0) * ferrersFlagVec (m := m) k i := by
          refine Finset.sum_congr rfl ?_
          intro j hj
          by_cases hkj : k.1 < (G.neighborSet j).card <;> simp [hkj]
    _ = (((Finset.univ.filter fun j : Fin n => k.1 < G.yDegree j).card : ℝ) *
          ferrersFlagVec (m := m) k i) := by
            rw [← Finset.sum_mul]
            congr 1
            rw [Finset.card_filter]
            push_cast
            apply Finset.sum_congr rfl
            intro b _
            split <;> simp
    _ = (((G.xDegree k : ℝ) • ferrersFlagVec (m := m) k) i) := by
          rw [xDegree_eq_card_filter_yDegree_of_neighborSet_eq_xInitialSegment_yDegree
            (G := G) hsets k, Pi.smul_apply]
          simp [mul_comm]

theorem xInitialSegment_succ_eq_insert (r : Fin m) :
    BipartiteData.xInitialSegment (m + 1) (r.1 + 2) =
      insert (Fin.succ r) (BipartiteData.xInitialSegment (m + 1) (r.1 + 1)) := by
  ext i
  by_cases hi : i = Fin.succ r
  · simp [hi, BipartiteData.mem_xInitialSegment_iff]
  · have hiff : i.1 < r.1 + 2 ↔ i.1 < r.1 + 1 := by
      constructor
      · intro hi2
        have hle : i.1 ≤ r.1 + 1 := Nat.lt_succ_iff.mp hi2
        exact lt_of_le_of_ne hle (by
          intro hEq
          apply hi
          ext
          exact hEq)
      · intro hi1
        exact Nat.lt_succ_of_lt hi1
    simp [BipartiteData.mem_xInitialSegment_iff, hi, hiff]

theorem dotProduct_ferrersFlagDiffVec_self (r : Fin m) :
    dotProduct (ferrersFlagDiffVec (m := m) r) (ferrersFlagDiffVec (m := m) r) =
      ferrersFlagNormSq (m := m) (Fin.succ r) := by
  calc
    dotProduct (ferrersFlagDiffVec (m := m) r) (ferrersFlagDiffVec (m := m) r)
        = (BipartiteData.xInitialSegment (m + 1) (r.1 + 2)).sum
            (fun i => ferrersFlagDiffVec (m := m) r i * ferrersFlagDiffVec (m := m) r i) := by
              rw [dotProduct, ← Finset.sum_subset (Finset.subset_univ _)]
              intro i _ hi
              rw [ferrersFlagDiffVec_apply_of_not_mem_prefix (m := m) hi]
              ring
    _ = (insert (Fin.succ r) (BipartiteData.xInitialSegment (m + 1) (r.1 + 1))).sum
          (fun i => ferrersFlagDiffVec (m := m) r i * ferrersFlagDiffVec (m := m) r i) := by
            rw [xInitialSegment_succ_eq_insert (m := m) r]
    _ = (BipartiteData.xInitialSegment (m + 1) (r.1 + 1)).sum
          (fun i => ferrersFlagDiffVec (m := m) r i * ferrersFlagDiffVec (m := m) r i)
          + ferrersFlagDiffVec (m := m) r (Fin.succ r) *
              ferrersFlagDiffVec (m := m) r (Fin.succ r) := by
            rw [Finset.sum_insert]
            · ring
            · simp [BipartiteData.mem_xInitialSegment_iff]
    _ = (BipartiteData.xInitialSegment (m + 1) (r.1 + 1)).sum (fun _ => (1 : ℝ))
          + ((r.1 + 1 : ℝ) * (r.1 + 1 : ℝ)) := by
            have hs :
                (BipartiteData.xInitialSegment (m + 1) (r.1 + 1)).sum
                    (fun i => ferrersFlagDiffVec (m := m) r i * ferrersFlagDiffVec (m := m) r i)
                  = (BipartiteData.xInitialSegment (m + 1) (r.1 + 1)).sum (fun _ => (1 : ℝ)) := by
                    refine Finset.sum_congr rfl ?_
                    intro i hi
                    rw [ferrersFlagDiffVec_apply_of_mem_smallPrefix (m := m) hi]
                    ring
            rw [hs, ferrersFlagDiffVec_apply_succ (m := m) r]
            ring
    _ = (r.1 + 1 : ℝ) + ((r.1 + 1 : ℝ) * (r.1 + 1 : ℝ)) := by
          have hle : r.1 + 1 ≤ m + 1 :=
            Nat.le_trans (Nat.succ_le_of_lt r.is_lt) (Nat.le_succ _)
          simp [BipartiteData.card_xInitialSegment (m := m + 1) hle]
    _ = ferrersFlagNormSq (m := m) (Fin.succ r) := by
          simp [ferrersFlagNormSq]
          ring

theorem dotProduct_ferrersFlagDiffVec_eq_zero_of_lt {r s : Fin m} (hrs : r < s) :
    dotProduct (ferrersFlagDiffVec (m := m) r) (ferrersFlagDiffVec (m := m) s) = 0 := by
  have hsub :
      BipartiteData.xInitialSegment (m + 1) (r.1 + 2) ⊆
        BipartiteData.xInitialSegment (m + 1) (s.1 + 1) :=
    BipartiteData.xInitialSegment_subset_xInitialSegment (m := m + 1)
      (Nat.succ_le_succ (Nat.succ_le_of_lt hrs))
  calc
    dotProduct (ferrersFlagDiffVec (m := m) r) (ferrersFlagDiffVec (m := m) s)
        = (BipartiteData.xInitialSegment (m + 1) (r.1 + 2)).sum
            (fun i => ferrersFlagDiffVec (m := m) r i * ferrersFlagDiffVec (m := m) s i) := by
              rw [dotProduct, ← Finset.sum_subset (Finset.subset_univ _)]
              intro i _ hi
              rw [ferrersFlagDiffVec_apply_of_not_mem_prefix (m := m) hi]
              ring
    _ = (BipartiteData.xInitialSegment (m + 1) (r.1 + 2)).sum
          (fun i => ferrersFlagDiffVec (m := m) r i) := by
            refine Finset.sum_congr rfl ?_
            intro i hi
            rw [ferrersFlagDiffVec_apply_of_mem_smallPrefix (m := m) (hsub hi)]
            ring
    _ = 0 := sum_xInitialSegment_ferrersFlagDiffVec (m := m) r

theorem dotProduct_ferrersFlagDiffVec_eq_zero_of_ne {r s : Fin m} (hrs : r ≠ s) :
    dotProduct (ferrersFlagDiffVec (m := m) r) (ferrersFlagDiffVec (m := m) s) = 0 := by
  rcases lt_or_gt_of_ne hrs with hlt | hgt
  · exact dotProduct_ferrersFlagDiffVec_eq_zero_of_lt (m := m) hlt
  · simpa [dotProduct, mul_comm] using
      dotProduct_ferrersFlagDiffVec_eq_zero_of_lt (m := m) hgt

theorem dotProduct_ferrersFlagVec_eq_zero_of_ne {k l : Fin (m + 1)} (hkl : k ≠ l) :
    dotProduct (ferrersFlagVec (m := m) k) (ferrersFlagVec (m := m) l) = 0 := by
  obtain rfl | ⟨r, rfl⟩ := Fin.eq_zero_or_eq_succ k
  · obtain rfl | ⟨s, rfl⟩ := Fin.eq_zero_or_eq_succ l
    · exact (hkl rfl).elim
    · simpa [ferrersFlagVec, dotProduct, mul_comm] using
        sum_ferrersFlagDiffVec (m := m) s
  · obtain rfl | ⟨s, rfl⟩ := Fin.eq_zero_or_eq_succ l
    · simpa [ferrersFlagVec, dotProduct, mul_comm] using
        sum_ferrersFlagDiffVec (m := m) r
    · simpa [ferrersFlagVec] using
        dotProduct_ferrersFlagDiffVec_eq_zero_of_ne (m := m) (r := r) (s := s)
          (by intro h; apply hkl; simpa [h])

theorem dotProduct_ferrersFlagVec_self (k : Fin (m + 1)) :
    dotProduct (ferrersFlagVec (m := m) k) (ferrersFlagVec (m := m) k) =
      ferrersFlagNormSq (m := m) k := by
  refine Fin.cases ?_ ?_ k
  · simp [ferrersFlagVec, ferrersFlagNormSq, dotProduct]
  · intro r
    simpa [ferrersFlagVec, ferrersFlagNormSq] using
      dotProduct_ferrersFlagDiffVec_self (m := m) r

theorem ferrersFlagNormSq_pos (k : Fin (m + 1)) :
    0 < ferrersFlagNormSq (m := m) k := by
  refine Fin.cases ?_ ?_ k
  · simp [ferrersFlagNormSq]
    positivity
  · intro r
    simp [ferrersFlagNormSq]
    positivity

theorem transpose_mul_ferrersFlagMatrix_eq_diagonal :
    (ferrersFlagMatrix (m := m)).transpose * ferrersFlagMatrix (m := m) =
      Matrix.diagonal (ferrersFlagNormSq (m := m)) := by
  ext k l
  by_cases hkl : k = l
  · subst hkl
    calc
      ((ferrersFlagMatrix (m := m)).transpose * ferrersFlagMatrix (m := m)) k k
          = dotProduct (ferrersFlagVec (m := m) k) (ferrersFlagVec (m := m) k) := by
              simp [ferrersFlagMatrix, Matrix.mul_apply, dotProduct, mul_comm, mul_left_comm, mul_assoc]
      _ = ferrersFlagNormSq (m := m) k := dotProduct_ferrersFlagVec_self (m := m) k
      _ = Matrix.diagonal (ferrersFlagNormSq (m := m)) k k := by simp
  · calc
      ((ferrersFlagMatrix (m := m)).transpose * ferrersFlagMatrix (m := m)) k l
          = dotProduct (ferrersFlagVec (m := m) k) (ferrersFlagVec (m := m) l) := by
              simp [ferrersFlagMatrix, Matrix.mul_apply, dotProduct, mul_comm, mul_left_comm, mul_assoc]
      _ = 0 := dotProduct_ferrersFlagVec_eq_zero_of_ne (m := m) hkl
      _ = Matrix.diagonal (ferrersFlagNormSq (m := m)) k l := by simp [hkl]

theorem det_ferrersFlagMatrix_ne_zero :
    (ferrersFlagMatrix (m := m)).det ≠ 0 := by
  have hprodPos : 0 < ∏ k, ferrersFlagNormSq (m := m) k := by
    exact Finset.prod_pos fun k _ => ferrersFlagNormSq_pos (m := m) k
  intro hdet0
  have hleft :
      ((ferrersFlagMatrix (m := m)).transpose * ferrersFlagMatrix (m := m)).det = 0 := by
    rw [Matrix.det_mul, Matrix.det_transpose, hdet0, zero_mul]
  have hright :
      ((ferrersFlagMatrix (m := m)).transpose * ferrersFlagMatrix (m := m)).det =
        ∏ k, ferrersFlagNormSq (m := m) k := by
    rw [transpose_mul_ferrersFlagMatrix_eq_diagonal (m := m)]
    simp
  exact hprodPos.ne' (hleft.symm.trans hright).symm

theorem correctedMatrix_mul_ferrersFlagMatrix_eq_diagonal
    (G : BipartiteData (m + 1) n) (hFerrers : G.IsFerrersInCurrentOrder)
    (hY : G.HasPositiveYDegree) :
    G.correctedMatrix * ferrersFlagMatrix (m := m) =
      ferrersFlagMatrix (m := m) * Matrix.diagonal (fun k => (G.xDegree k : ℝ)) := by
  ext i k
  calc
    (G.correctedMatrix * ferrersFlagMatrix (m := m)) i k
        = (Matrix.mulVec G.correctedMatrix (ferrersFlagVec (m := m) k)) i := by
            simp [ferrersFlagMatrix, Matrix.mul_apply, Matrix.mulVec, dotProduct]
    _ = (((G.xDegree k : ℝ) • ferrersFlagVec (m := m) k) i) := by
          rw [correctedMatrix_mul_ferrersFlagVec_eq_xDegree_smul (m := m) G hFerrers hY k]
    _ = (ferrersFlagMatrix (m := m) * Matrix.diagonal (fun k => (G.xDegree k : ℝ))) i k := by
          rw [Pi.smul_apply, Matrix.mul_apply, Finset.sum_eq_single k]
          · simp [ferrersFlagMatrix, mul_comm]
          · intro x _ hxk
            rw [Matrix.diagonal_apply_ne _ hxk]
            simp
          · simp [ferrersFlagMatrix]

theorem isFerrersInCurrentOrder_implies_det_correctedMatrix_eq_prod_xDegrees
    (G : BipartiteData (m + 1) n) (hFerrers : G.IsFerrersInCurrentOrder)
    (hY : G.HasPositiveYDegree) :
    G.correctedMatrix.det = ∏ i, (G.xDegree i : ℝ) := by
  have hFne : (ferrersFlagMatrix (m := m)).det ≠ 0 := det_ferrersFlagMatrix_ne_zero (m := m)
  have hdet :
      G.correctedMatrix.det * (ferrersFlagMatrix (m := m)).det =
        (∏ i, (G.xDegree i : ℝ)) * (ferrersFlagMatrix (m := m)).det := by
    calc
      G.correctedMatrix.det * (ferrersFlagMatrix (m := m)).det
          = (G.correctedMatrix * ferrersFlagMatrix (m := m)).det := by
              rw [Matrix.det_mul]
      _ = (ferrersFlagMatrix (m := m) * Matrix.diagonal (fun k => (G.xDegree k : ℝ))).det := by
            rw [correctedMatrix_mul_ferrersFlagMatrix_eq_diagonal (m := m) G hFerrers hY]
      _ = (ferrersFlagMatrix (m := m)).det *
            (Matrix.diagonal (fun k => (G.xDegree k : ℝ))).det := by
              rw [Matrix.det_mul]
      _ = (∏ i, (G.xDegree i : ℝ)) * (ferrersFlagMatrix (m := m)).det := by
            simp [mul_comm, mul_left_comm, mul_assoc]
  exact (mul_right_cancel₀ hFne) hdet

end


end FerrersBound.Proof
