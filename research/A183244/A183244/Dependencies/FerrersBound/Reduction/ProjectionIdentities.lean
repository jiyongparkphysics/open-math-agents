import A183244.Dependencies.FerrersBound.Reduction.NeighborhoodMatrices
import A183244.Dependencies.FerrersBound.Reduction.CompressedMatrix
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.Ring

set_option autoImplicit false

/-!
# Projection identities

This file begins the second structural layer of the proof by rewriting the
corrected matrix `M` as a sum of the subset-indexed matrices `Q_T`.
-/

open scoped BigOperators
open Matrix

namespace FerrersBound.Reduction

variable {m : ℕ}

noncomputable section

/-- The manuscript's overlap-defect term. -/
def overlapDefect (I T : Finset (Fin m)) : ℝ :=
  (((I \ T).card : ℝ) * ((T \ I).card : ℝ)) / ((I.card : ℝ) * (T.card : ℝ))

@[simp]
theorem sum_indicatorVec_mul_indicatorVec (I T : Finset (Fin m)) :
    (∑ i, indicatorVec I i * indicatorVec T i) = ((I ∩ T).card : ℝ) := by
  calc
    ∑ i, indicatorVec I i * indicatorVec T i = ∑ i, indicatorVec (I ∩ T) i := by
      refine Finset.sum_congr rfl ?_
      intro i hi
      by_cases hiI : i ∈ I <;> by_cases hiT : i ∈ T <;>
        simp [indicatorVec, hiI, hiT]
    _ = ((I ∩ T).card : ℝ) := sum_indicatorVec (T := I ∩ T)

@[simp]
theorem trace_allOnesMatrix :
    Matrix.trace (allOnesMatrix (m := m)) = (m : ℝ) := by
  simp [Matrix.trace, allOnesMatrix]

@[simp]
theorem trace_diagIndicator_mul_diagIndicator (I T : Finset (Fin m)) :
    Matrix.trace (diagIndicator I * diagIndicator T) = ((I ∩ T).card : ℝ) := by
  calc
    Matrix.trace (diagIndicator I * diagIndicator T)
        = ∑ i, indicatorVec I i * indicatorVec T i := by
            simp [Matrix.trace, diagIndicator]
    _ = ((I ∩ T).card : ℝ) := sum_indicatorVec_mul_indicatorVec I T

@[simp]
theorem trace_diagIndicator_mul_rankOneAllOnes (I T : Finset (Fin m)) :
    Matrix.trace (diagIndicator I * rankOneAllOnes T) = ((I ∩ T).card : ℝ) := by
  calc
    Matrix.trace (diagIndicator I * rankOneAllOnes T)
        = ∑ i, indicatorVec I i * indicatorVec T i := by
            rw [Matrix.trace]
            refine Finset.sum_congr rfl ?_
            intro i hi
            by_cases hiT : i ∈ T
            · have hsingle :
                  ∑ x ∈ T, Matrix.diagonal (indicatorVec I) i x = Matrix.diagonal (indicatorVec I) i i := by
                    apply Finset.sum_eq_single_of_mem i hiT
                    intro x hx hxi
                    simp [Matrix.diagonal, hxi.symm]
              simp [Matrix.diag, Matrix.mul_apply, diagIndicator, rankOneAllOnes, hiT, hsingle]
            · simp [Matrix.diag, Matrix.mul_apply, diagIndicator, rankOneAllOnes, hiT]
    _ = ((I ∩ T).card : ℝ) := sum_indicatorVec_mul_indicatorVec I T

@[simp]
theorem trace_rankOneAllOnes_mul_diagIndicator (I T : Finset (Fin m)) :
    Matrix.trace (rankOneAllOnes I * diagIndicator T) = ((I ∩ T).card : ℝ) := by
  rw [Matrix.trace_mul_comm, trace_diagIndicator_mul_rankOneAllOnes, Finset.inter_comm]

theorem rankOneAllOnes_mul_rankOneAllOnes_eq_card_inter_smul (I T : Finset (Fin m)) :
    rankOneAllOnes I * rankOneAllOnes T =
      ((I ∩ T).card : ℝ) • Matrix.of (fun i j => indicatorVec I i * indicatorVec T j) := by
  ext i j
  calc
    (rankOneAllOnes I * rankOneAllOnes T) i j
        = indicatorVec I i * indicatorVec T j * (∑ x, indicatorVec I x * indicatorVec T x) := by
            simp [rankOneAllOnes, Matrix.mul_apply, mul_comm]
    _ = indicatorVec I i * indicatorVec T j * ((I ∩ T).card : ℝ) := by
            rw [sum_indicatorVec_mul_indicatorVec]
    _ = (((I ∩ T).card : ℝ) • Matrix.of (fun i j => indicatorVec I i * indicatorVec T j)) i j := by
            simp [mul_comm]

@[simp]
theorem trace_rankOneAllOnes_mul_rankOneAllOnes (I T : Finset (Fin m)) :
    Matrix.trace (rankOneAllOnes I * rankOneAllOnes T) = ((I ∩ T).card : ℝ) ^ 2 := by
  calc
    Matrix.trace (rankOneAllOnes I * rankOneAllOnes T)
        = Matrix.trace (((I ∩ T).card : ℝ) •
            Matrix.of (fun i j => indicatorVec I i * indicatorVec T j)) := by
            rw [rankOneAllOnes_mul_rankOneAllOnes_eq_card_inter_smul]
    _ = ((I ∩ T).card : ℝ) * Matrix.trace (Matrix.of fun i j => indicatorVec I i * indicatorVec T j) := by
            rw [Matrix.trace_smul]
            simp [smul_eq_mul]
    _ = ((I ∩ T).card : ℝ) * ((I ∩ T).card : ℝ) := by
            simp [Matrix.trace, Finset.inter_comm]
    _ = ((I ∩ T).card : ℝ) ^ 2 := by
            ring

theorem restoredProj_mul_restoredProj (I T : Finset (Fin m)) :
    restoredProj I * restoredProj T =
      fluctuationProj I * fluctuationProj T + (1 / (m : ℝ)) • allOnesMatrix := by
  let c : ℝ := 1 / (m : ℝ)
  have hc : c * c * (m : ℝ) = c := by
    dsimp [c]
    simpa [mul_assoc] using inv_natCast_sq_mul_natCast m
  have hJJ : (c • allOnesMatrix (m := m)) * (c • allOnesMatrix) = c • allOnesMatrix := by
    rw [smul_mul_assoc, Matrix.mul_smul, allOnesMatrix_mul_allOnesMatrix, smul_smul, smul_smul]
    simp [hc]
  have hPA : fluctuationProj I * (c • allOnesMatrix) = 0 := by
    rw [Matrix.mul_smul, fluctuationProj_mul_allOnesMatrix]
    simp
  have hAP : (c • allOnesMatrix) * fluctuationProj T = 0 := by
    rw [smul_mul_assoc, allOnesMatrix_mul_fluctuationProj]
    simp
  calc
    restoredProj I * restoredProj T
        = (fluctuationProj I + c • allOnesMatrix) * (fluctuationProj T + c • allOnesMatrix) := by
            simp [restoredProj, c]
    _ = fluctuationProj I * fluctuationProj T
          + fluctuationProj I * (c • allOnesMatrix)
          + ((c • allOnesMatrix) * fluctuationProj T
            + (c • allOnesMatrix) * (c • allOnesMatrix)) := by
            rw [add_mul, mul_add, mul_add]
    _ = fluctuationProj I * fluctuationProj T + 0 + (0 + c • allOnesMatrix) := by
            rw [hPA, hAP, hJJ]
    _ = fluctuationProj I * fluctuationProj T + c • allOnesMatrix := by
            simp
    _ = fluctuationProj I * fluctuationProj T + (1 / (m : ℝ)) • allOnesMatrix := by
            simp [c]

theorem trace_fluctuationProj_mul_fluctuationProj (I T : Finset (Fin m))
    (hI : I.Nonempty) (hT : T.Nonempty) :
    Matrix.trace (fluctuationProj I * fluctuationProj T) =
      ((I ∩ T).card : ℝ)
        - ((I ∩ T).card : ℝ) / (I.card : ℝ)
        - ((I ∩ T).card : ℝ) / (T.card : ℝ)
        + (((I ∩ T).card : ℝ) ^ 2) / ((I.card : ℝ) * (T.card : ℝ)) := by
  let p : ℝ := I.card
  let q : ℝ := T.card
  let r : ℝ := (I ∩ T).card
  have hp : p ≠ 0 := by
    dsimp [p]
    exact_mod_cast Finset.card_ne_zero.mpr hI
  have hq : q ≠ 0 := by
    dsimp [q]
    exact_mod_cast Finset.card_ne_zero.mpr hT
  have hDJ :
      Matrix.trace (diagIndicator I * ((1 / (T.card : ℝ)) • rankOneAllOnes T)) =
        (1 / (T.card : ℝ)) * ((I ∩ T).card : ℝ) := by
    rw [Matrix.mul_smul, Matrix.trace_smul, trace_diagIndicator_mul_rankOneAllOnes]
    simp
  have hJD :
      Matrix.trace (((1 / (I.card : ℝ)) • rankOneAllOnes I) * diagIndicator T) =
        (1 / (I.card : ℝ)) * ((I ∩ T).card : ℝ) := by
    rw [smul_mul_assoc, Matrix.trace_smul, trace_rankOneAllOnes_mul_diagIndicator]
    simp
  have hJJ :
      Matrix.trace (((1 / (I.card : ℝ)) • rankOneAllOnes I) *
          ((1 / (T.card : ℝ)) • rankOneAllOnes T)) =
        ((1 / (I.card : ℝ)) * (1 / (T.card : ℝ))) * (((I ∩ T).card : ℝ) ^ 2) := by
    rw [smul_mul_assoc, Matrix.mul_smul, Matrix.trace_smul, Matrix.trace_smul,
      trace_rankOneAllOnes_mul_rankOneAllOnes]
    simp [mul_assoc]
  calc
    Matrix.trace (fluctuationProj I * fluctuationProj T)
        = Matrix.trace (diagIndicator I * diagIndicator T)
            - Matrix.trace (diagIndicator I * ((1 / (T.card : ℝ)) • rankOneAllOnes T))
            - (Matrix.trace (((1 / (I.card : ℝ)) • rankOneAllOnes I) * diagIndicator T)
                - Matrix.trace (((1 / (I.card : ℝ)) • rankOneAllOnes I) *
                    ((1 / (T.card : ℝ)) • rankOneAllOnes T))) := by
            rw [fluctuationProj, fluctuationProj, sub_mul, mul_sub, mul_sub, Matrix.trace_sub,
              Matrix.trace_sub, Matrix.trace_sub]
    _ = r - (1 / q) * r - ((1 / p) * r - ((1 / p) * (1 / q)) * (r ^ 2)) := by
            rw [trace_diagIndicator_mul_diagIndicator, hDJ, hJD, hJJ]
    _ = r - r / p - r / q + (r ^ 2) / (p * q) := by
            field_simp [hp, hq]
            ring
    _ = ((I ∩ T).card : ℝ)
          - ((I ∩ T).card : ℝ) / (I.card : ℝ)
          - ((I ∩ T).card : ℝ) / (T.card : ℝ)
          + (((I ∩ T).card : ℝ) ^ 2) / ((I.card : ℝ) * (T.card : ℝ)) := by
            simp [p, q, r]

theorem trace_restoredProj_mul_restoredProj_eq_card_inter_add_overlapDefect
    (I T : Finset (Fin m)) (hI : I.Nonempty) (hT : T.Nonempty) :
    Matrix.trace (restoredProj I * restoredProj T) =
      ((I ∩ T).card : ℝ) + overlapDefect I T := by
  let p : ℝ := I.card
  let q : ℝ := T.card
  let r : ℝ := (I ∩ T).card
  have hp : p ≠ 0 := by
    dsimp [p]
    exact_mod_cast Finset.card_ne_zero.mpr hI
  have hq : q ≠ 0 := by
    dsimp [q]
    exact_mod_cast Finset.card_ne_zero.mpr hT
  have hmNat : m ≠ 0 := by
    intro hm
    subst hm
    rcases hI with ⟨i, hi⟩
    exact Fin.elim0 i
  have hm : (m : ℝ) ≠ 0 := by
    exact_mod_cast hmNat
  have hsI : ((I \ T).card : ℝ) = p - r := by
    apply (eq_sub_iff_add_eq).2
    dsimp [p, r]
    exact_mod_cast Finset.card_sdiff_add_card_inter I T
  have hsT : ((T \ I).card : ℝ) = q - r := by
    apply (eq_sub_iff_add_eq).2
    dsimp [q, r]
    rw [Finset.inter_comm]
    exact_mod_cast Finset.card_sdiff_add_card_inter T I
  have hone : (1 / (m : ℝ)) * (m : ℝ) = 1 := by
    field_simp [hm]
  have hp' : (I.card : ℝ) ≠ 0 := by
    simpa [p] using hp
  have hq' : (T.card : ℝ) ≠ 0 := by
    simpa [q] using hq
  calc
    Matrix.trace (restoredProj I * restoredProj T)
        = Matrix.trace (fluctuationProj I * fluctuationProj T) + 1 := by
            rw [restoredProj_mul_restoredProj, Matrix.trace_add, Matrix.trace_smul, trace_allOnesMatrix]
            change Matrix.trace (fluctuationProj I * fluctuationProj T) +
                ((1 / (m : ℝ)) * (m : ℝ)) =
              Matrix.trace (fluctuationProj I * fluctuationProj T) + 1
            rw [hone]
    _ = 1 + (r - r / p - r / q + (r ^ 2) / (p * q)) := by
            rw [trace_fluctuationProj_mul_fluctuationProj I T hI hT]
            ring
    _ = r + overlapDefect I T := by
            unfold overlapDefect
            rw [hsI, hsT]
            dsimp [p, q, r]
            field_simp [hp', hq']
            ring_nf
    _ = ((I ∩ T).card : ℝ) + overlapDefect I T := by
            simp [r]

theorem overlapDefect_nonneg (I T : Finset (Fin m)) :
    0 ≤ overlapDefect I T := by
  unfold overlapDefect
  exact div_nonneg
    (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
    (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))

theorem overlapDefect_eq_zero_iff_comparable
    (I T : Finset (Fin m)) (hI : I.Nonempty) (hT : T.Nonempty) :
    overlapDefect I T = 0 ↔ I ⊆ T ∨ T ⊆ I := by
  have hIcard : (I.card : ℝ) ≠ 0 := by
    exact_mod_cast Finset.card_ne_zero.mpr hI
  have hTcard : (T.card : ℝ) ≠ 0 := by
    exact_mod_cast Finset.card_ne_zero.mpr hT
  have hden : ((I.card : ℝ) * (T.card : ℝ)) ≠ 0 := mul_ne_zero hIcard hTcard
  unfold overlapDefect
  rw [div_eq_zero_iff, mul_eq_zero]
  simp [hden, Finset.card_eq_zero, Finset.sdiff_eq_empty_iff_subset]

theorem trace_restoredProj_mul_restoredProj_ge_card_inter
    (I T : Finset (Fin m)) (hI : I.Nonempty) (hT : T.Nonempty) :
    ((I ∩ T).card : ℝ) ≤ Matrix.trace (restoredProj I * restoredProj T) := by
  rw [trace_restoredProj_mul_restoredProj_eq_card_inter_add_overlapDefect I T hI hT]
  exact le_add_of_nonneg_right (overlapDefect_nonneg I T)

theorem trace_restoredProj_mul_restoredProj_eq_card_inter_iff_comparable
    (I T : Finset (Fin m)) (hI : I.Nonempty) (hT : T.Nonempty) :
    Matrix.trace (restoredProj I * restoredProj T) = ((I ∩ T).card : ℝ) ↔ I ⊆ T ∨ T ⊆ I := by
  rw [trace_restoredProj_mul_restoredProj_eq_card_inter_add_overlapDefect I T hI hT]
  constructor
  · intro h
    have h' : ((I ∩ T).card : ℝ) + overlapDefect I T = ((I ∩ T).card : ℝ) + 0 := by
      simpa using h
    have hz : overlapDefect I T = 0 := add_left_cancel h'
    exact (overlapDefect_eq_zero_iff_comparable I T hI hT).1 hz
  · intro hcomp
    rw [(overlapDefect_eq_zero_iff_comparable I T hI hT).2 hcomp]
    simp

theorem trace_restoredProj_eq_card (T : Finset (Fin m)) (hT : T.Nonempty) :
    Matrix.trace (restoredProj T) = (T.card : ℝ) := by
  calc
    Matrix.trace (restoredProj T) = Matrix.trace (restoredProj T * restoredProj T) := by
      rw [restoredProj_mul_self]
    _ = ((T ∩ T).card : ℝ) + overlapDefect T T := by
      simpa using trace_restoredProj_mul_restoredProj_eq_card_inter_add_overlapDefect T T hT hT
    _ = (T.card : ℝ) := by
      simp [overlapDefect]

end

end FerrersBound.Reduction

namespace FerrersBound.Graph

namespace BipartiteData

variable {m n : ℕ}

noncomputable section

theorem correctedMatrix_eq_sum_restoredProj (G : BipartiteData m n) :
    G.correctedMatrix = ∑ j, FerrersBound.Reduction.restoredProj (G.neighborSet j) := by
  rw [correctedMatrix, G.compressedMatrix_eq_sum_fluctuationProj]
  have hconst :
      ((n : ℝ) / (m : ℝ)) • (FerrersBound.Reduction.allOnesMatrix (m := m))
        = ∑ j : Fin n, (1 / (m : ℝ)) • (FerrersBound.Reduction.allOnesMatrix (m := m)) := by
    ext i k
    rw [Matrix.sum_apply]
    simp [FerrersBound.Reduction.allOnesMatrix, div_eq_mul_inv]
  calc
    (∑ j, FerrersBound.Reduction.fluctuationProj (G.neighborSet j)) +
        ((n : ℝ) / (m : ℝ)) • (FerrersBound.Reduction.allOnesMatrix (m := m))
        =
        (∑ j, FerrersBound.Reduction.fluctuationProj (G.neighborSet j)) +
          ∑ j : Fin n, (1 / (m : ℝ)) • (FerrersBound.Reduction.allOnesMatrix (m := m)) := by
            rw [hconst]
    _ = ∑ j,
          (FerrersBound.Reduction.fluctuationProj (G.neighborSet j) +
            (1 / (m : ℝ)) • (FerrersBound.Reduction.allOnesMatrix (m := m))) := by
            rw [← Finset.sum_add_distrib]
    _ = ∑ j, FerrersBound.Reduction.restoredProj (G.neighborSet j) := by
            simp [FerrersBound.Reduction.restoredProj]

theorem correctedMatrix_isSymm (G : BipartiteData m n) :
    G.correctedMatrix.IsSymm := by
  rw [G.correctedMatrix_eq_sum_restoredProj]
  refine Matrix.IsSymm.ext ?_
  intro i k
  rw [Matrix.sum_apply, Matrix.sum_apply]
  refine Finset.sum_congr rfl ?_
  intro j hj
  simpa using (FerrersBound.Reduction.restoredProj_isSymm (G.neighborSet j)).apply i k

theorem correctedMatrix_isPosSemidef (G : BipartiteData m n) :
    G.correctedMatrix.PosSemidef := by
  rw [G.correctedMatrix_eq_sum_restoredProj]
  simpa using Matrix.posSemidef_sum (s := (Finset.univ : Finset (Fin n)))
    (x := fun j : Fin n => FerrersBound.Reduction.restoredProj (G.neighborSet j))
    (h := fun j _ => FerrersBound.Reduction.restoredProj_posSemidef (G.neighborSet j))

theorem trace_correctedMatrix_eq_sum_xDegree (G : BipartiteData m n) (hY : G.HasPositiveYDegree) :
    Matrix.trace G.correctedMatrix = ∑ i, (G.xDegree i : ℝ) := by
  rw [G.correctedMatrix_eq_sum_restoredProj, Matrix.trace_sum]
  calc
    ∑ j, Matrix.trace (FerrersBound.Reduction.restoredProj (G.neighborSet j))
        = ∑ j, ((G.neighborSet j).card : ℝ) := by
            refine Finset.sum_congr rfl ?_
            intro j hj
            exact FerrersBound.Reduction.trace_restoredProj_eq_card
              (T := G.neighborSet j) ((G.hasPositiveYDegree_iff_neighborSet_nonempty.mp hY) j)
    _ = ∑ j, (G.yDegree j : ℝ) := by
          simp
    _ = ∑ i, (G.xDegree i : ℝ) := by
          exact_mod_cast G.sum_xDegree_eq_sum_yDegree.symm

@[simp]
theorem correctedMatrix_mul_allOnesMatrix (G : BipartiteData m n) :
    G.correctedMatrix * (FerrersBound.Reduction.allOnesMatrix (m := m)) =
      (n : ℝ) • (FerrersBound.Reduction.allOnesMatrix (m := m)) := by
  calc
    G.correctedMatrix * (FerrersBound.Reduction.allOnesMatrix (m := m))
        = (∑ j, FerrersBound.Reduction.restoredProj (G.neighborSet j)) *
            (FerrersBound.Reduction.allOnesMatrix (m := m)) := by
              rw [G.correctedMatrix_eq_sum_restoredProj]
    _ = ∑ j : Fin n, FerrersBound.Reduction.allOnesMatrix (m := m) := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl ?_
          intro j hj
          exact FerrersBound.Reduction.restoredProj_mul_allOnesMatrix (T := G.neighborSet j)
    _ = (n : ℝ) • (FerrersBound.Reduction.allOnesMatrix (m := m)) := by
          ext i k
          rw [Matrix.sum_apply]
          simp [FerrersBound.Reduction.allOnesMatrix]

@[simp]
theorem allOnesMatrix_mul_correctedMatrix (G : BipartiteData m n) :
    (FerrersBound.Reduction.allOnesMatrix (m := m)) * G.correctedMatrix =
      (n : ℝ) • (FerrersBound.Reduction.allOnesMatrix (m := m)) := by
  calc
    (FerrersBound.Reduction.allOnesMatrix (m := m)) * G.correctedMatrix
        = (FerrersBound.Reduction.allOnesMatrix (m := m)) *
            (∑ j, FerrersBound.Reduction.restoredProj (G.neighborSet j)) := by
              rw [G.correctedMatrix_eq_sum_restoredProj]
    _ = ∑ j : Fin n, FerrersBound.Reduction.allOnesMatrix (m := m) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl ?_
          intro j hj
          exact FerrersBound.Reduction.allOnesMatrix_mul_restoredProj (T := G.neighborSet j)
    _ = (n : ℝ) • (FerrersBound.Reduction.allOnesMatrix (m := m)) := by
          ext i k
          rw [Matrix.sum_apply]
          simp [FerrersBound.Reduction.allOnesMatrix]

@[simp]
theorem correctedMatrix_mul_ones_eq_n_smul_ones (G : BipartiteData m n) :
    G.correctedMatrix *ᵥ (1 : Fin m → ℝ) = (n : ℝ) • (1 : Fin m → ℝ) := by
  ext i
  have h :=
    congrArg (fun M : Matrix (Fin m) (Fin m) ℝ => M i i)
      (G.correctedMatrix_mul_allOnesMatrix)
  simpa [Matrix.mulVec, dotProduct, Matrix.mul_apply, FerrersBound.Reduction.allOnesMatrix] using h

end

end BipartiteData

end FerrersBound.Graph
