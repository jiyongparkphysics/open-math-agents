import A183244.Dependencies.FerrersBound.Graph.BipartiteData
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.Matrix.Hermitian
import Mathlib.Algebra.Module.Submodule.Defs
import Mathlib.Data.Real.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.Matrix.Diagonal
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.Symmetric
import Mathlib.Tactic.FieldSimp

set_option autoImplicit false

/-!
# Neighborhood matrices

This file defines the subset-indexed linear-algebra gadgets attached to a
subset `T ⊆ X`, where `X` is indexed by `Fin m`.

Manuscript notation:

- `1_T`    -> `indicatorVec T`
- `D_T`    -> `diagIndicator T`
- `J_T`    -> `rankOneAllOnes T`
- `P_T`    -> `fluctuationProj T`
- `Q_T`    -> `restoredProj T`
- `H_T`    -> `meanZeroSupportedSubspace T`
-/

open scoped BigOperators Matrix
open Matrix

namespace FerrersBound.Reduction

variable {m : ℕ}

noncomputable section

/-- The indicator vector `1_T`. -/
def indicatorVec (T : Finset (Fin m)) : Fin m → ℝ :=
  fun i => if i ∈ T then 1 else 0

@[simp]
theorem indicatorVec_apply (T : Finset (Fin m)) (i : Fin m) :
    indicatorVec T i = if i ∈ T then 1 else 0 := rfl

@[simp]
theorem indicatorVec_apply_of_mem {T : Finset (Fin m)} {i : Fin m} (hi : i ∈ T) :
    indicatorVec T i = 1 := by
  simp [indicatorVec, hi]

@[simp]
theorem indicatorVec_apply_of_not_mem {T : Finset (Fin m)} {i : Fin m} (hi : i ∉ T) :
    indicatorVec T i = 0 := by
  simp [indicatorVec, hi]

@[simp]
theorem indicatorVec_mul_self (T : Finset (Fin m)) (i : Fin m) :
    indicatorVec T i * indicatorVec T i = indicatorVec T i := by
  by_cases hi : i ∈ T <;> simp [indicatorVec, hi]

@[simp]
theorem sum_indicatorVec (T : Finset (Fin m)) :
    (∑ i, indicatorVec T i) = (T.card : ℝ) := by
  calc
    ∑ i, indicatorVec T i = ∑ i, if i ∈ T then (1 : ℝ) else 0 := by
      rfl
    _ = T.sum (fun _ => (1 : ℝ)) := by
      simp
    _ = (T.card : ℝ) := by
      simp

@[simp]
theorem sum_indicatorVec_mul (T : Finset (Fin m)) (u : Fin m → ℝ) :
    (∑ i, indicatorVec T i * u i) = T.sum u := by
  calc
    (∑ i, indicatorVec T i * u i) = ∑ i, if i ∈ T then u i else 0 := by
      refine Finset.sum_congr rfl ?_
      intro i hi
      by_cases hiT : i ∈ T <;> simp [indicatorVec, hiT]
    _ = T.sum u := by
      simp

/-- The diagonal matrix `D_T = diag(1_T)`. -/
def diagIndicator (T : Finset (Fin m)) : Matrix (Fin m) (Fin m) ℝ :=
  Matrix.diagonal (indicatorVec T)

/-- The rank-one matrix `J_T = 1_T 1_T^T`. -/
def rankOneAllOnes (T : Finset (Fin m)) : Matrix (Fin m) (Fin m) ℝ :=
  Matrix.of fun i j => indicatorVec T i * indicatorVec T j

/-- The global all-ones matrix on `Fin m`. -/
def allOnesMatrix : Matrix (Fin m) (Fin m) ℝ :=
  Matrix.of fun _ _ => 1

/-- The matrix whose rows are constant and equal to `1_T`. -/
def rowIndicatorMatrix (T : Finset (Fin m)) : Matrix (Fin m) (Fin m) ℝ :=
  Matrix.of fun i _ => indicatorVec T i

/-- The matrix whose columns are constant and equal to `1_T`. -/
def colIndicatorMatrix (T : Finset (Fin m)) : Matrix (Fin m) (Fin m) ℝ :=
  Matrix.of fun _ j => indicatorVec T j

/-- The fluctuation projection `P_T = D_T - (1 / |T|) J_T`. -/
def fluctuationProj (T : Finset (Fin m)) : Matrix (Fin m) (Fin m) ℝ :=
  diagIndicator T - (1 / (T.card : ℝ)) • rankOneAllOnes T

/-- The restored projection `Q_T = P_T + (1 / m) J`. -/
def restoredProj (T : Finset (Fin m)) : Matrix (Fin m) (Fin m) ℝ :=
  fluctuationProj T + (1 / (m : ℝ)) • allOnesMatrix

/-- The mean-zero subspace supported on `T`. -/
def meanZeroSupportedSubspace (T : Finset (Fin m)) : Submodule ℝ (Fin m → ℝ) where
  carrier := {u | (∀ i, i ∉ T → u i = 0) ∧ T.sum u = 0}
  zero_mem' := by
    simp
  add_mem' := by
    intro u v hu hv
    constructor
    · intro i hi
      simp [hu.1 i hi, hv.1 i hi]
    · simp [hu.2, hv.2, Finset.sum_add_distrib]
  smul_mem' := by
    intro a u hu
    constructor
    · intro i hi
      simp [hu.1 i hi]
    · simpa [Finset.mul_sum] using congrArg (fun x : ℝ => a * x) hu.2

@[simp]
theorem diagIndicator_apply (T : Finset (Fin m)) (i j : Fin m) :
    diagIndicator T i j = if i = j then indicatorVec T i else 0 := by
  by_cases hij : i = j <;> simp [diagIndicator, hij]

@[simp]
theorem rankOneAllOnes_apply (T : Finset (Fin m)) (i j : Fin m) :
    rankOneAllOnes T i j = indicatorVec T i * indicatorVec T j := by
  simp [rankOneAllOnes]

@[simp]
theorem allOnesMatrix_apply (i j : Fin m) :
    allOnesMatrix i j = 1 := by
  simp [allOnesMatrix]

@[simp]
theorem rowIndicatorMatrix_apply (T : Finset (Fin m)) (i j : Fin m) :
    rowIndicatorMatrix T i j = indicatorVec T i := by
  simp [rowIndicatorMatrix]

@[simp]
theorem colIndicatorMatrix_apply (T : Finset (Fin m)) (i j : Fin m) :
    colIndicatorMatrix T i j = indicatorVec T j := by
  simp [colIndicatorMatrix]

@[simp]
theorem allOnesMatrix_eq_rankOneAllOnes_univ :
    allOnesMatrix = rankOneAllOnes (Finset.univ : Finset (Fin m)) := by
  ext i j
  simp [allOnesMatrix, rankOneAllOnes, indicatorVec]

@[simp]
theorem diagIndicator_mul_diagIndicator (T : Finset (Fin m)) :
    diagIndicator T * diagIndicator T = diagIndicator T := by
  ext i j
  by_cases hij : i = j <;> simp [diagIndicator, indicatorVec, hij]

@[simp]
theorem diagIndicator_mul_rankOneAllOnes (T : Finset (Fin m)) :
    diagIndicator T * rankOneAllOnes T = rankOneAllOnes T := by
  ext i j
  by_cases hi : i ∈ T <;> by_cases hj : j ∈ T <;>
    simp [diagIndicator, rankOneAllOnes, indicatorVec, hi, hj]

@[simp]
theorem rankOneAllOnes_mul_diagIndicator (T : Finset (Fin m)) :
    rankOneAllOnes T * diagIndicator T = rankOneAllOnes T := by
  ext i j
  by_cases hi : i ∈ T <;> by_cases hj : j ∈ T <;>
    simp [diagIndicator, rankOneAllOnes, indicatorVec, hi, hj]

@[simp]
theorem rankOneAllOnes_mul_rankOneAllOnes (T : Finset (Fin m)) :
    rankOneAllOnes T * rankOneAllOnes T = (T.card : ℝ) • rankOneAllOnes T := by
  ext i j
  by_cases hi : i ∈ T <;> by_cases hj : j ∈ T <;>
    simp [rankOneAllOnes, indicatorVec, Matrix.mul_apply, hi, hj]

@[simp]
theorem allOnesMatrix_mul_allOnesMatrix :
    allOnesMatrix (m := m) * allOnesMatrix = (m : ℝ) • allOnesMatrix := by
  ext i j
  simp [allOnesMatrix, Matrix.mul_apply]

@[simp]
theorem diagIndicator_mul_allOnesMatrix (T : Finset (Fin m)) :
    diagIndicator T * allOnesMatrix = rowIndicatorMatrix T := by
  ext i j
  simp [diagIndicator, allOnesMatrix, rowIndicatorMatrix]

@[simp]
theorem rankOneAllOnes_mul_allOnesMatrix (T : Finset (Fin m)) :
    rankOneAllOnes T * allOnesMatrix = (T.card : ℝ) • rowIndicatorMatrix T := by
  ext i j
  by_cases hi : i ∈ T <;>
    simp [rankOneAllOnes, allOnesMatrix, rowIndicatorMatrix, indicatorVec, Matrix.mul_apply, hi]

@[simp]
theorem allOnesMatrix_mul_diagIndicator (T : Finset (Fin m)) :
    allOnesMatrix * diagIndicator T = colIndicatorMatrix T := by
  ext i j
  simp [diagIndicator, allOnesMatrix, colIndicatorMatrix]

@[simp]
theorem allOnesMatrix_mul_rankOneAllOnes (T : Finset (Fin m)) :
    allOnesMatrix * rankOneAllOnes T = (T.card : ℝ) • colIndicatorMatrix T := by
  ext i j
  by_cases hj : j ∈ T <;>
    simp [rankOneAllOnes, allOnesMatrix, colIndicatorMatrix, indicatorVec, Matrix.mul_apply, hj]

theorem inv_natCast_sq_mul_natCast (k : ℕ) :
    (1 / (k : ℝ)) * (1 / (k : ℝ)) * (k : ℝ) = 1 / (k : ℝ) := by
  by_cases hk : k = 0
  · simp [hk]
  · have hkR : (k : ℝ) ≠ 0 := by
      exact_mod_cast hk
    field_simp [hkR]

@[simp]
theorem fluctuationProj_mul_self (T : Finset (Fin m)) :
    fluctuationProj T * fluctuationProj T = fluctuationProj T := by
  let c : ℝ := 1 / (T.card : ℝ)
  have hc : c * c * (T.card : ℝ) = c := by
    dsimp [c]
    simpa [mul_assoc] using inv_natCast_sq_mul_natCast T.card
  have hDJ : diagIndicator T * (c • rankOneAllOnes T) = c • rankOneAllOnes T := by
    rw [Matrix.mul_smul, diagIndicator_mul_rankOneAllOnes]
  have hJD : (c • rankOneAllOnes T) * diagIndicator T = c • rankOneAllOnes T := by
    rw [smul_mul_assoc, rankOneAllOnes_mul_diagIndicator]
  have hJJ : (c • rankOneAllOnes T) * (c • rankOneAllOnes T) =
      (c * c * (T.card : ℝ)) • rankOneAllOnes T := by
    rw [smul_mul_assoc, Matrix.mul_smul, rankOneAllOnes_mul_rankOneAllOnes, smul_smul, smul_smul]
  calc
    fluctuationProj T * fluctuationProj T
        = (diagIndicator T - c • rankOneAllOnes T) * (diagIndicator T - c • rankOneAllOnes T) := by
            simp [fluctuationProj, c]
    _ = diagIndicator T * diagIndicator T
          - diagIndicator T * (c • rankOneAllOnes T)
          - ((c • rankOneAllOnes T) * diagIndicator T
            - (c • rankOneAllOnes T) * (c • rankOneAllOnes T)) := by
            rw [sub_mul, mul_sub, mul_sub]
    _ = diagIndicator T - c • rankOneAllOnes T
          - (c • rankOneAllOnes T - (c * c * (T.card : ℝ)) • rankOneAllOnes T) := by
            rw [diagIndicator_mul_diagIndicator, hDJ, hJD, hJJ]
    _ = diagIndicator T - c • rankOneAllOnes T - c • rankOneAllOnes T
          + (c * c * (T.card : ℝ)) • rankOneAllOnes T := by
            simp [sub_eq_add_neg, add_left_comm, add_comm]
    _ = diagIndicator T - c • rankOneAllOnes T := by
            ext i j
            by_cases hi : i ∈ T <;> by_cases hj : j ∈ T <;> by_cases hij : i = j <;>
              simp [diagIndicator, rankOneAllOnes, indicatorVec, hi, hj, hij, hc]
    _ = fluctuationProj T := by
            simp [fluctuationProj, c]

@[simp]
theorem fluctuationProj_mul_allOnesMatrix (T : Finset (Fin m)) :
    fluctuationProj T * allOnesMatrix = 0 := by
  by_cases hT : T.card = 0
  · have hT' : T = ∅ := Finset.card_eq_zero.mp hT
    subst hT'
    rw [fluctuationProj, sub_mul, diagIndicator_mul_allOnesMatrix, smul_mul_assoc,
      rankOneAllOnes_mul_allOnesMatrix]
    ext i j
    simp [rowIndicatorMatrix, indicatorVec]
  · have hcard : (T.card : ℝ) ≠ 0 := by
      exact_mod_cast hT
    have hone : (1 / (T.card : ℝ)) * (T.card : ℝ) = 1 := by
      field_simp [hcard]
    calc
      fluctuationProj T * allOnesMatrix
          = rowIndicatorMatrix T - ((1 / (T.card : ℝ)) * (T.card : ℝ)) • rowIndicatorMatrix T := by
              rw [fluctuationProj, sub_mul, diagIndicator_mul_allOnesMatrix, smul_mul_assoc,
                rankOneAllOnes_mul_allOnesMatrix, smul_smul]
      _ = rowIndicatorMatrix T - rowIndicatorMatrix T := by
              rw [hone]
              simp
      _ = 0 := by
              simp

@[simp]
theorem allOnesMatrix_mul_fluctuationProj (T : Finset (Fin m)) :
    allOnesMatrix * fluctuationProj T = 0 := by
  by_cases hT : T.card = 0
  · have hT' : T = ∅ := Finset.card_eq_zero.mp hT
    subst hT'
    rw [fluctuationProj, mul_sub, allOnesMatrix_mul_diagIndicator, Matrix.mul_smul,
      allOnesMatrix_mul_rankOneAllOnes]
    ext i j
    simp [colIndicatorMatrix, indicatorVec]
  · have hcard : (T.card : ℝ) ≠ 0 := by
      exact_mod_cast hT
    have hone : (1 / (T.card : ℝ)) * (T.card : ℝ) = 1 := by
      field_simp [hcard]
    calc
      allOnesMatrix * fluctuationProj T
          = colIndicatorMatrix T - ((1 / (T.card : ℝ)) * (T.card : ℝ)) • colIndicatorMatrix T := by
              rw [fluctuationProj, mul_sub, allOnesMatrix_mul_diagIndicator, Matrix.mul_smul,
                allOnesMatrix_mul_rankOneAllOnes, smul_smul]
      _ = colIndicatorMatrix T - colIndicatorMatrix T := by
              rw [hone]
              simp
      _ = 0 := by
              simp

@[simp]
theorem restoredProj_mul_self (T : Finset (Fin m)) :
    restoredProj T * restoredProj T = restoredProj T := by
  let c : ℝ := 1 / (m : ℝ)
  have hc : c * c * (m : ℝ) = c := by
    dsimp [c]
    simpa [mul_assoc] using inv_natCast_sq_mul_natCast m
  have hJJ : (c • allOnesMatrix (m := m)) * (c • allOnesMatrix) =
      (c * c * (m : ℝ)) • allOnesMatrix := by
    rw [smul_mul_assoc, Matrix.mul_smul, allOnesMatrix_mul_allOnesMatrix, smul_smul, smul_smul]
  have hPA : fluctuationProj T * (c • allOnesMatrix) = 0 := by
    rw [Matrix.mul_smul, fluctuationProj_mul_allOnesMatrix]
    simp
  have hAP : (c • allOnesMatrix) * fluctuationProj T = 0 := by
    rw [smul_mul_assoc, allOnesMatrix_mul_fluctuationProj]
    simp
  calc
    restoredProj T * restoredProj T
        = (fluctuationProj T + c • allOnesMatrix) * (fluctuationProj T + c • allOnesMatrix) := by
            simp [restoredProj, c]
    _ = fluctuationProj T * fluctuationProj T
          + fluctuationProj T * (c • allOnesMatrix)
          + ((c • allOnesMatrix) * fluctuationProj T
            + (c • allOnesMatrix) * (c • allOnesMatrix)) := by
            rw [add_mul, mul_add, mul_add]
    _ = fluctuationProj T + 0 + (0 + (c * c * (m : ℝ)) • allOnesMatrix) := by
            rw [fluctuationProj_mul_self, hPA, hAP, hJJ]
    _ = fluctuationProj T + c • allOnesMatrix := by
            rw [hc]
            simp
    _ = restoredProj T := by
            simp [restoredProj, c]

@[simp]
theorem restoredProj_mul_allOnesMatrix (T : Finset (Fin m)) :
    restoredProj T * allOnesMatrix = allOnesMatrix := by
  by_cases hm : m = 0
  · subst hm
    ext i j
    exact Fin.elim0 i
  · have hmR : (m : ℝ) ≠ 0 := by
      exact_mod_cast hm
    have hone : (1 / (m : ℝ)) * (m : ℝ) = 1 := by
      field_simp [hmR]
    calc
      restoredProj T * allOnesMatrix
          = fluctuationProj T * allOnesMatrix +
              ((1 / (m : ℝ)) • allOnesMatrix) * allOnesMatrix := by
                rw [restoredProj, add_mul]
      _ = 0 + ((1 / (m : ℝ)) • allOnesMatrix) * allOnesMatrix := by
            rw [fluctuationProj_mul_allOnesMatrix]
      _ = 0 + ((1 / (m : ℝ)) • ((m : ℝ) • allOnesMatrix)) := by
            rw [smul_mul_assoc, allOnesMatrix_mul_allOnesMatrix]
      _ = 0 + (((1 / (m : ℝ)) * (m : ℝ)) • allOnesMatrix) := by
            rw [smul_smul]
      _ = allOnesMatrix := by
            rw [hone, one_smul]
            simp

@[simp]
theorem allOnesMatrix_mul_restoredProj (T : Finset (Fin m)) :
    allOnesMatrix * restoredProj T = allOnesMatrix := by
  by_cases hm : m = 0
  · subst hm
    ext i j
    exact Fin.elim0 i
  · have hmR : (m : ℝ) ≠ 0 := by
      exact_mod_cast hm
    have hone : (m : ℝ) * (1 / (m : ℝ)) = 1 := by
      field_simp [hmR]
    calc
      allOnesMatrix * restoredProj T
          = allOnesMatrix * fluctuationProj T +
              allOnesMatrix * ((1 / (m : ℝ)) • allOnesMatrix) := by
                rw [restoredProj, mul_add]
      _ = 0 + allOnesMatrix * ((1 / (m : ℝ)) • allOnesMatrix) := by
            rw [allOnesMatrix_mul_fluctuationProj]
      _ = 0 + ((m : ℝ) * (1 / (m : ℝ))) • allOnesMatrix := by
            rw [Matrix.mul_smul, allOnesMatrix_mul_allOnesMatrix, smul_smul, mul_comm]
      _ = allOnesMatrix := by
            rw [hone, one_smul]
            simp

@[simp]
theorem fluctuationProj_mul_ones_eq_zero (T : Finset (Fin m)) :
    fluctuationProj T *ᵥ (1 : Fin m → ℝ) = 0 := by
  ext i
  have h :=
    congrArg (fun M : Matrix (Fin m) (Fin m) ℝ => M i i)
      (fluctuationProj_mul_allOnesMatrix (T := T))
  simpa [Matrix.mulVec, dotProduct, Matrix.mul_apply, allOnesMatrix] using h

@[simp]
theorem restoredProj_mul_ones_eq_one (T : Finset (Fin m)) :
    restoredProj T *ᵥ (1 : Fin m → ℝ) = 1 := by
  ext i
  have h :=
    congrArg (fun M : Matrix (Fin m) (Fin m) ℝ => M i i)
      (restoredProj_mul_allOnesMatrix (T := T))
  simpa [Matrix.mulVec, dotProduct, Matrix.mul_apply, allOnesMatrix] using h

@[simp]
theorem fluctuationProj_mul_restoredProj (T : Finset (Fin m)) :
    fluctuationProj T * restoredProj T = fluctuationProj T := by
  calc
    fluctuationProj T * restoredProj T
        = fluctuationProj T * (fluctuationProj T + (1 / (m : ℝ)) • allOnesMatrix) := by
            simp [restoredProj]
    _ = fluctuationProj T * fluctuationProj T
          + fluctuationProj T * ((1 / (m : ℝ)) • allOnesMatrix) := by
            rw [mul_add]
    _ = fluctuationProj T + 0 := by
            rw [fluctuationProj_mul_self, Matrix.mul_smul, fluctuationProj_mul_allOnesMatrix]
            simp
    _ = fluctuationProj T := by
            simp

@[simp]
theorem restoredProj_mul_fluctuationProj (T : Finset (Fin m)) :
    restoredProj T * fluctuationProj T = fluctuationProj T := by
  calc
    restoredProj T * fluctuationProj T
        = (fluctuationProj T + (1 / (m : ℝ)) • allOnesMatrix) * fluctuationProj T := by
            simp [restoredProj]
    _ = fluctuationProj T * fluctuationProj T
          + ((1 / (m : ℝ)) • allOnesMatrix) * fluctuationProj T := by
            rw [add_mul]
    _ = fluctuationProj T + 0 := by
            rw [fluctuationProj_mul_self, smul_mul_assoc, allOnesMatrix_mul_fluctuationProj]
            simp
    _ = fluctuationProj T := by
            simp

theorem diagIndicator_isSymm (T : Finset (Fin m)) :
    (diagIndicator T).IsSymm := by
  simp [diagIndicator]

theorem rankOneAllOnes_isSymm (T : Finset (Fin m)) :
    (rankOneAllOnes T).IsSymm := by
  refine Matrix.IsSymm.ext ?_
  intro i j
  by_cases hi : i ∈ T <;> by_cases hj : j ∈ T <;>
    simp [rankOneAllOnes, indicatorVec, hi, hj]

theorem allOnesMatrix_isSymm :
    (allOnesMatrix (m := m)).IsSymm := by
  simpa using rankOneAllOnes_isSymm (T := (Finset.univ : Finset (Fin m)))

theorem fluctuationProj_isSymm (T : Finset (Fin m)) :
    (fluctuationProj T).IsSymm := by
  exact (diagIndicator_isSymm T).sub ((rankOneAllOnes_isSymm T).smul _)

theorem restoredProj_isSymm (T : Finset (Fin m)) :
    (restoredProj T).IsSymm := by
  exact (fluctuationProj_isSymm T).add ((allOnesMatrix_isSymm (m := m)).smul _)

@[simp]
theorem diagIndicator_mulVec_apply (T : Finset (Fin m)) (u : Fin m → ℝ) (i : Fin m) :
    (diagIndicator T *ᵥ u) i = indicatorVec T i * u i := by
  simpa [diagIndicator, mul_comm] using Matrix.mulVec_diagonal (indicatorVec T) u i

@[simp]
theorem rankOneAllOnes_mulVec_apply (T : Finset (Fin m)) (u : Fin m → ℝ) (i : Fin m) :
    (rankOneAllOnes T *ᵥ u) i = indicatorVec T i * T.sum u := by
  calc
    (rankOneAllOnes T *ᵥ u) i = ∑ j, (indicatorVec T i * indicatorVec T j) * u j := by
      simp [Matrix.mulVec, dotProduct, rankOneAllOnes]
    _ = indicatorVec T i * (∑ j, indicatorVec T j * u j) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl ?_
      intro j hj
      ring
    _ = indicatorVec T i * T.sum u := by
      rw [sum_indicatorVec_mul]

@[simp]
theorem allOnesMatrix_mulVec_apply (u : Fin m → ℝ) (i : Fin m) :
    (allOnesMatrix (m := m) *ᵥ u) i = ∑ j, u j := by
  simp [Matrix.mulVec, dotProduct, allOnesMatrix]

theorem fluctuationProj_mulVec_apply (T : Finset (Fin m)) (u : Fin m → ℝ) (i : Fin m) :
    (fluctuationProj T *ᵥ u) i =
      indicatorVec T i * (u i - T.sum u / (T.card : ℝ)) := by
  calc
    (fluctuationProj T *ᵥ u) i
        = (diagIndicator T *ᵥ u) i - (((1 / (T.card : ℝ)) • rankOneAllOnes T) *ᵥ u) i := by
            simp [fluctuationProj, sub_mulVec]
    _ = indicatorVec T i * u i - (1 / (T.card : ℝ)) * (rankOneAllOnes T *ᵥ u) i := by
            simp [diagIndicator_mulVec_apply, smul_mulVec]
    _ = indicatorVec T i * u i - (1 / (T.card : ℝ)) * (indicatorVec T i * T.sum u) := by
            rw [rankOneAllOnes_mulVec_apply]
    _ = indicatorVec T i * (u i - T.sum u / (T.card : ℝ)) := by
            by_cases hi : i ∈ T
            · simp [indicatorVec, hi, div_eq_mul_inv, mul_comm]
            · simp [indicatorVec, hi]

theorem fluctuationProj_mulVec_mem_meanZeroSupportedSubspace
    (T : Finset (Fin m)) (u : Fin m → ℝ) :
    fluctuationProj T *ᵥ u ∈ meanZeroSupportedSubspace T := by
  constructor
  · intro i hi
    rw [fluctuationProj_mulVec_apply, indicatorVec_apply_of_not_mem hi]
    simp
  · by_cases hT : T.card = 0
    · have hT' : T = ∅ := Finset.card_eq_zero.mp hT
      subst hT'
      simp [fluctuationProj_mulVec_apply]
    · have hcard : (T.card : ℝ) ≠ 0 := by
        exact_mod_cast hT
      calc
        T.sum (fun i => (fluctuationProj T *ᵥ u) i)
            = T.sum (fun i => u i - T.sum u / (T.card : ℝ)) := by
                refine Finset.sum_congr rfl ?_
                intro i hi
                rw [fluctuationProj_mulVec_apply, indicatorVec_apply_of_mem hi]
                simp
        _ = T.sum u - T.card • (T.sum u / (T.card : ℝ)) := by
              rw [Finset.sum_sub_distrib]
              simp
        _ = 0 := by
              rw [nsmul_eq_mul]
              field_simp [hcard]
              ring

theorem fluctuationProj_mulVec_eq_self_of_mem_meanZeroSupportedSubspace
    (T : Finset (Fin m)) {u : Fin m → ℝ}
    (hu : u ∈ meanZeroSupportedSubspace T) :
    fluctuationProj T *ᵥ u = u := by
  ext i
  by_cases hi : i ∈ T
  · rw [fluctuationProj_mulVec_apply, indicatorVec_apply_of_mem hi]
    simp [hu.2]
  · rw [fluctuationProj_mulVec_apply, indicatorVec_apply_of_not_mem hi]
    simp [hu.1 i hi]

theorem eq_of_mem_of_fluctuationProj_mulVec_eq_zero
    (T : Finset (Fin m)) {u : Fin m → ℝ} {i k : Fin m}
    (hi : i ∈ T) (hk : k ∈ T) (hzero : fluctuationProj T *ᵥ u = 0) :
    u i = u k := by
  have hi0 : (fluctuationProj T *ᵥ u) i = 0 := by
    simpa [Pi.zero_apply] using congrArg (fun v : Fin m → ℝ => v i) hzero
  have hk0 : (fluctuationProj T *ᵥ u) k = 0 := by
    simpa [Pi.zero_apply] using congrArg (fun v : Fin m → ℝ => v k) hzero
  rw [fluctuationProj_mulVec_apply, indicatorVec_apply_of_mem hi] at hi0
  rw [fluctuationProj_mulVec_apply, indicatorVec_apply_of_mem hk] at hk0
  have hi0' : u i - T.sum u / (T.card : ℝ) = 0 := by
    simpa using hi0
  have hk0' : u k - T.sum u / (T.card : ℝ) = 0 := by
    simpa using hk0
  calc
    u i = T.sum u / (T.card : ℝ) := sub_eq_zero.mp hi0'
    _ = u k := (sub_eq_zero.mp hk0').symm

theorem fluctuationProj_toEuclideanLin_isSymmetricProjection (T : Finset (Fin m)) :
    (fluctuationProj T).toEuclideanLin.IsSymmetricProjection := by
  refine ⟨?_, ?_⟩
  · rw [IsIdempotentElem]
    ext v i
    simp [Matrix.toLpLin_apply, mulVec_mulVec,
      fluctuationProj_mul_self]
  · rw [← Matrix.isHermitian_iff_isSymmetric]
    simpa using fluctuationProj_isSymm (m := m) T

theorem restoredProj_toEuclideanLin_isSymmetricProjection (T : Finset (Fin m)) :
    (restoredProj T).toEuclideanLin.IsSymmetricProjection := by
  refine ⟨?_, ?_⟩
  · rw [IsIdempotentElem]
    ext v i
    simp [Matrix.toLpLin_apply, mulVec_mulVec,
      restoredProj_mul_self]
  · rw [← Matrix.isHermitian_iff_isSymmetric]
    simpa using restoredProj_isSymm (m := m) T

theorem fluctuationProj_posSemidef (T : Finset (Fin m)) :
    (fluctuationProj T).PosSemidef := by
  rw [← Matrix.isPositive_toEuclideanLin_iff]
  exact (fluctuationProj_toEuclideanLin_isSymmetricProjection (m := m) T).isPositive

theorem restoredProj_posSemidef (T : Finset (Fin m)) :
    (restoredProj T).PosSemidef := by
  rw [← Matrix.isPositive_toEuclideanLin_iff]
  exact (restoredProj_toEuclideanLin_isSymmetricProjection (m := m) T).isPositive

end

end FerrersBound.Reduction
