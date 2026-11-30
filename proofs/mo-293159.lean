import OMAStatements.S_mo_293159
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.LinearAlgebra.Matrix.Hermitian
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.ExpLog.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs

/-!
# Traces of powers and of the matrix logarithm in MO 293159(ii)

Credit: @jiyongparkphysics
Source: https://mathoverflow.net/questions/293159/eigenvalues-of-a-specific-hankel-matrix

Writing xᵢ = tan θᵢ turns the matrix into a symmetric Cauchy matrix multiplied
on both sides by diag(sec θᵢ). The Cauchy determinant formula, proved by
elimination, evaluates every principal minor as a positive sine product.
The sums of these products give det(I − zG). Its negative logarithmic
derivative recovers every positive power trace. Positive definiteness and the
spectral theorem also evaluate the trace of the principal matrix logarithm.
-/

namespace MOCauchy

open Matrix Finset

private noncomputable def cm {ι : Type*} (x : ι → ℝ) : Matrix ι ι ℝ :=
  Matrix.of fun i j => 1 / (x i+x j)

private noncomputable def pairs {ι : Type*} [Fintype ι] [LinearOrder ι] (x : ι → ℝ) : ℝ :=
  ∏ i, ∏ j, if i<j then ((x j-x i)/(x i+x j))^2 else 1

private theorem det_step {n : ℕ} (x : Fin (n+1) → ℝ) (hx : ∀ i, 0 < x i) :
    (cm x).det =
      (1/(2*x 0)) * (∏ i : Fin n, ((x i.succ-x 0)/(x 0+x i.succ))^2) *
        (cm (fun i : Fin n => x i.succ)).det := by
  classical
  let c : Fin (n+1) → ℝ := fun i => if i=0 then 0 else -(2*x 0)/(x i+x 0)
  let B : Matrix (Fin (n+1)) (Fin (n+1)) ℝ :=
    Matrix.of fun i j => cm x i j + c i * cm x 0 j
  let t : Fin n → ℝ := fun i => (x i.succ-x 0)/(x 0+x i.succ)
  have hdet : B.det = (cm x).det :=
    Matrix.det_eq_of_forall_row_eq_smul_add_const c 0 (by simp [c]) (fun _ _ => rfl)
  have nonzero (i j : Fin (n+1)) : x i+x j ≠ 0 := (add_pos (hx i) (hx j)).ne'
  have b0 : B 0 0 = 1/(2*x 0) := by simp [B,cm,c,two_mul]
  have bn (i : Fin (n+1)) (hi : i ≠ 0) : B i 0 = 0 := by
    simp only [B,cm,Matrix.of_apply,c,if_neg hi]
    field_simp [nonzero, (hx 0).ne']
    ring
  have hminor : B.submatrix Fin.succ Fin.succ =
      Matrix.of fun i j : Fin n => t i *
        ((Matrix.of fun i j : Fin n => t j * cm (fun k : Fin n => x k.succ) i j) i j) := by
    ext i j
    simp only [Matrix.submatrix_apply,B,Matrix.of_apply,cm,c,t,if_neg (Fin.succ_ne_zero i)]
    field_simp [nonzero, (hx 0).ne']
    ring
  rw [← hdet, Matrix.det_succ_column_zero B, Finset.sum_eq_single 0]
  · simp only [Fin.val_zero, pow_zero, one_mul, Fin.succAbove_zero, b0, hminor,
      Matrix.det_mul_column, Matrix.det_mul_row]
    rw [Finset.prod_pow]
    change _ = 1/(2*x 0) * (∏ i, t i)^2 * _
    ring
  · intro i _ hi
    simp [bn i hi]
  · simp

private theorem det_fin {n : ℕ} (x : Fin n → ℝ) (hx : ∀ i, 0 < x i) :
    (cm x).det = (∏ i, 1/(2*x i)) * pairs x := by
  induction n with
  | zero => simp [pairs]
  | succ n ih =>
    have hp : pairs x = (∏ i : Fin n, ((x i.succ-x 0)/(x 0+x i.succ))^2) *
        pairs (fun i : Fin n => x i.succ) := by
      simp [pairs, Fin.prod_univ_succ]
    rw [det_step x hx, ih _ (fun i => hx i.succ), hp,
      Fin.prod_univ_succ (fun i => 1/(2*x i))]
    ring

/-- The symmetric Cauchy determinant on any finite linearly ordered index set. -/
theorem det_symmetric {ι : Type*} [Fintype ι] [LinearOrder ι]
    (x : ι → ℝ) (hx : ∀ i, 0 < x i) :
    (Matrix.of fun i j : ι => 1/(x i+x j)).det =
      (∏ i, 1/(2*x i)) * ∏ i, ∏ j, if i<j then ((x j-x i)/(x i+x j))^2 else 1 := by
  classical
  let e := Fintype.orderIsoFinOfCardEq ι rfl
  have hr := det_fin (fun i => x (e i)) (fun i => hx (e i))
  have hd : (cm (fun i => x (e i))).det = (cm x).det :=
    Matrix.det_submatrix_equiv_self e.toEquiv (cm x)
  rw [hd] at hr
  change (cm x).det = _
  rw [hr]
  congr 1
  · exact e.toEquiv.prod_comp (fun i => 1/(2*x i))
  · unfold pairs
    let f (i j : ι) : ℝ := if i<j then ((x j-x i)/(x i+x j))^2 else 1
    calc
      _ = ∏ i, ∏ j, f (e i) (e j) := by simp [f]
      _ = ∏ i, ∏ j, f (e i) j := by
        exact Finset.prod_congr rfl (fun i _ => e.toEquiv.prod_comp (f (e i)))
      _ = _ := e.toEquiv.prod_comp (fun i => ∏ j, f i j)

end MOCauchy

namespace MOAngles
open Real OMA.S_mo_293159

private lemma mpos {m : ℕ} (i : Fin m) : 0 < (m : ℝ) := by
  exact_mod_cast (Nat.zero_lt_of_lt i.isLt)

private lemma angle_bounds {m : ℕ} (i : Fin m) :
    0 < angle m i ∧ angle m i < π / 2 := by
  have hm := mpos i
  have hi : (i.val : ℝ) + 1 ≤ m := by exact_mod_cast i.isLt
  constructor
  · unfold angle
    positivity
  · unfold angle
    apply (div_lt_iff₀ (by positivity)).2
    nlinarith [mul_nonneg Real.pi_pos.le (sub_nonneg.mpr hi), Real.pi_pos]

private lemma angle_incr {m : ℕ} {i j : Fin m} (h : i < j) : angle m i < angle m j := by
  have hm := mpos i
  have hij : (i.val : ℝ) < j.val := by exact_mod_cast h
  unfold angle
  exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_left (by linarith) Real.pi_pos) (by positivity)

private lemma cosP {m : ℕ} (i : Fin m) : 0 < cos (angle m i) :=
  cos_pos_of_mem_Ioo ⟨by linarith [(angle_bounds i).1,Real.pi_pos], (angle_bounds i).2⟩

private lemma tanP {m : ℕ} (i : Fin m) : 0 < tan (angle m i) :=
  tan_pos_of_pos_of_lt_pi_div_two (angle_bounds i).1 (angle_bounds i).2

private lemma sinA (a b : ℝ) (ha : cos a ≠ 0) (hb : cos b ≠ 0) :
    sin (a+b) = (tan a+tan b)*(cos a*cos b) := by
  rw [sin_add, tan_eq_sin_div_cos, tan_eq_sin_div_cos]
  field_simp [ha,hb]

private lemma sinD (a b : ℝ) (ha : cos a ≠ 0) (hb : cos b ≠ 0) :
    sin (b-a) = (tan b-tan a)*(cos a*cos b) := by
  rw [sin_sub, tan_eq_sin_div_cos, tan_eq_sin_div_cos]
  field_simp [ha,hb]

theorem minor {m : ℕ} (s : Finset (Fin m))
    (hc : ∀ (x : s → ℝ), (∀ i, 0 < x i) →
      (Matrix.of fun i j => 1/(x i+x j)).det =
        (∏ i, 1/(2*x i)) *
          ∏ i, ∏ j, if i<j then ((x j-x i)/(x i+x j))^2 else 1) :
    ((G m).submatrix (fun i : s => i.val) (fun i : s => i.val)).det = weight s := by
  classical
  let a (i : s) := angle m i.val
  let d (i : s) := 1/cos (a i)
  let x (i : s) := tan (a i)
  let C : Matrix s s ℝ := Matrix.of fun i j => 1/(x i+x j)
  have aux (i j : s) : sin (a i+a j) = (x i+x j)*(cos (a i)*cos (a j)) :=
    sinA _ _ (cosP _).ne' (cosP _).ne'
  have hM : (G m).submatrix (fun i : s => i.val) (fun i : s => i.val) =
      Matrix.of (fun i j => d i * (Matrix.of fun u v => d v * C u v) i j) := by
    ext i j
    change 1/sin (a i+a j) = (1/cos (a i))*((1/cos (a j))*(1/(x i+x j)))
    rw [aux]
    simp only [one_div, mul_inv_rev]
    ring
  have diag (i : s) : 1/sin (2*a i) = d i*d i*(1/(2*x i)) := by
    rw [two_mul,aux,← two_mul]
    simp only [d, one_div, mul_inv_rev]
  have pair (i j : s) :
      sin (a j-a i)/sin (a i+a j) = (x j-x i)/(x i+x j) := by
    rw [sinD _ _ (cosP _).ne' (cosP _).ne', aux]
    exact mul_div_mul_right _ _ (mul_ne_zero (cosP _).ne' (cosP _).ne')
  have hC := hc x (fun i => tanP i.val)
  change C.det = _ at hC
  rw [hM, Matrix.det_mul_column, Matrix.det_mul_row, hC]
  change _ = (∏ i : s, 1/sin (2*a i)) *
    ∏ i : s, ∏ j : s, if i<j then (sin (a j-a i)/sin (a i+a j))^2 else 1
  simp only [diag,pair,Finset.prod_mul_distrib]
  ring

theorem weight_pos {m : ℕ} (s : Finset (Fin m)) : 0 < weight s := by
  classical
  apply mul_pos
  · apply Finset.prod_pos
    intro i _
    exact one_div_pos.mpr (sin_pos_of_pos_of_lt_pi (by linarith [(angle_bounds i.val).1])
      (by linarith [(angle_bounds i.val).2]))
  · apply Finset.prod_pos
    intro i _
    apply Finset.prod_pos
    intro j _
    split_ifs with h
    · apply pow_pos
      apply div_pos
      · apply sin_pos_of_pos_of_lt_pi
        · exact sub_pos.mpr (angle_incr h)
        · linarith [(angle_bounds j.val).2, (angle_bounds i.val).1, Real.pi_pos]
      · exact sin_pos_of_pos_of_lt_pi (add_pos (angle_bounds i.val).1 (angle_bounds j.val).1)
          (by linarith [(angle_bounds i.val).2, (angle_bounds j.val).2])
    · exact zero_lt_one

theorem hermitian (m : ℕ) : (G m).IsHermitian := by
  ext i j
  simp [G, Matrix.conjTranspose_apply, add_comm]

end MOAngles

open Finset Matrix Polynomial
open scoped Polynomial

namespace MO293159

private lemma signedMinors {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ) (k : ℕ) :
    A.charpolyRev.coeff k = (-1:ℝ)^k *
      ∑ s ∈ univ.powersetCard k, (A.submatrix (Subtype.val : s → Fin m) Subtype.val).det := by
  classical
  have h : A.charpolyRev = det (1 + (X : ℝ[X]) • (-A).map C) := by
    simp only [charpolyRev, sub_eq_add_neg]
    congr 2
    rw [Matrix.map_neg C (map_neg C) A, smul_neg]
  rw [h, coeff_det_one_add_X_smul_eq_sum_minors]
  simp only [submatrix_neg, Pi.neg_apply, det_neg, Fintype.card_coe, mul_sum]
  exact sum_congr rfl fun s hs => by rw [(mem_powersetCard.mp hs).2]

private lemma revDiagonal {m : ℕ} (v : Fin m → ℝ) :
    (diagonal v).charpolyRev = ∏ i, (1 - X * C (v i)) := by
  unfold charpolyRev
  have h : (1 : Matrix (Fin m) (Fin m) ℝ[X]) - (X : ℝ[X]) • (diagonal v).map C =
      diagonal (fun i => 1 - X * C (v i)) := by
    ext i j
    by_cases h : i = j
    · subst j; simp [Matrix.smul_apply, smul_eq_mul]
    · simp [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, h]
  rw [h, det_diagonal]

private lemma eigenTrace {m : ℕ} {A : Matrix (Fin m) (Fin m) ℝ}
    (hA : A.IsHermitian) (k : ℕ) :
    (A^k).trace = ∑ i, (hA.eigenvalues i)^k := by
  conv_lhs => rw [hA.spectral_theorem, ← map_pow, Unitary.conjStarAlgAut_apply,
    trace_mul_cycle, Unitary.coe_star_mul_self, one_mul, diagonal_pow, trace_diagonal]
  rfl

private noncomputable def factor (u : ℝ) : PowerSeries ℝ := 1 - PowerSeries.X * PowerSeries.C u
private def geometric (u : ℝ) : PowerSeries ℝ := PowerSeries.mk (fun n => u^(n+1))

private lemma mulGeometric (u : ℝ) : factor u * geometric u = PowerSeries.C u := by
  have h : factor u * geometric u = geometric u - (PowerSeries.C u * geometric u) * PowerSeries.X^1 := by
    unfold factor; ring
  rw [h]
  ext n
  cases n with
  | zero => simp [geometric, PowerSeries.coeff_C]
  | succ n =>
    simp [geometric,
      pow_succ, mul_comm]

private lemma derivFactors {ι : Type*} (s : Finset ι) (v : ι → ℝ) :
    PowerSeries.derivative ℝ (∏ i ∈ s, factor (v i)) =
      -(∏ i ∈ s, factor (v i)) * ∑ i ∈ s, geometric (v i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [prod_insert hi, sum_insert hi, Derivation.leibniz, ih]
    have h : PowerSeries.derivative ℝ (factor (v i)) = -PowerSeries.C (v i) := by
      simp [factor, Derivation.leibniz, smul_eq_mul]
    rw [h, ← mulGeometric (v i)]
    simp only [smul_eq_mul]
    ring

/-- The determinant coefficients obtained from the prescribed principal minors. -/
noncomputable def minorSeries {m : ℕ} (cost : Finset (Fin m) → ℝ) : PowerSeries ℝ :=
  PowerSeries.mk (fun j => (-1:ℝ)^j * ∑ s ∈ univ.powersetCard j, cost s)

/-- The negative logarithmic derivative yields each positive power trace directly. -/
theorem traceClosed {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ) (hA : A.IsHermitian)
    (cost : Finset (Fin m) → ℝ)
    (hminor : ∀ s : Finset (Fin m),
      (A.submatrix (Subtype.val : s → Fin m) Subtype.val).det = cost s) (k : ℕ) :
    (A^(k+1)).trace = -PowerSeries.coeff k
      (PowerSeries.derivative ℝ (minorSeries cost) * (minorSeries cost)⁻¹) := by
  classical
  have hc : A.charpoly = (diagonal hA.eigenvalues).charpoly := by
    rw [hA.charpoly_eq, charpoly_diagonal]
    rfl
  have hr : A.charpolyRev = (diagonal hA.eigenvalues).charpolyRev := by
    rw [← reverse_charpoly, ← reverse_charpoly, hc]
  have hq : minorSeries cost = (A.charpolyRev : PowerSeries ℝ) := by
    ext j
    simp only [minorSeries, PowerSeries.coeff_mk, Polynomial.coeff_coe, signedMinors, hminor]
  have hf : minorSeries cost = ∏ i, factor (hA.eigenvalues i) := by
    rw [hq, hr, revDiagonal]
    change Polynomial.coeToPowerSeries.ringHom (∏ i, (1-(X:ℝ[X])*C (hA.eigenvalues i))) = _
    simp [map_prod, factor]
    exact prod_congr rfl fun i _ => by rw [mul_comm (PowerSeries.C _)]
  have hu : PowerSeries.constantCoeff (minorSeries cost) ≠ 0 := by
    rw [hf]; simp [factor]
  have hd : PowerSeries.derivative ℝ (minorSeries cost) =
      -(minorSeries cost) * ∑ i, geometric (hA.eigenvalues i) := by
    rw [hf, derivFactors]
  rw [hd, show -(minorSeries cost) * (∑ i, geometric (hA.eigenvalues i)) * (minorSeries cost)⁻¹ =
      -((∑ i, geometric (hA.eigenvalues i)) * ((minorSeries cost) * (minorSeries cost)⁻¹)) by ring,
    PowerSeries.mul_inv_cancel _ hu, mul_one, map_neg, neg_neg, map_sum, eigenTrace hA]
  simp [geometric]

theorem traceNewton_zero {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ) :
    (A^0).trace = m := by simp

end MO293159

namespace MO293159

open Matrix Polynomial
open scoped Matrix.Norms.L2Operator

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℝ}

/-- The principal matrix logarithm of a positive definite matrix has trace equal to its log determinant. -/
theorem trace_log (hA : A.PosDef) : (CFC.log A).trace = Real.log A.det := by
  rw [CFC.log, hA.isHermitian.cfc_eq, Matrix.IsHermitian.cfc,
      Unitary.conjStarAlgAut_apply, Matrix.trace_mul_cycle]
  rw [hA.isHermitian.det_eq_prod_eigenvalues]
  simp [Real.log_prod (fun i _ ↦ (hA.eigenvalues_pos i).ne')]

/-- Positivity of every principal minor implies positive definiteness for a real symmetric matrix. -/
theorem posDef_of_principal_minors (h : A.IsHermitian)
    (hm : ∀ s : Finset ι, 0 < (A.submatrix (Subtype.val : s → ι) Subtype.val).det) :
    A.PosDef := by
  have coeff_pos (k : ℕ) (hk : k ≤ Fintype.card ι) : 0 < (-A).charpoly.coeff k := by
    let m := Fintype.card ι - k
    have hmle : m ≤ Fintype.card ι := Nat.sub_le _ _
    have hrev : (-A).charpoly.reverse.coeff m = (-A).charpoly.coeff k := by
      simp [Polynomial.coeff_reverse,Matrix.charpoly_natDegree_eq_dim,hmle,m,show Fintype.card ι - (Fintype.card ι - k) = k by omega]
    rw [← hrev,Matrix.reverse_charpoly,Matrix.charpolyRev]
    rw [Matrix.map_neg _ (map_neg _) A, smul_neg, sub_neg_eq_add,
      Matrix.coeff_det_one_add_X_smul_eq_sum_minors]
    exact Finset.sum_pos (fun s _ ↦ hm s) (Finset.powersetCard_nonempty.mpr (by simpa using hmle))
  apply h.posDef_iff_eigenvalues_pos.mpr
  intro i
  by_contra! hi
  have hroot : (-A).charpoly.eval (-h.eigenvalues i) = 0 := by
    apply (Matrix.mem_spectrum_iff_isRoot_charpoly (A := -A)).mp
    rw [← spectrum.neg_eq, Set.mem_neg, neg_neg]
    simpa using h.eigenvalues_mem_spectrum_real i
  have hpos : 0 < (-A).charpoly.eval (-h.eigenvalues i) := by
    rw [Polynomial.eval_eq_sum_range, Matrix.charpoly_natDegree_eq_dim]
    apply Finset.sum_pos'
    · intro k hk
      exact mul_nonneg (coeff_pos k (by have := Finset.mem_range.mp hk; omega)).le
        (pow_nonneg (neg_nonneg.mpr hi) _)
    · exact ⟨0, by simp, by simpa using coeff_pos 0 (Nat.zero_le _)⟩
  exact hpos.ne' hroot

end MO293159

open OMA.S_mo_293159
open scoped Matrix.Norms.L2Operator

theorem OMA.solution : type_of% @OMA.S_mo_293159.main := by
  intro m _
  classical
  have hminor (s : Finset (Fin m)) :
      ((G m).submatrix (Subtype.val : s → Fin m) Subtype.val).det = weight s :=
    MOAngles.minor s MOCauchy.det_symmetric
  have hpos : (G m).PosDef := MO293159.posDef_of_principal_minors (MOAngles.hermitian m)
    (fun s => (hminor s).symm ▸ MOAngles.weight_pos s)
  refine ⟨hpos, MO293159.traceNewton_zero _, ?_, ?_⟩
  · exact MO293159.traceClosed (G m) (MOAngles.hermitian m) weight hminor
  · let e : (Finset.univ : Finset (Fin m)) ≃ Fin m :=
      { toFun := Subtype.val
        invFun := fun i => ⟨i, Finset.mem_univ i⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    have hall := (Matrix.det_submatrix_equiv_self e (G m)).symm.trans (hminor Finset.univ)
    rw [MO293159.trace_log hpos, hall]
