import OMAReductions.R_oeis_a184423_R1

/-!
# One coefficient formula for all exponential iterates of A184423

If U is the exponential series of the initial sequence, the i-th transform
has k-th term [x^k] U^(i*k) / i for positive i and k. For the induction step
we invert the formal coordinate x / U(x)^i. Two applications of coefficient
extraction identify the next logarithm and its exponential power. Only at the
last step do we specialize the argument to the factorial-ratio sequence.
-/

/-!
The residue argument up to lagrange_diagonal adapts CubeJerry's proof for
OEIS A219197 to rational coefficients. Source:
https://github.com/lefttosolve2/open-math-agents/pull/33262
-/
open PowerSeries
open scoped PowerSeries
namespace A184423Lagrange

abbrev PS := PowerSeries ℚ

lemma inverse_power_derivative (h : PSˣ) (m : ℕ) :
    derivative ℚ ((↑h⁻¹ : PS) ^ (m + 1)) =
      -((m + 1 : ℕ) : PS) * (↑h⁻¹ : PS) ^ (m + 2) * derivative ℚ (↑h : PS) := by
  rw [derivative_pow, derivative_inv]
  simp only [Nat.add_sub_cancel]
  push_cast
  ring

lemma unit_residue_zero (h : PSˣ) (m : ℕ) :
    coeff (m + 1) ((↑h⁻¹ : PS) ^ (m + 1)) +
      coeff m ((↑h⁻¹ : PS) ^ (m + 2) * derivative ℚ (↑h : PS)) = 0 := by
  have hd := congrArg (coeff m) (inverse_power_derivative h m)
  rw [coeff_derivative] at hd
  have hc : coeff m
      (-((m + 1 : ℕ) : PS) * (↑h⁻¹ : PS) ^ (m + 2) * derivative ℚ (↑h : PS)) =
      -((m + 1 : ℕ) : ℚ) *
        coeff m ((↑h⁻¹ : PS) ^ (m + 2) * derivative ℚ (↑h : PS)) := by
    rw [mul_assoc, ← map_natCast (C (R := ℚ)), ← map_neg, coeff_C_mul]
  rw [hc] at hd
  have hn : ((m + 1 : ℕ) : ℚ) ≠ 0 := by positivity
  apply (mul_eq_zero.mp (show ((m + 1 : ℕ) : ℚ) *
      (coeff (m + 1) ((↑h⁻¹ : PS) ^ (m + 1)) +
        coeff m ((↑h⁻¹ : PS) ^ (m + 2) * derivative ℚ (↑h : PS))) = 0 by
    push_cast at hd ⊢
    linear_combination hd)).resolve_left hn

lemma unit_kernel (h : PSˣ) (m : ℕ) :
    coeff m (((↑h : PS) + X * derivative ℚ (↑h : PS)) * (↑h⁻¹ : PS) ^ (m + 1)) =
      if m = 0 then 1 else 0 := by
  have heq : ((↑h : PS) + X * derivative ℚ (↑h : PS)) * (↑h⁻¹ : PS) ^ (m + 1) =
      (↑h⁻¹ : PS) ^ m +
        X * ((↑h⁻¹ : PS) ^ (m + 1) * derivative ℚ (↑h : PS)) := by
    rw [add_mul, pow_succ]
    have hinv : (↑h : PS) * (↑h⁻¹ : PS) = 1 := h.val_inv
    calc
      _ = (↑h⁻¹ : PS) ^ m * ((↑h : PS) * (↑h⁻¹ : PS)) +
          X * ((↑h⁻¹ : PS) ^ m * (↑h⁻¹ : PS) * derivative ℚ (↑h : PS)) := by ring
      _ = _ := by rw [hinv]; ring
  rw [heq]
  cases m with
  | zero => simp
  | succ m =>
    rw [map_add]
    rw [mul_comm X, coeff_succ_mul_X]
    simpa only [Nat.succ_eq_add_one, Nat.add_assoc, Nat.reduceAdd,
      Nat.add_eq_zero_iff, one_ne_zero, and_false, if_false] using unit_residue_zero h m

lemma kernel_monomial (h : PSˣ) (n k : ℕ) :
    coeff n ((X * (↑h : PS)) ^ k * derivative ℚ (X * (↑h : PS)) *
      (↑h⁻¹ : PS) ^ (n + 1)) = if n = k then 1 else 0 := by
  have hd : derivative ℚ (X * (↑h : PS)) = (↑h : PS) + X * derivative ℚ (↑h : PS) := by
    simp only [Derivation.leibniz, derivative_X, smul_eq_mul]
    ring
  rw [hd, mul_pow]
  by_cases hkn : k ≤ n
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hkn
    have hp : (↑h : PS)^k * (↑h⁻¹ : PS)^(k + m + 1) = (↑h⁻¹ : PS)^(m+1) := by
      have hinv : (↑h : PS) * (↑h⁻¹ : PS) = 1 := h.val_inv
      rw [Nat.add_assoc, pow_add]
      rw [← mul_assoc, ← mul_pow, hinv, one_pow, one_mul]
    have heq : X^k * (↑h : PS)^k * ((↑h : PS) + X * derivative ℚ (↑h : PS)) *
        (↑h⁻¹ : PS)^(k + m + 1) =
        X^k * (((↑h : PS) + X * derivative ℚ (↑h : PS)) * (↑h⁻¹ : PS)^(m+1)) := by
      calc
        _ = X^k * (((↑h : PS) + X * derivative ℚ (↑h : PS)) *
            ((↑h : PS)^k * (↑h⁻¹ : PS)^(k+m+1))) := by ring
        _ = _ := by rw [hp]
    rw [heq, Nat.add_comm k m, coeff_X_pow_mul, unit_kernel]
    simp only [Nat.add_eq_right]
  · rw [show X^k * (↑h : PS)^k * ((↑h : PS) + X * derivative ℚ (↑h : PS)) *
        (↑h⁻¹ : PS)^(n+1) = X^k *
        ((↑h : PS)^k * ((↑h : PS) + X * derivative ℚ (↑h : PS)) * (↑h⁻¹ : PS)^(n+1)) by ring,
      coeff_X_pow_mul', if_neg hkn, if_neg (by omega)]

lemma coeff_subst_bounded (g H : PS) (n i : ℕ) (hi : i ≤ n) :
    coeff i (g.subst (X * H)) =
      coeff i (∑ k ∈ Finset.range (n+1), C (coeff k g) * (X * H)^k) := by
  have hF : HasSubst (X * H) := PowerSeries.HasSubst.of_constantCoeff_zero
    (show constantCoeff (X * H) = 0 by simp)
  rw [coeff_subst' hF]
  simp only [smul_eq_mul, map_sum, coeff_C_mul]
  apply finsum_eq_sum_of_support_subset
  intro k hk
  change coeff k g * coeff i ((X * H)^k) ≠ 0 at hk
  simp only [Finset.mem_coe, Finset.mem_range]
  by_contra hkn
  have hki : ¬ k ≤ i := by omega
  simp [mul_pow, coeff_X_pow_mul', hki] at hk

lemma coeff_mul_congr_bounded (f g K : PS) (n : ℕ)
    (h : ∀ i ≤ n, coeff i f = coeff i g) :
    coeff n (f*K) = coeff n (g*K) := by
  rw [coeff_mul, coeff_mul]
  apply Finset.sum_congr rfl
  rintro ⟨i,j⟩ hij
  rw [h i (by have := Finset.HasAntidiagonal.mem_antidiagonal.mp hij; omega)]

lemma lagrange_coefficient (g : PS) (h : PSˣ) (n : ℕ) :
    coeff n (g.subst (X * (↑h : PS)) * derivative ℚ (X * (↑h : PS)) *
      (↑h⁻¹ : PS)^(n+1)) = coeff n g := by
  let T : PS := ∑ k ∈ Finset.range (n+1), C (coeff k g) * (X * (↑h : PS))^k
  have ht : coeff n (g.subst (X * (↑h : PS)) *
      (derivative ℚ (X * (↑h : PS)) * (↑h⁻¹ : PS)^(n+1))) =
      coeff n (T * (derivative ℚ (X * (↑h : PS)) * (↑h⁻¹ : PS)^(n+1))) := by
    apply coeff_mul_congr_bounded
    intro i hi
    exact coeff_subst_bounded g (↑h : PS) n i hi
  rw [mul_assoc, ht]
  simp only [T, Finset.sum_mul, map_sum, mul_assoc, coeff_C_mul]
  simp_rw [← mul_assoc ((X * (↑h : PS))^_) (derivative ℚ (X * (↑h : PS)))
      ((↑h⁻¹ : PS)^(n+1)), kernel_monomial]
  simp

theorem lagrange_diagonal (P U : PS) (h : PSˣ)
    (hU : constantCoeff U = 0)
    (hUF : U.subst (X * (↑h : PS)) = X) (n : ℕ) :
    coeff n (P.subst U * derivative ℚ U) =
      coeff n (P * (↑h⁻¹ : PS)^(n+1)) := by
  have hUs : HasSubst U := PowerSeries.HasSubst.of_constantCoeff_zero hU
  have hFs : HasSubst (X * (↑h : PS)) := PowerSeries.HasSubst.of_constantCoeff_zero
    (show constantCoeff (X * (↑h : PS)) = 0 by simp)
  have hdiff : (derivative ℚ U).subst (X * (↑h : PS)) *
      derivative ℚ (X * (↑h : PS)) = 1 := by
    rw [← derivative_subst hFs, hUF, derivative_X]
  have hcomp : PowerSeries.subst ((X : PS) * (↑h : PS))
      ((P.subst U : PS) * derivative ℚ U) *
      derivative ℚ (X * (↑h : PS)) = P := by
    rw [subst_mul hFs, subst_comp_subst_apply hUs hFs, hUF, X_subst,
      mul_assoc, hdiff, mul_one]
  have hlag := lagrange_coefficient (P.subst U * derivative ℚ U) h n
  rw [hcomp] at hlag
  exact hlag.symm

end A184423Lagrange

open PowerSeries

namespace A184423Aux

theorem constantCoeff_exp_subst (L : PowerSeries ℚ) (hL0 : constantCoeff L = 0) :
    constantCoeff ((PowerSeries.exp ℚ).subst L) = 1 := by
  rw [← coeff_zero_eq_constantCoeff, coeff_subst' (.of_constantCoeff_zero' hL0),
    finsum_eq_single _ 0]
  · simp
  · intro n hn
    rw [coeff_zero_eq_constantCoeff, map_pow, hL0, zero_pow hn, smul_zero]

theorem constantCoeff_log_mk (f : ℕ → ℚ) :
    constantCoeff (PowerSeries.mk fun k => if k = 0 then 0 else f k / k) = 0 := by
  rw [← coeff_zero_eq_constantCoeff, coeff_mk]
  simp

end A184423Aux

open PowerSeries

namespace A184423Transform

abbrev PS := PowerSeries ℚ

/-- An inverse substitution for the coordinate x / U(x)^i. The coefficient
identity is Lagrange inversion applied to the derivative of any test series. -/
theorem inverse_coordinate (U : PS) (hu : constantCoeff U=1) (i : ℕ) :
    ∃ T : PS, constantCoeff T=0 ∧ ∀ P : PS, ∀ m : ℕ,
    coeff (m+1) (P.subst T) * (m+1:ℚ) =
      coeff m (derivative ℚ P * U^(i*(m+1))) := by
  have hunit : IsUnit U := isUnit_iff_constantCoeff.mpr (hu ▸ isUnit_one)
  obtain ⟨u,hu⟩ := hunit
  let h := (u^i)⁻¹
  let F : PS := X * (h : PS)
  have h0 : constantCoeff F=0 := by simp [F]
  have h1 : IsUnit (coeff 1 F) := by
    change IsUnit (coeff (0+1) (X * (h : PS)))
    rw [coeff_succ_X_mul, coeff_zero_eq_constantCoeff_apply]
    exact isUnit_iff_constantCoeff.mp h.isUnit
  let T := F.substInvOfIsUnit h1
  have ht : constantCoeff T=0 := constantCoeff_substInvOfIsUnit _ _
  have hs : HasSubst T := HasSubst.of_constantCoeff_zero ht
  have hTF : T.subst F = X := subst_substInvOfIsUnit_left F h0 h1
  refine ⟨T,ht,?_⟩
  intro P m
  rw [← coeff_derivative,derivative_subst hs]
  have hh := A184423Lagrange.lagrange_diagonal (derivative ℚ P) T h ht hTF m
  simpa only [h,inv_inv,Units.val_pow_eq_pow_val,hu,← pow_mul] using hh

/-- Logarithmic differentiation of an arbitrary positive power. -/
lemma derivative_power_log (U L : PS) (hU : derivative ℚ U=U*derivative ℚ L) (q : ℕ) :
    derivative ℚ (U^q) = C (q : ℚ)*(derivative ℚ L * U^q) := by
  cases q with
  | zero => simp
  | succ k =>
    rw [derivative_pow,hU]
    simp only [Nat.succ_sub_one, Nat.cast_succ, map_add, map_one, map_natCast, pow_succ]
    ring

lemma diagonal_derivative (U L : PS) (hU : derivative ℚ U=U*derivative ℚ L) (s m : ℕ) :
    coeff (m+1) (U^(s*(m+1))) = (s:ℚ)*coeff m (derivative ℚ L*U^(s*(m+1))) := by
  have h := congrArg (coeff m) (derivative_power_log U L hU (s*(m+1)))
  rw [coeff_derivative,coeff_C_mul] at h
  push_cast at h
  apply mul_right_cancel₀ (show (m+1:ℚ)≠0 by positivity)
  linear_combination h

lemma coefficient_log_composition (U L T : PS) (i m : ℕ) (hi : 0 < i)
    (hU : derivative ℚ U=U*derivative ℚ L)
    (hT : ∀ P : PS, ∀ n : ℕ, coeff (n+1) (P.subst T) * (n+1:ℚ) =
      coeff n (derivative ℚ P * U^(i*(n+1)))) :
    coeff (m+1) (L.subst T) = (coeff (m+1) (U^(i*(m+1))) / i) / (m+1:ℚ) := by
  rw [diagonal_derivative U L hU i m, ← hT L m]
  have hip : (i:ℚ)≠0 := by positivity
  have hmp : (m+1:ℚ)≠0 := by positivity
  field_simp

lemma coefficient_power_composition (U L T : PS) (i m : ℕ)
    (hU : derivative ℚ U=U*derivative ℚ L)
    (hT : ∀ P : PS, ∀ n : ℕ, coeff (n+1) (P.subst T) * (n+1:ℚ) =
      coeff n (derivative ℚ P * U^(i*(n+1)))) :
    coeff (m+1) ((U^(m+1)).subst T) =
      coeff (m+1) (U^((i+1)*(m+1))) / (i+1:ℚ) := by
  have ha := hT (U^(m+1)) m
  rw [derivative_power_log U L hU (m+1),mul_assoc, coeff_C_mul] at ha
  have hex : (derivative ℚ L*U^(m+1))*U^(i*(m+1)) =
      derivative ℚ L*U^((i+1)*(m+1)) := by rw [mul_assoc,← pow_add]; congr 2; ring
  rw [hex] at ha
  push_cast at ha
  have hv : coeff (m+1) ((U^(m+1)).subst T) = coeff m (derivative ℚ L*U^((i+1)*(m+1))) := by
    apply mul_right_cancel₀ (show (m+1:ℚ) ≠ 0 by positivity)
    simpa only [mul_comm] using ha
  rw [hv,diagonal_derivative U L hU (i+1) m, Nat.cast_add, Nat.cast_one]
  have hip : (i+1:ℚ) ≠ 0 := by positivity
  field_simp

end A184423Transform

open PowerSeries
namespace A184423Transform

noncomputable def exponentSeries (f : ℕ → ℚ) : PS :=
  PowerSeries.mk fun k => if k=0 then 0 else f k / k

noncomputable def expSeries (f : ℕ → ℚ) : PS :=
  (PowerSeries.exp ℚ).subst (exponentSeries f)

/-- A single induction step for an arbitrary rational input sequence. -/
theorem next_transform (f g : ℕ → ℚ) (i : ℕ) (hi : 0 < i)
    (h : ∀ k, 0 < k → g k = coeff k ((expSeries f)^(i*k))/i) :
    ∀ k, 0 < k → coeff k ((expSeries g)^k) =
      coeff k ((expSeries f)^((i+1)*k))/(i+1 : ℕ) := by
  let L := exponentSeries f
  let U := expSeries f
  have hL : constantCoeff L=0 := A184423Aux.constantCoeff_log_mk f
  have hsL : HasSubst L := HasSubst.of_constantCoeff_zero hL
  have hU0 : constantCoeff U=1 := A184423Aux.constantCoeff_exp_subst L hL
  have hU : derivative ℚ U = U * derivative ℚ L := by
    change derivative ℚ ((PowerSeries.exp ℚ).subst L) = _
    rw [derivative_subst hsL, derivative_exp]
    rfl
  obtain ⟨T,ht,hT⟩ := inverse_coordinate U hU0 i
  have hsT : HasSubst T := HasSubst.of_constantCoeff_zero ht
  have hlog : exponentSeries g = L.subst T := by
    ext n
    cases n with
    | zero =>
      rw [coeff_zero_eq_constantCoeff_apply,coeff_zero_eq_constantCoeff_apply]
      exact (A184423Aux.constantCoeff_log_mk g).trans
        (constantCoeff_subst_eq_zero ht L hL).symm
    | succ n =>
      change coeff (n+1) (PowerSeries.mk _) = _
      rw [coeff_mk,if_neg (by omega), h (n+1) (by omega)]
      simpa only [Nat.cast_add,Nat.cast_one] using (coefficient_log_composition U L T i n hi hU hT).symm
  have hug : expSeries g = U.subst T := by
    unfold expSeries
    rw [hlog]
    exact (subst_comp_subst_apply hsL hsT (PowerSeries.exp ℚ)).symm
  intro k hk
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  rw [hug,← subst_pow hsT]
  simpa only [Nat.cast_add,Nat.cast_one] using coefficient_power_composition U L T i m hU hT

end A184423Transform

open PowerSeries OMA.S_oeis_a184423 A184423Transform

theorem OMA.solution : OMA.R_oeis_a184423_R1.H1 := by
  change ∀ i k : ℕ, 0 < i → 0 < k → A i k = coeff k ((expSeries a) ^ (i*k)) / i
  intro i
  induction i with
  | zero => exact fun _ hi => (Nat.not_lt_zero _ hi).elim
  | succ i ih =>
    cases i with
    | zero =>
      intro k _ _
      change coeff k ((expSeries a)^k) = coeff k ((expSeries a)^(1*k)) / (1 : ℚ)
      simp
    | succ j =>
      intro k _ hk
      exact next_transform a (A (j+1)) (j+1) (Nat.succ_pos _)
        (fun m hm => ih m (Nat.succ_pos _) hm) k hk
