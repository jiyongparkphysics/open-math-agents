import OMAStatements.S_oeis_a122920

/-!
# A122920: recurrence for the diagonal sums of A122919

For the inverse Riordan array let F = C - 1, with C the Catalan series.
Its column k has series (1 + F + F²) F^k. Summing diagonally gives the
series A. We prove that its coefficients agree with the square-root formula
in the proposed statement and that 2 a(n+1) + a(n) equals
Catalan(n+3) - Catalan(n+2). The Catalan ratio then gives Mathar's recurrence.

Sources: https://oeis.org/A122919 and https://oeis.org/A122920
Statement: lefttosolve2/open-math-agents#17960.
-/

namespace A122920Work

noncomputable section

open PowerSeries Finset

def diag (g f : PowerSeries ℚ) (n : ℕ) : ℚ :=
  ∑ k ∈ range (n + 1), coeff (n - k) (g * f ^ k)

def series (g f : PowerSeries ℚ) : PowerSeries ℚ := mk (diag g f)

private theorem coeff_geometric_term (g f : PowerSeries ℚ) (n k : ℕ) :
    coeff n (g * (X * f) ^ k) = if k ≤ n then coeff (n - k) (g * f ^ k) else 0 := by
  rw [mul_pow, show g * (X ^ k * f ^ k) = (g * f ^ k) * X ^ k by ring,
    coeff_mul_X_pow']

private theorem coeff_truncated (g f : PowerSeries ℚ) {n N : ℕ} (hn : n < N) :
    coeff n (g * ∑ k ∈ range N, (X * f) ^ k) = coeff n (series g f) := by
  rw [Finset.mul_sum, map_sum, series, coeff_mk, diag]
  simp_rw [coeff_geometric_term]
  classical
  calc
    _ = ∑ k ∈ range (n + 1), (if k ≤ n then coeff (n - k) (g * f ^ k) else 0) := by
      symm
      apply sum_subset (range_mono hn)
      intro k hk h
      simp only [mem_range] at h
      simp [show ¬ k ≤ n by omega]
    _ = _ := by
      apply sum_congr rfl
      intro k hk
      rw [if_pos (by simpa using hk)]

lemma diag_identity (g f : PowerSeries ℚ) : (1 - X * f) * series g f = g := by
  ext n
  let z : PowerSeries ℚ := X * f
  let t := g * ∑ k ∈ range (n + 1), z ^ k
  have h : coeff n ((1-z) * series g f) = coeff n ((1-z) * t) := by
    rw [coeff_mul, coeff_mul]
    apply sum_congr rfl
    intro p hp
    have hp' : p.1 + p.2 = n := by simpa using hp
    rw [show coeff p.2 t = coeff p.2 (series g f) from
      coeff_truncated g f (by omega : p.2 < n + 1)]
  have ht : (1-z) * t = g - g * z^(n+1) := by
    dsimp only [t]
    rw [mul_left_comm, mul_neg_geom_sum, mul_sub, mul_one]
  change coeff n ((1-z) * series g f) = coeff n g
  rw [h, ht, map_sub, coeff_geometric_term]
  simp

end

end A122920Work

namespace A122920Work

def C : PowerSeries ℚ := PowerSeries.mk fun n => (catalan n : ℚ)

noncomputable def F : PowerSeries ℚ := C - 1

lemma cat_series : F = PowerSeries.X * (1 + F) ^ 2 := by
  have hc : 1 + F = C := by unfold F; ring
  rw [hc]
  ext n
  cases n with
  | zero => simp [C, F, PowerSeries.coeff_zero_eq_constantCoeff]
  | succ n =>
    rw [F, map_sub, PowerSeries.coeff_one, if_neg (Nat.succ_ne_zero n), sub_zero]
    rw [← pow_one (PowerSeries.X : PowerSeries ℚ), PowerSeries.coeff_X_pow_mul,
      sq, PowerSeries.coeff_mul]
    simp only [C, PowerSeries.coeff_mk, catalan_succ' n, Nat.cast_sum, Nat.cast_mul]

lemma gf_identity (A : PowerSeries ℚ)
    (h : (1 - PowerSeries.X * F) * A = 1 + F + F ^ 2) :
    PowerSeries.X ^ 2 * (2 + PowerSeries.X) * A =
      (1 - PowerSeries.X) * C - 1 + PowerSeries.X ^ 2 := by
  have hne : (1 - PowerSeries.X * F : PowerSeries ℚ) ≠ 0 := by
    intro he
    have hz := congrArg (PowerSeries.constantCoeff (R := ℚ)) he
    simp at hz
  apply mul_left_cancel₀ hne
  rw [show (1 - PowerSeries.X * F) * (PowerSeries.X ^ 2 * (2 + PowerSeries.X) * A) =
      PowerSeries.X ^ 2 * (2 + PowerSeries.X) * ((1 - PowerSeries.X * F) * A) by ring, h]
  rw [show C = 1 + F by unfold F; ring]
  linear_combination -(1 + PowerSeries.X + PowerSeries.X ^ 2) * cat_series

end A122920Work

namespace A122920Work

open PowerSeries

lemma compare_coefficients (A c : PowerSeries ℚ)
    (h : X ^ 2 * (2 + X) * A = (1 - X) * c - 1 + X ^ 2) (n : ℕ) :
    2 * coeff (n+1) A + coeff n A = coeff (n+3) c - coeff (n+2) c := by
  have left : X ^ 2 * (2 + X) * A = X ^ 2 * (A + A + X * A) := by ring
  rw [left, sub_mul, one_mul] at h
  have e := congrArg (coeff (n+3)) h
  have hne : n + 3 ≠ 2 := by omega
  rw [coeff_X_pow_mul _ 2 (n+1), map_add, map_add, coeff_succ_X_mul n,
      map_add, map_sub, map_sub, coeff_succ_X_mul (n+2), coeff_one, coeff_X_pow] at e
  simpa [hne, two_mul] using e

end A122920Work

namespace A122920Work

private lemma catalan_ratio (n : ℕ) :
    ((n : ℚ) + 2) * (catalan (n+1) : ℚ) = 2 * (2 * n + 1) * (catalan n : ℚ) := by
  have h0 : ((n : ℚ) + 1) * (catalan n : ℚ) = n.centralBinom := by
    exact_mod_cast succ_mul_catalan_eq_centralBinom n
  have h1 : ((n : ℚ) + 2) * (catalan (n+1) : ℚ) = (n+1).centralBinom := by
    exact_mod_cast succ_mul_catalan_eq_centralBinom (n+1)
  have h2 : ((n : ℚ) + 1) * ((n+1).centralBinom : ℚ) =
      2 * (2 * n + 1) * (n.centralBinom : ℚ) := by
    exact_mod_cast Nat.succ_mul_centralBinom_succ n
  apply mul_left_cancel₀ (show (n : ℚ) + 1 ≠ 0 by positivity)
  linear_combination ((n : ℚ) + 1) * h1 + h2 - (2 * (2 * (n : ℚ) + 1)) * h0

lemma recurrence_of_catalan (a : ℕ → ℚ)
    (hb : ∀ n : ℕ, 2*a (n+1) + a n = (catalan (n+3):ℚ) - (catalan (n+2):ℚ))
    (n : ℕ) :
    2*((n:ℚ)+2)*((n:ℚ)+5)*a (n+2) -
      (7*((n:ℚ)+2)^2 + 9*((n:ℚ)+2)+4)*a (n+1) -
      2*((n:ℚ)+3)*(2*((n:ℚ)+2)+1)*a n = 0 := by
  have h0 := catalan_ratio (n+2)
  have h1 := catalan_ratio (n+3)
  push_cast at h0 h1
  linear_combination ((n:ℚ)+2)*((n:ℚ)+5) * hb (n+1) -
    2*((n:ℚ)+3)*(2*((n:ℚ)+2)+1) * hb n +
    ((n:ℚ)+2) * h1 - ((n:ℚ)+3) * h0

end A122920Work

namespace A122920Work

open PowerSeries OMA.S_oeis_a122920

lemma sqrt_catalan (c : PowerSeries ℚ) (hc : c = 1 + X * c^2) :
    S = 1 - 2 * X * c := by
  let B := PowerSeries.binomialSeries ℚ (1/2 : ℚ)
  have hB : B * B = 1 + X := by
    rw [show B * B = PowerSeries.binomialSeries ℚ ((1/2 : ℚ) + 1/2) from
      (binomialSeries_add _ _).symm]
    rw [show (1/2 : ℚ) + 1/2 = ((1 : ℕ) : ℚ) by norm_num, binomialSeries_nat, pow_one]
  have hzero : PowerSeries.constantCoeff (R-1) = 0 := by simp [R]
  have hs : HasSubst (R-1) := HasSubst.of_constantCoeff_zero' hzero
  let φ : PowerSeries ℚ →ₐ[ℚ] PowerSeries ℚ := substAlgHom hs
  have hX : φ X = R-1 := substAlgHom_X hs
  have hS : φ B = S := congrFun (coe_substAlgHom (R := ℚ) hs) B
  have hSsq : S*S = R := by
    have h := congrArg φ hB
    simpa only [map_mul, map_add, map_one, hS, hX, add_sub_cancel] using h
  have hconst : PowerSeries.constantCoeff S = 1 := by
    have hz : PowerSeries.constantCoeff (φ (B-1)) = 0 := by
      rw [show φ (B-1) = (B-1).subst (R-1) from congrFun (coe_substAlgHom (R := ℚ) hs) (B-1)]
      exact constantCoeff_subst_eq_zero hzero (B-1) (by simp [B])
    simpa only [map_sub, map_one, hS, sub_eq_zero] using hz
  have hcsq : (1 - 2*X*c)^2 = R := by
    unfold R
    linear_combination -(4*X)*hc
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp ((pow_two S ▸ hSsq).trans hcsq.symm) with h | h
  · exact h
  · have hbad := congrArg PowerSeries.constantCoeff h
    norm_num [hconst] at hbad

end A122920Work

namespace A122920Work

open PowerSeries

/-- The columns of the inverse Riordan array A122919 are (1+F+F²) F^k,
where F = X(1+F)². Shifting column k by k gives the diagonal sums. -/
noncomputable def diagonals : PowerSeries ℚ := series (1 + F + F ^ 2) F

lemma diagonal_certificate : X ^ 2 * (2 + X) * diagonals =
    (1-X) * C - 1 + X ^ 2 :=
  gf_identity diagonals (diag_identity _ _)

/-- The square-root definition in the proposed statement gives exactly the original diagonal sums. -/
lemma statement_eq_diagonals (n : ℕ) : OMA.S_oeis_a122920.a n = coeff n diagonals := by
  have hc : C = 1 + X * C ^ 2 := by
    have eqn := cat_series
    rw [show 1 + F = C by unfold F; ring, F] at eqn
    linear_combination eqn
  have hs := sqrt_catalan C hc
  have he : 1 - 3*X + 2*X^3 + (-1+X)*OMA.S_oeis_a122920.S =
      X^3 * diagonals * (4+2*X) := by
    rw [hs]
    linear_combination -(2*X) * diagonal_certificate
  have hu : constantCoeff (4 + 2*X : PowerSeries ℚ) ≠ 0 := by
    simp only [map_add, map_mul, map_ofNat, constantCoeff_X]
    norm_num
  unfold OMA.S_oeis_a122920.a
  rw [he, mul_assoc, PowerSeries.mul_inv_cancel _ hu, mul_one, coeff_X_pow_mul _ 3 n]

lemma coefficient_relation (n : ℕ) :
    2 * OMA.S_oeis_a122920.a (n+1) + OMA.S_oeis_a122920.a n =
      (catalan (n+3) : ℚ) - (catalan (n+2) : ℚ) := by
  simpa only [statement_eq_diagonals, C, coeff_mk] using
    compare_coefficients diagonals C diagonal_certificate n

end A122920Work

theorem OMA.solution : type_of% @OMA.S_oeis_a122920.main := by
  intro n hn
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n-2, by omega⟩
  have h := A122920Work.recurrence_of_catalan OMA.S_oeis_a122920.a
    A122920Work.coefficient_relation k
  rw [show k + 2 - 1 = k + 1 by omega, Nat.add_sub_cancel]
  push_cast
  linear_combination h
