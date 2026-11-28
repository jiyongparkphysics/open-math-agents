import OMAStatements.S_oeis_a292035

/-!
The case t = 7 already follows from Section 3 of Abrate, Barbero, Cerruti and Murru,
Linear divisibility sequences and Salem numbers, arXiv:1709.01995.
Here the two real reciprocal roots give the growing and decaying contributions.
The remaining two roots are handled with a real quadratic invariant.
-/
namespace SalemTrace

open OMA.S_oeis_a292035

noncomputable def s : ℝ := Real.sqrt 29
noncomputable def u : ℝ := (7+s)/2
noncomputable def v : ℝ := (7-s)/2
noncomputable def rho : ℝ := u-alpha

lemma s_sq : s^2 = 29 := Real.sq_sqrt (by norm_num)
lemma s_range : 5 < s ∧ s < 6 := by
  have hn : 0 ≤ s := Real.sqrt_nonneg _
  constructor <;> nlinarith only [s_sq, hn]
lemma u_root : u^2-7*u+5 = 0 := by unfold u; linear_combination s_sq/4
lemma v_root : v^2-7*v+5 = 0 := by unfold v; linear_combination s_sq/4
lemma v_range : 0 < v ∧ v < 1 := by unfold v; constructor <;> linarith [s_range.1,s_range.2]

lemma alpha_rho : alpha*rho = 1 := by
  have hA : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hB : Real.sqrt (31+7*s) ^ 2 = 31+7*s :=
    Real.sq_sqrt (by linarith [s_range.1])
  have hC : (Real.sqrt 2 * Real.sqrt (31+7*s)) ^ 2 = 2*(31+7*s) := by
    rw [mul_pow, hA, hB]
  change ((7+s+Real.sqrt 2 * Real.sqrt (31+7*s))/4) *
    ((7+s)/2-(7+s+Real.sqrt 2 * Real.sqrt (31+7*s))/4) = 1
  linear_combination (s_sq-hC)/16

lemma alpha_lower : 2 < alpha := by
  change 2 < (7+s+Real.sqrt 2 * Real.sqrt (31+7*s))/4
  linarith [s_range.1, mul_nonneg (Real.sqrt_nonneg 2) (Real.sqrt_nonneg (31+7*s))]

lemma rho_range : 0 ≤ rho ∧ rho ≤ 1/2 := by
  have hA := alpha_lower
  have hr : 0 < rho := pos_of_mul_pos_right (by linarith [alpha_rho] : 0 < alpha*rho) (by linarith)
  constructor
  · exact hr.le
  · nlinarith [alpha_rho, mul_nonneg (sub_nonneg.mpr hA.le) hr.le]

def trace (t : ℝ) : ℕ → ℝ
  | 0 => 2
  | 1 => t
  | n+2 => t * trace t (n+1) - trace t n

lemma trace_split {x y : ℝ} (h : x*y=1) (n : ℕ) :
    trace (x+y) n = x^n + y^n := by
  induction n using Nat.twoStepInduction with
  | zero => norm_num [trace]
  | one => simp [trace]
  | more n h0 h1 =>
    rw [trace, h1, h0]
    simp only [pow_succ]
    linear_combination (x^n+y^n)*h

lemma trace_four (t : ℝ) (h : t^2-7*t+5=0) (n : ℕ) :
    trace t (n+4) = 7*trace t (n+3)-7*trace t (n+2)+7*trace t (n+1)-trace t n := by
  rw [show trace t (n+4) = t * trace t (n+3) - trace t (n+2) by rfl,
    show trace t (n+3) = t * trace t (n+2) - trace t (n+1) by rfl,
    show trace t (n+2) = t * trace t (n+1) - trace t n by rfl]
  linear_combination (t*trace t (n+1)-trace t n)*h

lemma trace_bound (n : ℕ) : -2 ≤ trace v n ∧ trace v n ≤ 2 := by
  have inv (k : ℕ) : (trace v (k+1))^2 - v*trace v k*trace v (k+1) + (trace v k)^2 = 4-v^2 := by
    induction k with
    | zero => simp [trace]; ring
    | succ k ih =>
      rw [show trace v (k+1+1) = v*trace v (k+1)-trace v k by rfl]
      linear_combination ih
  have hp : 0 < 4-v^2 := by nlinarith only [v_range.1,v_range.2, mul_pos v_range.1 (sub_pos.mpr v_range.2)]
  have h : (4-v^2)*((trace v n)^2-4) ≤ 0 := by
    nlinarith only [inv n, sq_nonneg (2*trace v (n+1)-v*trace v n)]
  have h2 : (trace v n)^2 ≤ 4 := by
    by_contra! hc
    exact (not_lt_of_ge h) (mul_pos hp (sub_pos.mpr hc))
  constructor <;> nlinarith only [h2]

def b : ℕ → ℤ
  | 0 => 0
  | 1 => 1
  | 2 => 7
  | 3 => 41
  | n+4 => 7*b (n+3) - 7*b (n+2) + 7*b (n+1) - b n

lemma trace_identity (n : ℕ) : s*(b n : ℝ) = trace u n - trace v n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    match n with
    | 0 => norm_num [b,trace]
    | 1 => simp [b,trace,u,v]; ring
    | 2 => norm_num [b,trace,u,v]; ring
    | 3 =>
      norm_num [b,trace,u,v]
      linear_combination -(s/4)*s_sq
    | k+4 =>
      rw [b,trace_four u u_root, trace_four v v_root]
      push_cast
      linear_combination 7*ih (k+3) (by omega) - 7*ih (k+2) (by omega) +
        7*ih (k+1) (by omega) - ih k (by omega)

theorem round_b (n : ℕ) : a n = b n := by
  have hP : 0 < s := by linarith [s_range.1]
  change round (alpha ^ n / s) = b n
  apply round_eq_iff.mpr
  cases n with
  | zero =>
    simp only [pow_zero,b,Int.cast_zero,zero_sub,zero_add,Set.mem_Ico]
    constructor
    · exact (le_div_iff₀ hP).mpr (by linarith)
    · exact (div_lt_iff₀ hP).mpr (by linarith [s_range.1])
  | succ n =>
    have eqn := trace_identity (n+1)
    have hu : u = alpha+rho := by unfold rho; ring
    rw [hu, trace_split alpha_rho] at eqn
    have hr0 : 0 ≤ rho^(n+1) := pow_nonneg rho_range.1 _
    have hr1 : rho^(n+1) ≤ 1/2 := by
      rw [pow_succ]
      exact (mul_le_of_le_one_left rho_range.1
        (pow_le_one₀ rho_range.1 (by linarith [rho_range.2]))).trans rho_range.2
    constructor
    · apply (le_div_iff₀ hP).mpr
      nlinarith only [eqn,trace_bound (n+1) |>.1,hr1,s_range.1]
    · apply (div_lt_iff₀ hP).mpr
      nlinarith only [eqn,trace_bound (n+1) |>.2,hr0,s_range.1]

end SalemTrace



namespace SalemTrace

open OMA.S_oeis_a292035 PowerSeries

lemma ordinary_coeff (n : ℕ) : coeff n ordinary = b n := by
  rw [ordinary, coeff_mk]
  split_ifs with h
  · subst n; rfl
  · exact round_b _

end SalemTrace

open SalemTrace OMA.S_oeis_a292035 PowerSeries

theorem OMA.solution : type_of% @OMA.S_oeis_a292035.main := by
  constructor
  · calc
      ordinary * (1-7*X+7*X^2-7*X^3+X^4) =
          ordinary - 7 • (ordinary*X^1) + 7 • (ordinary*X^2) -
            7 • (ordinary*X^3) + ordinary*X^4 := by simp only [nsmul_eq_mul]; ring
      _ = (X:PowerSeries ℤ)^1-X^3 := by
        ext n
        simp only [map_add, map_sub, map_nsmul, coeff_mul_X_pow', coeff_X_pow,
          ordinary_coeff]
        simp only [nsmul_eq_mul, Nat.cast_ofNat]
        by_cases h : 4 ≤ n
        · obtain ⟨k,rfl⟩ : ∃ k, n = k+4 := ⟨n-4, by omega⟩
          simp (disch := omega) only [if_pos,if_neg]
          rw [show k+4-1=k+3 by omega,show k+4-2=k+2 by omega,
            show k+4-3=k+1 by omega,show k+4-4=k by omega, b]
          ring
        · interval_cases n <;> norm_num [b]
      _ = X*(1-X)*(1+X) := by ring
  · intro n hn
    obtain ⟨k,rfl⟩ : ∃ k, n = k+4 := ⟨n-4, by omega⟩
    simp only [round_b]
    rw [show k+4-1=k+3 by omega,show k+4-2=k+2 by omega,
      show k+4-3=k+1 by omega,show k+4-4=k by omega, b]


