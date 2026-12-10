import OMAStatements.S_oeis_a373163

open OMA.S_oeis_a373163

private lemma fraction_closed (n : ℕ) (hn : 1 < (n : ℝ)) :
    fraction n = n * (2 * (n : ℝ) + 1) / (2 * ((n : ℝ)^2 + n + 1)) := by
  let θ := 2 * Real.pi / 3
  let z := Complex.exp ((θ : ℂ) * Complex.I) / ((n : ℝ) : ℂ)
  have hz : ‖z‖ = 1 / (n : ℝ) := by simp [z, Complex.norm_exp_ofReal_mul_I]
  have hr : z.re = -(1/2) / (n : ℝ) := by
    simp only [z, Complex.div_ofReal_re, Complex.exp_ofReal_mul_I_re]
    rw [show θ = Real.pi - Real.pi / 3 by dsimp [θ]; ring, Real.cos_pi_sub, Real.cos_pi_div_three]
  have term (k : ℕ) : (z^k).re = Real.cos (2*k*Real.pi/3) / (n : ℝ)^k := by
    have e : (k : ℂ) * ((θ : ℂ) * Complex.I) =
        ((2 * (k : ℝ) * Real.pi / 3 : ℝ) : ℂ) * Complex.I := by
      dsimp [θ]
      push_cast
      ring
    simp only [z, div_pow, ← Complex.ofReal_pow, Complex.div_ofReal_re, ← Complex.exp_nat_mul,
      e, Complex.exp_ofReal_mul_I_re]
  have hs := Complex.hasSum_re (hasSum_geometric_of_norm_lt_one (ξ := z)
    (by rw [hz]; exact (div_lt_one (by positivity)).2 hn))
  unfold fraction
  simp_rw [← term]
  rw [hs.tsum_eq, Complex.inv_re, Complex.sub_re, Complex.normSq_sub, Complex.normSq_eq_norm_sq z]
  simp only [Complex.one_re, Complex.normSq_one, one_mul, Complex.conj_re, hz, hr]
  field_simp
  apply (div_eq_iff (by nlinarith [sq_nonneg (n : ℝ)])).2
  ring

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a373163.main) := by
  intro h
  have hd := h 1 2 (by decide)
  simp only [Function.iterate_one, pow_one, fwdDiff] at hd
  change 0 ≤ -1 * (fraction 3 - fraction 2) at hd
  norm_num [fraction_closed] at hd
