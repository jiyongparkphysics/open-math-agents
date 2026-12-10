import OMAStatements.S_oeis_a362728

/-!
# The third and fourth diagonal increments and the remaining Frobenius estimates

At height three an integral witness measures the diagonal increment directly.
At height four a bound on the fourth Cartier kernel gives the twelfth power.
At the remaining heights, integrality and the raw Gauss congruence bound the
exponential remainder, leaving a quadratic coefficient estimate. The analytic lemmas below follow the original
second-order reduction for A362728. Its exponential framing estimate is
related to L. Felipe Müller, arXiv:2104.10754. For the binomial input see
Straub, arXiv:1401.0854.
-/

namespace OMA.R_oeis_a362728_R1

open PowerSeries Finset OMA.S_oeis_a362728

/-- The third diagonal increment is an integer multiple of the ninth power. -/
def H1 : Prop := ∀ E : PowerSeries ℚ, constantCoeff E=1 →
    X*derivative ℚ E=E*(PowerSeries.mk fun k => if k=0 then 0 else (A108628 (k-1):ℚ)) →
    ∀ p : ℕ, p.Prime → 7≤p → ∀ n : ℕ, 0<n →
    ∃ z : ℤ, diag E (n*p^3)-diag E (n*p^2)=(p:ℚ)^9*z

/-- Transfer the fourth Cartier coefficient estimate to the diagonal. -/
def H2 : Prop := ∀ p : ℕ, ∀ hp : p.Prime, 7≤p →
  let V := PowerSeries.mk fun k => if k=0 then (0:ℚ) else (A108628 (k-1):ℚ)
  let F := PowerSeries.mk fun k => coeff k (V-expand p hp.ne_zero V)/(k:ℚ)
  let S : PowerSeries ℚ → PowerSeries ℚ := fun f => PowerSeries.mk fun k => coeff (p*k) f
  let Q := C ((p:ℚ)^2)⁻¹*S (F*S F) + C (1/(2*(p:ℚ)))*S (S (F^2))
  let T := C ((p:ℚ)^4)⁻¹*S (F*S (S F)) + C (p:ℚ)⁻¹*S Q
  let K := C ((p:ℚ)^6)⁻¹*S (F*S (S (S F))) + C (p:ℚ)⁻¹*S T
  (∀ k, padicNorm p (coeff k K) ≤ (p:ℚ)⁻¹) →
  ∀ E : PowerSeries ℚ, constantCoeff E=1 → X*derivative ℚ E=E*V →
    ∀ n : ℕ, 0<n → ∃ z : ℤ, diag E (n*p^4)-diag E (n*p^3)=(p:ℚ)^12*z

/-- Every coefficient of the fourth Cartier kernel is divisible by p. -/
def H3 : Prop := ∀ p : ℕ, ∀ hp : p.Prime, 7≤p →
  let V := PowerSeries.mk fun k => if k=0 then (0:ℚ) else (A108628 (k-1):ℚ)
  let F := PowerSeries.mk fun k => coeff k (V-expand p hp.ne_zero V)/(k:ℚ)
  let S : PowerSeries ℚ → PowerSeries ℚ := fun f => PowerSeries.mk fun k => coeff (p*k) f
  let Q := C ((p:ℚ)^2)⁻¹*S (F*S F) + C (1/(2*(p:ℚ)))*S (S (F^2))
  let T := C ((p:ℚ)^4)⁻¹*S (F*S (S F)) + C (p:ℚ)⁻¹*S Q
  let K := C ((p:ℚ)^6)⁻¹*S (F*S (S (S F))) + C (p:ℚ)⁻¹*S T
  ∀ k, padicNorm p (coeff k K) ≤ (p:ℚ)⁻¹

/-- Integral coefficients, Gauss divisibility, and the other positive heights. -/
def H4 : Prop := (∀ E : PowerSeries ℚ, constantCoeff E = 1 →
    X * derivative ℚ E = E * (PowerSeries.mk fun k => if k=0 then 0 else (A108628 (k-1):ℚ)) →
    ∃ Z : PowerSeries ℤ, E = PowerSeries.map (Int.castRingHom ℚ) Z) ∧
  (∀ p : ℕ, p.Prime → 7 ≤ p → ∀ k : ℕ, 0 < k → p ∣ k →
    ((p ^ padicValNat p k : ℕ) : ℤ) ∣ (A108628 (k-1) : ℤ) - (A108628 (k/p-1) : ℤ)) ∧
  (let V := PowerSeries.mk fun k => if k=0 then (0:ℚ) else (A108628 (k-1):ℚ)
  ∀ E : PowerSeries ℚ, constantCoeff E=1 → X*derivative ℚ E=E*V →
  ∀ p : ℕ, ∀ hp : p.Prime, 7≤p →
    let F := PowerSeries.mk fun k => coeff k (V-expand p hp.ne_zero V)/(k:ℚ)
    ∀ n r : ℕ, 0<n → 0<r → r≠3 → r≠4 →
      let N := n*p^r
      let U := expand p hp.ne_zero (E^(n*p^(r-1)))
      padicNorm p (coeff N (U*(C (N:ℚ)*F+C ((N:ℚ)^2/2)*F^2))) ≤ (p:ℚ)^(-(3*r:ℕ):ℤ))

namespace Analytic

lemma coeff_mul_bound {p : ℕ} [Fact p.Prime] {A B : PowerSeries ℚ} {s : ℚ}
    (hs : 0 ≤ s) (ha : ∀ k, padicNorm p (coeff k A) ≤ 1)
    (hb : ∀ k, padicNorm p (coeff k B) ≤ s) (k : ℕ) :
    padicNorm p (coeff k (A * B)) ≤ s := by
  rw [coeff_mul]
  apply padicNorm.sum_le' _ (by exact hs)
  intro i _
  rw [padicNorm.mul]
  simpa using mul_le_mul (ha i.1) (hb i.2) (padicNorm.nonneg _) (by norm_num : (0:ℚ) ≤ 1)

lemma coeff_pow_bound {p : ℕ} [Fact p.Prime] {A : PowerSeries ℚ}
    (ha : ∀ k, padicNorm p (coeff k A) ≤ 1) (j k : ℕ) :
    padicNorm p (coeff k (A ^ j)) ≤ 1 := by
  induction j generalizing k with
  | zero => by_cases hk : k = 0 <;> simp [PowerSeries.coeff_one, hk]
  | succ j ih => rw [pow_succ]; exact coeff_mul_bound (by norm_num) ih ha k

lemma scalar_tail_bound {p n r j : ℕ} [hp : Fact p.Prime] (hp7 : 7 ≤ p)
    (hn : 0 < n) (hr : 0 < r) (hj : 3 ≤ j) :
    padicNorm p (((n*p^r : ℕ) : ℚ)^j / j.factorial) ≤ (p : ℚ)^(-(3*r : ℕ) : ℤ) := by
  have hf := sub_one_mul_padicValNat_factorial_lt_of_ne_zero p (show j ≠ 0 by omega)
  have hsmall : padicValNat p j.factorial ≤ j-3 := by
    have hmul := Nat.mul_le_mul_right (padicValNat p j.factorial) (show 6 ≤ p-1 by omega)
    omega
  have hexp : 3*r + padicValNat p j.factorial ≤ j*r := by
    have h := Nat.mul_le_mul_left (j-3) (show 1 ≤ r by omega)
    have hdecomp : j=3+(j-3) := by omega
    calc
      _ ≤ 3*r+(j-3)*r := by omega
      _ = j*r := by rw [← Nat.add_mul, ← hdecomp]
  have hpn : 0 < p := hp.out.pos
  have hfactor : (j.factorial : ℚ) ≠ 0 := by positivity
  have hN : ((n*p^r : ℕ) : ℚ) ≠ 0 := by positivity
  rw [padicNorm.eq_zpow_of_nonzero (div_ne_zero (pow_ne_zero _ hN) hfactor),
    zpow_le_zpow_iff_right₀ (show (1:ℚ) < p by exact_mod_cast hp.out.one_lt),
    neg_le_neg_iff, padicValRat.div (pow_ne_zero _ hN) hfactor, padicValRat.pow, padicValRat.of_nat,
    padicValRat.of_nat, padicValNat.mul hn.ne' (pow_ne_zero _ hpn.ne'),
    padicValNat.pow, padicValNat.self hp.out.one_lt, mul_one]
  have hbig : 3*r+padicValNat p j.factorial ≤ j*(padicValNat p n+r) :=
    hexp.trans (Nat.mul_le_mul_left _ (by omega))
  exact_mod_cast (show (3*r : ℤ) ≤ (j : ℤ)*(padicValNat p n+r) - padicValNat p j.factorial by
    exact le_sub_iff_add_le.mpr (by exact_mod_cast hbig))

lemma subst_bound {p : ℕ} [Fact p.Prime] {A F : PowerSeries ℚ} (hf : HasSubst F) {s : ℚ}
    (hs : 0 ≤ s) (hA : ∀ k, padicNorm p (coeff k A) ≤ s)
    (hF : ∀ k, padicNorm p (coeff k F) ≤ 1) (k : ℕ) :
    padicNorm p (coeff k (A.subst F)) ≤ s := by
  classical
  rw [coeff_subst' hf, finsum_def]
  split_ifs
  · apply padicNorm.sum_le' _ hs
    intro j _
    rw [smul_eq_mul, padicNorm.mul]
    simpa using mul_le_mul (hA j) (coeff_pow_bound hF j k) (padicNorm.nonneg _) hs
  · simpa using hs

lemma tail_series_bound {p n r : ℕ} [hp : Fact p.Prime] (hp7 : 7 ≤ p) (hn : 0 < n)
    (hr : 0 < r) (j : ℕ) :
    let N : ℚ := (n*p^r : ℕ)
    padicNorm p (coeff j (rescale N (exp ℚ) -
      (1 + C N * X + C (N^2/2) * X^2))) ≤ (p : ℚ)^(-(3*r : ℕ) : ℤ) := by
  dsimp only
  rw [map_sub, map_add, map_add, coeff_C_mul, coeff_C_mul, coeff_rescale, coeff_exp]
  simp only [Algebra.algebraMap_self_apply, coeff_one, coeff_X, coeff_X_pow]
  rcases j with _ | j
  · simp [padicNorm.zero]; positivity
  rcases j with _ | j
  · simp [padicNorm.zero]; positivity
  rcases j with _ | j
  · norm_num [Nat.factorial, padicNorm.zero]; first | positivity | (ring_nf; simp; positivity)
  · have h3 : 3 ≤ j+1+1+1 := by omega
    simpa [show j+1+1+1 ≠ 2 by omega, show 2 ≠ j+1+1+1 by omega, div_eq_mul_inv] using
      scalar_tail_bound (p:=p) hp7 hn hr h3

lemma euler_coeff (G : PowerSeries ℚ) (k : ℕ) :
    coeff k (X * derivative ℚ G) = coeff k G * k := by
  cases k with
  | zero => simp [coeff_zero_eq_constantCoeff_apply]
  | succ k => rw [coeff_succ_X_mul, coeff_derivative]; push_cast; ring

lemma expand_euler (G : PowerSeries ℚ) (p : ℕ) (hp : p ≠ 0) :
    X * derivative ℚ (expand p hp G) = C (p : ℚ) * expand p hp (X * derivative ℚ G) := by
  ext k
  rw [euler_coeff, coeff_C_mul]
  by_cases h : p ∣ k
  · obtain ⟨j,rfl⟩ := h
    rw [coeff_expand_mul, coeff_expand_mul, euler_coeff, Nat.cast_mul]; ring
  · rw [coeff_expand_of_not_dvd _ _ _ h, coeff_expand_of_not_dvd _ _ _ h]; ring

lemma euler_pow {A V : PowerSeries ℚ} (h : X * derivative ℚ A = A * V) (j : ℕ) :
    X * derivative ℚ (A^j) = C (j:ℚ) * (A^j * V) := by
  cases j with
  | zero => simp
  | succ j =>
    rw [derivative_pow]
    simp only [Nat.succ_sub_one, Nat.cast_succ, map_add, map_one, map_natCast, pow_succ]
    linear_combination (j+1 : PowerSeries ℚ) * A^j * h

lemma euler_unique {A B V : PowerSeries ℚ} (hA : X * derivative ℚ A = A * V)
    (hB : X * derivative ℚ B = B * V) (a0 : constantCoeff A=1) (b0 : constantCoeff B=1) : A=B := by
  obtain ⟨u,rfl⟩ := (isUnit_iff_constantCoeff.mpr (b0 ▸ isUnit_one) : IsUnit B)
  have hcross : derivative ℚ A * (u : PowerSeries ℚ) = A * derivative ℚ (u : PowerSeries ℚ) := by
    apply mul_left_cancel₀ (X_ne_zero (R:=ℚ))
    linear_combination (u : PowerSeries ℚ)*hA - A*hB
  have hprod : A * (↑u⁻¹ : PowerSeries ℚ) = 1 := by
    apply derivative.ext
    · rw [Derivation.leibniz, derivative_inv, derivative_one]
      simp only [smul_eq_mul]
      have eq := congrArg (fun v : PowerSeries ℚ => v * (↑u⁻¹ : PowerSeries ℚ)^2) hcross
      simp only [pow_two, ← mul_assoc, Units.mul_inv_cancel_right] at eq
      linear_combination eq
    · simp [a0, b0]
  simpa [mul_assoc] using congrArg (fun v : PowerSeries ℚ => v * (u : PowerSeries ℚ)) hprod

lemma factor_powers {p : ℕ} (hp : p ≠ 0) (E V F : PowerSeries ℚ)
    (hE : X*derivative ℚ E=E*V) (e0 : constantCoeff E=1)
    (hF : X*derivative ℚ F=V-expand p hp V) (f0 : constantCoeff F=0) (m : ℕ) :
    E^(p*m) = expand p hp (E^m) * (rescale ((p*m:ℕ):ℚ) (exp ℚ)).subst F := by
  have hf : HasSubst F := HasSubst.of_constantCoeff_zero f0
  let W : PowerSeries ℚ := (exp ℚ).subst F
  have w0 : constantCoeff W = 1 := by
    rw [show W = (exp ℚ).subst F by rfl, ← coeff_zero_eq_constantCoeff, coeff_subst' hf,
      finsum_eq_single _ 0]
    · simp
    · intro j hj; rw [coeff_zero_eq_constantCoeff, map_pow, f0, zero_pow hj, smul_zero]
  have hw : X*derivative ℚ W = W*(V-expand p hp V) := by
    change X*derivative ℚ ((exp ℚ).subst F) = _
    rw [derivative_subst hf, derivative_exp, ← hF]
    ring
  have hd : X*derivative ℚ (expand p hp E)= (expand p hp E)*(C (p:ℚ)*expand p hp V) := by
    rw [expand_euler, hE, map_mul]; ring
  have hw' := euler_pow hw p
  have hbase : E^p = expand p hp E * W^p := by
    apply euler_unique (V:=C (p:ℚ)*V)
    · rw [euler_pow hE]; ring
    · rw [Derivation.leibniz]; simp only [smul_eq_mul]
      linear_combination (W^p)*hd + (expand p hp E)*hw'
    · simp [e0]
    · simp [e0, w0]
  rw [pow_mul, hbase, mul_pow, ← map_pow, ← pow_mul, ← exp_pow_eq_rescale_exp,
    subst_pow hf]

lemma integrated_defect (p : ℕ) (hp : p ≠ 0) (V : PowerSeries ℚ) (v0 : constantCoeff V=0) :
    let F := PowerSeries.mk (fun k => coeff k (V - expand p hp V) / (k:ℚ))
    constantCoeff F=0 ∧ X*derivative ℚ F=V-expand p hp V := by
  dsimp only
  constructor
  · rw [← coeff_zero_eq_constantCoeff_apply, coeff_mk]; norm_num
  · ext k
    rw [euler_coeff, coeff_mk]
    cases k with
    | zero => simp [coeff_zero_eq_constantCoeff_apply, v0]
    | succ j => field_simp

lemma estimate_delta {p n r : ℕ} [pp : Fact p.Prime] (hp7 : 7≤p) (hn : 0<n) (hr : 0<r)
    (E V F : PowerSeries ℚ)
    (hE : X*derivative ℚ E=E*V) (e0 : constantCoeff E=1)
    (hF : X*derivative ℚ F=V-expand p pp.out.ne_zero V) (f0 : constantCoeff F=0)
    (eint : ∀ k, padicNorm p (coeff k E) ≤ 1) (fint : ∀ k, padicNorm p (coeff k F) ≤ 1)
    (hsmall :
      let N := n*p^r
      let U := expand p pp.out.ne_zero (E^(n*p^(r-1)))
      padicNorm p (coeff N (U*(C (N:ℚ)*F+C ((N:ℚ)^2/2)*F^2))) ≤ (p:ℚ)^(-(3*r:ℕ):ℤ)) :
    padicNorm p (coeff (n*p^r) (E^(n*p^r))-coeff (n*p^(r-1)) (E^(n*p^(r-1)))) ≤
      (p:ℚ)^(-(3*r:ℕ):ℤ) := by
  let N := n*p^r
  let m := n*p^(r-1)
  let U := expand p pp.out.ne_zero (E^m)
  let T : PowerSeries ℚ := 1 + C (N:ℚ)*X + C ((N:ℚ)^2/2)*X^2
  let D := (rescale (N:ℚ) (exp ℚ)-T).subst F
  have hnpm : N=p*m := by
    obtain ⟨s,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hr.ne'
    dsimp [N,m]; rw [pow_succ]; ring
  have hsubst : HasSubst F := HasSubst.of_constantCoeff_zero f0
  have hT : T.subst F=1+C (N:ℚ)*F+C ((N:ℚ)^2/2)*F^2 := by
    dsimp only [T]
    rw [subst_add hsubst, subst_add hsubst, subst_mul hsubst, subst_mul hsubst, subst_pow hsubst,
      subst_X hsubst]
    simp [← coe_substAlgHom hsubst]
    exact Or.inl rfl
  have hsplit : E^N - U =
      U*(C (N:ℚ)*F+C ((N:ℚ)^2/2)*F^2) + U*D := by
    have h := factor_powers pp.out.ne_zero E V F hE e0 hF f0 m
    rw [← hnpm] at h
    change E^N = U*_ at h
    rw [h]
    dsimp only [D]
    rw [subst_sub hsubst, hT]
    ring
  have hconst : coeff N U = coeff m (E^m) := by
    dsimp only [U]; rw [hnpm, coeff_expand_mul]
  change padicNorm p (coeff N (E^N) - coeff m (E^m)) ≤ _
  rw [← hconst, ← map_sub, hsplit, map_add]
  refine padicNorm.nonarchimedean.trans (max_le hsmall ?_)
  have hp0 : (0:ℚ) ≤ (p:ℚ)^(-(3*r:ℕ):ℤ) := by positivity
  apply coeff_mul_bound hp0 _ _ N
  · intro k
    dsimp only [U]; rw [coeff_expand]
    split_ifs
    · exact coeff_pow_bound eint _ _
    · simp
  · exact subst_bound hsubst hp0 (tail_series_bound hp7 hn hr) fint

lemma defect_integral {p : ℕ} (hp : p.Prime) (hp7 : 7 ≤ p) (raw : ∀ p : ℕ, p.Prime → 7 ≤ p → ∀ k : ℕ, 0 < k → p ∣ k →
    ((p ^ padicValNat p k : ℕ) : ℤ) ∣ (A108628 (k-1) : ℤ) - (A108628 (k/p-1) : ℤ)) (k : ℕ) :
    let V := PowerSeries.mk fun j => if j=0 then (0:ℚ) else (A108628 (j-1):ℚ)
    padicNorm p (coeff k (V-expand p hp.ne_zero V)/(k:ℚ)) ≤ 1 := by
  let : Fact p.Prime := ⟨hp⟩
  dsimp only
  by_cases hk : k=0
  · simp [hk]
  have hkq : (k:ℚ)≠0 := by exact_mod_cast hk
  rw [map_sub, coeff_expand, coeff_mk, if_neg hk, padicNorm.div]
  apply (div_le_one (lt_of_le_of_ne (padicNorm.nonneg _) (Ne.symm (padicNorm.nonzero hkq)))).mpr
  by_cases hpk : p ∣ k
  · have hkdiv : k/p ≠ 0 := Nat.ne_of_gt (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hk) hpk) hp.pos)
    rw [if_pos hpk, coeff_mk, if_neg hkdiv, padicNorm.eq_zpow_of_nonzero hkq, padicValRat.of_nat]
    have h := (padicNorm.dvd_iff_norm_le (p:=p)).mp (raw p hp hp7 k (Nat.pos_of_ne_zero hk) hpk)
    simpa using h
  · rw [if_neg hpk, sub_zero, (padicNorm.nat_eq_one_iff k).mpr hpk]
    exact padicNorm.of_nat _

end Analytic

open Analytic

/-- The fourth diagonal increment follows directly from the Cartier transfer and its coefficient estimate. -/
lemma fourth_height (transfer : H2) (kernel : H3) (E : PowerSeries ℚ) (e0 : constantCoeff E=1)
    (hd : X*derivative ℚ E=E*(PowerSeries.mk fun k => if k=0 then (0:ℚ) else (A108628 (k-1):ℚ)))
    (p : ℕ) (hp : p.Prime) (h7 : 7≤p) (n : ℕ) (hn : 0<n) :
    ∃ z : ℤ, diag E (n*p^4)-diag E (n*p^3)=(p:ℚ)^12*z :=
  transfer p hp h7 (kernel p hp h7) E e0 hd n hn

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_oeis_a362728.main := by
  intro h1 h2 h3 h4 E e0 eDiff p hp hp7 n hn r hr
  by_cases ht : r=3
  · subst r; exact h1 E e0 eDiff p hp hp7 n hn
  by_cases hf : r=4
  · subst r; exact fourth_height h2 h3 E e0 eDiff p hp hp7 n hn
  · let : Fact p.Prime := ⟨hp⟩
    let V := PowerSeries.mk fun k => if k=0 then (0:ℚ) else (A108628 (k-1):ℚ)
    let F := PowerSeries.mk fun k => coeff k (V-expand p hp.ne_zero V)/(k:ℚ)
    obtain ⟨Z,hZ⟩ := h4.1 E e0 eDiff
    have hem (j k : ℕ) : coeff k (E^j) = ((coeff k (Z^j) : ℤ) : ℚ) := by
      rw [hZ, ← map_pow, coeff_map]; rfl
    have he (k : ℕ) : padicNorm p (coeff k E) ≤ 1 := by
      have h := hem 1 k
      rw [pow_one, pow_one] at h
      rw [h]; exact padicNorm.of_int _
    have v0 : constantCoeff V=0 := by rw [← coeff_zero_eq_constantCoeff_apply]; simp [V]
    obtain ⟨f0,hF⟩ := integrated_defect p hp.ne_zero V v0
    have bound := estimate_delta hp7 hn hr E V F eDiff e0 hF f0 he
      (fun k => by simpa only [F, coeff_mk] using defect_integral hp hp7 h4.2.1 k)
      (h4.2.2 E e0 eDiff p hp hp7 n r hn hr ht hf)
    rw [hem, hem, ← Int.cast_sub] at bound
    obtain ⟨z,hz⟩ := (padicNorm.dvd_iff_norm_le (p:=p)).mpr bound
    refine ⟨z,?_⟩
    unfold OMA.S_oeis_a362728.diag
    rw [hem, hem, ← Int.cast_sub, hz]
    push_cast
    rfl

end OMA.R_oeis_a362728_R1
