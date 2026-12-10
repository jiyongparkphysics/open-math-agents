import OMAStatements.S_oeis_a344142

/-!
# Multiplicative degree families of irreducible binary pentanomials

A primitive binary pentanomial of degree `d` yields an irreducible pentanomial in every degree
`d*t` when every prime factor of `t` divides `2^d-1`. The three binary seeds checked below are

* degree 16, with inner exponents 2, 3, 5,
* degree 32, with inner exponents 2, 6, 7,
* degree 64, with inner exponents 1, 3, 4.

Their resulting infinite degree families are pairwise disjoint by the power of 2 dividing the
degree. The prime-degree hypothesis asks for a factor of the Frobenius polynomial with neither
linear root. The composite-degree hypothesis asks for a direct construction only when no
primitive five-term seed in a proper divisor lifts to that degree.
-/

namespace OMA.R_oeis_a344142_R2

open Polynomial
open scoped Polynomial

-- Source: https://github.com/lefttosolve2/open-math-agents/pull/116893 (via LTS Wiki).
-- DevinWatson's elementary polynomials in degrees 4 through 7.
private lemma zmod2_cases (x : ZMod 2) : x = 0 ∨ x = 1 := by
  fin_cases x <;> (first | (left; rfl) | (right; rfl))

private lemma two_eq_zero_zmod2 : (2 : (ZMod 2)[X]) = 0 := by
  have : (2 : ZMod 2) = 0 := by decide
  rw [← Polynomial.C_ofNat, this, Polynomial.C_0]

private lemma three_eq_one_zmod2 : (3 : (ZMod 2)[X]) = 1 := by
  have : (3 : ZMod 2) = 1 := by decide
  rw [← Polynomial.C_ofNat, this, Polynomial.C_1]

private lemma not_dvd_of_eq_mul_add {p q0 u r : (ZMod 2)[X]}
    (hp : p = q0 * u + r) (hr0 : r ≠ 0) (hrd : r.natDegree < q0.natDegree) :
    ¬ q0 ∣ p := by
  rintro ⟨k, hk⟩
  have hdiv : q0 ∣ r := by
    refine ⟨k - u, ?_⟩
    have h1 : q0 * u + r = q0 * k := by rw [← hp, hk]
    calc r = (q0 * u + r) - q0 * u := by ring
      _ = q0 * k - q0 * u := by rw [h1]
      _ = q0 * (k - u) := by ring
  have hle := Polynomial.natDegree_le_of_dvd hdiv hr0
  omega

private lemma exists_irred_factor_of_not_irreducible {p : (ZMod 2)[X]}
    (hp : 4 ≤ p.natDegree) (hn : ¬ Irreducible p) :
    ∃ q : (ZMod 2)[X], Irreducible q ∧ q ∣ p ∧ 1 ≤ q.natDegree ∧ q.natDegree ≤ p.natDegree / 2 := by
  have hp0 : p ≠ 0 := fun h => by rw [h, Polynomial.natDegree_zero] at hp; omega
  have hnu : ¬ IsUnit p := fun hu => by
    have := Polynomial.natDegree_eq_zero_of_isUnit hu; omega
  rw [irreducible_iff] at hn
  push Not at hn
  rcases hn hnu with ⟨u, v, huv, hu, hv⟩
  have hu0 : u ≠ 0 := fun h => hp0 (by rw [huv, h, zero_mul])
  have hv0 : v ≠ 0 := fun h => hp0 (by rw [huv, h, mul_zero])
  have hu_pos : 1 ≤ u.natDegree := by
    by_contra h0
    have : u.natDegree = 0 := by omega
    exact hu (Polynomial.isUnit_iff_degree_eq_zero.mpr
      (le_antisymm (Polynomial.natDegree_eq_zero_iff_degree_le_zero.mp this)
        (Polynomial.zero_le_degree_iff.mpr hu0)))
  have hv_pos : 1 ≤ v.natDegree := by
    by_contra h0
    have : v.natDegree = 0 := by omega
    exact hv (Polynomial.isUnit_iff_degree_eq_zero.mpr
      (le_antisymm (Polynomial.natDegree_eq_zero_iff_degree_le_zero.mp this)
        (Polynomial.zero_le_degree_iff.mpr hv0)))
  have hsum : u.natDegree + v.natDegree = p.natDegree := by
    rw [← Polynomial.natDegree_mul hu0 hv0, ← huv]
  have hmin : ∃ w : (ZMod 2)[X], w ∣ p ∧ 1 ≤ w.natDegree ∧ w.natDegree ≤ p.natDegree / 2 := by
    by_cases hle : u.natDegree ≤ p.natDegree / 2
    · exact ⟨u, ⟨v, huv⟩, hu_pos, hle⟩
    · exact ⟨v, ⟨u, by rw [huv, mul_comm]⟩, hv_pos, by omega⟩
  rcases hmin with ⟨w, hwp, hw1, hwhalf⟩
  obtain ⟨q, hqirr, hqw⟩ := Polynomial.exists_irreducible_of_natDegree_pos (by omega : 0 < w.natDegree)
  have hq0 : q ≠ 0 := hqirr.ne_zero
  have hw0 : w ≠ 0 := fun h => by rw [h, Polynomial.natDegree_zero] at hw1; omega
  have hq_pos : 1 ≤ q.natDegree := by
    by_contra h0
    have : q.natDegree = 0 := by omega
    exact hqirr.not_isUnit (Polynomial.isUnit_iff_degree_eq_zero.mpr
      (le_antisymm (Polynomial.natDegree_eq_zero_iff_degree_le_zero.mp this)
        (Polynomial.zero_le_degree_iff.mpr hq0)))
  have hq_le : q.natDegree ≤ w.natDegree := Polynomial.natDegree_le_of_dvd hqw hw0
  exact ⟨q, hqirr, dvd_trans hqw hwp, hq_pos, le_trans hq_le hwhalf⟩

private lemma eval_eq_zero_of_deg_one {q : (ZMod 2)[X]} (hq : q.natDegree = 1) :
    q.eval 0 = 0 ∨ q.eval 1 = 0 := by
  have hlin := Polynomial.eq_X_add_C_of_natDegree_le_one (by omega : q.natDegree ≤ 1)
  have hq0 : q ≠ 0 := fun h => by rw [h, Polynomial.natDegree_zero] at hq; omega
  have hc1 : q.coeff 1 = 1 := by
    have hlc : q.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hq0
    rw [Polynomial.leadingCoeff, hq] at hlc
    rcases zmod2_cases (q.coeff 1) with h | h
    · exact absurd h hlc
    · exact h
  rcases zmod2_cases (q.coeff 0) with hc0 | hc0
  · left; rw [hlin, hc0, hc1]; simp
  · right; rw [hlin, hc0, hc1]; simp; decide

private lemma eval_ne_zero_of_irred {q : (ZMod 2)[X]} (hq : 2 ≤ q.natDegree)
    (hirr : Irreducible q) (a : ZMod 2) : q.eval a ≠ 0 := by
  intro h
  rcases Polynomial.dvd_iff_isRoot.mpr h with ⟨k, hk⟩
  rcases hirr.isUnit_or_isUnit hk with hu | hu
  · have := Polynomial.natDegree_eq_zero_of_isUnit hu
    simp at this
  · have hq0 : q ≠ 0 := hirr.ne_zero
    have hk0 : k ≠ 0 := fun h0 => hq0 (by rw [hk, h0, mul_zero])
    have hkdeg : k.natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit hu
    have := Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero a) hk0
    rw [← hk, Polynomial.natDegree_X_sub_C, hkdeg] at this
    omega

private lemma poly_eq_of_natDegree_le_three (q : (ZMod 2)[X]) (hq : q.natDegree ≤ 3) :
    q = Polynomial.C (q.coeff 3) * X ^ 3 + Polynomial.C (q.coeff 2) * X ^ 2 +
        Polynomial.C (q.coeff 1) * X + Polynomial.C (q.coeff 0) := by
  ext n
  simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
    Polynomial.coeff_X, Polynomial.coeff_C]
  rcases lt_trichotomy n 3 with hn3 | rfl | hn3
  · interval_cases n <;> simp
  · simp
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
    have h1 : n ≠ 0 := by omega
    have h2 : 1 ≠ n := by omega
    have h3 : n ≠ 2 := by omega
    have h4 : n ≠ 3 := by omega
    simp [h1, h2, h3, h4]

private lemma deg_two_irred_eq {q : (ZMod 2)[X]} (hq : q.natDegree = 2) (hirr : Irreducible q) :
    q = X ^ 2 + X + 1 := by
  have hne0 := eval_ne_zero_of_irred (by omega) hirr 0
  have hne1 := eval_ne_zero_of_irred (by omega) hirr 1
  have hrepr := poly_eq_of_natDegree_le_three q (by omega)
  have hc3 : q.coeff 3 = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
  have hc2 : q.coeff 2 = 1 := by
    have hlc : q.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hirr.ne_zero
    rw [Polynomial.leadingCoeff, hq] at hlc
    rcases zmod2_cases (q.coeff 2) with h | h
    · exact absurd h hlc
    · exact h
  rw [hc3, hc2, Polynomial.C_0, Polynomial.C_1, zero_mul, zero_add, one_mul] at hrepr
  rcases zmod2_cases (q.coeff 0) with c0 | c0
  · exfalso; apply hne0; rw [hrepr, c0]; simp
  · rcases zmod2_cases (q.coeff 1) with c1 | c1
    · exfalso; apply hne1; rw [hrepr, c0, c1]; simp; decide
    · rw [hrepr, c0, c1]; simp

private lemma deg_three_irred_eq {q : (ZMod 2)[X]} (hq : q.natDegree = 3) (hirr : Irreducible q) :
    q = X ^ 3 + X + 1 ∨ q = X ^ 3 + X ^ 2 + 1 := by
  have hne0 := eval_ne_zero_of_irred (by omega) hirr 0
  have hne1 := eval_ne_zero_of_irred (by omega) hirr 1
  have hrepr := poly_eq_of_natDegree_le_three q (by omega)
  have hc3 : q.coeff 3 = 1 := by
    have hlc : q.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hirr.ne_zero
    rw [Polynomial.leadingCoeff, hq] at hlc
    rcases zmod2_cases (q.coeff 3) with h | h
    · exact absurd h hlc
    · exact h
  rw [hc3, Polynomial.C_1, one_mul] at hrepr
  rcases zmod2_cases (q.coeff 0) with c0 | c0
  · exfalso; apply hne0; rw [hrepr, c0]; simp
  · rcases zmod2_cases (q.coeff 2) with c2 | c2 <;> rcases zmod2_cases (q.coeff 1) with c1 | c1
    · exfalso; apply hne1; rw [hrepr, c0, c1, c2]; simp; decide
    · left; rw [hrepr, c0, c1, c2]; simp
    · right; rw [hrepr, c0, c1, c2]; simp
    · exfalso; apply hne1; rw [hrepr, c0, c1, c2]; simp; decide

private lemma irreducible_of_no_deg_123_div {p : (ZMod 2)[X]}
    (hp4 : 4 ≤ p.natDegree) (hp7 : p.natDegree ≤ 7)
    (he0 : p.eval 0 ≠ 0) (he1 : p.eval 1 ≠ 0)
    (hd2 : ¬ (X ^ 2 + X + 1) ∣ p)
    (hd3a : p.natDegree < 6 ∨ ¬ (X ^ 3 + X + 1) ∣ p)
    (hd3b : p.natDegree < 6 ∨ ¬ (X ^ 3 + X ^ 2 + 1) ∣ p) :
    Irreducible p := by
  by_contra hnot
  obtain ⟨q, hqirr, hqp, hq1, hqhalf⟩ := exists_irred_factor_of_not_irreducible hp4 hnot
  have hq3 : q.natDegree ≤ 3 := by omega
  interval_cases hqd : q.natDegree
  · rcases eval_eq_zero_of_deg_one hqd with hr | hr
    · exact he0 (Polynomial.eval_eq_zero_of_dvd_of_eval_eq_zero hqp hr)
    · exact he1 (Polynomial.eval_eq_zero_of_dvd_of_eval_eq_zero hqp hr)
  · rw [deg_two_irred_eq hqd hqirr] at hqp
    exact hd2 hqp
  · have hp6 : 6 ≤ p.natDegree := by omega
    rcases deg_three_irred_eq hqd hqirr with rfl | rfl
    · rcases hd3a with hlt | hnd
      · omega
      · exact hnd hqp
    · rcases hd3b with hlt | hnd
      · omega
      · exact hnd hqp

private lemma support_five_terms {d c b a : ℕ} (ha : 0 < a) (hab : a < b) (hbc : b < c) (hcd : c < d) :
    (X ^ d + X ^ c + X ^ b + X ^ a + 1 : (ZMod 2)[X]).support.card = 5 := by
  have hsup : (X ^ d + X ^ c + X ^ b + X ^ a + 1 : (ZMod 2)[X]).support = {0, a, b, c, d} := by
    ext k
    simp only [Polynomial.mem_support_iff, Polynomial.coeff_add, Polynomial.coeff_X_pow,
      Polynomial.coeff_one, Finset.mem_insert, Finset.mem_singleton]
    by_cases hk0 : k = 0 <;> by_cases hka : k = a <;> by_cases hkb : k = b <;>
    by_cases hkc : k = c <;> by_cases hkd : k = d <;>
    simp [hk0, hka, hkb, hkc, hkd,
      show (0 : ℕ) ≠ a by omega, show (0 : ℕ) ≠ b by omega, show (0 : ℕ) ≠ c by omega, show (0 : ℕ) ≠ d by omega,
      show a ≠ 0 by omega, show b ≠ 0 by omega, show c ≠ 0 by omega, show d ≠ 0 by omega,
      show a ≠ b by omega, show a ≠ c by omega, show a ≠ d by omega,
      show b ≠ a by omega, show c ≠ a by omega, show d ≠ a by omega,
      show b ≠ c by omega, show b ≠ d by omega,
      show c ≠ b by omega, show d ≠ b by omega,
      show c ≠ d by omega, show d ≠ c by omega]
    
  rw [hsup]
  rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
    Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton] <;>
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] <;>
  omega

private lemma deg_q2 : (X ^ 2 + X + 1 : (ZMod 2)[X]).natDegree = 2 := by compute_degree!
private lemma deg_q3a : (X ^ 3 + X + 1 : (ZMod 2)[X]).natDegree = 3 := by compute_degree!
private lemma deg_q3b : (X ^ 3 + X ^ 2 + 1 : (ZMod 2)[X]).natDegree = 3 := by compute_degree!

private lemma solve_four :
    ∃ p : (ZMod 2)[X], p.natDegree = 4 ∧ p.support.card = 5 ∧ Irreducible p := by
  have hdeg : (X ^ 4 + X ^ 3 + X ^ 2 + X + 1 : (ZMod 2)[X]).natDegree = 4 := by compute_degree!
  refine ⟨X ^ 4 + X ^ 3 + X ^ 2 + X + 1, hdeg, ?_, ?_⟩
  · simpa using support_five_terms (by decide : 0 < 1) (by decide : 1 < 2) (by decide : 2 < 3) (by decide : 3 < 4)
  · apply irreducible_of_no_deg_123_div (by omega) (by omega)
    · simp
    · simp; decide
    · exact not_dvd_of_eq_mul_add (u := X ^ 2) (r := X + 1)
        (by ring_nf)
        (by intro h; have := congrArg (Polynomial.eval 0) h; simp at this)
        (by have h1 : (X + 1 : (ZMod 2)[X]).natDegree = 1 := by { compute_degree! }; rw [h1, deg_q2]; omega)
    · left; omega
    · left; omega

private lemma solve_five :
    ∃ p : (ZMod 2)[X], p.natDegree = 5 ∧ p.support.card = 5 ∧ Irreducible p := by
  have hdeg : (X ^ 5 + X ^ 3 + X ^ 2 + X + 1 : (ZMod 2)[X]).natDegree = 5 := by compute_degree!
  refine ⟨X ^ 5 + X ^ 3 + X ^ 2 + X + 1, hdeg, ?_, ?_⟩
  · simpa using support_five_terms (by decide : 0 < 1) (by decide : 1 < 2) (by decide : 2 < 3) (by decide : 3 < 5)
  · apply irreducible_of_no_deg_123_div (by omega) (by omega)
    · simp
    · simp; decide
    · exact not_dvd_of_eq_mul_add (u := X ^ 3 + X ^ 2 + X + 1) (r := X)
        (by ring_nf; simp [two_eq_zero_zmod2, three_eq_one_zmod2])
        Polynomial.X_ne_zero
        (by have h1 : (X : (ZMod 2)[X]).natDegree = 1 := by { compute_degree! }; rw [h1, deg_q2]; omega)
    · left; omega
    · left; omega

private lemma solve_six :
    ∃ p : (ZMod 2)[X], p.natDegree = 6 ∧ p.support.card = 5 ∧ Irreducible p := by
  have hdeg : (X ^ 6 + X ^ 4 + X ^ 2 + X + 1 : (ZMod 2)[X]).natDegree = 6 := by compute_degree!
  refine ⟨X ^ 6 + X ^ 4 + X ^ 2 + X + 1, hdeg, ?_, ?_⟩
  · simpa using support_five_terms (by decide : 0 < 1) (by decide : 1 < 2) (by decide : 2 < 4) (by decide : 4 < 6)
  · apply irreducible_of_no_deg_123_div (by omega) (by omega)
    · simp
    · simp; decide
    · exact not_dvd_of_eq_mul_add (u := X ^ 4 + X ^ 3 + X ^ 2) (r := X + 1)
        (by ring_nf; simp [two_eq_zero_zmod2, three_eq_one_zmod2])
        (by intro h; have := congrArg (Polynomial.eval 0) h; simp at this)
        (by have h1 : (X + 1 : (ZMod 2)[X]).natDegree = 1 := by { compute_degree! }; rw [h1, deg_q2]; omega)
    · right
      exact not_dvd_of_eq_mul_add (u := X ^ 3 + 1) (r := X ^ 2)
        (by ring_nf; simp [two_eq_zero_zmod2])
        (pow_ne_zero 2 Polynomial.X_ne_zero)
        (by have h1 : (X ^ 2 : (ZMod 2)[X]).natDegree = 2 := by { compute_degree! }; rw [h1, deg_q3a]; omega)
    · right
      exact not_dvd_of_eq_mul_add (u := X ^ 3 + X ^ 2 + 1) (r := X ^ 2 + X)
        (by ring_nf; simp [two_eq_zero_zmod2, three_eq_one_zmod2])
        (by intro h; have := congrArg (Polynomial.coeff · 1) h; simp at this)
        (by have h1 : (X ^ 2 + X : (ZMod 2)[X]).natDegree = 2 := by { compute_degree! }; rw [h1, deg_q3b]; omega)

private lemma solve_seven :
    ∃ p : (ZMod 2)[X], p.natDegree = 7 ∧ p.support.card = 5 ∧ Irreducible p := by
  have hdeg : (X ^ 7 + X ^ 3 + X ^ 2 + X + 1 : (ZMod 2)[X]).natDegree = 7 := by compute_degree!
  refine ⟨X ^ 7 + X ^ 3 + X ^ 2 + X + 1, hdeg, ?_, ?_⟩
  · simpa using support_five_terms (by decide : 0 < 1) (by decide : 1 < 2) (by decide : 2 < 3) (by decide : 3 < 7)
  · apply irreducible_of_no_deg_123_div (by omega) (by omega)
    · simp
    · simp; decide
    · exact not_dvd_of_eq_mul_add (u := X ^ 5 + X ^ 4 + X ^ 2) (r := X + 1)
        (by ring_nf; simp [two_eq_zero_zmod2])
        (by intro h; have := congrArg (Polynomial.eval 0) h; simp at this)
        (by have h1 : (X + 1 : (ZMod 2)[X]).natDegree = 1 := by { compute_degree! }; rw [h1, deg_q2]; omega)
    · right
      exact not_dvd_of_eq_mul_add (u := X ^ 4 + X ^ 2 + X) (r := X ^ 2 + 1)
        (by ring_nf; simp [two_eq_zero_zmod2, three_eq_one_zmod2])
        (by intro h; have := congrArg (Polynomial.eval 0) h; simp at this)
        (by have h1 : (X ^ 2 + 1 : (ZMod 2)[X]).natDegree = 2 := by { compute_degree! }; rw [h1, deg_q3a]; omega)
    · right
      exact not_dvd_of_eq_mul_add (u := X ^ 4 + X ^ 3 + X ^ 2) (r := X + 1)
        (by ring_nf; simp [two_eq_zero_zmod2])
        (by intro h; have := congrArg (Polynomial.eval 0) h; simp at this)
        (by have h1 : (X + 1 : (ZMod 2)[X]).natDegree = 1 := by { compute_degree! }; rw [h1, deg_q3b]; omega)


-- Source: https://lefttosolve.com/p/oeis-a344142 (LTS team notes 950548 and 950550).
-- Sparse polynomial expansion and degree lifting by chenran818.

open Polynomial Finset
open scoped BigOperators
namespace SparseLift

set_option maxHeartbeats 2000000 in
lemma pow_two_sub_odd (d : ℕ) (hd : 0<d) : ¬2 ∣ (2^d-1) := by
  have h : 2 ∣ 2^d := dvd_pow_self 2 hd.ne'
  have hpos : 0 < 2^d := by positivity
  intro h'
  have ht := Nat.dvd_sub h h'
  rw [Nat.sub_sub_self (by omega : 1≤2^d)] at ht
  omega

set_option maxHeartbeats 2000000 in
lemma exponent_dvd_of_mersenne {d e : ℕ} (h : 2^d-1 ∣ 2^e-1) : d ∣ e := by
  have hg := Nat.gcd_eq_left h
  rw [Nat.pow_sub_one_gcd_pow_sub_one] at hg
  have h1 : 0 < 2^Nat.gcd d e := by positivity
  have h2 : 0 < 2^d := by positivity
  have heq : 2^Nat.gcd d e = 2^d := by omega
  have hdg := (Nat.pow_right_injective (by decide : 2 ≤ (2:ℕ))) heq
  exact hdg ▸ Nat.gcd_dvd_right d e

set_option maxHeartbeats 2000000 in
lemma emult_factorization {p n : ℕ} (hp : p.Prime) (hn : n≠0) : emultiplicity p n = (n.factorization p : ℕ∞) := by
  have h : FiniteMultiplicity p n := Nat.finiteMultiplicity_iff.mpr ⟨hp.ne_one,Nat.pos_of_ne_zero hn⟩
  rw [h.emultiplicity_eq_multiplicity,Nat.multiplicity_eq_factorization hp hn]

set_option maxHeartbeats 2000000 in
lemma period_lower (d t e : ℕ) (hd : 0<d) (ht : 0<t) (he : 0<e)
    (hpr : ∀ r : ℕ, r.Prime → r ∣ t → r ∣ 2^d-1)
    (h : (2^d-1)*t ∣ 2^e-1) : d*t ∣ e := by
  obtain ⟨k,hk⟩ := exponent_dvd_of_mersenne ((dvd_mul_right (2^d-1) t).trans h)
  have hkpos : 0 < k := by
    by_contra! hh
    have hz : k = 0 := by omega
    rw [hz, mul_zero] at hk
    omega
  let m := 2^d-1
  have hm : 0 < m := by
    dsimp [m]
    have := Nat.one_lt_pow hd.ne' (by decide : 1<2)
    omega
  have hm' : m≠0 := hm.ne'
  have hn : 2^e-1≠0 := by
    have := Nat.one_lt_pow he.ne' (by decide : 1<2)
    omega
  have hfac := (Nat.factorization_le_iff_dvd (mul_ne_zero hm' ht.ne') hn).mpr h
  have htk : t ∣ k := by
    rw [←Nat.factorization_le_iff_dvd ht.ne' hkpos.ne']
    intro r
    by_cases hr : r.Prime
    · by_cases hrt : r∣t
      · have hrm : r∣m := hpr r hr hrt
        have hr2 : r≠2 := fun h => pow_two_sub_odd d hd (by subst r; exact hrm)
        have hrOdd := hr.eq_two_or_odd'.resolve_left hr2
        have hnr : ¬r∣2^d := by
          intro hrd
          exact hr2 ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp (hr.dvd_of_dvd_pow hrd))
        have hL := Nat.emultiplicity_pow_sub_pow hr hrOdd (x:=(2:ℕ)^d) (y:=1) hrm hnr k
        rw [one_pow,←pow_mul,←hk] at hL
        rw [emult_factorization hr hn,emult_factorization hr hm',emult_factorization hr hkpos.ne'] at hL
        have hL' : (2^e-1).factorization r = m.factorization r + k.factorization r := by exact_mod_cast hL
        have hle := hfac r
        rw [Nat.factorization_mul hm' ht.ne',Finsupp.add_apply,hL'] at hle
        omega
      · simp [Nat.factorization_eq_zero_of_not_dvd hrt]
    · simp [Nat.factorization_eq_zero_of_not_prime _ hr]
  rw [hk]
  exact Nat.mul_dvd_mul_left d htk

set_option maxHeartbeats 2000000 in
lemma cyclotomic_expand_all {R : Type*} [CommRing R] (m t : ℕ) (ht : 0<t)
    (hpr : ∀ r : ℕ, r.Prime → r∣t → r∣m) : expand R t (cyclotomic m R) = cyclotomic (m*t) R := by
  induction t using Nat.strong_induction_on with
  | h t ih =>
    by_cases h1 : t=1
    · subst t; simp
    obtain ⟨r,hr,hrd⟩ := Nat.exists_prime_and_dvd h1
    obtain ⟨u,hu⟩ := hrd
    have hu0 : 0 < u := by
      by_contra! hh
      have hz : u=0 := by omega
      rw [hz,mul_zero] at hu
      omega
    have hult : u<t := by rw [hu]; exact lt_mul_of_one_lt_left hu0 hr.one_lt
    have huv (z : ℕ) (hz : z.Prime) (hzu : z∣u) : z∣m := hpr z hz (hu ▸ (hzu.trans (dvd_mul_left u r)))
    have hrm : r∣m := hpr r hr ⟨u,hu⟩
    rw [hu,expand_mul,ih u hult hu0 huv,cyclotomic_expand_eq_cyclotomic hr (hrm.trans (dvd_mul_right m u))]
    ring_nf
set_option maxHeartbeats 2000000 in
lemma support_expand_card {R : Type*} [CommSemiring R] (f : R[X]) (t : ℕ) (ht : 0<t) :
    (expand R t f).support.card = f.support.card := by
  classical
  have heq : (expand R t f).support = f.support.image (fun n => n*t) := by
    ext n
    rw [mem_support_iff,coeff_expand ht]
    by_cases hn : t∣n
    · obtain ⟨j,rfl⟩ := hn
      simp [ht]
      constructor
      · intro h
        exact ⟨j,h,mul_comm _ _⟩
      · rintro ⟨i,hi,he⟩
        have he' : i=j := Nat.eq_of_mul_eq_mul_right ht (he.trans (mul_comm _ _))
        simpa [he'] using hi
    · rw [if_neg hn]
      simp only [ne_self_iff_false,Finset.mem_image,false_iff,not_exists,not_and]
      intro j hj he
      exact hn ⟨j,he.symm.trans (mul_comm _ _)⟩
  rw [heq,Finset.card_image_of_injOn]
  exact fun _ _ _ _ h => Nat.eq_of_mul_eq_mul_right ht h
set_option maxHeartbeats 2000000 in
theorem lift_sparse {d t : ℕ} (hd : 0 < d) (ht : 0 < t)
    (hpr : ∀ r : ℕ, r.Prime → r ∣ t → r ∣ 2^d-1)
    (f : (ZMod 2)[X]) (hf : f ∣ cyclotomic (2^d-1) (ZMod 2)) (hdeg : f.natDegree = d) :
    Irreducible (expand (ZMod 2) t f) ∧ (expand (ZMod 2) t f).natDegree = d*t ∧
      (expand (ZMod 2) t f).support.card = f.support.card := by
  let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let m := (2^d-1)*t
  let g := expand (ZMod 2) t f
  have hp2 : ¬2 ∣ m := by
    intro hh
    rcases Nat.prime_two.dvd_mul.mp hh with h | h
    · exact pow_two_sub_odd d hd h
    · exact pow_two_sub_odd d hd (hpr 2 Nat.prime_two h)
  have hc : Nat.Coprime 2 m := Nat.prime_two.coprime_iff_not_dvd.mpr hp2
  have hgd : g ∣ cyclotomic m (ZMod 2) := by
    rw [←cyclotomic_expand_all (2^d-1) t ht hpr]
    obtain ⟨a,ha⟩ := hf
    refine ⟨expand (ZMod 2) t a, ?_⟩
    rw [ha, map_mul]
  have hgdeg : g.natDegree = d*t := by simp [g,natDegree_expand,hdeg]
  have hg0 := ne_zero_of_dvd_ne_zero (cyclotomic_ne_zero m (ZMod 2)) hgd
  have hgpos : 0 < g.natDegree := hgdeg ▸ (Nat.mul_pos hd ht)
  obtain ⟨q,hq⟩ := UniqueFactorizationMonoid.exists_mem_normalizedFactors hg0
    (not_isUnit_of_natDegree_pos _ hgpos)
  have hqd := UniqueFactorizationMonoid.dvd_of_mem_normalizedFactors hq
  have hqi := UniqueFactorizationMonoid.irreducible_of_normalized_factor q hq
  have hqdeg : q.natDegree = orderOf (ZMod.unitOfCoprime 2 hc) := by
    simpa using natDegree_of_dvd_cyclotomic_of_irreducible (f:=1) (p:=2)
      (by simp : Fintype.card (ZMod 2)=2^1) hc (hqd.trans hgd) hqi
  have _ : NeZero m := ⟨fun hm => hp2 (hm ▸ dvd_zero 2)⟩
  let u := ZMod.unitOfCoprime 2 hc
  have hmod : 1 ≡ 2^(orderOf u) [MOD m] := by
    have hh := congrArg Units.val (pow_orderOf_eq_one u)
    symm
    rw [←ZMod.natCast_eq_natCast_iff]
    simpa only [u, Units.val_one, Units.val_pow_eq_pow_val, ZMod.coe_unitOfCoprime,
      Nat.cast_pow, Nat.cast_one] using hh
  have hdiv := (Nat.modEq_iff_dvd' (Nat.one_le_pow _ _ (by decide : 0 < 2))).mp hmod
  have he : 0 < orderOf u := orderOf_pos_iff.mpr (isOfFinOrder_of_finite u)
  have hlow := Nat.le_of_dvd he (period_lower d t (orderOf u) hd ht he hpr hdiv)
  have hhigh : orderOf u ≤ d*t := by rw [←hqdeg,←hgdeg]; exact natDegree_le_of_dvd hqd hg0
  have hirr := ZMod.irreducible_of_dvd_cyclotomic_of_natDegree hp2 hgd
      (hgdeg.trans (le_antisymm hlow hhigh))
  exact ⟨hirr,hgdeg,support_expand_card f t ht⟩
end SparseLift

-- Source: https://github.com/lefttosolve2/open-math-agents/pull/100892 (via LTS Wiki).
-- Cyclotomic factor test from the A344146 reduction.
theorem isCoprime_of_isUnit_adjoin {f g : (ZMod 2)[X]}
    (hu : IsUnit (AdjoinRoot.mk f g)) : IsCoprime f g := by
  obtain ⟨u, hu1⟩ := hu.exists_right_inv
  obtain ⟨h, rfl⟩ := AdjoinRoot.mk_surjective u
  have h0 : AdjoinRoot.mk f (g * h - 1) = 0 := by
    rw [map_sub, map_mul, map_one, hu1, sub_self]
  rw [AdjoinRoot.mk_eq_zero] at h0
  obtain ⟨k, hk⟩ := h0
  exact ⟨-k, h, by linear_combination hk⟩

theorem dvd_cyc_of_primitive {e : ℕ} (he : 0 < e) (f : (ZMod 2)[X])
    (hpow : (AdjoinRoot.root f) ^ (e + 1) = AdjoinRoot.root f)
    (hunit : IsUnit (AdjoinRoot.root f))
    (hcop : ∀ q : ℕ, q.Prime → q ∣ e → IsUnit ((AdjoinRoot.root f) ^ (e / q) - 1)) :
    f ∣ cyclotomic e (ZMod 2) := by
  have hroot : (AdjoinRoot.root f) ^ e = 1 := by
    rw [pow_succ] at hpow
    exact hunit.mul_right_cancel (by rw [hpow, one_mul])
  have hdiv : f ∣ X ^ e - 1 := by
    rw [← AdjoinRoot.mk_eq_zero, map_sub, map_pow, map_one, AdjoinRoot.mk_X, hroot, sub_self]
  rw [← prod_cyclotomic_eq_X_pow_sub_one he (ZMod 2),
      ← Finset.mul_prod_erase _ _ (Nat.mem_divisors.mpr ⟨dvd_refl e, he.ne'⟩)] at hdiv
  refine IsCoprime.dvd_of_dvd_mul_right ?_ hdiv
  refine IsCoprime.prod_right fun k hk => ?_
  rw [Finset.mem_erase, Nat.mem_divisors] at hk
  obtain ⟨hne, hke, _⟩ := hk
  have hlt : k < e := lt_of_le_of_ne (Nat.le_of_dvd he hke) hne
  obtain ⟨m, hm⟩ := hke
  have hm1 : 1 < m := by
    rcases m with _ | _ | m
    · simp at hm; omega
    · simp at hm; exact absurd hm.symm hne
    · omega
  obtain ⟨q, hq, hqm⟩ := Nat.exists_prime_and_dvd hm1.ne'
  have hqe : q ∣ e := hm ▸ Dvd.dvd.mul_left hqm k
  obtain ⟨t, ht⟩ := hqm
  have hkd : k ∣ e / q := ⟨t, by
    have hq0 : 0 < q := hq.pos
    rw [hm, ht, mul_left_comm, Nat.mul_div_cancel_left _ hq0]⟩
  have hc_dvd : cyclotomic k (ZMod 2) ∣ X ^ (e / q) - 1 := by
    refine dvd_trans (cyclotomic.dvd_X_pow_sub_one k (ZMod 2)) ?_
    obtain ⟨r, hr⟩ := hkd
    rw [hr, pow_mul]
    have hsub := sub_dvd_pow_sub_pow ((X : (ZMod 2)[X]) ^ k) 1 r
    simpa only [one_pow] using hsub
  have hcop_q : IsCoprime f (X ^ (e / q) - 1) := by
    refine isCoprime_of_isUnit_adjoin ?_
    rw [map_sub, map_pow, map_one, AdjoinRoot.mk_X]
    exact hcop q hq hqe
  obtain ⟨u, v, huv⟩ := hcop_q
  obtain ⟨w, hw⟩ := hc_dvd
  exact ⟨u, v * w, by linear_combination huv - v * hw⟩


-- Source: https://github.com/lefttosolve2/open-math-agents/pull/214144 (via LTS Wiki).
-- The coefficient, XOR, and shift identities for binary polynomials follow the packed polynomial
-- representation in that reduction. The multiplication, quotient powering, and primitive-root
-- certificate below check the three new seeds.
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 28000 in
theorem seedFamily (d : ℕ) (hd : d ∈ ([16, 32, 64] : List ℕ)) :
    ∃ f : (ZMod 2)[X], f.natDegree = d ∧ f.support.card = 5 ∧ f ∣ cyclotomic (2^d-1) (ZMod 2) := by
  let coefBit (b : Bool) : ZMod 2 := if b then 1 else 0

  let poly (w : Nat) : (ZMod 2)[X] :=
    ∑ i ∈ Finset.range (w.log2+1), C (coefBit (w.testBit i)) * X^i

  have coeff_poly (w i : Nat) : (poly w).coeff i = coefBit (w.testBit i) := by
    unfold poly
    rw [Polynomial.finsetSum_coeff]
    simp only [coeff_C_mul_X_pow]
    by_cases hi : i < w.log2+1
    · rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hj
        simp [Ne.symm hj]
      · simp [hi]
    · have hh : w < 2 ^ i := Nat.lt_log2_self.trans_le (Nat.pow_le_pow_right (by decide) (by omega))
      rw [Nat.testBit_lt_two_pow hh]
      change _ = 0
      apply Finset.sum_eq_zero
      intro j hj
      have hj' := Finset.mem_range.mp hj
      simp [show i ≠ j by omega]

  have poly_xor (u v : Nat) : poly (u ^^^ v) = poly u + poly v := by
    ext i
    simp only [Polynomial.coeff_add, coeff_poly]
    rw [Nat.testBit_xor]
    cases u.testBit i <;> cases v.testBit i <;> decide

  have poly_lshift (u n : Nat) : poly (u <<< n) = X^n * poly u := by
    ext i
    simp only [coeff_X_pow_mul', coeff_poly]
    rw [Nat.testBit_shiftLeft]
    by_cases h : n ≤ i <;> simp [h, coefBit]


  have poly_pow2 (i : Nat) : poly (2^i) = X^i := by
    ext j
    simp [coeff_poly, Nat.testBit_two_pow, Polynomial.coeff_X_pow, coefBit, @eq_comm Nat j i]

  have poly_one : poly 1 = 1 := by
    simpa using poly_pow2 0

  have poly_two : poly 2 = X := by
    simpa using poly_pow2 1

  have poly_zero : poly 0 = 0 := by
    ext i
    simp [coeff_poly, coefBit]


  let bands (a b : ℕ) : ℕ → ℕ :=
    Nat.rec 0 fun i acc => if b.testBit i then acc ^^^ (a <<< i) else acc
  let multiply (a b : ℕ) := bands a b (b.log2 + 1)
  have bands_spec (a b k : ℕ) :
      poly (bands a b k) = (∑ i ∈ Finset.range k, C (coefBit (b.testBit i)) * X^i) * poly a := by
    induction k with
    | zero => simp [bands, poly_zero]
    | succ k ih =>
      change poly (if b.testBit k then bands a b k ^^^ (a <<< k) else bands a b k) = _
      rw [Finset.sum_range_succ, add_mul]
      cases h : b.testBit k <;> simp [coefBit, poly_xor, poly_lshift, ih]
  have multiply_spec (a b : ℕ) : poly (multiply a b) = poly a * poly b := by
    change poly (bands a b (b.log2+1)) = _
    exact (bands_spec a b (b.log2+1)).trans (mul_comm (poly b) (poly a))

  let relation (w a b shift value quotient : ℕ) :=
    (multiply a b <<< shift) == (value ^^^ multiply quotient w)
  have relation_spec (w a b shift value quotient : ℕ)
      (h : relation w a b shift value quotient = true) :
      (AdjoinRoot.root (poly w))^shift *
        ((AdjoinRoot.mk (poly w) (poly a)) * (AdjoinRoot.mk (poly w) (poly b))) =
          AdjoinRoot.mk (poly w) (poly value) := by
    change ((_ <<< _) == (_ ^^^ _)) = true at h
    have same := congrArg (fun word => AdjoinRoot.mk (poly w) (poly word)) (beq_iff_eq.mp h)
    change AdjoinRoot.mk (poly w) (poly (multiply a b <<< shift)) =
      AdjoinRoot.mk (poly w) (poly (value ^^^ multiply quotient w)) at same
    rw [poly_lshift, poly_xor, multiply_spec a b, multiply_spec quotient w,
      map_add, map_mul, map_mul, map_mul, map_pow, AdjoinRoot.mk_X, AdjoinRoot.mk_self, mul_zero,
      add_zero] at same
    exact same
  have both {a b : Bool} (h : (a && b) = true) : a = true ∧ b = true := by
    simpa only [Bool.and_eq_true] using h
  let chain (w : ℕ) : List (Bool × ℕ × ℕ) → ℕ → Bool :=
    List.rec (fun _ => true) fun row _ rest previous =>
      relation w previous previous row.1.toNat row.2.1 row.2.2 && rest row.2.1
  let lastValue (rows : List (Bool × ℕ × ℕ)) (initial : ℕ) :=
    rows.foldl (fun _ row => row.2.1) initial
  let exponent (rows : List (Bool × ℕ × ℕ)) (initial : ℕ) :=
    rows.foldl (fun k row => 2*k + row.1.toNat) initial
  have chain_spec (w : ℕ) (rows : List (Bool × ℕ × ℕ)) (previous initial : ℕ)
      (hp : AdjoinRoot.mk (poly w) (poly previous) = AdjoinRoot.root (poly w)^initial)
      (hc : chain w rows previous = true) :
      AdjoinRoot.mk (poly w) (poly (lastValue rows previous)) =
        AdjoinRoot.root (poly w) ^ (exponent rows initial) := by
    induction rows generalizing previous initial with
    | nil => exact hp
    | cons row rows ih =>
      rcases row with ⟨bit, v, quotient⟩
      change (_ && chain w rows v) = true at hc
      obtain ⟨hval,hrest⟩ := both hc
      change AdjoinRoot.mk _ (poly (lastValue rows v)) = _
      apply ih v (2*initial+bit.toNat) _ hrest
      have hstep := relation_spec w previous previous bit.toNat v quotient hval
      rw [hp, ← pow_add, ← pow_add] at hstep
      rw [← hstep]
      congr 1; omega
  let checkedPower (w e v : ℕ) (rows : List (Bool × ℕ × ℕ)) :=
    (exponent rows 0 == e) && (lastValue rows 1 == v) && chain w rows 1
  have checkedPower_spec (w e v : ℕ) (rows)
      (h : checkedPower w e v rows = true) :
      AdjoinRoot.mk (poly w) (poly v) = AdjoinRoot.root (poly w)^e := by
    change ((_ && _) && _) = true at h
    obtain ⟨hz, hc⟩ := both h
    obtain ⟨he, hv⟩ := both hz
    have hbase : AdjoinRoot.mk (poly w) (poly 1) = AdjoinRoot.root (poly w)^0 := by simp [poly_one]
    have hh := chain_spec w rows 1 0 hbase hc
    rwa [beq_iff_eq.mp he, beq_iff_eq.mp hv] at hh

  have evaluate (d w : ℕ) (P : List (Bool × ℕ × ℕ)) (L : List (ℕ × ℕ × ℕ × ℕ × List (Bool × ℕ × ℕ))) (hd : 0 < d)
      (hbound : w < 2^(d+1)) (htop : w.testBit d = true)
      (hweight : ((Finset.range (d+1)).filter (fun i => w.testBit i)).card = 5)
      (hfactor : (L.map Prod.fst).prod = 2^d-1)
      (hprimes : (L.all (fun row => decide row.1.Prime)) = true)
      (hpowers : checkedPower w (2^d-1) 1 P = true)
      (hinvs : (L.all (fun row => checkedPower w ((2^d-1)/row.1) row.2.1 row.2.2.2.2 && relation w (row.2.1 ^^^ 1) row.2.2.1 0 1 row.2.2.2.1)) = true) :
      ∃ f : (ZMod 2)[X], f.natDegree = d ∧ f.support.card = 5 ∧ f ∣ cyclotomic (2^d-1) (ZMod 2) := by
    have unused {i : ℕ} (hi : d < i) : w.testBit i = false :=
      Nat.testBit_lt_two_pow (hbound.trans_le (Nat.pow_le_pow_right (by decide) hi))
    refine ⟨poly w, natDegree_eq_of_le_of_coeff_ne_zero ?_ ?_, ?_, ?_⟩
    · exact natDegree_le_iff_coeff_eq_zero.mpr (fun i h => by rw [coeff_poly, unused h]; rfl)
    · simp [coeff_poly, htop, coefBit]
    · rw [← hweight]
      congr 1
      ext i
      simp only [mem_support_iff, coeff_poly, Finset.mem_filter, Finset.mem_range]
      cases h : w.testBit i with
      | false => simp [coefBit]
      | true =>
        have : i < d+1 := by by_contra! hi; have := unused (i := i) (by omega); simp_all
        simp [coefBit,this]
    · let e := 2^d-1
      have he : 0 < e := by dsimp [e]; have := Nat.pow_lt_pow_right (a := 2) (by decide) hd; omega
      have hs : e < 2^d := by dsimp [e]; have := Nat.two_pow_pos d; omega
      have heq : AdjoinRoot.root (poly w) ^ e = 1 := by
        rw [← checkedPower_spec w e 1 P hpowers, poly_one, map_one]
      refine dvd_cyc_of_primitive (e := e) he _ (by rw [pow_succ, heq, one_mul])
        (IsUnit.of_pow_eq_one heq he.ne') ?_
      intro q hq hqe
      have key (rows : List (ℕ × ℕ × ℕ × ℕ × List (Bool × ℕ × ℕ))) (hp : ∀ r ∈ rows, r.1.Prime)
          (hdiv : q ∣ (rows.map Prod.fst).prod) : ∃ inv, (q, inv) ∈ rows := by
        induction rows with
        | nil => simp at hdiv; exact (hq.ne_one hdiv).elim
        | cons row rows ih =>
          rcases row with ⟨r, v⟩
          have hp0 := hp (r,v) (by simp)
          change q ∣ r * _ at hdiv
          rcases hq.dvd_mul.mp hdiv with h | h
          · have hqr := (Nat.prime_dvd_prime_iff_eq hq hp0).mp h
            exact ⟨v, by simp [hqr]⟩
          · obtain ⟨iv, hiv⟩ := ih (fun t ht => hp t (by simp [ht])) h
            exact ⟨iv, List.mem_cons_of_mem _ hiv⟩
      obtain ⟨inv, hmem⟩ := key L (fun r hr => of_decide_eq_true (List.all_eq_true.mp hprimes r hr))
        (hfactor ▸ hqe)
      obtain ⟨v, iv, iq, rows⟩ := inv
      have ht := List.all_eq_true.mp hinvs (q, v, iv, iq, rows) hmem
      change (checkedPower w (e/q) v rows && relation w (v ^^^ 1) iv 0 1 iq) = true at ht
      obtain ⟨hpow, hp⟩ := both ht
      have hv := checkedPower_spec w (e/q) v rows hpow
      have hneg : -(1 : AdjoinRoot (poly w)) = 1 := by
        simpa only [map_neg, map_one] using congrArg (AdjoinRoot.mk (poly w)) (CharTwo.neg_eq (1 : (ZMod 2)[X]))
      refine isUnit_iff_exists_inv.mpr ⟨AdjoinRoot.mk _ (poly iv), ?_⟩
      have hc := relation_spec w (v ^^^ 1) iv 0 1 iq hp
      rw [pow_zero, one_mul, poly_xor, map_add, poly_one, map_one, hv] at hc
      rw [sub_eq_add_neg,hneg]; exact hc

  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl
  · refine evaluate 16 65581
      [(true, 2, 0), (true, 8, 0), (true, 128, 0), (true, 32768, 0), (true, 33342, 32790), (true, 35326, 32798), (true, 15948, 32916), (true, 197, 2729), (true, 40994, 0), (true, 57883, 34839), (true, 18792, 43034), (true, 40643, 8327), (true, 27260, 33470), (true, 62972, 10380), (true, 49104, 43568), (true, 1, 35517)]
      [(3, 44234, 44234, 17499, [(true, 2, 0), (false, 4, 0), (true, 32, 0), (false, 1024, 0), (true, 1440, 32), (false, 18173, 17), (true, 3827, 8237), (false, 23585, 84), (true, 57787, 8869), (false, 24621, 21512), (true, 49174, 10244), (false, 36945, 20489), (true, 64060, 33302), (false, 1761, 21837), (true, 44234, 40)]),
       (5, 34554, 15375, 7832, [(true, 2, 0), (true, 8, 0), (false, 64, 0), (false, 4096, 0), (true, 23040, 512), (true, 60785, 8845), (false, 14841, 21592), (false, 50988, 1345), (true, 11925, 41017), (true, 63559, 2217), (false, 4880, 21833), (false, 11417, 261), (true, 63887, 2209), (true, 34554, 43664)]),
       (17, 44212, 32631, 12898, [(true, 2, 0), (true, 8, 0), (true, 128, 0), (true, 32768, 0), (false, 16671, 16395), (false, 53538, 4099), (false, 47212, 20744), (false, 50959, 17739), (true, 9887, 41017), (true, 61007, 2089), (true, 30824, 43194), (true, 44212, 10884)]),
       (257, 197, 43632, 125, [(true, 2, 0), (true, 8, 0), (true, 128, 0), (true, 32768, 0), (true, 33342, 32790), (true, 35326, 32798), (true, 15948, 32916), (true, 197, 2729)])]
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (by norm_num [List.all_cons, Bool.and_eq_true]) ?_ ?_
    all_goals dsimp only [checkedPower, exponent, lastValue, chain, relation, multiply, bands]; decide +kernel
  · refine evaluate 32 4294967493
      [(true, 2, 0), (true, 8, 0), (true, 128, 0), (true, 32768, 0), (true, 2147483648, 0), (true, 2147493994, 2147483746), (true, 2290090210, 2147483746), (true, 3806462050, 2155905122), (true, 240387756, 2819139700), (true, 2084157952, 11018784), (true, 4071606569, 715131549), (true, 617545033, 2852686039), (true, 2591587860, 136356014), (true, 1142901263, 2189961955), (true, 2552888656, 538968754), (true, 3257156005, 2189428961), (true, 103586448, 2684880986), (true, 2617692192, 2623648), (true, 3525328423, 2191523915), (true, 2793800445, 2718435451), (true, 3068272350, 2284355660), (true, 1046251185, 2317920365), (true, 1580849273, 178791079), (true, 4103070005, 581438107), (true, 851498985, 2854256855), (true, 108563161, 168337415), (true, 2652881410, 2632320), (true, 3590446885, 2192048841), (true, 371338111, 2720530553), (true, 2617508935, 36177929), (true, 1879052325, 2191523907), (true, 1, 704643103)]
      [(3, 1816951926, 1816951926, 340791391, [(true, 2, 0), (false, 4, 0), (true, 32, 0), (false, 1024, 0), (true, 2097152, 0), (false, 201728, 1024), (true, 35653538, 10), (false, 50483204, 263168), (true, 631375368, 655368), (false, 414406171, 68240391), (true, 3402442733, 41978379), (false, 645687437, 1346654316), (true, 504887836, 136850086), (false, 2923482065, 22282517), (true, 1956260086, 2292719716), (false, 2300700211, 353386827), (true, 1260653546, 2156005472), (false, 1658276136, 272958492), (true, 2932979044, 671654452), (false, 791205039, 1146376499), (true, 4154769588, 145361030), (false, 2662534406, 1427457070), (true, 1993280805, 2192083561), (false, 2384998051, 353652826), (true, 4104579808, 2158495970), (false, 2569412354, 1427129386), (true, 1806048815, 2189559883), (false, 2012699490, 340083739), (true, 1073069353, 707439157), (false, 2863581339, 89478418), (true, 1816951926, 2290649292)]),
       (5, 3722696333, 139525234, 114684461, [(true, 2, 0), (true, 8, 0), (false, 64, 0), (false, 4096, 0), (true, 33554432, 0), (true, 103284736, 524288), (false, 256320832, 1311808), (false, 987516801, 5574677), (true, 3866710649, 176726695), (true, 882862852, 2821204734), (false, 3374627486, 84951382), (false, 1690454029, 1346438189), (true, 2958700140, 673226774), (true, 716262457, 2315264749), (false, 909546955, 71582978), (false, 2673250126, 85198103), (true, 4147199119, 2192187979), (true, 2544173929, 2854881919), (false, 2327206113, 1091912736), (false, 1663491696, 1078215973), (true, 755766382, 671746102), (true, 1368018966, 144834726), (false, 2230613628, 285294664), (false, 1501219893, 1074812193), (true, 3920979511, 578955921), (true, 1128731020, 2827127390), (false, 1390156525, 268767257), (false, 2540550525, 285495644), (true, 2677993895, 2183801025), (true, 3722696333, 2192212683)]),
       (17, 3037125989, 1970313134, 853606157, [(true, 2, 0), (true, 8, 0), (true, 128, 0), (true, 32768, 0), (false, 1073741824, 0), (false, 1342178620, 268435468), (false, 2500919404, 285212684), (false, 2308294048, 1091633456), (true, 1129034560, 2156036672), (true, 766570330, 537534610), (true, 4217700886, 144869894), (true, 3878990667, 2861181023), (false, 1317526867, 1410663726), (false, 1063541688, 273956889), (false, 4270525535, 89461779), (false, 4284838786, 1431584891), (true, 3583390059, 2863278175), (true, 3108708053, 2720170579), (true, 1136282929, 2323783919), (true, 2271561426, 537561744), (false, 1603931556, 1075123232), (false, 2879518328, 290799944), (false, 867652863, 1145390131), (false, 3287534235, 84231446), (true, 2270635322, 2685053552), (true, 2537101280, 2150244936), (true, 388972965, 2183793377), (true, 3037125989, 36309163)]),
       (257, 817183328, 2223601700, 411152097, [(true, 2, 0), (true, 8, 0), (true, 128, 0), (true, 32768, 0), (true, 2147483648, 0), (true, 2147493994, 2147483746), (true, 2290090210, 2147483746), (true, 3806462050, 2155905122), (false, 120193878, 1409569850), (false, 260519744, 1377348), (false, 1004887937, 5586965), (false, 4076489179, 88429586), (false, 3530273367, 1426347386), (false, 2468312717, 1359221880), (false, 2479206309, 1090847076), (false, 3266923697, 1090867232), (true, 116255002, 2684914424), (true, 3061215522, 2664610), (true, 378879665, 2317888077), (true, 2655230445, 36209187), (true, 4103219119, 2192056425), (true, 2464785611, 2854257269), (true, 2222252847, 2181605601), (true, 817183328, 2149591618)]),
       (65537, 3257156005, 1748558244, 785286341, [(true, 2, 0), (true, 8, 0), (true, 128, 0), (true, 32768, 0), (true, 2147483648, 0), (true, 2147493994, 2147483746), (true, 2290090210, 2147483746), (true, 3806462050, 2155905122), (true, 240387756, 2819139700), (true, 2084157952, 11018784), (true, 4071606569, 715131549), (true, 617545033, 2852686039), (true, 2591587860, 136356014), (true, 1142901263, 2189961955), (true, 2552888656, 538968754), (true, 3257156005, 2189428961)])]
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (by norm_num [List.all_cons, Bool.and_eq_true]) ?_ ?_
    all_goals dsimp only [checkedPower, exponent, lastValue, chain, relation, multiply, bands]; decide +kernel
  · refine evaluate 64 18446744073709551643
      [(true, 2, 0), (true, 8, 0), (true, 128, 0), (true, 32768, 0), (true, 2147483648, 0), (true, 9223372036854775808, 0), (true, 9223372036854775983, 9223372036854775821), (true, 9223372036854810629, 9223372036854775821), (true, 9223372039010648205, 9223372036854775821), (true, 140737488388109, 9223372036854775821), (true, 55834575010, 2147483648), (true, 34526, 162), (true, 2150146728, 0), (true, 9223381384985872512, 0), (true, 36029349141217455, 9223372036863197197), (true, 9272771591053052074, 140737488388096), (true, 9227126463198515455, 9223522302728112133), (true, 156645908148787, 9223372733212559375), (true, 12261764870545049476, 2158504490), (true, 6735378842073060993, 9838122768355821735), (true, 6374750194753722401, 2495603875489915561), (true, 17369123318568553367, 2486033356475760683), (true, 11825335418940938910, 12250354531256403980), (true, 6587247703137761201, 9808842874633758863), (true, 15235595991680594679, 2488846310846277643), (true, 15920115435552407550, 11676189696838509100), (true, 8125641633254863556, 11718551680707495940), (true, 866594703584829667, 3026595008928022537), (true, 10108939826275140946, 45036170757415048), (true, 11989644312490856223, 9268443801759386149), (true, 8185741199507849565, 9811135814328035973), (true, 12551833100100911759, 3027125396593188867), (true, 15902894404188499691, 9847131588985522695), (true, 15764116920004003176, 11718517998064503342), (true, 15708099570620497460, 11711786899539534348), (true, 6427235468615442420, 11710109620319167020), (true, 6466725390397673827, 2486560973872202377), (true, 17380490549699652479, 2486702399102659211), (true, 9517872802142231582, 12250364977294082572), (true, 703182986611669727, 9232381607470999557), (true, 2718734849381649476, 36767703362570762), (true, 8318643283806268960, 586183221050911232), (true, 10118924330299557909, 3029279890122910379), (true, 2766112712879518861, 9268452711662092813), (true, 17956151807571811276, 587763774956544650), (true, 12365985855196927514, 12286393737159944358), (true, 6287931963967650335, 9838819962346046117), (true, 9019973709012069567, 2461815373809361067), (true, 12129556078807213159, 3072027388369445027), (true, 6306024522585090131, 9835899109732035247), (true, 9160606164470208839, 2461920927465252899), (true, 40066435683500881, 3074278500317306913), (true, 1596611067826106, 141459621677608), (true, 12288779479627248102, 148321075850), (true, 18410062016642449001, 9838254709742936583), (true, 37481060693504214, 12297688610053989036), (true, 3075300309536240838, 140883659891210), (true, 18446698390282958224, 614891580792381992), (true, 3074412780315020396, 12297829382330264068), (true, 18446699919306190968, 614891468981012488), (true, 9223418768238116748, 12297829382330425892), (true, 12297782472124334095, 9223372036997939213), (true, 9223372034707292165, 9838263505835261965), (true, 1, 3074457345618258601)]
      [(3, 1858076378458151938, 1858076378458151938, 90441707712430421, [(true, 2, 0), (false, 4, 0), (true, 32, 0), (false, 1024, 0), (true, 2097152, 0), (false, 4398046511104, 0), (true, 56623104, 2097152), (false, 1429365116108800, 0), (true, 3668797554688, 146064539648), (false, 365095035034053340, 332052), (true, 240410548471636640, 9572356857004032), (false, 4983231460161116188, 1426152502591828), (true, 4744244927560792685, 2315422137766675107), (false, 12977174872011159626, 1153292127350899713), (true, 5577735636430933375, 9952957925413265541), (false, 11978056309670548770, 1175743242851909637), (true, 8870512220009982119, 9811103369648447501), (false, 9580854867404007525, 1532632640094818640), (true, 283172313511053403, 9232566324893354671), (false, 27333090561073285, 1500094638933312), (true, 144458462052347636, 43989097652386), (false, 5001551169862247328, 1125904289891600), (true, 7743719202701829493, 2315457697268375691), (false, 16134095663629651926, 1460596834175369493), (true, 14990400136725602578, 11721365881245696038), (false, 9084907874049376581, 5836665393044865031), (true, 2502479396378613473, 3073709082176815625), (false, 3278310103988839425, 289432435510562816), (true, 6079615500721804652, 622106602394257546), (false, 12660948147669634711, 1229501755109409045), (true, 8980538088000184925, 9847835407566381061), (false, 15308770099851454029, 1535802244288827476), (true, 9025546545411214670, 11682383658129432708), (false, 15365971086693523512, 1536026544463695876), (true, 18436822897148651354, 11682912102844080262), (false, 73602847640625433, 6148910271625708883), (true, 2888497718686628154, 563096697579560), (false, 7674217092863469891, 306245960072237397), (true, 10770255747030896017, 2920725096384077953), (false, 10284975553068631936, 4688551868149022791), (true, 2636129607266100217, 9270812160433889327), (false, 7539747033546575770, 292805517389157441), (true, 1523899303434289661, 2918482128635865739), (false, 6845236036137451414, 76847141133488405), (true, 8661698266377926533, 2497433640640882819), (false, 15318281316170197782, 1531229440661537877), (true, 6153913113235778674, 11682480516646996486), (false, 12590900751084468504, 1229786253693882708), (true, 6241392359340867991, 9847272913284268069), (false, 13537483124624848846, 1230680415736500289), (true, 4738027310139864785, 9982970369153304751), (false, 11532633803407155562, 1153290941877208401), (true, 8250739964050374057, 9799833476489421351), (false, 15163568353485845146, 1514405744522301505), (true, 8429364114987332836, 11675626747285602820), (false, 15269178436121023499, 1517806829287243777), (true, 17609702562285369574, 11676329882255665156), (false, 193879326829526857, 6129421100352078931), (true, 3095595981615055618, 2403535113161344), (false, 4520231837250186676, 307464207414068240), (true, 16733099453633052576, 768016061813008512), (false, 1986500647487271729, 6070857886861430871), (true, 1858076378458151938, 183101680670908928)]),
       (5, 6753221685647269129, 13279093613986655127, 2470453222175057391, [(true, 2, 0), (true, 8, 0), (false, 64, 0), (false, 4096, 0), (true, 33554432, 0), (true, 2251799813685248, 0), (false, 7421703487488, 274877906944), (false, 31158272, 1331200), (true, 741664247250944, 0), (true, 614742265454497112, 36641996936), (false, 1695209234734939115, 18085042131587345), (false, 775130197547892574, 78039024284291329), (true, 12537001131179822224, 38456530000978088), (true, 17615980313972881911, 9845619340227904133), (false, 572385715309389091, 6129422458551291906), (false, 4739272290175120857, 6004438369128468), (true, 13842492915490533145, 2306582027596071041), (true, 13871847693897305998, 11529217829886929444), (false, 8455439506674631074, 5764677910116259138), (false, 9493498753804115715, 1518013332634801237), (true, 12169678962202302099, 9226339251663708687), (true, 17847407213643894547, 9836046347751948431), (false, 542118931229881903, 6130881596464828502), (false, 4954123332599001826, 5981417701118021), (true, 4849497804619816645, 2315026132512057507), (true, 7658167510715674113, 2308693633366261929), (false, 11523011428416975302, 1460309861825007637), (false, 11029696507194194569, 4707761625062527251), (true, 13383781749761052059, 9404081180095578255), (true, 4736030129335515051, 9980692146332140071), (false, 11825872944594744153, 1153279126401192020), (false, 13303924860188256192, 4904421443036532807), (true, 4721276808310060623, 9980126316432853165), (true, 7501028808047771839, 2306546843263175339), (false, 14970345159955071973, 1459167657952630032), (false, 7349999157695252967, 5788620861569319234), (true, 3538319141024286047, 2893562761290326155), (true, 17194375590543073860, 721141675753766922), (false, 5645975784458735702, 6076553627420398930), (false, 16291961861482157576, 1176584387483992148), (true, 13470997692184657978, 12107930349256878758), (true, 4717150064516401577, 9982415527592722471), (false, 17680995585741177905, 1153226156373464400), (false, 4823281833483465308, 6129699625671938131), (true, 14039441887863849435, 2308280259451166753), (true, 13861647657052316390, 11531645138609111044), (false, 8160990201683069433, 5764626575862858051), (false, 9736465841236211841, 1513508547399323968), (true, 650412515276143405, 9235196909272957581), (true, 10357861010334771266, 36591921095281312), (false, 10610728455063578357, 4635687619601450263), (false, 9972857463710343756, 4685168580944269395), (true, 12671927713076749239, 9261696788268711973), (true, 17736012934613873235, 9847862251112497839), (false, 1340234834950776819, 6130529409414811714), (false, 827128078216238258, 73255241729971525), (true, 12632352266407194960, 38890312547992200), (true, 6245875499889307641, 9847719449849899567), (false, 18149135383924833834, 1230683714209727569), (false, 339314029946848734, 6144406688982373702), (true, 12233269549184699558, 9159078603399338), (true, 6753221685647269129, 9836600604567446055)]),
       (17, 934417933708345563, 88670320258251612, 3893024257712143, [(true, 2, 0), (true, 8, 0), (true, 128, 0), (true, 32768, 0), (false, 1073741824, 0), (false, 1152921504606846976, 0), (false, 1945555039024054272, 72057594037927936), (false, 2141180147837960192, 91479367430963200), (true, 4096988742676381696, 189866047296241664), (true, 16397284557568314936, 756783451669168296), (true, 12883440346528595156, 12108632009908824236), (true, 5502357835101356655, 9946376291758410413), (false, 11971056134035252030, 1175458538312503377), (false, 17999049644792178958, 4905550297617662982), (false, 6110368521546413774, 6143279607169683526), (false, 18133241910698190584, 1229571003135643716), (true, 9358888601177629748, 12288784238784424460), (true, 2889815726003302671, 9224119714056929933), (true, 6172354125460813092, 612492334776451626), (true, 18265286746424954883, 2459678432024994473), (false, 5002322587161575919, 6147718352720707606), (false, 17649500154884868153, 1157728867155268612), (false, 284318660805990683, 6129491817996243974), (false, 5773639088123718213, 1500850573021440), (true, 6097997731130832313, 2449966993418750081), (true, 16127198964082528943, 2459114930830346243), (true, 14997240368184985798, 11721357632760971268), (true, 8944283063646812964, 11673339033058576420), (false, 9598693700748772119, 1535731871336628309), (false, 9276046253884316239, 4616476663943856390), (false, 10467175751356451512, 4611762181149840451), (false, 14937230767959529837, 4684042698217247747), (true, 17054372478629103640, 11577101571504212646), (true, 1605532020783822772, 12150862024559175820), (true, 10742001702566384374, 155409554768175778), (true, 3881597435267773023, 9377059616648759301), (false, 7397277944650245694, 365162466097762385), (false, 15699530505333446804, 1446856422301172032), (false, 3208881070711777873, 5855050417487302919), (false, 7652414838927637418, 310819017999782161), (true, 11491186187456768165, 2920595390546354179), (true, 11144026633947481581, 9415384703036336685), (true, 13357662386041159221, 9405917537889290405), (true, 7140415565801644003, 9980577840599009415), (false, 15593444141465942046, 1442560446711464961), (false, 7534953760740305829, 5854701596012990743), (false, 15763600732378596822, 1459237752896765973), (false, 4372767040240876693, 5855893398972862791), (true, 6973635062753595202, 765762200546585120), (true, 10965820371697859397, 2882479864338712611), (true, 11070541345736729347, 9403525540277288999), (true, 13335704236759936587, 9404228540551432711), (false, 12811155757958806980, 4990270967335883079), (false, 13121633050386294417, 4972343716872458311), (false, 16329222712584433963, 4977604867172681046), (false, 6641557631996314280, 6054035615246270531), (true, 8856607681970768885, 2495003584519875211), (true, 10087666430596238049, 3064884816997687305), (true, 10187180005000642125, 9262403224355866797), (true, 934417933708345563, 9269014963681757871)]),
       (257, 6259950186334376129, 17062698742014672638, 4022448306746094151, [(true, 2, 0), (true, 8, 0), (true, 128, 0), (true, 32768, 0), (true, 2147483648, 0), (true, 9223372036854775808, 0), (true, 9223372036854775983, 9223372036854775821), (true, 9223372036854810629, 9223372036854775821), (false, 13835058056360099915, 4611686018427387910), (false, 6917546619827130372, 5764607523034234887), (false, 15852670688780353547, 1441151880775335937), (false, 7868914448923099140, 5859183115209015303), (false, 15810861415100579851, 1463956920149737473), (false, 7905746674450609924, 5856109177404146951), (false, 10050318714223441623, 1464027307437212949), (false, 14048561813064617288, 4631131162148159827), (true, 14003573154494000564, 11531653936807182476), (true, 16199998851856285484, 11531504403369067044), (true, 11143697931309953068, 12105853930699883172), (true, 13510782506780650327, 9405917527724788357), (true, 4712324870270884331, 9982838436505191047), (true, 16725579547643685031, 2306450087817543683), (true, 13054416880880094150, 12141707490366761604), (true, 14230917241974333543, 9953527508840786605), (false, 8426113191624343295, 5769416048450556182), (false, 10589962743355204133, 1517805799563399248), (false, 10033763316657226832, 4684963061076131847), (false, 15489626251543104045, 4631113654468886787), (false, 7755012294843499644, 5842388161079083011), (false, 16043379140506339467, 1460645487766159681), (false, 2909041589022223219, 5860383855998931202), (false, 3158690311495552990, 306263828567512129), (true, 17816484055161149936, 615482568831140488), (true, 550917475208425946, 12261648122570252934), (true, 2381130819332677936, 11971629169016872), (true, 17923778717675082454, 577024295675536034), (true, 9441773188340007204, 12285972237636509732), (true, 598593371972789903, 9226186969838029325), (true, 1126265079727325354, 36064705227423744), (true, 2595017038785196166, 48000288759481002), (false, 8783238042965782547, 292733997543589205), (false, 10780590433868302274, 1531597776265155861), (false, 11455074362790071365, 4688600499212080135), (false, 9892809175183578955, 4707481244970063110), (false, 10848035612234666456, 4629999776442695699), (false, 10348927729312353217, 4689443778523845703), (false, 15426110064449967963, 4635683221824361734), (false, 9141563848451407107, 5842295785916535122), (true, 2458669077384804607, 3073885562928277515), (true, 8852555409678609060, 578715475547531946), (true, 9473033605397112885, 3064878253614303915), (true, 785751923792335491, 9226233140769628839), (true, 422266354773421490, 38465497332845096), (true, 862573781629307622, 9748957454532618), (true, 12486372504028562856, 39031014232170624), (true, 6259950186334376129, 9845467471660877831)]),
       (641, 7779978215417873058, 6878206139421252571, 2169929774144769700, [(true, 2, 0), (true, 8, 0), (false, 64, 0), (false, 4096, 0), (true, 33554432, 0), (true, 2251799813685248, 0), (false, 7421703487488, 274877906944), (false, 31158272, 1331200), (false, 370832123625472, 0), (true, 153685566363624278, 9160499234), (true, 2517744163555561342, 2260630266448418), (true, 15012202378562382320, 578899471812307592), (true, 18170756862725007674, 11673367789349404710), (false, 28199878090168517, 6147418186117873991), (true, 11539237407358712012, 44118049458186), (true, 18023503466788146575, 9799841630390984845), (false, 48757091473971919, 6144040189976138822), (false, 6149641648998841173, 75114771124480), (false, 13739051797956841741, 1229782956554589524), (false, 11551731855768840976, 4995692946922950919), (false, 13566235451271814125, 4899934353268954179), (false, 12781674114376263099, 4994509649085796374), (false, 13190719059879418216, 4972277459262133251), (true, 14343415190391100335, 9955770650536837773), (true, 5263586565831700496, 11541037716655309478), (true, 7860653167533373869, 2342435443382944387), (true, 3914786640680795407, 2927905080850524291), (true, 14968100261656620540, 731872460326210082), (true, 16432308167853118202, 11577218083641272326), (true, 1252147369269413764, 12114683590877514276), (true, 11429910066283625334, 144722120644110370), (true, 3476658674257064401, 9414918687842404399), (false, 2526626407823178929, 360293833910797328), (false, 4333324053496131505, 289638850882507024), (true, 6945386695125100898, 765620775706828832), (true, 3470921799577998237, 2882347779202492459), (false, 3694476400150069537, 360292664672802128), (false, 8242345632324104925, 361713010613699860), (true, 3338064937220306103, 3028714766546929835), (true, 9086958808615604772, 623785974903612074), (true, 11536026967193564013, 3073709537990060067), (false, 17961562390662465996, 4899917769052853267), (false, 1503820422458456737, 6143209027888304407), (false, 5666422559142507185, 76650616026318096), (false, 17535602372484461485, 1176640190988488772), (true, 307779687151503054, 12252643706586409476), (false, 5039797362426662984, 4521265180530004), (false, 16265052519128305756, 1157800039126422868), (true, 4184382385916090284, 12106391039309906468), (true, 16823370750287228992, 758858747652244128), (true, 4584384662368261762, 12142314276780540430), (true, 7641397096994770438, 768570353076306090), (true, 3841587427645904613, 2920584953371035811), (true, 14266695536909557140, 730183472993937538), (true, 7779978215417873058, 11538972808753184782)]),
       (65537, 2026190363967203278, 169927546495942853, 17506858425589918, [(true, 2, 0), (true, 8, 0), (true, 128, 0), (true, 32768, 0), (true, 2147483648, 0), (true, 9223372036854775808, 0), (true, 9223372036854775983, 9223372036854775821), (true, 9223372036854810629, 9223372036854775821), (true, 9223372039010648205, 9223372036854775821), (true, 140737488388109, 9223372036854775821), (true, 55834575010, 2147483648), (true, 34526, 162), (true, 2150146728, 0), (true, 9223381384985872512, 0), (true, 36029349141217455, 9223372036863197197), (true, 9272771591053052074, 140737488388096), (false, 13836935268454033522, 4611761151364056066), (false, 2305862589952212549, 5764607610078957831), (false, 4131020304175097613, 288230376168575060), (false, 6957704021784009441, 378602604379308304), (false, 11048036110380782337, 1441222611442095360), (false, 11014396488249292615, 4702058195903058002), (false, 10143929262081728584, 4701847364906059091), (false, 15521217246677174957, 4634292063750411331), (false, 4312069708791884235, 5842598168067330374), (false, 2424478959916259118, 379798895297839185), (false, 4330396582168917476, 288586691290353680), (false, 3490387098519200791, 382807343861089621), (false, 3626688616775211641, 360311060223246596), (false, 2462619771810090993, 361432631605461264), (false, 3182121027457317229, 289361019133051908), (false, 7742038277098398358, 310753051579516181), (true, 13819056402066206571, 2921193496560312457), (true, 13871343205798092101, 9991974825660809773), (true, 5334375927601494808, 11529355786383919142), (true, 16677394170408557005, 2344123788583012387), (true, 3676534277026740430, 12117543961242011652), (true, 16638137442702143088, 723390838467471880), (true, 10454565298279346484, 12117119689348522636), (true, 3896800843627850369, 9368052545740245671), (true, 8005321385189303170, 731837276080474752), (true, 1597716869343557885, 2930157258528663563), (true, 4015086932901931308, 155383670608887850), (true, 4972478849236428280, 732550172468322440), (true, 7166537877424996291, 2315413169705191561), (true, 1787838675202753407, 2885164830501636747), (true, 1235365684474725500, 180320639392063650), (true, 2026190363967203278, 144687074382479498)]),
       (6700417, 69034349764540817, 13712154023323248779, 31229521417174871, [(true, 2, 0), (false, 4, 0), (true, 32, 0), (false, 1024, 0), (false, 1048576, 0), (false, 1099511627776, 0), (false, 1769472, 65536), (false, 1395864371200, 0), (false, 1749419, 69649), (false, 1392727114821, 0), (true, 2315413167550055234, 139296), (true, 14988220327703224528, 576469582756184072), (true, 15996786455491289562, 11673330236871191174), (true, 8805137778939470258, 11720618030231748646), (true, 277233553980940197, 3064710576036382851), (true, 11736513695949326074, 2993423236213256), (true, 6554630823350282655, 9802269307638513701), (true, 15806666150837387953, 2488425885221781505), (true, 8351919345915834966, 11712211853679133356), (true, 10252510146753435987, 3029418600563222561), (true, 1060966642988709669, 9270695567246919821), (true, 2753893685143373178, 47440087585816712), (true, 18129492098565621510, 587730929570187818), (true, 3152972240194895986, 12288778022322044934), (true, 15558470632917411048, 615480231729987744), (true, 6848318466046628716, 11685337487928492676), (true, 8082878837150412909, 2497809527490093731), (true, 9550010875068132311, 3026428433017744011), (true, 2985619513454219229, 9232520524060434565), (true, 15390803841133607572, 613097209895979010), (true, 6769929685099678786, 11683043500297322670), (true, 6543875676375545373, 2495744105635252395), (false, 16783560468053995857, 1244208458577743872), (true, 13235724490548147288, 12141889906195177990), (false, 12074620434524055146, 4977960091858833494), (true, 15249642109578593833, 9811797685572346023), (true, 8377108833218422510, 11676294528274303492), (true, 1144969938178970419, 3035461342522770049), (true, 9694755075876601732, 48035509628305962), (true, 12375203333100091535, 9234772359842375693), (true, 9026313549350721747, 9838828766491746991), (true, 69034349764540817, 3072053125968831105)])]
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (by norm_num [List.all_cons, Bool.and_eq_true]) ?_ ?_
    all_goals dsimp only [checkedPower, exponent, lastValue, chain, relation, multiply, bands]; decide +kernel

/-- Every positive multiplier supported on the prime factors of `2^d-1` preserves a
five-term irreducible polynomial at each of the three certified seed degrees. -/
theorem pentanomials_in_certified_degrees {d t : ℕ} (hd : d ∈ ([16,32,64] : List ℕ))
    (ht : 0 < t) (hpr : ∀ q : ℕ, q.Prime → q ∣ t → q ∣ 2^d-1) :
    ∃ f : (ZMod 2)[X], f.natDegree = d*t ∧ f.support.card = 5 ∧ Irreducible f := by
  obtain ⟨f, hf, hw, hcy⟩ := seedFamily d hd
  have hpos : 0 < d := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    omega
  obtain ⟨hi, hdeg, hcard⟩ := SparseLift.lift_sparse hpos ht hpr f hcy hf
  exact ⟨_, hdeg, hcard.trans hw, hi⟩

-- Source: https://lefttosolve.com/p/oeis-a344142 (MycroftZhu, LTS team note 667253).
-- In prime degree the linear factors are the only proper-degree factors to exclude.
theorem primeDegreeFrobenius {f : (ZMod 2)[X]} {n : ℕ} (hn : n.Prime)
    (hd : f.natDegree = n) (hz : f.eval 0 ≠ 0) (ho : f.eval 1 ≠ 0) :
    Irreducible f ↔ f ∣ X ^ (2^n) - X := by
  constructor
  · intro hi
    simpa using (hi.natDegree_dvd_iff_dvd_X_pow_card_pow_sub_X (n := n)).mp (hd ▸ dvd_refl n)
  · intro h
    have hp : 0 < f.natDegree := hd ▸ hn.pos
    have hne : f ≠ 0 := by intro h0; simp [h0] at hp
    obtain ⟨g, hg, hgf⟩ := WfDvdMonoid.exists_irreducible_factor
      (not_isUnit_of_natDegree_pos f hp) hne
    have hh : g ∣ X ^ (Nat.card (ZMod 2)) ^ n - X := by simpa using hgf.trans h
    have hdvd := hg.natDegree_dvd_of_dvd_X_pow_card_pow_sub_X hh
    rcases (Nat.dvd_prime hn).mp hdvd with h1 | heq
    · obtain ⟨u, hu⟩ := hgf
      rcases eval_eq_zero_of_deg_one h1 with h0 | h0
      · exact (hz (by rw [hu, eval_mul, h0, zero_mul])).elim
      · exact (ho (by rw [hu, eval_mul, h0, zero_mul])).elim
    · apply (associated_of_dvd_of_natDegree_le hgf hne ?_).irreducible hg
      omega

/-- At prime degrees, find a weight-five factor of the binary Frobenius polynomial with
neither element of the base field as a root. -/
def H1 : Prop :=
  ∀ n : ℕ, 8 ≤ n → n.Prime →
    ∃ f : (ZMod 2)[X], f.natDegree = n ∧ f.support.card = 5 ∧
      f.eval 0 ≠ 0 ∧ f.eval 1 ≠ 0 ∧ f ∣ X ^ (2^n) - X

/-- At composite degrees outside the three seeds, construct a pentanomial directly when
no primitive five-term polynomial in a proper degree divisor yields the required lift. -/
def H2 : Prop :=
  ∀ n : ℕ, 8 ≤ n → ¬ n.Prime → n ∉ ([16,32,64] : List ℕ) →
    (¬ ∃ d t : ℕ, 4 ≤ d ∧ 1 < t ∧ n = d*t ∧ (∀ q : ℕ, q.Prime → q ∣ t → q ∣ 2^d-1) ∧
      ∃ f : (ZMod 2)[X], f.natDegree = d ∧ f.support.card = 5 ∧
        f ∣ cyclotomic (2^d-1) (ZMod 2)) →
    ∃ f : (ZMod 2)[X], f.natDegree = n ∧ f.support.card = 5 ∧ Irreducible f

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a344142.main := by
  intro h1 h2 n hn
  by_cases hs : n < 8
  · interval_cases n <;> first | exact solve_four | exact solve_five | exact solve_six | exact solve_seven
  by_cases prime : n.Prime
  · obtain ⟨f, hd, hw, hz, ho, hpow⟩ := h1 n (by omega) prime
    exact ⟨f, hd, hw, (primeDegreeFrobenius prime hd hz ho).mpr hpow⟩
  have lift (d t : ℕ) (hd : 0 < d) (ht : 0 < t) (hdeg : n = d*t)
      (hpr : ∀ q : ℕ, q.Prime → q ∣ t → q ∣ 2^d-1)
      (seed : ∃ f : (ZMod 2)[X], f.natDegree = d ∧ f.support.card = 5 ∧
        f ∣ cyclotomic (2^d-1) (ZMod 2)) :
      ∃ f : (ZMod 2)[X], f.natDegree = n ∧ f.support.card = 5 ∧ Irreducible f := by
    obtain ⟨f, hfd, hfc, hcy⟩ := seed
    obtain ⟨hi, hg, hw⟩ := SparseLift.lift_sparse hd ht hpr f hcy hfd
    exact ⟨_, hg.trans hdeg.symm, hw.trans hfc, hi⟩
  by_cases seed : n ∈ ([16,32,64] : List ℕ)
  · simpa only [Nat.mul_one] using pentanomials_in_certified_degrees (t := 1) seed
      (by decide) (fun q hq h => (hq.not_dvd_one h).elim)
  by_cases proper : ∃ d t : ℕ, 4 ≤ d ∧ 1 < t ∧ n = d*t ∧
      (∀ q : ℕ, q.Prime → q ∣ t → q ∣ 2^d-1) ∧ ∃ f : (ZMod 2)[X],
        f.natDegree = d ∧ f.support.card = 5 ∧ f ∣ cyclotomic (2^d-1) (ZMod 2)
  · obtain ⟨d, t, hd, ht, hdeg, hpr, good⟩ := proper
    exact lift d t (by omega) (by omega) hdeg hpr good
  exact h2 n (by omega) prime seed proper

end OMA.R_oeis_a344142_R2
