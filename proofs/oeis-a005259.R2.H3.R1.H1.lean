import OMAReductions.R_oeis_a005259_R2_H3_R1

open Polynomial Finset
namespace AperyArithmetic

private theorem off_prime (p n i : ℕ) [Fact p.Prime] (hi : ¬p ∣ i) :
    p ∣ (p*n).choose i := by
  have h := Choose.choose_modEq_choose_mod_mul_choose_div_nat (p:=p) (n:=p*n) (k:=i)
  have hz : (0:ℕ).choose (i%p) = 0 :=
    Nat.choose_eq_zero_of_lt (Nat.pos_of_ne_zero (by simpa [Nat.dvd_iff_mod_eq_zero] using hi))
  apply Nat.modEq_zero_iff_dvd.mp
  simpa [hz] using h

/-- Simultaneously multiplying the two entries of a binomial coefficient by
    a prime preserves it modulo the square of that prime. -/
theorem binomial_prime_square (p n k : ℕ) [hp : Fact p.Prime] :
    ((p*n).choose (p*k) : ZMod (p^2)) = (n.choose k : ZMod (p^2)) := by
  have hp0 := hp.out.pos
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => simp
    | succ k => simp [Nat.choose_eq_zero_of_lt (Nat.mul_pos hp0 (Nat.succ_pos k))]
  | succ n ih =>
    cases k with
    | zero => simp
    | succ k =>
      let t := p*(k+1)
      have ht : p ≤ t := by dsimp [t]; rw [Nat.mul_succ]; omega
      have hsum (i : ℕ) (hi : i ∈ range (t+1)) :
          ((p.choose i : ℕ) : ZMod (p^2)) * ((p*n).choose (t-i) : ZMod (p^2)) =
           (if i=0 then ((p*n).choose t : ZMod (p^2)) else 0) +
           (if i=p then ((p*n).choose (p*k) : ZMod (p^2)) else 0) := by
        by_cases hz : i=0
        · subst i; simp [Ne.symm hp0.ne']
        by_cases heq : i=p
        · subst i; simp [hp0.ne',t,Nat.mul_succ]
        simp only [if_neg hz, if_neg heq, add_zero]
        by_cases hgt : p < i
        · simp [Nat.choose_eq_zero_of_lt hgt]
        have ho : ¬p ∣ i := fun h => heq (le_antisymm (by omega) (Nat.le_of_dvd (by omega) h))
        have hji : ¬p ∣ t-i := by
          intro h
          have hit : i ≤ t := by simpa using hi
          have hsumt : p ∣ i + (t-i) := by rw [Nat.add_sub_of_le hit]; exact dvd_mul_right ..
          exact ho ((Nat.dvd_add_iff_left h).mpr hsumt)
        have hdiv : p^2 ∣ p.choose i * (p*n).choose (t-i) := by
          rw [sq]
          exact Nat.mul_dvd_mul (by simpa using off_prime p 1 i ho) (off_prime p n (t-i) hji)
        exact_mod_cast (ZMod.natCast_eq_zero_iff ..).mpr hdiv
      rw [Nat.mul_succ p n, add_comm (p*n) p, Nat.add_choose_eq,
          Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Nat.cast_sum]
      change (∑ i ∈ range (t+1), ((p.choose i * (p*n).choose (t-i) : ℕ) : ZMod (p^2))) = _
      simp only [Nat.cast_mul]
      rw [sum_congr rfl hsum, sum_add_distrib]
      simp [sum_ite_eq', mem_range, Nat.lt_succ_of_le ht, t, ih, Nat.choose_succ_succ]; ring

private theorem apery_coef_step {p : ℕ} [Fact p.Prime] (n k : ℕ) :
    ((((p*n).choose (p*k) ^ 2 * (p*n+p*k).choose (p*k) ^ 2 : ℕ) : ZMod (p^2))) =
    (((n.choose k ^ 2 * (n+k).choose k ^ 2 : ℕ) : ZMod (p^2))) := by
  rw [← Nat.mul_add]
  push_cast
  rw [binomial_prime_square p n k, binomial_prime_square p (n+k) k]

private theorem apery_coef_pow_step {p : ℕ} [Fact p.Prime] (n k a : ℕ) :
    ((((p^a*n).choose (p^a*k) ^ 2 * (p^a*n+p^a*k).choose (p^a*k) ^ 2 : ℕ)
      : ZMod (p^2))) =
    (((n.choose k ^ 2 * (n+k).choose k ^ 2 : ℕ) : ZMod (p^2))) := by
  induction a with
  | zero => simp
  | succ a ih =>
    simp only [pow_succ' p a, Nat.mul_assoc]; rw [apery_coef_step, ih]

private theorem apery_coef_pow_off {p : ℕ} [Fact p.Prime] (n k a : ℕ) (hk : ¬p^a ∣ k) :
    ((((p^a*n).choose k ^ 2 * (p^a*n+k).choose k ^ 2 : ℕ) : ZMod (p^2))) = 0 := by
  induction a generalizing k with
  | zero => simp at hk
  | succ a ih =>
    simp only [pow_succ' p a, Nat.mul_assoc]
    by_cases h : p ∣ k
    · obtain ⟨j,rfl⟩ := h
      rw [apery_coef_step]
      apply ih
      exact fun hd => hk (by rw [pow_succ']; exact Nat.mul_dvd_mul_left p hd)
    · obtain ⟨s,hs⟩ := off_prime p (p^a*n) k h
      apply (ZMod.natCast_eq_zero_iff ..).mpr
      rw [hs]
      exact ⟨s^2 * (p*(p^a*n)+k).choose k ^ 2, by ring⟩

/-- Scaling degree three by a prime power scales the exponents of the four
    surviving Apéry coefficients modulo the square of that prime. -/
theorem integral_tower (p a : ℕ) [hp : Fact p.Prime] (F : ℤ[X])
    (hc : ∀ k : ℕ, F.coeff k = ((((3*p^a).choose k)^2 * ((3*p^a+k).choose k)^2 : ℕ) : ℤ)) :
    F.map (Int.castRingHom (ZMod (p^2))) =
      1 + 144*X^(p^a) + 900*X^(2*p^a) + 400*X^(3*p^a) := by
  ext k
  rw [coeff_map, hc, eq_intCast]
  push_cast
  have h0 : 0 < p^a := pow_pos hp.out.pos _
  have hn : 3*p^a = p^a*3 := Nat.mul_comm _ _
  by_cases h : p^a ∣ k
  · obtain ⟨j,rfl⟩ := h
    have hdiag := apery_coef_pow_step (p:=p) 3 j a
    push_cast at hdiag
    rw [hn, hdiag]
    rcases j with _ | j
    · simp [coeff_one, coeff_X_pow, hp.out.ne_zero, Ne.symm h0.ne']
    rcases j with _ | j
    · simp [coeff_one, coeff_X_pow, Nat.choose, hp.out.ne_zero]
      norm_num
    rcases j with _ | j
    · simp [coeff_one, coeff_X_pow, Nat.choose, hp.out.ne_zero]
      split_ifs <;> first | omega | norm_num
    rcases j with _ | j
    · simp [coeff_one, coeff_X_pow, Nat.choose, hp.out.ne_zero]
      split_ifs <;> first | omega | norm_num
    · have ht : 3 < j.succ.succ.succ.succ := by omega
      have hb : p^a*3 < p^a*j.succ.succ.succ.succ := Nat.mul_lt_mul_of_pos_left ht h0
      have hk2 : p^a*(j+1+1+1+1) ≠ 2*p^a := by
        intro he
        change p^a*3 < p^a*(j+1+1+1+1) at hb
        rw [he] at hb
        omega
      simp [Nat.choose_eq_zero_of_lt ht, coeff_one, coeff_X_pow, hp.out.ne_zero, hk2]
  · have hz := apery_coef_pow_off (p:=p) 3 k a h
    push_cast at hz
    rw [hn, hz]
    have hk0 : k ≠ 0 := by rintro rfl; exact h (dvd_zero _)
    have hk1 : k ≠ p^a := by rintro rfl; exact h (dvd_refl _)
    have hk2 : k ≠ p^a*2 := by rintro rfl; exact h (dvd_mul_right ..)
    have hk3 : k ≠ p^a*3 := by rintro rfl; exact h (dvd_mul_right ..)
    simp [coeff_one, coeff_X_pow, hk0, hk1, hk2, hk3, mul_comm 2 (p^a)]

end AperyArithmetic

open Polynomial
open scoped BigOperators
namespace AperyPolynomial

noncomputable def ap (R : Type*) [CommSemiring R] (n : ℕ) : R[X] :=
  ∑ k ∈ Finset.range (n+1), monomial k (((n.choose k : R)*((n+k).choose k : R))^2)

theorem ap_coeff {R : Type*} [CommSemiring R] (n k : ℕ) :
    (ap R n).coeff k = (((n.choose k : R)*((n+k).choose k : R))^2) := by
  classical
  rw [ap,finsetSum_coeff]
  simp_rw [coeff_monomial]
  by_cases h : k ≤ n
  · simp [h,Finset.mem_range]
  · simp [Nat.choose_eq_zero_of_lt (lt_of_not_ge h),Finset.mem_range,show ¬k<n+1 by omega]

theorem ap_map {R S : Type*} [CommSemiring R] [CommSemiring S] (f : R →+* S) (n : ℕ) :
    (ap R n).map f = ap S n := by
  ext k
  simp [coeff_map,ap_coeff]


theorem ap_three {R : Type*} [CommRing R] :
    ap R 3 = 1+144*X+900*X^2+400*X^3 := by
  norm_num [ap,Finset.sum_range_succ,← C_mul_X_pow_eq_monomial,Nat.choose]

theorem ap_primitive (n : ℕ) : (ap ℤ n).IsPrimitive := by
  apply isPrimitive_iff_isUnit_of_C_dvd.mpr
  intro c h
  apply isUnit_iff_dvd_one.mpr
  simpa [ap_coeff] using (C_dvd_iff_dvd_coeff c _).mp h 0

theorem ap_deg (n : ℕ) : (ap ℤ n).natDegree = n := by
  apply natDegree_eq_of_le_of_coeff_ne_zero
  · exact natDegree_le_iff_coeff_eq_zero.mpr (fun k hk => by simp [ap_coeff,Nat.choose_eq_zero_of_lt hk])
  · rw [ap_coeff]
    have h := Nat.choose_pos (show n≤n+n by omega)
    rw [Nat.choose_self,Nat.cast_one,one_mul]
    exact pow_ne_zero _ (by exact_mod_cast h.ne')


theorem ap_coeff_int (n k : ℕ) :
    (ap ℤ n).coeff k = (((n.choose k)^2 * ((n+k).choose k)^2 : ℕ) : ℤ) := by
  simp [ap_coeff, mul_pow]


end AperyPolynomial

open Polynomial
open scoped BigOperators

namespace AperyPrime

open AperyPolynomial (ap ap_coeff ap_coeff_int ap_deg ap_primitive ap_map ap_three)

/-- The Apéry polynomial of degree three times a prime power is a cubic dilation modulo the square. -/
theorem ap_dilate (p r : ℕ) [Fact p.Prime] :
    ap (ZMod (p^2)) (3*p^r) = expand (ZMod (p^2)) (p^r) (ap (ZMod (p^2)) 3) := by
  have h := AperyArithmetic.integral_tower p r _ (ap_coeff_int (3*p^r))
  rw [ap_map] at h
  rw [h, ap_three]
  simp only [map_add, map_mul, map_pow, map_one, map_ofNat, expand_X]
  rw [← pow_mul, ← pow_mul]
  congr 3 <;> ring

theorem ap_residue (p r : ℕ) [Fact p.Prime] :
    ap (ZMod p) (3*p^r) = ap (ZMod p) 3 ^ (p^r) := by
  let red := ZMod.castHom (show p ∣ p^2 by exact dvd_pow_self p (by decide)) (ZMod p)
  have h := congrArg (Polynomial.map red) (ap_dilate p r)
  rw [ap_map, map_expand, ap_map] at h
  rw [h]
  clear h
  induction r with
  | zero => simp
  | succ r ih =>
    rw [pow_succ, ← expand_expand, ZMod.expand_card, map_pow, ih, pow_mul]

private theorem quotient_to_square (p : ℕ) {g : ℤ[X]}
    (hg : g.map (Ideal.Quotient.mk ((RingHom.ker (algebraMap ℤ (ZMod p)))^2)) = 0) :
    g.map (Int.castRingHom (ZMod (p^2))) = 0 := by
  have ker_eq : (RingHom.ker (algebraMap ℤ (ZMod p)))^2 = RingHom.ker (Int.castRingHom (ZMod (p^2))) := by
    change (RingHom.ker (Int.castRingHom (ZMod p)))^2 = _
    rw [ZMod.ker_intCastRingHom, ZMod.ker_intCastRingHom, Ideal.span_singleton_pow, Nat.cast_pow]
  ext k
  rw [coeff_map, coeff_zero]
  apply RingHom.mem_ker.mp
  rw [← ker_eq]
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  rw [← coeff_map, hg, coeff_zero]

/-- A single obstruction to divisibility by the monic cubic lift decides a tower member. -/
theorem family_of_lift (p r : ℕ) [hp : Fact p.Prime] (q : ℤ[X]) (c : ZMod p)
    (hm : q.Monic) (hd : q.natDegree = 3) (hc : c ≠ 0)
    (hi : Irreducible (q.map (algebraMap ℤ (ZMod p))))
    (hs : ap (ZMod p) 3 = C c * q.map (algebraMap ℤ (ZMod p)))
    (hob : ¬ q.map (Int.castRingHom (ZMod (p^2))) ∣ expand (ZMod (p^2)) (p^r) (ap (ZMod (p^2)) 3)) :
    Irreducible (OMA.S_oeis_a005259.aperyPoly (3*p^r)) := by
  let n := 3*p^r
  have hj : ap (ZMod p) n = C (c^(p^r)) * (q.map (algebraMap ℤ (ZMod p)))^(p^r) := by
    rw [ap_residue p r, hs, mul_pow, map_pow]
  have hn : (ap (ZMod p) n).natDegree = n := by
    rw [hj, natDegree_C_mul (pow_ne_zero _ hc), natDegree_pow, hm.natDegree_map, hd]
    exact Nat.mul_comm _ _
  have lc : algebraMap ℤ (ZMod p) (ap ℤ n).leadingCoeff = c^(p^r) := by
    rw [← coeff_natDegree, ap_deg, ← coeff_map, ap_map]
    calc
      _ = (ap (ZMod p) n).leadingCoeff := (congrArg (ap (ZMod p) n).coeff hn.symm).trans coeff_natDegree
      _ = _ := by rw [hj,leadingCoeff_mul, leadingCoeff_C, ((hm.map _).pow _).leadingCoeff, mul_one]
  have integral : Irreducible (ap ℤ n) := by
    apply generalizedEisenstein (K := ZMod p) (q := q) (p := p^r)
    · exact hi
    · exact hm
    · exact ap_primitive _
    · rw [ap_deg]
      exact Nat.mul_pos (by decide) (pow_pos hp.out.pos _)
    · rw [lc]
      exact pow_ne_zero _ hc
    · rw [ap_map, hj, lc]
    · intro h
      have z := quotient_to_square p h
      rw [map_modByMonic _ hm, ap_map] at z
      apply hob
      rw [← ap_dilate]
      exact (modByMonic_eq_zero_iff_dvd (hm.map _)).mp z
  have rational := (IsPrimitive.Int.irreducible_iff_irreducible_map_cast (ap_primitive n)).mp integral
  rw [ap_map] at rational
  simpa only [OMA.S_oeis_a005259.aperyPoly,ap,C_mul_X_pow_eq_monomial,mul_pow,n] using rational


end AperyPrime

open Polynomial
namespace AperyPrime

private abbrev redZ (m : ℕ) := Int.castRingHom (ZMod m)

private theorem all_coeff_dvd (m : ℕ) (F : ℤ[X]) :
    F.map (redZ m) = 0 ↔ ∀ k, (m : ℤ) ∣ F.coeff k := by
  constructor
  · intro h k
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    simpa [redZ, coeff_map] using congrArg (fun z : (ZMod m)[X] => z.coeff k) h
  · intro h
    ext k
    rw [coeff_map, coeff_zero]
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr (h k)

private theorem divides_iff_remainder (m : ℕ) (q F : ℤ[X]) (hm : q.Monic) :
    q.map (redZ m) ∣ F.map (redZ m) ↔ ∀ k, (m : ℤ) ∣ (F %ₘ q).coeff k := by
  rw [← modByMonic_eq_zero_iff_dvd (hm.map _), ← map_modByMonic _ hm, all_coeff_dvd]

private theorem scale_divides_iff (p : ℕ) [hp : Fact p.Prime] (q F : ℤ[X]) (hm : q.Monic) :
    q.map (redZ (p^2)) ∣ (C (p : ℤ)* F).map (redZ (p^2)) ↔ q.map (redZ p) ∣ F.map (redZ p) := by
  rw [divides_iff_remainder _ _ _ hm, divides_iff_remainder _ _ _ hm, ← smul_eq_C_mul, smul_modByMonic]
  simp only [coeff_smul, smul_eq_mul, pow_two, Nat.cast_mul, mul_dvd_mul_iff_left (show (p : ℤ) ≠ 0 by exact_mod_cast hp.out.ne_zero)]

private theorem nil_lift (p : ℕ) [hp : Fact p.Prime] (q F : ℤ[X]) (hm : q.Monic)
    (h : q.map (redZ p) ∣ F.map (redZ p)) :
    q.map (redZ (p^2)) ∣ (F^p).map (redZ (p^2)) := by
  have hdiv := (C_dvd_iff_dvd_coeff (p:ℤ) (F %ₘ q)).2 ((divides_iff_remainder p q F hm).1 h)
  obtain ⟨g,hg⟩ := hdiv
  let π := Polynomial.mapRingHom (redZ (p^2))
  let ψ := AdjoinRoot.mk (q.map (redZ (p^2)))
  have hq : ψ (π q) = 0 := AdjoinRoot.mk_self
  have hf : ψ (π F) = ψ (π (C (p : ℤ))) * ψ (π g) := by
    have he := congrArg (fun t => ψ (π t)) (modByMonic_add_div F q)
    rw [hg] at he
    simpa only [map_add, map_mul, hq, zero_mul, add_zero] using he.symm
  have h0 : π (C (p : ℤ)) ^ 2 = 0 := by
    have hchar : ((p:ZMod (p^2))^2) = 0 := by
      rw [← Nat.cast_pow, ZMod.natCast_self]
    change ((C (p:ℤ)).map (redZ (p^2)))^2 = 0
    simpa [redZ, ← C_pow] using congrArg (C : ZMod (p^2) →+* (ZMod (p^2))[X]) hchar
  have hsq : (ψ (π F))^2 = 0 := by
    rw [hf, mul_pow, ← map_pow, h0, map_zero, zero_mul]
  have hpow : (ψ (π F))^p = 0 := by
    obtain ⟨r,hr⟩ := Nat.exists_eq_add_of_le hp.out.two_le
    calc
      (ψ (π F))^p = (ψ (π F))^(2+r) := congrArg (fun j : ℕ => (ψ (π F))^j) hr
      _ = 0 := by rw [pow_add, hsq, zero_mul]
  apply AdjoinRoot.mk_eq_zero.mp
  change ψ (π (F^p)) = 0
  simpa only [map_pow] using hpow

private theorem expand_tower_mod (p r : ℕ) [Fact p.Prime] (F : ℤ[X]) :
    (expand ℤ (p^r) F).map (redZ p) = (F.map (redZ p))^(p^r) := by
  rw [map_expand]
  induction r with
  | zero => simp
  | succ r ih => rw [pow_succ, ← expand_expand, ZMod.expand_card, map_pow, ih, pow_mul]

/-- Failure of divisibility at the first dilation persists at every positive prime-power dilation. -/
theorem obstruction_propagates (p : ℕ) [hp : Fact p.Prime] (q F : ℤ[X]) (hm : q.Monic)
    (hirr : Irreducible (q.map (Int.castRingHom (ZMod p))))
    (hbase : q.map (Int.castRingHom (ZMod p)) ∣ F.map (Int.castRingHom (ZMod p)))
    (htest : ¬ q.map (Int.castRingHom (ZMod (p^2))) ∣ (expand ℤ p F).map (Int.castRingHom (ZMod (p^2))))
    (a : ℕ) :
    ¬ q.map (Int.castRingHom (ZMod (p^2))) ∣ (expand ℤ (p^(a+1)) F).map (Int.castRingHom (ZMod (p^2))) := by
  have hz : (expand ℤ p F - F^p).map (redZ p) = 0 := by
    rw [Polynomial.map_sub,map_expand,ZMod.expand_card,Polynomial.map_pow,sub_self]
  obtain ⟨D,hD⟩ := (C_dvd_iff_dvd_coeff (p:ℤ) (expand ℤ p F - F^p)).2 ((all_coeff_dvd _ _).1 hz)
  have hid : expand ℤ p F = F^p + C (p : ℤ) * D := by rw [← hD]; abel
  have notD : ¬ q.map (redZ p) ∣ D.map (redZ p) := by
    intro h
    apply htest
    rw [hid,Polynomial.map_add]
    exact dvd_add (nil_lift p q F hm hbase) ((scale_divides_iff p q D hm).2 h)
  have hr : q.map (redZ p) ∣ (expand ℤ (p^a) F).map (redZ p) := by
    rw [expand_tower_mod]
    exact hbase.trans (dvd_pow_self _ (pow_ne_zero _ hp.out.ne_zero))
  have hidA := congrArg (expand ℤ (p^a)) hid
  rw [expand_expand, ← pow_succ, map_add, map_pow, map_mul, expand_C] at hidA
  intro hb
  rw [hidA,Polynomial.map_add] at hb
  have hd := (dvd_add_right (nil_lift p q (expand ℤ (p^a) F) hm hr)).mp hb
  have z := (scale_divides_iff p q (expand ℤ (p^a) D) hm).mp hd
  rw [expand_tower_mod] at z
  exact notD (hirr.prime.dvd_of_dvd_pow z)

end AperyPrime

open Polynomial
namespace AperyPrime

/-- The residue cubic and one polynomial division modulo p² certify every positive exponent. -/
theorem family_of_single_test (p : ℕ) [Fact p.Prime] (q : ℤ[X]) (c : ZMod p)
    (hm : q.Monic) (hd : q.natDegree = 3) (hc : c ≠ 0)
    (hi : Irreducible (q.map (algebraMap ℤ (ZMod p))))
    (hs : 1 + 144*X + 900*X^2 + 400*X^3 = C c * q.map (algebraMap ℤ (ZMod p)))
    (htest : ¬ q.map (Int.castRingHom (ZMod (p^2))) ∣
        expand (ZMod (p^2)) p (1+144*X+900*X^2+400*X^3)) (a : ℕ) :
    Irreducible (OMA.S_oeis_a005259.aperyPoly (3*p^(a+1))) := by
  have hs' : AperyPolynomial.ap (ZMod p) 3 = C c * q.map (algebraMap ℤ (ZMod p)) :=
    AperyPolynomial.ap_three.trans hs
  have hbase : q.map (Int.castRingHom (ZMod p)) ∣
      (AperyPolynomial.ap ℤ 3).map (Int.castRingHom (ZMod p)) := by
    rw [AperyPolynomial.ap_map, hs']
    exact dvd_mul_left _ _
  have htest' : ¬ q.map (Int.castRingHom (ZMod (p^2))) ∣
      (expand ℤ p (AperyPolynomial.ap ℤ 3)).map (Int.castRingHom (ZMod (p^2))) := by
    rw [map_expand, AperyPolynomial.ap_map, AperyPolynomial.ap_three]
    exact htest
  apply family_of_lift p (a+1) q c hm hd hc hi hs'
  simpa only [map_expand, AperyPolynomial.ap_map] using
    obstruction_propagates p q (AperyPolynomial.ap ℤ 3) hm hi hbase htest' a

end AperyPrime

open Polynomial

namespace AperyPrimeSeed

/-- The degree-three polynomial obtained from the four binomial coefficients at n = 3. -/
noncomputable def seed (R : Type*) [CommRing R] : R[X] :=
  1 + 144 * X + 900 * X^2 + 400 * X^3

/-- An integral monic lift of the normalized seed, correct modulo p squared. -/
noncomputable def lift (p : ℕ) : ℤ[X] :=
  X^3 + C (((400 : ZMod (p^2))⁻¹.val : ℕ) : ℤ) * (1 + 144 * X + 900 * X^2)

theorem lift_monic (p : ℕ) : (lift p).Monic := by
  apply monic_X_pow_add
  compute_degree
  norm_num

theorem lift_degree (p : ℕ) : (lift p).natDegree = 3 := by
  unfold lift
  compute_degree <;> norm_num

theorem lift_square (p : ℕ) [hp : Fact p.Prime] (hc : Nat.Coprime 400 p) :
    C (400 : ZMod (p^2)) * (lift p).map (Int.castRingHom (ZMod (p^2))) = seed (ZMod (p^2)) := by
  have : NeZero (p^2) := ⟨pow_ne_zero _ hp.out.ne_zero⟩
  have hv : (400 : ZMod (p^2)) * (400 : ZMod (p^2))⁻¹ = 1 :=
    ZMod.coe_mul_inv_eq_one 400 (hc.pow_right 2)
  have L : (lift p).map (Int.castRingHom (ZMod (p^2))) =
      X^3 + C ((400 : ZMod (p^2))⁻¹) * (1 + 144*X + 900*X^2) := by
    rw [lift, Polynomial.map_add, Polynomial.map_mul, map_C]
    simp
  rw [L, mul_add, ← mul_assoc, ← map_mul, hv, map_one, one_mul, C_ofNat]
  unfold seed
  ring

theorem lift_mod (p : ℕ) [hp : Fact p.Prime] (hc : Nat.Coprime 400 p) :
    C (400 : ZMod p) * (lift p).map (Int.castRingHom (ZMod p)) = seed (ZMod p) := by
  let red : ZMod (p^2) →+* ZMod p := ZMod.castHom (dvd_pow_self p (by decide)) (ZMod p)
  have eq := congrArg (Polynomial.map red) (lift_square p hc)
  simpa only [seed, Polynomial.map_mul, Polynomial.map_pow, map_C, Polynomial.map_map,
    Polynomial.map_add, Polynomial.map_one, Polynomial.map_ofNat, map_ofNat, map_X,
    RingHom.ext_int (red.comp _) (Int.castRingHom (ZMod p))] using eq

theorem lift_irreducible (p : ℕ) [hp : Fact p.Prime] (hc : Nat.Coprime 400 p)
    (hn : ∀ x : ZMod p, 1 + 144*x + 900*x^2 + 400*x^3 ≠ 0) :
    Irreducible ((lift p).map (Int.castRingHom (ZMod p))) := by
  let q := (lift p).map (Int.castRingHom (ZMod p))
  have hm : q.Monic := (lift_monic p).map _
  have hd : q.natDegree = 3 := ((lift_monic p).natDegree_map _).trans (lift_degree p)
  apply (hm.irreducible_iff_roots_eq_zero_of_degree_le_three (by rw [hd]; decide) (by rw [hd])).2
  apply Multiset.eq_zero_iff_forall_notMem.mpr
  intro x hx
  have hz : q.eval x = 0 := (mem_roots hm.ne_zero).mp hx
  have hs := congrArg (Polynomial.eval x) (lift_mod p hc)
  change (C (400 : ZMod p)*q).eval x = _ at hs
  simp only [eval_mul, eval_C, hz, mul_zero, seed, eval_add, eval_one, eval_ofNat,
    eval_X, eval_pow] at hs
  exact hn x hs.symm

end AperyPrimeSeed

open Polynomial
namespace AperyPrimeSeed

/-- With a unit leading coefficient and no root modulo p, one division modulo p²
    certifies the entire sequence of degrees 3p, 3p², 3p³, and so on. -/
theorem family (p : ℕ) [Fact p.Prime] (hc : Nat.Coprime 400 p)
    (hn : ∀ x : ZMod p, 1 + 144*x + 900*x^2 + 400*x^3 ≠ 0)
    (ht : ¬seed (ZMod (p^2)) ∣ expand (ZMod (p^2)) p (seed (ZMod (p^2)))) (a : ℕ) :
    Irreducible (OMA.S_oeis_a005259.aperyPoly (3*p^(a+1))) := by
  have hv : (400 : ZMod (p^2)) * (400 : ZMod (p^2))⁻¹ = 1 :=
    ZMod.coe_mul_inv_eq_one 400 (hc.pow_right 2)
  have hu : IsUnit (400 : ZMod p) := (ZMod.isUnit_iff_coprime 400 p).mpr hc
  apply AperyPrime.family_of_single_test p (lift p) 400 (lift_monic p) (lift_degree p)
    hu.ne_zero (lift_irreducible p hc hn) (lift_mod p hc).symm _ a
  intro h
  apply ht
  apply dvd_trans _ h
  refine ⟨C ((400 : ZMod (p^2))⁻¹), ?_⟩
  rw [← lift_square p hc, mul_right_comm, ← map_mul, hv, map_one, one_mul]

end AperyPrimeSeed

open Polynomial
namespace AperyNorm

private theorem lift_surjective {R S : Type*} [CommRing R] [CommRing S]
    (p : ℕ) (pi : R →+* S) (f : R →+* R) (hzero : (p : R)^2 = 0)
    (hk : ∀ z, pi z = 0 → (p:R) ∣ z)
    (hs : ∀ x : R, ∃ w, pi (f w) = pi x) : Function.Surjective f := by
  intro x
  obtain ⟨v,hv⟩ := hs x
  obtain ⟨y,hy⟩ := hk (x-f v) (by rw [map_sub,hv,sub_self])
  obtain ⟨w,hw⟩ := hs y
  obtain ⟨z,hz⟩ := hk (y-f w) (by rw [map_sub,hw,sub_self])
  refine ⟨v+p*w, ?_⟩
  rw [map_add,map_mul,map_natCast]
  linear_combination -hy - (p:R)*hz - z*hzero

private theorem red_surj {p : ℕ} [Fact p.Prime]
    (red : ZMod (p^2) →+* ZMod p) : Function.Surjective red := by
  intro x
  exact ⟨(x.val:ZMod (p^2)), by simp⟩

private theorem dvd_of_red_zero {p : ℕ} [Fact p.Prime] (red : ZMod (p^2) →+* ZMod p)
    (x : ZMod (p^2)) (hx : red x = 0) : (p : ZMod (p^2)) ∣ x := by
  have hx' : ((x.val : ℕ) : ZMod p) = 0 := by
    rw [←map_natCast red, ZMod.natCast_zmod_val]
    exact hx
  obtain ⟨k,hk⟩ := (ZMod.natCast_eq_zero_iff _ _).mp hx'
  exact ⟨k, by rw [←Nat.cast_mul,←hk,ZMod.natCast_zmod_val]⟩

private theorem pi_mk {p : ℕ} (red : ZMod (p^2) →+* ZMod p) (q : (ZMod (p^2))[X])
    (P : (ZMod (p^2))[X]) :
    AdjoinRoot.map red q (q.map red) (dvd_refl _) (AdjoinRoot.mk q P) =
      AdjoinRoot.mk (q.map red) (P.map red) := by
  induction P using Polynomial.induction_on' with
  | add f g hf hg => simp_all
  | monomial n c =>
    rw [←C_mul_X_pow_eq_monomial]
    simp

private theorem kernel_pi {p : ℕ} [Fact p.Prime] (red : ZMod (p^2) →+* ZMod p)
    (q : (ZMod (p^2))[X]) (x : AdjoinRoot q)
    (hx : AdjoinRoot.map red q (q.map red) (dvd_refl _) x = 0) :
    (p : AdjoinRoot q) ∣ x := by
  obtain ⟨P,rfl⟩ := AdjoinRoot.mk_surjective x
  rw [pi_mk,AdjoinRoot.mk_eq_zero] at hx
  obtain ⟨B,hB⟩ := hx
  obtain ⟨b,rfl⟩ := Polynomial.map_surjective red (red_surj red) B
  have h : (P - q*b).map red = 0 := by simp [hB]
  have hd : C (p : ZMod (p^2)) ∣ P - q*b :=
    (C_dvd_iff_dvd_coeff ..).mpr fun i ↦ dvd_of_red_zero red _ (by
      rw [←coeff_map, h, coeff_zero])
  obtain ⟨c,hc⟩ := hd
  refine ⟨AdjoinRoot.mk q c, ?_⟩
  have he := congrArg (AdjoinRoot.mk q) hc
  simpa [AdjoinRoot.mk_self] using he

private theorem norm_root {R : Type*} [CommRing R] [Nontrivial R] {q : R[X]} (hq : q.Monic) :
    Algebra.norm R (AdjoinRoot.root q) = (-1)^q.natDegree * q.coeff 0 := by
  let b := AdjoinRoot.powerBasis' hq
  have hm : minpoly R (AdjoinRoot.root q) = q := by
    apply minpoly.eq_of_linearIndependent R _ hq (by rw [AdjoinRoot.aeval_eq,AdjoinRoot.mk_self])
      q.natDegree (Polynomial.degree_eq_natDegree hq.ne_zero)
    change LinearIndependent R (fun i : Fin b.dim => b.gen ^ (i : ℕ))
    rw [← b.coe_basis]
    exact b.basis.linearIndependent
  have h := Algebra.PowerBasis.norm_gen_eq_coeff_zero_minpoly b
  change Algebra.norm R (AdjoinRoot.root q) = (-1)^q.natDegree * (minpoly R (AdjoinRoot.root q)).coeff 0 at h
  rwa [hm] at h

theorem not_dvd_expand_of_norm {p : ℕ} [Fact p.Prime] (a : ℕ)
    (red : ZMod (p^2) →+* ZMod p) (q : (ZMod (p^2))[X])
    (hq : q.Monic) (hi : Irreducible (q.map red))
    (hn : ((-1)^q.natDegree * q.coeff 0)^(p^a) ≠ (-1)^q.natDegree * q.coeff 0) :
    ¬ q ∣ expand _ (p^a) q := by
  classical
  let R := ZMod (p^2)
  let A := AdjoinRoot q
  let B := AdjoinRoot (q.map red)
  let π : A →+* B := AdjoinRoot.map red _ _ (dvd_refl _)
  let α : A := AdjoinRoot.root q
  let : Fact (1 < p^2) := ⟨one_lt_pow₀ (Fact.out : p.Prime).one_lt (by decide)⟩
  let : Fact (Irreducible (q.map red)) := ⟨hi⟩
  let : Module.Finite R A := hq.finite_adjoinRoot
  let : Module.Finite (ZMod p) B := (hq.map red).finite_adjoinRoot
  let : Finite A := Module.finite_of_finite R
  let : Finite B := Module.finite_of_finite (ZMod p)
  let : CharP B p := charP_of_injective_algebraMap (algebraMap (ZMod p) B).injective p
  intro hd
  have hα : aeval (α^(p^a)) q = 0 := by
    have h := (AdjoinRoot.mk_eq_zero (f := q)).mpr hd
    rw [←AdjoinRoot.aeval_eq, expand_eq_comp_X_pow, Polynomial.aeval_comp, map_pow, aeval_X] at h
    exact h
  let σ : A →ₐ[R] A := AdjoinRoot.liftAlgHom q (Algebra.ofId R A) (α^(p^a)) hα
  have hσ : σ α = α^(p^a) := AdjoinRoot.liftAlgHom_root _ _ _ _
  have hc : π.comp σ.toRingHom = (iterateFrobenius B p a).comp π := by
    apply AdjoinRoot.ringHom_ext
    · exact Subsingleton.elim _ _
    · change π (σ α) = (π α)^(p^a)
      rw [hσ, map_pow]
  have hπ : Function.Surjective π := by
    intro x
    obtain ⟨P,rfl⟩ := AdjoinRoot.mk_surjective x
    obtain ⟨Q,rfl⟩ := Polynomial.map_surjective red (red_surj red) P
    exact ⟨AdjoinRoot.mk q Q, pi_mk red q Q⟩
  have hzR : (p:R)^2 = 0 := by exact_mod_cast (ZMod.natCast_self (p^2))
  have hz : (p:A)^2 = 0 := by
    rw [← map_natCast (algebraMap R A) p, ← map_pow, hzR, map_zero]
  have hs : Function.Surjective σ := by
    apply lift_surjective p π σ.toRingHom hz (kernel_pi red q)
    intro x
    obtain ⟨s,hs⟩ := (Finite.surjective_of_injective (iterateFrobenius_inj B p a)) (π x)
    obtain ⟨w,rfl⟩ := hπ s
    exact ⟨w, (DFunLike.congr_fun hc w).trans hs⟩
  let e : A ≃ₐ[R] A := AlgEquiv.ofBijective σ hs.bijective_of_finite
  have h := Algebra.norm_eq_of_algEquiv e α
  change Algebra.norm R (σ α) = Algebra.norm R α at h
  rw [hσ, map_pow] at h
  exact hn (by simpa only [α, R, norm_root hq] using h)

theorem pow_prime_power_stabilizes {p : ℕ} [Fact p.Prime] (x : ZMod (p^2))
    (hx : IsUnit x) {a : ℕ} (ha : 0 < a) : x^(p^a) = x^p := by
  obtain ⟨u,rfl⟩ := hx
  have he := congrArg (fun t : (ZMod (p^2))ˣ => (t : ZMod (p^2))) (ZMod.pow_totient u)
  rw [Nat.totient_prime_pow_succ (Fact.out : p.Prime) 1, pow_one] at he
  have hφ : (u : ZMod (p^2))^(p*(p-1)) = 1 := he
  have hp : 1 ≤ p := (Fact.out : p.Prime).one_le
  have hfix : ((u : ZMod (p^2))^p)^p = (u : ZMod (p^2))^p := by
    rw [←pow_mul, show p*p = p*(p-1)+p by
      rw [← Nat.mul_succ]; congr 1; omega, pow_add, hφ, one_mul]
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero ha.ne'
  clear ha
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ p (k+1),pow_mul,ih,hfix]

end AperyNorm

open Polynomial
namespace AperyNorm

noncomputable def normalizedCubic (p : ℕ) : (ZMod (p^2))[X] :=
  X^3 + C ((400 : ZMod (p^2))⁻¹) * (1 + 144*X + 900*X^2)

noncomputable def rawCubic (p : ℕ) : (ZMod (p^2))[X] :=
  1 + 144*X + 900*X^2 + 400*X^3

private theorem neg_inv_pow_ne {p : ℕ} [hp : Fact p.Prime] (hc : Nat.Coprime 400 p)
    (hpow : (400 : ZMod (p^2))^(p-1) ≠ 1) {a : ℕ} (ha : 0 < a) :
    (-(400 : ZMod (p^2))⁻¹)^(p^a) ≠ -(400 : ZMod (p^2))⁻¹ := by
  let x : ZMod (p^2) := 400
  let y := x⁻¹
  have hxy : x*y = 1 := ZMod.coe_mul_inv_eq_one 400 (hc.pow_right 2)
  have hy : IsUnit y := isUnit_iff_exists_inv'.2 ⟨x,hxy⟩
  have ho : Odd p := hp.out.odd_of_ne_two (by rintro rfl; norm_num at hc)
  change (-y)^(p^a) ≠ -y
  rw [pow_prime_power_stabilizes (-y) hy.neg ha, ho.neg_pow]
  intro he
  have h := neg_inj.mp he
  apply hpow
  change x^(p-1) = 1
  calc
    x^(p-1) = x^(p-1) * (x*y) := by rw [hxy, mul_one]
    _ = x^p * y := by rw [←mul_assoc, ←pow_succ, Nat.sub_add_cancel hp.out.one_le]
    _ = x^p * y^p := by rw [h]
    _ = 1 := by rw [←mul_pow,hxy,one_pow]

private theorem raw_eq_scalar_normalized {p : ℕ} [Fact p.Prime] (hc : Nat.Coprime 400 p) :
    rawCubic p = C (400 : ZMod (p^2)) * normalizedCubic p := by
  have hxy : (400 : ZMod (p^2)) * (400 : ZMod (p^2))⁻¹ = 1 :=
    ZMod.coe_mul_inv_eq_one 400 (hc.pow_right 2)
  rw [rawCubic, normalizedCubic, mul_add, ←mul_assoc, ←map_mul, hxy, map_one, one_mul, C_ofNat]
  ring

theorem normalized_not_dvd_expanded_raw {p : ℕ} [hp : Fact p.Prime] (a : ℕ) (ha : 0 < a)
    (red : ZMod (p^2) →+* ZMod p) (hc : Nat.Coprime 400 p)
    (hi : Irreducible ((normalizedCubic p).map red))
    (hpow : (400 : ZMod (p^2))^(p-1) ≠ 1) :
    ¬ normalizedCubic p ∣ expand _ (p^a) (rawCubic p) := by
  let : Fact (1 < p^2) := ⟨one_lt_pow₀ hp.out.one_lt (by decide)⟩
  have hm : (normalizedCubic p).Monic := by
    unfold normalizedCubic
    apply monic_X_pow_add
    compute_degree
    norm_num
  have hd : (normalizedCubic p).natDegree = 3 := by
    unfold normalizedCubic
    compute_degree <;> norm_num
  have hzero : (normalizedCubic p).coeff 0 = (400 : ZMod (p^2))⁻¹ := by
    rw [coeff_zero_eq_eval_zero]
    simp [normalizedCubic]
  have hq := not_dvd_expand_of_norm a red _ hm hi (by
    rw [hd, hzero]
    have hsign : (-1 : ZMod (p^2))^3 = -1 := by ring
    rw [hsign, neg_one_mul]
    exact neg_inv_pow_ne hc hpow ha)
  have hxy : (400 : ZMod (p^2)) * (400 : ZMod (p^2))⁻¹ = 1 :=
    ZMod.coe_mul_inv_eq_one 400 (hc.pow_right 2)
  have hQ : normalizedCubic p = C ((400 : ZMod (p^2))⁻¹) * rawCubic p := by
    rw [raw_eq_scalar_normalized hc, ←mul_assoc, ←map_mul,
      mul_comm (400 : ZMod (p^2))⁻¹, hxy, map_one, one_mul]
  intro H
  apply hq
  rw [hQ, map_mul, expand_C, ←hQ]
  exact H.mul_left _

theorem raw_not_dvd_expanded_raw {p : ℕ} [Fact p.Prime] (a : ℕ) (ha : 0 < a)
    (red : ZMod (p^2) →+* ZMod p) (hc : Nat.Coprime 400 p)
    (hi : Irreducible ((normalizedCubic p).map red))
    (hpow : (400 : ZMod (p^2))^(p-1) ≠ 1) :
    ¬ rawCubic p ∣ expand _ (p^a) (rawCubic p) := by
  intro H
  apply normalized_not_dvd_expanded_raw a ha red hc hi hpow
  apply Dvd.dvd.trans _ H
  rw [raw_eq_scalar_normalized hc]
  exact dvd_mul_left _ _

end AperyNorm

open Polynomial
namespace AperyPrimeSeed

/-- A scalar modular exponentiation suffices whenever it excludes a norm fixed by Frobenius. -/
theorem family_of_power (p : ℕ) (hp : p.Prime) (hc : Nat.Coprime 400 p)
    (hn : ∀ x : ZMod p, 1 + 144*x + 900*x^2 + 400*x^3 ≠ 0)
    (hw : (400 : ZMod (p^2))^(p-1) ≠ 1) (a : ℕ) :
    Irreducible (OMA.S_oeis_a005259.aperyPoly (3*p^(a+1))) := by
  let : Fact p.Prime := ⟨hp⟩
  let red : ZMod (p^2) →+* ZMod p := ZMod.castHom (dvd_pow_self p (by decide)) (ZMod p)
  have hl : (lift p).map (Int.castRingHom (ZMod (p^2))) = AperyNorm.normalizedCubic p := by
    rw [lift, Polynomial.map_add, Polynomial.map_mul, map_C]
    simp [AperyNorm.normalizedCubic]
  have hi : Irreducible ((AperyNorm.normalizedCubic p).map red) := by
    rw [← hl, Polynomial.map_map, RingHom.ext_int (red.comp _) (Int.castRingHom (ZMod p))]
    exact lift_irreducible p hc hn
  apply family p hc hn _ a
  simpa only [pow_one, AperyNorm.rawCubic, seed] using
    AperyNorm.raw_not_dvd_expanded_raw 1 (by decide) red hc hi hw

end AperyPrimeSeed

open Polynomial
namespace AperyPrimeSeed
open AperyPolynomial

/-- The initial cubic is irreducible, as detected by reduction at 11. -/
theorem base_three : Irreducible (OMA.S_oeis_a005259.aperyPoly 3) := by
  let : Fact (Nat.Prime 11) := ⟨by decide⟩
  let φ := Int.castRingHom (ZMod 11)
  have hdeg : (ap (ZMod 11) 3).natDegree = 3 := by
    rw [ap_three]
    compute_degree <;> decide
  have hIr : Irreducible ((ap ℤ 3).map φ) := by
    rw [ap_map]
    apply (Polynomial.irreducible_iff_roots_eq_zero_of_degree_le_three (p := ap (ZMod 11) 3)
      (by rw [hdeg]; decide) (by rw [hdeg])).2
    apply Multiset.eq_zero_iff_forall_notMem.mpr
    intro t ht
    have h := (mem_roots (show ap (ZMod 11) 3 ≠ 0 by
      intro hz; rw [hz,natDegree_zero] at hdeg; omega)).mp ht
    have test : ∀ x : ZMod 11, 1+144*x+900*x^2+400*x^3 ≠ 0 := by decide
    exact test t (by simpa [Polynomial.IsRoot, ap_three] using h)
  have hl : φ (ap ℤ 3).leadingCoeff ≠ 0 := by
    rw [← coeff_natDegree, ap_deg, ap_coeff]
    norm_num [φ, Nat.choose]
    decide
  have factor (g h : ℤ[X]) (eq : ap ℤ 3 = g*h) (hu : IsUnit (g.map φ)) : IsUnit g := by
    have hn := hl
    rw [eq, leadingCoeff_mul, map_mul] at hn
    have hgl : φ g.leadingCoeff ≠ 0 := left_ne_zero_of_mul hn
    have hd := natDegree_eq_zero_of_isUnit hu
    rw [natDegree_map_of_leadingCoeff_ne_zero φ hgl] at hd
    have hg := eq_C_of_natDegree_eq_zero hd
    have hconst := isPrimitive_iff_isUnit_of_C_dvd.mp (ap_primitive 3) (g.coeff 0)
      (by rw [eq, ←hg]; exact dvd_mul_right _ _)
    rw [hg]
    exact hconst.map C
  have hZ : Irreducible (ap ℤ 3) := by
    refine ⟨fun u => hIr.not_isUnit (u.map (mapRingHom φ)), fun g h eq => ?_⟩
    have hh := hIr.isUnit_or_isUnit (by rw [eq,Polynomial.map_mul])
    exact hh.imp (factor g h eq) (factor h g (eq.trans (mul_comm _ _)))
  have hQ := (Polynomial.IsPrimitive.Int.irreducible_iff_irreducible_map_cast (ap_primitive 3)).mp hZ
  rw [ap_map] at hQ
  simpa only [OMA.S_oeis_a005259.aperyPoly, ap, C_mul_X_pow_eq_monomial, mul_pow] using hQ

end AperyPrimeSeed

namespace AperyPrime281

open Polynomial AperyPrimeSeed

private abbrev R := ZMod (281^2)
private abbrev M := Matrix (Fin 3) (Fin 3) R

/-- Multiplication by x + yT + zT² in the monic cubic algebra modulo 281².
    The normalized cubic is T³ + 59223T² + 18951T + 31387. -/
private def act (x y z : R) : M :=
  let x' := -(31387*z)
  let y' := x - 18951*z
  let z' := y - 59223*z
  !![x, x', -(31387*z'); y, y', x'-18951*z'; z, z', y'-59223*z']

private theorem evenStep {t x y : M} {e : ℕ} (hx : t^e = x) (h : x*x = y) :
    t^(2*e) = y := by rw [two_mul, pow_add, hx, h]

private theorem oddStep {t x y : M} {e : ℕ} (hx : t^e = x) (h : x*x*t = y) :
    t^(2*e+1) = y := by rw [pow_succ, two_mul, pow_add, hx, h]

set_option maxRecDepth 4000 in
theorem rootless : ∀ x : ZMod 281, 1 + 144*x + 900*x^2 + 400*x^3 ≠ 0 := by decide

set_option maxRecDepth 4000 in
/-- This prime passes the cubic test even though the scalar non-Wieferich test fails. -/
theorem wieferich : (400 : ZMod (281^2))^(281-1) = 1 := by decide

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1000000 in
theorem first_test : ¬ seed (ZMod (281^2)) ∣ expand (ZMod (281^2)) 281 (seed (ZMod (281^2))) := by
  let T := act 0 1 0
  have h2 : T^2 = act 0 0 1 := evenStep (e:=1) (t:=T) (pow_one T) (by decide)
  have h4 : T^4 = act 11400 30993 55080 := evenStep (e:=2) (t:=T) h2 (by decide)
  have h8 : T^8 = act 7887 35191 25566 := evenStep (e:=4) (t:=T) h4 (by decide)
  have h17 : T^17 = act 28838 47508 11312 := oddStep (e:=8) (t:=T) h8 (by decide)
  have h35 : T^35 = act 28902 53554 56300 := oddStep (e:=17) (t:=T) h17 (by decide)
  have h70 : T^70 = act 46826 62061 38005 := evenStep (e:=35) (t:=T) h35 (by decide)
  have h140 : T^140 = act 20060 13842 4486 := evenStep (e:=70) (t:=T) h70 (by decide)
  let U := act 62726 30311 64692
  have h281 : T^281 = U := oddStep (e:=140) (t:=T) h140 (by decide)
  have hzero : aeval T (seed R) = 0 := by
    simp only [seed, map_add, map_mul, map_pow, map_one, map_ofNat, aeval_X]
    decide
  intro ⟨g, hg⟩
  have hz : aeval T (expand R 281 (seed R)) = 0 := by rw [hg, map_mul, hzero, zero_mul]
  rw [expand_aeval, h281] at hz
  simp only [seed, map_add, map_mul, map_pow, map_one, map_ofNat, aeval_X] at hz
  have nz : 1 + 144*U + 900*U^2 + 400*U^3 ≠ 0 := by decide
  exact nz hz

end AperyPrime281

namespace AperySurvey

def primeList : List ℕ :=
  [11,37,43,47,61,67,71,79,89,173,179,181,211,227,233,281,283,307,313,317,349,359,383,
   397,421,463,467,491,503,523,547,557,563,601,617,619,641,653,659,673,677,691,733,
   739,743,757,773,797,821,823,839,853,857,863,881,883,911,919,941,947,983,997]

private def cleanAt (p x : ℕ) : Bool := (((400*x+900)*x+144)*x+1)%p != 0

private def scan (f : ℕ → Bool) : ℕ → ℕ → Bool
  | 0, s => f s
  | d+1, s => scan f d s && scan f d (s+2^d)

private theorem scan_sound (f : ℕ → Bool) (d s x : ℕ) (h : scan f d s = true)
    (lo : s ≤ x) (hi : x < s+2^d) : f x = true := by
  induction d generalizing s with
  | zero =>
    have hx : x = s := by simp at hi; omega
    simpa [hx,scan] using h
  | succ d ih =>
    rw [scan,Bool.and_eq_true] at h
    rw [pow_succ] at hi
    by_cases hc : x < s+2^d
    · exact ih s h.1 lo hc
    · exact ih (s+2^d) h.2 (by omega) (by omega)

private def scalars (p : ℕ) : Prop :=
  p.Prime ∧ Nat.Coprime 400 p ∧ p ≤ 2^(p.log2+1) ∧
  (p = 281 ∨ (400 : ZMod (p^2))^(p-1) ≠ 1)

private instance (p : ℕ) : Decidable (scalars p) := by unfold scalars; infer_instance

private def test (p : ℕ) : Bool := decide (scalars p) && scan (cleanAt p) (p.log2+1) 0

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
private theorem cert11 : test 11 = true := rfl
set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
private theorem cert37 : test 37 = true := rfl
set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
private theorem cert43 : test 43 = true := rfl
set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
private theorem cert47 : test 47 = true := rfl
set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
private theorem cert61 : test 61 = true := rfl
set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
private theorem cert67 : test 67 = true := rfl
set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
private theorem cert71 : test 71 = true := rfl
set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
private theorem cert79 : test 79 = true := rfl
set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
private theorem cert89 : test 89 = true := rfl
set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
private theorem cert173 : test 173 = true := rfl
set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
private theorem cert179 : test 179 = true := rfl
set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
private theorem cert181 : test 181 = true := rfl
set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
private theorem cert211 : test 211 = true := rfl
set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
private theorem cert227 : test 227 = true := rfl
set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
private theorem cert233 : test 233 = true := rfl
set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
private theorem cert281 : test 281 = true := rfl
set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
private theorem cert283 : test 283 = true := rfl
set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
private theorem cert307 : test 307 = true := rfl
set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
private theorem cert313 : test 313 = true := rfl
set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
private theorem cert317 : test 317 = true := rfl
set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
private theorem cert349 : test 349 = true := rfl
set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
private theorem cert359 : test 359 = true := rfl
set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
private theorem cert383 : test 383 = true := rfl
set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
private theorem cert397 : test 397 = true := rfl
set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
private theorem cert421 : test 421 = true := rfl
set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
private theorem cert463 : test 463 = true := rfl
set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
private theorem cert467 : test 467 = true := rfl
set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
private theorem cert491 : test 491 = true := rfl
set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
private theorem cert503 : test 503 = true := rfl
set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
private theorem cert523 : test 523 = true := rfl
set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
private theorem cert547 : test 547 = true := rfl
set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
private theorem cert557 : test 557 = true := rfl
set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
private theorem cert563 : test 563 = true := rfl
set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
private theorem cert601 : test 601 = true := rfl
set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
private theorem cert617 : test 617 = true := rfl
set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
private theorem cert619 : test 619 = true := rfl
set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
private theorem cert641 : test 641 = true := rfl
set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
private theorem cert653 : test 653 = true := rfl
set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
private theorem cert659 : test 659 = true := rfl
set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
private theorem cert673 : test 673 = true := rfl
set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
private theorem cert677 : test 677 = true := rfl
set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
private theorem cert691 : test 691 = true := rfl
set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
private theorem cert733 : test 733 = true := rfl
set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
private theorem cert739 : test 739 = true := rfl
set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
private theorem cert743 : test 743 = true := rfl
set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
private theorem cert757 : test 757 = true := rfl
set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
private theorem cert773 : test 773 = true := rfl
set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
private theorem cert797 : test 797 = true := rfl
set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
private theorem cert821 : test 821 = true := rfl
set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
private theorem cert823 : test 823 = true := rfl
set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
private theorem cert839 : test 839 = true := rfl
set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
private theorem cert853 : test 853 = true := rfl
set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
private theorem cert857 : test 857 = true := rfl
set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
private theorem cert863 : test 863 = true := rfl
set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
private theorem cert881 : test 881 = true := rfl
set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
private theorem cert883 : test 883 = true := rfl
set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
private theorem cert911 : test 911 = true := rfl
set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
private theorem cert919 : test 919 = true := rfl
set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
private theorem cert941 : test 941 = true := rfl
set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
private theorem cert947 : test 947 = true := rfl
set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
private theorem cert983 : test 983 = true := rfl
set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
private theorem cert997 : test 997 = true := rfl

private theorem good : ∀ p ∈ primeList, test p = true := by
  simp only [primeList, List.forall_mem_cons, List.not_mem_nil, false_implies, forall_const, and_true]
  exact ⟨cert11, cert37, cert43, cert47, cert61, cert67, cert71, cert79, cert89, cert173, cert179, cert181, cert211, cert227, cert233, cert281, cert283, cert307, cert313, cert317, cert349, cert359, cert383, cert397, cert421, cert463, cert467, cert491, cert503, cert523, cert547, cert557, cert563, cert601, cert617, cert619, cert641, cert653, cert659, cert673, cert677, cert691, cert733, cert739, cert743, cert757, cert773, cert797, cert821, cert823, cert839, cert853, cert857, cert863, cert881, cert883, cert911, cert919, cert941, cert947, cert983, cert997⟩

theorem verified (p : ℕ) (hp : p ∈ primeList) :
    p.Prime ∧ Nat.Coprime 400 p ∧
    (∀ x : ZMod p, 1+144*x+900*x^2+400*x^3 ≠ 0) ∧
    (p = 281 ∨ (400 : ZMod (p^2))^(p-1) ≠ 1) := by
  have z := good p hp
  rw [test,Bool.and_eq_true] at z
  obtain ⟨e, hscan⟩ := z
  obtain ⟨h1,h2,hbound,h4⟩ := of_decide_eq_true e
  let : NeZero p := ⟨h1.ne_zero⟩
  refine ⟨h1,h2,?_,h4⟩
  intro x hx
  have e := scan_sound (cleanAt p) (p.log2+1) 0 x.val hscan (Nat.zero_le _) (by
    simpa using x.val_lt.trans_le hbound)
  have nonzero : (((400*x.val+900)*x.val+144)*x.val+1)%p ≠ 0 := by
    simpa [cleanAt] using e
  apply nonzero
  apply Nat.dvd_iff_mod_eq_zero.mp
  apply (ZMod.natCast_eq_zero_iff _ _).mp
  push_cast
  rw [ZMod.natCast_zmod_val]
  linear_combination hx

end AperySurvey

namespace AperySurvey

private def witness : Array ℕ := #[0,0,0,2,0,0,0,6,0,0,0,0,0,6,0,0,0,1,0,12,0,0,0,10,0,0,0,0,0,15,0,28,0,0,0,0,0,0,0,0,0,18,0,0,0,0,0,0,0,0,0,0,0,17,0,0,0,0,0,8,0,0,0,0,
  0,0,0,0,0,0,0,0,0,27,0,0,0,0,0,0,0,0,0,77,0,0,0,0,0,0,0,0,0,0,0,0,0,66,0,0,0,98,0,82,0,0,0,47,0,74,0,0,0,111,0,0,0,0,0,0,0,0,0,0,0,0,0,120,
  0,0,0,53,0,0,0,0,0,26,0,2,0,0,0,0,0,0,0,0,0,84,0,40,0,0,0,0,0,153,0,0,0,0,0,33,0,0,0,72,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,108,
  0,57,0,0,0,152,0,50,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,166,0,0,0,0,0,180,0,0,0,0,0,0,0,0,0,123,0,33,0,0,0,0,0,0,0,0,0,91,0,0,0,0,
  0,102,0,0,0,0,0,6,0,0,0,0,0,112,0,35,0,0,0,0,0,38,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,257,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,57,0,0,0,0,0,0,0,0,
  0,0,0,0,0,0,0,0,0,0,0,126,0,0,0,0,0,164,0,0,0,0,0,0,0,0,0,63,0,0,0,0,0,51,0,0,0,0,0,0,0,0,0,0,0,0,0,248,0,0,0,0,0,234,0,0,0,0,0,66,0,0,0,0,
  0,0,0,0,0,28,0,0,0,0,0,0,0,0,0,0,0,122,0,0,0,0,0,0,0,188,0,0,0,0,0,0,0,0,0,231,0,0,0,0,0,0,0,0,0,0,0,165,0,172,0,0,0,0,0,126,0,0,0,279,0,0,0,0,
  0,226,0,0,0,0,0,0,0,78,0,0,0,291,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,427,0,0,0,0,0,0,0,200,0,0,0,0,0,0,0,0,0,0,0,114,0,0,0,0,0,0,0,0,0,307,0,0,
  0,0,0,0,0,0,0,0,0,97,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,179,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,541,0,119,0,0,0,0,
  0,25,0,0,0,0,0,0,0,0,0,32,0,0,0,0,0,521,0,0,0,0,0,574,0,0,0,0,0,0,0,559,0,0,0,0,0,32,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,186,0,0,0,0,0,0,0,0,
  0,0,0,419,0,0,0,66,0,0,0,0,0,0,0,0,0,0,0,0,0,230,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,236,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,42,0,0,
  0,0,0,0,0,139,0,0,0,0,0,0,0,0,0,247,0,0,0,0,0,0,0,580,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,408,0,0,0,0,0,0,0,0,0,243,0,0,0,0,0,0,
  0,95,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,28,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,716,0,758,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,765,0,739,0,0,
  0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,609,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,459,0,0,0,0,0,0,0,0,0,98,0,0,0,0,0,0,0,0,
  0,0,0,0,0,0,0,0,0,0,0,198,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,10,0,0,0,0,0,0,0,783,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,566,0,0,0,0,0,0,
  0,0,0,0,0,0,0,521,0,0,0,404,0,0,0,0,0,549,0,0,0,0,0,0,0,0,0,0,0,0,0,308,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]

private def classified (p : ℕ) : Prop :=
  1000 < p ∨ p ∈ primeList ∨ ¬p.Prime ∨ p = 2 ∨ p = 5 ∨
  (let x := witness[p]?.getD 0; (((400*x+900)*x+144)*x+1)%p = 0)

private instance (p : ℕ) : Decidable (classified p) := by unfold classified; infer_instance
private def block (i : ℕ) : Prop := ∀ j : Fin 64, classified (64*i+j.val)
private instance (i : ℕ) : Decidable (block i) := by unfold block; infer_instance

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
private theorem block0 : block 0 := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
private theorem block1 : block 1 := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
private theorem block2 : block 2 := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
private theorem block3 : block 3 := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
private theorem block4 : block 4 := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
private theorem block5 : block 5 := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
private theorem block6 : block 6 := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
private theorem block7 : block 7 := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
private theorem block8 : block 8 := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
private theorem block9 : block 9 := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
private theorem block10 : block 10 := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
private theorem block11 : block 11 := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
private theorem block12 : block 12 := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
private theorem block13 : block 13 := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
private theorem block14 : block 14 := by decide +kernel
set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
private theorem block15 : block 15 := by decide +kernel

private theorem blocks : ∀ i ∈ [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15], block i := by
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, forall_const, and_true]
  exact ⟨block0, block1, block2, block3, block4, block5, block6, block7, block8, block9, block10, block11, block12, block13, block14, block15⟩

theorem complete (p : ℕ) (h : p ≤ 1000) (hp : p.Prime) (hc : Nat.Coprime 400 p)
    (hn : ∀ x : ZMod p, 1+144*x+900*x^2+400*x^3 ≠ 0) : p ∈ primeList := by
  have hi : p/64 ∈ List.range 16 := List.mem_range.mpr (by omega)
  change p / 64 ∈ [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15] at hi
  have cert := blocks _ hi ⟨p%64, Nat.mod_lt _ (by decide)⟩
  change classified (64*(p/64)+p%64) at cert
  rw [Nat.div_add_mod] at cert
  rcases cert with hbig | hlist | composite | h2 | h5 | hroot
  · omega
  · exact hlist
  · exact (composite hp).elim
  · subst p
    exact ((by decide : ¬ Nat.Coprime 400 2) hc).elim
  · subst p
    exact ((by decide : ¬ Nat.Coprime 400 5) hc).elim
  · exfalso
    let x := witness[p]?.getD 0
    apply hn (x : ZMod p)
    change (((400*x+900)*x+144)*x+1) % p = 0 at hroot
    have hz := (ZMod.natCast_eq_zero_iff _ _).mpr (Nat.dvd_iff_mod_eq_zero.mpr hroot)
    push_cast at hz
    linear_combination hz

end AperySurvey

namespace AperySurvey

theorem list_length : primeList.length = 62 := by decide

theorem list_nodup : primeList.Nodup := by decide

/-- The same criterion gives every positive exponent for each of the 62 listed primes. -/
theorem families (p : ℕ) (hp : p ∈ primeList) (a : ℕ) :
    Irreducible (OMA.S_oeis_a005259.aperyPoly (3 * p ^ (a+1))) := by
  obtain ⟨hprime, hc, hroot, hpower⟩ := verified p hp
  rcases hpower with rfl | hpower
  · let : Fact (Nat.Prime 281) := ⟨hprime⟩
    exact AperyPrimeSeed.family 281 hc hroot AperyPrime281.first_test a
  · exact AperyPrimeSeed.family_of_power p hprime hc hroot hpower a

/-- The list is exhaustive up to 1000 for primes at which the seed is a rootless cubic. -/
theorem family_at_most_thousand (p : ℕ) (hb : p ≤ 1000) (hp : p.Prime)
    (hc : Nat.Coprime 400 p) (hn : ∀ x : ZMod p, 1+144*x+900*x^2+400*x^3 ≠ 0)
    (a : ℕ) : Irreducible (OMA.S_oeis_a005259.aperyPoly (3 * p ^ a)) := by
  cases a with
  | zero => simpa using AperyPrimeSeed.base_three
  | succ r => exact families p (complete p hb hp hc hn) r

end AperySurvey

namespace AperyCubic37

/-- The original family, including degree three. -/
theorem irreducible_three_mul_pow (a : ℕ) :
    Irreducible (OMA.S_oeis_a005259.aperyPoly (3 * 37 ^ a)) := by
  cases a with
  | zero => simpa using AperyPrimeSeed.base_three
  | succ k => exact AperySurvey.families 37 (by decide) k

end AperyCubic37

theorem OMA.solution : OMA.R_oeis_a005259_R2_H3_R1.H1 := by
  intro p hp hc hroot htest a
  let : Fact p.Prime := ⟨hp⟩
  exact AperyPrimeSeed.family p hc hroot htest a
