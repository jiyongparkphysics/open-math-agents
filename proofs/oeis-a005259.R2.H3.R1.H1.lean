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

/- The cubic generalized Eisenstein argument follows the 3*11^r method of
the public A005259 cubic proof notes of 2026-12-05 (03:36 UTC). The cubic lift,
matrix powers, and obstruction certificates here are for the prime 37. -/
open Polynomial
open scoped BigOperators
namespace AperyCubic37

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


noncomputable def q (R : Type*) [CommRing R] : R[X] := X^3 + (30*X^2 + 27*X + 21)

theorem q_monic {R : Type*} [CommRing R] [Nontrivial R] : (q R).Monic := by
  apply monic_X_pow_add
  compute_degree
  norm_num

theorem q_degree {R : Type*} [CommRing R] [Nontrivial R] : (q R).natDegree = 3 := by
  unfold q
  compute_degree <;> norm_num

theorem q_map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) :
    (q R).map f = q S := by
  simp [q]

theorem ap_three {R : Type*} [CommRing R] :
    ap R 3 = 1+144*X+900*X^2+400*X^3 := by
  norm_num [ap,Finset.sum_range_succ,← C_mul_X_pow_eq_monomial,Nat.choose]

theorem q_irred : Irreducible (q (ZMod 37)) := by
  let _ : Fact (Nat.Prime 37) := ⟨by decide⟩
  apply (q_monic.irreducible_iff_roots_eq_zero_of_degree_le_three (by rw [q_degree]; decide) (by rw [q_degree])).2
  apply Multiset.eq_zero_iff_forall_notMem.mpr
  intro t ht
  have root := (mem_roots (q_monic.ne_zero)).mp ht
  have test : ∀ z : ZMod 37, z^3 + (30*z^2 + 27*z + 21) ≠ 0 := by decide
  exact test t (by simpa [Polynomial.IsRoot,q] using root)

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

theorem ap_scaled (r : ℕ)
    (S : (ap ℤ (3*37^r)).map (Int.castRingHom (ZMod 1369)) =
      1 + 144*X^(37^r) + 900*X^(2*37^r) + 400*X^(3*37^r)) :
    ap (ZMod 1369) (3*37^r) = expand (ZMod 1369) (37^r) (ap (ZMod 1369) 3) := by
  rw [ap_map] at S
  rw [S, ap_three]
  simp only [map_add, map_mul, map_pow, map_one, map_ofNat, expand_X]
  rw [← pow_mul, ← pow_mul]
  congr 3 <;> ring

theorem scaled_mod (r : ℕ) (S : (ap ℤ (3*37^r)).map (Int.castRingHom (ZMod 1369)) =
      1 + 144*X^(37^r) + 900*X^(2*37^r) + 400*X^(3*37^r)) : ap (ZMod 37) (3*37^r) = ap (ZMod 37) 3 ^ (37^r) := by
  let _ : Fact (Nat.Prime 37) := ⟨by decide⟩
  let red := ZMod.castHom (by decide : 37∣1369) (ZMod 37)
  have h := congrArg (Polynomial.map red) (ap_scaled r S)
  rw [ap_map,map_expand,ap_map] at h
  rw [h]
  clear h S
  induction r with
  | zero => simp
  | succ r ih =>
    rw [pow_succ,← expand_expand,ZMod.expand_card,map_pow,ih,pow_mul]

theorem seed_identity : ap (ZMod 37) 3 = C 30 * q (ZMod 37) := by
  rw [ap_three,q]
  rw [C_ofNat]
  ring_nf
  reduce_mod_char

theorem seed_lc (r : ℕ) (S : (ap ℤ (3*37^r)).map (Int.castRingHom (ZMod 1369)) =
      1 + 144*X^(37^r) + 900*X^(2*37^r) + 400*X^(3*37^r)) :
    algebraMap ℤ (ZMod 37) (ap ℤ (3*37^r)).leadingCoeff = (30 : ZMod 37)^(37^r) := by
  let _ : Fact (Nat.Prime 37) := ⟨by decide⟩
  let n := 3*37^r
  have h : ap (ZMod 37) n = C (30^(37^r)) * q (ZMod 37)^(37^r) := by
    rw [scaled_mod r S,seed_identity,mul_pow,map_pow]
  have zero4 : (30 : ZMod 37)^(37^r) ≠ 0 := by
    exact pow_ne_zero _ (by decide)
  have deg : (ap (ZMod 37) n).natDegree = n := by
    rw [h,natDegree_C_mul zero4,natDegree_pow,q_degree]
    dsimp [n]
    omega
  change algebraMap ℤ (ZMod 37) (ap ℤ n).leadingCoeff = _
  rw [← coeff_natDegree,ap_deg,← coeff_map,ap_map]
  calc
    _ = (ap (ZMod 37) n).leadingCoeff := (congrArg (ap (ZMod 37) n).coeff deg.symm).trans coeff_natDegree
    _ = _ := by rw [h,leadingCoeff_mul,leadingCoeff_C,(q_monic.pow _).leadingCoeff,mul_one]

abbrev M := Matrix (Fin 3) (Fin 3) (ZMod 1369)

def m0 : M := !![0, 0, 1348; 1, 0, 1342; 0, 1, 1339]

def m1 : M := !![1122, 509, 118; 897, 603, 74; 1084, 1233, 576]

def m2 : M := !![1364, 675, 680; 1285, 1254, 767; 359, 98, 1052]

def m3 : M := !![1184, 185, 571; 556, 444, 528; 1295, 38, 673]

theorem q_zero : m0^3 + 30*m0^2 + 27*m0 + 21 = 0 := by decide

theorem cycle0 : m0 ^ 37 = m1 := by
  have h2 : m0^2 = !![0, 1348, 630; 0, 1342, 789; 1, 1339, 873] := by
    decide
  have h4 : m0^4 = !![630, 833, 880; 789, 332, 791; 873, 610, 1198] := by
    rw [show (4 : ℕ) = 2+2 by decide, pow_add, h2]
    decide
  have h8 : m0^8 = !![238, 633, 479; 1159, 74, 271; 361, 1281, 1345] := by
    rw [show (8 : ℕ) = 4+4 by decide, pow_add, h4]
    decide
  have h16 : m0^16 = !![803, 647, 249; 824, 657, 576; 1273, 966, 426] := by
    rw [show (16 : ℕ) = 8+8 by decide, pow_add, h8]
    decide
  have h32 : m0^32 = !![1335, 969, 1038; 522, 234, 739; 345, 1124, 739] := by
    rw [show (32 : ℕ) = 16+16 by decide, pow_add, h16]
    decide
  rw [show (37 : ℕ) = (32+4)+1 by decide, pow_add, pow_add, h32, h4, pow_one]
  decide

theorem cycle1 : m1 ^ 37 = m2 := by
  have h2 : m1^2 = !![695, 876, 1193; 1169, 1039, 63; 545, 1247, 592] := by
    decide
  have h4 : m1^4 = !![1079, 331, 1170; 1036, 1309, 1053; 245, 531, 438] := by
    rw [show (4 : ℕ) = 2+2 by decide, pow_add, h2]
    decide
  have h8 : m1^8 = !![417, 259, 114; 798, 750, 210; 444, 1168, 1304] := by
    rw [show (8 : ℕ) = 4+4 by decide, pow_add, h4]
    decide
  have h16 : m1^16 = !![1321, 63, 57; 494, 33, 723; 1366, 584, 310] := by
    rw [show (16 : ℕ) = 8+8 by decide, pow_add, h8]
    decide
  have h32 : m1^32 = !![399, 856, 247; 4, 1304, 978; 220, 249, 679] := by
    rw [show (32 : ℕ) = 16+16 by decide, pow_add, h16]
    decide
  rw [show (37 : ℕ) = (32+4)+1 by decide, pow_add, pow_add, h32, h4, pow_one]
  decide

theorem cycle2 : m2 ^ 37 = m3 := by
  have h2 : m2^2 = !![1261, 699, 323; 681, 204, 332; 749, 115, 861] := by
    decide
  have h4 : m2^4 = !![1302, 205, 244; 543, 1, 1301; 251, 1227, 154] := by
    rw [show (4 : ℕ) = 2+2 by decide, pow_add, h2]
    decide
  have h8 : m2^8 = !![447, 1106, 443; 485, 500, 111; 860, 696, 155] := by
    rw [show (8 : ℕ) = 4+4 by decide, pow_add, h4]
    decide
  have h16 : m2^16 = !![95, 400, 656; 310, 1196, 70; 1024, 1077, 373] := by
    rw [show (16 : ℕ) = 8+8 by decide, pow_add, h8]
    decide
  have h32 : m2^32 = !![1166, 395, 972; 954, 696, 1058; 1285, 736, 520] := by
    rw [show (32 : ℕ) = 16+16 by decide, pow_add, h16]
    decide
  rw [show (37 : ℕ) = (32+4)+1 by decide, pow_add, pow_add, h32, h4, pow_one]
  decide

theorem cycle3 : m3 ^ 37 = m1 := by
  have h2 : m3^2 = !![370, 1163, 1222; 888, 1083, 974; 75, 7, 873] := by
    decide
  have h4 : m3^4 = !![445, 833, 1324; 1159, 147, 384; 873, 980, 865] := by
    rw [show (4 : ℕ) = 2+2 by decide, pow_add, h2]
    decide
  have h8 : m3^8 = !![238, 4, 812; 86, 1221, 1048; 65, 874, 1012] := by
    rw [show (8 : ℕ) = 4+4 by decide, pow_add, h4]
    decide
  have h16 : m3^16 = !![248, 906, 656; 565, 435, 576; 348, 1077, 981] := by
    rw [show (16 : ℕ) = 8+8 by decide, pow_add, h8]
    decide
  have h32 : m3^32 = !![817, 118, 150; 411, 382, 702; 1233, 384, 1183] := by
    rw [show (32 : ℕ) = 16+16 by decide, pow_add, h16]
    decide
  rw [show (37 : ℕ) = (32+4)+1 by decide, pow_add, pow_add, h32, h4, pow_one]
  decide

theorem cycle_pos (r : ℕ) : m0^(37^(r+1))=m1 ∨ m0^(37^(r+1))=m2 ∨ m0^(37^(r+1))=m3 := by
  induction r with
  | zero => exact Or.inl (by simpa using cycle0)
  | succ r ih =>
    rw [pow_succ (37:ℕ) (r+1),pow_mul]
    rcases ih with h | h | h
    · exact Or.inr (Or.inl (h ▸ cycle1))
    · exact Or.inr (Or.inr (h ▸ cycle2))
    · exact Or.inl (h ▸ cycle3)

theorem residual1 : 1+144*m1+900*m1^2+400*m1^3 ≠ 0 := by
  decide

theorem residual2 : 1+144*m2+900*m2^2+400*m2^3 ≠ 0 := by
  decide

theorem residual3 : 1+144*m3+900*m3^2+400*m3^3 ≠ 0 := by
  decide


theorem residual0 : 1+144*m0+900*m0^2+400*m0^3 ≠ 0 := by
  decide


theorem kernel_square :
    (RingHom.ker (algebraMap ℤ (ZMod 37)))^2 = RingHom.ker (Int.castRingHom (ZMod 1369)) := by
  change (RingHom.ker (Int.castRingHom (ZMod 37)))^2 = _
  rw [ZMod.ker_intCastRingHom,ZMod.ker_intCastRingHom,Ideal.span_singleton_pow]
  norm_num

theorem to_mod_sq {g : ℤ[X]}
    (hg : g.map (Ideal.Quotient.mk ((RingHom.ker (algebraMap ℤ (ZMod 37)))^2)) = 0) :
    g.map (Int.castRingHom (ZMod 1369)) = 0 := by
  ext k
  rw [coeff_map,coeff_zero]
  apply RingHom.mem_ker.mp
  rw [← kernel_square]
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  rw [← coeff_map,hg,coeff_zero]

theorem no_division (r : ℕ) (S : (ap ℤ (3*37^r)).map (Int.castRingHom (ZMod 1369)) =
      1 + 144*X^(37^r) + 900*X^(2*37^r) + 400*X^(3*37^r)) : ¬ q (ZMod 1369) ∣ ap (ZMod 1369) (3*37^r) := by
  intro ⟨w,hw⟩
  have rz : (aeval m0) (q (ZMod 1369)) = 0 := by simpa [q,add_assoc,map_ofNat] using q_zero
  have ev : (aeval m0) (ap (ZMod 1369) (3*37^r)) = 0 := by rw [hw,map_mul,rz,zero_mul]
  rw [ap_scaled r S,expand_aeval,ap_three] at ev
  simp only [map_add,map_mul,map_pow,map_one,map_ofNat,aeval_X] at ev
  cases r with
  | zero => exact residual0 (by simpa using ev)
  | succ r =>
    rcases cycle_pos r with h | h | h
    · exact residual1 (h ▸ ev)
    · exact residual2 (h ▸ ev)
    · exact residual3 (h ▸ ev)

theorem family_int (r : ℕ) (S : (ap ℤ (3*37^r)).map (Int.castRingHom (ZMod 1369)) =
      1 + 144*X^(37^r) + 900*X^(2*37^r) + 400*X^(3*37^r)) : Irreducible (ap ℤ (3*37^r)) := by
  let _ : Fact (Nat.Prime 37) := ⟨by decide⟩
  let _ : Nontrivial (ZMod 1369) := ⟨0,1,by decide⟩
  apply generalizedEisenstein (K := ZMod 37) (q := q ℤ) (p := 37^r)
  · simpa only [q_map] using q_irred
  · exact q_monic
  · exact ap_primitive _
  · rw [ap_deg]
    positivity
  · rw [seed_lc r S]
    exact pow_ne_zero _ (by decide)
  · rw [ap_map,q_map,scaled_mod r S,seed_identity,mul_pow,seed_lc r S,map_pow]
  · intro h
    have z := to_mod_sq h
    rw [map_modByMonic _ q_monic,q_map,ap_map] at z
    exact no_division r S ((modByMonic_eq_zero_iff_dvd q_monic).mp z)

theorem family (r : ℕ) (S : (ap ℤ (3*37^r)).map (Int.castRingHom (ZMod 1369)) =
      1 + 144*X^(37^r) + 900*X^(2*37^r) + 400*X^(3*37^r)) : Irreducible (ap ℚ (3*37^r)) := by
  have h := (Polynomial.IsPrimitive.Int.irreducible_iff_irreducible_map_cast (ap_primitive _)).mp (family_int r S)
  rwa [ap_map] at h


theorem degree_three_times_thirtyseven_pow (r : ℕ) (S : (ap ℤ (3*37^r)).map (Int.castRingHom (ZMod 1369)) =
      1 + 144*X^(37^r) + 900*X^(2*37^r) + 400*X^(3*37^r)) :
    Irreducible (∑ k ∈ Finset.range (3*37^r+1),
      C (((3*37^r).choose k : ℚ)^2 * ((3*37^r+k).choose k : ℚ)^2) * X^k) := by
  simpa only [ap,C_mul_X_pow_eq_monomial,mul_pow] using family r S


end AperyCubic37

namespace AperyCubic37

/-- Sun's Apéry polynomial in every degree three times a power of 37 is irreducible over ℚ. -/
theorem irreducible_three_mul_pow (a : ℕ) :
    Irreducible (OMA.S_oeis_a005259.aperyPoly (3 * 37 ^ a)) := by
  haveI : Fact (Nat.Prime 37) := ⟨by decide⟩
  apply degree_three_times_thirtyseven_pow a
  exact AperyArithmetic.integral_tower 37 a _ (ap_coeff_int _)

end AperyCubic37

theorem OMA.solution : OMA.R_oeis_a005259_R2_H3_R1.H1 := by
  intro a
  exact AperyCubic37.irreducible_three_mul_pow (a + 1)
