import OMAReductions.R_oeis_a332018_R1

/-!
# Four accelerated steps of A332018 for inputs congruent to 5 modulo 12

Write q for the full product of the powers of 2 and 3 dividing 5x+1.
The first q is 2. If the second iterate is at least the start, the second q
is either 6 or 12. The affine numerator and exact unit residue at each later
step leave the 18 and 6 progressions below after four steps. Each pair is
(modulus, residue). Inputs outside these tables return to or below their
starting value within four steps. The full pointwise assertion on the
listed progressions remains open. The theorems six_long and twelve_long
give arbitrarily large inputs in each branch whose first 2m iterates are
all strictly above the input, for any prescribed m.

Sequence: https://oeis.org/A332018 . Registered statement by @stoyanov-x.
Uses the merged parent reduction by @perturbedmuffin.
Arithmetic and reduction: @jiyongparkphysics.
-/

namespace OMA.R_oeis_a332018_R1_H2_R1

open OMA.S_oeis_a332018

/-- Multiplying by a product of powers of 2 and 3 does not change the part
coprime to 6. This includes the input zero. -/
theorem strip_smooth_mul (i j n : ℕ) :
    removeTwoThree ((2 ^ i * 3 ^ j) * n) = removeTwoThree n := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  have hd : 0 < 2 ^ i * 3 ^ j := by positivity
  unfold removeTwoThree
  rw [padicValNat.mul (p := 2) hd.ne' hn, padicValNat.mul (p := 3) hd.ne' hn,
    padicValNat_mul_pow_left i j (by decide : 2 ≠ 3),
    padicValNat_mul_pow_right i j (by decide : 3 ≠ 2), pow_add, pow_add]
  rw [show 2 ^ i * 2 ^ padicValNat 2 n * (3 ^ j * 3 ^ padicValNat 3 n) =
      (2 ^ i * 3 ^ j) * (2 ^ padicValNat 2 n * 3 ^ padicValNat 3 n) by ac_rfl]
  exact Nat.mul_div_mul_left _ _ hd

theorem strip_of_unit {n : ℕ} (hn : n % 6 = 1 ∨ n % 6 = 5) :
    removeTwoThree n = n := by
  have h2 : ¬ 2 ∣ n := by omega
  have h3 : ¬ 3 ∣ n := by omega
  simp [removeTwoThree, padicValNat.eq_zero_of_not_dvd h2,
    padicValNat.eq_zero_of_not_dvd h3]

theorem a_of_unit {n : ℕ} (hn : n % 6 = 1 ∨ n % 6 = 5) :
    a n = removeTwoThree (5 * n + 1) := by
  unfold a
  rw [if_neg (by omega)]

/-- Evaluate an accelerated step from a given factorization with coprime
residual. Both residue hypotheses use the usual representatives modulo 6. -/
theorem a_of_factorization {n r : ℕ} (i j : ℕ) (hn : n % 6 = 1 ∨ n % 6 = 5)
    (heq : 5 * n + 1 = (2 ^ i * 3 ^ j) * r) (hr : r % 6 = 1 ∨ r % 6 = 5) :
    a n = r := by
  rw [a_of_unit hn, heq, strip_smooth_mul, strip_of_unit hr]

theorem exact_strip_factor {m : ℕ} (hm : 0 < m) :
    let d := 2 ^ padicValNat 2 m * 3 ^ padicValNat 3 m
    d * removeTwoThree m = m ∧
      (removeTwoThree m % 6 = 1 ∨ removeTwoThree m % 6 = 5) := by
  let i := padicValNat 2 m
  let j := padicValNat 3 m
  let d := 2 ^ i * 3 ^ j
  have hc : Nat.Coprime (2 ^ i) (3 ^ j) := Nat.Coprime.pow i j (by decide)
  have hdiv : d ∣ m := hc.mul_dvd_of_dvd_of_dvd pow_padicValNat_dvd pow_padicValNat_dvd
  change d * (m / d) = m ∧ (m / d % 6 = 1 ∨ m / d % 6 = 5)
  have hprod : d * (m / d) = m := Nat.mul_div_cancel' hdiv
  have hpos : m / d ≠ 0 := by
    intro hz
    rw [hz, mul_zero] at hprod
    omega
  have hv2 : padicValNat 2 (m / d) = 0 := by
    rw [padicValNat.div_of_dvd hdiv, padicValNat_mul_pow_left i j (by decide : 2 ≠ 3)]
    exact Nat.sub_self _
  have hv3 : padicValNat 3 (m / d) = 0 := by
    rw [padicValNat.div_of_dvd hdiv, padicValNat_mul_pow_right i j (by decide : 3 ≠ 2)]
    exact Nat.sub_self _
  have h2 : ¬ 2 ∣ m / d := fun h => by
    have := one_le_padicValNat_of_dvd hpos h
    omega
  have h3 : ¬ 3 ∣ m / d := fun h => by
    have := one_le_padicValNat_of_dvd hpos h
    omega
  exact ⟨hprod, by omega⟩

/-- The denominator of one actual accelerated step and its coprime output. -/
theorem step_factor {n : ℕ} (hu : n % 6 = 1 ∨ n % 6 = 5) :
    ∃ d i j : ℕ, 0 < i ∧ d = 2 ^ i * 3 ^ j ∧
      (a n % 6 = 1 ∨ a n % 6 = 5) ∧ d * a n = 5 * n + 1 := by
  let m := 5 * n + 1
  have hm : 0 < m := by dsimp [m]; omega
  have h2 : 2 ∣ m := by dsimp [m]; omega
  obtain ⟨hprod, hout⟩ := exact_strip_factor hm
  rw [a_of_unit hu]
  exact ⟨_, _, _, one_le_padicValNat_of_dvd hm.ne' h2, rfl, hout, hprod⟩

theorem first_value {n : ℕ} (hr : n % 12 = 5) :
    2 * a n = 5 * n + 1 ∧ a n % 6 = 1 := by
  let k := n / 12
  have hn : n = 12 * k + 5 := by dsimp [k]; omega
  have he : a n = 30*k+13 := by
    apply a_of_factorization 1 0 (Or.inr (by omega))
    · norm_num
      omega
    · left; omega
  rw [he]
  omega

private theorem denominator_le {d y A n B : ℕ} (hB : B < n) (hy : n ≤ y)
    (he : d*y = A*n+B) : d ≤ A := by
  by_contra! h
  have hp := Nat.mul_le_mul (show A+1 ≤ d by omega) hy
  rw [he, Nat.add_mul, one_mul] at hp
  omega

theorem small_smooth_factor {i j d : ℕ} (hi : 0 < i)
    (hd : d = 2^i*3^j) (hb : d ≤ 26) :
    d = 2 ∨ d = 4 ∨ d = 6 ∨ d = 8 ∨ d = 12 ∨ d = 16 ∨ d = 18 ∨ d = 24 := by
  have h2 : 2^i ≤ d := by rw [hd]; exact Nat.le_mul_of_pos_right _ (by positivity)
  have h3 : 3^j ≤ d := by rw [hd, Nat.mul_comm]; exact Nat.le_mul_of_pos_right _ (by positivity)
  have hi' : i ≤ 4 := by
    by_contra! h
    have := Nat.pow_le_pow_right (by decide : 0 < 2) (show 5 ≤ i by omega)
    omega
  have hj' : j ≤ 2 := by
    by_contra! h
    have := Nat.pow_le_pow_right (by decide : 0 < 3) (show 3 ≤ j by omega)
    omega
  interval_cases i <;> interval_cases j <;> norm_num at *
  all_goals omega

theorem normalized_window {n x₁ x₂ x₃ x₄ d₂ d₃ d₄ : ℕ}
    (hn : 10000 < n) (e₁ : 2*x₁ = 5*n+1)
    (e₂ : d₂*x₂ = 5*x₁+1) (e₃ : d₃*x₃ = 5*x₂+1) (e₄ : d₄*x₄ = 5*x₃+1)
    (h₂ : n ≤ x₂) (h₃ : n ≤ x₃) (h₄ : n ≤ x₄) :
    (2*d₂)*x₂ = 25*n+7 ∧
    (2*d₂*d₃)*x₃ = 125*n+35+2*d₂ ∧
    (2*d₂*d₃*d₄)*x₄ = 625*n+175+5*(2*d₂)+2*d₂*d₃ ∧
    2*d₂ ≤ 25 ∧ 2*d₂*d₃ ≤ 125 ∧ 2*d₂*d₃*d₄ ≤ 625 := by
  have a₂ : (2*d₂)*x₂ = 25*n+7 := by
    rw [Nat.mul_assoc, e₂]; omega
  have a₃ : (2*d₂*d₃)*x₃ = 125*n+35+2*d₂ := by
    rw [Nat.mul_assoc, e₃]; nlinarith only [a₂]
  have a₄ : (2*d₂*d₃*d₄)*x₄ = 625*n+175+5*(2*d₂)+2*d₂*d₃ := by
    rw [Nat.mul_assoc, e₄]; nlinarith only [a₃]
  have b₂ : 2*d₂ ≤ 25 := denominator_le (by omega) h₂ a₂
  have b₃ : 2*d₂*d₃ ≤ 125 := denominator_le (B := 35+2*d₂) (by omega) h₃ (by omega)
  have b₄ : 2*d₂*d₃*d₄ ≤ 625 :=
    denominator_le (B := 175+5*(2*d₂)+2*d₂*d₃) (by omega) h₄ (by omega)
  exact ⟨a₂,a₃,a₄,b₂,b₃,b₄⟩

theorem unit_mod {D y z : ℕ} (hz : y % 6 = 1 ∨ y % 6 = 5) (he : D*y = z) :
    z % (6*D) = D ∨ z % (6*D) = 5*D := by
  subst z
  rw [Nat.mul_comm 6 D, Nat.mul_mod_mul_left]
  rcases hz with h | h <;> simp [h, Nat.mul_comm]

theorem history_four {n : ℕ} (hn : 10000 < n) (hr : n % 12 = 5)
    (h₂ : n ≤ a (a n)) (h₃ : n ≤ a (a (a n))) (h₄ : n ≤ a (a (a (a n)))) :
    ∃ d₂ ∈ ([6,12] : List ℕ), ∃ d₃ ∈ ([2,4,6,8] : List ℕ),
      ∃ d₄ ∈ ([2,4,6,8,12,16,18,24] : List ℕ),
        2*d₂*d₃ ≤ 125 ∧ 2*d₂*d₃*d₄ ≤ 625 ∧
        ((25*n+7) % (6*(2*d₂)) = 2*d₂ ∨ (25*n+7) % (6*(2*d₂)) = 5*(2*d₂)) ∧
        ((125*n+35+2*d₂) % (6*(2*d₂*d₃)) = 2*d₂*d₃ ∨
          (125*n+35+2*d₂) % (6*(2*d₂*d₃)) = 5*(2*d₂*d₃)) ∧
        ((625*n+175+5*(2*d₂)+2*d₂*d₃) % (6*(2*d₂*d₃*d₄)) = 2*d₂*d₃*d₄ ∨
          (625*n+175+5*(2*d₂)+2*d₂*d₃) % (6*(2*d₂*d₃*d₄)) = 5*(2*d₂*d₃*d₄)) := by
  obtain ⟨e₁,f₁⟩ := first_value hr
  obtain ⟨d₂,i₂,j₂,hi₂,hd₂,f₂,e₂⟩ := step_factor (Or.inl f₁)
  obtain ⟨d₃,i₃,j₃,hi₃,hd₃,f₃,e₃⟩ := step_factor f₂
  obtain ⟨d₄,i₄,j₄,hi₄,hd₄,f₄,e₄⟩ := step_factor f₃
  obtain ⟨s₂,s₃,s₄,b₂,b₃,b₄⟩ := normalized_window hn e₁ e₂ e₃ e₄ h₂ h₃ h₄
  have h3d : 3 ∣ d₂ := by
    have h : 3 ∣ d₂ * a (a n) := by rw [e₂]; omega
    exact (Nat.prime_three.dvd_mul.mp h).resolve_right (by omega)
  have c₂ := small_smooth_factor hi₂ hd₂ (by omega)
  have c₂' : d₂ = 6 ∨ d₂ = 12 := by omega
  have b₃' : d₃ ≤ 10 := by
    have := Nat.mul_le_mul_right d₃ (show 12 ≤ 2*d₂ by omega)
    omega
  have c₃ := small_smooth_factor hi₃ hd₃ (by omega)
  have c₃' : d₃ = 2 ∨ d₃ = 4 ∨ d₃ = 6 ∨ d₃ = 8 := by omega
  have b₄' : d₄ ≤ 26 := by
    have h := Nat.mul_le_mul (show 12 ≤ 2*d₂ by omega) (show 2 ≤ d₃ by omega)
    have := Nat.mul_le_mul_right d₄ (show 24 ≤ 2*d₂*d₃ by omega)
    omega
  have c₄ := small_smooth_factor hi₄ hd₄ b₄'
  refine ⟨d₂, by simpa using c₂', d₃, by simpa using c₃', d₄, by simpa using c₄,
          b₃,b₄,unit_mod f₂ s₂,unit_mod f₃ s₃,unit_mod f₄ s₄⟩

private theorem four_lookup (n q d e : ℕ) (L : List (ℕ × ℕ))
    (h₁ : n % 12 = 5)
    (h₂ : (25*n+7) % (12*q) = 2*q ∨ (25*n+7) % (12*q) = 5*(2*q))
    (h₃ : (125*n+(35+2*q)) % (12*q*d) = 2*q*d ∨
          (125*n+(35+2*q)) % (12*q*d) = 5*(2*q*d))
    (h₄ : (625*n+(175+10*q+2*q*d)) % (12*q*d*e) = 2*q*d*e ∨
          (625*n+(175+10*q+2*q*d)) % (12*q*d*e) = 5*(2*q*d*e))
    (cert : ∀ b : Bool,
      let M := 12*q*d*e
      let C := 175+10*q+2*q*d
      let z := if b then 5*(2*q*d*e) else 2*q*d*e
      let r := (1605265 * (z + 10*M - C)) % M
      Nat.gcd M 625 = 1 ∧ (625*r+C) % M = z ∧
      (r % 12 = 5 →
        ((25*r+7) % (12*q) = 2*q ∨ (25*r+7) % (12*q) = 5*(2*q)) →
        ((125*r+(35+2*q)) % (12*q*d) = 2*q*d ∨
         (125*r+(35+2*q)) % (12*q*d) = 5*(2*q*d)) →
        ∃ p ∈ L, p.1 ∣ M ∧ r % p.1 = p.2)) :
    ∃ p ∈ L, n % p.1 = p.2 := by
  let M := 12*q*d*e
  let C := 175+10*q+2*q*d
  obtain ⟨b, hb⟩ : ∃ b : Bool, (625*n+C) % M = (if b then 5*(2*q*d*e) else 2*q*d*e) := by
    rcases h₄ with h | h
    · exact ⟨false, h⟩
    · exact ⟨true, h⟩
  let z := if b then 5*(2*q*d*e) else 2*q*d*e
  let r := (1605265 * (z + 10*M - C)) % M
  obtain ⟨hc, hr, htable⟩ := cert b
  have hmul : 625*n+C ≡ 625*r+C [MOD M] := hb.trans hr.symm
  have heq : n ≡ r [MOD M] :=
    Nat.ModEq.cancel_left_of_coprime hc (Nat.ModEq.add_right_cancel' C hmul)
  have hdiv₁ : 12 ∣ M := ⟨q*d*e, by dsimp [M]; ring⟩
  have hdiv₂ : 12*q ∣ M := ⟨d*e, by dsimp [M]; ring⟩
  have hdiv₃ : 12*q*d ∣ M := ⟨e, rfl⟩
  have hmod₁ : n % 12 = r % 12 := heq.of_dvd hdiv₁
  have hmod₂ : (25*n+7) % (12*q) = (25*r+7) % (12*q) :=
    ((heq.of_dvd hdiv₂).mul_left 25).add_right 7
  have hmod₃ : (125*n+(35+2*q)) % (12*q*d) = (125*r+(35+2*q)) % (12*q*d) :=
    ((heq.of_dvd hdiv₃).mul_left 125).add_right (35+2*q)
  obtain ⟨p, hp, hdiv, hres⟩ := htable (hmod₁.symm.trans h₁) (hmod₂ ▸ h₂) (hmod₃ ▸ h₃)
  exact ⟨p, hp, Eq.trans (show n % p.1 = r % p.1 from heq.of_dvd hdiv) hres⟩

/-- Surviving four steps with second denominator 6 requires one of these
explicit congruence classes. The 2,3-unit residues are 1 and 5 modulo 6. -/
theorem residues_four_six (n d e : ℕ)
    (hd : d ∈ [2, 4, 6, 8]) (he : e ∈ [2, 4, 6, 8, 12, 16, 18, 24])
    (hD₃ : 2*6*d ≤ 125) (hD₄ : 2*6*d*e ≤ 625) (h₁ : n % 12 = 5)
    (h₂ : (25*n+7) % (12*6) = 2*6 ∨ (25*n+7) % (12*6) = 5*(2*6))
    (h₃ : (125*n+(35+2*6)) % (12*6*d) = 2*6*d ∨
          (125*n+(35+2*6)) % (12*6*d) = 5*(2*6*d))
    (h₄ : (625*n+(175+10*6+2*6*d)) % (12*6*d*e) = 2*6*d*e ∨
          (625*n+(175+10*6+2*6*d)) % (12*6*d*e) = 5*(2*6*d*e)) :
    ∃ p ∈ ([(864, 221), (864, 797), (1728, 365), (1728, 1517),
      (2592, 509), (2592, 1373), (3456, 653), (3456, 2957),
      (576, 149), (1152, 1013), (2304, 1589), (864, 749),
      (1728, 317), (2592, 173), (2592, 1037), (3456, 2909),
      (3456, 581), (3456, 2885)] : List (ℕ × ℕ)), n % p.1 = p.2 := by
  apply four_lookup n 6 d e _ h₁ h₂ h₃ h₄
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd he
  rcases hd with rfl | rfl | rfl | rfl <;>
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    norm_num at hD₃ <;> norm_num at hD₄ <;> decide

/-- Surviving four steps with second denominator 12 requires one of these
explicit congruence classes. The 2,3-unit residues are 1 and 5 modulo 6. -/
theorem residues_four_twelve (n d e : ℕ)
    (hd : d ∈ [2, 4, 6, 8]) (he : e ∈ [2, 4, 6, 8, 12, 16, 18, 24])
    (hD₃ : 2*12*d ≤ 125) (hD₄ : 2*12*d*e ≤ 625) (h₁ : n % 12 = 5)
    (h₂ : (25*n+7) % (12*12) = 2*12 ∨ (25*n+7) % (12*12) = 5*(2*12))
    (h₃ : (125*n+(35+2*12)) % (12*12*d) = 2*12*d ∨
          (125*n+(35+2*12)) % (12*12*d) = 5*(2*12*d))
    (h₄ : (625*n+(175+10*12+2*12*d)) % (12*12*d*e) = 2*12*d*e ∨
          (625*n+(175+10*12+2*12*d)) % (12*12*d*e) = 5*(2*12*d*e)) :
    ∃ p ∈ ([(1728, 281), (1728, 857), (3456, 1145), (3456, 3449),
      (1152, 713), (2304, 1289)] : List (ℕ × ℕ)), n % p.1 = p.2 := by
  apply four_lookup n 12 d e _ h₁ h₂ h₃ h₄
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd he
  rcases hd with rfl | rfl | rfl | rfl <;>
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    norm_num at hD₃ <;> norm_num at hD₄ <;> decide

private theorem six_pair {n m : ℕ} (h : 6 * 12^(m+1) ∣ 13*n+7) :
    n < a n ∧ n < a (a n) ∧ 6*12^m ∣ 13*a (a n)+7 := by
  obtain ⟨k, hk⟩ := h
  rw [pow_succ] at hk
  have hd : 72 ∣ 13*n+7 := ⟨12^m*k, by rw [hk]; ring⟩
  have hmod : 13*n+7 ≡ 13*5+7 [MOD 72] := Nat.dvd_iff_mod_eq_zero.mp hd
  have hnmod : n ≡ 5 [MOD 72] :=
    Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 72 13 = 1)
      (Nat.ModEq.add_right_cancel' 7 hmod)
  change n % 72 = 5 at hnmod
  let u := n / 72
  have hu : n = 72*u+5 := by dsimp [u]; omega
  have h₁ : a n = 180*u+13 :=
    a_of_factorization 1 0 (by omega) (by norm_num; omega) (by omega)
  have h₂ : a (180*u+13) = 150*u+11 :=
    a_of_factorization 1 1 (by omega) (by norm_num; omega) (by omega)
  rw [h₁, h₂]
  exact ⟨by omega, by omega, 25*k, by nlinarith only [hk, hu]⟩

private theorem twelve_pair {n m : ℕ} (h : 6*24^(m+1) ∣ n+7) :
    n < a n ∧ n < a (a n) ∧ 6*24^m ∣ a (a n)+7 := by
  obtain ⟨k, hk⟩ := h
  rw [pow_succ] at hk
  have hd : 144 ∣ n+7 := ⟨24^m*k, by rw [hk]; ring⟩
  let u := n / 144
  have hu : n = 144*u+137 := by dsimp [u]; omega
  have h₁ : a n = 360*u+343 :=
    a_of_factorization 1 0 (by omega) (by norm_num; omega) (by omega)
  have h₂ : a (360*u+343) = 150*u+143 :=
    a_of_factorization 2 1 (by omega) (by norm_num; omega) (by omega)
  rw [h₁, h₂]
  exact ⟨by omega, by omega, 25*k, by nlinarith only [hk, hu]⟩

private theorem pair_window (D : ℕ) (w : ℕ → ℕ)
    (step : ∀ {n m : ℕ}, 6*D^(m+1) ∣ w n →
      n < a n ∧ n < a (a n) ∧ 6*D^m ∣ w (a (a n)))
    (m n : ℕ) (h : 6*D^m ∣ w n) (j : ℕ) (hj : 0 < j) (hjm : j ≤ 2*m) :
    n < a^[j] n := by
  induction m generalizing n j with
  | zero => omega
  | succ m ih =>
    obtain ⟨h₁, h₂, hn⟩ := step h
    match j with
    | 0 => omega
    | 1 => simpa using h₁
    | k + 2 =>
      rw [Function.iterate_add_apply]
      change n < a^[k] (a (a n))
      cases k with
      | zero => exact h₂
      | succ k => exact h₂.trans (ih (a (a n)) hn (k+1) (by omega) (by omega))

private theorem six_starts (m N : ℕ) : ∃ n > N, 6*12^m ∣ 13*n+7 := by
  induction m with
  | zero => exact ⟨6*N+5, by omega, 13*N+12, by simp; omega⟩
  | succ m ih =>
    obtain ⟨n,hn,k,hk⟩ := ih
    exact ⟨144*n+77, by omega, 12*k, by rw [pow_succ]; nlinarith only [hk]⟩

private theorem twelve_starts (m N : ℕ) : ∃ n > N, 6*24^m ∣ n+7 := by
  induction m with
  | zero => exact ⟨6*N+5, by omega, N+2, by simp; omega⟩
  | succ m ih =>
    obtain ⟨n,hn,k,hk⟩ := ih
    exact ⟨24*n+161, by omega, k, by rw [pow_succ]; nlinarith only [hk]⟩

/-- The (2,6) denominator pattern allows arbitrarily long windows above n. -/
theorem six_long (m N : ℕ) : ∃ n > N, 6*12^m ∣ 13*n+7 ∧
    ∀ j : ℕ, 0 < j → j ≤ 2*m → n < a^[j] n := by
  obtain ⟨n, hn, h⟩ := six_starts m N
  exact ⟨n, hn, h, pair_window 12 (fun x => 13*x+7) six_pair m n h⟩

/-- The (2,12) denominator pattern allows arbitrarily long windows above n. -/
theorem twelve_long (m N : ℕ) : ∃ n > N, 6*24^m ∣ n+7 ∧
    ∀ j : ℕ, 0 < j → j ≤ 2*m → n < a^[j] n := by
  obtain ⟨n, hn, h⟩ := twelve_starts m N
  exact ⟨n, hn, h, pair_window 24 (fun x => x+7) twelve_pair m n h⟩

/-- Surviving progressions with second denominator 6. -/
def H1 : Prop := ∀ n : ℕ, 10000 < n →
  (∃ p ∈ ([(864, 221), (864, 797), (1728, 365), (1728, 1517), (2592, 509), (2592, 1373), (3456, 653), (3456, 2957), (576, 149), (1152, 1013), (2304, 1589), (864, 749), (1728, 317), (2592, 173), (2592, 1037), (3456, 2909), (3456, 581), (3456, 2885)] : List (ℕ × ℕ)), n % p.1 = p.2) →
  ∃ j : ℕ, 0 < j ∧ a^[j] n ≤ n

/-- Surviving progressions with second denominator 12. -/
def H2 : Prop := ∀ n : ℕ, 10000 < n →
  (∃ p ∈ ([(1728, 281), (1728, 857), (3456, 1145), (3456, 3449), (1152, 713), (2304, 1289)] : List (ℕ × ℕ)), n % p.1 = p.2) →
  ∃ j : ℕ, 0 < j ∧ a^[j] n ≤ n

theorem main : H1 → H2 → OMA.R_oeis_a332018_R1.H2 := by
  intro six twelve n hn hr h₂
  change n ≤ a (a n) at h₂
  by_cases h₃ : a (a (a n)) ≤ n
  · exact ⟨3, by decide, h₃⟩
  by_cases h₄ : a (a (a (a n))) ≤ n
  · exact ⟨4, by decide, h₄⟩
  obtain ⟨q,hq,d,hd,e,he,b₃,b₄,r₂,r₃,r₄⟩ :=
    history_four hn hr h₂ (by omega) (by omega)
  rw [show 6*(2*q) = 12*q by ring] at r₂
  rw [show 6*(2*q*d) = 12*q*d by ring, Nat.add_assoc] at r₃
  rw [show 6*(2*q*d*e) = 12*q*d*e by ring,
      show 625*n+175+5*(2*q)+2*q*d = 625*n+(175+10*q+2*q*d) by ring] at r₄
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · exact six n hn (residues_four_six n d e hd he b₃ b₄ hr r₂ r₃ r₄)
  · exact twelve n hn (residues_four_twelve n d e hd he b₃ b₄ hr r₂ r₃ r₄)

end OMA.R_oeis_a332018_R1_H2_R1
