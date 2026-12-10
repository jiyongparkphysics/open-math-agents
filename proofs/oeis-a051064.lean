import OMAStatements.S_oeis_a051064

/- The prime 3 appears at index 4 and its square at index 12.
   Strong divisibility reduces both base cases to those two indices.
   The tripling argument is adapted from @sntntHb's accepted proof:
   https://github.com/lefttosolve2/open-math-agents/blob/d0295e8a4d6cc2f87080fdfd3674ff43403fc390/proofs/oeis-a051064.lean -/

open Nat

namespace A051064Proof

lemma three_dvd_fib_four_mul (m : ℕ) : 3 ∣ fib (4 * m) :=
  @fib_dvd 4 (4*m) (dvd_mul_right 4 m)

lemma base (m : ℕ) (hm : ¬ 3 ∣ m) : padicValNat 3 (fib (4 * m)) = 1 := by
  have h3 : 3 ^ 1 ∣ fib (4 * m) := three_dvd_fib_four_mul m
  have h9 : ¬ 3 ^ 2 ∣ fib (4 * m) := by
    intro h
    have hd := Nat.dvd_gcd (show 9 ∣ fib 12 by decide) h
    rw [← fib_gcd, show 12 = 4 * 3 by decide, gcd_mul_left,
        show Nat.gcd 3 m = 1 from prime_three.coprime_iff_not_dvd.mpr hm] at hd
    exact (by decide : ¬ 9 ∣ fib (4 * 1)) hd
  rw [padicValNat_dvd_iff_of_ne_one (by decide : 3 ≠ 1)] at h3 h9
  omega

theorem fib_three_mul (j : ℕ) :
    fib (3 * (j + 1)) = fib (j + 1) * (3 * fib j * fib (j + 2) + 2 * fib (j + 1) ^ 2) := by
  have h1 : fib (3 * (j + 1)) = fib (2 * j + 2) * fib j + fib (2 * j + 3) * fib (j + 1) := by
    rw [show 3 * (j + 1) = (2 * j + 2) + j + 1 by ring, Nat.fib_add]
  have h2 : fib (2 * j + 2) = fib (j + 1) * fib j + fib (j + 2) * fib (j + 1) := by
    rw [show 2 * j + 2 = (j + 1) + j + 1 by ring, Nat.fib_add]
  have h3 : fib (2 * j + 3) = fib (j + 1) * fib (j + 1) + fib (j + 2) * fib (j + 2) := by
    rw [show 2 * j + 3 = (j + 1) + (j + 1) + 1 by ring, Nat.fib_add]
  have h4 : fib (j + 2) = fib j + fib (j + 1) := Nat.fib_add_two
  rw [h1, h2, h3, h4]; ring

theorem step (k : ℕ) (hk : 0 < k) (h3 : 3 ∣ fib k) :
    padicValNat 3 (fib (3 * k)) = padicValNat 3 (fib k) + 1 := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  rw [fib_three_mul]
  have hf0 : fib (j + 1) ≠ 0 := by
    have := Nat.fib_pos.mpr (show 0 < j + 1 by omega); omega
  have not3 (a b : ℕ) (hcop : a.Coprime b) (hb : 3 ∣ b) : ¬ 3 ∣ a := by
    intro ha
    have := Nat.dvd_gcd ha hb
    rw [hcop] at this
    omega
  have hprod : ¬ 3 ∣ fib j * fib (j + 2) := fun h =>
    (prime_three.dvd_mul.mp h).elim (not3 _ _ (fib_coprime_fib_succ j) h3)
      (not3 _ _ (fib_coprime_fib_succ (j+1)).symm h3)
  obtain ⟨t, ht⟩ := h3
  have hC : 3 * fib j * fib (j + 2) + 2 * fib (j + 1) ^ 2 =
      3 * (fib j * fib (j + 2) + 6 * t ^ 2) := by rw [ht]; ring
  have hD : ¬ 3 ∣ fib j * fib (j + 2) + 6 * t ^ 2 := by
    intro h; apply hprod
    have : 3 ∣ 6 * t ^ 2 := Dvd.dvd.mul_right (by norm_num) _
    exact (Nat.dvd_add_left this).mp h
  have hD0 : fib j * fib (j + 2) + 6 * t ^ 2 ≠ 0 := by
    intro h; rw [h] at hD; simp at hD
  rw [hC, padicValNat.mul hf0 (by positivity), padicValNat.mul (by norm_num) hD0,
    padicValNat.self (by norm_num), padicValNat.eq_zero_of_not_dvd hD]

theorem pow_case (m : ℕ) (hm : ¬ 3 ∣ m) :
    ∀ v : ℕ, padicValNat 3 (fib (4 * (3 ^ v * m))) = v + 1 := by
  intro v
  induction v with
  | zero => simpa using base m hm
  | succ v ih =>
    have hm0 : 0 < m := by
      rcases Nat.eq_zero_or_pos m with h | h
      · subst h; simp at hm
      · exact h
    have hk : 0 < 4 * (3 ^ v * m) := by positivity
    have e : 4 * (3 ^ (v + 1) * m) = 3 * (4 * (3 ^ v * m)) := by ring
    rw [e, step _ hk (three_dvd_fib_four_mul _), ih]

end A051064Proof

open A051064Proof in
theorem OMA.solution : type_of% @OMA.S_oeis_a051064.main := by
  refine ⟨?_, ?_⟩
  · intro n hn
    obtain ⟨v, m, hm, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd (show n ≠ 0 by omega) 3
      (by norm_num)
    rw [pow_case m hm v]
    unfold OMA.S_oeis_a051064.a
    have hm0 : m ≠ 0 := by rintro rfl; simp at hm
    rw [padicValNat.mul (by norm_num) (by positivity), padicValNat.self (by norm_num),
      padicValNat.mul (by positivity) hm0, padicValNat.prime_pow,
      padicValNat.eq_zero_of_not_dvd hm]
    ring
  · intro n r hr1 hr3
    apply padicValNat.eq_zero_of_not_dvd
    intro h
    have hd := Nat.dvd_gcd (show 3 ∣ fib 4 by decide) h
    rw [← fib_gcd, gcd_mul_left_add_right] at hd
    interval_cases r <;> revert hd <;> decide
