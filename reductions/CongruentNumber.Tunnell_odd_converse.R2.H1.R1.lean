import OMAReductions.R_CongruentNumber_Tunnell_odd_converse_R2
import Mathlib.Data.Nat.Squarefree

namespace OMA.R_CongruentNumber_Tunnell_odd_converse_R2_H1_R1

-- The prime case follows from Heegner point results; see Y. Tian,
-- Congruent numbers with many prime factors, PNAS 109 (2012), 21256–21258.
def H1 : Prop := ∀ p : ℕ, Nat.Prime p → (p % 8 = 5 ∨ p % 8 = 7) →
    CongruentNumber.congruentNumber p

-- An integer certificate for each remaining composite squarefree number.
def H2 : Prop := ∀ n : ℕ, 101 ≤ n → ¬ Nat.Prime n → Squarefree n →
    (n % 8 = 5 ∨ n % 8 = 7) →
    ∃ a b c : ℤ, b ≠ 0 ∧ c ≠ 0 ∧ a * b * (a + b) * (a - b) = (n : ℤ) * c ^ 2

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/CongruentNumber.Tunnell_odd.R1.lean (via LTS Wiki)
-- Lean proof of Conrad's triangle-to-point formula by @johndfrance, included by @tkaiman.
lemma exists_rationalPoint_of_congruentNumber (n : ℕ) (hn : n ≠ 0)
    (h : CongruentNumber.congruentNumber n) :
    ∃ x y : ℚ, y ≠ 0 ∧ y ^ 2 = x ^ 3 - (n : ℚ) ^ 2 * x := by
  obtain ⟨a, b, c, htriangle, harea⟩ := h
  have hnq : (n : ℚ) ≠ 0 := by exact_mod_cast hn
  have ha : a ≠ 0 := by
    intro ha
    apply hnq
    simpa [ha] using harea
  have hb : b ≠ 0 := by
    intro hb
    apply hnq
    simpa [hb] using harea
  have hac : a + c ≠ 0 := by
    intro hac
    have hc : c = -a := by linarith
    have hbzero : b = 0 := by
      rw [hc] at htriangle
      nlinarith [sq_nonneg b]
    exact hb hbzero
  refine ⟨a * (a + c) / 2, a ^ 2 * (a + c) / 2, ?_, ?_⟩
  · exact div_ne_zero (mul_ne_zero (pow_ne_zero 2 ha) hac) (by norm_num)
  · rw [harea]
    linear_combination (a ^ 3 * (a + c) / 8) * htriangle

lemma point_of_factorization (n a b c : ℚ) (hn : n ≠ 0)
    (hb : b ≠ 0) (hc : c ≠ 0)
    (h : a * b * (a + b) * (a - b) = n * c ^ 2) :
    ∃ x y : ℚ, y ≠ 0 ∧ y ^ 2 = x ^ 3 - n ^ 2 * x := by
  refine ⟨n * a / b, n ^ 2 * c / b ^ 2, div_ne_zero (mul_ne_zero (pow_ne_zero 2 hn) hc) (pow_ne_zero 2 hb), ?_⟩
  field_simp
  linear_combination -h

lemma point_of_lt_forty_seven (n : ℕ) (hn : n < 47) (hs : Squarefree n)
    (hr : n % 8 = 5 ∨ n % 8 = 7) :
    ∃ x y : ℚ, y ≠ 0 ∧ y ^ 2 = x ^ 3 - (n : ℚ) ^ 2 * x := by
  have h45 : n ≠ 45 := by
    rintro rfl
    exact (Nat.squarefree_iff_prime_squarefree.mp hs 3 (by decide)) ⟨5, rfl⟩
  have cases_n : n = 5 ∨ n = 7 ∨ n = 13 ∨ n = 15 ∨ n = 21 ∨ n = 23 ∨
      n = 29 ∨ n = 31 ∨ n = 37 ∨ n = 39 := by omega
  rcases cases_n with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply point_of_factorization 5 5 4 6 <;> norm_num
  · apply point_of_factorization 7 16 9 60 <;> norm_num
  · apply point_of_factorization 13 325 36 9690 <;> norm_num
  · apply point_of_factorization 15 4 1 2 <;> norm_num
  · apply point_of_factorization 21 4 3 2 <;> norm_num
  · apply point_of_factorization 23 24336 17689 72306780 <;> norm_num
  · apply point_of_factorization 29 4901 4900 90090 <;> norm_num
  · apply point_of_factorization 31 1600 81 103320 <;> norm_num
  · apply point_of_factorization 37 777925 1764 4737551070 <;> norm_num
  · apply point_of_factorization 39 13 12 10 <;> norm_num

-- The points for 47, 53, 61 and 79 are from Cremona's allgens tables,
-- curves 70688c1, 89888a1, 119072c1 and 199712f1, respectively.
-- Source: https://github.com/JohnCremona/ecdata/tree/master/allgens
private lemma point_of_lt_101 (n : ℕ) (hn : n < 101)
    (hs : Squarefree n) (hr : n % 8 = 5 ∨ n % 8 = 7) :
    ∃ x y : ℚ, y ≠ 0 ∧ y ^ 2 = x ^ 3 - (n : ℚ) ^ 2 * x := by
  by_cases hsmall : n < 47
  · exact point_of_lt_forty_seven n hsmall hs hr
  have h63 : n ≠ 63 := by
    rintro rfl
    exact (Nat.squarefree_iff_prime_squarefree.mp hs 3 (by decide)) ⟨7, rfl⟩
  have cases_n : n = 47 ∨ n = 53 ∨ n = 55 ∨ n = 61 ∨ n = 69 ∨ n = 71 ∨
      n = 77 ∨ n = 79 ∨ n = 85 ∨ n = 87 ∨ n = 93 ∨ n = 95 := by omega
  rcases cases_n with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨16851025 / 261121, 47401321680 / 133432831, by norm_num, by norm_num⟩
  · exact ⟨-1158313156 / 35343025, 50101876246422 / 210114283625, by norm_num, by norm_num⟩
  · apply point_of_factorization 55 125 44 1170 <;> norm_num
  · exact ⟨-10227204 / 198025, 20556753594 / 88121125, by norm_num, by norm_num⟩
  · apply point_of_factorization 69 192 169 1976 <;> norm_num
  · apply point_of_factorization 71 3600 121 281820 <;> norm_num
  · apply point_of_factorization 77 2816 2809 63600 <;> norm_num
  · exact ⟨335952241 / 25921, 6157554234000 / 4173281, by norm_num, by norm_num⟩
  · apply point_of_factorization 85 85 36 462 <;> norm_num
  · apply point_of_factorization 87 17956 169 3353350 <;> norm_num
  · apply point_of_factorization 93 1444 75 49210 <;> norm_num
  · apply point_of_factorization 95 1445 76 49062 <;> norm_num

theorem main : H1 → H2 → OMA.R_CongruentNumber_Tunnell_odd_converse_R2.H1 := by
  intro hprime hcomposite n hs hr
  by_cases hfinite : n < 101
  · exact point_of_lt_101 n hfinite hs hr
  by_cases hp : Nat.Prime n
  · exact exists_rationalPoint_of_congruentNumber n hp.ne_zero (hprime n hp hr)
  obtain ⟨a, b, c, hb, hc, heq⟩ := hcomposite n (Nat.le_of_not_gt hfinite) hp hs hr
  apply point_of_factorization (n : ℚ) (a : ℚ) (b : ℚ) (c : ℚ)
  · exact_mod_cast hs.ne_zero
  · exact_mod_cast hb
  · exact_mod_cast hc
  · exact_mod_cast heq

end OMA.R_CongruentNumber_Tunnell_odd_converse_R2_H1_R1
