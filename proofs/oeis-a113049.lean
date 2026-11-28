import OMAStatements.S_oeis_a113049
import Mathlib.Data.Nat.Choose.Factorization
import Mathlib.Data.Nat.Digits.Defs
import Mathlib.Data.Nat.BitIndices
import Mathlib.Data.Nat.Basic

namespace A113049

open OMA.S_oeis_a113049


theorem fuss_denominator (n : ℕ) : fuss n * (3*n+1) = (4*n).choose n := by
  have cop : (3*n+1).Coprime (4*n+1) := by
    rw [show 4*n+1 = n+(3*n+1) by omega, Nat.coprime_add_self_right,
      Nat.coprime_mul_right_add_left]
    simp
  have h := Nat.choose_mul_succ_eq (4*n) n
  rw [show 4*n+1-n=3*n+1 by omega] at h
  apply Nat.div_mul_cancel
  exact cop.dvd_of_dvd_mul_right (h ▸ dvd_mul_left _ _)

theorem fuss_pos (n : ℕ) : 0 < fuss n := by
  have h := fuss_denominator n
  have hb := Nat.choose_pos (show n ≤ 4*n by omega)
  by_contra hz
  rw [show fuss n = 0 by omega, zero_mul] at h
  omega

theorem valuation_digits (n : ℕ) :
    (fuss n).factorization 2 + 1 = (Nat.digits 2 (3*n+1)).sum := by
  have h := Nat.choose_mul_factorial_mul_factorial (show n ≤ 4*n by omega)
  rw [show 4*n-n=3*n by omega, ← fuss_denominator n] at h
  have product : fuss n * n.factorial * (3*n+1).factorial = (4*n).factorial := by
    rw [Nat.factorial_succ]
    simpa only [mul_assoc, mul_left_comm, mul_comm] using h
  have vp := congrArg (fun m : ℕ => m.factorization 2) product
  simp only [Nat.factorization_mul (Nat.ne_of_gt (fuss_pos n)) (Nat.factorial_ne_zero n),
    Nat.factorization_mul (mul_ne_zero (Nat.ne_of_gt (fuss_pos n)) (Nat.factorial_ne_zero n))
      (Nat.factorial_ne_zero _), Finsupp.coe_add, Pi.add_apply] at vp
  have h₄ := Nat.factorization_factorial_mul (n := 2*n) Nat.prime_two
  have h₂ := Nat.factorization_factorial_mul (n := n) Nat.prime_two
  rw [show 2*(2*n)=4*n by omega] at h₄
  have leg := Nat.sub_one_mul_factorization_factorial (n := 3*n+1) Nat.prime_two
  simp only [Nat.reduceSub, one_mul] at leg
  have hsum := Nat.digit_sum_le 2 (3*n+1)
  omega

theorem residue_iff_digits (n : ℕ) :
    fuss n % 4 = 2 ↔ (Nat.digits 2 (3*n+1)).sum = 2 := by
  have h1 := Nat.prime_two.dvd_iff_one_le_factorization (fuss_pos n).ne'
  have h2 := Nat.prime_two.pow_dvd_iff_le_factorization (k := 2) (fuss_pos n).ne'
  change (4 ∣ fuss n ↔ _) at h2
  have hv := valuation_digits n
  omega

end A113049


namespace A113049

open OMA.S_oeis_a113049

private theorem digit_sum_eq_bits (m : ℕ) :
    (Nat.digits 2 m).sum = m.bitIndices.length := by
  induction m using Nat.binaryRec with
  | zero => simp
  | bit b m ih =>
    cases b with
    | false =>
      by_cases hm : m = 0
      · simp [hm]
      · rw [Nat.bit_false, Nat.digits_base_mul (by decide) (Nat.pos_of_ne_zero hm)]
        simpa only [Nat.bitIndices_two_mul, List.length_map, List.sum_cons, zero_add] using ih
    | true =>
      change (Nat.digits 2 (2*m+1)).sum = (2*m+1).bitIndices.length
      rw [Nat.bitIndices_two_mul_add_one, show 2*m+1 = 1+2*m by omega,
        Nat.digits_add 2 (by decide) 1 m (by decide) (.inl (by decide))]
      simp only [List.length_cons, List.length_map, List.sum_cons, ih, Nat.add_comm]

private theorem two_bits (m : ℕ) :
    (Nat.digits 2 m).sum = 2 ↔ ∃ r s : ℕ, s < r ∧ m = 2^r + 2^s := by
  rw [digit_sum_eq_bits]
  constructor
  · intro h
    obtain ⟨s, r, hs⟩ := List.length_eq_two.mp h
    have order := (Nat.bitIndices_sorted (n := m)).pairwise
    rw [hs] at order
    have val := Nat.sum_map_two_pow_bitIndices m
    rw [hs] at val
    exact ⟨r, s, (List.pairwise_cons.mp order).1 r (by simp),
      by simpa [add_comm] using val.symm⟩
  · rintro ⟨r, s, h, rfl⟩
    have order : [s,r].SortedLT := by simp [List.sortedLT_iff_pairwise,h]
    have val := Nat.bitIndices_sum_map_two_pow order
    have he : (2^r + 2^s).bitIndices = [s,r] := by simpa [add_comm] using val
    rw [he]
    rfl

private theorem pow_mod_three (r : ℕ) :
    2^r % 3 = if r % 2 = 0 then 1 else 2 := by
  induction r with
  | zero => decide
  | succ r ih =>
    rw [pow_succ, Nat.mul_mod, ih]
    split <;> split <;> omega

theorem digits_iff_powers (n : ℕ) :
    (Nat.digits 2 (3*n+1)).sum = 2 ↔
      ∃ i j : ℕ, j ≤ i ∧ 3*n+1 = 2^(2*i+3)+2^(2*j+1) := by
  rw [two_bits]
  constructor
  · rintro ⟨r, s, hsr, he⟩
    have hm : ((2^r)%3 + (2^s)%3)%3 = 1 := by
      rw [← Nat.add_mod, ← he]
      omega
    rw [pow_mod_three, pow_mod_three] at hm
    have odd : r%2=1 ∧ s%2=1 := by
      split at hm <;> split at hm <;> omega
    refine ⟨r/2-1, s/2, by omega, ?_⟩
    rwa [show 2*(r/2-1)+3=r by omega, show 2*(s/2)+1=s by omega]
  · rintro ⟨i, j, hj, he⟩
    exact ⟨2*i+3, 2*j+1, by omega, he⟩

end A113049


namespace A113049

open OMA.S_oeis_a113049


theorem jac_pair (k : ℕ) :
    3 * jac (2*k) + 1 = 2^(2*k) ∧
      3 * jac (2*k+1) = 2^(2*k+1) + 1 := by
  induction k with
  | zero => decide
  | succ k ih =>
    rcases ih with ⟨h₀, h₁⟩
    rw [show 2*(k+1)=2*k+2 by omega]
    have h₂ : jac (2*k+2) = jac (2*k+1) + 2 * jac (2*k) := by rw [jac]
    have h₃ : jac (2*k+2+1) = jac (2*k+2) + 2 * jac (2*k+1) := by rw [jac]
    simp only [Nat.pow_succ] at h₁ ⊢
    constructor <;> omega

theorem powers_iff_triangle (n : ℕ) :
    (∃ i j : ℕ, j ≤ i ∧ 3*n+1 = 2^(2*i+3) + 2^(2*j+1)) ↔
      ∃ i j : ℕ, j ≤ i ∧ n = jac (2*i+3) + 2*jac (2*j) := by
  have hpair (i j : ℕ) :
      3*n+1 = 2^(2*i+3) + 2^(2*j+1) ↔ n = jac (2*i+3) + 2*jac (2*j) := by
    obtain h₁ := (jac_pair (i+1)).2
    rw [show 2*(i+1)+1=2*i+3 by omega] at h₁
    obtain h₀ := (jac_pair j).1
    rw [Nat.pow_succ 2 (2*j)]
    omega
  constructor <;> rintro ⟨i,j,hij,h⟩
  · exact ⟨i,j,hij,(hpair i j).mp h⟩
  · exact ⟨i,j,hij,(hpair i j).mpr h⟩

end A113049

namespace A113049

open OMA.S_oeis_a113049

theorem classification (n : ℕ) :
    fuss n % 4 = 2 ↔ ∃ i j : ℕ, j ≤ i ∧ n = triangle i j := by
  rw [residue_iff_digits, digits_iff_powers, powers_iff_triangle]
  constructor
  · rintro ⟨i, j, hji, h⟩
    exact ⟨i, j, hji, by simpa only [triangle, if_pos hji] using h⟩
  · rintro ⟨i, j, hji, h⟩
    exact ⟨i, j, hji, by simpa only [triangle, if_pos hji] using h⟩

end A113049

theorem OMA.solution : type_of% @OMA.S_oeis_a113049.main :=
  fun n => (A113049.classification n).mp
