import OMAStatements.S_oeis_a379818

-- Problem: A379818: a(2n+1) = a(n) for n >= 0, a(2n) = a(n) + a(n - 2^f(n)) + a(2n - 2^f(n)) + a(A025480(n-1)) for n > 0 with a(0) = 1 where f(n) = A007814(n).
-- Upstream: formal-conjectures statements/oeis-a379818.lean:0 (declaration OMA.S_oeis_a379818.main)
-- Original proof by @agchua: https://github.com/lefttosolve2/open-math-agents/pull/24658
-- Shorter proof: @jiyongparkphysics.
-- Proof idea: induction on m for all k at once. For m = p + 1 put N = 2^p(2k+1); then f(N) = p,
-- N - 2^p = 2^(p+1) k, 2N - 2^p = 2^p(2(2k)+1) and A025480(N-1) = k, so the recursion gives
-- a(2^(p+1)(2k+1)) = a(2^p(2k+1)) + a(2^(p+1)k) + a(2^p(2(2k)+1)) + a(k). With
-- c(p,j) = binomial(p+2,j+1) - binomial(p,j) Pascal's rule gives c(p+1,j+1) = c(p,j) + c(p,j+1),
-- c(p+1,0) = c(p,0) + 1 and c(p,p+1) = 1, which is exactly the induction step.

namespace K07A379818

open OMA.S_oeis_a379818

theorem a_odd (n : ℕ) : a (2 * n + 1) = a n := by
  rw [a, dif_neg (by omega), dif_pos (by omega), show (2 * n + 1) / 2 = n by omega]

theorem a_even (n : ℕ) (hn : 0 < n) : a (2 * n) = a n + a (n - 2 ^ A007814 n) +
    a (2 * n - 2 ^ A007814 n) + a (A025480 (n - 1)) := by
  rw [a, dif_neg (by omega), dif_neg (by omega), show 2 * n / 2 = n by omega]

theorem v_odd_mul (e k : ℕ) : A007814 (2 ^ e * (2 * k + 1)) = e := by
  rw [A007814, padicValNat.mul (p := 2) (by positivity) (by positivity),
    padicValNat.prime_pow, padicValNat.eq_zero_of_not_dvd (by omega), add_zero]

theorem A025480_val (e k : ℕ) : A025480 (2 ^ e * (2 * k + 1) - 1) = k := by
  have h : 0 < 2 ^ e * (2 * k + 1) := by positivity
  rw [A025480, Nat.sub_add_cancel (by omega : 1 ≤ 2 ^ e * (2 * k + 1)), v_odd_mul, pow_succ]
  apply Nat.div_eq_of_lt_le <;> ring_nf <;> have := Nat.two_pow_pos e <;> omega

open Finset

/-- The coefficient in the binomial transform. -/
abbrev c (p j : ℕ) : ℤ := ((p + 2).choose (j + 1) : ℤ) - p.choose j

lemma c_base : c 0 0 = 1 := by decide

lemma c_zero (p : ℕ) : c (p + 1) 0 = c p 0 + 1 := by
  simp [c]
  omega

lemma c_succ (p j : ℕ) : c (p + 1) (j + 1) = c p j + c p (j + 1) := by
  unfold c
  rw [Nat.choose_succ_succ' (p + 2) (j + 1), Nat.choose_succ_succ' p j]
  push_cast
  ring

lemma c_top (p : ℕ) : c p (p + 1) = 1 := by
  simp [c]

lemma comb_step (p : ℕ) (X : ℕ → ℤ) :
    ∑ j ∈ range (p + 2), c (p + 1) j * X j =
      ∑ j ∈ range (p + 1), c p j * X j + X (p + 1) +
        ∑ j ∈ range (p + 1), c p j * X (j + 1) + X 0 := by
  rw [sum_range_succ' (fun j => c (p + 1) j * X j)]
  simp only [c_succ, c_zero, add_mul, sum_add_distrib, one_mul]
  have h := (sum_range_succ' (fun j => c p j * X j) (p + 1)).symm.trans
    (sum_range_succ (fun j => c p j * X j) (p + 1))
  rw [c_top, one_mul] at h
  linear_combination h

theorem key (m : ℕ) : ∀ k : ℕ, (a (2 ^ m * (2 * k + 1)) : ℤ) =
    ∑ j ∈ Finset.range (m + 1), c m j * (a (2 ^ j * k) : ℤ) := by
  induction m with
  | zero =>
    intro k
    simp [a_odd, c_base]
  | succ p ih =>
    intro k
    have hpos : 0 < 2 ^ p * (2 * k + 1) := by positivity
    have hN : 2 ^ (p + 1) * (2 * k + 1) = 2 * (2 ^ p * (2 * k + 1)) := by ring
    have e2 : 2 ^ p * (2 * k + 1) - 2 ^ p = 2 ^ (p + 1) * k := Nat.sub_eq_of_eq_add (by ring)
    have e3 : 2 * (2 ^ p * (2 * k + 1)) - 2 ^ p = 2 ^ p * (2 * (2 * k) + 1) :=
      Nat.sub_eq_of_eq_add (by ring)
    have shift (j : ℕ) : 2 ^ j * (2 * k) = 2 ^ (j + 1) * k := by ring
    rw [hN, a_even _ hpos, v_odd_mul, A025480_val, e2, e3, Nat.cast_add, Nat.cast_add,
      Nat.cast_add, ih k, ih (2 * k), comb_step p (fun j => (a (2 ^ j * k) : ℤ))]
    simp only [shift, pow_zero, one_mul]

end K07A379818

open OMA.S_oeis_a379818 in
theorem OMA.solution : type_of% @OMA.S_oeis_a379818.main := K07A379818.key
