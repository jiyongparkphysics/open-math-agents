import OMAReductions.R_oeis_a398769_R1_H1_R1

/-!
# A398769: edge positions and the interior

In the active residual case, an n-digit counterexample has two digits 5 at
positions 0 and j = 6b+3; all other digits are 7. The edge case retains only
the required high power of 7. In the interior, a periodic sieve proves that
the digit sum is coprime to (10^120-1)/357399: modulo this factor of 10^120-1,
there are only 60 odd length classes and 20 eligible position classes.
-/

namespace OMA.R_oeis_a398769_R1_H1_R1_H2_R1

private def longModulus : ℕ := (10^120-1)/357399

private lemma reduce_long_power (x t n m : ℕ) (ht : x ^ t ≡ 1 [MOD m]) :
    x ^ n ≡ x ^ (n % t) [MOD m] := by
  calc
    x ^ n = x ^ (n % t + t * (n / t)) := congrArg (x^·) (Nat.mod_add_div n t).symm
    _ = x ^ (n % t) * (x ^ t) ^ (n / t) := by rw [pow_add, pow_mul]
    _ ≡ x ^ (n % t) * 1 ^ (n / t) [MOD m] := (ht.pow _).mul_left _
    _ = _ := by simp

private theorem long_table : ∀ r : Fin 60, ∀ s : Fin 20,
    let x := 7 * 10^(2*r.val+1)
    let y := 25 + 18 * 10^(6*s.val+3)
    Nat.gcd longModulus (x-y+(y-x)) = 1 := by decide

theorem coprime_digit_sum_long (n b : ℕ) (hn : n % 2 = 1)
    (h : 7 * 10 ^ n ≡ 25 + 18 * 10 ^ (6 * b + 3) [MOD 7*n-4]) :
    Nat.Coprime ((10^120-1)/357399) (7*n-4) := by
  let d := Nat.gcd longModulus (7*n-4)
  have hd : d ∣ longModulus := Nat.gcd_dvd_left _ _
  have ht : 10^120 ≡ 1 [MOD longModulus] := by decide
  have ha := reduce_long_power 10 120 n d (ht.of_dvd hd)
  have hb := reduce_long_power 10 120 (6*b+3) d (ht.of_dvd hd)
  have he := ((ha.mul_left 7).symm.trans (h.of_dvd (Nat.gcd_dvd_right longModulus _))).trans
    ((hb.mul_left 18).add_left 25)
  let r : Fin 60 := ⟨(n/2)%60,Nat.mod_lt _ (by decide)⟩
  let s : Fin 20 := ⟨b%20,Nat.mod_lt _ (by decide)⟩
  have hr : n%120 = 2*r.val+1 := by dsimp [r]; omega
  have hs : (6*b+3)%120 = 6*s.val+3 := by dsimp [s]; omega
  rw [hr, hs] at he
  have hcert := long_table r s
  have hdiv := Nat.dvd_gcd hd (Nat.dvd_add he.symm.dvd' he.dvd')
  rw [hcert] at hdiv
  exact Nat.dvd_one.mp hdiv


/-- Exclude the high power of 7 when the second 5 is close to either end. -/
def H1 : Prop :=
  ∀ n b : ℕ, 10001 ≤ n → n % 2 = 1 → 6*b+3 < n →
    12000 * (min (6*b+3) (n-(6*b+3)) + 1) ≤ n →
    ¬ (7*10^n ≡ 25+18*10^(6*b+3) [MOD 7^(n-2)])

/-- Exclude candidates in the interior after the periodic sieve on the digit sum. -/
def H2 : Prop :=
  ∀ n : ℕ, 10001 ≤ n → n % 2 = 1 → (¬ 5 ∣ 7*n-4) →
    Nat.Coprime ((10^120-1)/357399) (7*n-4) →
    ∀ b : ℕ, 6*b+3 < n → n < 12000 * (min (6*b+3) (n-(6*b+3)) + 1) →
    (List.range ((n+2)/6)).find? (fun c => decide
      (7*10^n ≡ 25+18*10^(6*c+3) [MOD 7^min (n-2) (Nat.log 7 n+2)])) = some b →
    ¬ (7*10^n ≡ 25+18*10^(6*b+3) [MOD 225*7^(n-2)*(7*n-4)])

theorem main : H1 → H2 → OMA.R_oeis_a398769_R1_H1_R1.H2 := by
  intro hEdge hInterior n hn hodd h5 _ _ b hfind hbad
  have hb := List.mem_range.mp (List.mem_of_find?_eq_some hfind)
  have hj : 6*b+3 < n := by omega
  by_cases hedge : 12000 * (min (6*b+3) (n-(6*b+3)) + 1) ≤ n
  · exact hEdge n b hn hodd hj hedge
      ((hbad.of_mul_right (7*n-4)).of_mul_left 225)
  · have hc := coprime_digit_sum_long n b hodd (hbad.of_mul_left (225*7^(n-2)))
    exact hInterior n hn hodd h5 hc b hj (by omega) hfind hbad

end OMA.R_oeis_a398769_R1_H1_R1_H2_R1
