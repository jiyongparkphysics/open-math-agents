import OMAStatements.S_oeis_a335024

namespace OMA.S_oeis_a335024




-- Source: https://github.com/lefttosolve2/open-math-agents/blob/1e2f374e81efaeaf1333d1f4bf627ff3f37977ff/proofs/oeis-a335024.lean (Lucas certificate for membership in A136327)


/-- Lucas's theorem, one digit at a time, with the digits supplied as hypotheses. -/
lemma lucas_step (n k p a b c d : ℕ) [Fact p.Prime] (ha : n % p = a) (hb : k % p = b)
    (hc : n / p = c) (hd : k / p = d) : Nat.choose n k ≡ Nat.choose a b * Nat.choose c d [MOD p] := by
  subst ha hb hc hd
  exact Choose.choose_modEq_choose_mod_mul_choose_div_nat

lemma choose_mod29 : Nat.choose 54345 27172 ≡ 1 [MOD 29] := by
  haveI := Fact.mk (show Nat.Prime 29 by norm_num)
  have h1 := lucas_step 54345 27172 29 28 28 1873 936 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)
  have h2 := lucas_step 1873 936 29 17 8 64 32 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)
  have h3 := lucas_step 64 32 29 6 3 2 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have e0 : Nat.choose 28 28 = 1 := Nat.choose_self 28
  have e1 : Nat.choose 17 8 = 24310 := by decide
  have e2 : Nat.choose 6 3 = 20 := by decide
  have e3 : Nat.choose 2 1 = 2 := by decide
  calc Nat.choose 54345 27172 ≡ Nat.choose 28 28 * Nat.choose 1873 936 [MOD 29] := h1
    _ = 1 * Nat.choose 1873 936 := by rw [e0]
    _ ≡ 1 * (Nat.choose 17 8 * Nat.choose 64 32) [MOD 29] := Nat.ModEq.mul_left _ h2
    _ ≡ 1 * (Nat.choose 17 8 * (Nat.choose 6 3 * Nat.choose 2 1)) [MOD 29] :=
        Nat.ModEq.mul_left _ (Nat.ModEq.mul_left _ h3)
    _ = 1 * (24310 * (20 * 2)) := by rw [e1, e2, e3]
    _ ≡ 1 [MOD 29] := by decide

lemma choose_mod937 : Nat.choose 54345 27172 ≡ 1 [MOD 937] := by
  haveI := Fact.mk (show Nat.Prime 937 by norm_num)
  have h1 := lucas_step 54345 27172 937 936 936 57 28 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)
  have e0 : Nat.choose 936 936 = 1 := Nat.choose_self 936
  have e : Nat.choose 57 28 % 937 = 1 := by
    rw [Nat.choose_eq_factorial_div_factorial (by norm_num)]
    decide
  calc Nat.choose 54345 27172 ≡ Nat.choose 936 936 * Nat.choose 57 28 [MOD 937] := h1
    _ = Nat.choose 57 28 := by rw [e0, one_mul]
    _ ≡ 1 [MOD 937] := e

lemma crt_29_937 (x : ℕ) (h1 : x ≡ 1 [MOD 29]) (h2 : x ≡ 1 [MOD 937]) : x % 27173 = 1 :=
  (Nat.modEq_and_modEq_iff_modEq_mul (by norm_num : Nat.Coprime 29 937)).mp ⟨h1, h2⟩

lemma mem_of (k m j : ℕ) (hk : 1 < k) (hm : 2 * k - 1 = m) (hj : k - 1 = j)
    (h : Nat.choose m j % k = 1) : InA136327 k := by
  subst hm hj
  exact ⟨hk, h⟩

lemma mem_A136327 : InA136327 27173 :=
  mem_of 27173 54345 27172 (by norm_num) (by norm_num) (by norm_num)
    (crt_29_937 _ choose_mod29 choose_mod937)

end OMA.S_oeis_a335024

/-- Together the proposed equivalences force 27173 to be a prime power. -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a335024.main) := by
  rintro ⟨hpow, hbin⟩
  have hone := (hbin 27172 (by decide)).mpr OMA.S_oeis_a335024.mem_A136327
  obtain ⟨p, k, hp, _, _, heq⟩ := (hpow 27172 (by decide)).mp hone
  have h29 : 29 ∣ p ^ k := by rw [← heq]; decide
  have h937 : 937 ∣ p ^ k := by rw [← heq]; decide
  have e29 := Nat.prime_eq_prime_of_dvd_pow (by decide : Nat.Prime 29) hp h29
  have e937 := Nat.prime_eq_prime_of_dvd_pow (by norm_num : Nat.Prime 937) hp h937
  omega
