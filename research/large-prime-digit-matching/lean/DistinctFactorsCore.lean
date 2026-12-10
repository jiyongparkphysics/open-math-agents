import PrattVerify

namespace DigitPermanentFactors

/-- Index in the certified list of primes, multiplicity, and a twist for that prime. -/
abbrev Factor := ℕ × ℕ × ℕ

def twists : List ℕ := [1, 3, 5, 7, 11, 13]

def check (v : ℕ → ℕ) (fs : List Factor) : Bool :=
  ((fs.map (fun t => (MatchingPratt.primeAt t.1) ^ t.2.1)).prod == v 1) &&
    fs.all (fun t =>
      let q := MatchingPratt.primeAt t.1
      let h := t.2.2
      decide (q < 23 ∨ h ∈ twists ∧ (q-1).Coprime h ∧ v h % q ≠ 0))

theorem check_sound {v : ℕ → ℕ} {fs : List Factor} (hc : check v fs = true)
    {p : ℕ} (hp : p.Prime) (h23 : 23 ≤ p) :
    ∃ h ∈ twists, (p-1).Coprime h ∧ ¬p ∣ v h := by
  by_cases divides : p ∣ v 1
  · simp only [check, Bool.and_eq_true, beq_iff_eq] at hc
    obtain ⟨eq, hall⟩ := hc
    rw [← eq] at divides
    obtain ⟨z,hz,div⟩ := (Prime.dvd_prod_iff hp.prime).mp divides
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hz
    have same := (Nat.prime_dvd_prime_iff_eq hp (MatchingPratt.primeAt_prime t.1)).mp
      (hp.prime.dvd_of_dvd_pow div)
    subst p
    have hh := of_decide_eq_true (List.all_eq_true.mp hall t ht)
    rcases hh with small | ⟨member,cop,nonzero⟩
    · omega
    · exact ⟨_,member,cop, fun hd => nonzero (Nat.mod_eq_zero_of_dvd hd)⟩
  · exact ⟨1, by decide, by simp, divides⟩

end DigitPermanentFactors
