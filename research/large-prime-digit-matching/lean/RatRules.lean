import ArithmeticSound

namespace MatchingArithmetic

abbrev Rule := (List ℕ × List ℕ) × ℕ

def high (fs : List (ℕ × ℕ)) : ℕ :=
  ((fs.map Prod.fst).filter (fun a => 3000 < a)).prod

private theorem dvd_high {p : ℕ} (hp : p.Prime) (big : 3000 < p) (fs : List (ℕ × ℕ))
    (positive : ∀ f ∈ fs, 0 < f.1) (div : p ∣ primePowers fs) : p ∣ high fs := by
  induction fs with
  | nil => exact (hp.not_dvd_one (by simpa [primePowers] using div)).elim
  | cons a fs ih =>
    change p ∣ a.1^a.2 * primePowers fs at div
    obtain h|h := hp.dvd_mul.mp div
    · have ha := hp.dvd_of_dvd_pow h
      have hb : 3000 < a.1 := big.trans_le (Nat.le_of_dvd (positive _ (by simp)) ha)
      simpa [high,hb] using dvd_mul_of_dvd_left ha (high fs)
    · have hr := ih (fun q hq => positive q (List.mem_cons_of_mem _ hq)) h
      by_cases ha : 3000 < a.1
      · simpa [high,ha] using dvd_mul_of_dvd_right hr a.1
      · simpa [high,ha] using hr

def RuleOK (r : Rule) : Prop := ∀ (p : ℕ) (J : Finset ℕ), p.Prime → 3000 < p →
    AllPivots p J → Fits J r.1 → p ∣ r.2

theorem make_rule (ds ts : List ℕ) (fs : List (ℕ × ℕ)) (q : ℕ)
    (pos : ∀ f ∈ fs, 0 < f.1) (num : common ds ts = primePowers fs) (val : high fs = q) :
    RuleOK ((ds,ts),q) := by
  intro p J hp big hpiv fit
  rw [← val]
  apply dvd_high hp big fs pos
  rw [← num]
  exact dvd_common fit.1 hpiv ts (fun d hd => fit.2 (List.mem_toFinset.mpr hd))

def limit (J : Finset ℕ) : List Rule → ℕ
  | [] => 0
  | r::rs => if Fits J r.1 then r.2.gcd (limit J rs) else limit J rs

theorem dvd_limit (rules : List Rule) (sound : ∀ r ∈ rules, RuleOK r) {p : ℕ} {J : Finset ℕ}
    (hp : p.Prime) (big : 3000 < p) (hpiv : AllPivots p J) : p ∣ limit J rules := by
  induction rules with
  | nil => exact dvd_zero _
  | cons r rs ih =>
    have h := ih (fun r hr => sound r (List.mem_cons_of_mem _ hr))
    by_cases hf : Fits J r.1
    · simpa [limit,hf] using Nat.dvd_gcd (sound _ (by simp) p J hp big hpiv hf) h
    · simpa [limit,hf] using h

end MatchingArithmetic
