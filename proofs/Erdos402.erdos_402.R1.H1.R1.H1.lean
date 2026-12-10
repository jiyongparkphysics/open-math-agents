import OMAReductions.R_Erdos402_erdos_402_R1_H1_R1

/- Graham's gcd inequality for sets of positive integers supported on 2 and 3.
Suppose that every quotient x/gcd(x,y) is smaller than the cardinality N.
Since the whole set has gcd one, separate choices of y show that both prime
power factors of every element are smaller than N. Count the two exponents.
When N is 10, 11, or 12, the disjoint forbidden pairs (1,12), (2,24), and
(3,36) leave at most nine choices in the twelve-element box.
The general theorem is due to Balasubramanian and Soundararajan (1996).
https://www.erdosproblems.com/402
Credit: @jiyongparkphysics
-/

namespace GrahamSmooth

private lemma smooth_factorization {b : ℕ} (hb : b ≠ 0)
    (smooth : ∀ p : ℕ, p.Prime → p ∣ b → p ≤ 3) :
    b = 2 ^ b.factorization 2 * 3 ^ b.factorization 3 := by
  have sub : b.primeFactors ⊆ ({2,3} : Finset ℕ) := by
    intro p hp
    obtain ⟨prime, divides, _⟩ := Nat.mem_primeFactors.mp hp
    have upper := smooth p prime divides
    have lower := prime.two_le
    simp only [Finset.mem_insert, Finset.mem_singleton]
    omega
  calc
    b = ∏ p ∈ b.primeFactors, p ^ b.factorization p :=
      Nat.prod_primeFactors_pow_factorization hb
    _ = ∏ p ∈ ({2,3} : Finset ℕ), p ^ b.factorization p := by
      apply Finset.prod_subset sub
      intro p _ hnot
      have zero : b.factorization p = 0 :=
        Finsupp.notMem_support_iff.mp (by simpa only [Nat.support_factorization] using hnot)
      simp [zero]
    _ = _ := by simp

private lemma missing_prime {B : Finset ℕ} (hg : B.gcd id = 1) {p : ℕ}
    (hp : p.Prime) : ∃ y ∈ B, ¬ p ∣ y := by
  by_contra! h
  have all : p ∣ B.gcd id := Finset.dvd_gcd h
  rw [hg] at all
  exact hp.not_dvd_one all

private lemma power_lt {B : Finset ℕ} {b p i q : ℕ} (hg : B.gcd id = 1)
    (bad : ∀ x ∈ B, ∀ y ∈ B, x < Nat.gcd x y * B.card)
    (hb : b ∈ B) (hp : p.Prime) (hq : 0 < q) (decomp : b = p^i*q) :
    p^i < B.card := by
  obtain ⟨y, hy, misses⟩ := missing_prime hg hp
  have cop : (b.gcd y).Coprime (p^i) :=
    Nat.Coprime.of_dvd_left (Nat.gcd_dvd_right b y) ((hp.coprime_iff_not_dvd.mpr misses).symm.pow_right i)
  have divides : b.gcd y ∣ p^i*q := decomp ▸ Nat.gcd_dvd_left b y
  have le := Nat.le_of_dvd hq (cop.dvd_of_dvd_mul_left divides)
  have strict : p^i*q < B.card*q := calc
    p^i*q = b := decomp.symm
    _ < b.gcd y * B.card := bad b hb y hy
    _ ≤ q * B.card := Nat.mul_le_mul_right _ le
    _ = _ := Nat.mul_comm _ _
  exact (Nat.mul_lt_mul_right hq).mp strict

theorem grid_coordinates (B : Finset ℕ) (h0 : 0 ∉ B) (hg : B.gcd id = 1)
    (smooth : ∀ z ∈ B, ∀ q : ℕ, q.Prime → q ∣ z → q ≤ 3)
    (bad : ∀ x ∈ B, ∀ y ∈ B, x < Nat.gcd x y * B.card) :
    ∀ b ∈ B, ∃ i j : ℕ, b = 2^i*3^j ∧ 2^i < B.card ∧ 3^j < B.card := by
  intro b hb
  have pos : b ≠ 0 := fun e => h0 (e ▸ hb)
  have decomp := smooth_factorization pos (smooth b hb)
  refine ⟨_, _, decomp, power_lt hg bad hb Nat.prime_two (by positivity) decomp, ?_⟩
  exact power_lt hg bad hb Nat.prime_three (by positivity) (decomp.trans (Nat.mul_comm _ _))

end GrahamSmooth

namespace GrahamSmooth

private theorem square_lt_power (k : ℕ) (hk : 6 ≤ k) :
    (k + 1) * (k + 1) < 2 ^ k := by
  induction k, hk using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    rw [pow_succ]
    have hk2 : 6 * 6 ≤ k * k := Nat.mul_le_mul hk hk
    nlinarith

theorem largeGrid (N : ℕ) (hN : 64 ≤ N) : ∃ k : ℕ, N ≤ 2^k ∧ k*k < N := by
  have hn : N ≠ 0 := by omega
  have h6 : 6 ≤ Nat.log 2 N :=
    Nat.le_log_of_pow_le (by decide) (show 2^6 ≤ N from hN)
  exact ⟨Nat.log 2 N + 1, (Nat.lt_pow_succ_log_self (by decide : 1 < 2) N).le,
    (square_lt_power _ h6).trans_le (Nat.pow_log_le_self 2 hn)⟩

end GrahamSmooth

namespace GrahamSmooth

private def smoothBox (r s N : ℕ) : Finset ℕ :=
  (((Finset.range r) ×ˢ (Finset.range s)).filter
    (fun p => 2^p.1 < N ∧ 3^p.2 < N)).image (fun p => 2^p.1 * 3^p.2)

private lemma box_subset (B : Finset ℕ)
    (hb : ∀ b ∈ B, ∃ i j : ℕ, b = 2^i*3^j ∧ 2^i < B.card ∧ 3^j < B.card)
    {r s N : ℕ} (hN : B.card ≤ N) (hr : B.card ≤ 2^r) (hs : B.card ≤ 3^s) :
    B ⊆ smoothBox r s N := by
  intro b h
  obtain ⟨i, j, rfl, hi, hj⟩ := hb b h
  have hir : i < r := (pow_lt_pow_iff_right₀ (by decide : 1 < (2 : ℕ))).mp (hi.trans_le hr)
  have hjs : j < s := (pow_lt_pow_iff_right₀ (by decide : 1 < (3 : ℕ))).mp (hj.trans_le hs)
  exact Finset.mem_image.mpr ⟨(i,j), Finset.mem_filter.mpr
    ⟨Finset.mem_product.mpr ⟨Finset.mem_range.mpr hir, Finset.mem_range.mpr hjs⟩,
      hi.trans_le hN, hj.trans_le hN⟩, rfl⟩

private lemma short_box : ∀ N : Fin 64, 7 ≤ N.val →
    (N.val < 10 ∨ 12 < N.val) → (smoothBox 6 4 N.val).card < N.val := by
  decide +kernel

private lemma exceptions (B : Finset ℕ) (lo : 10 ≤ B.card) (hi : B.card ≤ 12)
    (hb : ∀ b ∈ B, ∃ i j : ℕ, b = 2^i*3^j ∧ 2^i < B.card ∧ 3^j < B.card)
    (hbad : ∀ x ∈ B, ∀ y ∈ B, x < Nat.gcd x y * B.card) : False := by
  have he : B ⊆ smoothBox 4 3 12 := box_subset B hb hi (by omega) (by omega)
  have incompatible : ∀ y ∈ B, 12*y ∉ B := by
    intro y hy hxy
    have h := hbad (12*y) hxy y hy
    rw [Nat.gcd_mul_left_left] at h
    nlinarith [Nat.mul_le_mul_left y hi]
  let omitted : Finset ℕ := {if 1 ∈ B then 12 else 1, if 2 ∈ B then 24 else 2,
    if 3 ∈ B then 36 else 3}
  have hdis : ∀ x ∈ omitted, x ∉ B := by
    intro x hx
    simp only [omitted, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with hx | hx | hx <;> subst x
    · split_ifs with h
      · exact incompatible 1 h
      · exact h
    · split_ifs with h
      · exact incompatible 2 h
      · exact h
    · split_ifs with h
      · exact incompatible 3 h
      · exact h
  have sub : B ⊆ smoothBox 4 3 12 \ omitted := by
    intro x hx
    exact Finset.mem_sdiff.mpr ⟨he hx, fun h => hdis x h hx⟩
  have nine : (smoothBox 4 3 12 \ omitted).card = 9 := by
    dsimp only [omitted]
    split_ifs <;> decide
  have := Finset.card_le_card sub
  omega

theorem grid_impossible (B : Finset ℕ) (hn : 7 ≤ B.card)
    (hb : ∀ b ∈ B, ∃ i j : ℕ, b = 2^i*3^j ∧ 2^i < B.card ∧ 3^j < B.card)
    (hbad : ∀ x ∈ B, ∀ y ∈ B, x < Nat.gcd x y * B.card)
    (large : ∀ N : ℕ, 64 ≤ N → ∃ k : ℕ, N ≤ 2^k ∧ k*k < N) : False := by
  by_cases h : B.card < 64
  · by_cases h' : B.card < 10 ∨ 12 < B.card
    · have lt := short_box ⟨B.card,h⟩ hn h'
      have le := Finset.card_le_card (box_subset B hb (le_refl _) (r := 6) (s := 4)
        (by omega) (by omega))
      exact (Nat.not_lt_of_ge le) lt
    · exact exceptions B (by omega) (by omega) hb hbad
  · obtain ⟨k,hk,hk'⟩ := large B.card (by omega)
    have hs : B.card ≤ 3^k := hk.trans (Nat.pow_le_pow_left (by decide : 2 ≤ 3) k)
    have le := Finset.card_le_card (box_subset B hb (le_refl _) hk hs)
    have card : (smoothBox k k B.card).card ≤ k*k := by
      exact Finset.card_image_le.trans ((Finset.card_filter_le _ _).trans_eq (by simp))
    exact (Nat.not_lt_of_ge (le.trans card)) hk'

end GrahamSmooth

theorem OMA.solution : OMA.R_Erdos402_erdos_402_R1_H1_R1.H1 := by
  intro B h0 hg hn _hsq smooth
  by_contra! bad
  exact GrahamSmooth.grid_impossible B hn (GrahamSmooth.grid_coordinates B h0 hg smooth bad)
    bad GrahamSmooth.largeGrid
