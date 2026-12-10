import OMAReductions.R_oeis_a067843_R1_H2_R1_H3_R3

/-! The reduction records the 130-prime bound. This file verifies it by comparing
the differing factors of two finite sets and evaluating the extremal product
exactly. The largest prime in the initial segment is 1777. -/

namespace OMA

/-- Among up to as many eligible primes as occur below a cutoff, the initial
segment maximizes the product of the factors p/(p-1). -/
theorem primeProduct_le_initial (T : ℕ) (P : ℕ → Prop) (S C : Finset ℕ) (hT : 2 ≤ T)
    (hC : ∀ p, p ∈ C ↔ p ≤ T ∧ p.Prime ∧ P p)
    (hS : ∀ p ∈ S, p.Prime ∧ P p) (hcard : S.card ≤ C.card) :
    (∏ p ∈ S, (p : ℚ) / ((p : ℚ) - 1)) ≤ ∏ p ∈ C, (p : ℚ) / ((p : ℚ) - 1) := by
  classical
  let w := fun p : ℕ => (p : ℚ) / ((p : ℚ) - 1)
  change (∏ p ∈ S, w p) ≤ ∏ p ∈ C, w p
  have one_le_w (p : ℕ) (hp : 2 ≤ p) : 1 ≤ w p := by
    have hp' : (2 : ℚ) ≤ p := by exact_mod_cast hp
    change 1 ≤ (p : ℚ) / ((p : ℚ) - 1)
    apply (le_div_iff₀ (by linarith)).2
    linarith
  have decreasing (a b : ℕ) (ha : 2 ≤ a) (hab : a ≤ b) : w b ≤ w a := by
    have ha' : (2 : ℚ) ≤ a := by exact_mod_cast ha
    have hab' : (a : ℚ) ≤ b := by exact_mod_cast hab
    change (b : ℚ) / ((b : ℚ) - 1) ≤ (a : ℚ) / ((a : ℚ) - 1)
    apply (div_le_div_iff₀ (by linarith) (by linarith)).2
    nlinarith
  have hextra : (S \ C).card ≤ (C \ S).card := by
    have hs := Finset.card_sdiff_add_card_inter S C
    have hc := Finset.card_sdiff_add_card_inter C S
    rw [Finset.inter_comm C S] at hc
    omega
  have upper : (∏ p ∈ S \ C, w p) ≤ ∏ _p ∈ S \ C, w T := by
    apply Finset.prod_le_prod
    · intro p hp
      exact zero_le_one.trans (one_le_w p (hS p (Finset.mem_sdiff.mp hp).1).1.two_le)
    · intro p hp
      obtain ⟨hs, hc⟩ := Finset.mem_sdiff.mp hp
      have hgt : ¬ p ≤ T := fun h => hc ((hC p).2 ⟨h, hS p hs⟩)
      exact decreasing T p hT (by omega)
  have lower : (∏ _p ∈ C \ S, w T) ≤ ∏ p ∈ C \ S, w p := by
    apply Finset.prod_le_prod
    · intro _ _
      exact zero_le_one.trans (one_le_w T hT)
    · intro p hp
      obtain ⟨hpt, hprime, _⟩ := (hC p).1 (Finset.mem_sdiff.mp hp).1
      exact decreasing p T hprime.two_le hpt
  have hdiff : (∏ p ∈ S \ C, w p) ≤ ∏ p ∈ C \ S, w p := by
    simpa only [Finset.prod_const] using
      upper.trans ((by simpa only [Finset.prod_const] using
        pow_le_pow_right₀ (one_le_w T hT) hextra : (∏ _p ∈ S \ C, w T) ≤ ∏ _p ∈ C \ S, w T).trans lower)
  have hcommon : 0 ≤ ∏ p ∈ S ∩ C, w p := by
    apply Finset.prod_nonneg
    intro p hp
    exact zero_le_one.trans (one_le_w p (hS p (Finset.mem_inter.mp hp).1).1.two_le)
  have split (A B : Finset ℕ) : (∏ p ∈ A \ B, w p) * (∏ p ∈ A ∩ B, w p) = ∏ p ∈ A, w p := by
    rw [← Finset.prod_union (Finset.disjoint_sdiff_inter A B), Finset.sdiff_union_inter]
  rw [← split S C, ← split C S, Finset.inter_comm C S]
  exact mul_le_mul_of_nonneg_right hdiff hcommon

end OMA

namespace A067843Certificate

def sieve (bound : ℕ) : Finset ℕ :=
  (Finset.range bound).filter fun p =>
    p % 24 ∈ ({1, 5, 19, 23} : Finset ℕ) ∧ 2 ≤ p ∧
      (List.range (p.sqrt + 1)).all (fun d => decide (2 ≤ d → p % d ≠ 0)) = true

theorem sieve_spec (bound : ℕ) :
    ((Finset.range bound).filter fun p =>
      p.Prime ∧ p % 24 ∈ ({1, 5, 19, 23} : Finset ℕ)) = sieve bound := by
  ext p
  simp only [sieve, Finset.mem_filter, Nat.prime_def_le_sqrt, List.all_eq_true, List.mem_range,
    Nat.lt_succ_iff, decide_eq_true_eq, Nat.dvd_iff_mod_eq_zero]
  constructor
  · rintro ⟨hb, ⟨hp, h⟩, hr⟩
    exact ⟨hb, hr, hp, fun d hd h2 => h d h2 hd⟩
  · rintro ⟨hb, hr, hp, h⟩
    exact ⟨hb, ⟨hp, fun d h2 hd => h d hd h2⟩, hr⟩

def C : Finset ℕ :=
  (Finset.range 1778).filter fun p =>
    p.Prime ∧ p % 24 ∈ ({1, 5, 19, 23} : Finset ℕ)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem card_C : C.card = 130 := by
  rw [show C = sieve 1778 from sieve_spec _]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem prod_C : (∏ p ∈ C, (p : ℚ) / ((p : ℚ) - 1)) < 2 := by
  rw [show C = sieve 1778 from sieve_spec _]
  decide +kernel

end A067843Certificate

theorem OMA.solution : OMA.R_oeis_a067843_R1_H2_R1_H3_R3.H2 := by
  intro S hprime hres hcard
  let P := fun p : ℕ => p % 24 ∈ ({1, 5, 19, 23} : Finset ℕ)
  have hC (p : ℕ) : p ∈ A067843Certificate.C ↔ p ≤ 1777 ∧ p.Prime ∧ P p := by
    simp only [A067843Certificate.C, Finset.mem_filter, Finset.mem_range, P]
    exact and_congr (show p < 1778 ↔ p ≤ 1777 by omega) Iff.rfl
  have hcount : S.card ≤ A067843Certificate.C.card := by
    rw [A067843Certificate.card_C]
    exact hcard
  exact lt_of_le_of_lt (OMA.primeProduct_le_initial 1777 P S A067843Certificate.C
    (by decide) hC (fun p hp => ⟨hprime p hp, hres p hp⟩) hcount) A067843Certificate.prod_C
