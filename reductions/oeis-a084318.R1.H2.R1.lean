import OMAReductions.R_oeis_a084318_R1
import Mathlib.RingTheory.Radical.NatInt

/-!
# OEIS A084318 on inputs greater than 100

The successor concatenates the distinct prime factors in ascending order.
Thus a number and its radical have identical successors. Of the 32 possible
prime supports for 11-smooth positive integers, all but the support of 330
are handled by the finite certificate in H3.
-/

namespace OMA.R_oeis_a084318_R1_H2_R1

open OMA.S_oeis_a084318 UniqueFactorizationMonoid

/-- The tail for integers having a prime factor greater than 11. -/
def H1 : Prop := ∀ n : ℕ, 100 < n → ¬ radical n ∣ 2310 →
  ∃ k : ℕ, f (f^[k] n) = f^[k] n

/-- One orbit covers all integers with prime support {2, 3, 5, 11}. -/
def H2 : Prop := ∃ k : ℕ, f (f^[k] 330) = f^[k] 330

/-- The 31 remaining squarefree representatives. -/
def H3 : Prop := ∀ r : ℕ, r ∣ 2310 → r ≠ 330 →
  ∃ k : ℕ, f (f^[k] r) = f^[k] r

/-- The first step depends only on the set of prime factors. -/
theorem step_radical (n : ℕ) : f (radical n) = f n := by
  have h : (radical n).primeFactors = n.primeFactors := by
    simpa only [primeFactors_eq_natPrimeFactors] using
      (primeFactors_radical (a := n))
  simp only [f, h]

/-- If the orbit of the radical reaches a fixed point, the original orbit
does as well, with at most one additional step. -/
theorem of_radical (n : ℕ)
    (h : ∃ k : ℕ, f (f^[k] (radical n)) = f^[k] (radical n)) :
    ∃ k : ℕ, f (f^[k] n) = f^[k] n := by
  obtain ⟨k, hk⟩ := h
  refine ⟨k + 1, ?_⟩
  have hsucc : f (f^[k + 1] (radical n)) = f^[k + 1] (radical n) := by
    simp only [Function.iterate_succ_apply', hk]
  simpa only [Function.iterate_succ_apply, step_radical] using hsucc

/-- A positive integer has radical dividing 2310 precisely when it is
11-smooth. -/
theorem radical_dvd_2310_iff {n : ℕ} (hn : 0 < n) :
    radical n ∣ 2310 ↔ ∀ p : ℕ, p.Prime → p ∣ n → p ≤ 11 := by
  rw [radical_dvd_iff_primeFactors_subset (by decide : (2310 : ℕ) ≠ 0),
    primeFactors_eq_natPrimeFactors]
  constructor
  · intro h p hp hd
    have hmem := h (Nat.mem_primeFactors.mpr ⟨hp, hd, hn.ne'⟩)
    have hdvd : p ∣ 2 * 3 * 5 * 7 * 11 := Nat.dvd_of_mem_primeFactors hmem
    simp only [hp.dvd_mul] at hdvd
    rcases hdvd with (((h | h) | h) | h) | h <;>
      exact (Nat.le_of_dvd (by decide) h).trans (by decide)
  · intro h p hp
    obtain ⟨hprime, hd, _⟩ := Nat.mem_primeFactors.mp hp
    have hlt : p < 12 := Nat.lt_succ_of_le (h p hprime hd)
    have divides : ∀ q : Fin 12, (q : ℕ).Prime → (q : ℕ) ∣ 2310 := by decide
    exact Nat.mem_primeFactors.mpr ⟨hprime, divides ⟨p, hlt⟩ hprime, by decide⟩


theorem main : H1 → H2 → H3 → OMA.R_oeis_a084318_R1.H2 := by
  intro hlarge h330 hfinite n hn _
  by_cases hs : radical n ∣ 2310
  · apply of_radical
    by_cases he : radical n = 330
    · rw [he]
      exact h330
    · exact hfinite (radical n) hs he
  · exact hlarge n hn hs

end OMA.R_oeis_a084318_R1_H2_R1
