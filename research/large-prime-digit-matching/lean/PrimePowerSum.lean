import Mathlib

namespace MatchingCharacter

open Polynomial

/-- A vanishing sum of powers of a primitive root of prime-power order has length
divisible by the underlying prime. Repeated powers are allowed. -/
theorem dvd_card_of_sum_pow_eq_zero {K ι : Type*} [Field K] [CharZero K]
    (s : Finset ι) (a : ι → ℕ) {q e : ℕ} (hq : q.Prime) (ζ : K)
    (hζ : IsPrimitiveRoot ζ (q^e)) (h : ∑ i ∈ s, ζ^(a i) = 0) : q ∣ s.card := by
  classical
  cases e with
  | zero =>
    have hone : ζ=1 := by simpa using hζ.pow_eq_one
    subst ζ
    have hcard : s.card = 0 := by simpa using h
    simp [hcard]
  | succ e =>
    let : Fact q.Prime := ⟨hq⟩
    let P : ℤ[X] := ∑ i ∈ s, X^(a i)
    have hpos : 0 < q^(e+1) := pow_pos hq.pos _
    have hroot : aeval ζ P = 0 := by simpa [P] using h
    have hdiv : cyclotomic (q^(e+1)) ℤ ∣ P := by
      rw [cyclotomic_eq_minpoly hζ hpos]
      exact minpoly.isIntegrallyClosed_dvd (hζ.isIntegral hpos) hroot
    obtain ⟨Q,hQ⟩ := hdiv
    have eq := congrArg (eval (1:ℤ)) hQ
    have hcard : (s.card:ℤ) = (q:ℤ) * Q.eval 1 := by
      simpa [P,eval_finsetSum,eval_mul] using eq
    exact Int.natCast_dvd_natCast.mp ⟨Q.eval 1,hcard⟩

theorem sum_pow_ne_zero {K ι : Type*} [Field K] [CharZero K]
    (s : Finset ι) (a : ι → ℕ) {q e : ℕ} (hq : q.Prime) (ζ : K)
    (hζ : IsPrimitiveRoot ζ (q^e)) (hcard : ¬ q ∣ s.card) : ∑ i ∈ s, ζ^(a i) ≠ 0 :=
  fun h => hcard (dvd_card_of_sum_pow_eq_zero s a hq ζ hζ h)

/-- Complex form that needs only a common order bound on the summands. -/
theorem complex_sum_ne_zero {ι : Type*} (s : Finset ι) (v : ι → ℂ) {q e : ℕ}
    (hq : q.Prime) (hv : ∀ i ∈ s, (v i)^(q^e) = 1) (hcard : ¬ q ∣ s.card) :
    ∑ i ∈ s, v i ≠ 0 := by
  classical
  let : NeZero (q^e) := ⟨pow_ne_zero _ hq.ne_zero⟩
  have hz := Complex.isPrimitiveRoot_exp (q^e) (NeZero.ne _)
  have represent (i : ι) : ∃ a : ℕ, i ∈ s → Complex.exp (2 * Real.pi * Complex.I / (q^e : ℕ)) ^ a = v i := by
    by_cases hi : i ∈ s
    · obtain ⟨a,_,ha⟩ := hz.eq_pow_of_pow_eq_one (hv i hi)
      exact ⟨a,fun _ => ha⟩
    · exact ⟨0,fun h => (hi h).elim⟩
  choose a ha using represent
  rw [← Finset.sum_congr rfl ha]
  exact sum_pow_ne_zero s a hq _ hz hcard

end MatchingCharacter
