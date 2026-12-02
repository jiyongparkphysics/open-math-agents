import H2Counts
import UnramifiedField
import UnramifiedMembership

namespace A015134.H2
open OMA.S_oeis_a015134
open scoped Classical

/-- Full count at a prime whose period grows at its first lift. -/
theorem count_of_nonexceptional {p : ℕ} (hp : p.Prime) (h5 : p≠5)
    (hex : pisano (p^2) ≠ pisano p) (n : ℕ) :
    (a (p^n) : ℚ) = 1+((p+1)*((p:ℚ)^n-1)+n*(if InA053032 p then (p:ℚ)-1 else 0))/(pisano p) := by
  classical
  have : NeZero p := ⟨hp.ne_zero⟩
  by_cases h2 : p=2
  · subst p
    rw [if_neg not_in_two,pisano_two]
    simpa using regular_count (p:=2) (d:=3) (by decide) GoodPeriods.primitive_period_two n
  have h3 : 2<p := by have := hp.two_le; omega
  obtain ⟨e,h⟩ := Unramified.pisano_even hp h3
  have he : pisano p=2*e := by omega
  have hm := Unramified.one_zero_iff_odd_half hp h3 h5 he
  by_cases hi : InA053032 p
  · rw [if_pos hi,he,Nat.cast_mul,Nat.cast_ofNat]
    exact split_count (Unramified.split_spectrum_generic hp h3 h5 he (hm.mp hi) hex) n
  · obtain ⟨i,hi'⟩ := (Nat.even_or_odd e).resolve_right (fun odd => hi (hm.mpr odd))
    have h4 : 4 ∣ pisano p := ⟨i,by omega⟩
    rw [if_neg hi,mul_zero,add_zero]
    exact regular_count (Wss.pisano_bounds hp.pos).1 (Unramified.regular_spectrum hp h3 h5 h4 hex) n

/-- The increment used by the prime-power recurrence. The occurrence correction
is present exactly when there is a single zero in the base Pisano period. -/
theorem increment_of_nonexceptional {p : ℕ} (hp : p.Prime) (h5 : p≠5)
    (hex : pisano (p^2) ≠ pisano p) (k : ℕ) :
    ((a (p^(k+1)) : ℚ)-(a (p^k) : ℚ))*pisano p =
      ((p:ℚ)^2-1)*(p:ℚ)^k+(if InA053032 p then (p:ℚ)-1 else 0) := by
  classical
  rw [count_of_nonexceptional hp h5 hex, count_of_nonexceptional hp h5 hex, pow_succ, Nat.cast_succ]
  have hd : (0:ℚ)<pisano p := by exact_mod_cast (Wss.pisano_bounds hp.pos).1
  field_simp
  ring

/-- The two branches of the conditional increment, in quotient form. -/
theorem increment_cases {p : ℕ} (hp : p.Prime) (h5 : p≠5)
    (hex : pisano (p^2) ≠ pisano p) (k : ℕ) :
    (¬InA053032 p → (a (p^(k+1)):ℚ) - (a (p^k):ℚ) =
      (((p:ℚ)^2-1)*p^k) / pisano p) ∧
    (InA053032 p → (a (p^(k+1)):ℚ) - (a (p^k):ℚ) =
      (((p:ℚ)^2-1)*p^k+(p-1)) / pisano p) := by
  have d : (pisano p:ℚ)≠0 := by exact_mod_cast (Wss.pisano_bounds hp.pos).1.ne'
  have h := increment_of_nonexceptional hp h5 hex k
  constructor <;> intro hi <;> apply (eq_div_iff d).mpr <;> simpa [hi] using h

theorem bartell2024_sufficient (hn : NoExceptional) : Bartell2024 := by
  refine ⟨SplitCount.a_eleven,pure_thirteen,pure_seventeen,SplitCount.a_nineteen,pure_twentyThree,
    SplitCount.a_twentyNine,?_,?_⟩
  · intro p n hp hi h5
    by_cases h2 : p=2
    · subst p
      rw [pisano_two]
      exact regular_count (p:=2) (d:=3) (by decide) GoodPeriods.primitive_period_two n
    have h3 : 2<p := by have := hp.two_le; omega
    simpa only [if_neg hi,mul_zero,add_zero] using count_of_nonexceptional hp h5 (hn p hp h3 h5) n
  · intro p n hi
    have hp := hi.1
    have h3 : 2<p := by
      have hh : p≠2 := fun e => not_in_two (e ▸ hi)
      have := hp.two_le
      omega
    have h5 : p≠5 := fun e => not_in_five (e ▸ hi)
    simpa only [if_pos hi] using count_of_nonexceptional hp h5 (hn p hp h3 h5) n

/-- Bartell's 2024 formulas are equivalent to the first Pisano-period lift being
strict at every odd prime other than five. -/
theorem bartell2024_iff : Bartell2024 ↔ NoExceptional :=
  ⟨bartell2024_necessary,bartell2024_sufficient⟩

end A015134.H2

