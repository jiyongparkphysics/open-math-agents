import ExtraPrimes
import SplitCount
import Wss

namespace A015134.H2
open Function OMA.S_oeis_a015134

/-- The non-exceptional lifting condition, restricted to the odd primes other than five. -/
def NoExceptional : Prop := ∀ p : ℕ, p.Prime → 2<p → p≠5 → pisano (p^2) ≠ pisano p

theorem regular_count {p d : ℕ} [NeZero p] (hd : 0<d)
    (prim : ∀ k, ∀ z : GoodCount.Pairs p (k+1),
      ((z.1.val : ZMod p) ≠ 0 ∨ (z.2.val : ZMod p) ≠ 0) →
      minimalPeriod GoodCount.move z = d*p^k) (n : ℕ) :
    (a (p^n) : ℚ) = 1+((p+1)*((p:ℚ)^n-1))/d := by
  induction n with
  | zero =>
    have h : a 1 = 1 := by decide
    simp [h]
  | succ k ih =>
    rw [FiveCount.a_eq_sum_inverse_period] at ih ⊢
    have h := GoodCount.sum_period_step p k (d*p^k) (fun t => (1:ℚ)/t) (prim k)
    change (∑ z : GoodCount.Pairs p k, 1/(minimalPeriod GoodCount.move z : ℚ)) = _ at ih
    change (∑ z : GoodCount.Pairs p (k+1), 1/(minimalPeriod GoodCount.move z : ℚ)) = _
    rw [h,ih]
    push_cast
    have hp : (0:ℚ)<p := by exact_mod_cast NeZero.pos p
    have hd' : (0:ℚ)<d := by exact_mod_cast hd
    rw [two_mul k,pow_add,pow_succ]
    field_simp
    ring

theorem split_count {p e : ℕ} [NeZero p] (spec : SplitPrimes.SplitSpectrum p e) (n : ℕ) :
    (a (p^n):ℚ) = 1+((p+1)*((p:ℚ)^n-1)+n*(p-1))/(2*e) := by
  induction n with
  | zero =>
    have h : a 1 = 1 := by decide
    simp [h]
  | succ k ih =>
    rw [SplitCount.split_step spec,ih,pow_succ]
    push_cast
    ring

private theorem pisano_small {p T : ℕ} (hT : 0<T)
    (good : Nat.fib T % p=0 ∧ Nat.fib (T+1) % p=1%p)
    (first : ∀ r : Fin T, 0<r.val → ¬(Nat.fib r.val % p=0 ∧ Nat.fib (r.val+1) % p=1%p)) :
    pisano p = T := by
  let S := {k : ℕ | 0<k ∧ Nat.fib k % p=0 ∧ Nat.fib (k+1) % p=1%p}
  have mem : T ∈ S := ⟨hT,good⟩
  change sInf S = T
  refine (Nat.sInf_le mem).antisymm ?_
  have hs := Nat.sInf_mem (show S.Nonempty from ⟨T,mem⟩)
  by_contra! hlt
  exact first ⟨sInf S,hlt⟩ hs.1 hs.2

theorem pisano_two : pisano 2 = 3 := pisano_small (by decide) (by decide) (by decide)

theorem pisano_four : pisano 4 = 6 := pisano_small (by decide) (by decide) (by decide)

theorem pisano_five : pisano 5 = 20 := pisano_small (by decide) (by decide) (by decide)

theorem not_in_two : ¬InA053032 2 := by
  rintro ⟨_,h,_⟩
  exact (by decide : ¬Odd 2) h

theorem not_in_five : ¬InA053032 5 := by
  unfold InA053032
  rw [pisano_five]
  decide

theorem bartell2024_necessary (h : Bartell2024) : NoExceptional :=
  fun _ hp h3 h5 => Wss.bartell2024_excludes_wall_sun_sun h hp h3 h5

end A015134.H2

