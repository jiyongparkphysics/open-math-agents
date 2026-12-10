import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.List.FinRange

namespace MatchingPeeling

/-- Parameters for the power projection on the units modulo p. -/
structure DigitCertificate where
  p : ℕ
  q : ℕ
  e : ℕ
  h : ℕ

private def trialPrime (n : ℕ) : Bool :=
  decide (2 ≤ n) && decide (n ≤ 6841) &&
    (List.range 81).all (fun i => n == i+2 || n % (i+2) != 0)

private theorem prime_of_trialPrime {n : ℕ} (h : trialPrime n = true) : n.Prime := by
  simp only [trialPrime,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨lo,hi⟩,checked⟩ := h
  by_contra bad
  have square := Nat.minFac_sq_le_self (by omega : 0 < n) bad
  have lower := (Nat.minFac_prime (by omega : n ≠ 1)).two_le
  have upper : n.minFac ≤ 82 := by
    by_contra! big
    have lowerSq := Nat.pow_le_pow_left (show 83 ≤ n.minFac by omega) 2
    omega
  have item := List.all_eq_true.mp checked (n.minFac-2) (List.mem_range.mpr (by omega))
  rw [show n.minFac-2+2=n.minFac by omega,Nat.mod_eq_zero_of_dvd (Nat.minFac_dvd n)] at item
  simp at item
  exact bad (Nat.prime_def_minFac.mpr ⟨lo,item.symm⟩)

def DigitCertificate.Valid (w : DigitCertificate) : Prop :=
  trialPrime w.p = true ∧ 23 ≤ w.p ∧ w.p ≤ 6841 ∧ trialPrime w.q = true ∧ 8 < w.q ∧ 0 < w.h ∧
  w.p-1 = w.q^w.e*w.h ∧
  (List.ofFn (fun i : Fin 10 => (i.val+1)^w.h % w.p)).Nodup

instance (w : DigitCertificate) : Decidable w.Valid := by
  unfold DigitCertificate.Valid
  infer_instance

theorem DigitCertificate.primes {w : DigitCertificate} (hw : w.Valid) : w.p.Prime ∧ w.q.Prime :=
  ⟨prime_of_trialPrime hw.1,prime_of_trialPrime hw.2.2.2.1⟩

end MatchingPeeling
