import ProductPeriods
import GoodCount
import FiveSpectrum
import PrimeWeights

namespace A015134
open Function OMA.S_oeis_a015134

private noncomputable def mixedWeight (m : ℕ) [NeZero m] (L : ℕ) : ℚ :=
  ∑ v : ZMod m × ZMod m, (1:ℚ) / Nat.lcm (minimalPeriod (pairMove m) v) L

private theorem mixed_sum {m n : ℕ} [NeZero m] [NeZero n] (h : m.Coprime n) :
    (a (m*n) : ℚ) = ∑ v : ZMod n × ZMod n, mixedWeight m (minimalPeriod (pairMove n) v) := by
  rw [a_mul_coprime h, Finset.sum_comm]
  rfl

private theorem mixedWeight_eq {m : ℕ} [NeZero m] (ts : List ℕ) (ts_pos : ∀ t ∈ ts, 0<t)
    (profile : ∀ f : ℕ → ℚ, (∑ v : ZMod m × ZMod m, f (minimalPeriod (pairMove m) v)) =
      (ts.map (fun t : ℕ => (t:ℚ)*f t)).sum) {L : ℕ} (hl : 0<L) :
    mixedWeight m L = (gcdWeight ts L : ℚ) / L := by
  have one (t : ℕ) (ht : 0<t) : (t:ℚ)* (1/(Nat.lcm t L : ℕ)) = (Nat.gcd t L : ℕ) / (L:ℚ) := by
    have hmul : (Nat.gcd t L : ℚ)*(Nat.lcm t L : ℚ) = (t:ℚ)*L := by
      exact_mod_cast Nat.gcd_mul_lcm t L
    have hL : (L:ℚ) ≠ 0 := by exact_mod_cast hl.ne'
    have hc : (Nat.lcm t L : ℚ) ≠ 0 := by exact_mod_cast (Nat.lcm_pos ht hl).ne'
    field_simp
    linarith
  change (∑ v : ZMod m × ZMod m, (fun t => (1:ℚ)/(Nat.lcm t L : ℕ))
    (minimalPeriod (pairMove m) v)) = _
  refine (profile (fun t : ℕ => (1:ℚ)/(Nat.lcm t L : ℕ))).trans ?_
  clear profile
  induction ts with
  | nil => simp [gcdWeight]
  | cons t s ih =>
    have ht := ts_pos t (by simp)
    have hs (i : ℕ) (hi : i ∈ s) : 0 < i := ts_pos i (by simp [hi])
    change (t:ℚ)*(1/(Nat.lcm t L : ℕ)) +
      (s.map (fun i : ℕ => (i:ℚ)*(1/(Nat.lcm i L : ℕ)))).sum =
      ↑(Nat.gcd t L + gcdWeight s L) / L
    rw [one t ht, ih hs, Nat.cast_add, add_div]

theorem mixed_good_step {m p : ℕ} [NeZero m] [NeZero p] (cop : m.Coprime p)
    (k d : ℕ) (ts : List ℕ) (ts_pos : ∀ t ∈ ts, 0<t)
    (profile : ∀ f : ℕ → ℚ, (∑ v : ZMod m × ZMod m, f (minimalPeriod (pairMove m) v)) =
      (ts.map (fun t : ℕ => (t:ℚ)*f t)).sum)
    (prim : ∀ v : GoodCount.Pairs p (k+1),
      ((v.1.val : ZMod p) ≠ 0 ∨ (v.2.val : ZMod p) ≠ 0) →
      minimalPeriod GoodCount.move v = d*p^k) (hd : 0<d) :
    (a (m*p^(k+1)):ℚ) = a (m*p^k) +
      ((p:ℚ)^2-1)*(p:ℚ)^k/d * gcdWeight ts (d*p^k) := by
  rw [mixed_sum (cop.pow_right (k+1)), mixed_sum (cop.pow_right k)]
  have hstep := GoodCount.sum_period_step p k (d*p^k) (mixedWeight m) prim
  rw [hstep]
  congr 1
  have hp := Nat.pos_of_ne_zero (NeZero.ne p)
  rw [mixedWeight_eq ts ts_pos profile (Nat.mul_pos hd (pow_pos hp k))]
  push_cast
  have hP : (p:ℚ) ≠ 0 := by exact_mod_cast hp.ne'
  have hD : (d:ℚ) ≠ 0 := by exact_mod_cast hd.ne'
  rw [two_mul k, pow_add]
  field_simp

theorem mixed_five_step {m : ℕ} [NeZero m] (cop : m.Coprime 5) (k : ℕ) (ts : List ℕ)
    (ts_pos : ∀ t ∈ ts, 0<t)
    (profile : ∀ f : ℕ → ℚ, (∑ v : ZMod m × ZMod m, f (minimalPeriod (pairMove m) v)) =
      (ts.map (fun t : ℕ => (t:ℚ)*f t)).sum) :
    (a (m*5^(k+1)):ℚ) = a (m*5^k) + (5:ℚ)^k *
      ((gcdWeight ts (4*5^k):ℚ) + gcdWeight ts (20*5^k)) := by
  rw [mixed_sum (cop.pow_right (k+1)), mixed_sum (cop.pow_right k)]
  have step := fiveSpectrum k (mixedWeight m)
  change (∑ z : Pair5 (k+1), mixedWeight m (minimalPeriod move5 z)) =
    (∑ z : Pair5 k, mixedWeight m (minimalPeriod move5 z)) + _
  rw [step]
  congr 1
  rw [mixedWeight_eq ts ts_pos profile (show 0<4*5^k by positivity),
      mixedWeight_eq ts ts_pos profile (show 0<20*5^k by positivity)]
  push_cast
  rw [two_mul k,pow_add]
  field_simp

end A015134