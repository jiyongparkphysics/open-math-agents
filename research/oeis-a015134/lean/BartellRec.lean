import MixedCount
import SmallProfiles

namespace A015134
open OMA.S_oeis_a015134 Function

theorem value_small (m : ℕ) [NeZero m] (hm : m ∈ ([1,2,3,4,5,6,10] : List ℕ))
    (pos : ∀ t ∈ smallCycles m, 0<t) : (a m : ℚ) = (smallCycles m).length := by
  rw [FiveCount.a_eq_sum_inverse_period, small_profile m hm (fun n => (1:ℚ)/n)]
  have eqn : ((smallCycles m).map (fun t : ℕ => (t:ℚ)*(1/t))) =
      (smallCycles m).map (fun _ => (1:ℚ)) := by
    apply List.map_congr_left
    intro t ht
    have ht' : (0:ℚ)<t := by exact_mod_cast pos t ht
    field_simp
  rw [eqn]
  simp

theorem goodClosed {m p d : ℕ} [NeZero m] [NeZero p] (cop : m.Coprime p)
    (hm : m ∈ ([1,2,3,4,5,6,10] : List ℕ)) (hp : ∀ t ∈ smallCycles m, 0<t) (hd : 0<d)
    (prim : ∀ k, ∀ z : GoodCount.Pairs p (k+1),
      ((z.1.val : ZMod p) ≠ 0 ∨ (z.2.val : ZMod p) ≠ 0) →
      minimalPeriod GoodCount.move z = d*p^k)
    {u v w q : ℕ}
    (weight : ∀ k, gcdWeight (smallCycles m) (d*p^k) = bucket u v w q k)
    (g : ℕ → ℚ) (g0 : ((smallCycles m).length : ℚ) = g 0)
    (gs : ∀ k, g (k+1) = g k + ((p:ℚ)^2-1)*(p:ℚ)^k/d*(bucket u v w q k : ℕ)) :
    ∀ k, (a (m*p^k) : ℚ) = g k := by
  intro k
  induction k with
  | zero => simpa using (value_small m hm hp).trans g0
  | succ k ih =>
    rw [mixed_good_step cop k d (smallCycles m) hp (small_profile m hm) (prim k) hd,
      ih, weight, gs]

theorem fiveClosed {m : ℕ} [NeZero m] (cop : m.Coprime 5)
    (hm : m ∈ ([1,2,3,4,5,6,10] : List ℕ)) (hp : ∀ t ∈ smallCycles m, 0<t)
    {w : ℕ} (short : ∀ k, gcdWeight (smallCycles m) (4*5^k) = bucket w w w w k)
    (long : ∀ k, gcdWeight (smallCycles m) (20*5^k) = bucket w w w w k)
    (g : ℕ → ℚ) (g0 : ((smallCycles m).length : ℚ) = g 0)
    (gs : ∀ k, g (k+1)=g k+(5:ℚ)^k*((w:ℚ)+w)) :
    ∀ k, (a (m*5^k) : ℚ) = g k := by
  have eqb (k : ℕ) : bucket w w w w k = w := by
    rcases k with _|_|k <;> try rfl
    rcases k with _|k <;> rfl
  intro k
  induction k with
  | zero => simpa using (value_small m hm hp).trans g0
  | succ k ih =>
    rw [mixed_five_step cop k (smallCycles m) hp (small_profile m hm), ih, short, long, eqb, gs]

end A015134
