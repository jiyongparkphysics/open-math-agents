import FiveCount
import Mathlib.Data.ZMod.Basic
import Mathlib.Dynamics.PeriodicPts.Lemmas
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic

namespace A015134
open Function

abbrev pairMove (n : ℕ) (v : ZMod n × ZMod n) : ZMod n × ZMod n :=
  (v.2, v.1 + v.2)

/-- The Chinese remainder equivalence, applied to both components of a state. -/
def pairCRT {m n : ℕ} (h : m.Coprime n) :
    (ZMod (m*n) × ZMod (m*n)) ≃ ((ZMod m × ZMod m) × (ZMod n × ZMod n)) :=
  let e := (ZMod.chineseRemainder h).toEquiv
  (e.prodCongr e).trans (Equiv.prodProdProdComm _ _ _ _)

theorem pairCRT_semiconj {m n : ℕ} (h : m.Coprime n) :
    Semiconj (pairCRT h) (pairMove (m*n)) (Prod.map (pairMove m) (pairMove n)) := by
  intro v
  let e := ZMod.chineseRemainder h
  change (((e v.2).1, (e (v.1+v.2)).1), ((e v.2).2, (e (v.1+v.2)).2)) =
    (((e v.2).1, (e v.1).1+(e v.2).1), ((e v.2).2, (e v.1).2+(e v.2).2))
  rw [map_add]
  rfl

/-- For relatively prime moduli the state period is the least common multiple
of the two component periods. -/
theorem period_pairCRT {m n : ℕ} (h : m.Coprime n) (z : ZMod (m*n) × ZMod (m*n)) :
    minimalPeriod (pairMove (m*n)) z = Nat.lcm (minimalPeriod (pairMove m) ((pairCRT h z).1))
      (minimalPeriod (pairMove n) ((pairCRT h z).2)) := by
  rw [← minimalPeriod_prodMap, minimalPeriod_eq_minimalPeriod_iff]
  intro t
  change _ = z ↔ _ = pairCRT h z
  rw [← (pairCRT h).injective.eq_iff, (pairCRT_semiconj h).iterate_right t z]

theorem sum_period_pairCRT {m n : ℕ} [NeZero m] [NeZero n] (h : m.Coprime n) :
    (∑ z : ZMod (m*n) × ZMod (m*n), (1:ℚ) / minimalPeriod (pairMove (m*n)) z) =
    ∑ v : ZMod m × ZMod m, ∑ w : ZMod n × ZMod n,
      (1:ℚ)/(Nat.lcm (minimalPeriod (pairMove m) v) (minimalPeriod (pairMove n) w) : ℕ) := by
  simp_rw [period_pairCRT h]
  let weight (vw : (ZMod m × ZMod m) × (ZMod n × ZMod n)) :=
    (1:ℚ)/(Nat.lcm (minimalPeriod (pairMove m) vw.1) (minimalPeriod (pairMove n) vw.2) : ℕ)
  exact ((pairCRT h).sum_comp weight).trans (Fintype.sum_prod_type weight)

/-- The orbit-count formula for a relatively prime product. -/
theorem a_mul_coprime {m n : ℕ} [NeZero m] [NeZero n] (h : m.Coprime n) :
    (OMA.S_oeis_a015134.a (m*n) : ℚ) = ∑ v : ZMod m × ZMod m, ∑ w : ZMod n × ZMod n,
      (1:ℚ)/(Nat.lcm (minimalPeriod (pairMove m) v) (minimalPeriod (pairMove n) w) : ℕ) :=
  (FiveCount.a_eq_sum_inverse_period (m*n)).trans (sum_period_pairCRT h)

end A015134

