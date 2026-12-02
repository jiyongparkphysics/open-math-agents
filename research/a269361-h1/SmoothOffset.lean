import SmoothDescent

namespace A269361Descent
open OMA.S_oeis_a269361 A269361

/-- Every vertex of the form `2^k-3`, for `k ≥ 4`, has a smaller positive
neighbor congruent to 1 modulo 4. For even `k` the multiplier is
`(2^k-1)/3`, and for odd `k` it is `(2^k-5)/3`. -/
theorem offset_three_neighbor (k : ℕ) (hk : 4 ≤ k) :
    ∃ m : ℕ, 0 < m ∧ m < 2^k-3 ∧ m%4 = 1 ∧ IsFibbinary m ∧
      IsFibbinary ((2^k-3)*m) := by
  obtain ⟨s,r,hs,hexp⟩ :
      ∃ s r : ℕ, (s=2 ∨ s=3) ∧ k=s+2*r := by
    by_cases he : k%2=0
    · exact ⟨2, (k-2)/2, Or.inl rfl, by omega⟩
    · exact ⟨3, (k-3)/2, Or.inr rfl, by omega⟩
  let a := repunit 2 r
  let u := 2^s*a
  let e := 2^s-3
  have geom : 3*a+1 = 4^r := repunit_geom 2 r
  have expand : 2^k = 3*u+2^s := by
    rw [hexp, pow_add, pow_mul]
    change 2^s * 4^r = 3*(2^s*a)+2^s
    rw [← geom]
    ring
  have low : e = 1 ∨ e = 5 := by
    rcases hs with rfl | rfl <;> decide
  have decomp : 2^s=e+3 := by
    rcases hs with rfl | rfl <;> rfl
  have y_eq : 2^k-3=3*u+e := by omega
  have uclass : u%4=0 := by
    rcases hs with rfl | rfl <;> dsimp [u] <;> omega
  have fib_low : IsFibbinary e := by
    rcases low with h | h <;> rw [h] <;> exact FibGraph.fibOfMask (by decide)
  have fib_high : IsFibbinary u := (FibGraph.fibShift s a).mpr (repunit_fib 2 r (by decide))
  have fib_m : IsFibbinary (u+1) := by
    have gap : 1 < 2^(s-1) := by rcases hs with rfl | rfl <;> decide
    have blocks := separated (show IsFibbinary 1 from FibGraph.fibOfMask (by decide))
      (repunit_fib 2 r (by decide)) gap
    simpa only [u, a, show s-1+1=s by omega] using blocks
  have bnd : (2:ℕ)^4 ≤ 2^k := Nat.pow_le_pow_right (by decide) hk
  have bndLow : (2:ℕ)^3 ≤ 2^(k-1) := Nat.pow_le_pow_right (by decide) (by omega)
  have size : e < 2^(k-1) := by
    change 8 ≤ _ at bndLow
    omega
  refine ⟨u+1, by omega, ?_, by omega, fib_m, ?_⟩
  · change 16 ≤ _ at bnd
    omega
  · have prod : (2^k-3)*(u+1) = 2^k*u+e := by
      rw [y_eq, expand, decomp]
      ring
    rw [prod, ← show k-1+1=k by omega]
    exact separated fib_low fib_high size

private theorem offset_three_mod_four (k : ℕ) (hk : 4 ≤ k) : (2^k-3)%4=1 := by
  have split : (2:ℕ)^k = 4*2^(k-2) := by
    conv_lhs => rw [show k=2+(k-2) by omega, pow_add]
    rfl
  have pos := Nat.two_pow_pos (k-2)
  rw [split]
  omega

/-- In particular every prime of this shape satisfies the smooth-neighbor
condition. The result also holds for composite values of `2^k-3`. -/
theorem smoothNeighbor_offset_three (k : ℕ) (hk : 4 ≤ k) : SmoothNeighbor (2^k-3) := by
  obtain ⟨m, hm, small, hm4, _, fib⟩ := offset_three_neighbor k hk
  exact ⟨m, ⟨m/2, by omega⟩, fun q _ hqm => (Nat.le_of_dvd hm hqm).trans_lt small,
    by simpa only [classOne, if_pos (offset_three_mod_four k hk)] using fib⟩

/-- From 1 to every `2^k-3`, with `k ≥ 4`, the shortest path has two edges. -/
theorem offset_three_exactly_two (k : ℕ) (hk : 4 ≤ k) :
    ¬ Edge 1 (2^k-3) ∧ ∃ m : ℕ, Edge 1 m ∧ Edge m (2^k-3) := by
  obtain ⟨m, hm, hlt, _, mf, yf⟩ := offset_three_neighbor k hk
  refine ⟨?_, m, ⟨hm, by simpa only [Nat.one_mul] using mf⟩,
    ⟨by omega, by simpa only [Nat.mul_comm m] using yf⟩⟩
  intro hedge
  have h : IsFibbinary (2^k-3) := by simpa only [Nat.one_mul] using hedge.2
  have trunc : IsFibbinary ((2^k-3)%2^4) := by
    intro i hi
    simp only [Nat.testBit_mod_two_pow, Bool.and_eq_true] at hi
    exact h i ⟨hi.1.2, hi.2.2⟩
  have split : (2:ℕ)^k = 16*2^(k-4) := by
    conv_lhs => rw [show k=4+(k-4) by omega, pow_add]
    rfl
  have pos := Nat.two_pow_pos (k-4)
  have low : (2^k-3)%16 = 13 := by rw [split]; omega
  change IsFibbinary ((2^k-3)%16) at trunc
  rw [low] at trunc
  exact trunc 2 ⟨by decide, by decide⟩

/-- Any admissible multiple of `2^k-3` satisfies the official descent
conclusion, via a two-edge path from its cofactor. -/
theorem descent_of_offset_three_dvd (y k : ℕ) (hk : 4 ≤ k) (hy : y%4=1)
    (hdiv : 2^k-3 ∣ y) :
    ∃ z : ℕ, 0 < z ∧ z < y ∧ oddPart z%4=1 ∧ Path z y := by
  obtain ⟨u, rfl⟩ := hdiv
  have odd_y : Odd ((2^k-3)*u) := Nat.odd_iff.mpr (by omega)
  have odd_u := (Nat.odd_mul.mp odd_y).2
  obtain ⟨_, m, hm, hn⟩ := offset_three_exactly_two k hk
  obtain ⟨w, left, right⟩ := lift_bridge odd_u (by decide) hm hn
  have left' : Edge u w := by simpa only [Nat.mul_one] using left
  have right' : Edge w ((2^k-3)*u) := by simpa only [Nat.mul_comm u] using right
  have uc : oddPart u%4=1 := by
    rw [show oddPart u=u by simpa using FibGraph.oddPartSplit 0 odd_u]
    simpa only [Nat.mul_mod (2^k-3) u, offset_three_mod_four k hk, Nat.one_mul, Nat.mod_mod] using hy
  have bnd : (2:ℕ)^4 ≤ 2^k := Nat.pow_le_pow_right (by decide) hk
  change 16 ≤ _ at bnd
  have less := Nat.mul_lt_mul_of_pos_right (show 1 < 2^k-3 by omega) odd_u.pos
  exact ⟨u, odd_u.pos, by simpa only [Nat.one_mul] using less, uc,
    (Relation.ReflTransGen.single left').tail right'⟩

end A269361Descent
