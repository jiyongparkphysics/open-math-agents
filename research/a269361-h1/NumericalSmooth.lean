import SmoothDescent

/-! Kernel-checked smooth neighbors for all odd primes through 8191. -/
namespace A269361Descent

open OMA.S_oeis_a269361

/-- Most small witnesses fit in the arithmetic progression. The two added
multipliers also cover the composite input 3683 and the prime input 8191. -/
private def candidates : List ℕ :=
  (List.range 911).map (fun i => 4*i + 1) ++ [12201, 28217]

private def validNeighbor (p m : ℕ) : Bool :=
  let v := classOne p * m
  decide (v &&& (2*v) = 0) &&
    decide (m % 2 = 1) &&
    (decide (m < p) || m.primeFactorsList.all (fun q => decide (q < p)))

private theorem validNeighbor_sound {p m : ℕ} (h : validNeighbor p m = true) :
    SmoothNeighbor p := by
  simp only [validNeighbor, Bool.and_eq_true, Bool.or_eq_true,
    decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨mask, odd⟩, small⟩ := h
  have hm : Odd m := Nat.odd_iff.mpr odd
  refine ⟨m, hm, ?_, FibGraph.fibOfMask mask⟩
  intro q hq hd
  rcases small with lt | factors
  · exact (Nat.le_of_dvd hm.pos hd).trans_lt lt
  · exact factors q (Nat.mem_primeFactorsList'.mpr ⟨hq, hd, hm.pos.ne'⟩)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem covered :
    (List.range 4095).all (fun i => candidates.any (validNeighbor (2*i+3))) = true := by
  decide +kernel

/-- The finite certificate checks every odd input from 3 to 8191 inclusive. -/
theorem smooth_neighbors_8191 {p : ℕ} (low : 3 ≤ p) (bound : p ≤ 8191) (odd : Odd p) :
    SmoothNeighbor p := by
  let i := (p-3)/2
  have index : i < 4095 := by dsimp [i]; omega
  have eqn : 2*i+3 = p := by
    have parity := Nat.odd_iff.mp odd
    dsimp [i]; omega
  have member := List.all_eq_true.mp covered i (List.mem_range.mpr index)
  change candidates.any (validNeighbor (2*i+3)) = true at member
  rw [eqn] at member
  obtain ⟨m, _, hm⟩ := List.any_eq_true.mp member
  exact validNeighbor_sound hm

/-- Unconditional connectivity of every normalized odd prime through 8191. -/
theorem prime_connected_8191 (p : ℕ) (bound : p ≤ 8191) (prime : p.Prime) (odd : Odd p) :
    Path 1 (classOne p) := by
  apply connected_of_smooth_neighbors_up_to (B := 8191) ?_ p bound prime odd
  intro q hq hprime hodd
  have h2 := hprime.two_le
  have parity := Nat.odd_iff.mp hodd
  exact smooth_neighbors_8191 (by omega) hq hodd

/-- The vertex may be arbitrarily large: the bound applies to its prime factors. -/
theorem smooth_connected_8191 (n : ℕ) (odd : Odd n)
    (smooth : ∀ p : ℕ, p.Prime → p ∣ n → p ≤ 8191) : Path 1 (classOne n) :=
  classOne_of_prime_divisors n odd fun p hp op hd =>
    prime_connected_8191 p (smooth p hp hd) hp op

/-- The official descent conclusion holds for every admissible 8191-smooth vertex. -/
theorem descent_8191_smooth (y : ℕ) (large : 4096 < y) (hy : y % 4 = 1)
    (smooth : ∀ p : ℕ, p.Prime → p ∣ y → p ≤ 8191) :
    ∃ z : ℕ, 0 < z ∧ z < y ∧ oddPart z % 4 = 1 ∧ Path z y := by
  have odd : Odd y := Nat.odd_iff.mpr (by omega)
  exact ⟨1, by decide, by omega, by simp [oddPart],
    by simpa only [classOne, if_pos hy] using smooth_connected_8191 y odd smooth⟩

end A269361Descent
