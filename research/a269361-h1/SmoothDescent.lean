import PrimeReduction

namespace A269361Descent
open OMA.S_oeis_a269361

/-- The normalized vertex has an odd neighbor whose prime factors are all below p. -/
def SmoothNeighbor (p : ℕ) : Prop :=
  ∃ m : ℕ, Odd m ∧ (∀ q : ℕ, q.Prime → q ∣ m → q < p) ∧ IsFibbinary (classOne p * m)

/-- Connectivity of normalized prime divisors implies connectivity of the normalized product. -/
theorem classOne_of_prime_divisors (n : ℕ) (hn : Odd n)
    (connected : ∀ q : ℕ, q.Prime → Odd q → q ∣ n → Path 1 (classOne q)) :
    Path 1 (classOne n) := by
  induction n using Nat.recOnMul with
  | zero => simp at hn
  | one => exact .refl
  | prime p hp => exact connected p hp hn dvd_rfl
  | mul a b ha hb =>
    obtain ⟨oa,ob⟩ := Nat.odd_mul.mp hn
    exact classOne_product oa ob
      (ha oa (fun q hq oq hqa => connected q hq oq (dvd_mul_of_dvd_left hqa b)))
      (hb ob (fun q hq oq hqb => connected q hq oq (dvd_mul_of_dvd_right hqb a)))

private theorem classOne_mod_four {p : ℕ} (hp : Odd p) : classOne p % 4 = 1 := by
  obtain ⟨k,hk⟩ := hp
  by_cases h : p % 4 = 1
  · simpa only [classOne, if_pos h] using h
  · have hr : p % 4 = 3 := by omega
    simp [classOne, Nat.mul_mod 3 p, hr]

/-- One smooth neighbor suffices as soon as all smaller normalized odd primes are connected. -/
theorem connected_of_smooth_neighbor {p : ℕ} (op : Odd p) (hw : SmoothNeighbor p)
    (smaller : ∀ q : ℕ, q < p → q.Prime → Odd q → Path 1 (classOne q)) :
    Path 1 (classOne p) := by
  obtain ⟨m, om, smooth, edge⟩ := hw
  have hmod := classOne_mod_four op
  have oc : Odd (classOne p) := ⟨classOne p / 2, by omega⟩
  have oddPart_eq {x : ℕ} (ox : Odd x) : oddPart x = x := by
    simpa using FibGraph.oddPartSplit 0 ox
  have hm := FibGraph.edgePreserves oc.pos (by rwa [oddPart_eq oc])
    (show 0 < m ∧ IsFibbinary (classOne p*m) from ⟨om.pos, edge⟩)
  rw [oddPart_eq om] at hm
  have reach := classOne_of_prime_divisors m om (fun q hq oq hqm =>
    smaller q (smooth q hq hqm) hq oq)
  have pm : Path 1 m := by simpa only [classOne, if_pos hm] using reach
  exact pm.tail ⟨oc.pos, by simpa only [Nat.mul_comm m] using edge⟩

/-- Smooth neighbors up to B connect every normalized odd prime up to B to 1.
The witness itself may exceed both p and B. -/
theorem connected_of_smooth_neighbors_up_to {B : ℕ}
    (hw : ∀ p : ℕ, p ≤ B → p.Prime → Odd p → SmoothNeighbor p) :
    ∀ p : ℕ, p ≤ B → p.Prime → Odd p → Path 1 (classOne p) := by
  intro p
  induction p using Nat.strong_induction_on with
  | h p ih =>
    intro hB hp op
    exact connected_of_smooth_neighbor op (hw p hB hp op)
      (fun q hlt hq oq => ih q hlt (le_trans hlt.le hB) hq oq)

/-- A finite prefix of witnesses certifies all vertices in the root class whose
prime factors lie in that prefix, without bounding the vertex itself. -/
theorem connected_of_bounded_prime_factors {B n : ℕ}
    (hw : ∀ p : ℕ, p ≤ B → p.Prime → Odd p → SmoothNeighbor p)
    (hc : n % 4 = 1) (hf : ∀ q : ℕ, q.Prime → q ∣ n → q ≤ B) : Path 1 n := by
  have onum : Odd n := ⟨n/2, by omega⟩
  have reach := classOne_of_prime_divisors n onum (fun q hq oq hqd =>
    connected_of_smooth_neighbors_up_to hw q (hf q hq hqd) hq oq)
  simpa only [classOne, if_pos hc] using reach

/-- The bound can be imposed just on the prime divisors of the odd part.
Multiplying a reachable vertex by any power of two costs at most two extra edges. -/
theorem connected_of_bounded_odd_part {B n : ℕ}
    (hw : ∀ p : ℕ, p ≤ B → p.Prime → Odd p → SmoothNeighbor p)
    (hn : 0 < n) (hc : oddPart n % 4 = 1)
    (hf : ∀ q : ℕ, q.Prime → q ∣ oddPart n → q ≤ B) : Path 1 n := by
  obtain ⟨k,v,ov,rfl⟩ := Nat.exists_eq_two_pow_mul_odd hn.ne'
  rw [FibGraph.oddPartSplit k ov] at hc hf
  have reach := connected_of_bounded_prime_factors hw hc hf
  obtain ⟨w,hwpos,edge⟩ := FibGraph.compatibleAbove ov.pos 0
  apply (reach.tail (show Edge v w from ⟨hwpos,edge⟩)).tail
  refine ⟨hn, ?_⟩
  rw [show w*(2^k*v) = 2^k*(v*w) by ring]
  exact (FibGraph.fibShift k _).mpr edge

/-- H1 is equivalent to connectivity for the odd primes admitting no smooth neighbor. -/
theorem h1_iff_connected_without_smooth : OMA.R_oeis_a269361_R1.H1 ↔
    ∀ p : ℕ, p.Prime → Odd p → ¬ SmoothNeighbor p → Path 1 (classOne p) := by
  constructor
  · intro h1 p hp op _
    obtain ⟨hp1,hp3⟩ := h1_iff_prime_connectivity.mp h1
    by_cases hr : p % 4 = 1
    · simpa only [classOne, if_pos hr] using hp1 p hp hr
    · obtain ⟨k,hk⟩ := op
      simpa only [classOne, if_neg hr] using hp3 p hp (by omega)
  · intro fallback
    have allp (p : ℕ) : p.Prime → Odd p → Path 1 (classOne p) := by
      induction p using Nat.strong_induction_on with
      | h p ih =>
        intro hp op
        by_cases hw : SmoothNeighbor p
        · exact connected_of_smooth_neighbor op hw ih
        · exact fallback p hp op hw
    apply h1_iff_prime_connectivity.mpr
    constructor
    · intro p hp hr
      simpa only [classOne, if_pos hr] using allp p hp ⟨p/2, by omega⟩
    · intro p hp hr
      simpa only [classOne, if_neg (show p%4 ≠ 1 by omega)] using allp p hp ⟨p/2, by omega⟩

/-- The universal smooth-neighbor construction suffices for the exact upstream H1. -/
theorem h1_of_smooth_neighbors (hw : ∀ p : ℕ, p.Prime → Odd p → SmoothNeighbor p) :
    OMA.R_oeis_a269361_R1.H1 :=
  h1_iff_connected_without_smooth.mpr (fun p hp op hn => (hn (hw p hp op)).elim)

end A269361Descent
