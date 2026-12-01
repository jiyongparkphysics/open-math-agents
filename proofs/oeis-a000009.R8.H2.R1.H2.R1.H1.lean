import OMAReductions.R_oeis_a000009_R8_H2_R1_H2_R1
import Mathlib.Combinatorics.Enumerative.Pentagonal.PowerSeries
import Mathlib.Combinatorics.Enumerative.Partition.Glaisher
import Mathlib.RingTheory.PowerSeries.Expand
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Data.Int.Interval
import Mathlib.Combinatorics.Enumerative.Partition.Basic
import Mathlib.Combinatorics.Enumerative.Pentagonal.Basic
import Mathlib.Algebra.Ring.NegOnePow
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Positivity

/-!
# Alternating bounds for the number of strict partitions

Euler's pentagonal-number theorem, with the variable replaced by its square,
relates strict partition counts to ordinary partition counts. Pair the terms
at opposite nonzero indices. The magnitudes of these pairs decrease, so every
odd truncation is a lower bound and every even truncation an upper bound.
-/

open Finset PowerSeries PowerSeries.WithPiTopology Filter
open scoped BigOperators Topology PowerSeries.WithPiTopology

namespace PartitionBrackets

/-- The ordinary and distinct-part generating functions are related by the doubled Euler product. -/
theorem gf :
    PowerSeries.mk (fun n => ((Nat.Partition.distincts n).card : ℤ)) =
    PowerSeries.mk (fun n => (Fintype.card (Nat.Partition n) : ℤ)) *
      PowerSeries.expand 2 (by decide) (PowerSeries.pentagonalSeries ℤ) := by
  classical
  let G (i : ℕ) : ℤ⟦X⟧ := ∑' j : ℕ, X^((i+1)*j)
  let E := PowerSeries.expand 2 (by decide) (R := ℤ)
  have hP : HasProd G (PowerSeries.mk (fun n => (Fintype.card (Nat.Partition n) : ℤ))) := by
    simpa [G, Nat.Partition.restricted] using
      Nat.Partition.hasProd_powerSeriesMk_card_restricted ℤ (fun _ => True)
  have hQ : HasProd (fun i : ℕ => (1 : ℤ⟦X⟧) + X^(i+1))
      (PowerSeries.mk (fun n => ((Nat.Partition.distincts n).card : ℤ))) := by
    simpa [Finset.sum_range_succ, Nat.Partition.countRestricted_two] using
      Nat.Partition.hasProd_powerSeriesMk_card_countRestricted ℤ (m:=2) (by decide)
  have hE : HasProd (fun i : ℕ => E (1 - X^(i+1))) (E (pentagonalSeries ℤ)) := by
    rw [HasProd, tendsto_iff_coeff_tendsto]
    intro n
    apply tendsto_nhds_of_eventually_eq
    filter_upwards [PowerSeries.coeff_prod_one_sub_X_pow_eventually_eq ℤ (n/2)] with s hs
    change (∏ i ∈ s, E (1-X^(i+1))).coeff n = (E _).coeff n
    rw [← map_prod]
    simp only [E, PowerSeries.coeff_expand, hs]
  have hpq := hP.mul hE
  have hterm (i : ℕ) : G i * E (1-X^(i+1)) = 1+X^(i+1) := by
    let x : ℤ⟦X⟧ := X^(i+1)
    have hx : G i * (1-x) = 1 := by
      simpa [G, x, pow_mul] using
        (PowerSeries.WithPiTopology.tsum_pow_mul_one_sub_of_constantCoeff_eq_zero (f:=x) (by simp [x]))
    have he : E (1-X^(i+1)) = (1-x)*(1+x) := by
      simp only [E, map_sub, map_one, map_pow, PowerSeries.expand_X]
      rw [← pow_mul, mul_comm 2 (i+1), pow_mul]
      dsimp [x]
      ring
    rw [he, ← mul_assoc, hx, one_mul]
  simpa only [hterm] using hQ.unique (by simpa only [hterm] using hpq)

end PartitionBrackets

open Finset PowerSeries

namespace PartitionBrackets

private theorem exponent_mem {n : ℕ} {j : ℤ} (h : 2 * pentagonal j ≤ n) :
    j ∈ Icc (-(n.sqrt : ℤ)) (n.sqrt : ℤ) := by
  have hz : j*j ≤ 2*(pentagonal j : ℤ) := by
    rw [two_mul_natCast_pentagonal]
    by_cases hj : j ≤ 0
    · nlinarith [sq_nonneg j]
    · have h1 : 1 ≤ j := by omega
      nlinarith [mul_nonneg (show 0 ≤ j by omega) (show 0 ≤ j-1 by omega)]
  have hh : j.natAbs * j.natAbs ≤ n := by
    have hz' : (j.natAbs : ℤ) * j.natAbs ≤ (n : ℤ) := by
      rw [← Int.natCast_mul, Int.natAbs_mul_self]
      exact hz.trans (by exact_mod_cast h)
    exact_mod_cast hz'
  have hh' : j.natAbs ≤ n.sqrt := Nat.le_sqrt.mpr hh
  have ha : (j.natAbs : ℤ) ≤ (n.sqrt : ℤ) := by exact_mod_cast hh'
  rw [Int.natCast_natAbs] at ha
  exact Finset.mem_Icc.mpr (abs_le.mp ha)

private theorem doubled_coeff (n a : ℕ) (ha : a ≤ n) :
    (expand 2 (by decide) (pentagonalSeries ℤ)).coeff a =
      ∑ j ∈ Icc (-(n.sqrt : ℤ)) (n.sqrt : ℤ),
        if 2 * pentagonal j = a then (j.negOnePow : ℤ) else 0 := by
  classical
  by_cases hx : ∃ j : ℤ, 2 * pentagonal j = a
  · obtain ⟨j, rfl⟩ := hx
    rw [coeff_expand_mul, coeff_pentagonalSeries_pentagonal]
    symm
    rw [Finset.sum_eq_single j]
    · rw [if_pos rfl]
      first | rfl | simpa only [Int.cast_id] using (Int.coe_negOnePow ℤ j)
    · intro i _ hne
      rw [if_neg]
      intro hi
      exact hne (pentagonal_injective (by omega))
    · intro hnot
      exact (hnot (exponent_mem ha)).elim
  · have hz : (expand 2 (by decide) (pentagonalSeries ℤ)).coeff a = 0 := by
      by_cases hd : 2 ∣ a
      · obtain ⟨b, rfl⟩ := hd
        rw [coeff_expand_mul]
        apply coeff_pentagonalSeries_eq_zero
        rintro ⟨j,rfl⟩
        exact hx ⟨j,rfl⟩
      · exact coeff_expand_of_not_dvd _ _ _ hd
    rw [hz]
    symm
    exact Finset.sum_eq_zero (fun j _ => if_neg (fun h => hx ⟨j,h⟩))

/-- Extract a full symmetric Euler sum once all exponents up to n are present. -/
theorem coefficient {P Q : ℕ → ℤ}
    (gf : PowerSeries.mk Q = PowerSeries.mk P * expand 2 (by decide) (pentagonalSeries ℤ))
    (n : ℕ) : Q n = ∑ j ∈ Icc (-(n.sqrt : ℤ)) (n.sqrt : ℤ),
      if 2 * pentagonal j ≤ n then j.negOnePow * P (n-2*pentagonal j) else 0 := by
  classical
  have hg := congrArg (PowerSeries.coeff n) (gf.trans (mul_comm _ _))
  rw [coeff_mk, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at hg
  calc
    Q n = ∑ a ∈ range (n+1),
        (expand 2 (by decide) (pentagonalSeries ℤ)).coeff a * P (n-a) := by
      simpa only [coeff_mk] using hg
    _ = ∑ a ∈ range (n+1), ∑ j ∈ Icc (-(n.sqrt : ℤ)) (n.sqrt : ℤ),
          if 2*pentagonal j = a then j.negOnePow * P (n-a) else 0 := by
      apply sum_congr rfl
      intro a ha
      rw [doubled_coeff n a (by simpa using ha), Finset.sum_mul]
      simp_rw [ite_mul, zero_mul]
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro j _
      simp [Finset.sum_ite_eq]

end PartitionBrackets

namespace PartitionBrackets

/-- Adjoining a part of size one injects partitions of n into partitions of n+1. -/
theorem partition_count_mono : Monotone (fun n : ℕ => Fintype.card (Nat.Partition n)) := by
  apply monotone_nat_of_le_succ
  intro n
  let extend (p : Nat.Partition n) : Nat.Partition (n + 1) :=
    { parts := 1 ::ₘ p.parts
      parts_pos := by
        intro i hi
        rcases Multiset.mem_cons.mp hi with e | h
        · simp [e]
        · exact p.parts_pos h
      parts_sum := by simp [p.parts_sum, Nat.add_comm] }
  apply Fintype.card_le_of_injective extend
  intro p q h
  apply Nat.Partition.ext
  have he := congrArg Nat.Partition.parts h
  simpa [extend] using he

end PartitionBrackets

open Finset

namespace PartPentTrunc

private theorem bracket (S a : ℕ → ℤ) (ha : Antitone a) (hn : ∀ t, 0 ≤ a t)
    (he : ∀ t, S (2*t+1) = S (2*t) - a (2*t+1))
    (ho : ∀ t, S (2*t+2) = S (2*t+1) + a (2*t+2)) (r m : ℕ) :
    S (min (2*r+1) m) ≤ S m ∧ S m ≤ S (min (2*r) m) := by
  have hEven : Antitone (fun t => S (2*t)) := by
    apply antitone_nat_of_succ_le
    intro t
    have hd := ha (show 2*t+1 ≤ 2*t+2 by omega)
    rw [show 2*(t+1) = 2*t+2 by omega]
    linarith [he t, ho t]
  have hOdd : Monotone (fun t => S (2*t+1)) := by
    apply monotone_nat_of_le_succ
    intro t
    have hd := ha (show 2*t+2 ≤ 2*(t+1)+1 by omega)
    have eq := he (t+1)
    rw [show 2*(t+1) = 2*t+2 by omega] at eq hd ⊢
    linarith [ho t]
  have hpair (t : ℕ) : S (2*t+1) ≤ S (2*t) := by
    linarith [he t, hn (2*t+1)]
  by_cases hm : m ≤ 2*r
  · simp [Nat.min_eq_right hm, Nat.min_eq_right (show m ≤ 2*r+1 by omega)]
  · rw [Nat.min_eq_left (by omega : 2*r+1 ≤ m), Nat.min_eq_left (by omega : 2*r ≤ m)]
    let t := m / 2
    have ht : r ≤ t := by dsimp [t]; omega
    have heq : m = 2*t ∨ m = 2*t+1 := by dsimp [t]; omega
    rcases heq with h | h
    · rw [h]; exact ⟨(hOdd ht).trans (hpair t), hEven ht⟩
    · rw [h]; exact ⟨hOdd ht, (hpair t).trans (hEven ht)⟩

private theorem expand_shell (f : ℤ → ℤ) (M : ℕ) :
    ∑ j ∈ Icc (-((M+1 : ℕ) : ℤ)) ((M+1 : ℕ) : ℤ), f j =
      (∑ j ∈ Icc (-(M : ℤ)) (M : ℤ), f j) + f (-((M+1 : ℕ) : ℤ)) + f ((M+1 : ℕ) : ℤ) := by
  have hset : Icc (-((M+1 : ℕ) : ℤ)) ((M+1 : ℕ) : ℤ) =
      insert (-((M+1 : ℕ) : ℤ)) (insert ((M+1 : ℕ) : ℤ) (Icc (-(M:ℤ)) (M:ℤ))) := by
    ext j
    simp only [mem_Icc,mem_insert,Nat.cast_add,Nat.cast_one]
    omega
  rw [hset, sum_insert, sum_insert]
  · omega
  · simp
  · simp only [mem_insert, mem_Icc, Nat.cast_add, Nat.cast_one]; omega

/-- For any nondecreasing sequence the finite pentagonal sum is bracketed by
its adjacent lower odd and upper even truncations. -/
theorem bounded (p : ℕ → ℕ) (hp : Monotone p) (n r m : ℕ) :
    let S (M : ℕ) : ℤ := ∑ j ∈ Finset.Icc (-(M : ℤ)) (M : ℤ),
      if 2 * pentagonal j ≤ n then
        (j.negOnePow : ℤ) * (p (n - 2 * pentagonal j) : ℤ) else 0
    S (min (2*r+1) m) ≤ S m ∧ S m ≤ S (min (2*r) m) := by
  let v (d : ℕ) : ℤ := if d ≤ n then (p (n-d) : ℤ) else 0
  have hv : Antitone v := by
    intro d e hde
    dsimp [v]
    by_cases he : e ≤ n
    · rw [if_pos he, if_pos (hde.trans he)]
      exact_mod_cast hp (show n-e ≤ n-d by omega)
    · rw [if_neg he]
      split <;> positivity
  have hpos (d : ℕ) : 0 ≤ v d := by dsimp [v]; split <;> positivity
  let f (j : ℤ) : ℤ := (j.negOnePow : ℤ) * v (2*pentagonal j)
  let s (M : ℕ) : ℤ := ∑ j ∈ Icc (-(M:ℤ)) (M:ℤ), f j
  let a (M : ℕ) : ℤ := v (2*pentagonal (M:ℤ)) + v (2*pentagonal (-(M:ℤ)))
  have ha : Antitone a := by
    intro i j hij
    have h : (i:ℤ) ≤ j := by exact_mod_cast hij
    exact add_le_add (hv (Nat.mul_le_mul_left 2 (pentagonal_strictMonoOn.monotoneOn
      (by simp) (by simp) h))) (hv (Nat.mul_le_mul_left 2
        (pentagonal_strictAntiOn.antitoneOn (by simp) (by simp) (neg_le_neg h))))
  have hrec (M : ℕ) : s (M+1) = s M + (((M+1 : ℕ):ℤ).negOnePow : ℤ) * a (M+1) := by
    dsimp only [s]
    rw [expand_shell]
    dsimp only [f,a]
    rw [Int.negOnePow_neg,mul_add]
    omega
  have he (t : ℕ) : s (2*t+1) = s (2*t) - a (2*t+1) := by
    simpa [sub_eq_add_neg] using hrec (2*t)
  have ho (t : ℕ) : s (2*t+2) = s (2*t+1) + a (2*t+2) := by
    simpa [show 2*t+1+1=2*(t+1) by omega] using hrec (2*t+1)
  have H := bracket s a ha (fun t => add_nonneg (hpos _) (hpos _)) he ho r m
  simpa only [s, f, v, mul_ite, mul_zero] using H

end PartPentTrunc

open OMA.S_oeis_a000009

theorem OMA.solution : OMA.R_oeis_a000009_R8_H2_R1_H2_R1.H1 := by
  intro n r
  let S (M : ℕ) : ℤ := ∑ j ∈ Finset.Icc (-(M : ℤ)) (M : ℤ),
    if 2 * pentagonal j ≤ n then
      j.negOnePow * (partitionCount (n - 2 * pentagonal j) : ℤ) else 0
  have exact_count : (strictPartitionCount n : ℤ) = S n.sqrt :=
    PartitionBrackets.coefficient (P := fun i => (partitionCount i : ℤ))
      (Q := fun i => (strictPartitionCount i : ℤ)) PartitionBrackets.gf n
  change S (min (2*r+1) n.sqrt) ≤ (strictPartitionCount n : ℤ) ∧
    (strictPartitionCount n : ℤ) ≤ S (min (2*r) n.sqrt)
  rw [exact_count]
  exact PartPentTrunc.bounded partitionCount PartitionBrackets.partition_count_mono n r n.sqrt
