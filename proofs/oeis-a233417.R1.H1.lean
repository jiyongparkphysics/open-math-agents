import OMAReductions.R_oeis_a233417_R1

/-!
# Prime witnesses for the strict-partition counts through 100

A partition into distinct parts corresponds to its set of parts. Its count
at each size is a digit of the product of the 100 binomials in a base larger
than the total number of subsets. Trial division checks the two indexed
witnesses against these counts; the squared bounds certify that all possible
least prime factors have been tested.
-/

namespace A233417Count
open Finset

theorem card_distinct_eq_filter (n N : ℕ) (hn : n ≤ N) :
    (Nat.Partition.distincts n).card =
    ((Finset.Icc 1 N).powerset.filter (fun s => (∑ i ∈ s, i) = n)).card := by
  classical
  let f (p : Nat.Partition n) (h : p ∈ Nat.Partition.distincts n) : Finset ℕ :=
    ⟨p.parts, (Finset.mem_filter.mp h).2⟩
  let g (s : Finset ℕ)
      (h : s ∈ (Finset.Icc 1 N).powerset.filter (fun t => (∑ i ∈ t, i) = n)) :
      Nat.Partition n :=
    { parts := s.val
      parts_pos := fun hi => (Finset.mem_Icc.mp (Finset.mem_powerset.mp (Finset.mem_filter.mp h).1 hi)).1
      parts_sum := (Finset.sum_val s).trans (Finset.mem_filter.mp h).2 }
  refine Finset.card_bij' f g ?_ ?_ ?_ ?_
  · intro p hp
    apply Finset.mem_filter.mpr
    constructor
    · apply Finset.mem_powerset.mpr
      intro i hi
      exact Finset.mem_Icc.mpr ⟨p.parts_pos hi, (Nat.Partition.le_of_mem_parts hi).trans hn⟩
    · exact (Finset.sum_val (f p hp)).symm.trans p.parts_sum
  · intro s hs
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, s.nodup⟩
  · intro p hp
    apply Nat.Partition.ext
    rfl
  · intro s hs
    apply Finset.val_inj.mp
    rfl

end A233417Count

namespace A233417Packed
open Finset
-- Adapted from the digit-extraction proof in the A374140 order-nine certificate.
-- Source: https://gist.github.com/jiyongparkphysics/3137b4682f9302479dff3668142e6624
theorem extract_subset_digit {α : Type*} (s : Finset α) (C E : α → ℕ) (b k : ℕ)
    (hb : 0 < b) (ht : ∑ i ∈ s, C i < b) :
    (∑ i ∈ s, C i * b ^ E i) / b ^ k % b = ∑ i ∈ s, if E i = k then C i else 0 := by
  classical
  let L := ∑ i ∈ s, if E i < k then C i * b ^ E i else 0
  let M := ∑ i ∈ s, if E i = k then C i else 0
  let H := ∑ i ∈ s, if k < E i then C i * b ^ (E i-(k+1)) else 0
  have hsum : (∑ i ∈ s, C i * b ^ E i) = L + (M + H*b) * b^k := by
    dsimp only [L,M,H]
    rw [Nat.add_mul, Finset.sum_mul, Finset.sum_mul, Finset.sum_mul]
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rcases lt_trichotomy (E i) k with hl|he|hh
    · simp [hl, ne_of_lt hl, not_lt_of_ge hl.le]
    · simp [he]
    · have hl := not_lt_of_ge hh.le
      have hne := ne_of_gt hh
      simp only [hl, hne, hh, if_false, if_true, zero_mul, zero_add]
      have hx : E i = E i - (k+1) + (k+1) := by omega
      conv_lhs => rw [hx, pow_add, pow_succ]
      ring
  have hm : M < b := lt_of_le_of_lt (show M ≤ ∑ i ∈ s, C i by
    apply Finset.sum_le_sum
    intro i _
    split <;> omega) ht
  have hlow : L < b^k := by
    by_cases hk : k=0
    · simp [L,hk]
    obtain ⟨d,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
    have hbound : L ≤ (∑ i ∈ s, C i) * b^d := by
      rw [Finset.sum_mul]
      apply Finset.sum_le_sum
      intro i _
      split
      · apply Nat.mul_le_mul_left
        apply Nat.pow_le_pow_right hb
        omega
      · omega
    calc
      L ≤ _ := hbound
      _ < b * b^d := Nat.mul_lt_mul_of_pos_right ht (pow_pos hb d)
      _ = _ := by rw [pow_succ]; ring
  rw [hsum, Nat.add_mul_div_right _ _ (pow_pos hb k), Nat.div_eq_of_lt hlow,
      Nat.zero_add, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hm]

def packedBase : ℕ := 2 ^ 101

def packedValue : ℕ := ∏ j ∈ Finset.Icc 1 100, (1 + packedBase ^ j)

def encodedDigit (n : ℕ) : ℕ := packedValue / packedBase ^ n % packedBase

theorem packed_count (n : ℕ) :
    encodedDigit n = ((Finset.Icc 1 100).powerset.filter (fun s => (∑ j ∈ s, j) = n)).card := by
  let s : Finset ℕ := Finset.Icc 1 100
  have hb : 0 < packedBase := by decide
  have ht : ∑ _t ∈ s.powerset, (1:ℕ) < packedBase := by
    simp only [Finset.sum_const, Nat.nsmul_eq_mul, mul_one, Finset.card_powerset]
    change 2 ^ (Finset.Icc 1 100).card < 2 ^ 101
    rw [Nat.card_Icc]
    decide
  have hprod :
      packedValue = ∑ t ∈ s.powerset, (1 : ℕ) * packedBase ^ (∑ j ∈ t, j) := by
    unfold packedValue
    change ∏ j ∈ s, (1 + packedBase ^ j) = _
    rw [Finset.prod_one_add]
    apply Finset.sum_congr rfl
    intro t _
    rw [one_mul]
    exact Finset.prod_pow_eq_pow_sum t id packedBase
  unfold encodedDigit
  rw [hprod, extract_subset_digit s.powerset (fun _ => 1) (fun t => ∑ j ∈ t, j)
    packedBase n hb ht]
  exact Finset.sum_boole _ _

end A233417Packed

namespace A233417Witness

def qTable : List ℕ := [1, 1, 1, 2, 2, 3, 4, 5, 6, 8, 10, 12, 15, 18,
  22, 27, 32, 38, 46, 54, 64, 76, 89, 104, 122, 142, 165, 192,
  222, 256, 296, 340, 390, 448, 512, 585, 668, 760, 864, 982, 1113, 1260,
  1426, 1610, 1816, 2048, 2304, 2590, 2910, 3264, 3658, 4097, 4582, 5120, 5718, 6378,
  7108, 7917, 8808, 9792, 10880, 12076, 13394, 14848, 16444, 18200, 20132, 22250, 24576, 27130,
  29927, 32992, 36352, 40026, 44046, 48446, 53250, 58499, 64234, 70488, 77312, 84756, 92864, 101698,
  111322, 121792, 133184, 145578, 159046, 173682, 189586, 206848, 225585, 245920, 267968, 291874, 317788, 345856,
  376256, 409174, 444793]

private def plusIndices : List ℕ := [0, 0, 1, 1, 2, 1, 2, 1, 2, 1, 2, 1, 2, 2,
  1, 2, 2, 4, 6, 1, 2, 5, 3, 4, 5, 3, 4, 13,
  1, 2, 2, 2, 5, 3, 1, 2, 5, 5, 1, 2, 1, 2,
  5, 1, 2, 4, 3, 4, 1, 2, 10, 1, 2, 1, 2, 7,
  1, 2, 2, 4, 7, 7, 6, 14, 8, 7, 5, 7, 12, 5,
  3, 4, 1, 2, 2, 13, 8, 3, 4, 4, 1, 2, 3, 4,
  16, 1, 2, 14, 7, 3, 1, 2, 26, 7, 5, 8, 8, 1,
  2, 10, 23]

private def minusIndices : List ℕ := [0, 0, 0, 0, 0, 0, 1, 2, 2, 1, 2, 2, 1, 2,
  1, 2, 4, 1, 2, 2, 1, 2, 3, 4, 1, 2, 5, 9,
  1, 2, 3, 4, 4, 1, 2, 5, 5, 11, 6, 1, 2, 5,
  1, 2, 1, 2, 4, 3, 4, 1, 2, 4, 17, 7, 1, 2,
  2, 7, 5, 1, 2, 2, 3, 4, 3, 4, 1, 2, 4, 5,
  8, 7, 5, 5, 3, 4, 3, 4, 5, 5, 1, 2, 4, 1,
  2, 7, 8, 1, 2, 2, 7, 7, 9, 12, 8, 23, 7, 8,
  7, 8, 5]

private def plusBounds : List ℕ := [0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 2, 2, 2,
  3, 3, 3, 5, 6, 5, 5, 8, 9, 9, 11, 12, 12, 18,
  12, 12, 13, 15, 23, 23, 20, 20, 30, 33, 26, 26, 30, 30,
  46, 36, 36, 49, 55, 55, 49, 49, 104, 59, 59, 66, 66, 119,
  78, 78, 83, 111, 159, 168, 167, 266, 205, 208, 189, 232, 325, 221,
  209, 209, 180, 180, 189, 490, 383, 295, 295, 310, 264, 264, 374, 374,
  885, 332, 332, 937, 649, 515, 415, 415, 1821, 815, 720, 933, 975, 562,
  562, 1316, 2465]

private def minusBounds : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 2, 2,
  3, 3, 4, 4, 4, 5, 6, 6, 9, 9, 9, 9, 14, 18,
  12, 12, 18, 18, 20, 18, 18, 28, 30, 43, 38, 28, 28, 43,
  34, 34, 39, 39, 52, 59, 59, 52, 52, 70, 148, 106, 70, 70,
  74, 134, 122, 92, 92, 97, 138, 138, 154, 154, 133, 133, 180, 221,
  282, 285, 257, 270, 255, 255, 281, 281, 345, 362, 264, 264, 357, 303,
  303, 565, 619, 363, 363, 380, 712, 745, 900, 1126, 892, 1943, 930, 1019,
  1015, 1113, 934]

-- Test possible divisors from 2 up to k+1, inclusively.
private def trial (p : ℕ) : ℕ → Bool
  | 0 => true
  | k + 1 => (p % (k + 2) != 0) && trial p k

private theorem trial_sound (p k : ℕ) (h : trial p k = true) :
    ∀ i, i < k → p % (i + 2) ≠ 0 := by
  induction k with
  | zero => intro i hi; omega
  | succ k ih =>
    have hh := Bool.and_eq_true_iff.mp h
    intro i hi
    by_cases he : i = k
    · subst i
      simpa using hh.1
    · exact ih hh.2 i (by omega)

private def checkPrime (p b : ℕ) : Bool :=
  decide (2 ≤ p ∧ p < (b + 2) * (b + 2)) && trial p b

private theorem checkPrime_sound (p b : ℕ) (h : checkPrime p b = true) : p.Prime := by
  obtain ⟨h2, ht⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨hp, hb⟩ := of_decide_eq_true h2
  have hs := Nat.sqrt_lt.mpr hb
  refine Nat.prime_def_le_sqrt.mpr ⟨hp, ?_⟩
  intro m hm hl hd
  have he : m - 2 + 2 = m := by omega
  have hn := trial_sound p _ ht (m - 2) (by omega)
  rw [he] at hn
  exact hn (Nat.mod_eq_zero_of_dvd hd)

private def checkAt (n : ℕ) : Bool :=
  let k := plusIndices.getD n 0
  let j := minusIndices.getD n 0
  (decide (0 < k ∧ k ≤ n / 2) && checkPrime (qTable.getD k 0 * qTable.getD (n-k) 0 + 1) (plusBounds.getD n 0)) &&
  (decide (n ≤ 5) ||
    (decide (0 < j ∧ j < n) && checkPrime (qTable.getD j 0 * qTable.getD (n-j) 0 - 1) (minusBounds.getD n 0)))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private theorem certificate : (List.range 99).all (fun i => checkAt (i+2)) = true := by decide

theorem witnesses_of_table (q : ℕ → ℕ) (hq : ∀ s, s ≤ 100 → q s = qTable.getD s 0)
    (n : ℕ) (hn : 1 < n) (hN : n ≤ 100) :
    (∃ k : ℕ, 0 < k ∧ k ≤ n / 2 ∧ (q k * q (n-k) + 1).Prime) ∧
    (5 < n → ∃ k : ℕ, 0 < k ∧ k < n ∧ (q k * q (n-k) - 1).Prime) := by
  have mem : n - 2 ∈ List.range 99 := List.mem_range.mpr (by omega)
  have checked := List.all_eq_true.mp certificate (n-2) mem
  have en : n - 2 + 2 = n := by omega
  change checkAt (n - 2 + 2) = true at checked
  rw [en] at checked
  obtain ⟨pos, neg⟩ := Bool.and_eq_true_iff.mp checked
  obtain ⟨bp, hp⟩ := Bool.and_eq_true_iff.mp pos
  obtain ⟨hk1,hk2⟩ := of_decide_eq_true bp
  refine ⟨⟨_,hk1,hk2,?_⟩, ?_⟩
  · rw [hq _ (by omega), hq _ (by omega)]
    exact checkPrime_sound _ _ hp
  · intro hn5
    rcases Bool.or_eq_true_iff.mp neg with small | large
    · have hs := of_decide_eq_true small
      omega
    · obtain ⟨bm, hm⟩ := Bool.and_eq_true_iff.mp large
      obtain ⟨hj1,hj2⟩ := of_decide_eq_true bm
      refine ⟨_,hj1,hj2,?_⟩
      rw [hq _ (by omega), hq _ (by omega)]
      exact checkPrime_sound _ _ hm

end A233417Witness

namespace A233417Packed

set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
theorem certifiedDigits :
    ∀ j : Fin 101, encodedDigit j = A233417Witness.qTable.getD j 0 := by decide

theorem digit_eq_table (n : ℕ) (hn : n ≤ 100) :
    encodedDigit n = A233417Witness.qTable.getD n 0 :=
  certifiedDigits ⟨n, by omega⟩

end A233417Packed

namespace A233417Witness

theorem card_and_minus_of_table (q : ℕ → ℕ) (hq : ∀ s, s ≤ 100 → q s = qTable.getD s 0)
    (n : ℕ) (hn : 1 < n) (hN : n ≤ 100) :
    0 < ((Finset.Icc 1 (n / 2)).filter (fun k => (q k * q (n-k) + 1).Prime)).card ∧
    (5 < n → ∃ k : ℕ, 0 < k ∧ k < n ∧ (q k * q (n-k) - 1).Prime) := by
  obtain ⟨⟨k, hk, hk', hp⟩, hm⟩ := witnesses_of_table q hq n hn hN
  exact ⟨Finset.card_pos.mpr ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hk, hk'⟩, hp⟩⟩, hm⟩

end A233417Witness

theorem OMA.solution : OMA.R_oeis_a233417_R1.H1 := by
  intro n hn hN
  apply A233417Witness.card_and_minus_of_table OMA.S_oeis_a233417.q _ n hn hN
  intro s hs
  exact (A233417Count.card_distinct_eq_filter s 100 hs).trans
    ((A233417Packed.packed_count s).symm.trans (A233417Packed.digit_eq_table s hs))
