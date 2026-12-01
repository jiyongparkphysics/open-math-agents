import OMAReductions.R_oeis_a275169_R1

/-! Binary shifts encode all admissible sums. The complement in the first
375566 bits certifies the entire list of exceptions at once. -/

namespace A275169

private def orPrefix (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => orPrefix f k ||| f k

private theorem orPrefix_spec (f : Nat → Nat) (k i : Nat) :
    (orPrefix f k).testBit i = true ↔ ∃ j < k, (f j).testBit i = true := by
  induction k with
  | zero => simp [orPrefix]
  | succ k ih =>
    rw [orPrefix, Nat.testBit_or, Bool.or_eq_true, ih]
    constructor
    · rintro (⟨j, hj, h⟩ | h)
      · exact ⟨j, by omega, h⟩
      · exact ⟨k, by omega, h⟩
    · rintro ⟨j, hj, h⟩
      by_cases e : j = k
      · exact Or.inr (e ▸ h)
      · exact Or.inl ⟨j, by omega, h⟩

private def squareBits : Nat := orPrefix (fun z => 1 <<< (z ^ 2)) 613

private def twoSquareBits : Nat := orPrefix (fun y => squareBits <<< (2 * y ^ 2)) 434

def bits : Nat := orPrefix (fun x => twoSquareBits <<< (x ^ 3)) 73

private theorem shift_spec (s k n : Nat) :
    (s <<< k).testBit n = true ↔ k ≤ n ∧ s.testBit (n - k) = true := by
  simp [Nat.testBit_shiftLeft]

private theorem squareBits_spec (n : Nat) :
    squareBits.testBit n = true ↔ ∃ z < 613, n = z ^ 2 := by
  simp only [squareBits, orPrefix_spec, shift_spec, Nat.testBit_one_eq_true_iff_self_eq_zero]
  constructor
  · rintro ⟨z, hz, h₁, h₂⟩
    exact ⟨z, hz, by omega⟩
  · rintro ⟨z, hz, rfl⟩
    exact ⟨z, hz, by omega, by omega⟩

private theorem twoSquareBits_spec (n : Nat) :
    twoSquareBits.testBit n = true ↔ ∃ y < 434, ∃ z < 613, n = 2 * y ^ 2 + z ^ 2 := by
  simp only [twoSquareBits, orPrefix_spec, shift_spec, squareBits_spec]
  constructor
  · rintro ⟨y, hy, h₁, z, hz, h₂⟩
    exact ⟨y, hy, z, hz, by omega⟩
  · rintro ⟨y, hy, z, hz, rfl⟩
    exact ⟨y, hy, by omega, z, hz, by omega⟩

theorem bits_spec (n : Nat) (hn : n ≤ 375565) :
    bits.testBit n = true ↔ ∃ x y z : Nat, n = x ^ 3 + 2 * y ^ 2 + z ^ 2 := by
  simp only [bits, orPrefix_spec, shift_spec, twoSquareBits_spec]
  constructor
  · rintro ⟨x, hx, h₁, y, hy, z, hz, h₂⟩
    exact ⟨x, y, z, by omega⟩
  · rintro ⟨x, y, z, h⟩
    have hx : x < 73 := by
      apply Nat.lt_of_not_ge
      intro hle
      have hpow := Nat.pow_le_pow_left hle 3
      change 389017 ≤ x ^ 3 at hpow
      omega
    have hy : y < 434 := by
      apply Nat.lt_of_not_ge
      intro hle
      have hpow := Nat.pow_le_pow_left hle 2
      change 188356 ≤ y ^ 2 at hpow
      omega
    have hz : z < 613 := by
      apply Nat.lt_of_not_ge
      intro hle
      have hpow := Nat.pow_le_pow_left hle 2
      change 375769 ≤ z ^ 2 at hpow
      omega
    exact ⟨x, hx, by omega, y, hy, z, hz, by omega⟩

end A275169

namespace A275169

private def exceptions : List Nat :=
  [15, 21, 47, 53, 79, 85, 92, 111, 117, 120, 181, 183,
    245, 309, 311, 335, 372, 373, 398, 405, 421, 437, 447, 501,
    565, 573, 629, 636, 645, 655, 693, 757, 791, 807, 820, 821,
    853, 869, 885, 888, 949, 967, 1013, 1045, 1077, 1141, 1205, 1223,
    1269, 1271, 1303, 1461, 1555, 1591, 1613, 1653, 2087, 2101, 2255, 2421,
    2612, 2631, 2661, 2887, 2959, 3023, 3125, 3303, 3445, 3535, 3557, 3661,
    3821, 3836, 3893, 4047, 4207, 4311, 4405, 4495, 4668, 4887, 5053, 5357,
    5524, 6159, 6245, 6287, 6439, 6605, 6703, 6735, 7119, 7141, 7439, 7591,
    7853, 7951, 8021, 8191, 8231, 8399, 8583, 8709, 8933, 9191, 9365, 9829,
    9933, 10074, 10277, 10479, 11549, 11621, 12468, 12517, 13413, 13621, 14799, 15205,
    15527, 15959, 16101, 16549, 16679, 17919, 18047, 18381, 18453, 18789, 19237, 19655,
    20775, 21477, 22023, 22373, 24375, 27357, 27749, 28415, 31461, 33573, 33791, 35125,
    35498, 37199, 48413, 48693, 52157, 53591, 60341, 61599, 67367, 70421, 71573, 72031,
    79911, 85877, 87781, 90663, 94053, 105223, 118399, 125607, 154909, 169485, 174693, 183877,
    201319, 202805, 243879, 248359, 345311, 375565]

private def pack : List Nat → Nat
  | [] => 0
  | j :: js => 2 ^ j ||| pack js

private theorem pack_spec (xs : List Nat) (n : Nat) :
    (pack xs).testBit n = true ↔ n ∈ xs := by
  induction xs with
  | nil => simp [pack]
  | cons j js ih =>
    rw [pack, Nat.testBit_or, Bool.or_eq_true, Nat.testBit_two_pow, decide_eq_true_eq,
      ih, List.mem_cons, eq_comm (a := j) (b := n)]

private theorem exceptionBits :
    pack exceptions = (bits % 2 ^ 375566) ^^^ (2 ^ 375566 - 1) := by
  decide +kernel

private theorem exception_iff (n : Nat) (hn : n ≤ 375565) :
    n ∈ exceptions ↔ bits.testBit n = false := by
  rw [← pack_spec, exceptionBits, Nat.testBit_xor, Nat.testBit_mod_two_pow,
    Nat.testBit_two_pow_sub_one]
  have hlt : n < 375566 := by omega
  cases h : bits.testBit n <;> simp [hlt]

private theorem in_bounds :
    ∀ n ∈ exceptions, 0 < n ∧ n ≤ 375565 := by
  have h : exceptions.all (fun n => decide (0 < n ∧ n ≤ 375565)) = true := by decide +kernel
  simpa using h

theorem sparse_count :
    Set.ncard {n : Nat | 0 < n ∧ n ≤ 375565 ∧
      ¬ ∃ x y z : Nat, n = x ^ 3 + 2 * y ^ 2 + z ^ 2} = 174 := by
  have hs : {n : Nat | 0 < n ∧ n ≤ 375565 ∧
      ¬ ∃ x y z : Nat, n = x ^ 3 + 2 * y ^ 2 + z ^ 2} =
      (exceptions.toFinset : Set Nat) := by
    ext n
    simp only [Set.mem_ofPred_eq, Finset.mem_coe, List.mem_toFinset]
    constructor
    · rintro ⟨hpos, hn, h⟩
      apply (exception_iff n hn).mpr
      simpa [← bits_spec n hn] using h
    · intro h
      obtain ⟨hpos, hn⟩ := in_bounds n h
      refine ⟨hpos, hn, ?_⟩
      simpa [← bits_spec n hn] using (exception_iff n hn).mp h
  rw [hs, Set.ncard_coe_finset]
  decide +kernel

theorem sparse_last : ¬ ∃ x y z : Nat, 375565 = x ^ 3 + 2 * y ^ 2 + z ^ 2 := by
  have h : bits.testBit 375565 = false := by decide +kernel
  simpa [← bits_spec 375565 (by decide)] using h

end A275169

theorem OMA.solution : OMA.R_oeis_a275169_R1.H1 :=
  ⟨A275169.sparse_count, A275169.sparse_last⟩
