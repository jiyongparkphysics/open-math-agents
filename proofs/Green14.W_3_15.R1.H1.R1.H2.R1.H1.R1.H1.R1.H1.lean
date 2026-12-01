import OMAReductions.R_Green14_W_3_15_R1_H1_R1_H2_R1_H1_R1_H1_R1

/-!
# Blocking the red extension when positions 108, 109 and 131 are red

Positions are numbered from zero. The search adjoins a red cell at position 217.
Its certificate proves that every colouring with these four red cells contains
a red three-term progression or a blue fifteen-term progression.

The lane-parallel propagation checker and its soundness proof are due to
Michael Siebert. The general first-red-cell bridge is due to minimumnz in the sibling
proof of Green14.W_3_15.R1.H1.R1.H2.R1.H3.R1.H2. The certificate here
starts from the four red positions of the present subproblem.
-/

namespace OMA.W315FirstRed

def Goal (N : Nat) (c : Nat → Bool) : Prop :=
  ∃ (b : Bool) (a d : Nat), 0 < d ∧ a + (if b then 2 else 14) * d < N ∧
    ∀ t : Fin 15, t.val ≤ (if b then 2 else 14) → c (a + t.val * d) = b
def Bit (m i : Nat) : Prop := m.testBit i = true
@[simp] lemma bit_or {a b i} : Bit (Nat.lor a b) i ↔ Bit a i ∨ Bit b i := by
  change (a ||| b).testBit i = true ↔ _; simp [Bit]
@[simp] lemma bit_and {a b i} : Bit (Nat.land a b) i ↔ Bit a i ∧ Bit b i := by
  change (a &&& b).testBit i = true ↔ _; simp [Bit]
@[simp] lemma bit_down {a k i} : Bit (Nat.shiftRight a k) i ↔ Bit a (i + k) := by
  change (a >>> k).testBit i = true ↔ _; simp [Bit, Nat.add_comm]
lemma bit_up {a k i} : Bit (Nat.shiftLeft a k) i ↔ k ≤ i ∧ Bit a (i - k) := by
  change (a <<< k).testBit i = true ↔ _
  simp [Bit, Nat.testBit_shiftLeft, decide_eq_true_eq]
lemma shl_eq (a b : Nat) : Nat.shiftLeft a b = a * 2 ^ b := Nat.shiftLeft_eq a b
lemma pow_dbl (n : Nat) : 2 ^ (512 * 2 ^ (n + 1)) = 2 ^ (512 * 2 ^ n) * 2 ^ (512 * 2 ^ n) := by
  rw [Nat.pow_succ, Nat.mul_two, Nat.mul_add, Nat.pow_add]
lemma testBit_lor' (a b i : Nat) : (Nat.lor a b).testBit i = (a.testBit i || b.testBit i) := by
  change (a ||| b).testBit i = _; rw [Nat.testBit_lor]
lemma testBit_land' (a b i : Nat) : (Nat.land a b).testBit i = (a.testBit i && b.testBit i) := by
  change (a &&& b).testBit i = _; rw [Nat.testBit_land]
lemma testBit_xor' (a b i : Nat) : (Nat.xor a b).testBit i = (a.testBit i != b.testBit i) := by
  change (a ^^^ b).testBit i = _; simp [Nat.testBit_xor]
lemma testBit_shl' (a k i : Nat) : (Nat.shiftLeft a k).testBit i = (decide (k ≤ i) && a.testBit (i - k)) := by
  change (a <<< k).testBit i = _; rw [Nat.testBit_shiftLeft]
def low (n : Nat) : Nat := Nat.sub (Nat.shiftLeft 1 n) 1
@[simp] lemma bit_low {n i} : Bit (low n) i ↔ i < n := by
  change ((1 <<< n) - 1).testBit i = true ↔ _
  rw [Nat.shiftLeft_eq, one_mul]
  simp [Nat.testBit_two_pow_sub_one, decide_eq_true_eq]
def joinBits (k a b : Nat) : Nat :=
  Nat.lor (Nat.land a (low k)) (Nat.shiftLeft b k)
lemma join_lo {k a b i} (hi : i < k) : Bit (joinBits k a b) i ↔ Bit a i := by
  change Bit (Nat.lor (Nat.land a (low k)) (Nat.shiftLeft b k)) i ↔ Bit a i
  rw [bit_or, bit_and, bit_low, bit_up]
  have hnot : ¬ k ≤ i := Nat.not_le_of_gt hi
  simp [hi, hnot]
lemma join_hi {k a b i} (hi : k ≤ i) : Bit (joinBits k a b) i ↔ Bit b (i - k) := by
  change Bit (Nat.lor (Nat.land a (low k)) (Nat.shiftLeft b k)) i ↔ Bit b (i - k)
  rw [bit_or, bit_and, bit_low, bit_up]
  have hnot : ¬ i < k := Nat.not_lt_of_ge hi
  simp [hi, hnot]
def tiles : Nat → Nat → Nat
  | 0, m => m
  | n + 1, m =>
    let v := tiles n m
    Nat.lor v (Nat.shiftLeft v (Nat.shiftLeft 512 n))
lemma tiles_shift_eq (n : Nat) : Nat.shiftLeft 512 n = 512 * 2 ^ n := by
  change 512 <<< n = 512 * 2 ^ n
  rw [Nat.shiftLeft_eq]
lemma tiles_bound (n : Nat) {m : Nat} (hm : m < 2 ^ 512) : tiles n m < 2 ^ (512 * 2 ^ n) := by
  induction n with
  | zero => simpa [tiles] using hm
  | succ n ih =>
    rw [tiles, tiles_shift_eq]
    change (tiles n m ||| (tiles n m <<< (512 * 2 ^ n))) < _
    apply Nat.or_lt_two_pow
    · exact lt_of_lt_of_le ih (Nat.pow_le_pow_right (by decide) (by simp [Nat.pow_succ]))
    · rw [Nat.shiftLeft_eq, Nat.pow_succ, show 512 * (2 ^ n * 2) = 512 * 2 ^ n + 512 * 2 ^ n by omega, Nat.pow_add]
      exact Nat.mul_lt_mul_of_pos_right ih (Nat.two_pow_pos _)
lemma tile_bit (n : Nat) {m j x : Nat} (hm : m < 2 ^ 512) (hj : j < 2 ^ n) (hx : x < 512) :
    Bit (tiles n m) (512 * j + x) ↔ Bit m x := by
  induction n generalizing j with
  | zero =>
    have : j = 0 := by simpa using hj
    simp [tiles, this]
  | succ n ih =>
    rw [tiles, tiles_shift_eq]
    rw [bit_or, bit_up]
    by_cases h : j < 2 ^ n
    · have hlt : 512 * j + x < 512 * 2 ^ n := by omega
      simp [Nat.not_le_of_gt hlt, ih h]
    · have hh : j - 2 ^ n < 2 ^ n := by rw [Nat.pow_succ] at hj; omega
      have hle : 512 * 2 ^ n ≤ 512 * j + x := by omega
      have hzero : ¬ Bit (tiles n m) (512 * j + x) := by
        have hbound := lt_of_lt_of_le (tiles_bound n hm) (Nat.pow_le_pow_right (by decide : 0 < 2) hle)
        simp [Bit, Nat.testBit_lt_two_pow hbound]
      simp only [hzero, false_or, hle, true_and]
      rw [show 512 * j + x - 512 * 2 ^ n = 512 * (j - 2 ^ n) + x by omega]
      exact ih hh
def AtBit (j m x : Nat) : Prop := Bit m (512 * j + x)
def Fact (N : Nat) (c : Nat → Bool) (b : Bool) (j m : Nat) : Prop :=
  ∀ x, x < N → AtBit j m x → c x = b
lemma fact_or {N c b j a d} (fa : Fact N c b j a) (fd : Fact N c b j d) :
    Fact N c b j (Nat.lor a d) :=
  fun x hx h => (bit_or.mp h).elim (fa x hx) (fd x hx)
lemma fact_and_left {N c b j a d} (fa : Fact N c b j a) : Fact N c b j (Nat.land a d) :=
  fun x hx h => fa x hx (bit_and.mp h).1
def Masked (N g m : Nat) : Prop :=
  ∀ j x, j < 2 ^ g → N ≤ x → x < 512 → ¬ AtBit j m x
lemma low_lt_512 {N : Nat} (hN : N ≤ 218) : low N < 2 ^ 512 := by
  change (1 <<< N) - 1 < 2 ^ 512
  rw [Nat.shiftLeft_eq, one_mul]
  have h1 : 2 ^ N ≤ 2 ^ 218 := Nat.pow_le_pow_right (by decide) hN
  have h2 : 2 ^ 218 < 2 ^ 512 := Nat.pow_lt_pow_right (by decide) (by decide)
  omega
lemma masked_M (N g : Nat) (hN : N ≤ 218) : Masked N g (tiles g (low N)) := by
  intro j x hj hlo hhi h
  have := bit_low.mp ((tile_bit g (low_lt_512 hN) hj hhi).mp h)
  omega
lemma masked_and_M {N g m : Nat} (hN : N ≤ 218) :
    Masked N g (Nat.land m (tiles g (low N))) :=
  fun j x hj hlo hhi h => masked_M N g hN j x hj hlo hhi (bit_and.mp h).2
lemma masked_and_left {N g a b : Nat} (ha : Masked N g a) : Masked N g (Nat.land a b) :=
  fun j x hj hlo hhi h => ha j x hj hlo hhi (bit_and.mp h).1
lemma masked_or {N g a b : Nat} (ha : Masked N g a) (hb : Masked N g b) :
    Masked N g (Nat.lor a b) :=
  fun j x hj hlo hhi h => (bit_or.mp h).elim (ha j x hj hlo hhi) (hb j x hj hlo hhi)
def shR1 (M k m : Nat) : Nat := Nat.land (Nat.shiftRight m k) M
def shL1 (M k m : Nat) : Nat := Nat.land (Nat.shiftLeft m k) M
lemma masked_shR1 {N g k m : Nat} (hN : N ≤ 218) :
    Masked N g (shR1 (tiles g (low N)) k m) := masked_and_M hN
lemma masked_shL1 {N g k m : Nat} (hN : N ≤ 218) :
    Masked N g (shL1 (tiles g (low N)) k m) := masked_and_M hN
lemma shR1_at {N g k m j x : Nat} (hN : N ≤ 218) (hj : j < 2 ^ g) (hx : x < N) (hk : k ≤ 294)
    (hm : Masked N g m) (h : AtBit j (shR1 (tiles g (low N)) k m) x) :
    x + k < N ∧ AtBit j m (x + k) := by
  have h1 : Bit m (512 * j + (x + k)) := by
    simpa [Nat.add_assoc] using bit_down.mp (bit_and.mp h).1
  by_cases hlt : x + k < N
  · exact ⟨hlt, h1⟩
  · exact False.elim (hm j (x + k) hj (by omega) (by omega) h1)
lemma shL1_at {N g k m j x : Nat} (hN : N ≤ 218) (hj : j < 2 ^ g) (hx : x < N) (hk : k ≤ 294)
    (hm : Masked N g m) (h : AtBit j (shL1 (tiles g (low N)) k m) x) :
    k ≤ x ∧ AtBit j m (x - k) := by
  obtain ⟨hle, hb⟩ := bit_up.mp (bit_and.mp h).1
  by_cases hkx : k ≤ x
  · refine ⟨hkx, ?_⟩
    simpa [AtBit, show 512 * j + x - k = 512 * j + (x - k) by omega] using hb
  · cases j with
    | zero => omega
    | succ j' =>
      have hpos : 512 * (j' + 1) + x - k = 512 * j' + (512 + x - k) := by omega
      rw [hpos] at hb
      exact False.elim (hm j' (512 + x - k) (by omega) (by omega) (by omega) hb)
def force3 (M d r : Nat) : Nat :=
  let d2 := 2 * d
  Nat.lor (Nat.lor (Nat.land (shR1 M d r) (shR1 M d2 r))
                   (shL1 M d (Nat.land r (shR1 M d2 r))))
          (shL1 M d2 (Nat.land r (shR1 M d r)))
lemma force3_sound {N : Nat} (hN : N ≤ 218) {c : Nat → Bool} {j g d r : Nat}
    (hj : j < 2 ^ g) (hn : ¬ Goal N c) (hd : 0 < d) (hd' : 2 * d ≤ 294)
    (hmr : Masked N g r) (fr : Fact N c true j r) :
    Fact N c false j (force3 (tiles g (low N)) d r) := by
  intro x hx h
  unfold force3 at h
  dsimp only at h
  rcases bit_or.mp h with h12 | h3
  · rcases bit_or.mp h12 with h1 | h2
    · obtain ⟨ha, hb⟩ := bit_and.mp h1
      obtain ⟨hx1, hr1⟩ := shR1_at hN hj hx (by omega) hmr ha
      obtain ⟨hx2, hr2⟩ := shR1_at hN hj hx hd' hmr hb
      cases hcx : c x with
      | false => rfl
      | true =>
        exfalso; apply hn
        refine ⟨true, x, d, hd, by change x + 2 * d < N; exact hx2, ?_⟩
        intro t ht; change t.val ≤ 2 at ht
        rcases (show t.val = 0 ∨ t.val = 1 ∨ t.val = 2 by omega) with ht0 | ht1 | ht2
        · simpa [ht0] using hcx
        · simpa [ht1] using fr _ hx1 hr1
        · simpa [ht2, Nat.mul_comm] using fr _ hx2 hr2
    · obtain ⟨hdx, h'⟩ := shL1_at hN hj hx (by omega) (masked_and_left hmr) h2
      obtain ⟨hr0, hb2⟩ := bit_and.mp h'
      obtain ⟨hx2, hr2⟩ := shR1_at hN hj (by omega) hd' hmr hb2
      cases hcx : c x with
      | false => rfl
      | true =>
        exfalso; apply hn
        refine ⟨true, x - d, d, hd, by change x - d + 2 * d < N; omega, ?_⟩
        intro t ht; change t.val ≤ 2 at ht
        rcases (show t.val = 0 ∨ t.val = 1 ∨ t.val = 2 by omega) with ht0 | ht1 | ht2
        · simpa [ht0] using fr _ (by omega) hr0
        · simpa [ht1, show x - d + d = x by omega] using hcx
        · simpa [ht2] using fr _ hx2 hr2
  · obtain ⟨hdx, h'⟩ := shL1_at hN hj hx hd' (masked_and_left hmr) h3
    obtain ⟨hr0, hb1⟩ := bit_and.mp h'
    obtain ⟨hx1, hr1⟩ := shR1_at hN hj (by omega) (by omega) hmr hb1
    cases hcx : c x with
    | false => rfl
    | true =>
      exfalso; apply hn
      refine ⟨true, x - 2 * d, d, hd, by change x - 2 * d + 2 * d < N; omega, ?_⟩
      intro t ht; change t.val ≤ 2 at ht
      rcases (show t.val = 0 ∨ t.val = 1 ∨ t.val = 2 by omega) with ht0 | ht1 | ht2
      · simpa [ht0] using fr _ (by omega) hr0
      · simpa [ht1, show x - 2 * d + d = x - 2 * d + d by rfl] using fr _ hx1 hr1
      · simpa [ht2, show x - 2 * d + 2 * d = x by omega] using hcx
def Run (N : Nat) (c : Nat → Bool) (j d p r : Nat) : Prop :=
  ∀ x, x < N → AtBit j r x → x + (p - 1) * d < N ∧ ∀ t < p, c (x + t * d) = false
lemma run1_ok {N c j d b} (fb : Fact N c false j b) : Run N c j d 1 b := by
  intro x hx hb; refine ⟨by simpa using hx, fun t ht => ?_⟩
  have : t = 0 := by omega
  simpa [this] using fb x hx hb
lemma run_join {N c j g d p q a b} (hN : N ≤ 218) (hj : j < 2 ^ g)
    (_hp : 0 < p) (hq : 0 < q) (hpd : p * d ≤ 294) (hmb : Masked N g b)
    (ha : Run N c j d p a) (hb : Run N c j d q b) :
    Run N c j d (p + q) (Nat.land a (shR1 (tiles g (low N)) (p * d) b)) := by
  intro x hx h
  obtain ⟨ha0, hb0⟩ := bit_and.mp h
  obtain ⟨hpa, hca⟩ := ha x hx ha0
  obtain ⟨hxp, hbb⟩ := shR1_at hN hj hx hpd hmb hb0
  obtain ⟨hqb, hcb⟩ := hb (x + p * d) hxp hbb
  refine ⟨?_, fun t ht => ?_⟩
  · have : (p + q - 1) * d = p * d + (q - 1) * d := by rw [Nat.add_sub_assoc hq, Nat.add_mul]
    omega
  by_cases hlt : t < p
  · exact hca t hlt
  · have := hcb (t - p) (by omega)
    rwa [show x + p * d + (t - p) * d = x + t * d by rw [Nat.add_assoc, ← Nat.add_mul, Nat.add_sub_of_le (by omega)]] at this
def Need (N : Nat) (c : Nat → Bool) (j d p s : Nat) : Prop :=
  ∀ x, x < N → AtBit j s x → x + (p - 1) * d < N ∧ ∃ t < p, c (x + t * d) = true
lemma st15_need {N : Nat} (hN : N ≤ 218) {c : Nat → Bool} {j g d : Nat}
    (hj : j < 2 ^ g) (hn : ¬ Goal N c) (hd : 0 < d) (hd' : d ≤ 15) :
    Need N c j d 15 (shR1 (tiles g (low N)) (8 * d) (shR1 (tiles g (low N)) (6 * d) (tiles g (low N)))) := by
  intro x hx h
  have hd8 : 8 * d ≤ 294 := by omega
  have hd6 : 6 * d ≤ 294 := by omega
  obtain ⟨hx1, hb1⟩ := shR1_at hN hj hx hd8 (masked_shR1 hN) h
  obtain ⟨hx2, hb2⟩ := shR1_at hN hj hx1 hd6 (masked_M N g hN) hb1
  have h14 : x + 14 * d < N := by omega
  refine ⟨h14, ?_⟩
  by_contra hno
  push Not at hno
  apply hn
  refine ⟨false, x, d, hd, by simpa using h14, ?_⟩
  intro t ht
  exact Bool.eq_false_iff.mpr (hno t.val (by omega))
lemma need_left {N : Nat} (hN : N ≤ 218) {c j g d p q st r}
    (hj : j < 2 ^ g) (hp : 0 < p) (hq : 0 < q) (hpd : p * d ≤ 294) (hmr : Masked N g r)
    (hs : Need N c j d (p + q) st) (hr : Run N c j d q r) :
    Need N c j d p (Nat.land st (shR1 (tiles g (low N)) (p * d) r)) := by
  intro x hx h
  obtain ⟨hst, hsr⟩ := bit_and.mp h
  obtain ⟨hx1, t, ht, hct⟩ := hs x hx hst
  obtain ⟨hxp, hrx⟩ := shR1_at hN hj hx hpd hmr hsr
  obtain ⟨_, hcr⟩ := hr (x + p * d) hxp hrx
  refine ⟨?_, ?_⟩
  · have hmul : (p - 1) * d ≤ (p + q - 1) * d := Nat.mul_le_mul_right d (by omega)
    omega
  by_cases hlt : t < p
  · exact ⟨t, hlt, hct⟩
  · have hf := hcr (t - p) (by omega)
    rw [show x + p * d + (t - p) * d = x + t * d by rw [Nat.add_assoc, ← Nat.add_mul, Nat.add_sub_of_le (by omega)]] at hf
    rw [hf] at hct
    exact False.elim (Bool.noConfusion hct)
lemma need_right {N : Nat} (hN : N ≤ 218) {c j g d p q st r}
    (hj : j < 2 ^ g) (_hp : 0 < p) (hq : 0 < q) (hpd : p * d ≤ 294) (hmst : Masked N g st)
    (hs : Need N c j d (p + q) st) (hr : Run N c j d p r) :
    Need N c j d q (shL1 (tiles g (low N)) (p * d) (Nat.land st r)) := by
  intro x hx h
  obtain ⟨hpx, hsr⟩ := shL1_at hN hj hx hpd (masked_and_left hmst) h
  obtain ⟨hst, hrr⟩ := bit_and.mp hsr
  obtain ⟨hx1, t, ht, hct⟩ := hs (x - p * d) (by omega) hst
  obtain ⟨_, hcr⟩ := hr (x - p * d) (by omega) hrr
  refine ⟨?_, ?_⟩
  · have : (p + q - 1) * d = p * d + (q - 1) * d := by rw [Nat.add_sub_assoc hq, Nat.add_mul]
    omega
  by_cases hlt : t < p
  · have hf := hcr t hlt; rw [hf] at hct; exact False.elim (Bool.noConfusion hct)
  · refine ⟨t - p, by omega, ?_⟩
    have ht_eq : x + (t - p) * d = x - p * d + t * d := by
      have hp1 : p + (t - p) = t := by omega
      calc x + (t - p) * d
        _ = (x - p * d + p * d) + (t - p) * d := by rw [Nat.sub_add_cancel hpx]
        _ = x - p * d + (p + (t - p)) * d := by rw [Nat.add_assoc, ← Nat.add_mul]
        _ = x - p * d + t * d := by rw [hp1]
    rwa [ht_eq]
lemma need_or {N c j d p a b} (ha : Need N c j d p a) (hb : Need N c j d p b) :
    Need N c j d p (Nat.lor a b) :=
  fun x hx h => (bit_or.mp h).elim (ha x hx) (hb x hx)
lemma force2_ok {N : Nat} (hN : N ≤ 218) {c j g d st b}
    (hj : j < 2 ^ g) (hd : d ≤ 294) (hmst : Masked N g st) (hmb : Masked N g b)
    (hs : Need N c j d 2 st) (fb : Fact N c false j b) :
    Fact N c true j
      (Nat.lor (Nat.land st (shR1 (tiles g (low N)) d b)) (shL1 (tiles g (low N)) d (Nat.land st b))) := by
  intro x hx h
  rcases bit_or.mp h with h1 | h2
  · obtain ⟨bst, br⟩ := bit_and.mp h1
    obtain ⟨_, t, ht, hct⟩ := hs x hx bst
    obtain ⟨hx1, bb⟩ := shR1_at hN hj hx hd hmb br
    have hf1 := fb _ hx1 bb
    rcases (show t = 0 ∨ t = 1 by omega) with rfl | rfl
    · simpa using hct
    · simp only [Nat.one_mul] at hct; rw [hf1] at hct; exact Bool.noConfusion hct
  · obtain ⟨hdx, hsb⟩ := shL1_at hN hj hx hd (masked_and_left hmst) h2
    obtain ⟨bst, bb⟩ := bit_and.mp hsb
    obtain ⟨_, t, ht, hct⟩ := hs (x - d) (by omega) bst
    have hf0 := fb _ (by omega) bb
    rcases (show t = 0 ∨ t = 1 by omega) with rfl | rfl
    · simp only [Nat.zero_mul, Nat.add_zero] at hct; rw [hf0] at hct; exact Bool.noConfusion hct
    · rw [Nat.one_mul, show x - d + d = x by omega] at hct; exact hct
lemma force3_need_ok {N : Nat} (hN : N ≤ 218) {c j g d st b}
    (hj : j < 2 ^ g) (hd : 2 * d ≤ 294) (hmst : Masked N g st) (hmb : Masked N g b)
    (hs : Need N c j d 3 st) (fb : Fact N c false j b) :
    Fact N c true j
      (Nat.lor (Nat.lor (Nat.land (Nat.land st (shR1 (tiles g (low N)) d b)) (shR1 (tiles g (low N)) (2 * d) b))
        (shL1 (tiles g (low N)) d (Nat.land (Nat.land st b) (shR1 (tiles g (low N)) (2 * d) b))))
       (shL1 (tiles g (low N)) (2 * d) (Nat.land (Nat.land st b) (shR1 (tiles g (low N)) d b)))) := by
  intro x hx h
  rcases bit_or.mp h with h12 | h3
  · rcases bit_or.mp h12 with h1 | h2
    · obtain ⟨h1a, br2⟩ := bit_and.mp h1
      obtain ⟨bst, br1⟩ := bit_and.mp h1a
      obtain ⟨_, t, ht, hct⟩ := hs x hx bst
      obtain ⟨hx1, bb1⟩ := shR1_at hN hj hx (by omega) hmb br1
      obtain ⟨hx2, bb2⟩ := shR1_at hN hj hx hd hmb br2
      have hf1 := fb _ hx1 bb1
      have hf2 := fb _ hx2 bb2
      rcases (show t = 0 ∨ t = 1 ∨ t = 2 by omega) with rfl | rfl | rfl
      · simpa using hct
      · simp only [Nat.one_mul] at hct; rw [hf1] at hct; exact Bool.noConfusion hct
      · rw [hf2] at hct; exact Bool.noConfusion hct
    · obtain ⟨hdx, h'⟩ := shL1_at hN hj hx (by omega) (masked_and_left (masked_and_left hmst)) h2
      obtain ⟨h2a, br2⟩ := bit_and.mp h'
      obtain ⟨bst, bb0⟩ := bit_and.mp h2a
      obtain ⟨_, t, ht, hct⟩ := hs (x - d) (by omega) bst
      obtain ⟨hx2, bb2⟩ := shR1_at hN hj (by omega) hd hmb br2
      have hf0 := fb _ (by omega) bb0
      have hf2 := fb _ hx2 bb2
      rcases (show t = 0 ∨ t = 1 ∨ t = 2 by omega) with rfl | rfl | rfl
      · simp only [Nat.zero_mul, Nat.add_zero] at hct; rw [hf0] at hct; exact Bool.noConfusion hct
      · rw [Nat.one_mul, show x - d + d = x by omega] at hct; exact hct
      · rw [hf2] at hct; exact Bool.noConfusion hct
  · obtain ⟨hdx, h'⟩ := shL1_at hN hj hx hd (masked_and_left (masked_and_left hmst)) h3
    obtain ⟨h3a, br1⟩ := bit_and.mp h'
    obtain ⟨bst, bb0⟩ := bit_and.mp h3a
    obtain ⟨_, t, ht, hct⟩ := hs (x - 2 * d) (by omega) bst
    obtain ⟨hx1, bb1⟩ := shR1_at hN hj (by omega) (by omega) hmb br1
    have hf0 := fb _ (by omega) bb0
    have hf1 := fb _ hx1 bb1
    rcases (show t = 0 ∨ t = 1 ∨ t = 2 by omega) with rfl | rfl | rfl
    · simp only [Nat.zero_mul, Nat.add_zero] at hct; rw [hf0] at hct; exact Bool.noConfusion hct
    · simp only [Nat.one_mul] at hct; rw [hf1] at hct; exact Bool.noConfusion hct
    · simpa [show x - 2 * d + 2 * d = x by omega] using hct
def force15 (M d b : Nat) : Nat :=
  let d2 := 2 * d
  let d4 := 4 * d
  let d6 := 6 * d
  let d7 := 7 * d
  let d8 := 8 * d
  let b2 := Nat.land b (shR1 M d b)
  let b3 := Nat.land b2 (shR1 M d2 b)
  let b4 := Nat.land b2 (shR1 M d2 b2)
  let b7 := Nat.land b4 (shR1 M d4 b3)
  let b8 := Nat.land b4 (shR1 M d4 b4)
  let st15 := shR1 M d8 (shR1 M d6 M)
  let st7 := Nat.land st15 (shR1 M d7 b8)
  let st8 := shL1 M d7 (Nat.land st15 b7)
  let st4 := Nat.lor (Nat.lor (Nat.land st8 (shR1 M d4 b4)) (shL1 M d4 (Nat.land st8 b4)))
                     (Nat.land st7 (shR1 M d4 b3))
  let st3 := shL1 M d4 (Nat.land st7 b4)
  let st2 := Nat.lor (Nat.land st4 (shR1 M d2 b2)) (shL1 M d2 (Nat.land st4 b2))
  let f2 := Nat.lor (Nat.land st2 (shR1 M d b)) (shL1 M d (Nat.land st2 b))
  let f3 := Nat.lor (Nat.lor (Nat.land (Nat.land st3 (shR1 M d b)) (shR1 M d2 b))
              (shL1 M d (Nat.land (Nat.land st3 b) (shR1 M d2 b))))
              (shL1 M d2 (Nat.land (Nat.land st3 b) (shR1 M d b)))
  Nat.lor f2 f3
lemma force15_sound {N : Nat} (hN : N ≤ 218) {c : Nat → Bool} {j g d b : Nat}
    (hj : j < 2 ^ g) (hn : ¬ Goal N c) (hd : 0 < d) (hd' : d ≤ 15)
    (hmb : Masked N g b) (fb : Fact N c false j b) :
    Fact N c true j (force15 (tiles g (low N)) d b) := by
  let M := tiles g (low N)
  let d2 := 2 * d
  let d4 := 4 * d
  let d6 := 6 * d
  let d7 := 7 * d
  let d8 := 8 * d
  let b2 := Nat.land b (shR1 M d b)
  let b3 := Nat.land b2 (shR1 M d2 b)
  let b4 := Nat.land b2 (shR1 M d2 b2)
  let b7 := Nat.land b4 (shR1 M d4 b3)
  let b8 := Nat.land b4 (shR1 M d4 b4)
  let st15 := shR1 M d8 (shR1 M d6 M)
  let st7 := Nat.land st15 (shR1 M d7 b8)
  let st8 := shL1 M d7 (Nat.land st15 b7)
  let st4 := Nat.lor (Nat.lor (Nat.land st8 (shR1 M d4 b4)) (shL1 M d4 (Nat.land st8 b4)))
                     (Nat.land st7 (shR1 M d4 b3))
  let st3 := shL1 M d4 (Nat.land st7 b4)
  let st2 := Nat.lor (Nat.land st4 (shR1 M d2 b2)) (shL1 M d2 (Nat.land st4 b2))
  have hr1 : Run N c j d 1 b := run1_ok fb
  have hr2 : Run N c j d 2 b2 := by
    simpa [b2, Nat.one_mul] using run_join hN (p := 1) (q := 1) hj (by decide) (by decide) (by omega) hmb hr1 hr1
  have hmb2 : Masked N g b2 := masked_and_left hmb
  have hr3 : Run N c j d 3 b3 :=
    run_join hN (p := 2) (q := 1) hj (by decide) (by decide) (by omega) hmb hr2 hr1
  have hmb3 : Masked N g b3 := masked_and_left hmb2
  have hr4 : Run N c j d 4 b4 :=
    run_join hN (p := 2) (q := 2) hj (by decide) (by decide) (by omega) hmb2 hr2 hr2
  have hmb4 : Masked N g b4 := masked_and_left hmb2
  have hr7 : Run N c j d 7 b7 :=
    run_join hN (p := 4) (q := 3) hj (by decide) (by decide) (by omega) hmb3 hr4 hr3
  have hr8 : Run N c j d 8 b8 :=
    run_join hN (p := 4) (q := 4) hj (by decide) (by decide) (by omega) hmb4 hr4 hr4
  have hmb8 : Masked N g b8 := masked_and_left hmb4
  have h15 : Need N c j d 15 st15 := st15_need hN hj hn hd hd'
  have h7 : Need N c j d 7 st7 :=
    need_left hN (p := 7) (q := 8) hj (by decide) (by decide) (by omega) hmb8 h15 hr8
  have h8 : Need N c j d 8 st8 :=
    need_right hN (p := 7) (q := 8) hj (by decide) (by decide) (by omega) (masked_shR1 hN) h15 hr7
  have h4 : Need N c j d 4 st4 := need_or
    (need_or
      (need_left hN (p := 4) (q := 4) hj (by decide) (by decide) (by omega) hmb4 h8 hr4)
      (need_right hN (p := 4) (q := 4) hj (by decide) (by decide) (by omega) (masked_shL1 hN) h8 hr4))
    (need_left hN (p := 4) (q := 3) hj (by decide) (by decide) (by omega) hmb3 h7 hr3)
  have h3 : Need N c j d 3 st3 := need_right hN (p := 4) (q := 3) hj (by decide) (by decide) (by omega)
    (masked_and_left (masked_shR1 hN)) h7 hr4
  have hm4 : Masked N g st4 :=
    masked_or (masked_or (masked_and_left (masked_shL1 hN)) (masked_shL1 hN))
              (masked_and_left (masked_and_left (masked_shR1 hN)))
  have h2 : Need N c j d 2 st2 := need_or
    (need_left hN (p := 2) (q := 2) hj (by decide) (by decide) (by omega) hmb2 h4 hr2)
    (need_right hN (p := 2) (q := 2) hj (by decide) (by decide) (by omega) hm4 h4 hr2)
  have hm2 : Masked N g st2 := masked_or (masked_and_left hm4) (masked_shL1 hN)
  exact fact_or
    (force2_ok hN hj (by omega) hm2 hmb h2 fb)
    (force3_need_ok hN hj (by omega) (masked_shL1 hN) hmb h3 fb)
def two15At (M u b d : Nat) : Nat :=
  let d2 := 2 * d
  let d4 := 4 * d
  let d6 := 6 * d
  let _d7 := 7 * d
  let d8 := 8 * d
  let b2 := Nat.land b (shR1 M d b)
  let b3 := Nat.land b2 (shR1 M d2 b)
  let b4 := Nat.land b2 (shR1 M d2 b2)
  let b7 := Nat.land b4 (shR1 M d4 b3)
  let b8 := Nat.land b4 (shR1 M d4 b4)
  let u1 := Nat.lor (Nat.land u (shR1 M d b)) (Nat.land b (shR1 M d u))
  let u2 := Nat.lor (Nat.land u1 (shR1 M d2 b2)) (Nat.land b2 (shR1 M d2 u1))
  let u3 := Nat.lor (Nat.land u1 (shR1 M d2 b)) (Nat.land b2 (shR1 M d2 u))
  let u4 := Nat.lor (Nat.land u2 (shR1 M d4 b4)) (Nat.land b4 (shR1 M d4 u2))
  let u7 := Nat.lor (Nat.land u2 (shR1 M d4 b3)) (Nat.land b4 (shR1 M d4 u3))
  let t1 := Nat.land u (shR1 M d u)
  let t2 := Nat.lor (Nat.lor (Nat.land t1 (shR1 M d2 b2)) (Nat.land b2 (shR1 M d2 t1))) (Nat.land u1 (shR1 M d2 u1))
  let t3 := Nat.lor (Nat.land t1 (shR1 M d2 b)) (Nat.land u1 (shR1 M d2 u))
  let t4 := Nat.lor (Nat.lor (Nat.land t2 (shR1 M d4 b4)) (Nat.land b4 (shR1 M d4 t2))) (Nat.land u2 (shR1 M d4 u2))
  let t7 := Nat.lor (Nat.lor (Nat.land t2 (shR1 M d4 b3)) (Nat.land b4 (shR1 M d4 t3))) (Nat.land u2 (shR1 M d4 u3))
  let r2 := Nat.lor (Nat.lor (Nat.land t4 (shR1 M d8 b7)) (Nat.land b8 (shR1 M d8 t7))) (Nat.land u4 (shR1 M d8 u7))
  let m1 := Nat.lor r2 (shL1 M d r2)
  let m2 := Nat.lor m1 (shL1 M d2 m1)
  let m4 := Nat.lor m2 (shL1 M d4 m2)
  let m7 := Nat.lor (Nat.lor m2 (shL1 M d4 m1)) (shL1 M d6 r2)
  let m8 := Nat.lor m4 (shL1 M d4 m4)
  Nat.land u (Nat.lor m8 (shL1 M d8 m7))
def gatherAcc (f : Nat → Nat) : Nat → Nat → Nat
  | 0, acc => acc
  | n + 1, acc => gatherAcc f n (Nat.lor acc (f (Nat.add n 1)))
lemma gatherAcc_fact {N c b j} {f : Nat → Nat} :
    ∀ n acc, (∀ d, 0 < d → d ≤ n → Fact N c b j (f d)) → Fact N c b j acc →
      Fact N c b j (gatherAcc f n acc)
  | 0, _, _, ha => ha
  | n + 1, acc, hf, ha =>
    gatherAcc_fact n (Nat.lor acc (f (n + 1)))
      (fun d hd1 hdn => hf d hd1 (Nat.le_succ_of_le hdn))
      (fact_or ha (hf (n + 1) (Nat.succ_pos n) (Nat.le_refl _)))
lemma two15At_sub {M u b d i} (h : Bit (two15At M u b d) i) : Bit u i :=
  (bit_and.mp h).1
lemma gatherAcc_two15_sub {M u b n acc i} (hacc : Bit acc i → Bit u i)
    (h : Bit (gatherAcc (fun d => two15At M u b d) n acc) i) : Bit u i := by
  induction n generalizing acc with
  | zero => exact hacc h
  | succ n ih =>
    apply ih (fun h' => (bit_or.mp h').elim hacc two15At_sub) h
def step (M : Nat) (s : Nat × Nat) : Nat × Nat :=
  let b := Nat.land (gatherAcc (fun d => force3 M d s.1) 108 s.2) M
  let r := Nat.land (gatherAcc (fun d => force15 M d b) 15 s.1) M
  (r, b)
def advance (M : Nat) : Nat → (Nat × Nat) → (Nat × Nat)
  | 0, s => s
  | n + 1, s => advance M n (step M s)
def StateOk (N g j : Nat) (c : Nat → Bool) (s : Nat × Nat) : Prop :=
  Fact N c true j s.1 ∧ Fact N c false j s.2 ∧ Masked N g s.1 ∧ Masked N g s.2 ∧
    s.1 < 2 ^ (512 * 2 ^ g) ∧ s.2 < 2 ^ (512 * 2 ^ g)
lemma land_lt_of_lt {a b k : Nat} (hb : b < k) : Nat.land a b < k :=
  lt_of_le_of_lt Nat.and_le_right hb
lemma step_sound {N g j : Nat} (hN : N ≤ 218) (hj : j < 2 ^ g) {c : Nat → Bool}
    (hn : ¬ Goal N c) {s : Nat × Nat} (hs : StateOk N g j c s) :
    StateOk N g j c (step (tiles g (low N)) s) := by
  rcases hs with ⟨fr, fb, hmr, _, _, _⟩
  let M := tiles g (low N)
  have hMlt : M < 2 ^ (512 * 2 ^ g) := tiles_bound g (low_lt_512 hN)
  let b := Nat.land (gatherAcc (fun d => force3 M d s.1) 108 s.2) M
  have fb' : Fact N c false j b := fact_and_left <| gatherAcc_fact 108 s.2
    (fun d hd1 hd108 => force3_sound hN hj hn hd1 (by omega) hmr fr) fb
  have hmb' : Masked N g b := masked_and_M hN
  let r := Nat.land (gatherAcc (fun d => force15 M d b) 15 s.1) M
  have fr' : Fact N c true j r := fact_and_left <| gatherAcc_fact 15 s.1
    (fun d hd1 hd15 => force15_sound hN hj hn hd1 hd15 hmb' fb') fr
  exact ⟨fr', fb', masked_and_M hN, hmb', land_lt_of_lt hMlt, land_lt_of_lt hMlt⟩
lemma advance_sound {N g j : Nat} (hN : N ≤ 218) (hj : j < 2 ^ g) {c : Nat → Bool}
    (hn : ¬ Goal N c) : ∀ k s, StateOk N g j c s → StateOk N g j c (advance (tiles g (low N)) k s)
  | 0, _, hs => hs
  | k + 1, s, hs => advance_sound hN hj hn k (step (tiles g (low N)) s) (step_sound hN hj hn hs)
def diffuse : Nat → Nat → Nat
  | 0, m => m
  | n + 1, m =>
    let v := diffuse n m
    Nat.lor v (Nat.shiftRight v (Nat.shiftLeft 1 n))
lemma diffuse_bit : ∀ n m i, Bit (diffuse n m) i ↔ ∃ y < 2 ^ n, Bit m (i + y)
  | 0, m, i => by
    constructor
    · intro h; exact ⟨0, by decide, by simpa [diffuse] using h⟩
    · rintro ⟨y, hy, h⟩; have hy0 : y = 0 := by omega
      subst hy0; exact h
  | n + 1, m, i => by
    rw [diffuse]
    rw [bit_or, bit_down, shl_eq, one_mul, diffuse_bit n m i, diffuse_bit n m (i + 2 ^ n)]
    constructor
    · rintro (⟨y, hy, h⟩ | ⟨y, hy, h⟩)
      · exact ⟨y, lt_of_lt_of_le hy (Nat.le_mul_of_pos_right _ (by decide)), h⟩
      · refine ⟨2 ^ n + y, ?_, ?_⟩
        · rw [Nat.pow_succ, Nat.mul_two]; omega
        · rwa [← Nat.add_assoc]
    · rintro ⟨y, hy, h⟩
      rw [Nat.pow_succ, Nat.mul_two] at hy
      by_cases hlt : y < 2 ^ n
      · exact Or.inl ⟨y, hlt, h⟩
      · refine Or.inr ⟨y - 2 ^ n, by omega, ?_⟩
        rwa [Nat.add_assoc, Nat.add_sub_of_le (by omega)]
lemma succ_testBit_uniq : ∀ (y n z : Nat), y < z →
    (n + 1).testBit y = true → (n + 1).testBit z = n.testBit z
  | 0, n, z, hz, hy => by
    rcases z with _ | z'
    · omega
    · rcases Nat.mod_two_eq_zero_or_one n with hm | hm
      · have hne : n = 2 * (n / 2) := by omega
        have hdiv : (2 * (n / 2) + 1) / 2 = n / 2 := by omega
        rw [hne]
        simp [Nat.testBit_succ, hdiv]
      · have hodd : n + 1 = 2 * (n / 2 + 1) := by omega
        rw [hodd] at hy
        simp [Nat.testBit_zero] at hy
  | y + 1, n, z, hz, hy => by
    rcases z with _ | z'
    · omega
    · by_cases heven : n % 2 = 0
      · have hne : n = 2 * (n / 2) := by omega
        have hdiv : (2 * (n / 2) + 1) / 2 = n / 2 := by omega
        rw [hne]
        simp [Nat.testBit_succ, hdiv]
      · have hno : n = 2 * (n / 2) + 1 := by omega
        have hsucc : n + 1 = 2 * (n / 2 + 1) := by omega
        have hdiv1 : (2 * (n / 2) + 1) / 2 = n / 2 := by omega
        have hdiv2 : (2 * (n / 2 + 1)) / 2 = n / 2 + 1 := by omega
        rw [hsucc, hno] at hy ⊢
        simp only [Nat.testBit_succ, hdiv1, hdiv2] at hy ⊢
        exact succ_testBit_uniq y (n / 2) z' (by omega) hy
lemma xor_sub_one_uniq {x xg y z : Nat} (hxg : 1 ≤ xg)
    (hxy : ∀ i, Bit x i → Bit xg i) (hyz : y < z)
    (hy : Bit (Nat.land x (Nat.xor xg (Nat.sub xg 1))) y)
    (hz : Bit (Nat.land x (Nat.xor xg (Nat.sub xg 1))) z) : False := by
  have hxgy : xg.testBit y = true := hxy y (bit_and.mp hy).1
  have hxorz : (xg ^^^ (xg - 1)).testBit z = true := (bit_and.mp hz).2
  rw [Nat.testBit_xor] at hxorz
  obtain ⟨n, hn⟩ := Nat.exists_eq_add_of_le' hxg
  rw [hn, show n + 1 - 1 = n by omega] at hxorz
  rw [hn] at hxgy
  have heq := succ_testBit_uniq y n z hyz hxgy
  rw [heq] at hxorz
  simp at hxorz
lemma testBit_eq_zero_div (x i : Nat) : x.testBit i = (x / 2 ^ i).testBit 0 := by
  simp [Nat.testBit, Nat.shiftRight_eq_div_pow]
lemma testBit_zero_add_two_mul (x y : Nat) : (x + 2 * y).testBit 0 = x.testBit 0 := by
  simp [Nat.testBit_zero]
lemma eq_testBit_add_pow {S a b : Nat} (ha : a < 2 ^ S) :
    a + b * 2 ^ S = Nat.lor a (Nat.shiftLeft b S) := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [testBit_lor', testBit_shl']
  by_cases hi : i < S
  · simp only [Nat.not_le_of_gt hi, decide_false, Bool.false_and, Bool.or_false]
    have hpowS : 2 ^ S = 2 ^ (S - i) * 2 ^ i := by rw [← Nat.pow_add, Nat.sub_add_cancel (by omega)]
    have hdiv : (a + b * 2 ^ S) / 2 ^ i = a / 2 ^ i + b * 2 ^ (S - i) := by
      rw [hpowS, ← Nat.mul_assoc, Nat.add_mul_div_right _ _ (Nat.two_pow_pos _)]
    have hpow : 2 ^ (S - i) = 2 * 2 ^ (S - i - 1) := by
      calc 2 ^ (S - i) = 2 ^ (1 + (S - i - 1)) := by congr 1; omega
        _ = 2 * 2 ^ (S - i - 1) := by rw [Nat.pow_add, Nat.pow_one]
    rw [testBit_eq_zero_div (a + b * 2 ^ S), testBit_eq_zero_div a, hdiv, hpow,
        Nat.mul_left_comm b 2 _, testBit_zero_add_two_mul]
  · have hle : S ≤ i := by omega
    have hzero : a.testBit i = false := Nat.testBit_lt_two_pow (lt_of_lt_of_le ha (Nat.pow_le_pow_right (by decide) hle))
    simp only [hle, decide_true, Bool.true_and, hzero, Bool.false_or]
    have hdivS : (a + b * 2 ^ S) / 2 ^ S = b := by
      rw [Nat.add_mul_div_right _ _ (Nat.two_pow_pos _), Nat.div_eq_of_lt ha, Nat.zero_add]
    rw [testBit_eq_zero_div (a + b * 2 ^ S), testBit_eq_zero_div b]
    conv_lhs => rw [show i = S + (i - S) by omega, Nat.pow_add, ← Nat.div_div_eq_div_mul, hdivS]
lemma lor_split {S a1 a2 b1 b2 : Nat} (ha1 : a1 < 2 ^ S) (hb1 : b1 < 2 ^ S) :
    Nat.lor (a1 + a2 * 2 ^ S) (b1 + b2 * 2 ^ S) = Nat.lor a1 b1 + Nat.lor a2 b2 * 2 ^ S := by
  have hor_lt : Nat.lor a1 b1 < 2 ^ S := Nat.or_lt_two_pow ha1 hb1
  rw [eq_testBit_add_pow ha1, eq_testBit_add_pow hb1, eq_testBit_add_pow hor_lt]
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [testBit_lor', testBit_shl']
  by_cases hi : S ≤ i <;> simp [hi, Bool.or_assoc, Bool.or_left_comm]
lemma land_split {S a1 a2 b1 b2 : Nat} (ha1 : a1 < 2 ^ S) (hb1 : b1 < 2 ^ S) :
    Nat.land (a1 + a2 * 2 ^ S) (b1 + b2 * 2 ^ S) = Nat.land a1 b1 + Nat.land a2 b2 * 2 ^ S := by
  have hand_lt : Nat.land a1 b1 < 2 ^ S := lt_of_le_of_lt Nat.and_le_left ha1
  rw [eq_testBit_add_pow ha1, eq_testBit_add_pow hb1, eq_testBit_add_pow hand_lt]
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [testBit_land', testBit_lor', testBit_shl']
  by_cases hi : S ≤ i
  · have h1 : a1.testBit i = false := Nat.testBit_lt_two_pow (lt_of_lt_of_le ha1 (Nat.pow_le_pow_right (by decide) hi))
    have h2 : b1.testBit i = false := Nat.testBit_lt_two_pow (lt_of_lt_of_le hb1 (Nat.pow_le_pow_right (by decide) hi))
    simp [hi, h1, h2]
  · simp [hi]
lemma xor_split {S a1 a2 b1 b2 : Nat} (ha1 : a1 < 2 ^ S) (hb1 : b1 < 2 ^ S) :
    Nat.xor (a1 + a2 * 2 ^ S) (b1 + b2 * 2 ^ S) = Nat.xor a1 b1 + Nat.xor a2 b2 * 2 ^ S := by
  have hxor_lt : Nat.xor a1 b1 < 2 ^ S := Nat.xor_lt_two_pow ha1 hb1
  rw [eq_testBit_add_pow ha1, eq_testBit_add_pow hb1, eq_testBit_add_pow hxor_lt]
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [testBit_xor', testBit_lor', testBit_shl']
  by_cases hi : S ≤ i
  · have h1 : a1.testBit i = false := Nat.testBit_lt_two_pow (lt_of_lt_of_le ha1 (Nat.pow_le_pow_right (by decide) hi))
    have h2 : b1.testBit i = false := Nat.testBit_lt_two_pow (lt_of_lt_of_le hb1 (Nat.pow_le_pow_right (by decide) hi))
    simp [hi, h1, h2]
  · simp [hi]
lemma sub_split {K a1 a2 b1 b2 : Nat} (hle1 : b1 ≤ a1) (hle2 : b2 ≤ a2) :
    Nat.sub (a1 + a2 * K) (b1 + b2 * K) = Nat.sub a1 b1 + Nat.sub a2 b2 * K := by
  change (a1 + a2 * K) - (b1 + b2 * K) = (a1 - b1) + (a2 - b2) * K
  zify [hle1, hle2, show b1 + b2 * K ≤ a1 + a2 * K by exact Nat.add_le_add hle1 (Nat.mul_le_mul_right K hle2)]
  ring
lemma le_lor_right (x b : Nat) : b ≤ Nat.lor x b := by
  induction b using Nat.strongRecOn generalizing x with
  | ind b ih =>
    by_cases hb0 : b = 0
    · subst hb0; exact Nat.zero_le _
    · have hdiv : (Nat.lor x b) / 2 = Nat.lor (x / 2) (b / 2) := by
        apply Nat.eq_of_testBit_eq; intro i
        rw [← Nat.testBit_succ, testBit_lor', testBit_lor', Nat.testBit_succ, Nat.testBit_succ]
      have hmod_le : b % 2 ≤ (Nat.lor x b) % 2 := by
        rcases Nat.mod_two_eq_zero_or_one b with hbm | hbm
        · omega
        · have h0 : b.testBit 0 = true := by simp [Nat.testBit_zero, hbm]
          have h0' : (Nat.lor x b).testBit 0 = true := by rw [testBit_lor', h0, Bool.or_true]
          have hm1 : (Nat.lor x b) % 2 = 1 := by
            rw [Nat.testBit_zero] at h0'
            exact of_decide_eq_true h0'
          omega
      have hrec := ih (b / 2) (Nat.div_lt_self (Nat.pos_of_ne_zero hb0) (by decide)) (x / 2)
      omega
lemma tiles_one_le_guard (n : Nat) : tiles n 1 ≤ tiles n (Nat.shiftLeft 1 218) := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [tiles, tiles, tiles_shift_eq]
    have h1 : tiles n 1 < 2 ^ (512 * 2 ^ n) := tiles_bound n (Nat.one_lt_two_pow (by decide))
    have h2 : tiles n (Nat.shiftLeft 1 218) < 2 ^ (512 * 2 ^ n) :=
      tiles_bound n (by rw [shl_eq, one_mul]; exact Nat.pow_lt_pow_right (by decide) (by decide))
    rw [show Nat.lor (tiles n 1) (Nat.shiftLeft (tiles n 1) (512 * 2 ^ n)) =
      tiles n 1 + tiles n 1 * 2 ^ (512 * 2 ^ n) from (eq_testBit_add_pow h1).symm]
    rw [show Nat.lor (tiles n (Nat.shiftLeft 1 218)) (Nat.shiftLeft (tiles n (Nat.shiftLeft 1 218)) (512 * 2 ^ n)) =
      tiles n (Nat.shiftLeft 1 218) + tiles n (Nat.shiftLeft 1 218) * 2 ^ (512 * 2 ^ n) from
        (eq_testBit_add_pow h2).symm]
    exact Nat.add_le_add ih (Nat.mul_le_mul_right _ ih)
def firstPerLane (g _M x : Nat) : Nat :=
  let guard := tiles g (Nat.shiftLeft 1 218)
  let xg := Nat.lor x guard
  Nat.land x (Nat.xor xg (Nat.sub xg (tiles g 1)))
lemma firstPerLane_sub {g M x i} (h : Bit (firstPerLane g M x) i) : Bit x i :=
  (bit_and.mp h).1
lemma firstPerLane_split {n M1 M2 x : Nat} (hx : x < 2 ^ (512 * 2 ^ (n + 1))) :
    firstPerLane (n + 1) M1 x =
      firstPerLane n M2 (x % 2 ^ (512 * 2 ^ n)) +
      firstPerLane n M2 (x / 2 ^ (512 * 2 ^ n)) * 2 ^ (512 * 2 ^ n) := by
  set S := 512 * 2 ^ n
  let x1 := x % 2 ^ S
  let x2 := x / 2 ^ S
  have hx1 : x1 < 2 ^ S := Nat.mod_lt x (Nat.two_pow_pos S)
  have hxeq : x = x1 + x2 * 2 ^ S := by rw [Nat.add_comm, Nat.mul_comm, Nat.div_add_mod]
  have hgd : tiles n (Nat.shiftLeft 1 218) < 2 ^ S :=
    tiles_bound n (by rw [shl_eq, one_mul]; exact Nat.pow_lt_pow_right (by decide) (by decide))
  have ht1 : tiles n 1 < 2 ^ S := tiles_bound n (Nat.one_lt_two_pow (by decide))
  have hle : tiles n 1 ≤ tiles n (Nat.shiftLeft 1 218) := tiles_one_le_guard n
  have hle1 : tiles n 1 ≤ Nat.lor x1 (tiles n (Nat.shiftLeft 1 218)) := le_trans hle (le_lor_right x1 _)
  have hle2 : tiles n 1 ≤ Nat.lor x2 (tiles n (Nat.shiftLeft 1 218)) := le_trans hle (le_lor_right x2 _)
  have hxg1 : Nat.lor x1 (tiles n (Nat.shiftLeft 1 218)) < 2 ^ S := Nat.or_lt_two_pow hx1 hgd
  have hxg2 : Nat.lor x2 (tiles n (Nat.shiftLeft 1 218)) < 2 ^ S := by
    apply Nat.or_lt_two_pow _ hgd
    rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos S), ← pow_dbl]
    exact hx
  have hsub_lt : Nat.sub (Nat.lor x1 (tiles n (Nat.shiftLeft 1 218))) (tiles n 1) < 2 ^ S :=
    lt_of_le_of_lt (Nat.sub_le _ _) hxg1
  have hxor_lt : Nat.xor (Nat.lor x1 (tiles n (Nat.shiftLeft 1 218)))
      (Nat.sub (Nat.lor x1 (tiles n (Nat.shiftLeft 1 218))) (tiles n 1)) < 2 ^ S :=
    Nat.xor_lt_two_pow hxg1 hsub_lt
  unfold firstPerLane
  dsimp only
  rw [tiles, tiles, tiles_shift_eq]
  conv_lhs =>
    rw [← eq_testBit_add_pow hgd, ← eq_testBit_add_pow ht1, hxeq]
    rw [lor_split hx1 hgd, sub_split hle1 hle2, xor_split hxg1 hsub_lt, land_split hx1 hxor_lt]
lemma bit_lt_bound {a k i : Nat} (ha : a < 2 ^ k) (hb : Bit a i) : i < k := by
  by_contra h
  have := Nat.testBit_lt_two_pow (lt_of_lt_of_le ha (Nat.pow_le_pow_right (by decide) (by omega : k ≤ i)))
  rw [Bit, this] at hb
  exact Bool.noConfusion hb
lemma firstPerLane_uniq {N g M x j y z : Nat} (hN : N ≤ 512) (hx : x < 2 ^ (512 * 2 ^ g))
    (hj : j < 2 ^ g) (hy : y < N) (hz : z < N)
    (hby : AtBit j (firstPerLane g M x) y) (hbz : AtBit j (firstPerLane g M x) z) : y = z := by
  induction g generalizing x j M with
  | zero =>
    have hj0 : j = 0 := by simpa using hj
    subst hj0
    simp only [AtBit, Nat.mul_zero, Nat.zero_add] at hby hbz
    unfold firstPerLane tiles at hby hbz
    by_contra hne
    have hge : 1 ≤ Nat.lor x (Nat.shiftLeft 1 218) := by
      have : 1 ≤ Nat.shiftLeft 1 218 := by rw [shl_eq, one_mul]; exact Nat.one_le_two_pow
      exact le_trans this (le_lor_right x _)
    have hsub : ∀ i, Bit x i → Bit (Nat.lor x (Nat.shiftLeft 1 218)) i := fun i h => bit_or.mpr (Or.inl h)
    rcases lt_trichotomy y z with hyz | rfl | hzy
    · exact xor_sub_one_uniq hge hsub hyz hby hbz
    · exact hne rfl
    · exact xor_sub_one_uniq hge hsub hzy hbz hby
  | succ n ih =>
    have hx' := hx
    rw [firstPerLane_split hx'] at hby hbz
    set S := 512 * 2 ^ n
    have hlt1 : firstPerLane n 0 (x % 2 ^ S) < 2 ^ S := by
      have hm : firstPerLane n 0 (x % 2 ^ S) ≤ x % 2 ^ S := Nat.and_le_left
      exact lt_of_le_of_lt hm (Nat.mod_lt _ (Nat.two_pow_pos S))
    have hdiv : x / 2 ^ S < 2 ^ S := by
      rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos S), ← pow_dbl]
      exact hx
    rw [eq_testBit_add_pow hlt1] at hby hbz
    by_cases hjn : j < 2 ^ n
    · have hby' : Bit (firstPerLane n 0 (x % 2 ^ S)) (512 * j + y) := by
        rcases bit_or.mp hby with h1 | h2
        · exact h1
        · obtain ⟨hge, _⟩ := bit_up.mp h2
          exfalso; have := Nat.mul_le_mul_left 512 hjn; omega
      have hbz' : Bit (firstPerLane n 0 (x % 2 ^ S)) (512 * j + z) := by
        rcases bit_or.mp hbz with h1 | h2
        · exact h1
        · obtain ⟨hge, _⟩ := bit_up.mp h2
          exfalso; have := Nat.mul_le_mul_left 512 hjn; omega
      exact ih (Nat.mod_lt _ (Nat.two_pow_pos S)) hjn hby' hbz'
    · have hj2 : j - 2 ^ n < 2 ^ n := by rw [Nat.pow_succ] at hj; omega
      have hSne : S ≤ 512 * j := Nat.mul_le_mul_left 512 (by omega)
      have hle : S ≤ 512 * j + y := by omega
      have hle2 : S ≤ 512 * j + z := by omega
      have hby' : AtBit (j - 2 ^ n) (firstPerLane n 0 (x / 2 ^ S)) y := by
        rcases bit_or.mp hby with h1 | h2
        · exact False.elim (Nat.not_lt_of_le hle (bit_lt_bound hlt1 h1))
        · obtain ⟨_, hb⟩ := bit_up.mp h2
          simpa [AtBit, show 512 * j + y - S = 512 * (j - 2 ^ n) + y by rw [Nat.mul_sub_left_distrib]; omega] using hb
      have hbz' : AtBit (j - 2 ^ n) (firstPerLane n 0 (x / 2 ^ S)) z := by
        rcases bit_or.mp hbz with h1 | h2
        · exact False.elim (Nat.not_lt_of_le hle2 (bit_lt_bound hlt1 h1))
        · obtain ⟨_, hb⟩ := bit_up.mp h2
          simpa [AtBit, show 512 * j + z - S = 512 * (j - 2 ^ n) + z by rw [Nat.mul_sub_left_distrib]; omega] using hb
      exact ih hdiv hj2 hby' hbz'
lemma tiles_one_shl218_lt (n : Nat) :
    Nat.shiftLeft (tiles n 1) 218 < 2 ^ (512 * 2 ^ n) := by
  induction n with
  | zero =>
    rw [tiles, shl_eq, one_mul, Nat.pow_zero, Nat.mul_one]
    exact Nat.pow_lt_pow_right (by decide) (by decide)
  | succ n ih =>
    set S := 512 * 2 ^ n
    have h1 : tiles n 1 < 2 ^ S := tiles_bound n (Nat.one_lt_two_pow (by decide))
    rw [tiles, tiles_shift_eq]
    rw [show Nat.lor (tiles n 1) (Nat.shiftLeft (tiles n 1) S) = tiles n 1 + tiles n 1 * 2 ^ S from
      (eq_testBit_add_pow h1).symm]
    rw [shl_eq, Nat.add_mul, Nat.mul_assoc, Nat.mul_comm (2 ^ S) (2 ^ 218), ← Nat.mul_assoc,
        ← shl_eq (tiles n 1) 218, pow_dbl]
    have hprod : (tiles n 1).shiftLeft 218 + (tiles n 1).shiftLeft 218 * 2 ^ S < 2 ^ S + (2 ^ S - 1) * 2 ^ S := by
      apply Nat.add_lt_add_of_lt_of_le ih
      exact Nat.mul_le_mul_right _ (Nat.le_pred_of_lt ih)
    have hpos : 1 ≤ 2 ^ S := Nat.two_pow_pos S
    calc (tiles n 1).shiftLeft 218 + (tiles n 1).shiftLeft 218 * 2 ^ S
      _ < 2 ^ S + (2 ^ S - 1) * 2 ^ S := hprod
      _ = 2 ^ S * 2 ^ S := by rw [Nat.sub_mul, Nat.one_mul]; have := Nat.le_mul_of_pos_left (2 ^ S) hpos; omega
lemma le_of_sub_bits {a b : Nat} (h : ∀ i, Bit a i → Bit b i) : a ≤ b := by
  induction b using Nat.binaryRec generalizing a with
  | zero =>
    have ha0 : a = 0 := by
      apply Nat.eq_of_testBit_eq; intro i
      have : ¬ Bit a i := fun ha => by have := h i ha; simp [Bit] at this
      simp [Bit] at this; simp [this]
    simp [ha0]
  | bit odd b' ih =>
    have hdiv : ∀ i, Bit (a / 2) i → Bit b' i := fun i ha => by
      have ha1 : Bit a (i + 1) := by simp [Bit, Nat.testBit_succ]; exact ha
      have hb1 := h (i + 1) ha1
      have hdiv_bit : Nat.bit odd b' / 2 = b' := by
        cases odd
        · simp [Nat.bit]
        · simp [Nat.bit]; omega
      simp only [Bit, Nat.testBit_succ, hdiv_bit] at hb1
      exact hb1
    have hle : a / 2 ≤ b' := ih hdiv
    have h0 : a % 2 ≤ if odd then 1 else 0 := by
      by_cases ha0 : a % 2 = 0
      · simp [ha0]
      · have hbit0 : Bit a 0 := by simp [Bit, Nat.testBit_zero]; omega
        have hb0 := h 0 hbit0
        cases odd <;> simp [Bit, Nat.bit, Nat.testBit_zero] at hb0 ⊢ <;> omega
    have hbeq : Nat.bit odd b' = 2 * b' + if odd then 1 else 0 := by
      cases odd <;> simp [Nat.bit]
    rw [hbeq]
    omega
lemma bit_shl_sub_self : ∀ (g h j x : Nat),
    (∀ i, Bit h i → Bit (tiles g 1) i) → j < 2 ^ g → x < 218 →
    (Bit (Nat.sub (Nat.shiftLeft h 218) h) (512 * j + x) ↔ Bit h (512 * j))
  | 0, h, j, x, hh, hj, hx => by
    have hj0 : j = 0 := by simpa using hj
    subst hj0
    have hle1 : h ≤ 1 := le_of_sub_bits hh
    rcases (by omega : h = 0 ∨ h = 1) with rfl | rfl
    · simp [Bit]
    · have hsub : Nat.sub (Nat.shiftLeft 1 218) 1 = low 218 := rfl
      rw [hsub, bit_low]
      exact ⟨fun _ => by change Nat.testBit 1 0 = true; decide, fun _ => by simpa using hx⟩
  | n + 1, h, j, x, hh, hj, hx => by
    set S := 512 * 2 ^ n
    have ht1lt : tiles n 1 < 2 ^ S := tiles_bound n (Nat.one_lt_two_pow (by decide))
    have hle_tiles : h ≤ tiles (n + 1) 1 := le_of_sub_bits hh
    have ht1_lt2 : tiles (n + 1) 1 < 2 ^ (512 * 2 ^ (n + 1)) := tiles_bound (n + 1) (Nat.one_lt_two_pow (by decide))
    have hhlt : h < 2 ^ (512 * 2 ^ (n + 1)) := lt_of_le_of_lt hle_tiles ht1_lt2
    let h1 := h % 2 ^ S
    let h2 := h / 2 ^ S
    have hheq : h = h1 + h2 * 2 ^ S := by rw [Nat.add_comm, Nat.mul_comm, Nat.div_add_mod]
    have hh1_sub : ∀ i, Bit h1 i → Bit (tiles n 1) i := by
      intro i hi
      change ((h % 2 ^ S).testBit i = true) at hi
      rw [Nat.testBit_mod_two_pow] at hi
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hi
      have htile := hh i hi.2
      rw [tiles, tiles_shift_eq] at htile
      rcases bit_or.mp htile with hL | hR
      · exact hL
      · exact False.elim (Nat.not_lt_of_le (bit_up.mp hR).1 hi.1)
    have hh2_sub : ∀ i, Bit h2 i → Bit (tiles n 1) i := by
      intro i hi
      change ((h / 2 ^ S).testBit i = true) at hi
      rw [← Nat.shiftRight_eq_div_pow] at hi
      have hbi : Bit h (i + S) := bit_down.mp hi
      have htile := hh (i + S) hbi
      rw [tiles, tiles_shift_eq] at htile
      rcases bit_or.mp htile with hL | hR
      · exact False.elim (Nat.not_lt_of_le (by omega : S ≤ i + S) (bit_lt_bound ht1lt hL))
      · obtain ⟨_, hb⟩ := bit_up.mp hR
        simpa [S, show i + 512 * 2 ^ n - 512 * 2 ^ n = i by omega] using hb
    have h1le_sh : h1 ≤ Nat.shiftLeft h1 218 := by rw [shl_eq]; exact Nat.le_mul_of_pos_right _ (by decide)
    have h2le_sh : h2 ≤ Nat.shiftLeft h2 218 := by rw [shl_eq]; exact Nat.le_mul_of_pos_right _ (by decide)
    have h1sh_lt : Nat.shiftLeft h1 218 < 2 ^ S := by
      have h1le : h1 ≤ tiles n 1 := le_of_sub_bits hh1_sub
      have hmul : h1 * 2 ^ 218 ≤ tiles n 1 * 2 ^ 218 := Nat.mul_le_mul_right _ h1le
      rw [← shl_eq, ← shl_eq] at hmul
      exact lt_of_le_of_lt hmul (tiles_one_shl218_lt n)
    have hsub_eq : Nat.sub (Nat.shiftLeft h 218) h =
        Nat.sub (Nat.shiftLeft h1 218) h1 + Nat.sub (Nat.shiftLeft h2 218) h2 * 2 ^ S := by
      have hsh_eq : Nat.shiftLeft h 218 = Nat.shiftLeft h1 218 + Nat.shiftLeft h2 218 * 2 ^ S := by
        rw [hheq, shl_eq, Nat.add_mul, Nat.mul_assoc, Nat.mul_comm (2 ^ S) (2 ^ 218), ← Nat.mul_assoc,
            ← shl_eq h1 218, ← shl_eq h2 218]
      rw [hsh_eq, hheq]
      exact sub_split h1le_sh h2le_sh
    have h1sub_lt : Nat.sub (Nat.shiftLeft h1 218) h1 < 2 ^ S := lt_of_le_of_lt (Nat.sub_le _ _) h1sh_lt
    rw [hsub_eq, eq_testBit_add_pow h1sub_lt]
    by_cases hjn : j < 2 ^ n
    · have hltS : 512 * j + x < S := by omega
      have h0ltS : 512 * j < S := by omega
      have lhs_iff : Bit (Nat.lor (Nat.sub (Nat.shiftLeft h1 218) h1)
          (Nat.shiftLeft (Nat.sub (Nat.shiftLeft h2 218) h2) S)) (512 * j + x) ↔
          Bit (Nat.sub (Nat.shiftLeft h1 218) h1) (512 * j + x) := by
        rw [bit_or, bit_up]; simp [Nat.not_le_of_gt hltS]
      have rhs_iff : Bit h (512 * j) ↔ Bit h1 (512 * j) := by
        have h1lt : h1 < 2 ^ S := Nat.mod_lt _ (Nat.two_pow_pos S)
        rw [hheq, eq_testBit_add_pow h1lt, bit_or, bit_up]; simp [Nat.not_le_of_gt h0ltS]
      rw [lhs_iff, rhs_iff]
      exact bit_shl_sub_self n h1 j x hh1_sub hjn hx
    · have hj2 : j - 2 ^ n < 2 ^ n := by rw [Nat.pow_succ] at hj; omega
      have hSne : S ≤ 512 * j := Nat.mul_le_mul_left 512 (by omega)
      have hleS : S ≤ 512 * j + x := by omega
      have h0leS : S ≤ 512 * j := hSne
      have lhs_iff : Bit (Nat.lor (Nat.sub (Nat.shiftLeft h1 218) h1)
          (Nat.shiftLeft (Nat.sub (Nat.shiftLeft h2 218) h2) S)) (512 * j + x) ↔
          Bit (Nat.sub (Nat.shiftLeft h2 218) h2) (512 * (j - 2 ^ n) + x) := by
        rw [bit_or, bit_up]
        have hnone : ¬ Bit (Nat.sub (Nat.shiftLeft h1 218) h1) (512 * j + x) :=
          fun hb => Nat.not_lt_of_le hleS (bit_lt_bound h1sub_lt hb)
        simp only [hnone, false_or, hleS, true_and]
        rw [show 512 * j + x - S = 512 * (j - 2 ^ n) + x by rw [Nat.mul_sub_left_distrib]; omega]
      have rhs_iff : Bit h (512 * j) ↔ Bit h2 (512 * (j - 2 ^ n)) := by
        have h1lt : h1 < 2 ^ S := Nat.mod_lt _ (Nat.two_pow_pos S)
        rw [hheq, eq_testBit_add_pow h1lt, bit_or, bit_up]
        have hnone : ¬ Bit h1 (512 * j) := fun hb => Nat.not_lt_of_le h0leS (bit_lt_bound h1lt hb)
        simp only [hnone, false_or, h0leS, true_and]
        rw [show 512 * j - S = 512 * (j - 2 ^ n) by rw [Nat.mul_sub_left_distrib]]
      rw [lhs_iff, rhs_iff]
      exact bit_shl_sub_self n h2 (j - 2 ^ n) x hh2_sub hj2 hx
def pickMask (g M : Nat) (s : Nat × Nat) : Nat :=
  let u := Nat.land M (Nat.land (Nat.xor M s.1) (Nat.xor M s.2))
  let pool2 := gatherAcc (fun d => two15At M u s.2 d) 15 0
  let m2 := firstPerLane g M pool2
  let mu := firstPerLane g M u
  let has2 := Nat.land (diffuse 8 m2) (tiles g 1)
  let full2 := Nat.sub (Nat.shiftLeft has2 218) has2
  Nat.lor m2 (Nat.land mu (Nat.xor M full2))
lemma pickMask_sub_M {N g : Nat} (s : Nat × Nat) {i : Nat}
    (h : Bit (pickMask g (tiles g (low N)) s) i) : Bit (tiles g (low N)) i := by
  let M := tiles g (low N)
  let u := Nat.land M (Nat.land (Nat.xor M s.1) (Nat.xor M s.2))
  let pool2 := gatherAcc (fun d => two15At M u s.2 d) 15 0
  have hu_sub : ∀ k, Bit u k → Bit M k := fun _ hk => (bit_and.mp hk).1
  have hp_sub : ∀ k, Bit pool2 k → Bit M k := fun k hk =>
    hu_sub k (gatherAcc_two15_sub (fun h0 => by simp [Bit] at h0) hk)
  rcases bit_or.mp h with hm2 | hmu
  · exact hp_sub i (firstPerLane_sub hm2)
  · exact hu_sub i (firstPerLane_sub (bit_and.mp hmu).1)
lemma pickMask_props {N g : Nat} (hN : N ≤ 218) (s : Nat × Nat) :
    let M := tiles g (low N)
    let mask := pickMask g M s
    Masked N g mask ∧ mask < 2 ^ (512 * 2 ^ g) ∧
    ∀ j y z, j < 2 ^ g → y < N → z < N → AtBit j mask y → AtBit j mask z → y = z := by
  dsimp only
  let M := tiles g (low N)
  let u := Nat.land M (Nat.land (Nat.xor M s.1) (Nat.xor M s.2))
  let pool2 := gatherAcc (fun d => two15At M u s.2 d) 15 0
  let m2 := firstPerLane g M pool2
  let mu := firstPerLane g M u
  let has2 := Nat.land (diffuse 8 m2) (tiles g 1)
  let full2 := Nat.sub (Nat.shiftLeft has2 218) has2
  have hMlt : M < 2 ^ (512 * 2 ^ g) := tiles_bound g (low_lt_512 hN)
  have hu_lt : u < 2 ^ (512 * 2 ^ g) := lt_of_le_of_lt Nat.and_le_left hMlt
  have hp_le : pool2 ≤ u := le_of_sub_bits (fun _ h => gatherAcc_two15_sub (fun h0 => by simp [Bit] at h0) h)
  have hp_lt : pool2 < 2 ^ (512 * 2 ^ g) := lt_of_le_of_lt hp_le hu_lt
  have hmask_le : pickMask g M s ≤ M := le_of_sub_bits (fun _ h => pickMask_sub_M s h)
  have hmask_lt : pickMask g M s < 2 ^ (512 * 2 ^ g) := lt_of_le_of_lt hmask_le hMlt
  have hmasked : Masked N g (pickMask g M s) :=
    fun j x hj hxlo hxhi h => masked_M N g hN j x hj hxlo hxhi (pickMask_sub_M s h)
  refine ⟨hmasked, hmask_lt, fun j y z hj hy hz hby hbz => ?_⟩
  have has2_sub : ∀ i, Bit has2 i → Bit (tiles g 1) i := fun _ hi => (bit_and.mp hi).2
  by_cases hhas : Bit has2 (512 * j)
  · have hf_y : Bit full2 (512 * j + y) :=
      (bit_shl_sub_self g has2 j y has2_sub hj (by omega)).mpr hhas
    have hf_z : Bit full2 (512 * j + z) :=
      (bit_shl_sub_self g has2 j z has2_sub hj (by omega)).mpr hhas
    have hmy : AtBit j M y := (tile_bit g (low_lt_512 hN) hj (by omega)).mpr (bit_low.mpr hy)
    have hmz : AtBit j M z := (tile_bit g (low_lt_512 hN) hj (by omega)).mpr (bit_low.mpr hz)
    have hxory : ¬ Bit (Nat.xor M full2) (512 * j + y) := by
      rw [Bit, testBit_xor']
      rw [show M.testBit (512 * j + y) = true from hmy, show full2.testBit (512 * j + y) = true from hf_y]
      decide
    have hxorz : ¬ Bit (Nat.xor M full2) (512 * j + z) := by
      rw [Bit, testBit_xor']
      rw [show M.testBit (512 * j + z) = true from hmz, show full2.testBit (512 * j + z) = true from hf_z]
      decide
    have hm2y : AtBit j m2 y := (bit_or.mp hby).elim id (fun h => False.elim (hxory (bit_and.mp h).2))
    have hm2z : AtBit j m2 z := (bit_or.mp hbz).elim id (fun h => False.elim (hxorz (bit_and.mp h).2))
    exact firstPerLane_uniq (by omega) hp_lt hj hy hz hm2y hm2z
  · have hno_m2 : ∀ w < 256, ¬ Bit m2 (512 * j + w) := by
      intro w hw hm2w
      apply hhas
      apply bit_and.mpr
      refine ⟨(diffuse_bit 8 m2 (512 * j)).mpr ⟨w, by simpa using hw, hm2w⟩, ?_⟩
      exact (tile_bit g (Nat.one_lt_two_pow (by decide)) hj (by decide : 0 < 512)).mpr (by simp [Bit] : Bit 1 0)
    have hmuy : AtBit j mu y :=
      (bit_or.mp hby).elim (fun h => False.elim (hno_m2 y (by omega) h)) (fun h => (bit_and.mp h).1)
    have hmuz : AtBit j mu z :=
      (bit_or.mp hbz).elim (fun h => False.elim (hno_m2 z (by omega) h)) (fun h => (bit_and.mp h).1)
    exact firstPerLane_uniq (by omega) hu_lt hj hy hz hmuy hmuz
def splitLanes (g M : Nat) (s : Nat × Nat) : Nat × Nat :=
  let mask := pickMask g M s
  let off := Nat.shiftLeft 512 g
  (Nat.lor (Nat.lor s.1 mask) (Nat.shiftLeft s.1 off),
   Nat.lor s.2 (Nat.shiftLeft (Nat.lor s.2 mask) off))
lemma splitLanes_sound {N g : Nat} (hN : N ≤ 218) {c : Nat → Bool} {s : Nat × Nat} {j : Nat}
    (hj : j < 2 ^ g) (hs : StateOk N g j c s) (hms1 : Masked N g s.1) (hms2 : Masked N g s.2)
    (h1lt : s.1 < 2 ^ (512 * 2 ^ g)) (h2lt : s.2 < 2 ^ (512 * 2 ^ g)) :
    let sp := splitLanes g (tiles g (low N)) s
    ∃ j', (j' = j ∨ j' = j + 2 ^ g) ∧ j' < 2 ^ (g + 1) ∧ StateOk N (g + 1) j' c sp := by
  dsimp only [splitLanes]
  set M := tiles g (low N)
  set mask := pickMask g M s
  set off := 512 * 2 ^ g
  have hoff : Nat.shiftLeft 512 g = off := tiles_shift_eq g
  obtain ⟨hmask_m, hmask_lt, hmask_uniq⟩ := pickMask_props hN s
  have hs1m_lt : Nat.lor s.1 mask < 2 ^ off := Nat.or_lt_two_pow h1lt hmask_lt
  have hs2m_lt : Nat.lor s.2 mask < 2 ^ off := Nat.or_lt_two_pow h2lt hmask_lt
  have hs1'_lt : Nat.lor (Nat.lor s.1 mask) (Nat.shiftLeft s.1 (Nat.shiftLeft 512 g)) < 2 ^ (512 * 2 ^ (g + 1)) := by
    rw [hoff]
    have hexp : 512 * 2 ^ (g + 1) = off + off := by rw [Nat.pow_succ, Nat.mul_two, Nat.mul_add]
    rw [hexp]
    apply Nat.or_lt_two_pow
    · rw [Nat.pow_add]; exact lt_of_lt_of_le hs1m_lt (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _))
    · rw [Nat.pow_add, shl_eq]; exact Nat.mul_lt_mul_of_pos_right h1lt (Nat.two_pow_pos _)
  have hs2'_lt : Nat.lor s.2 (Nat.shiftLeft (Nat.lor s.2 mask) (Nat.shiftLeft 512 g)) < 2 ^ (512 * 2 ^ (g + 1)) := by
    rw [hoff]
    have hexp : 512 * 2 ^ (g + 1) = off + off := by rw [Nat.pow_succ, Nat.mul_two, Nat.mul_add]
    rw [hexp]
    apply Nat.or_lt_two_pow
    · rw [Nat.pow_add]; exact lt_of_lt_of_le h2lt (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _))
    · rw [Nat.pow_add, shl_eq]; exact Nat.mul_lt_mul_of_pos_right hs2m_lt (Nat.two_pow_pos _)
  have hm_lor : ∀ a b, Masked N g a → Masked N g b → a < 2 ^ off → b < 2 ^ off →
      Masked N (g + 1) (Nat.lor a (Nat.shiftLeft b (Nat.shiftLeft 512 g))) := by
    intro a b ha hb halt _ k x hk hxlo hxhi hkx
    rw [hoff] at hkx
    rcases bit_or.mp hkx with hL | hR
    · have hklt : k < 2 ^ g := by
        by_contra hge
        have hkle : off ≤ 512 * k := Nat.mul_le_mul_left 512 (by omega)
        exact Nat.not_lt_of_le (by omega) (bit_lt_bound halt hL)
      exact ha k x hklt hxlo hxhi hL
    · obtain ⟨hle, hbb⟩ := bit_up.mp hR
      have hkge : 2 ^ g ≤ k := by
        by_contra hlt
        have : 512 * k + x < off := by omega
        omega
      have hk' : k - 2 ^ g < 2 ^ g := by rw [Nat.pow_succ] at hk; omega
      have hsub_eq : 512 * k + x - off = 512 * (k - 2 ^ g) + x := by rw [Nat.mul_sub_left_distrib]; omega
      rw [hsub_eq] at hbb
      exact hb (k - 2 ^ g) x hk' hxlo hxhi hbb
  have hms1' : Masked N (g + 1) (Nat.lor (Nat.lor s.1 mask) (Nat.shiftLeft s.1 (Nat.shiftLeft 512 g))) :=
    hm_lor (Nat.lor s.1 mask) s.1 (masked_or hms1 hmask_m) hms1 hs1m_lt h1lt
  have hms2' : Masked N (g + 1) (Nat.lor s.2 (Nat.shiftLeft (Nat.lor s.2 mask) (Nat.shiftLeft 512 g))) :=
    hm_lor s.2 (Nat.lor s.2 mask) hms2 (masked_or hms2 hmask_m) h2lt hs2m_lt
  have h_lo_1 : ∀ x < N, AtBit j (Nat.lor (Nat.lor s.1 mask) (Nat.shiftLeft s.1 (Nat.shiftLeft 512 g))) x ↔
      AtBit j s.1 x ∨ AtBit j mask x := by
    intro x hx
    rw [hoff, AtBit, bit_or, bit_up]
    have hlt : 512 * j + x < off := by omega
    simp only [Nat.not_le_of_gt hlt, false_and, or_false, AtBit]
    exact bit_or
  have h_lo_2 : ∀ x < N, AtBit j (Nat.lor s.2 (Nat.shiftLeft (Nat.lor s.2 mask) (Nat.shiftLeft 512 g))) x ↔
      AtBit j s.2 x := by
    intro x hx
    rw [hoff, AtBit, bit_or, bit_up]
    have hlt : 512 * j + x < off := by omega
    simp [Nat.not_le_of_gt hlt, AtBit]
  have h_hi_1 : ∀ x < N, AtBit (j + 2 ^ g) (Nat.lor (Nat.lor s.1 mask) (Nat.shiftLeft s.1 (Nat.shiftLeft 512 g))) x ↔
      AtBit j s.1 x := by
    intro x hx
    rw [hoff, AtBit, bit_or, bit_up]
    have hle : off ≤ 512 * (j + 2 ^ g) + x := by rw [Nat.mul_add]; omega
    have hnone : ¬ Bit (Nat.lor s.1 mask) (512 * (j + 2 ^ g) + x) :=
      fun hb => Nat.not_lt_of_le hle (bit_lt_bound hs1m_lt hb)
    simp only [hnone, false_or, hle, true_and]
    rw [show 512 * (j + 2 ^ g) + x - off = 512 * j + x by rw [Nat.mul_add]; omega]
    rfl
  have h_hi_2 : ∀ x < N, AtBit (j + 2 ^ g) (Nat.lor s.2 (Nat.shiftLeft (Nat.lor s.2 mask) (Nat.shiftLeft 512 g))) x ↔
      AtBit j s.2 x ∨ AtBit j mask x := by
    intro x hx
    rw [hoff, AtBit, bit_or, bit_up]
    have hle : off ≤ 512 * (j + 2 ^ g) + x := by rw [Nat.mul_add]; omega
    have hnone : ¬ Bit s.2 (512 * (j + 2 ^ g) + x) :=
      fun hb => Nat.not_lt_of_le hle (bit_lt_bound h2lt hb)
    simp only [hnone, false_or, hle, true_and]
    rw [show 512 * (j + 2 ^ g) + x - off = 512 * j + x by rw [Nat.mul_add]; omega]
    exact bit_or
  rcases hs with ⟨fr, fb, _, _, _, _⟩
  by_cases hex : ∃ p < N, AtBit j mask p
  · obtain ⟨p, hp, hmp⟩ := hex
    cases hcp : c p with
    | true =>
      refine ⟨j, Or.inl rfl, lt_of_lt_of_le hj (by rw [Nat.pow_succ]; omega), ?_, ?_, hms1', hms2', hs1'_lt, hs2'_lt⟩
      · intro x hx hx1
        rcases (h_lo_1 x hx).mp hx1 with hs1x | hmx
        · exact fr x hx hs1x
        · rw [hmask_uniq j x p hj hx hp hmx hmp]; exact hcp
      · intro x hx hx2
        exact fb x hx ((h_lo_2 x hx).mp hx2)
    | false =>
      refine ⟨j + 2 ^ g, Or.inr rfl, by rw [Nat.pow_succ, Nat.mul_two]; omega, ?_, ?_, hms1', hms2', hs1'_lt, hs2'_lt⟩
      · intro x hx hx1
        exact fr x hx ((h_hi_1 x hx).mp hx1)
      · intro x hx hx2
        rcases (h_hi_2 x hx).mp hx2 with hs2x | hmx
        · exact fb x hx hs2x
        · rw [hmask_uniq j x p hj hx hp hmx hmp]; exact hcp
  · refine ⟨j, Or.inl rfl, lt_of_lt_of_le hj (by rw [Nat.pow_succ]; omega), ?_, ?_, hms1', hms2', hs1'_lt, hs2'_lt⟩
    · intro x hx hx1
      rcases (h_lo_1 x hx).mp hx1 with hs1x | hmx
      · exact fr x hx hs1x
      · exact False.elim (hex ⟨x, hx, hmx⟩)
    · intro x hx hx2
      exact fb x hx ((h_lo_2 x hx).mp hx2)
structure Block where
  size : Nat
  red : Nat
  blue : Nat
  tailCode : Nat
def leaf (s : Nat × Nat) (next : Nat) : Block := ⟨1, s.1, s.2, next⟩
def collect : Nat → Nat → (Nat × Nat) → Block
  | 0, code, s => leaf s code
  | h + 1, code, s =>
    match Nat.beq (Nat.land code 1) 0 with
    | true => leaf s (Nat.shiftRight code 1)
    | false =>
      let p := Nat.land (Nat.shiftRight code 1) 255
      let bit := Nat.shiftLeft 1 p
      let l := collect h (Nat.shiftRight code 9) (Nat.lor s.1 bit, s.2)
      let r := collect h l.tailCode (s.1, Nat.lor s.2 bit)
      let off := Nat.mul 512 l.size
      ⟨Nat.add l.size r.size, joinBits off l.red r.red,
        joinBits off l.blue r.blue, r.tailCode⟩
lemma collect_cover {N : Nat} (hN : N ≤ 218) {c : Nat → Bool} :
    ∀ h code (s : Nat × Nat), Fact N c true 0 s.1 → Fact N c false 0 s.2 →
      0 < (collect h code s).size ∧
      ∃ j < (collect h code s).size, Fact N c true j (collect h code s).red ∧ Fact N c false j (collect h code s).blue
  | 0, code, s, fr, fb => by
    simp only [collect, leaf]
    exact ⟨by decide, 0, by decide, fr, fb⟩
  | h + 1, code, s, fr, fb => by
    rw [collect]
    cases hb0 : Nat.beq (Nat.land code 1) 0
    · dsimp only
      let p := Nat.land (Nat.shiftRight code 1) 255
      let bit := Nat.shiftLeft 1 p
      have hbit_uniq : ∀ x, Bit bit x → x = p := by
        intro x hx
        obtain ⟨hle, hb1⟩ := bit_up.mp hx
        have : x - p = 0 := by
          cases hd : x - p with
          | zero => rfl
          | succ m =>
            have hb1' : Nat.testBit 1 (m + 1) = true := by simpa [Bit, hd] using hb1
            simp [Nat.testBit_succ] at hb1'
        omega
      let l := collect h (Nat.shiftRight code 9) (Nat.lor s.1 bit, s.2)
      let r := collect h l.tailCode (s.1, Nat.lor s.2 bit)
      cases hcp : c p with
      | true =>
        have fr' : Fact N c true 0 (Nat.lor s.1 bit) := fun x hx h' =>
          (bit_or.mp h').elim (fr x hx) (fun hb => by rw [hbit_uniq x (by simpa using hb)]; exact hcp)
        rcases collect_cover hN h (Nat.shiftRight code 9) (Nat.lor s.1 bit, s.2) fr' fb with
          ⟨hlpos, j, hj, hfrj, hfbj⟩
        refine ⟨Nat.add_pos_left hlpos _, j, lt_of_lt_of_le hj (Nat.le_add_right _ _), ?_, ?_⟩
        · intro x hx hrx
          have hlt : 512 * j + x < 512 * l.size := by dsimp only [l] at *; omega
          exact hfrj x hx ((join_lo hlt).mp hrx)
        · intro x hx hbx
          have hlt : 512 * j + x < 512 * l.size := by dsimp only [l] at *; omega
          exact hfbj x hx ((join_lo hlt).mp hbx)
      | false =>
        have fb' : Fact N c false 0 (Nat.lor s.2 bit) := fun x hx h' =>
          (bit_or.mp h').elim (fb x hx) (fun hb => by rw [hbit_uniq x (by simpa using hb)]; exact hcp)
        rcases collect_cover hN h l.tailCode (s.1, Nat.lor s.2 bit) fr fb' with
          ⟨hrpos, j, hj, hfrj, hfbj⟩
        refine ⟨Nat.add_pos_right _ hrpos, l.size + j, Nat.add_lt_add_left hj l.size, ?_, ?_⟩
        · intro x hx hrx
          have hle : 512 * l.size ≤ 512 * (l.size + j) + x := by rw [Nat.mul_add]; omega
          have hsub : 512 * (l.size + j) + x - 512 * l.size = 512 * j + x := by rw [Nat.mul_add]; omega
          have := (join_hi hle).mp hrx
          rw [hsub] at this
          exact hfrj x hx this
        · intro x hx hbx
          have hle : 512 * l.size ≤ 512 * (l.size + j) + x := by rw [Nat.mul_add]; omega
          have hsub : 512 * (l.size + j) + x - 512 * l.size = 512 * j + x := by rw [Nat.mul_add]; omega
          have := (join_hi hle).mp hbx
          rw [hsub] at this
          exact hfbj x hx this
    · dsimp only [leaf]
      exact ⟨by decide, 0, by decide, fr, fb⟩
def ClosedState (N : Nat) (s : Nat × Nat) : Prop :=
  ∀ c : Nat → Bool, ¬ Goal N c → Fact N c true 0 s.1 → Fact N c false 0 s.2 → False
lemma active_step {off a j k : Nat} (hk : j = k ∨ j = k + off)
    (h1 : Bit a (512 * k)) :
    Bit (Nat.lor a (Nat.shiftLeft a (512 * off))) (512 * j) := by
  rw [bit_or, bit_up]
  rcases hk with rfl | rfl
  · exact Or.inl h1
  · refine Or.inr ⟨by rw [Nat.mul_add]; omega, ?_⟩
    rwa [show 512 * (k + off) - 512 * off = 512 * k by rw [Nat.mul_add]; omega]
lemma branch {N : Nat} {s : Nat × Nat} (p : Nat)
    (h1 : ClosedState N (Nat.lor s.1 (Nat.shiftLeft 1 p), s.2))
    (h2 : ClosedState N (s.1, Nat.lor s.2 (Nat.shiftLeft 1 p))) :
    ClosedState N s := by
  intro c hn fr fb
  have hbit_uniq : ∀ x, Bit (Nat.shiftLeft 1 p) x → x = p := by
    intro x hx
    obtain ⟨hle, hb1⟩ := bit_up.mp hx
    have : x - p = 0 := by
      cases hd : x - p with
      | zero => rfl
      | succ m =>
        have hb1' : Nat.testBit 1 (m + 1) = true := by simpa [Bit, hd] using hb1
        simp [Nat.testBit_succ] at hb1'
    omega
  cases hcp : c p with
  | true =>
    exact h1 c hn (fun x hx h => (bit_or.mp h).elim (fr x hx) (fun hp => by rw [hbit_uniq x (by simpa using hp)]; exact hcp)) fb
  | false =>
    exact h2 c hn fr (fun x hx h => (bit_or.mp h).elim (fb x hx) (fun hp => by rw [hbit_uniq x (by simpa using hp)]; exact hcp))

lemma br {s : Nat × Nat} (p : Nat)
    (h1 : ClosedState 218 (Nat.lor s.1 (Nat.shiftLeft 1 p), s.2))
    (h2 : ClosedState 218 (s.1, Nat.lor s.2 (Nat.shiftLeft 1 p))) :
    ClosedState 218 s :=
  branch p h1 h2
lemma closed_to (p : Nat) (hp : p < 217) (xr xb : List Nat) (hlt : ∀ q ∈ xr ++ xb, q < 217) {r_init b_init : Nat}
    (hr_bits : ∀ x : Fin 218, Bit r_init x.val → x.val = 108 ∨ x.val = p ∨ x.val = 217 ∨ x.val ∈ xr)
    (hb_bits : ∀ x : Fin 218, Bit b_init x.val → (108 < x.val ∧ x.val < p) ∨ x.val ∈ xb)
    (hclosed : ClosedState 218 (r_init, b_init))
    (r : Fin 217 → Bool) (hr108 : r 108 = true) (hrp : r (Fin.ofNat 217 p) = true)
    (hmid : ∀ i : Fin 217, 108 < i.val → i.val < p → r i = false)
    (hxr : ∀ q ∈ xr, r (Fin.ofNat 217 q) = true) (hxb : ∀ q ∈ xb, r (Fin.ofNat 217 q) = false)
    (h3 : ∀ a d : Fin 217, 0 < d.val → a.val + 2 * d.val < 217 →
      ¬ ∀ t : Fin 3, r (Fin.ofNat 217 (a.val + t.val * d.val)) = true)
    (h15 : ∀ a d : Fin 217, 0 < d.val → a.val + 14 * d.val < 217 →
      ¬ ∀ t : Fin 15, r (Fin.ofNat 217 (a.val + t.val * d.val)) = false) :
    ∃ d : Fin 109, 0 < d.val ∧ ∀ t : Fin 2,
      r (Fin.ofNat 217 (217 - (2 - t.val) * d.val)) = true := by
  by_contra hno
  let c : Nat → Bool := fun x => if hx : x < 217 then r ⟨x, hx⟩ else true
  have hn : ¬ Goal 218 c := by
    rintro ⟨b, a, d, hd, hbd, hap⟩
    cases b with
    | true =>
      have hbd2 : a + 2 * d < 218 := by simpa using hbd
      by_cases hlt217 : a + 2 * d < 217
      · apply h3 ⟨a, by omega⟩ ⟨d, by omega⟩ hd hlt217
        intro t
        have ht : t.val ≤ 2 := by omega
        have hct := hap ⟨t.val, by omega⟩ ht
        have hlt : a + t.val * d < 217 := by
          have : t.val * d ≤ 2 * d := Nat.mul_le_mul_right d ht
          omega
        simpa [c, hlt, Fin.ofNat, Nat.mod_eq_of_lt hlt] using hct
      · have heq217 : a + 2 * d = 217 := by omega
        have hd109 : d < 109 := by omega
        apply hno
        refine ⟨⟨d, hd109⟩, hd, fun t => ?_⟩
        have ht2 : t.val < 2 := t.isLt
        have hct := hap ⟨t.val, by omega⟩ (by dsimp only; exact Nat.le_of_lt ht2)
        have hlt : a + t.val * d < 217 := by
          have : t.val * d < 2 * d := Nat.mul_lt_mul_of_pos_right ht2 hd
          omega
        have hsub : 217 - (2 - t.val) * d = a + t.val * d := by
          have hmul : (2 - t.val) * d = 2 * d - t.val * d := Nat.sub_mul 2 t.val d
          have htle : t.val * d ≤ 2 * d := Nat.mul_le_mul_right d (by omega)
          omega
        rw [hsub]
        simpa [c, hlt, Fin.ofNat, Nat.mod_eq_of_lt hlt] using hct
    | false =>
      have hbd' : a + 14 * d < 218 := by simpa using hbd
      have hne217 : a + 14 * d ≠ 217 := by
        intro heq
        have hct := hap ⟨14, by decide⟩ (by decide)
        dsimp only at hct
        rw [heq] at hct
        simp [c] at hct
      have hlt217 : a + 14 * d < 217 := by omega
      apply h15 ⟨a, by omega⟩ ⟨d, by omega⟩ hd hlt217
      intro t
      have ht : t.val ≤ 14 := by omega
      have hct := hap t ht
      have hlt : a + t.val * d < 217 := by
        have : t.val * d ≤ 14 * d := Nat.mul_le_mul_right d ht
        omega
      simpa [c, hlt, Fin.ofNat, Nat.mod_eq_of_lt hlt] using hct
  apply hclosed c hn
  · intro x hx hbx
    rcases hr_bits ⟨x, hx⟩ (by simpa [AtBit] using hbx) with h108 | hxp | h217 | hxm
    · dsimp only at h108; subst h108; exact hr108
    · dsimp only at hxp; subst hxp
      have hidx : Fin.ofNat 217 x = ⟨x, hp⟩ := Fin.ext (Nat.mod_eq_of_lt hp)
      simp only [c, hp, dite_true]
      rw [← hidx]; exact hrp
    · dsimp only at h217; subst h217; simp [c]
    · dsimp only at hxm
      have hx7 : x < 217 := hlt x (List.mem_append_left _ hxm)
      have hidx : Fin.ofNat 217 x = ⟨x, hx7⟩ := Fin.ext (Nat.mod_eq_of_lt hx7)
      simp only [c, hx7, dite_true]
      rw [← hidx]; exact hxr x hxm
  · intro x hx hbx
    rcases hb_bits ⟨x, hx⟩ (by simpa [AtBit] using hbx) with ⟨hlo, hhi⟩ | hxm
    · dsimp only at hlo hhi
      simp only [c, show x < 217 by omega, dite_true]
      exact hmid ⟨x, by omega⟩ hlo hhi
    · dsimp only at hxm
      have hx7 : x < 217 := hlt x (List.mem_append_right _ hxm)
      have hidx : Fin.ofNat 217 x = ⟨x, hx7⟩ := Fin.ext (Nat.mod_eq_of_lt hx7)
      simp only [c, hx7, dite_true]
      rw [← hidx]; exact hxb x hxm




def compactSlices : Nat → Nat → Nat → Nat → Block
  | 0, a, r, b =>
    if Nat.testBit a 0 then ⟨1, r &&& low 218, b &&& low 218, 0⟩ else ⟨0,0,0,0⟩
  | g+1, a, r, b =>
    if a = 0 then ⟨0,0,0,0⟩ else
    let w := 512 <<< g
    let l := compactSlices g (a &&& low w) r b
    let h := compactSlices g (a >>> w) (r >>> w) (b >>> w)
    let off := 512*l.size
    ⟨l.size + h.size, joinBits off l.red h.red, joinBits off l.blue h.blue, 0⟩

private theorem fact_shift {N : Nat} {c : Nat → Bool} {v : Bool} {j l a : Nat}
    (h : Fact N c v (l+j) a) : Fact N c v j (a >>> (512*l)) := by
  intro x hx hb
  apply h x hx
  have hb' := bit_down.mp hb
  change Bit a (512*(l+j)+x)
  rwa [Nat.mul_add, show 512*l+512*j+x = (512*j+x)+512*l by omega]

private theorem left_join_fact {N j size : Nat} (hN : N ≤ 218) {c : Nat → Bool}
    {v : Bool} {a b : Nat} (hj : j < size) (h : Fact N c v j a) :
    Fact N c v j (joinBits (512*size) a b) := by
  intro x hx hb
  exact h x hx ((join_lo (by omega : 512*j+x < 512*size)).mp hb)

private theorem right_join_fact {N j size : Nat} {c : Nat → Bool}
    {v : Bool} {a b : Nat} (h : Fact N c v j b) :
    Fact N c v (size+j) (joinBits (512*size) a b) := by
  intro x hx hb
  have hle : 512*size ≤ 512*(size+j)+x := by rw [Nat.mul_add]; omega
  have t := (join_hi hle).mp hb
  rw [show 512*(size+j)+x-512*size = 512*j+x by rw [Nat.mul_add]; omega] at t
  exact h x hx t

theorem compactSlices_cover {N : Nat} (hN : N ≤ 218) {c : Nat → Bool}
    (g a r b j : Nat) (hj : j < 2^g) (ha : Bit a (512*j))
    (hr : Fact N c true j r) (hb : Fact N c false j b) :
    let o := compactSlices g a r b
    ∃ u < o.size, Fact N c true u o.red ∧ Fact N c false u o.blue := by
  induction g generalizing a r b j with
  | zero =>
    have hj0 : j = 0 := by simpa using hj
    subst j
    have ha' : a.testBit 0 = true := by simpa [Bit] using ha
    simp only [compactSlices, ha', ite_true]
    exact ⟨0,by decide,fact_and_left hr,fact_and_left hb⟩
  | succ g ih =>
    have hne : a ≠ 0 := by intro h; subst a; simpa [Bit] using ha
    simp only [compactSlices, if_neg hne, Nat.shiftLeft_eq]
    let w := 512*2^g
    let l := compactSlices g (a &&& low w) r b
    let h := compactSlices g (a >>> w) (r >>> w) (b >>> w)
    change ∃ u < l.size+h.size, Fact N c true u (joinBits (512*l.size) l.red h.red) ∧
       Fact N c false u (joinBits (512*l.size) l.blue h.blue)
    by_cases hlo : j < 2^g
    · have ha' : Bit (a &&& low w) (512*j) := bit_and.mpr ⟨ha,bit_low.mpr (by dsimp [w]; omega)⟩
      obtain ⟨u,hu,hur,hub⟩ := ih (a &&& low w) r b j hlo ha' hr hb
      have hu' : u < l.size := hu
      exact ⟨u,lt_of_lt_of_le hu' (Nat.le_add_right _ _),left_join_fact hN hu hur,left_join_fact hN hu hub⟩
    · let u := j-2^g
      have hju : j = 2^g+u := by dsimp [u]; omega
      have hu : u < 2^g := by rw [Nat.pow_succ] at hj; omega
      have ha' : Bit (a >>> w) (512*u) := by
        apply bit_down.mpr
        simpa only [hju,Nat.mul_add,w,Nat.add_comm (512*2^g) (512*u)] using ha
      have hr' : Fact N c true u (r >>> w) := fact_shift (hju ▸ hr)
      have hb' : Fact N c false u (b >>> w) := fact_shift (hju ▸ hb)
      obtain ⟨v,hv,hvr,hvb⟩ := ih (a >>> w) (r >>> w) (b >>> w) u hu ha' hr' hb'
      have hv' : v < h.size := hv
      exact ⟨l.size+v,Nat.add_lt_add_left hv' _,right_join_fact hvr,right_join_fact hvb⟩

structure Trimmed where
  g : Nat
  size : Nat
  state : Nat × Nat

def laneFlags (g size : Nat) := tiles g 1 &&& low (512*size)

def compactAfter (N g active : Nat) (s : Nat × Nat) : Trimmed :=
  let clash := diffuse 9 (s.1 &&& s.2 &&& tiles g (low N))
  let live := active ^^^ (active &&& clash)
  let o := compactSlices g live s.1 s.2
  let width := Nat.clog 2 o.size
  let M := tiles width (low N)
  ⟨width, o.size, (o.red &&& M, o.blue &&& M)⟩

def compactRounds (N : Nat) : Nat → Trimmed → Trimmed
  | 0, p => p
  | n+1, p =>
    if p.size = 0 then p
    else
      let g := p.g
      let t := step (tiles g (low N)) p.state
      compactRounds N n (compactAfter N g (laneFlags g p.size) t)

def enterCompact (N g a : Nat) (s : Nat × Nat) : Nat → Trimmed
  | 0 => compactAfter N g a s
  | r+1 => compactRounds N r (compactAfter N g a (step (tiles g (low N)) s))

def endCompact (N : Nat) : List Nat → Trimmed → Bool
  | [], p => p.size == 0
  | r::rs, p =>
    if p.size = 0 then true else
      let g := p.g
      let a := laneFlags g p.size
      let ax := a ||| (a <<< (512 <<< g))
      let s := splitLanes g (tiles g (low N)) p.state
      endCompact N rs (enterCompact N (g+1) ax s r)

def rejectCompact (N g r0 : Nat) (rs : List Nat) (h code : Nat) (s : Nat × Nat) : Bool :=
  let z := collect (h+1) code s
  let M := tiles g (low N)
  if z.size ≤ 2^g then
    endCompact N rs (enterCompact N g (laneFlags g z.size) (z.red &&& M, z.blue &&& M) r0)
  else false

def HasLane (N : Nat) (c : Nat → Bool) (p : Trimmed) : Prop :=
  ∃ j < p.size, j < 2^p.g ∧ StateOk N p.g j c p.state

private lemma laneFlags_bit {g j n : Nat} (hg : j < 2^g) (hn : j < n) :
    Bit (laneFlags g n) (512*j) := by
  refine bit_and.mpr ⟨?_,bit_low.mpr (by omega)⟩
  exact (@tile_bit g 1 j 0 (low_lt_512 (N := 1) (by decide)) hg (by decide)).mpr rfl

theorem compactAfter_hasLane {N : Nat} (hN : N ≤ 218) {g j a : Nat} {s : Nat × Nat}
    {c : Nat → Bool} (hj : j < 2^g) (ha : Bit a (512*j)) (hs : StateOk N g j c s) :
    HasLane N c (compactAfter N g a s) := by
  let cl := s.1 &&& s.2 &&& tiles g (low N)
  have hn : ¬Bit (diffuse 9 cl) (512*j) := by
    intro hc
    obtain ⟨x,hx,h⟩ := (diffuse_bit 9 cl (512*j)).mp hc
    obtain ⟨hrb,hm⟩ := bit_and.mp h
    have hxN := bit_low.mp ((tile_bit g (low_lt_512 hN) hj (by simpa using hx)).mp hm)
    exact Bool.noConfusion ((hs.1 x hxN (bit_and.mp hrb).1).symm.trans (hs.2.1 x hxN (bit_and.mp hrb).2))
  let live := a ^^^ (a &&& diffuse 9 cl)
  have hAl : Bit live (512*j) := by
    have hn' : (diffuse 9 cl).testBit (512*j) = false := Bool.eq_false_iff.mpr hn
    change (a ^^^ (a &&& diffuse 9 cl)).testBit (512*j) = true
    have ha' : a.testBit (512*j) = true := ha
    simp [Nat.testBit_xor,Nat.testBit_and,ha',hn']
  let o := compactSlices g live s.1 s.2
  obtain ⟨u,hu,hr,hb⟩ := compactSlices_cover hN g live s.1 s.2 j hj hAl hs.1 hs.2.1
  have huo : u < o.size := hu
  have hpow : o.size ≤ 2 ^ Nat.clog 2 o.size := Nat.le_pow_clog (by decide) _
  let M := tiles (Nat.clog 2 o.size) (low N)
  have hlt : M < 2^(512*2^(Nat.clog 2 o.size)) := tiles_bound _ (low_lt_512 hN)
  refine ⟨u,huo,huo.trans_le hpow,?_,?_,?_,?_,?_,?_⟩
  · exact fact_and_left hr
  · exact fact_and_left hb
  · exact masked_and_M hN
  · exact masked_and_M hN
  · exact land_lt_of_lt hlt
  · exact land_lt_of_lt hlt

private lemma compactRounds_hasLane {N : Nat} (hN : N ≤ 218) {c : Nat → Bool} (hc : ¬Goal N c)
    (n : Nat) {p : Trimmed} (hp : HasLane N c p) : HasLane N c (compactRounds N n p) := by
  induction n generalizing p with
  | zero => exact hp
  | succ n ih =>
    obtain ⟨j,hj,hg,hs⟩ := hp
    have hn0 : p.size ≠ 0 := by omega
    rw [compactRounds,if_neg hn0]
    exact ih (compactAfter_hasLane hN hg (laneFlags_bit hg hj) (step_sound hN hg hc hs))

private lemma enterCompact_hasLane {N : Nat} (hN : N ≤ 218) {c : Nat → Bool} (hc : ¬Goal N c)
    {g a j : Nat} {s : Nat × Nat} (hj : j < 2^g) (ha : Bit a (512*j)) (hs : StateOk N g j c s)
    (r : Nat) : HasLane N c (enterCompact N g a s r) := by
  cases r with
  | zero => exact compactAfter_hasLane hN hj ha hs
  | succ r => exact compactRounds_hasLane hN hc r (compactAfter_hasLane hN hj ha (step_sound hN hj hc hs))

private lemma extendedFlags {j j' g a : Nat} (hj : j' = j ∨ j' = j+2^g) (ha : Bit a (512*j)) :
    Bit (a ||| (a <<< (512 <<< g))) (512*j') := by
  rw [show 512 <<< g = 512*2^g from Nat.shiftLeft_eq _ _]
  rcases hj with rfl | rfl
  · exact bit_or.mpr (Or.inl ha)
  · apply bit_or.mpr
    right
    apply bit_up.mpr
    constructor
    · rw [Nat.mul_add]; omega
    · rwa [Nat.mul_add,Nat.add_sub_cancel]

private lemma endCompact_false {N : Nat} (hN : N ≤ 218) {c : Nat → Bool} (hc : ¬Goal N c)
    (rs : List Nat) {p : Trimmed} (hp : HasLane N c p) : endCompact N rs p = false := by
  induction rs generalizing p with
  | nil =>
    obtain ⟨j,hj,_,_⟩ := hp
    simp [endCompact,show p.size ≠ 0 by omega]
  | cons r rs ih =>
    obtain ⟨j,hj,hg,hs⟩ := hp
    rw [endCompact,if_neg (by omega : p.size ≠ 0)]
    obtain ⟨j',hjj,hg',hs'⟩ := splitLanes_sound hN hg hs hs.2.2.1 hs.2.2.2.1 hs.2.2.2.2.1 hs.2.2.2.2.2
    exact ih (enterCompact_hasLane hN hc hg' (extendedFlags hjj (laneFlags_bit hg hj)) hs' r)

theorem rejectCompact_sound {N : Nat} (hN : N ≤ 218) {g r0 h code : Nat} {rs : List Nat}
    {s : Nat × Nat} (hchk : rejectCompact N g r0 rs h code s = true) : ClosedState N s := by
  intro c hn fr fb
  let z := collect (h+1) code s
  unfold rejectCompact at hchk
  dsimp only at hchk
  split at hchk
  · rename_i hz
    obtain ⟨_,j,hj,hr,hb⟩ := collect_cover hN (h+1) code s fr fb
    have hjg : j < 2^g := hj.trans_le hz
    let M := tiles g (low N)
    have hl : M < 2^(512*2^g) := tiles_bound _ (low_lt_512 hN)
    have hs : StateOk N g j c (z.red &&& M,z.blue &&& M) :=
      ⟨fact_and_left hr,fact_and_left hb,masked_and_M hN,masked_and_M hN,land_lt_of_lt hl,land_lt_of_lt hl⟩
    exact Bool.noConfusion ((endCompact_false hN hn rs (enterCompact_hasLane hN hn hjg (laneFlags_bit hjg hj) hs r0)).symm.trans hchk)
  · contradiction

lemma k (g h c : Nat) {s : Nat × Nat}
    (hk : rejectCompact 218 g 4 [3, 3, 3, 6] h c s = true := by decide +kernel) : ClosedState 218 s :=
  rejectCompact_sound (by decide) hk

def rootR109 : Nat := 0x2000000000000000000000800003000000000000000000000000000

lemma r_bits109 : ∀ x : Fin 218, Bit rootR109 x.val →
    x.val = 108 ∨ x.val = 109 ∨ x.val = 217 ∨ x.val ∈ ([131] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

lemma b_bits109 : ∀ x : Fin 218, Bit 0 x.val →
    (108 < x.val ∧ x.val < 109) ∨ x.val ∈ ([] : List Nat) := by
  dsimp only [Bit]
  decide +kernel

lemma endpoint109 (hc : ClosedState 218 (rootR109, 0)) :
    OMA.R_Green14_W_3_15_R1_H1_R1_H2_R1_H1_R1_H1_R1.H1 := by
  intro r h108 h109 hmid h131 h3 h15
  exact closed_to 109 (by decide) [131] [] (by decide) r_bits109 b_bits109 hc
    r h108 h109 hmid (by simpa only [List.mem_singleton, forall_eq] using h131)
    (by simp) h3 h15

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem wholeCase : ClosedState 218 (0x2000000000000000000000800003000000000000000000000000000, 0x0) :=
(br 71
(br 130
(br 143
(br 114
(k 6 13 0x29cafd141bcbb1868276a9216643d054da7a2f2d0b342e828ba932b27e10b2ccfa4eae451a8519a0a2e53d4f1d0735de8286a3a8a8f79eb846985d9a74b3cd43969418da56ff)
(br 135
(k 6 10 0x54cf325234ea69f8bb959c6c31a25b67ea598acd29e718f71d2d3a993da5c7476941959c6e12a65d8c63e4bb37d1b3b53f599e73b)
(br 138
(k 6 10 0x30cfb3fcf3384748f32daa352ce19f93f2edbe3b501326373b1864fda63a6365dcac749013ce3a52dff2d)
(br 123
(k 6 9 0x16e325674b2a6539e66f13e4ee96cda0c17260c7496b24f3b9a8c52ca36492d95bec9e8be969f65de5653e9652d36d3)
(br 141
(k 7 14 0x4b45da56e91f2e33b4e70e2186bb186c92db2b4a92b4a55f5394b808c94b64af514d49553566024052b7492b7692b73ae430e524adf2769c673b34586029e9c67694195b8494aa65c52b748c327dce70bfc7c8a4a44ed2ecf53feaa3e592545195ae033b)
(k 7 15 0x17142ca093e749f67ca1a64d2c50d0b8e99266a033f3cc55c4fd3e86d0c39cac1cd0f4b7a9fe30dd2719e6bb045e97833ed463ed8671b1c4e8b8a1b4b1872b7a9fe09f4b739f64ade6d31ea52e023a576649f6df))))))
(br 140
(br 148
(k 6 11 0xa29519da6efd06b2e8df8e9920858e9925d759773f0bf2ccba3995f4fd761ceaa30593150e6526c6a79769f8fd64c6c668eb64875cfe3af722af3)
(br 146
(k 6 14 0x13f13e186304a9599395c9da932a66b1726198aa70b9239394197ebb9fbac6f939166e39fa6ea5bf454d3d9f85cce4bb769fa405c6a49cf1b0fb2c76b9fa36f7)
(br 155
(br 123
(k 5 9 0x1511434107e6793eb5a2c53d0e5053ea71635c99aa89d6ed23adf28ad1)
(k 7 14 0x435013cc45e96898b1c5cc3504b1bb5d617a598cda8dc459e1459c34c16fce4748b5aa71d5448e98247682669db392a6a0c045fb25d614e76bac6731ca9a82a372cfcb19432836328339515d6638a76f953346971523a3a6964754b23b3b6fa26fd0c329eed0df8539d0d29f499c93f526026495f50d13728a4aa2a0b0693b1a771b))
(k 7 13 0x1172a2a9cfc6f9cefd14e71a2e7389fd3c9fd045cc5dca2a76f67d3f3fdd63a48bbad8629ca9ae4b338dee44c86a9dbe2e428cde699cea70e938ebe54da673b0c59a0289b7ca794f5157b4109da9e54a7a6f5c8ca7493b538b973bb63739))))
(br 139
(br 149
(k 6 12 0xbb31c30c7f29d5b759fa2cc9350449b0e364b5634051b394fd226ed5d9631eac363d7c9c8eb9eab6ff0a963a163d576cf)
(br 146
(k 6 12 0x1511fac33550b2a22a33f759c6739377ec744ddbe5393f7597253dce3ad3b769c64edf7392a2769c64eca5cfdd6bb0c1ac69bc74c342c37b8e3701)
(br 150
(k 7 16 0xc730ca319eb30e35b99eaf9fa859cc6a98673d3c85c343a4c5468b9a08b97395f1c6c75dd863ae173914220ca7d6d13a08bcbd4ff3ace33a4fd216a11d27eb46925b47ab44b6b16a22e4e99cc745097271911548e35b99e5fb946287117ea9315ea6f9fa729c6c902ce449ece67e35439d05394767631459963a0bd47abfcfd39696bb)
(k 7 13 0xf54fce72e74f3f4eb12689b7c758eb6293f1fb4f59d3b7494b50ce19e9493254328650d49469935f1ca235d20f9934b2765bd5fa794b57e923867a6f146e78dce430c73bb4beba4b39c8c3456023d4fd6490b50dca42ca7b22c0cfc8dcf4b7ac6a1a9aad9638aa8b412c614dfaa28b7759638ad248596e6fa2aa19cea29c3012e242e1ac290d3a6c69ece63b37))))
(br 146
(br 135
(k 7 15 0x4ad72b72fc529e6709ce3ac4db4ca938454bb4c718ef35c91310a35552eb1133aea686b7d6637d7e93172296e7314d13cd6e0fcdf3f4ed5997e7f1523cd6e475c253da627cd36284f9327934d662dc4fb35a2f72562a4c52ddd67ea0216643cfde6bb0a930cb32ee7e0de80cfce7a9a1ae3)
(br 117
(k 7 12 0x11b0f280941102b725464aa6da2dcc130ca5aeea25245c94e4756f4b202a8992a94e5a619a52acc69ae5c2204bb34d39272951a61a6025089d64976a962cfc24ca742e722ccbb29c839f93fb3a1adf0a9085549ac7f9fa1696976bf)
(br 137
(k 5 11 0x1397e9e68b1899faecd30a94ad392edea4e4bb2fca97c8c9718f5769cf1b23a46e7264976df)
(br 123
(k 7 14 0x20d1b3ecb9aa33729a56cfb2c32b4e5c210628d8a259c659d8ccd9a69b8e86f18aa30de8b0df4b16e832dafb9d8a0a536d3847dd45eb3f173172d320de65ae961ccb6bcce318a86a8e7663c8ec366e858509f31d406374f0cd4b53795893344b38db3c6093f5997adf)
(br 126
(k 6 14 0x20cc94ac6f8c2389827c942539515f9c668c74325662557e52d82639c6e112bc0a7258d8323b399f8bf6f976c31862f5661c5c6628df68942cd)
(br 150
(k 6 12 0x8d9be5da7ec308da829e9ab5f33e5642e6e283014f67ef514995a6e18b6353d6d9fb347387ac04ed594d59f8bb95a1a305f33b)
(k 7 17 0xa8ab653d4d0d0a7a9ab67dcfc668c770b133b3150b09342cdf2ed869d8bf4351d4e5c254ca99518e99b392a33d4dcb498b2ce0234d924753d9c8d3c18b73589f2dd763fcfc2993947567492023e67f2b7a96329e2a6a686ce49c87354cac54a7e86aedda294708def9718c7c745bcedcf1b)))))))
(br 148
(br 121
(k 6 12 0x27eb7314b32ec9fbacf711da09a276937668c52dcb3a78b7526770f4ac5d9d7131da316831512a6293f60cf711)
(br 77
(k 7 12 0x3ac7ab24df1431d5548a91530e3a456564727e47513a08eb3d4e96f9f676ce4af91d9ba163ae567315b4dd438e93f85a26475734f1d69da570d21a436724ee3a95bdc9d9ce2e48eba4f93ace744d262cdc62e5ef0f)
(br 161
(br 66
(k 5 10 0x2e4f51ce5f8b9b2a9f1b18639e367dce47d97315142fd0f53ae168dbdc4adef0d)
(br 198
(k 6 13 0x649768aa54bd2e2d123a30b39474bb3fd72584a7984ed7a8a52eda2aa964b28592f4b99c8953d5923ae3b5307f8d92e7e8c3759ef2b0b213a59968cd165ef0d)
(k 7 14 0x2db0b455111fa8d99a2e6228ad842cc3439c75629f67a9724349e9fa86b0c5cb3c5caf4b3390ba2fee22a488a2a7ea0c54afc2ea5cb28687aa0c010b2979caec7d8c55250d3f586538bb2cdaa2847dbd50d2cb24af93925cf73f475c56c32b11329d4f8da2b551be39e368a9fa2fdd71d)))
(br 155
(k 6 11 0xc92831543d3921f5123a3ae5a89ac22c7534ad3f8a8b3878df43cf963b14475d689a1eb72ae475ee8a85fd05d70b1d2b099a7fa7afd)
(br 137
(k 6 9 0x5c5494f4a098b534e455e925a682a2a732b2ae10f41878bb769876facf3b18e18e6f2d6d32a75f1fec98d93918e9338e1e31d0f584c9282b0d265b4f)
(br 149
(k 6 9 0x4fc8e953769cf15186506be5ae7e678a0d7dff1b23a9da3639bdc9f826addda57e82eb28258cc55c9764f473bb5d63b59a315870f)
(br 157
(k 6 11 0x14f1d652a1f5f3fce714a5090f2ed394757229f517a89143cbb475a2a9272888759bf1d434c937a1e21af53e4e363b145090f4754a4399a7fbf4b1966718e329daa43dceb7)
(br 135
(k 5 7 0x5c8b9a4d3c49a3a7bd4cabb073d173392a65063a5259a4f586525d73f)
(k 7 13 0x2825063a7b99d64aab4916f8ed4c16b264e62e9ef57a4d14698a1a9cf46fce4122a93f50b37837a4585af8bd54c493fcfd698f5505f21422a5a71da494964d3c58672524f525aeb1d64b5eaa7ce61656d398890b34cff53d3d8d8a998b6d2a6a727296ae47586f5add2455a35b217671ea2cd46455734929e34d86315bf3d8e8eb23af52223ad1537b15921a65cec29e97f1b23aeb1ea759be7cc2d773f)))))))))
(br 136
(k 7 13 0x29cd328220ddb3f19a619a6708a73b5d71528276b945b93b385263b4e73f8eb5dc3c5192b5d9825f8e3152d116e59b159a22c45a87414acfb126d12be28c2caee86ed146e75c874b7cb919aed758a31ac49a6cbb31ce3618a91be37d525baec5b9729cbac9fb4e272d)
(br 149
(br 135
(k 6 12 0x4050d15fa9b1634cafc6d8b27a5ddeeadd4dd60fe37accada7626314bf708c09d64bd8cbbce66f4112a31d3d5ca1a508c77487f5f8b35dbb4a49839ca265db0c968b366986d1)
(br 127
(k 5 10 0x13f296bb0c6618a1b0d6b34480d06be30e7f1b27f131d70d)
(br 103
(k 4 7 0x9cc6c69bed1d1eed10bea726f13)
(br 95
(k 6 9 0x1131d68de0ca28eb619a22a47f8a8eb5acc389d6c5c8a1639a69323644dda689924caec8a963699770b)
(k 7 14 0x2831d22a41bac9b868d5d26c1c6cbb2b22ed86668ed708bb9d8bb18d515ee58e16406b658e6f411767a983759f2c326ed18e8bb1a6b98ebadd042dd76ed89965187571276b52e373f296b29da30e5db0c7abb672284769015b8beeba085998676bad671615ca02cd14e7dcec9db44a6ad676b862a4553f1871b1762a6364fdfa4bd049f941b2cb6261d652eb67dce461cb61b5f)))))
(br 142
(br 104
(k 6 11 0x4043ce7ee343d0b52ca794f2966f50e931b2927aae4a19893f54e31459aa4fd498f517adf6787aa1b1b2373f4b4fd8593f79cdc3f4e72e4f5a09f2a5851ab73f43553a88c39164ba1e6fa49e73b)
(br 157
(k 7 14 0x40459d443ad7ea58e3a78add8caa9465ca74aaacc613d67e2e44fafc54881628c17e9bcbda98bf3d4739fca9d6e93411c265cd63f82fa78c52f4b77b8f55da2c555572e75b52c3a6936b9fa6e52ca5bdc3fc6e9ea726e9face23b1e18a6497e5ea4c9bbdcde59dcedf)
(br 150
(k 7 12 0x9f96da4a870118b511f2c11a63ad13172b317280c2c85bd67e5b55b62c8abfe961d2a7d26363fcb39769f4e56f53e874118e44e9e34eb62845cba67e42e6e4dd3626ce9368e95e9f228e86c326e146a92f58a5f94353c80cddea59dd2df)
(br 156
(k 7 15 0x54c62d0c9bc6cff08142c54b1474bf543286e22e5c22dea254c39706c7a9aa9cfc69c4c51d0ca89ff1b538b960d3c9e9726289bc6d0f1d2fd509874355b316a23d4c57090d216e960b0c2f4a99c37962951868c529d434ddea4dd0b74b7c9b97a8d8a99137e9cb4f2b6b7ae73f2f33759dd23ddeb41)
(k 7 12 0x729bf3f5150f3f4aa8c59e9eaf92e379302e11d63adfe46ef25c4c56f96f17b1528745618e1a7c048daa63acffb58859c3456c69e51458f031b2171543d8749292635423dc7ba2ce59f853c6d6e54c759c2933de1e314ff4fce58a845ac73f0a7497e9013968b41)))))
(br 134
(k 6 12 0x14f2a211a9f58ce5a295910fa8cdca7aa2b8d24afd0e5a53d3754e7a336762875953462d4c6489159976f50fe4586f489423dd82b90c3316a65366eeb14262af25bb3476cee72514c9395c31b)
(br 138
(k 7 13 0x3a472d043ae82a6d2453cecb093db88e938ce7618e92cdbe2f6822e5db3912275913286e3226bf808e3287419e89fd0458d13b0982ed3ed72297714fd8a1733f52eb244dd25b438e8276d9e7657d3b3a5a32d)
(br 137
(k 7 13 0x4fc8b2eedf4ec87d04cf143b89839f8e71526fa98df9d9532f683392823b5d62ec80d7dbe65485abedf2ce3f6b6b99015ccb9b295b9cd04b0bb67e505398d96527f0b9b845cfc50d25511bea4a1e79d0487d7ca0c6e9e15b458995d9db3f46e772d)
(br 133
(k 6 9 0x27c728ce70a036f2aaa91323e5861bc9bb0e9abe8c36f9730df3f54ce7768e75ece4a28a6a6f6f50cbf7a9d72d)
(br 141
(br 150
(k 6 10 0x2dcfd0d180a72a0d0d3d11a6893961cdc52d6e5bda67e94f39ca1b0ebe53c37b0e9a29ec33fd433ae834917657ca1a4ca1aeca8d65ea2ed9af92033b)
(k 7 14 0x52434acd3f2dec32c73b1267e98a3855530ca79870143ede3853b3acc53e55230c70dc53f6fd04525eaa29fe9d8b331cafa9aa98f5699ca7fa9c519c68ba78a1ae4e9314b32f43398a54da6a19cea727ee3286bb618a530c4aaf474aeca72cdbe31c80be42df4f80953aad357129ea2af6821526f0b24aa7a57d5337ae430d1a32ba45cb9ddb39))
(k 3 4 0xcd38cc31729ba7b3b))))))))))))))
(br 140
(br 70
(br 141
(k 6 14 0xdf3bc5194e5b97644e1e9b8ad2ecefb28b92b4d1394ef262bba09632c687ceea6ed192689be76b9c84a9f4d18a728e1769413b66e9693f2fd870b13b29cc339cdf8a9393859a7ea5aff)
(br 93
(k 7 17 0x1ff1d084ced5b37ece9f91f2b5034362218b0d334a6bfe3a2e28fd0d3f85829d2d3b23a8325e2e43d1797bac7f93b9fa8643e5e8fb8cb9909335159fa168b851cb696296730671314c9338e5eef0715c90e47484af480b543ec548e355158787d28ceb4bbcc538ad2fdd61f51343880cbe12e5276729417ea2a21c84cf67e31cd19690d8e963978b937c87878ad4b88324c58c4d7eed)
(br 75
(k 7 19 0xa91175698a6b42c52b8c568c119260ab44ab14b7b45092b85eb0679dcc9bc0dee858cd276c131463aa5c6a3017d3b5e98a63b842bbfceb2026498acd51833818eb1ade6718378bee10e2cd294c62f4f318ce33da9c54c4dc2ceb3dd0f3985ea1a061cde64b47371adc548b13986b8186389a16bf17e04b75a0667425013254e3a61623b3f71a1ec3)
(br 81
(br 98
(k 5 10 0x15b0dee526ed11a3012829505123a84c04d1348513caf4c326ea510a144573c8ce0ccfa2f4dea7)
(k 7 13 0x3f50337c3fd0d569c6c93b4e503ea955a296125395270b1c37c56b950d1df157084f29f3f15adf7f83ea3b4115afb33d363a4749443584af4568fd476824e471b94fd23b038b8a53fce17d92d4750384b04328c15290a4a9da5eb441f6590c4a90c6d15885f202d13bca733d095eb344986f53903272e98e90b3a93e64a02c3))
(br 84
(k 6 10 0xb92dc798a5769d2c7296334ff4193789926df22a3f5159ba3e37e3b030ed45572255155f9925bbac6692d3351d52bdc898bf7594ae5)
(br 66
(k 7 14 0x27c409a224c83b193b4be1247461c34d1608c33c8a72ddca1062fa9cbf26c9f33bac4261a368ce425ca30ca5a731f38e1e732a245ce22e6723448bb0c668c549986a79b91d3ce3f031fa40d4e6191d749f62b5dac71f61ac835b8ad1d6b73353e2f41ba0c8753bdc538bf28aa12e42ba7c818bd41a9cf79b8a74ee3edf)
(k 7 14 0xbd29c6292a3dae427c9e294b9638a16f89524c30a945cb0c29606cf1be1be06618a69f33b045f98645d1f4de062844fab4b16f8e133dee28456c5456b54c5182a5186709aa628b12857245d7e3555a950c55ca3a3eced529b49b9c284b958e7311d6086d5c9a24a88726ccf44c89b1c7b5697a1d5621acc3539e45b98a4dc4f942b913eb72c4e60d6a72f44dac4f2cd)))))))
(br 82
(br 75
(k 7 15 0xa1a768340d1326ea326ed31d6c3186c91a61620ed8e51ab4425864dd825eba469b46b6628bcb18b1ab4c56386375a0658c68cfd136986998ecba2c63bb66e649ac72963978fd9490330c8334c5e2073d54ce118ad30c6e59b9091ece564a9c849294bc978bd6e1064b17ceb5394318a9fcbcc951bdcb99ee81aa6253631862f186c99f8c729e7630546e331e728e5a792d8b8d37d8c744dda3a4eb619cf0b)
(br 115
(k 7 15 0x97d4d0b21ca991597a5a64876965a4acf2f23b7160d0b3a9371665329d0e0cf1f1aca79d8b308f098bbac3397113e53a1c9caf68229c76c7d379d96f60d6350e171b15f5be6e3f68621d639d892d04d58b82f8ec0ca78adaf65e2ce770f)
(br 80
(br 133
(k 3 5 0x11d4b4f723ae516eed)
(k 7 15 0x12d4ec36a9c8ea5b0125f250c53049b32ec3459ee24cf71ff1b39884984a0a2cfb30c17a9d8e1e71d3fd535052915ae169d8c03353b14cf34c4fae471b0d16404f33858e30ced334cf12ac52b4c7488c730cb12e4d142d34a58cf0da9f30d162dcc3488b730d0a304b730ce63cc8eb94e1638e1282e53f60622c569cc5320cc366cdc1d456986852c8a7368d54a9cac913e34d0a304e687))
(br 105
(k 7 14 0x4c4d123a7dba49799243c2456b8452dee474cf748f77d90e4dcb3cbde6949fe8592f70d3c395039b9292831331e7e1cb1d50696475298f8c358e17831a28494e8785729e5e678eb8f885899f6344fb44d1f9492f708e53a4f785acc708ef386523a61672a6f1b)
(br 65
(k 7 13 0x372decf22b0b1d31f1c60bd865b9539b915858ed152535d31f3bc3a992e323f0b51cfc519922cd9a3958235867498d12168b4f94334445ae586172553854eeb29a3450e5ca6e44c68a14b133491538a3678cf3353e12c8f9cd1321d6f03153304cf8e9c24fcb1d0d1f9494d475e63b616f71721cc93599825e8f723e735b88b3ad870f)
(k 7 16 0x2f21e3855b251ee9517c7bc2c8719a1cdeeb3116a7166549caa799e6098e1cc404b24a98a54bac87bbc87bcc8dbf64a2c45e90f8092a48a26b31ee75bbcc58489b95a71a8ccf31e2e255862454e212a312ab32b47ebdc63a9df6c9))))))
(br 102
(br 80
(k 6 9 0x75b0cad10a5392a25d8638d76c921230b0d3450a5368a4b64ab11625398e4a98654b543548558952355722c576ed)
(br 125
(k 5 13 0x11f139a29626a8f7968c99293d8fc4496a4a25d0f9dbb481b9c639fa64c5c6fbfc9ca967ba1f2f)
(br 75
(k 7 16 0x404c196f0f2df53cd13b509599466195c778a33bc76bf4df338c7458f22c531848831e48b1edd6a717a4fd0650cc6758ad5b98e6b1666194e5b8b120ca31edde2cddabb11d589924fd29a28b34abdc2147135562448b34a8b154b8c3a90d5b8ba44952c5)
(br 115
(k 6 15 0x3ac759e41f61d6f58c671cc539c68b0b975912a315afd42471937b8aaa4ee3a8493b8ac0c61c3c2f453bb6763b6531b)
(k 7 14 0x4447b986819c69f1c69b24a688d588ab43486521475588691da1e63a9cac54e3dd720fa3a90ab14f8611deb135468c4458b855a474b1444ed2a656c54bd1ee85488439aa6922ab1172bd548e10f69dbb475202d51be1a546bd4a94b186eb37cb1b8ce17fa0c75a1e3fc929be61bacfd176ef9f8ad29ce3a89172b4df3be5a3bc53bfe360bb77a54fd2c61229a94a55eec9)))))
(br 118
(br 80
(k 6 12 0x14e3450a3a9bec32b48d89f489d656a4abb3945d90f4b63a215c25a612bf039204911746d2a52a212bb2fceab90915d946cf1be75972d5)
(br 125
(k 5 9 0x18e9f8c7395653569e18f0f9dae425e7e87b0c2e61ee1)
(br 75
(k 6 16 0x1c4e918e7790f2ed7e950df2ed8342cf7598ef4d986554c33954e44c9b748e55faf44db541eeaab844de7f135e976639aaad2a68eb445b9aa6397aa9)
(br 95
(k 6 10 0x9310d75ab49db44bd16956936df12a42d5a27e7e42dbe2c61e8b113878e505a852543e9cb1575883475bea9163475722c49b7096384b1cb18e64385320c7375859ac61233c4a91e26bb)
(br 115
(k 5 9 0x2a50f24ab946cb722c8da12458df89a1e4daf49c8e96fa3a47e1e29e36c31d64b572d5)
(k 7 16 0x31c604df5c9de9f3a4bd0c73997689ab49b09e2158e37c2e5165daf445b54d1166852448a8f6b153863984672ec379cc853bc5e8595d8c342acc61b452a21445af4d533c43562bb0b137d72c7568d111f8aa4a42ac47525a42e7e6f91f8490970af45da168723acf5183cd8e6a8ea12d16b918e439c2ad1c2b14f86a8bd176d5176e5a786d8eae45dbac2e4b723c4d5283))))))
(br 114
(br 132
(k 5 12 0xe12071722e17a67d4cb99eac24f6822ce932f46c868d5a0a2f3127e474b935470af65f25)
(br 139
(k 6 10 0x52d3d16e53b549fa062c70342d731d0a7638fd9f911356071323a569f625e7e47606e1073b163a889aa4b8975d9035b992eb)
(br 125
(k 3 4 0x11f39c9890f4fdc32f)
(br 160
(k 6 10 0x1253849b8eb97a624952f7094588ab4be8774dd2f22b316a9c33d206979ee404972b4a740dc2173033a662bd3f440a6e2a47ba44b91525cce4a75e94b1d70f5153940dc22e4b7d0ca4cdde71d)
(k 7 14 0x1391719ba263dc4fc0ce75c8f338566305d2385431d57c5e93970cbc8eb2498a263855a385135991374c4444c5ea7ae19793f3cccf2f49ca1ea2b863a15b3f44d772a32f1d72d888e1afc9470a4a868ad7593f195409aa92ae46293f7ba06e122264a44bcbae3a53c79ae47b90d50b865ea7)))))
(br 126
(br 137
(k 5 9 0x45c9b8d55c62e50c80d3d514de3adf4bc8d94197a2e56d538eba44fcff3890ee3)
(k 7 15 0x37ca2cdc713bcd52361925e98f655d4c5255413565e2ec6acbd438bc244298a5e9451a66497a5fa143d8b13a50a32ab5751928093f9b8a353b152229ebd14669a86a59eeb31cf3724ac918e7b99edf4dc749f8a34ba867384992aadb14b13442b546bd33dbe1923bd064bced2f5d8ef4b6361a25dbbda620c5ecfdc6ff27e08b4192f3f2edc67d9ce4be1e81a2e3ee863fc87ca4c9536362fdbec3))
(br 106
(br 132
(k 7 15 0x4345daf43a562449928098a26d7a39d731d1e63ac69ae5013fca72fcfb17ae9a696d8a94d86cbc4f8c50a2bd305122ed6208b5cd3473c34bd4acc49792fa5949a8a1e89a8a9fc940aab32fce9136bd5898a2ed722fc79a2e8facc3894d6fa7d2b2d)
(br 128
(k 4 10 0x3fc4da268f9870337ce34fcef1870f)
(k 7 17 0xdf13f1531d3bcad418ad648a94b8b9116ad96bac8bb9c73bec4752d27f25759867dc3ce31d6739c69bc0ca08d320cbb9f875c5cfb176c33be5a16e5dbad134b4fb8792944e06e91d63ad862daff1deb92522de2eeb21e5db0e5a4ed1f81c34799317f894b026097a7d1d73144c79d1682192eb3bdbe4fc54bae4a17c9fa3eff43df63bc7dc3c87aec5394b699f6f35c8eb3a58715)))
(br 98
(br 134
(k 6 12 0x424474c381a3687b9c878b716e988d39c937372729ba629da9e3a5c8d1123154b652eb17212ea737e3a6492f849d6f7206e3)
(br 138
(k 6 10 0x5ec3fc7fca5417392f79af454a62849223cd7a2f65a4055a3fe9ac91fe254a72e45cbfe9a2fd7a719e6e1)
(k 7 16 0xe109570d347b9cebd42439d7289a76619fe2b436b243392f7b9fe97236bf708a73fceb74850b24a0922bd84cf4598b31c261672a71ce64a7d22155121e49f5c8a2de525206495ef015089b9726fa4a53bdce73fce9207015e84950239926eb26ef712e649e65f9fe73c444f54540a22e9548a9cdca728b01445a2282bd84c7488a1e8d91d4bdee759c679a2e4748ecdc88a549f97b13748951d2bd476132d)))
(br 86
(br 138
(k 6 10 0xfb44cf326c688df7f9e639ca7978ef1deb924b13948c71234932ad11fe950bb3da08a09e6eb3ec9ba6ac49f8519a6ff207137392f1a6ff778a74c489d04912cde6bd1d614662c9)
(br 146
(k 6 10 0x17b37d031ce40ce788ae43a98b1a2a5d155388992eb28a81c4c87a9a34c6497e69b0460992a322d2a2a642e8a8dbac50bdcf3a495546d452366d4e57ae1)
(br 142
(k 7 13 0xe91cf031a32d1d6244b186873d3d410cad188874ac4329ee4d972bd2244a2442aaa425526023dc89708df1d6d11ad148793181a5a3de8aaa870af4a8c35016f8609a6eb2e5a28b9d41be54d152f22f397594137e1e2f4a29f469a9cdf7b8759cea745c7bb7e0685)
(k 6 11 0x165144d128a89c44b94047da068da1e75949708fb1beff3ac75a36e14a9292f5112cae13ad393fd0a21ee1aa8b154d0b2ca4ee72aac4445d119cd3475b868b0d))))
(br 94
(br 84
(k 5 8 0x77a074507bc057289c949885da36ff5397e29cfb5cc543e90ee9)
(br 83
(k 6 10 0x11d28b091df251fe7790379c545d8855563a4a8ff8a9869723a4248b81a36e722afb095518954b8dac9)
(br 91
(k 4 7 0x2125729ef71091ac59c2d2e7b98e9b)
(br 77
(k 6 11 0x58c7db4c42bdc5bcfb3a8ca3edee42a16971ee799f692909428c939dc6425de74a8c739035f8619f6459d4914552eb106d22a811f661a1486a45a65f90343dceb9)
(k 7 13 0xb91665da0c61becbf18e39d163399e3fd7e3fd7624437d224299cd30d274aed669508e2ed864dcc6489c2778e12531d0ef25a2669a9f6f30d0b122bb29ef759a5c849e67b8849a6f337c2fbdcb8bec4346ae75c8e12724bbdc8a9eef339d661d47fb3cbb10e9339dde3247da2ee139cff71834cb5092761f68a4250aaac75d2a3)))))
(k 6 12 0x751430f455551a43bcf7978c3858bb7fa2e40c75c3cb69232d3de52b10e228c75ac43994b04948c74f93d4beaa2c4ef87b84639767397e20d033dd6265475ac4e160c4437cd37d8bb45cdf779eec9)))))))))))
(br 135
(br 93
(br 67
(k 6 9 0x3a43c8734a8f97e91b69accb911a1ec838989966972ad1e676841bb4f9214f38993f75aa45f9c6798f29f)
(br 97
(k 4 7 0x12911327df2285d6c51dab925e8093ee3)
(br 111
(k 5 7 0x75acc9f276931d22535f0ae95cedda2b63a46eef13)
(br 100
(k 5 8 0x19a8693f8e8e388bbc314bd84a2af31de27d8af9212425aaeb)
(br 89
(k 5 12 0x5dc75cbca58ed3ad6f152b9af8a9bba0c8fa563bebe2665e791dc1f896972be97b4ca58ee9f)
(k 7 15 0x1c68db3479c24288c54951579ae45496e86bac41a8222d114550d495013bced5c9013f4ef494ed668a12768313ef32b6e3236d3848a10f25ad5f3b5077317246bcc41a770375d34164f33ad523a5624ed73130966889512b131aaeb25ccd5888d314853ac589dacd245421daa1245722f45fc4ca11dab9106eb548a14246abccbf40c8eb8d3e71))))))
(br 113
(k 7 14 0x58c54dfa748c98aca453cdf1d2122c4c93163a9f1f657c672be97b1accaf88a8b14f4a17eca6a6c340c548c9629161c32512970d058e0ac735996b2b233867b188b809f75361cbc3893a648a9a5efd6194181c4c7d8e6819e71f1fa3f63a525cf1b)
(br 97
(k 7 12 0x226bbcdc9b97f1b1679591b3acb99f8899f681be66e13cb93ee9f831398da2b532a6978b3275d639c62a95a6214469f6699ceb91725eb14ce3154f0acc16f8c510a5fcac70bece62358e931d6505aa57e524a61a6395f698e139d0d40486be6360ac6292b4f5da809ccc74fcd3a98d52729fbb5013ae0640ce134df71f)
(br 79
(br 69
(k 3 4 0x5b98a0fde6f7)
(br 43
(k 5 9 0x460ac3b27837a6cce933cc5312c258c160ef683)
(br 73
(k 6 10 0x14b0cedf18f4f0a6378ee1926298f633384f31c7b81a6c1524eab592052b937cc9638e7424a137d8a3b57e7318a5897219d825f0a92cd921c26a99cdf20d82eb)
(k 7 16 0x13b163979da7ccac95e2d833ec07c96198b71f93b278c713ea68318a5b8c74194c6498ec19ec2fa6c629f61d4993c98341acc5b9363d9664ed06f329e929da52c53d1d9e87195a7673a989d8f9628bf4d9cc398734da36673ad665343d9064dc7606106afa9e4ece6b979c7cbb8b8ace731ec1ed731f79892a5e7d9cec618f7b2dc5faa663c7d075b))))
(br 99
(k 7 15 0xfd0ded323a4bdfa285c209c13cb552475a67325e799c269856cbd3b8998ca98f94aeee58e76830ad4ed0631adc799631625292b46ae41be9e4ae4a76ab4e634cf616e69d8d363ccd33182321a7297792ae50650469ca5115ddf6f757c549623950114a7d0de298b150c9441bb4064e64ec2572384424e66fa8476ae57e932a634ca7aa6732749b5b94129f5325303af8ed54e771f)
(br 95
(br 73
(k 6 11 0x9b0ae5c87691c5ca06574d92f0ae9bbb903899fc08cae89936df142d31da253092c4ad06eb9979cc274e687)
(br 143
(k 5 7 0x3ac84ced7707ebbacc3b5c29dd4c4d8fba99538eb4ca0941b5a7ea993703)
(k 7 16 0x26c94c4cfb54d572e6a9d2d1b04b9fab12a506698f626e5e2a49b34cb9acf2f46f2e2c675a26599372f55d1bb788312c97c4c97cec4e1d65ce2670cfd872e6b593fb1e5cb1aa76f5b92fbb9fc5cc5ca273b24b4b5bd775b8eb2766fd8c7ca77131d7032067da36d32be0c2767e4ec5e0fe7334c4e89d9f99313979375255355eee4dd7752d0f5b)))
(br 75
(k 7 13 0x4ec9daa65718c4dbcd1340c73106a796319a71689d689913629fc53ce64fd6f419e6f7068ac4d51f4424e64da02899a45d136811f8239a45d198cd07eeb44cc652c4de564dde620ea61b3eca9d3deeb3)
(br 89
(br 115
(k 5 8 0xa9296df58c26e56671d647439d7e96339151aa9e9cc4f9d9a64eea71f)
(br 73
(k 6 13 0x6293dd68510a8499c3e9094d87d2c495759fc75aa433a643383e932c5297513f65e4954faf899439e475b7c26c759e4cea589b6f9bc5c9fa77952830fefb)
(br 123
(k 6 12 0x2c6a9a0c476a695b4c3d8994a4e6425d63f8949cd064ada6b7324a986994a367691b7ca1c13c7fa5bcc4dc94d4d4b264e634dd61e67934d372f)
(k 7 14 0x7693b7db347291b75a9ec9344338f9649d69b2025b5f2c50697c9da9dadcd31d6f31625b4fd669a2214475134292f84a3ea52525ea545ea5e9b69865073bbabe798a697c947cd3c3989b97c247ca5efb648b90e65d0d11724719d4a690b17598c1392a2e54a7506ebd0349ca7ca94e6b74183b19a7b1029b0f6952dcf27f))))
(br 73
(k 5 9 0x990fa62932ad3ed091d23855ac11c24c9f684af49689d3794f7da12b9)
(br 91
(br 143
(k 5 9 0x3cd031d24ac84cf53b53ea65253b79a06730464c4a9c74a9d3c7123709344e6d3)
(k 7 12 0x22d5329e8334c1bc379ec95a0cf369874a6ed34eca78e99da0d4b45d6c818d3318a641e0c7312b2573b4bc9ea364f50d5de562e65f533993f5bde64ec476765de56734192b12b92ab4d12a74f69bdc39c8d5c8d322c634e846ae5524c81cdaa4e982b9265422943a86131a848d1947922d8a12c178835293220d43631c5a27f))
(k 5 8 0x4dd091f75344d5717a49442c24fb5c9fc4966e95aee4ae5ef72be959f68191d39ea71f)))))))))))
(br 125
(br 139
(br 129
(k 5 11 0x50c3d553311c23d51598a5e4a63e92ab44c62a94a9a9ea4a7e9c2495873924a3854ee5)
(k 7 15 0x97acd2b3fcc12fc3f87f92a763cd3b979fe3263ea3163599822343f5624697c96c2c295fa2e5ea88d3c7091a8599a871fb3b2529eaa2ff5197e3847ece453b25863f50b17aa725cbf45cfc4c62a1725f83ebd5114e4cd46cb53fa888a9d21cd1f7acb552456862576350ce385825a734eec617d46a1a56f5335fa50cf54ad86c7))
(br 143
(k 7 14 0x1251cb09152bdc544b5523f936a5af63d6173f18613673a9a9e30c54a8e7e4a6f6446963d616c70bda5697cb5537a9532572f142ff84a225351127ef38ab4c959c23d5259c8a33a50996a2adf1ea1a64d98ef52732d2f652708e176945334c988a4a72bdc84931162e57c854abef9929da3e67254d3994a2b03)
(br 138
(br 149
(k 5 10 0xb350d0b2bed32bec725c538c3858fe3ccc7c2da73f1379317f772ef4b)
(br 157
(k 6 14 0x2935f1393cebe6fb13252beaa8caa835f92aa4649ea66bf48d21a3cca08ff46936a325e7e0533f63a066f96352dfb312c66fa63431638198ea5a8b370a94a67e86a872d)
(br 161
(k 6 11 0x27ea352c88a824346fb2653632075518ef339479cf4b79fe3d53f27ec33fe5339163cf9cac1a973716b2134d9fa1b2d)
(br 165
(k 4 7 0x21c98bfd111fef349485a4a88cdce7)
(br 150
(k 6 17 0x85d553d1bf4d06998f7b65e16798acc2c94b8d4dc796d5554dd59593cca4d04ffc9b0e14985adb6326cf3b78a3c58698fed64997b5b6e73f2175b)
(k 7 15 0x5ee4463bccb6b24ad25219a4da8cdf2c68bafada3fcf3699297e81fec7912c6a9d5617312b23230b3ccff98a93391ff3d0b931c9cb0c56b25ea26c9fd4c7698669c44c8b06b5d04bdbfcb78ed9f93fa9c2e622a59b372524a5eaa28d315a9cca457de6c4d04b1c44a0bb49caaafd9fa1725))))))
(br 146
(br 187
(k 4 7 0x4dcafb1c4ad7b97b1eadbdcdf)
(br 151
(k 5 9 0xa58c9399559d936a319e5152d5ed36d30e62d6d35ce569dbdc669cb03256c3)
(k 7 13 0x1fac73e43f55ba9b7caa8cf9cc0c424e5b18b3425be4e6972b1ee44495ced9b2735339dbe27272d8c49c0ebe52cfd276f767cdc3d5f240e52889ee147093d4ed27266bdce5709393949da52f70e188cf5521e695ca481d0481c44c3a8881ca4c31caf91ef11698bd4c4959636f8c94c552818c91eac39cca4588a74ad7a608df648b16393f3b7ecfd0b)))
(br 136
(k 7 13 0x354b48e156aab032770d173394245c8d52b4b8ae5365ad5230e16435a65bc51d2c9cbde863dcdf53e763ccb59e74326261c2cb19e69cb4e7f2d27e40ccf30d2d27ecd9c99284cbc37d3f2977734e5a4b6132b)
(k 7 18 0x4ac5bd92b89524ba563d67271cfc9ca56c7272285fa3d6a212a5cbd55a1419cbd69a31cb9a2bdc56af458c7bb25faaab549ca56e937c5bd3f1499f8e7637acb49fbe46f9ee9b8dfaa89b3f5035555a554df26ead968a198e59bd4a1b0cff9c903207091fb3953d2d3de761723d5ef394265e5bc61ce5923dd4b34c426c6425a6a5d7c7bddc7b979a5cbe570d))))))
(br 115
(br 75
(k 7 14 0x4d9fe61d0caf9ff3b2870b23a22e26418bd42d1751982245091cc9b5988995d86df16e45484a2f6f2b8fe358c5858a91468d1fc59b154eeb212474573246499aa71822f5196e326a60962f54f09192eb26d663a4c526ce653e174b23a22a42626759ac6895c5e8eb689fc89a9e5e23b41344c318675a9c89bbe5685b4c978bd18aa5244eb2c431b0d4e4c706315c703)
(br 81
(br 97
(k 5 9 0x672e4954044750168abe74a348a94a46d7ad33f48f9d29b)
(br 105
(k 5 7 0x16f1d693192a70c69494f5ecbca7a4b0b136425fe4a5d631c7c5e8bd7f9931b)
(br 100
(k 6 12 0x6f4ec8bbac429848090d9287709e75184831fa9d136439e5be2029b334dead4248ba3637b8c848ff8a8cd928914a9caa7)
(br 102
(k 5 10 0x58915488d4eb1a2a527c68c741a906509d6ad06a50ae489)
(k 7 14 0xeb2748aa950907522e8da3e92cec85a3f1d0feef5288ebf4ed14b1540e121da9292580c2c68a348e9fdd652c71c553939472d3dfec11825152524ad1769250b2a52163a4961a42d2572942b91fa77901244fd8484b1c44b51b25c2ca90eaef5c90b1c640616af9097e87f7792c808e37e9533b5290910677952a5438459fc9ca2a92d5c28a6f034d9091bf1d10660ca48ecbd1f46dfebd)))))
(br 69
(k 6 13 0x549422c5d67f42c730e65be06b72165ba6c5e96f3456ed30c537c793ae2618e062f4b74194f69a9c8db8c9d9d66fab64ed4ea5a36859c69f02b96381dbd5356e6e1ae2e2965e8d9c6c3)
(br 105
(br 63
(k 4 7 0x3247493a4c9a2b716e274c62990664a9c93)
(br 51
(k 4 6 0x6b47c89a568facc5ca4c4dc5ea14913254ac3)
(k 7 15 0x2cc94a9c35b0c9b88c9cc4c8fd3ca798617ac6295268d9cc2b8d1358e654c75c2d2b598758f8b9252eb17c630c687538a93252623a64cbc8347d1b4ad864f2129b8e69b16f6189b2124bd66b9986eb4ad5346e3e18ac33596f53e162cc649ac875387c958c353a160bc81ac617cdd5324b4b296869fe23c6d2b1594f0bd1b39d5c4a461cbc4e8af132272b47c8facc9e46eaf87)))
(br 63
(k 7 15 0x172eb1bf131bf03162132b1759be4b552831626b2267b0c61d4633f562199523d9cc5ca3ec98d618a395726317a7b8d862c6e26a99c64250619a62c4c5f81866a0d0375a9c818b139a4c40c7324dbe75a6c2f92b399c63b6263b44ad3a859cd135ac5f94ca7759433ac4e97e4bdc67318e0657d06b7)
(br 129
(k 7 13 0x19c94b0d2f122438b139862a94b1619ac9d8d61ad86398f6b1e0c13e263987540462c758654a4c33937499d608cc324d392b8e69b2764df0646d269f38c97ade6184f4bce69b9d6b7043d5c5ecdcc63c8f6498c5065489ca630ec7ea0c62a4c9ea7)
(br 141
(k 6 13 0xb115257d3e859cc7b58c5caa6af87f972735fa4d132aee318c6f8ce4a91d38d1a2858a17e719cdfac31263143e6866354c7b24dbea718661d6338ce6b7)
(br 165
(k 6 13 0x18284ad64c94e294a654917202c52a48bbf53b6facc848a914d66c1a2e2e48facc47e86a76f98c9b2be4f83ac750b495176fa4c42c3a84bc387c5493e3ea992673)
(br 57
(k 6 15 0x1be61ebe9bbad931d7532a62f1be9322a37e56a7b068bd5d7b5bc7596f0b2a65445fb7e3eabcec589669dd8ce3)
(br 51
(k 6 11 0x2768fa177b0c62989dc7ca9a4d0b598b92cc4eb158650d3eeb0c32b94325e4d93eeb49a1671d8c30ec654ef76f22a0bd7e4fa1757)
(k 7 14 0x3a5154252589a2e858a79d82b8fdec4f84727c84c342cc9396ade6d4e93b16649cb5153c8c526d0b488474e49f5488589f8fce479425451ca15c59a9d6e14cbf8592d62a44868d16093949517728b784a1444c833c90acd16217e5bc55454751772aa49eeb23f8716650ede3d90d2cc7b53894a2f431bd5349ab69da1763)))))))))))
(br 95
(br 118
(br 150
(k 7 13 0x25c95b7ca916321e8685a56bb1be4548ac75d6284a94583d92eb12a489a85763adca12d8e5d0adbae561f4b92857644dca454cf8ed9427f1358ca12cc75cbd762228bc4d6372dec545763d63a152bb2cc8bb7e56618b726dd67318e759434ac7324d761cd529f)
(br 155
(k 6 12 0x38460c5470833d8cc71c25cb048b8ab7c70d44e51c28997b6190f3f1be50ede456b6496a25be7e4fe16eb056bd494bacc3358ad27d2703)
(br 170
(k 7 13 0x15492895a1a3f034fc88b948193f4b977093f49891f2a53f4191fad8bd2a50d9291527f252af1f4ab7c8ea2298a3e52498c7c61c960626dfa72be484a2a5163e978a8a168fbad3b11532942e1256c392d84a2895177251071f9da16444a9c7e7f7b1be1bc8ecfd164fc41d6d8327f0b758892dd7b594832b6062cc4c9525091d7713)
(k 7 14 0x172a6cbc9dc9439ca42cb3f4254327d1f98a7a2b6537122a5d93e7ea1684949a18ad1d6bb978e194d8c7595394863b85032b7519da16175294c686455034263e4fc5cced435ddbe4ee271d05ccc62a9e93f928b7a8a98c0c81cfcc73e63e1cc2eb863ae50e6545be1be8ea5289d15d61bf6308354a52eb2ee7f2b))))
(br 114
(br 139
(k 6 13 0xa5c0d5b4dc358e14187f31cc62ed263a45d92e67d2c98c0c95c6c67cdce7631261fac739ddc12f6355d7640636ff0e6871fa9ba0713)
(br 146
(k 7 11 0x47c8f9539f8738dbd469a7ee127f0944c52c5eae458bd4e12135bb18d52f4b9386272f09f425c2eb2a68194154ca6cad2f75945709038494589c4450a62ab94927f5146c75aa697c7c75d6e963f450c0cbd46e823e66f1d)
(k 7 11 0x1847cc043f5fe5c9d71b206384759bdff15142418e15ca6e1d6e13e8e15ec749b90e4a97b1128221e361a7317fa2647e56ac8a68d3a5c7c64941589a63ad671544e5e55467a757d2f54d888a11423150d979715cd2ca6d063b09058cbda0cbe2a5bca5cbe3a4765a1ce364545ec751b9ba268b)))
(br 127
(k 7 11 0x10b06889384dce96bd909296f5b1a26bb25e9491330e5a8f8a98a9c23e612d32a6499135d8bb958a9a2a6b0e6cf0e6931262b5a689aeeae19cd32ee3e384bb8bc6c20cb912e952ee1a4250d22aa92ed8a1372648b8a94d8ed055aeb)
(br 117
(br 86
(k 6 10 0x10d4442c62a74a227a8a94c8e142d17410e642d6e1f5924450e52ca9152bb4c88545c9421a8d11ab18eabe4c90e12e16df)
(br 136
(k 3 4 0xf25c92b40d2b0d)
(br 134
(k 5 10 0x11f3153716f4dc3fced228f937959772912d4a525aa94b5d93f0b0832c4694e91a34d8a4f66f1d)
(k 7 12 0x1410da284bb290bb0b3224fc74589064b8c9548b72536954d327d102122814d97640470a4b1d425421f52d4c941285a24747ab249954b144c91345454a272f137288d13a8c71d7a9c28d1325bd1f7a8af9529b9a6f525b1594861a4af51930185884cf48d70a548e9292ca9127c4cc04a9868ac4c394c75ea255929d))))
(br 112
(br 124
(k 6 11 0x21ab2cad551557ec950147437ca92463644d164bab46f91d92986f511663b1427d2a92a3a27d8b09)
(k 7 14 0x50458952971cc45a4ac7162df34c12c7321e961cd1342c8eb0e6e948c369c6c46c9fc4e6246e4a37d159594137ca98ad6f8bd8d85361cc4be9536fcdc37cadaa6a72533e3a2826133c8d9be4bcdca086192a2b2b8b9259e8adb1c9754cb315a4db4cbdadf132b6c3978ad24a5493fa497a2b52b4114256b4c9292b6f92e69cde52fd))
(br 124
(k 7 13 0x494988698d54dc064a1671f4ed011a685c965a19cc6a1a94a4b3b152274c992a1e36f524afd25a234d53f445b16aa354c52767314b4ed66875d85dc7d2524b1b648af8bbbb9cc86cec4ba6e570915a284b6b7d777a98a4ee4a33c4ec0c54b7d6b4d89d276c584c744a68298a367ea3a23b0315b1b929551fabb84c4c46c50a2dbe37ce61267326da6202a147d1d2c606216a1a565757d2ec3)
(br 122
(br 133
(k 5 9 0x5bc63a7ea0c4c45d8c45a6c8e91d4b91569b0c22d871b23619c96cfd4b4957687)
(br 151
(k 6 10 0x54c47cce33d160e7013f8734347faa845d2e3b0320244ede3249f499038fb1c56932bba2661b4c6ad0345cfe40cd697)
(br 139
(k 7 13 0x619271b14d33d626aa3b3b47d0350c8e91f23f512a48fb148fc3481dee764751f277255148fcf4e6bb87343d2cbda061cc8730d43358734999f3727e4b47347c87a59639b91f0feb7166c59d93b89a8741)
(k 7 12 0x2c4a90fe34e1a8d99e1aa7313b6516ea4c36aa91206555be2071fa09164ee4aad0869fca93167634ca9438b13991b0bb4389aec8a941a1a26a99258d986c90c56391369883162bb1fd6f459493e9a715a6d13681434a96f8399c439a0d011273725a5d53ab95dda226c4dcfcb6ced1346cfd23737928d325c6f9ac69a4ca0c0c4ec7d864ed9f1d))))
(k 7 13 0x1414b50d2272b4954b061a7b0944e56aca7e92a6f1714384a629bca4225294dd224d98640ce71d2c6205be689a635459bf4c534c4e9639d9f4429aa88a2a629ce124390923a8a91d34e130113a7e97a714d88e9d456a144749384a2ed525e4762e6fc5572162850935c94296b5425d66c51fa96a3681af586e9))))))))
(br 105
(br 143
(br 121
(k 5 10 0x11d14d4951d9c91d97a524967e344eb96d6cb3abf2b)
(br 127
(k 5 11 0x11d1cb4128212abb7aa228aa640bd7309344c3136296122b532619a2eb172e1)
(br 123
(k 5 10 0x23a92a1b2f5c55312b0df4b17b538ed0492aa7112a697b072914b8ea532d)
(br 129
(k 5 12 0x504d5394a7818a96c1d3475272cf7ac745398684b84a0c049cba4272c326deb29)
(k 7 14 0x3849fc45092aaa8a9eaba724ae5e4ae529689b54d9b21a4da56a9cbe96283392965bd872d859314955325696ca636f52729686894f84d2e3a14ba6c7682424c388a528da16e921a72886a5b5b949551926194f5b8e945272526df5b25b7b979411a31d2835f11da48b395cbe9620c4c949a0857b3a5e3467eb3172c3858a0c2e36eb)))))
(br 141
(br 127
(k 5 9 0x2823d5423143aab496a847cca5324a612bb1724c4fa4c612a313f2edea75aa6c3)
(br 133
(k 7 12 0x1372ae6f296a99d6d10874ddeaa09c24ddd69931617a672166ec32a61c2a6bd4aabe4e9988b7a96aabd4a694a70be4e99c87eba47ebe65221cc32de6f4f1ea8ea2a0dca0a1c5f3ac29b0c7caee62474fd22b41948a0a8cc71ae6f3f1ca7c94274972cf)
(br 148
(k 7 13 0x2f45eede39b1e67c74b8b24a0ab47a8f543986bb139176fd456bf2b272ab89ca7b6f57dd666d6f61d4c7094a3250e5ec7ad7d03454fd504e93858623aafbd4e175cfc1a461a9c7f0f661a3abb7a88e94e5dbd4fd23ac57c896dbc96ce4afaedd34f)
(br 160
(k 5 10 0xad3944e6deeb29aef14a316dea8a72809ca4c61270be4e9)
(k 7 14 0x4950e6469f3111a86ce4c34ac29e688b46f31e6214f4f9c8853247d9293943450aecb73f586708c9396134d0b721d4f1bcc331deb2d07cd34bd3867e17b3f53ca697b550e1a79a37729ec7988cf186aacfe561eac3495772df4f9c8bbcc4cf4953f101bbd3e9619ec1c94b7a9e67a9c2b94d53b065eb4460cc1dbc5edacae6396ec39b8733acbd29b4f30e5b1d)))))
(br 137
(br 132
(k 4 7 0x1154b5413245170e96cacafd5c72a534f)
(br 167
(k 6 11 0x56c9f88b30d419c8e19792f81c749e951819599ca7f2540433cbd8e8bb3fcf597cb4544a4d05eb29)
(k 7 15 0x1872f6494b7dad6713b45177418195f7595556d418a949293252cec35065a30cb9d06732f25b5723a2665e5bd2d618a7a091d165586deafa7a9792fa2a831555c7a85d61cb6d644453dad9f3712b4bdea5c911748a19692d306f51c3153e4c19377097b1d23b11a09031ca64915ad9772f60c709f281c44b4c764b3f)))
(br 149
(br 103
(k 5 9 0x3dd093bcb312f444f92971d9299323a88d2ca5c56129b29c63897bd4f94764a5f)
(br 119
(k 5 7 0x9b212bd2b6ad1429323ab91ea47612bb125759f2a7)
(br 159
(k 6 12 0x3dd5f63c989251ef413463a2cdc22e623631ee2e47b9faa59f31d172f5928f54ca6c4bce98ab0c52e3a9c8e115ba0b4ea952c88961a5cbd399288ea1586eb12623b412c2d1b1852c55870b)
(k 7 15 0x18698bf50922ae922aeb1d229d0975c443ac9ce1e22929aaf32222ee96f9176425ee708a28e17ec942de4a88d04598f7384e9b1c24e62f431a9d6b50418dea74d8c5324cbb1ee732f87ac95414e4389ea59a83091512d34b928b9848f5a0bdd362135b23af718a84a4dd621226e2a9cba45562aa89599cbd44ba72eb61cbc7ca5a4e62357))))
(br 159
(br 167
(k 7 14 0x3847b86f31e729b96e4e49bbf4f7a99832f4a9ce6071d2063145b8dee540e3af31fa1ca2e606e1206f38ecc45dbfc2f46298e22d6e5dbce3b2d0c33272516ef7a98e996ca47a90e7c86f1eab4ce48ecdd5523b3126f4b7e9cb0b)
(br 133
(k 6 12 0x1111ff151ee20c992edea749f21eb291f475b8445af63a3951d888b92522ed0ef53862b412622e62a7ea2258e3a50511759fed11ea3a4d1555fa252f53e65a888b93a62ac3)
(br 97
(k 5 8 0x56c9cc94475ea749ff150752edea475f2889d3030f54e63a70a22eb)
(br 146
(k 7 12 0xb91e62b6f31e62f622f75c8693548352ccec745bcbdea40456bcdc3630fe476963bcb9172f5498f5c18e1ad8931272f7b8934e472c74e13d4499117bae5e617a8eb14c12e4f581a6c7b8f357d534a4fd3e479a96623cc79aecc92cdea3e4f370a1c539113d56e4394a26464accef344b93147998a72c0479bd5522b4d52a69b93770c745bbcd2fa58a9c752d40672eb)
(k 7 14 0x1310eb3565b414a4a73447989b7a97b7f9c21de4b5e67ecc45d8c52e5e6a9bfc26cb72e5e62e606a9bd44d966e1a08e12825f2528753945252f53f4e968c5454d297f9414d9d78705fb18b3758bb1d621526ad9bc989749b8b7445d63cd36f711598ab6aa85d9bb8418bfcb186fadce6822aa3ce82b5d8ca9bfc5398259bada31d)))))
(br 133
(k 7 13 0x4b4253394051d5e6ded1083b791561dac7b8a4dbe3a8896f8a91598d04cf494bd97b9c9ee1c2fd10aa5bde3a216534f0f592a9e3fc74b0d4f4961a49439683152ab51039d04d15ddea7f9872d29aebb392d2969698675977253dd39a49391c325445f32f)
(br 151
(br 121
(k 6 10 0xc51c2bd4b464a7af5176f9272968f71fea6d6e922e54b819de315f31d2c68496392ca498931849c25382ec17ae6cf632df5b52e8315)
(br 117
(k 6 9 0x153598c54b9863f0d6495369316f3dd5b4e48ecdea78f049d0459b456b8a9451534d3864b6725349)
(br 129
(k 6 13 0x17294a4a7ea3a425ee1adc20b97a9ee3d9777314a6b2f8b718e6b39d8c889159ca3a44576c31ca7b96952e3b4f2228aa4a3d63a3d4a5bdd5a9b)
(k 7 12 0xf50f792d351124abd212e124abb8f71f2a8c769e56dfe0fd377b2b656e127b8f529d091ea7eb36b7a12e124abd8e9ff490e63bc849ccd6265662968ac942cd928a8b38ec25394d884a72e919284bd58625ca92b739a7884a4ca6c5472c44e129f5b7f8c3ce4a2ac29bd8c8ed2def53))))
(k 7 14 0x19245672a0ca5312e25b80fddd29b19de30dfe4dc75250f9929d67f8971fe5388b67ce63a889291ff874953d1de678cf7fd8e2a475517bd4c14f77494b715c4b4fa45a4acf54e3a33e2a454d1494ef54e2253cd17fd2c29c5bd4e22e833916eeb3447c8b768cb63a4765252e4af32623cc7ad7e5303))))))))
(br 100
(br 155
(br 117
(k 5 7 0x394df22a24dbead1eab13044761624b15499eeb312e629c26090133566c3)
(br 123
(k 6 9 0x2f64b8e6b331c4f94b599e663a643853b8e91d94a568da9c2853b8eaa23f4f98da23410e15689f6294edf)
(br 141
(k 6 11 0x28c4754ea0a4a618a31868552d8af91c28998ee50c224d5a2b64a3e9326182a62e7ca8d1330d4e45c518e66962bd4df0931cd0b599254f9beef)
(k 7 14 0xf524b2d10b8b9322cd4e434a9b3c14dea729e7171ea8a9e6a751d2ca78a7c4cada0cb3538f5619290aea1ab6799ca85c5c29b8345e96a985eadc947a9faad9f2a1a9c85b0d473f24a54434a26ad226a914f150fa4d95242e4b2d7a92530d4129df23d5e6494a7455cac7272069369525ea1aad1464063a89b14537e88eab5f21cddedf))))
(br 75
(br 83
(k 7 12 0x1314a50d1ea1caff3d4ef9fd8c1eb3f8aa3a7edecc98c641b7c2ce3af71de435ea8aa727e8f57290979aec7b89fbfcf318f2f8a9434be2e2b49dbd4c5948693d484d563aa31fe7287f1ef3b56e3a0fa4b13c7f0f58486217dcaa33cc7b9784b0c679bfc5f55e574b)
(br 97
(k 5 9 0x10b1130e295968bb8483197a847c8f95db147090b759f2b323a8aa02e3)
(k 7 17 0x35a164cab4b19f2e32c697a163f9631d67f27f0b8b8378faf51fae53e69e1ea77d8ca78814ec7318cfe1fc5f4b2deeb1d66f8494f25aeb3053f4c88ed8dc614b258e67d0e6997bacc1d6123353229e3f4c5409f42598425a65662546158aec869427198a216385c71518a60c748590171c5cde2545db14a112d3ccae308c137b8c5dbd612a30d62162163a94ab5093dca1519dedf)))
(br 65
(br 113
(k 5 8 0x27e334c24fd4e84a8c639cc4ed1d47d1a395524eddebb146f7)
(br 86
(k 5 10 0xa9254f93cce10a33790a7794e8fb7c7c8671fa69255ea89b1c51966eb18e6f94ef7)
(k 7 14 0x2f4bb3e4f719a3dce61cc915d94a1b5520e6b1379322ec8b9cc85618a9212bb1e429a7e3c93c5499ca59fc58a8ca5bdd4ef50bb0d21bd46a93f4630e67f7a8e57090929c84aedf24fde60fef528685a2a54b549ea5a3d63a2562b2925acd7588e9fb414347e9e709264a77bacc4fdea4b5aa66858a549924aa911a42532a15d9be52dee142bb678a508d3d6129caecf75393eef)))
(br 165
(br 55
(k 7 15 0x54a16b327c8a8f58ea36404ab92f9fbd4f39284b53baba7ef51eae50aef38b8b324ab156cc184a8c7a88fa8c7324d664fbac5487ea8c93569dedf126f70e61eead2a4937a92270b1ca9818a3645e12f50a648b9411bfc84bcd4646deea7)
(br 111
(k 5 10 0x4d9774317a7f9c24951d3f4e123aff3ad5a53a8c8ea2e7b9f293)
(br 62
(k 4 6 0x930fe4f99ef72a673109395662cd26bb)
(br 25
(k 6 14 0x7ca8cbb284733bcf72763d45982f8fc94ff16717519de4f8c5394ef24d767b8a96394c5987a9ccb35d98e990fd0be7918ae5518e55d9de2cdee28d26a7)
(k 7 18 0x37398c64c8a617a1643a3e278929fd5322f0b75acc67a7c4adea4247a9d699599171dca62643b94c23a18770ef509532544454c55e6bb0a64049523e9946d66f70c6185eac717a598b322e5da122718c62a7ca656a8c3f8f55d98e2ede60be43bd4e53cd46a7)))))
(br 175
(k 7 15 0x27c31493548849cc84b35424f88733566bb23e45496a3701212f9718ad7ab1c2ee2e84bac4241a64a84bd47abac7abe4c2a30bb468f962936708b13fdc659b0c61873569dedf0cf385664f869499862a6719f33f45d1f046599c71b56c2ce2a7aa12f3518598ad499c71b56ce63f430cb9a8cf35399ef538c359e671ab58e3fcf93bdbe3bc8aacdd66f)
(br 185
(br 25
(k 7 17 0xa99dacc9f2442993b28272ab67f9c624df296cfc7ad5cdea3146731fc19e499bcc3146a77a90d71b1c7e8a37c9de53b7cb6a12779be2854931cef3d4b3a08a953bdc618f5629be719774fdde33566bb)
(br 160
(k 7 14 0x6f1deeb0ce4f0de7324a7f3dc4a8f518b25308e11c3153e462bd48dbf4de254f584a8c37b7c6f8fd3d4eb378f518b157091511c4f4c8df43a7c928f556a26c718a719bec31fa0bf3918b152a443acd46a72864447aa7c96a858a2a4a1495c649566212f57782d8e97abb)
(k 7 13 0x2ec4b6366392d75858aecfa3bd0b30c948f9e6638b37ba64598c728e7e98a8618abb18aa333cf731e5b0927e3ad466798f170a3569dedf0eb629c659b0c21d664f926969871fa849864ecfd96cfca9d5d4615a42d66719df1b39850a262365af51c2e3638c52a484bbdd6425ee2267f9eead3bdbe6f)))
(k 7 14 0x11310e44e8296acc9f10e9314ec312924b533ce7e3f459c2ce138e3655ca09fb3b5bc59d8c7a8b3709c71b3cf0ea31c230ea714ea97aa5a7187ebd47eb355ac711f2168512aa359982282a327d52eb1463151f42c72c6e82f71fe28c7ba4d13569dedf2365198e53cdf31d17679c646d09435ee73)))))))
(br 80
(br 160
(br 155
(k 7 12 0x3f47b9fa4c4e15493b3adbe54c63c2d633cceb9c8afa6cb71eafd81c94a290392852c95fa9ec5c4f8f972a7a15325769d25bce17ec6c5bcef1865bcfdd6314c1286e59c837a864fd16c727ea37e8ef1ca629c36f31c62aa4b7ce6362e454b14c17bc746f8a73560631516758df20256c0ceb49a1713)
(br 75
(k 6 11 0x2ed4929e3a6b635543a4a022eddf1d0b73bcc57aa1228dfa1eac738cd130ca3398f54ee9e47673170f54590b5d9d713)
(br 93
(k 7 11 0xb92124ad73632444ab0ca3186e344c4a8ef42c89a35ea8e8e32e5ca11af528aeb56901475096291c9d932c18b929295a2e426b673b1832a34815187a94c93a196179d2c34459265ea4949113246a2ef54a86d768f55685111aeb2e5ca83)
(k 7 12 0x3f47288d7a95f52b1cd11d2c11ea57d4a565322e46f40b144198a18c835b9434d8eb4985ca4c37d8d43638c7798c52c4b9205474b0c3315465b97329647ce68322e6f6388328dee294c38ddbc6396220d5a2772521c994f8ad51b7c5c8b963946629a2a9))))
(br 155
(br 137
(k 5 8 0x30c72b1c5390b9fa2c94b7c94bac9893994c0c8096f8ec6ccf)
(br 141
(k 6 11 0x14f2dc732448733c53b0c808df495c2245db3b12639946514e54ad6253587170eb1cd2645917162533054645c49bb6862dcc561c7414d4655d3f2de8b31d870b)
(br 129
(k 5 9 0xad4e4418dfc195718e6b0cc83498cd2e4b130cb753951315ef252025c480d36629492f30e4b17)
(br 139
(k 6 10 0xe10c55192523ae9639db2d146618a5b1c3713c8ea8dcb3f0c53cd4e5b95b4ad86eb0c3959c29c9de2a5d276a02df0a72b4e9639a229d8a6096efd)
(k 7 14 0x16b1a537d4f968f942cf71beeb9c8df7e896b7ca9bdc7fbae5637e96546630d40467946799433f53f5acbd8a36299af718aeb538c527ccf2dda222c5ba5c733adda25ca33347329a3a67e5e6723365a70bac7ab1d871d0f909342dea70bf4a9b9485b0c96bcd8e4ecc718e9313b20d8f6323a9fbcdee18a60bf557276f71f25499b2d518abb0c61a9dd658c7e8f57c9db53534eb256a9cedbf25)))))
(br 75
(k 6 10 0x991c6d52c618e96c10de2c61220dbe4cb1c77b4454b343b4d17a8712c499668ed48aec7a92b1c7132d30b9f90b6f9d61fa85a54cd212c55db0c3d59a4a9826290b31586a3)
(br 165
(k 7 13 0xadc5d3b46c8bcac9b09e4fd16216b123e84c7486be57647448aed6e1637a923173e58e831823c85c9fa56ac468c74f95d8a50deb96391d67a4c5ad09a6a5e4263b4308bd35ea849d27eaca7f8a4c5cd14263a344872451d304ff425f2a3292688c7929092931d3562ef3)
(br 55
(k 7 14 0x27c928c1314c203a8c45c6c9c93ef7162eb12292b1c3aeae4d93e7b9174ad8e56d1bb79cc4f8c331c9da7d015c8c7568b140546df11d3557227d6261b345bcb9bdd1b399d6b71462e4916395a688d55b98aa9)
(br 65
(k 7 18 0x216468917c87512a7f2b4fd1c48d2c6859cc46b35622e49d9cc911eacd8495b1bf4338e3ebb11a668cd5c90e21d82a318254a7c7e91da18fd2349d1cc9fbad6237c85aee3ec30fe3950930c915dadc5bbcc799250e6c328c999c9162e509264c31868d5d88d66952535bec7)
(br 35
(k 7 14 0x18e8b49474c5c58b446390151b0c26d1d589724fa023155acd1822650b6395b42d86731575199e4fe4c2c52a3b4ea369323b50d4ec769ca809f35f4693b0e3290ff1da19632368ba3b4d22eff7794d1cb1d6291f1874385aec31ce66793e4d8c526d863d5018993b518f985b7c1cd1b63a7e7587b256849d67314d767badc2edda948ed1651f344ff334f38ea0231df2a9)
(k 6 11 0x13b46d6f0b93fe369356c630f53e4ed95916adb0c948df30e3631e3f432022ed862eda2e30fe458bb6f96f130ee3b4e522c91388ed7a9bea3))))))))
(br 137
(k 6 11 0x5738c8b9860de6b1870b216e345b1ca798322d0b9f9c6b71da3b4c3bda16b304aba48d42d620fa4cbd55a164613ccb7c2448ac425a6566bb0d6df0f35d8b362a6eeb)
(br 97
(k 6 10 0x1ea1eaa3c1a568b9d65727e3acbd6282b5998f0b1d24bce95184aa34bd3a50b5898ebb28622e7e50d76e3)
(br 113
(k 6 11 0x22c3e69e2faec68a8cf70faff0ae55d768e98e53def3b1fe3fc609f4334bb8098b090a551b448b8ecfc2f93f9d9df1727f0b)
(br 93
(k 6 10 0xb70f55b8eb859dead1d245c2b9c42f468334097a85a8c5b9a24a825adc7b0fa8d568ef51bcc849a26287d102cd5e95a0e3433f44b42d6220d32b3)
(br 99
(k 5 11 0x95922b11629d2f4a910622cb29bcd6ad15231a6c3a4e6c50dea325f0b)
(br 81
(k 6 11 0x16717276d119a62b7c598ef0fab35e9822358a7f18a2f27e19b172b96353e8615de76f08d304e917d6c8891162bdc778ff6f9ea2f58b0b)
(k 7 11 0x9b1df093448ba164da56729cc66856ac47d424a5688f574a0c3a4d1b19634d9061ad3b458cda59ee75bcc9793b9f9be276759e7110e717d59291d7171ea75adc3e59a4a5ea45dd62f53657c187ad8c15e3a23a578bd2c4fc631fec6f316e73b789fa1b4b327434adee45c1d8e64db14c12f616b3))))))))))))))))
(br 57
(br 86
(br 70
(br 142
(br 104
(k 6 12 0x6789733cdfa28cf7f9d6651be6796e75126515e625d622de3ea5232888ef4468ac526e47e1a8d9c67cad44068a98aea5aa1ab9)
(br 90
(k 6 10 0x1311c48f210771beaa17d7e5bc347aad6a90ba524a9288831dcd25c90d19ea3388df308dc1443ec845fc3460be53e1f5467903ba4ca328906308e2bb)
(br 124
(k 6 12 0x27679b1c931fe971ea629929f2ecb71ea4298a6f33c87a5a6494a4ddfadf0a53d6461d61e6797eed)
(br 111
(k 5 9 0x17e878f5919418193795c848c91b0c723324a6c3e7a958aaab2a2c85199ba730d)
(br 139
(k 6 11 0x1fa3850347d2da2818b4cc98a8bf7ad242845fcddea4de2a1752da2c846996e1458e678ef5186b498f53cd2ea91372de370d)
(br 118
(k 6 10 0x7a8f56383a8a90f5c90a48c5fa851fa2d247a8ca428bf3d559baa722a3231d6bfa2c345c9227a86b70942a9)
(k 7 11 0x7e94a4de8b490aa38e8b0d2e23d576a90bb3a8ab210ef384624b4de28b4d1ea8abcc4fb8642404ef3f4e90aa319c27d548a5206a2c84708a242aa48a2a50f1e6ff47cef0f260a7c7aadcc3411391eb2d3f47ed1413d06924443a69b4f3ce422ec74afc9f548850f25d9d49ccee1a3bc62a7dc28b)))))))
(br 92
(br 93
(k 5 10 0x37c8a8832fe1a33e62ed4045fbacf338c678cf868ceef)
(br 104
(k 3 4 0xed1da58c3501)
(br 82
(k 4 5 0x12b1523ef5232ed1ea45)
(br 60
(k 5 9 0x4546ac8488c3491b3c289d4188751eaf333e4218c7533d0f2c61a9b1aa9109f88a0295)
(k 7 15 0x452d45fbb431d0f769ea3ae2e3d56a6f8e137c34a0849768bf8892224562e917e455827ba5b1f0de4f90efb12d1be87bb4eb5f8df4d8d522f0d26d6e5c58e3722a7696a1829f31d1737cbf17e8722eb78f8b737c8e3b490bd5157d8a91dc9512a69292917493422a45a06933ac7b5f8ed6798e6f8fb37d362a50e63)))))
(br 112
(br 126
(k 5 10 0x22ebf32c37d2ba2d444cbe5490fb608435f90f3ed97313245fc045259339)
(k 7 15 0x25c65bccf75351b116ff0cb2fccfa2c649b8aaad662f90875156a8bc4451539a094a8bc04a8a3e8b8cb1cabf17ed30cf919a6630623ff064d18aa5908c97b85fcc636315319c94180bd43fe4207b2147df33d2068d8cf8c9821cabf32e22ed08522c97c3d7e3053e2fd9e17e4fc9c4fc0d0f7d89f4c9230a391a367ccdc65cadbe3ae2f0d))
(br 117
(k 6 12 0xef1a29737c96841d04a53b5826a8870f29964a7c17d2ed30ef6a9e643da681adc1be8743d06778933b9e65baec9896ba28f51767d1fe8718c8ba093723f0308753769bebf)
(br 127
(br 141
(k 5 9 0x37ccf22e5051749afc3597349aec45d7e85976d1a2cc18d69f09f198cb37a8c5d99ed3)
(k 7 16 0x17c5728242d93273444989327741938717da2ebf17ecb33c9b09f21e8227630697551e56a21e2e21df620c4fbee4ea31365f92d0cc6f0fa379329f1ec8326daa20c65a8c9b2fd42c711942d8e8b0ef1a2f33ec49c5d2e4194b3ed175f99e4554b43467c7d36d329a4658e2d469a2d7e3e4bf3cce34650ebb0afc6496c5ce538d2b42e82505927cbf4a0aa65061658e768b88326ccb2ee56df))
(br 77
(k 7 17 0x25c8ca2d15232ed3247cbec1ace2269233b51f2f923878ed9784c91f3de968a915819dac72d416b0471b253e2962f9dac740cb518f0f5b8b51ee1e4ea798c66f1c70f4b863a648abec43646ed67cc4df0ef2dd1f27c90b1e820c4991bc972e291b3df645523768a334d6a31ced455bef5)
(br 122
(br 106
(k 6 11 0x8b1166f9c49914aa1184b491f42e5a2fe36295ef311231969596a07410a1a5923a4a5ea692d2ee630d05dc8e9e4b48757c5da66824b5be2fca0c8e2f212cb01)
(br 141
(k 4 7 0xbf324a8ad4a7c8c8f93f0b17f17246ed)
(br 134
(k 6 12 0x28431c632ee6248a4650bb42de464b9515f8bf33df6b10427ea72c916b2ecb5969be2ee72f924721)
(br 162
(k 6 14 0x171404a1029144a123f314047ece5ca052b5bcca8c5d5f2646998e5d96e89176afa86428a85f98f31225014ad0445d9e6f91648d7e12abf4b8bf50a2ab1117a4952ed)
(k 7 13 0xcf1a71f0a4b32c5ac422abe95d0450b265a81c5c4b97e649a65dc54938b1883a0cb5318bc8450469c2ca0cbe2a799f23ecb525eafd06423a496a2a7eb16c724303242df8b8e53dcfd2033917e69c86473719e1df0b8aa5e7ca022c5419095720339486464c63f53)))))
(br 82
(k 7 15 0x458a2d0632e53a4c51f6509d2a487da6f2342e62fd26228246e62e5255493de32ed1da45c98bb52a5052d45cd33edcb153443e8f38b9377d9a32127a31c973190f2150e4b5e690be4a6a7639646859f2319e66793113972a927ea7a4a9ef192f287c54f9768648c7359069f7d9153e5be3b5a327)
(k 6 15 0x2dd3231cbb3550f768f77d8d56fc3438d2e3599e3b8fd4184f439f6498515fb9446465bf6822662231dda32daaa91323f683491312730b7ea1aa6a5a62b44a49de4dc96d25117290af9)))))))))
(br 160
(br 111
(br 79
(k 6 9 0x4ad2721d232469d8eb384c535937832c696a563d6475b10620e4e4b8b991a370b1363255f3b91693)
(k 7 15 0x1f247d2a314ef4885750a1c708c6b10c937a1e5cdf61da7da36e10ef70c74b18579da2e9392743bd57e930de830e15893710c26f632f3839da5681aa66f65a5c508bf4385523e993bd062fd26bb23a7f886315ea15c6f18c99459235d906c70f242cfb2be97528a50ae7f9e50e214915892621ca12c450a4c9596887344b14ea8c518c9858d649a6c4b9361acd12ed323ec5da854ab3))
(br 99
(br 76
(k 5 7 0x3e47da3e5d992ff08b309128f8b75da9410cf9989fe9b)
(k 7 15 0x15c3f47ebd469ae463458f53d9461150b0c6f54b88b34d0b48ac49b22a465da3ce3a34c37a85ea22d720fd36b705e1c64ecae1997c96bfd0f4b861062972ec7fa1e71a2d4212aff05f0f7d8ff12efb0d69b69a947a83e87d379625f1dce34b8794297e3fd063d536c91423490a4a8fd1ea4d9e44b86b45a943d9a485a14a217c52a2c50a6c2ba149512a6b1f8b71f66b38ca9315e69f))
(br 95
(br 93
(k 5 10 0x27a2c692a43e8e922a4249c58b9434bbcf97f9227aa4c831ea2e5267592287)
(br 143
(k 6 9 0x3e5170f993891818b93863675a1c245a65bac4488fb48d0e43d6e7b1063b4593150a236e14a8fa2dcf29f)
(br 73
(k 7 15 0x3f4e13150116a62cde4fa9618b7957ca48d5a5b2c429aec62e4d52be6ae0e560dc43bf5515ac4eca6a67dc9c62aa68b22a2bf8b1acfb5fe4e386565365e57e223f5298bb4c3fcef70a028a91d21dd2385177295339437c9df31b0ed395c2888e1464ef5c95b3b4e98ec3c5c9223d4d6495f703)
(k 6 10 0x13f1b708d35c9ea758d31070f4dceb46c1690a3adda87b795ca288ea52e11633b878437582f19545906b112eb769d6c2c84590c22996594388db8443ddd6e27ccb84d2ea2c69a45621a50a6b))))
(br 93
(k 5 11 0x21e69a4c830a514b1f3bd0f418f634c50a0c8b7a9d6b73fc11f5aa0dfe91a1e87)
(br 105
(k 6 16 0xa52d4892663e08a6aa44de394f387a0c8b4bc8f9ec2e9ea22e4597e5e525011c25f3ecde970e51832f2f8e137a4c649327d8de6896260a2e45bfc21a6c3d4fd2b695b14c14b966ef)
(br 91
(k 7 14 0x15d0b246a59e63d95f1c2b3132833790b354b94f8e3978838fc9c85a2c5a865a476f49e3f030ee3863e2f93e5ac6c50bac509377597232c4dc8c658c534a338354cae56d2b1728326c4eb2c76ace3f0f)
(br 79
(k 7 16 0x21c7f954ef12a20df6529164b9fae10e19bc0c70a6c20ca1a29feeb0a221c42b856b1b0d67193b1f84d0fa92bf4f5708794c86b0ba9943b2477899549ea2a53652b54304c922d0a308ba348c926d1d7e830a5c28a846952b148e8b5264b17589752b441e4d15a91126d0b2a50643c54c0d277d90e20dc2b9)
(k 7 14 0xa31ca1c25f0be6f6085f3bc30b14d15284d9bd921bca79de3bdaaa993b4b0a5978f624ddf271c7031c6395c24d8e352c3d961bca1345621ea4c9bc68ac566972be2cdc249c164ae3ae1671acc8b1169323625d2671a8dde2d441893378c97da8dfe10e1e32e3e87))))))))
(br 150
(br 104
(k 6 12 0x27c5d3ee2221c957c897588f73e4fb4cb3412eb73298a42d32475f29109f5894588bac779252e91558a023be3ab91f64547bca4c55152e509a6a5)
(br 111
(k 7 17 0x1965f8d64d8f523a9bbe4953fec62cf1d3bcf91facf2e6e61bc3ca5c9b25487518572ed66474d58bced1f17e16acb2ecbf498bf4593e59c6c5c6767cae64ddfe8fbec4d87d9d89720e3a20dfe8bcacad89cd8d9360cbb95c2c4195b1eafd3deae49cfd474b93294543656475d323)
(br 125
(k 7 16 0x1a6b12649312e1aede31e1671926ff1ea7f9a632e4f2f12656d8e59c3c27c7c938859ad1f48cb1a6c9db8d8e5996a26d8224ed5295729f1fe4fa3e87a1c938d57f89da5ef594a222b7277cafc798ce4997e3e61e2469b63b3c9b97394aee859ca91939978e590a56f7)
(br 90
(k 7 16 0x1fef5454868eb3a6623fe2ad509f3d66230a42c91d6484792edea8cc743d64329067c74d5aaaca53e9a9287924a4d9a47fa5662f9145a59722e63a34c435464988627d6624da74b7590d086ff17e4f90eb97494b72885a4e54bfca5b35f227c64a5c3cadd294d84b93eff3ac62b34f91fe62c752979c44749450f2cd6a8f594a3a132f54c5f2a114b10da5bace526ccabce223a6523ae3a3fdf2c1)
(br 139
(k 7 17 0x77837a5e5724d0b3fe969733c8eafc49a2cb704ca2ca35092a15ce342d2e20d925fb1c31cb750a462c4875faec2963a22d72395fed323a6496267893698a5a4cc9354b72cc77a1d7f1b0b32ecb7778bb7fa3eeb)
(br 146
(k 6 12 0x12b13f01465152c63bc64d250da58c9718f375cbc98cec7aa02b28f5649aa86c8c5892ba690e3d51f3ada6536323bccf64c2c8c992699de939457590d5f8f75cc444d8c77aa6231d924057ef9)
(br 76
(k 7 15 0x34d2712f1116e699292ed557aa0231d4a4d89b669df2325280a22f33fc7b97687cec335422dda664c6c7593b798cfb1a5e1e6c721c52adcbb50926598c72df6324e932be7fbcc37acd2e25ceb31cf364879a36cf12eff2530f13635cbda76b)
(k 7 11 0xf33944f8a528d3648a844d93e52c3c93136c90f3588f5648b752b4c53471d654a5347fcec919d5924ee523247927e224bc3ab05f2972de38d4b3cd3b638f37b9762ee362e48dc645ca561e18e77c8c77bcda68b))))))))
(br 151
(br 139
(k 5 13 0xb3324b5a58f31d6c93bda681a5cbb1a63ad5b4badc35b1c51b3c40d2efb2065d98ebf)
(br 95
(k 6 11 0x1113948abfc59bd488bac4b90f4f99ee112749af65b9163a4aac9d157a8adadb0f5144bc9d2b708b727d031edd6ed0a9465da8092724dea27c8b7088b75c94708c58194569848a4c9f2ce4e49dfefb)
(br 125
(k 6 14 0x2761ec1fa4c1f0f657a58b2384decb26c4ab4ca31a6ff116529fa1fae1294f549cff648e13fd825ca7c9899a7090f1eb217b8b324da62a606cf)
(br 118
(k 5 11 0x32c5b9d6b53544b8ef499aa4fc652313eb943cbb14a25e1e5d8dec71762e459b856acf)
(br 90
(k 6 12 0x2643d8f540d9659a5c52d0f2ed277c9297a9d226d03758eb77adc4ba1e325520d68b6a8c93e89b2e5269f0b33d9323b93e5b869bd526cf)
(br 146
(k 6 14 0x26c91bdce32ec43d8e3784f5b90f3853e91842912f7484933acbb1d70f958f7464f6a113640ce30def93ad3e77b247b93659976499ded30f58198e51852a4c5731c14a573e9329b2dda6cf)
(k 7 12 0x12152c3f4c5869aa525ca8ac3c7e9ea8aa7ac912e63b4c9494b90a0631c48c9d0307bada5e46534d54a4afa529d9ca978c8949824c9665898e970beb70becf6983d9a67fa5c4db3cc72069394a9f24e5364288a65934f)))))))
(br 149
(br 73
(k 6 13 0x34dde87a5c9b3fc43d92305424b9da49d0f46d6a17da29f2d294929778609555a9a67dc9c5ac6c42c3dc24892e3ed2945cfd7fafc3bc93bfc915f8cebb)
(br 93
(k 4 6 0x48c91877879a65fa0c588f6b3)
(br 95
(k 5 9 0x10a9f25d6b34cdf1223853e6b13e4a8eb92a2e6f95c2e4eb1c2ed3ed3f1f)
(br 91
(k 5 8 0x24e85cdd1f18f2327620cd1349533b486cedeead8ed3463f0f15f4192ed3)
(br 105
(k 1 1 0xef)
(br 89
(k 6 11 0x16adf3ad4b10627d2e649ac1829f5097f7da9664bdd0f1be6f0de918fb48d3f1f19a6493793a3f0b)
(k 7 16 0xa9c3cc92bedf3fc1e4c96f8de87a5c8f89b0a2c131cc50ae35a168dad66e2c66b3065742c63983359832ba1654def3724b4b1f35f648419bf631539ca8ab3a6f0b5cd4b1674de16f747df627af93b4a9a3f11878688a56097264bdcc71de9c87d3d5fadf27698c3e4652c35c9d1f45450bdceb79a7c7b8df22f4b57d2e638c1d8e1ecb)))))))
(br 158
(br 139
(k 6 11 0x1d659b246fc65232ecfb2fc379fe2cca3678e938470bfd7e464bf6f8fd64ac45995f56ca2c8e422de0634d1f8a9238db548d8b725cbf294c9a596f53d4d2df5956e6e4dd4f56e331d)
(br 143
(k 7 13 0x3dcdf0ca92aaa769be2dced2ed430f1ee395da6fc6493a068daa64ed1b8786aa7ced474cf2dd03a589b2ecb75bcdf91ad46693b21dbe7f90f678e13153efb1da6f9f68d8b93fea63af0621e0654646bf1f65997e7b94f1ed6ed3)
(br 141
(k 6 10 0x43c359d29f13e5db7c768cf8e93270a52b524a8ea5232dbec913e404e98e9252ecfd918e994afc2d5965f8d6ff0b38e94f949fed3)
(br 145
(k 7 13 0x911770f176ed0dedf0ca8cc944f982629465b8b75da842958a6099a28dbe27dda971be37d2e4d87b4f90367bec93897708916f8e1928e17dafc43e4a27dbe7d9ee3ecf6c92063d931329d2464ed3549f1e6219c67b3a49a3cc819ece9948cd5dad45990f4d9ee7797e3bd2ed3)
(br 157
(k 7 13 0xe11db0f354fd3fd451691f2a11c4b129f314461ea2ca47685f9aa7cbb4c917e7fbecb5868b121ae118a911ab511aae5162c18cc9c498931b976b5b0e2dc52b3cef768bf1f30f23303515be2525dc3e9e43def1d1d67d8e53f69640dee2c4f90cae1938f91d6bf324b5abc946a8d57f88b88a3b15)
(br 147
(k 6 11 0xed1f7211cb1529a3acb92ed6a33ca4bcd0376949929bf1d1f643e3a6494af92d626eed819be37cbf7dab7291f6465c2435925289727d323edf2314fd94a3a58dbeff)
(k 7 16 0x2a6a7a73113e4a6c74708498df67ab7213f5fe1a6ff53cb9242cd889da5969a0f770973113e4eb929118a95b52c5a9da6fb3ca5b84632e237dc2eb38ca59d62de42f38e8f92c6a9c76b211d6f9a64761e53e42215ef533ec90bcc6fc0e533723b31)))))))
(br 157
(br 95
(k 7 18 0x3591b22b5b2ed1641ac458d25444bf891252ffb1aa63b52ec1306e51564e2336b1ff55117298d9271f6f52e6063ec86a52e12e61e46c23c9d76931ea5e4fb889271be59c7daa49dda3fced2db2543df28710621cd621d9e3d526c90654b9066792245adc5ac931648524a8a9347796e795a8c740cde154ef3e893458ff385f69f)
(br 100
(k 7 15 0x11d18f391274b3dc53e3b0f1c245d464d88324ce31d75b4f87da7cd5438fb1069f2644ca6d8e7794f7b91d273255c531465be4f0cf43cf731c972669e3e4f52530d5a854a7c471c26f1f286a1c7cb1c8dbbc9592a2e1ac9b255bf5713617ccd2cc9b678f9438a5639947a8b18ea028ba22608d57989f71c5451a6225e5228e36ff)
(br 125
(k 6 10 0x57c7f92f4b1ea233298a9297e9f2df12548d3e6f8c767c0c33ce19491598a3f0f21e88a1a13c6a9964af721e4a5fe1bc97588c76a90d3f5251e7152cd3e4a5f327)
(br 135
(k 7 15 0x1fb294444d8729de835b93119a7e9f48b24d3e20d0f4f16e7790e4985f3bd762ed66ed04894ab74190d438adc753ed11da9892a80a32df26223b5b1e719a791d21da23f5be345da81a843bc4fbe63a444a1769197289f1dae53be1a26dd2b504649c768ce445ca9160caadb557ad9237b88ca1acb49a5c8684bac511769494344bca5a254dbe4456a445cb15)
(br 90
(k 7 14 0x472a6872dc9f0ea5cdd681a0c3aa3a285da6f126355fe3562a970a32a454a1c70a4d9e23e67a0c67acc9b4f9de2ec3b26d6e24d1d4bd2c519196f916284aaa9292d8c94a229d1da8eb0474d464e3b4f9595ca24cb7818b7758932dc9f3a637372a2818f9354ca13ecf37eae3d5d323)
(k 7 14 0x60ca5d3cc1b7d571be9f18e2b6b716f5f24c873794b2dcd52edde06f92982459234c8f96893c9cba53e31e3e1f32518f291464393f236f9177fa844953e3958e33c8b22ac70c727cfa27d53271caa7c0c939fe77976eb41971355be0a97e8eb8a9ca76e0c7584393d6c49d9632d8258a4d2f19))))))
(br 155
(br 127
(k 6 13 0x53c858ae4991545cfb51d2c7d983192831acfb4f99e25cb1bed472722c26c7da4d5ba9b06df0f3132c522ec94b96a2643ba4d9ed3146eb09393a528a94d8b9d6bf)
(br 79
(k 7 12 0x127334ad9ee22cf756ea660e363ddc71d24e7b9f27189338e0640df7111c65f927418f54c93649e9e38d0e324c516aa91ee9b2feaf2314b40d6a1e5313161e7dbccac8f5768a5106df142d18e8bf5893247622e91f66497b534cd3145d49e222fcb53263b15)
(br 133
(k 6 13 0x106b728c9b46cf70914b93646d6e6f074c9d5732d06245ee8d8f7438b55198e3ed36cf0a19c925a5aae648e10eea132636749d64462aef)
(br 124
(k 7 15 0x7790e7924e37dc28ea84a58b793a066fad4a78ef5a89b6fb24a7c8c67bec275265b96644916bf1da729237e8b7324cf56e3a4e4879ca81d554b56549708b5439273159d3b460bf54a46c6892e45c7468bf59a652a68892146dc252a9e194972c4a529ac92fe3a6690319f2546deb6d0cf3145fc941d63ab57086522c97668a321cc7528cf22deb570de778576f92925485294e5878ed37cd1509277d97e91)
(br 139
(k 6 10 0xcf34c671beb321cc72fc90a362dcde34cc9678f53857e5b465534e9455beb128a33e9ea68598d374b3cbfa58bfad9d6719e71d)
(br 142
(k 7 14 0xf725279a36b70c71f84e2b95b5bc3c5bce35b9bc43d6e69bbc2c50f4ba4c929258792612677c94b7245a6cf1de7a9d643c87d2d233adda62922bf2a624e0eea6bf4999e8cb7c5186919e8dbb4e33cceb3bcd1498eb49d1546cd35bad4a690d92953465be3bd6ac9)
(br 121
(k 5 11 0x1250baed252e1242c91ca778729ea76a03654950391925949a44a61e3d5256792eb1)
(br 148
(br 88
(k 5 9 0xfbb2bdce92467d8bf4895174bd4869ea4aa066fadafd21e3de067ac9481953749a254df715)
(k 7 13 0x2647a9bc872fc768bf7a9de931266b30a43eab5b1928cbdc928b1b7cd12d491beea23d4bf494efaa8f5494fda792716f591daa92fca51f67792e0ec6f5fa4ca7a1e5c50f5464f5b18e3b57e6b1eaf7a99250e1336a63d69f6521a53e4b511ea7099b55c49a4909ee7e8bf0827694acf1acb29a6f7a99c637c43b3df657))
(k 7 12 0x2114ac93b4679273d592692aaa29a6e10d31eac938490c0493bb59e1d269c9eb63d5ef5316e2dcde34cfb679251fa9722dbe22d7eb124e3b5c249e46719f65c493c8c7bbec5cbbc3b5c25cab30f1dabf348348fb67919b8ae4768fb86b871233d9a43c5aafd4f24f31336a63249397266c3c7db3c76afd6311)))))))))
(br 156
(br 139
(k 6 11 0x11d172888fd708cf3fe3a5356a3ad934b23a8190b8fc648889737d635f1266390e4b9feafbec7e9253f56323)
(br 141
(k 6 9 0xcc7f9c28e8dc7b8bb6f87b3a56b231c23b56b1923a759c250c3c3d9fe2d50e4953e455bec90ff6796ed3)
(br 143
(k 6 13 0x4747ab7d013948e9da276aa4951d50c3c295da68c643064ed2d0f38d03a690f37c7caecd1918bb8e90b94ad48895f9494b859fe3de46fb1f62d4d15b94b5d9fe465362658ed3)
(k 7 14 0x18e3b59e70a9b1d44486a4a3442e4e1a99d61beb71d2c6ff8c877ad486b45256989107b3a6a671a0751206d387887ca49f2c672bfdf656ca7b4c28d7953d25b19291bf55adbee17271ea5da3a948c738c3d9929f306cf1c271c3c7bbbe4a3f4a699f1d2e5a22cc8ec3c67976b5768719d29f122cf7d893a62fd2a64f9f2f512a7cbb45cc74a2c64c1c95bf23))))
(br 148
(br 164
(k 6 12 0xb1c9c53e4e8fb4d1707945c67ad5557a9f233ca2c9cf77692786c8c928a57ec648d9c679a9e939eec91e681a3b0f)
(k 7 13 0x68c9d1746c7aa368ba4f032a71912746ea67cbb430a5cc34b8d54ed5364e2d51934cc98d8f987969475fb4f0ed93ac64963616e2553268c9c779575f96f1b45da64855b42c556b72758d177d92740c69c94938b57aaaa2d5d245d7f7ea547aa3eaaa2276dc47691f33e063be361edfaa91d2d115734cb57a9c2889a2aac86464952747cb545c8ab4488aa63345))
(br 152
(br 139
(k 4 9 0x384386467d9928cac4a7b548cc750b)
(br 135
(k 6 11 0x21af94944364a5a9be6890d1f2d121a7ed3cd2434b981c8c6aa46acaaaa6a9f111e625da23f69e47ca7ae50d38e071d14f8ea3719)
(br 141
(k 6 11 0x7abe4b5b84ed42cabc74a78e33a53e285be3959f231963ac65bfccf3856b191f22653e7b8ff439bec924a64aaa4887ac94df918a5c94df8e9febf16624d7ed3)
(br 143
(k 6 9 0x3548ac4493c2d1d1ca8a9da8ec64b89e654e1688beca99363fd8e7b95342d033cd6e33d76d31c27f8d37d8b1758c7819198eafc3b4df509a67d8b79734b29b5724a76d160723)
(k 7 13 0x125324a79a25dd6a648b569892d4c76c0d7f111a3a99f632e96bfa92ff14f6987a9facf3fe965ed4b7dc2c544bfa594f7dbe43f499638d31e67ed1479c656e8182dd064d9f6f70b73ccae49c4da5e1681d3c63b8cde3a486bb49296e5db4c92b2481ad463bed9e3dca7d2c7a99e515ee71d5c9089b7b97b719eca28ed93a06e94f820e4e7ebb4abc9493bed7e1da7e9f2515ef570e2419729118e5cba5bf23)))))
(k 7 15 0x153091418d14bc64495ded31d63be4abf1c249475ad4d16985a979a69c292d4ca6d6e322d54fa5c742a711354e146d6a2d5326fbfc7497ea6bb4a488ed2e3225da6f31fe2ccf724cc725cff699c70b05152921589aa888e13556a485114c848c74fd688b914a43d24f521aaac44fd76959465bf2329624286d6c8cd3e46535fefb))))))))))))
(br 76
(br 93
(br 89
(k 6 9 0xc934c7b37ce73ac849114b52312b0934e1e216b52a4a53259e87073bf4a5bbc8796ac58490f39dd629f0b0a2fd315ea9f)
(br 104
(k 6 12 0x46c8305ee307a9fd6e7f8952026292aa58a68d4fc14af813c8c9182e5f07cef38c534f891a4af53bc835ba84919867988771c3ca29de588ced3)
(br 80
(k 7 18 0x38c8d9c6ff0e309212cd3ac879a639cb99cf6334e5609cd642485c352921506425c6ef1de17cef279c6408adbd4eb39c369ac7994ce33f85f41adc918e72f9de1ea9541b7c3d4235ea74a55491c51b406460f9ce52c91c9ce72f9de4856346dc639ca646e1e9f2461fd0f195c6425d2c7)
(br 98
(k 7 13 0x4b48d1930f23694b4c2554a224e33356ae720a0beb5234fe45adc91b7c6711ac71ce871fe1841d9c5c619b0f39ca60f4be1c6339cec90a68d3ea7c38c7f22d6a328f221c8e404df2b64aa4a3d5beb511c7eb24651e6462032330dce1fe7f19ca922da66b)
(k 7 13 0x11b3f8bee749c5abbc6731c52982b710539c3fac4a32a5061fc872169f5a8b53c9a61924190d1a679cb4935a8835191b549fc8d99c73a1e9f7792713b46dce7f19c8fa1c6492f469fa9f21e4bd3e33bbdc695)))))
(br 89
(br 113
(k 5 9 0x4dd3e27cde8fc6c970794f9de4bbdc25dde7da3f270971867bcc5272930991ac64244fc16370f)
(br 75
(k 7 11 0xd3b08fda59630b1da729ea48602f71865b87d708f7628288fc2338a7c939d642494bd5ee55c9d304f785bbc3f4c518a9f359233d50953c62cadeedf084b1469395053b5ef0f09bbac8753c9bc9e166f)
(br 103
(k 6 11 0x3d49b24632a5ef752c4e93d4b52f728953d672394f548a02d309d849368a9277292a768453b54b0f0fa7287d7aa1ac921a3bc797090d0ba794a470b7dea3d5122254ab5)
(br 111
(k 6 9 0x1f44ab147b30cd118221a3e68a0c7b8c53890f659631ce792860210cfd419dc738eb4ec84c8f06304d1315ee9f09b32c70a0e3e6f)
(k 7 13 0x5bc51827a76eb28dcf1f14b28dcf2f13b4c50930c434e5275f2829dab78fc3c3ed01439a69590910a54dd6436128726e1e20c75a130f338c53ba5ef71ea20d6a275f61549b21a96a55821e421bdd92305aa62864987271931b19262bdc509adfa1c47aa0c6f284eb688eb26cc509d619d64d98af78789b73a7c699d62864e43ccb325ee39e16324f743cc539d3e39d6e3acc939cdeef)))))
(br 84
(br 91
(k 6 10 0x471ee6b3a4411943a8ca3dce743d063dd2e699f4669c44b49d4b87d0f5394fa66c143fc3d063cc833896acb)
(k 7 15 0x2f89f618e57597469a744bb344f9ac3bd4638c936390e458e761a543ec52cc72f8c7719de35a5ca0a0a649ce9f629627d1468318a3153e5889119a833258e6999e9b12f2d48307f3e96a2d18a3f90d4b3cc6f4b821a5cf724c9b638b567b2c20a7d1ac6562926275a64a83120c71144c50fa87a5c87255866599ed1))
(br 88
(k 7 19 0x28cb53546399a1dd8626dea5ba84396123edfe7a92b6190d3fcd54dba45b842a0c71394d550b8c3a49311ae321ae16387aa6cc76798261a548f8a35092e20c20e1eb73eca125c8b37c87a16155429f6692325e4e42dd67f9a643c776192a2dd9ed11da6aa821e6b737d6a20df61f5224b47bc345ab35153561ecb)
(br 91
(br 113
(k 5 11 0x3f4728a1395ee106e54e4f34be4e8dc8c9b8c530e4e27e368bad4315c246d8705212e7)
(br 77
(k 6 11 0xc71ee13c9f3a58ea10c57b91f63c1427ad4e70c532e3e435ee67c3c43d0ba9b0679bac31d0f8f9ef03)
(br 101
(k 6 13 0xef0c7276859df6308af330d2e8dcb5030f511af330e4e8b91645c8fd053781884b9636b519a53cde106f5384fe8f9870527646c41bdcefb194126ef9235e639537819870f)
(br 104
(k 7 16 0x10c21a1479b1475067a0c752269a7cace2972d2c6f722c3bc6e0a20d371472d46d421fcef4b85347da6f510539dda25ca13b69a1f4509067f33e5aa51e61d4971fcfa3cd123dc7d25a7f418e70867920ceecd0f74fa1e43d06c320a668fe4589f3bd2e3d4478d9ce47da66b)
(k 7 15 0x27c972023ab4c3792d405423284328c7f39c9f388451eae512e7511a394fa911f2f312e9f2f88fc3ca316a469fd0b11a73a44234fe1f88e4b0fe9f3b87296a739e67f17c3f1d49f35b144b946638c7086711ca218fe5f11a829ce773266b62ba41d49f6296f358c57b8a1879d267bbc0f58a7785f22cea798fd80a24a298e609de83)))))
(br 90
(br 103
(k 4 8 0x7921a3fd2a4489549916cb27cfb)
(k 7 18 0x87bbc64b7c19671bbd06628e3798a13a9ca648aa9549d1e4c51d6c96fa8c8b0ee1dd4258c8b10d3f9de1458b090e23ce52f526285a9596970ee32cc91d47cc3dbe33a6c719f67494272b9c314f517c676f8c52848343c418e387c252e10e458ea4b9538fb14e973b0c64846cd61e61a95779f623e95434d57186d1aa7f1d4778cd6a9e475b9d42285d24b4929de81b3485a3e71bfd8a9f06d4d90ed3))
(k 7 17 0x64926315ce419dc17c2fbfc90cbd8a3fe4e31883698cb84a5c49b1c21c649f501659de34ccf6889112ec725acb628324e54aa02768e53e90539512cb22a1bdfa3ee1ae324e67986449d6d11de25e463943ea44f37d8f94360ac5518c73fccf3bc779c67d90562a953631439da265a0a3ed8aa34e87d98ac730c7dbf4ed20264a1a154d13160a46ceb728e576a8c7eb4d42c118a9f)))))))
(br 70
(br 95
(br 93
(k 7 16 0xf6299fcaf93b7f8f61c49e69963256c134c7b08e851ac7a94cfea1244388952b67b174df08e715084f1da4c49ad4918a1428853faa463835d5c84cad5b0d73b339734acae56c3b4ac849728b9187149a7c388d61126b54a1c608675490e83)
(br 73
(k 7 16 0x87bb46f116819216f82fb044db2c829ecb99c5ca3d47b212c130d921ea5d184829b4159ac27994219c522122574152f30e1e10c278a2c10da7b3aa84428e232c2b974459c5429d12a214a10e7238ae717290910af530d921ce6548ac4aa8b1275ca124eab52963598e878e7818719390a9f0be358f5464653456297)
(br 103
(k 6 14 0x2dc345625ca0c5c96e891067105e358a62f8b90d8f6194de4756e448ff43aa443cc954a545a4e24287146d035c87d172e9215529f172769f63eda69b)
(br 63
(k 7 12 0x10f0651787b3247543d2aa11acb510a318d61752a44aa476891328ed4485f256b91b50132c72a05422256a1da439d65a9d47aa2e9154adc4094b1969d20421b1d522130f21ee51d56a3a4239be9558a5c3acc718f2d395521bcb52a53a83)
(br 143
(k 7 15 0x10f1be4ada65ab0631e468185c95d038795340d6e9b0b52e53609a8555437b2c42b0c2badd521444d4149dc5d3a73a0c878ed5c84d0ce892e429a0d5243d2a40c42c3c9150a1c768b5c9d0f2d6a68d96bc184d49d1b2dd8621c63cbe061449dc3e4609a7120426a024a98ea12a4b7aa90f24e671eac721cb73c8c1c9ca0c6cf93ada246dce9f)
(br 183
(k 7 13 0x1bcdf0cf0f1d2831d2971a68716b98ae6a992140c8727b0f0754d90e2995541d2cbc909a58b920e82a2d5e4634d2329a43c0ceb9b8cb0c63a9f6284b570a6ca9212b7978a98d95c198328e268ac493c24c74b8b50a2a12a50e4dc109374298ea941850a6e572dd366b)
(br 43
(k 7 13 0x21ce1206759bf372c61c49b92e0654dd63adcf3b2072f45c50c6c988a9a09be10a4bc3ceb37cbf9094dc0e7620641cee2e2a4aba7c7b2de3629b3147488d052d27691d5d8712f17a594b34d1b1fb231a28bc0cdf9b8c72968337c7b23a9726cb19bea5c8e5783)
(br 193
(k 6 11 0x37d373ac475274de469e9d661d5c41b2c45cb7354ff31d2e508433acc32770324f7716e144ce70c2484b1d3e1064ed234fad48524ea10ce1350aa9439366b)
(br 173
(k 7 14 0x4dda63eec60f6e14261e7592b45dbf8f1a68b817b7d274ac5494993977aa98b4524f379192b758cfc8c6f3fd9345e975725e25c82a7d236397721e1e4dc836fdcca592e439064bcff30c86cb1522128725cb11da8354e4e8786f6fceca99539ba5e12e3309eb721da657cb72a610d96aba5c5aa1ca1276356129f9389720c9b6f98e6b)
(k 5 10 0x2c487033a0c33a5c662250ea908b43a849b24e0ef84c9ceb39d6a638c710ee954a7c75a36b7))))))))))
(br 93
(br 65
(k 6 13 0x84909215de4248547dbe7f04e12b2ba0aa16f88ba84e37796a2e562770fe6f9c628572c706b3b437508a968a1e4ad3b5bd0f38ddeb70918b57a922a36894a29572cf0df5c9a28694687)
(br 53
(k 6 16 0x37c4ab3cc72a4b71824484b5087d39cd33456e5a8b7549627f0d1b19c655c609be5b8ba809c6388c186b444a8e538a8425471adafe80b1646778e373a7c18a718cf234f9a62555287)
(br 113
(k 6 11 0x2dcc71de7f91c11c5361d5745e76a7a5ee707d0eeb72a4b53f9578f8f31311c6ae3b346774fc8c3f48547ca7bcd5b1e72f4f89f639df0f)
(k 7 16 0x932968796f5b0853f96f2b1a2314853f8ce3b0fa879ce9f0d58088b339de0fe5d214815c8809e66f9f2424a8bb52b3d573231e63545a9c4df5cc3c91b9d3e19c812823047633a569f1c4b54a912414799677c96f2343da234c6f93f730fe45dbe5b8259545d3cd3f5b08537cfe5b9054fcad421e647deab92dc4ab4562771051ab0f4f99e5b8571dcb133ca919c50adda637d8646c3f93f4b39d4653))))
(br 84
(br 99
(k 6 12 0x3dc5c9c67bd3caa9db1f43c3e8438b9da7f1967b0f53dd4215d1f1eaf7658fb71a8c20a6f658c3359da930be5aca4bf44d50a7c4a9d2449a697)
(br 88
(k 4 13 0x29e3fa1e8368adce93fccf0eae738c9712e95)
(br 100
(k 3 3 0xe30becb12ab5)
(br 75
(k 5 8 0xb71463f5860842f9f56e3bcf6d11862d5f61d50f102b530cfacb1e66b1961bd8695)
(br 79
(k 7 11 0x5328c851d2518f5414a51841197d6e678f54156a7d05ab44a5798e7748fb1aa4d1aaa521ee7344be47ce734506b9021c150129280bf4768e96a93586738308f52889ab715428a145d68883668c339d72a1)
(k 7 17 0x254e539c8321c719723b5423d49cb4450bb444ad468996719fc3b542718d68728cea0bea10627d1421f5967f28c6aa1d2202ad3c7f68a3f27087033bc96a3e3fc3c5c9a271bdc7386f68942d3418f5196a172adc5c996359ca108ef41a2c678ef1e6415d2415f6cf5c8d6509ce931261ee2fa0c9125e4f1730f5b8ce05e2dd066f1064f11f719f70f439fec3))))))
(br 92
(br 67
(k 6 14 0x5320c2790131a84952d4668532483c8965d0ae5309a4939cee14a689cec13349d4187389a5d1d54233c3c95ce214c33ca6719c4ce9f32c2961e042a5799223a8e241942b7)
(br 79
(br 115
(k 5 8 0x47ce318237d0f8894b40cdf8e92d6a9d429a3e71ab33b126344538d9d6719f705)
(br 104
(k 6 10 0x3b4829f43ec7cfb19a7d94c8285f668fe459058da1eb70461db0d3ecbe3ad064ab047a94b829c43aa1adf)
(br 60
(k 6 12 0x19ae316a47c466f8d5244fa30ccf7485133e1a7706f99c9a334ed37cee9b1d2135aa30d821346396e6f3ede6679c20aca230495434ea3550f174ae5f0513d4a5c14ee7d9c64d8be71)
(k 7 14 0x9d354434958897160dda75081485aa4e98e7a8b566bcccf142869ea38b84304953842b9447bbcc79b3ca61d68190fb595c8799c1f1be6f4d87d18e6f1ab0f18723182fb1c2b52f94b384f333cee4746198e8dc55c64d4147d8ed60979749153d42b8a633a0467914424a63b9b4a248c91bb47d2d487bede62842f96e33a04e318e95828629f6c11f6df285c2a5))))
(br 73
(k 6 11 0x136344fecb242868e221e7dbcc33c2485528fb4db3c7a8f332d4a3d4a5508cf4db1cc305f618fee7)
(k 7 15 0x5ac798c6a11e43ed1d338cf79a942961e1428121ed1808771b4e71a20dcd13f90942a95060e967a0d1643cf61b4ea0ef0d1b522244750a645cee769967f0ee8b4eadc24487a2c832de819d6f311675c14868da755b8ce698ed434799db0f21a415f6d36785f33d0f0be67a1eed0ae3a8ce8b2df09638cf42c5ac7c8fc0dbe1bcb718cdf73a6c418a120dbe20c7545c7722c27a756ec3))))
(br 88
(br 75
(k 4 9 0x2dc0eac730cb526d2ae901b4ab8cd1)
(br 74
(k 5 15 0x708f3749ea7190f1bce349b1cb51fcd134ce730c384f53fd8e8333c6f96a699ce9b)
(k 7 19 0x1bc3e83f90a831970f6893ab70fac70de29a8ea067ea327c9ee834e45abcd9e3ecfe739be18e651fcd116a6f98e7d9c47d9f596a321a37cfa389a2719d273a4c1fe5109e5f639a21bdce31c52b446887f418e2f538c3fb2d6e6f8f53cce549821442b94f32f896214dec737d16a121e748d33eca59f6f532d9e50867bd4e96f9c63a5ce9b)))
(br 91
(br 113
(k 6 9 0x4d9f517277091fac325e4b676f70a59ba4627e771b23a4c66e8fc0c3f8a5418de20d6a57c33518919347132d3a21e6e53d2f27)
(br 101
(k 6 10 0x1c46b1063ddde20e3e1de1e10b6d4546567a943ba44415ee2d61ea998e506069b0c387889678fe9d09b30d171fcda30d02a1)
(br 77
(k 6 12 0x7d206b50be13c5f47d223be1e48ceb3dc8fc0d3e1eeef17d065113a5093717d8a639d463a3e758c587c140d737629d277bcc639de7ba1ecf)
(br 80
(k 7 13 0x11d1ca759f475c5c978c14fb0c61bb472c243b94648d3e1fc639a6fd295061bcd39b8e2f5083474e71067cbd4eda284f97c30cbe838690b536361dd5f2169f43e6ed105f6898630ca39b8f538a12c507a418d330cee2153f0113e465ee20e1e519d6ef)
(k 7 16 0x9189e10e4e9b98e73a7c4721c60927408f29d2123ca5c3bc3fc050f3cd4a12c77bcd46425ca314ea1243554a6139c2b8d614ce925c5717cc2d11e53e0465f13e53489f48285f0912f89629876a30d6134a62f9ce9f629c4798a2b447d3a4fe728f52950539c828e73fa1ed13cd3e1e50e3cd094e9dc8490909674b44215285f0bf011d5464dd3a8928a05c8c8845d2154a295228681f54b2722cf743d3e83)))))
(br 90
(br 103
(k 5 9 0x3447a881448fa23a7ca0c23a3ef368a8c8b106659a29522a4347ac747ac15a29f)
(br 105
(k 2 3 0x82b9c87)
(br 97
(k 5 12 0x8da7c4b887993212230d0c295268f2c512a25dea7d9fecb1fee318a4a946e7196a5)
(br 101
(k 6 10 0x5110f4d906df1826f22c40a8c1d6620964d096d17a92d0df6899c8b668811e6d14654a9713a4b468bd52e7f1ea20d4687)
(br 77
(k 5 10 0x19c38dc21d2df22cfb40d822559a40ce762a7c2b8957187697)
(k 7 14 0x25c43b141fe3a2f88779b4409b550bed14b8f2739be950c2848513b9091cae1388713e8a5bfccd739274241194619c533097128cf319ccd37cf27d21a74a3a1c687cdc4097d498290f439dc848238e90e1f4ff829c5a2454185c2415cec5182e93d4504df25dea88a1275b447fb8c628e751b352a9f13e21c879052050d969d614cfa428e29f688a37191683))))))
(br 96
(br 80
(k 7 15 0x282728f71f7370a62f324df9d84d24f5918b2d3ad0109e93828391ee5f14de69f1be395053f5f671b1cd30df10680c14f34f9a67f32c0f4d648ca617506870e541461c7472992fd63941778e52724f18dce3fcef18d0ea3)
(br 79
(k 6 14 0x1a295262415d247493c14289da8325a9568a946885338863977254f37d91d688fb25b23849ac7d94c15a067992a5f37c475a2299096f9dd4ac510b48d014643b629d29b)
(br 78
(k 4 7 0x62a6c8330cb3996345054498a4d8e2a3)
(k 7 16 0x688614ab3ce734c8c89162b1c65b0c7f20c8718a2947d30c719966f01e1d45f1f4bcff639a21fb173b482b448cc259e3b5de246719928909e83438ef0ded11fae373a8c38c64bbcc718edf659fe32d8624c238be659fc65cbc658c34a9bcb18c52fbfc488fd809e6ef51825922c5524a9ba435b45a69705f3258e31d9e17ca5bfd1f3dcac8ce3e9bc91bbc76b3d46404ef3a5be9b))))
(k 5 11 0x930ce49b7ca3091214ee344fa414df21542415064aa7c632162562e718c6316129713ec7)))))))))
(br 80
(br 150
(br 82
(br 111
(k 6 13 0x12b2462e4a69f0a64253e831068b25c4b976298fd4fb1c5c89762b0c5cd2e3db2c20d3e870ee25d967da4c95a6c7e85da546aa0cfe3b936b3)
(br 67
(k 6 12 0x34430bbc5347c778b5878d521e531ace33fadc5bb2cff16a5c98a20d829f1728b1de658ef5b8815aa5c93)
(br 101
(k 5 8 0x7d1728b1729b21e4da3663adc314be3ddde8785f25f0f1df275a92f61a1697)
(br 61
(k 5 10 0x1da4d9a2ef0da3ec4e1fcc5828c53a8bb799ee9f30c2985f404ef4888e4dadc239de97)
(k 7 15 0xbb31cd325c69826dcafb12e8fb8cc523af3638369fd1926cfd3153e315760953f9162eaed0b276419e69f26ddec112e0bc28ae4c9314cd4f88329a9f3e577618e5116f53158e0a29f59b543ce4a49cfa619a21f56a09a2fa0230ece3463272a7c2fa027f488f717271c7c3dd2b368ae3a872489fc3fa7cb79770f176ef418830ae49cd671a7c2f9c6359fc4ddeb2f43c7ba1e75bbd2e3043eb1d36b7)))))
(br 100
(k 7 16 0x166589c47b32cc1060b94553e8f54a9aa4e98b410cb38c830deb328c7aac4c14b8513053e1bc54a7cc128d0e3f4eb5fb0c3e8bf758bf6185d9c42e9eca3355ea3d45dbbd9b250c72ec877a8fd599963d5de1aaf53fcc35fc5c7c9ee162711eca37a9fa2fd3a8e84fbbd9a2fd8b0913b26ceb5f9465899adf)
(br 118
(br 139
(k 5 12 0x17251465b34a34252f4b22c43c6c51bac5baec8eafc4095142e56df)
(br 114
(k 5 9 0xeb1663e9ee1e53eb90de49a8c21c9b5b91d4bb2c8783cae64e75afc3896ebb)
(br 149
(k 6 14 0x2fcc348c30cbf216972de4e2ddee5061e2ddd625d3d4edbed519a989d684a3f611762edde4ed716fa3e93d1482a4a2fe3a85cdc778c39394d24b5fa095f82a3b1b)
(k 7 14 0xeb49ce90b76192f5987f53d2f23649bbec6912363d6e20f27ec8c60c2d2f1be48e4f553a84d3f4d10ea6ad550e1fb7182a7c9d9272c71b619364edd65be125246aa7c7db0d9b0f0ca52daa246b7a6f493e45c9231674b5ad63a2a363066f713a91b949274dcb896eef28c60be6771d12a24dde172932cd7e1b4cd29a87a4e536368c9d55f153054f96ebb1464256a6095232c9d5b976f3))))
(br 106
(br 102
(k 5 9 0x1554ad0b2450f2aa489e6f517227ea285c151d21f19)
(br 111
(k 4 7 0x24658a7cbf2e47f8b97a8b37ea1b2b2630f)
(br 90
(k 5 9 0x49c49c2cbac9a751f2811069d0c37c885dc4f9868e58c8e5aacc422c4fa1c9a3c8ba94ae51d)
(br 146
(k 4 5 0x3944fb0cacbac72ae44f9e6f5)
(k 7 16 0xf52e4c11963fcf557d7e5489f5c87f24e7eb952b3cc179723e5ea911227a9e4811fe5c9667aa547e9eac524e41a74df410c724f634f9a67b8751eeb93fdca2fd1f52c93bfe56798bf2e61efb12a3fcbfb197246c4ad553e49c308532f972659bd1f31e3a3dd63418f923efb3ae1e2fc82a3a86aaa525fb271f23f53ea995b0c7e9ea31c9da5c2e5eb4b1dea98e8ff3adca3bcff2fe562c5e717)))))
(br 130
(br 58
(k 6 13 0x4dcbb495010fe4f8df27e1631c8754a5457d0b1f3271e6fbb59464e6522dcf29d1d227d728ea4ab51d249d0d7da2ee51be4864ac523a619173ee9262a4afd)
(br 46
(k 7 14 0x1c45dadc4fc2c4088121d6e27e163455256cc31e4e260ad4859942ddea6d04f97ebb4a4d12a89731863388972fd52950f6618bf30d6e2e552858b73ca749584f97e95488b8a9ec33e89d9d8e37fa3afd1e627e16cd)
(k 7 13 0x1221f44ea45866f09726d6e7b1ca859865da4c5a93a47ce58589161a1c7287d5a9fa628c71eb511a32729ac53f63a12e7d33438ad47f23a405ea6d0969d3d8f537e16811025b922155a27e8f29f1022dc5ba053a4e5253056a72be4938593d93e27ce27c8bb3ae16629fa95)))
(br 124
(br 114
(k 5 7 0xc727b2717e5abfc2ecda3e9621eceaf516e3d56b1d)
(br 126
(k 5 9 0x95a3b45213250bb3fc91318b1974a94385997e58b0cdf29aaac2485c94ea95)
(k 7 15 0x1d4b8894adca913ebf2e2b1a687938863928b710ec323abf4e8c74e4ea5dbd437d7649ccb5f89f21d820e2bf24a2fcbabb2a46f9e6b17aa54644d140931589313a8d15243e8bf2ddea94a92551762ec8db454977dd479b4c85e2443aa4ba254d10baa9ad130c5baecbacabd44a5eaa4c76721d49dbd4a2c24f3928510eac4c24799f45bc7582b5)))
(br 88
(k 7 16 0x4e4b28bb389969525f250f33acff2ab295061286ad438c741544590d389f45aa1a1e80a831d49dad8689750d106434e2749f46517e9d1d66e1f49d929724a4d125241a57273cc5dc2d2af521e3a8adb450d0e29d495ea18d1717641bd4a6c24ff273294abf47584d09ae98e9fe2e45cc5c7ac94ea1d4ca31cb93ad2a474f54356ae516a13e3ed34b8975eab2a3a84a32cd)
(k 7 15 0x849097e99a952d47eb14aabd47abcc3a52a4e479c5cdf06ac37aa3226e97bd50f17745595fa3f58a172e95a945436127516e2fcc31865f8fd599f43464e6d2e5eab286f22c7d26e5cbd5197294916e38a429cbd5193956a504c31c4b5274fd3458a66898bf4c10e93ac5bae5ca31deb171397a98274b0c40b1509182b53a85f87d3abd5650b8a4294bd54951519408cab5334bb1d))))))))
(br 118
(br 135
(br 93
(k 5 8 0xb72e49e9734ae1a55653091de4f96e792469da2c299671b)
(k 7 15 0xef2823a90e9f22c931d6244a9465727493b77adc5250d708758e9d63843da570d307370f6464e2b9355ca25286a4ae123eeb21cb9ae4f216eeb24c49ae4874e81065e438e14fd6c4fa4ca94594910eb927b2984afc4b8f72991f418a7a5e9bbdc54c7d663dd1f7db0c9b87f2328ea52f72931f5988727d867db3456494c9c94bac929e71da08b717e57186f79b8a53accd2fe76d1))
(br 129
(k 6 12 0x3048fadc61a44bf16e8489dae4eb306a0cc4f93f45b8e3095fb94739866589da5f513f465c9d7f1d0b75f98249cfd439c29f1ea6596e27e6ef3)
(br 141
(k 7 14 0xb3166b71de3bc9124cfe1ad6ebb0e748ddf1d166e524a829c248c5c8f94aab2499d491a1ce1988a094e4e41443c8c6b39e7a9f093779be39d3e58d6e27d8659873a7c68d7e0b2b0d13053e27d0e459262d69f23ab34ad8627d6f3716e0feb77289395a3acb)
(br 93
(k 6 9 0x1fcb71024adbe48d3e45dde52c77a7d3b8c8f55bc24419de4f81ba4d2327d7e5156f2716e2a44faccd12c6efa297efd)
(br 111
(k 5 8 0xc3246fd2d52719659a4432cbf7e945849377ba4f2b26e30dfa75a128c8c310eb52c64e9f)
(br 147
(k 7 14 0x294659538c9639b90b82adc21daa4dda29f2c657c7d9fc431ad2e25d3e4ed0ebf1de25c54cde58e5ebf8e821a1243afcfb72922344bf3853e93109182750e2e54990e2fc95d8d3e4192b4ed6f831721d29f2fc4e8e22fe6f1da98cb20ec620c2166e4ba7d1f4be162b61aec69f7d83aa0a84a7c17afc4faaf1f95b0c2d485ae4872c4c14f8e527d7f2312e2d53e4dc8fca56ef31de2dd222dcef8e9e6a3)
(k 7 15 0x48c5b8ef17e3966f1d2a3174f50523a295cb194b8ef22e8c8658e2e54749f5f91d4358266a5e122fc91a3b0945d2c23a8299a9f5c8c15187f23e8727d662e552474d532d622465153f6347c9bc75864ad6e53d1d1e72f13e5bd2c98c7e324743e9eb2384bdca5a6eab8bf2831d3128fcac8fa56832825465697a0a9fa28b90e261afe12eb)))))))
(br 102
(br 93
(k 5 9 0xa31e6c7192ef1ec648c977a1662a0a05cf679a7c345fa87827a568129473ac6127f)
(br 81
(k 5 11 0xfe5c9668130c5aa1c8eac458a74ab9fe3cc8321d01166c93f8b1ad94f71a3f0910e21ddf1b)
(br 99
(k 4 8 0x12e27dea65ac49b1eea93148293eb9)
(br 92
(k 5 9 0x713547db7c3dbbce70c67721c8b1ea144873ccf56a8e78e8e71e60a9f)
(br 98
(k 4 6 0x4a480aa49b1522a587053841e5094b93ea5)
(br 84
(k 4 7 0x8118638cf65aa5ce71866a8f65a9e6871aa9f)
(br 90
(k 6 11 0x16427cd53c91627ce13be72eb1ea415bf21197031c2414f30f21a3ce1e81c24878e1216df1ecd54f9971b)
(k 7 14 0x6aa5c9f37c758d5438e31871b10aeb345094f8c91869f18685a1dee3ad0f3ed2e20af7295962526aa0a8122e354fe82986a507f919ee2460a9f6f8d51be7f20a425de873882b20f405ee7f1bc46e4a4be1268a7c7ba0adf3dacc3892e379be34471bf492c2491a16f53cce14f8389ea41a5d8637d96b1))))))))
(br 78
(br 59
(k 5 9 0xd5172b110662a046a8b54247d4087f318b52eadc5c96e69a1cc9)
(br 91
(br 90
(k 5 9 0x1b45f8d67f0ea971aa890fe870a6659de3bcea811de2051214cfe59282205f2589a6f3)
(k 7 14 0x4db54b90fed321ac11c2384f941692628e32fc7cb04d39b8d5102475aa709be02314b15c8b120597411661fd7e0b25fa04c11ed360feb91ee9b3ac939d6bf1cb0f2987f17ef51ee87a6ca3162b93ec94698f787a3e244de2fc3f13d0f4387ba1eb356ccb38d2e3dd46c323a7987b24497bf4f5618e51ca7aa04394633f92eb1174875f85d6090f0a2e162c248491d1fae130da63d6361fdd68194717))
(br 81
(k 5 8 0xb132464b9c60bfcc30ea48992df0feef1825a8c17c8b930cea708c34099287)
(br 67
(k 6 12 0x8334c58e0a305f2164e720aeb3bc2cbf59242484a42c534cef3f6021fed53e5ca424c33ae1ebf10f2146b40483618c95faa46196a32c73afc7b829c2b9)
(br 95
(k 7 13 0x14c378e2811be15cde1d7252070921efb1bcdf408530ae7132d629b03f9c42bb2c5d408572046b1ea7f58a5c6a8e265b0c3192e212fd22e6fbbcff3ed96748c907f050aad51d58206e0e49e318ae144de5909e651acba1f2c33ecdf1f4af8d53e8517db949138a4c11c8ea06b63548b8cb8ea1e59196913ec62b9526204d68b)
(k 6 14 0x5a98a810b232dfa7a9ca6a96a7fac4c90b358a0ce7172779fe6f9ce930935a99212b0f3fcdf618e35890921e15dbec31fcd3345661d5829703db7c7f354ef305660fc811ecef4b992499366f))))))
(br 126
(br 106
(k 7 18 0x47526bf2dc872c4b326cf511d2e644a9459a6c65c2cf55b8f56498e295823d4e35884f236ff2cc7ca6cf55f9f44f962659523d57e8b17e2326f42e62514a7a53311c63265341918b321ee33de4e2cce3978852a656c310391a5ea590b1ca4f4164e49d0b958c387bec3bd4a2dcb317f1b7a90e7f91b61c5c91923127275f881588c3599eedf)
(br 82
(br 139
(k 5 8 0xe731cb71d2599fc699665d98f2f196ff1765bbbc30e46828b19d9ce2ce6edf)
(br 73
(k 5 11 0x459297d9c6658e780b0427d864dba47b37c63996b11ce43ceebb)
(br 128
(k 6 11 0x4643d57659909619832327661a6e43b9ca6c2c8db2491a6e1fc979d97fc198d22c95b0ee31d18ee1)
(k 7 14 0x77adc5f3ecc716e9721c2ecc791b7c458f53ec5b93e7ab0c8b418c19b8b721d964dc488cb36903856f8df22dde5109f4e51d36a921fd032526e26c6232dca475f21841f9252a4a471cc45f3bcf526e3a50a4c5624bd86526131d25231d37989d30f13e2dd062f94577c64429926091665c6ee656cc29b464996f9176659829517645a064a4c4a4d34919932924b053861632c77aed127d))))
(br 74
(k 7 12 0xbb10f5fa72499068727c6f91b3de6230e7242e4a28e1243c519762cd7ec321c69ce652751860ff2927d767aa042132fa682ace6520eebb165391eae58b8d14e4c627c7fafc65c5ceab113e7d8c7659a630d66518875487523643d27ad8b337c7d3f93e3fd275312e1e5264f8d57ee10a2c9d394952b2727561a7649c3ac6c61c5dfe32c619269293e3aafdc21f50305)
(br 98
(k 7 11 0xb7405252a4e5424499825f953291a256d860bc38ca449cee1227d36174e543887152c326d093abe4b7926809290e33d4dcdf5f94630cfb4a52554b2494a4a4a47fc7494bd55224c8b5da0440936504d1256c38e84d16f371c52305)
(br 114
(br 88
(k 5 9 0x1371c25f9764d9c44dadc5d9ec84a3a92941424ff5f9252134d8ba14848f58ba4a4957e75)
(k 7 14 0x1271f51d494871fe43c14378fe1bc92a1c8da8a935f92b26eb73ec87698bf0f67d27c87598b763b841293d1bd375f9761bd0945cfb31c4faed0a3048e8fb82a7c630715fa4c829ecfac927610a49b864a4be124749cade2e45d0e27df6a692546509648a949443afdf245e0a7510921242cfacb404e93d43734d6e4057681))
(br 66
(br 84
(k 5 8 0x2ccbb17e38996c31867d3449e8e19291d7abdc4f8bf5d9968b)
(br 128
(k 4 7 0x5ba04848f78da6e6397ec91024957e3b946e1)
(k 7 13 0xd121e1b563291a2426aa1764af90ba7ab24369095bb846189f588f95dc743456637d8663841a1ec31ead1123094756e4d8859eab73fc68bbcc7212df5ddbc368cb27cc77c9c23e45bc3c598da830da9f5887ca6eb326d922dd49325763e54112305689f46f8f55b8f5102ef2dcc75dc5c709624f976464b2cf545c28593bc7acf545b88aab853d0ea449de1da4895b84b127cbb868a0ac5a2bf)))
(k 5 10 0xc7324949a65f9299b9de4a5930d18e64966519168117e4f5ee45aa41d5069b9ded1)))))))
(br 158
(br 98
(k 7 14 0x14481282619f66f88504b591765538885085619171d9b8b73059610ae51c2f9928d53052a2d10a4a5c228d922dd256a8f492a9461926564972460a1c4488b49f70849afc9f2ed92214ca9c47cc94b932d022dc949f2c10a239d267596f25529b4378bf458b9182a54f99622c3890a409545f9d7255d89f21e875b8cb1966f204714b8f32ed465d)
(br 122
(k 7 14 0x354950de4dd6e2dda62fdbe4da144aa5c649aaa923a4dd6282ad44756e2d5a65184b9bf2b1f469c75862dc69c757e2cc8dafd932902d2130d429ca17f0d3856a16a813e4e5324da4251b3e91d80d541f42ccfad35b9fe6486d2f31d117010fec95f91d4ad866309287f418c248912b725cff21da66488d8837b92eb737d86a5126549a62943d883589fc41c7d6e24f235441f2fd3e1265fc9dbebb)
(br 106
(br 134
(k 6 14 0x39d551fefb45c90845d6e319f4de85085950df1fe7f10eb726cdeb50943d0511956a204f9268b32fc5aaddce22d17319211965bc3d2b94954b88b724f1b5458630df62e5bf590fba490689)
(br 124
(k 5 8 0x81b0d3b1663ed865f87d48c9c69bfc90a6c989fea9)
(br 130
(k 6 12 0xe50f64fa1445c8b7288b1d67bd2551127a0a2e7db945ca050a1fc3fae45cc652a2256a4d28a1889f136b35e471325ca2d50209a6f4952a7d1161564e27ccb5485546cb1bdd6e255825d)
(k 7 11 0xa0c9c4fc6d0f21e1569a43a2e79c8449cf390ca487855389e630d071917b3cd724d87d528953b82d1e67d1825fa2c3ead45bc5e3a4742695f3e85c90cdf410fab50bf17908eb1ee75c7479c864ae50df5991d5f8c12fd1d514ff8c9862e4c33fda62fcb34d887d0471b0c72c9474c5d6f01))))
(br 82
(br 142
(k 6 11 0x1d27f49c7187db190f106d34056622441c3e4243e6eb73fc30dd23067621461adc9b829e69f186304c374a5c0fd174045f5b9fecb)
(k 7 19 0x1170dac32e4cb1d27f9cf1b1962cd6ef72328b09f2dcda7cb045b986890cb12b2718caa45d6e709747b9f4304cb2dcb0a1298941909f280e34da3052222c26e34534284d408c221474aec7db04bdb2caa1f70540495c26b2424b5213591f2551e863192809d260d64fa2cd12e51d63dc5bb2c94bec2aae60b25))
(br 90
(k 7 12 0x1290de2134d58c35410bf26e9ae50e558d947190d75917738e379c749497e758b739ceb8e9d25d24e13e6d8ea8a2697246c8b394fa27c5d93e43aa4619c475adcba1f45b9525d1c87f2dc75afccb40c14368f39283d93eeb3ce3a3ac75b0e0ae1)
(br 114
(k 7 14 0xb916ecb2fc2dc7d24c872048ba091b8b9f70510924a7d2557e2dd96599821b576f90f721292afe4e1c448afe3221d8257d36698c15191d20a7d548eb5db244ac8d9c43d94d455f9e625d96549461fc5f9f56e2fd72e10971d28b5f99222d76324bf1ceb916eeb17eff4288525c933286110b0949470be52ab1)
(k 6 12 0x424ac9c6b121218e4ef92ea2cda6c91862457e5cb84548f92a50e388bb3d8592ed264f88dafca928cb932dc21ee913847b9f5922e4c92ed03050fa3dd72135c2384db25)))))))
(br 134
(br 106
(k 7 15 0x3955558cf51d23ed2530e4e486074d23a2d4fb939ef291870f45c155512d4911f6e5939d68b8c94754f396363edee46ceb878ff21e7ddbc97bdc64c2e973112752e6292cac1f61e2de368192721f5156d31167295a8a8a532724ef74ad311730f7d94b40d2792a2f3b)
(br 100
(k 6 13 0x3845fc2438976609f475182534979ef49213254a70e2167b909b7acc4bac43fade94afea6174df30517418f73fe0a2aac345c8bbfd259ca54948bb389462ee72f50e26f97e65946c5)
(br 112
(k 6 13 0xeb3ee1e1ee564fafc6f8fb659a6b331ca31be77ae425525212852dd7e6598ee51de7594d3bc854dca2b7d7e519095bb145f9868bb2af5)
(br 114
(k 7 11 0xe916a3e8f58badc5c9969312e2e5766597e2d58a8112591a5e85842a4a758b8d3212e940ceb26c4a8ea0e90af5a689d945a88e3090eab54945fc5e3a0da5350a3ac245fbeecab104249cb7288b9a79273fdf6474e78b85aafc5baed0305)
(br 88
(k 6 11 0x14d1665f93e8512e4f9ec3fb2c6390f4b93e7118675a2f0b2fa84a721164be12e932c4fb8cfba68d326d097c892be63ab5097918c7236b79b97e4dd724dd2a4c5f6f5)
(br 74
(k 6 10 0x17639084b8954851b5290b32fe1e28d062fd764e45dd14851ea3ead60a810e9a2b1a929191265f8f46d949d430cf5ac92632d7e3e884a9292a528fafc2a9f4ba30c9331492afceaf9)
(br 90
(k 7 14 0x534bb1d72b13639c5fbad725d6623a4fa4ee127509325c92a7c42a04831c5d639dfe71845cbf40a14cb1c4b7779214e5eb1d0b21656e4990e22ce73453e13576214711962d0aa928e27d23a4e5ea6d408eb1d2658875196e5524a515d31b28a8e972793ac1424d4632cf65b88fc24df46c49ce64a2368ea12511f50a4749f21d82f9)
(k 7 11 0x3ec5fcdd3b4bc858b7618bb2fd3f0513e8bc746191b5bbe481253091265664a49509428d116e8527277c950994892ce45b97f0f1febb0853bcf7929a31d408ef49461a12b7304499d421e4a3066e87afdf23452504e8c983370f52e4ba2dd033982b148ea367ba12205a627d7e41566515767d))))))))
(br 62
(br 142
(br 122
(k 6 11 0x4a479053a0aaa97b4c9da5e92d44e50f3252ef45e8280a621c4aca14e99bc844156e589925995161bdc48e9e404a8c1676406969589f9bc6c418634a64a2de0303)
(br 106
(k 6 11 0x49c5fc6c43e522b74195a5f211ee30e43012422fea24ae1693c14b54647481eb4cf74b93b4596a811e65ce763fe569785c96f41748f33de623acf3929254c62ee5)
(br 114
(k 6 11 0xbf32d2105e32e6e8596664c944f94a31e3252572850a21bd924654ac11922ed3e318f65b90271282e320a3066e97a760ee81524a5a08751c6124862ee9)
(k 7 12 0x1d21d2a26d0834056e3a45d9d4f34f98e3052f7b0795b8c72dd82097211b50a7716e69a3224f214290185a4a516ea689745b8f62e92942be40a440bbeaa38972204e73ce924eca2b46325464a525551a68516ec117e609df254c5f20963cafcef38d032e4f370ad490a367b9494288cbdcda1748d9c2a8d24b91d67cc9445c656b05))))
(k 7 14 0x13e79be4878832830f3ce424ae522964dbbcff3a4f337d038083190f69a16c326c90bfdf2d523649e8aa484f8e195c6c3a6570f30259ea28daab27a091b5464a50643051768092517e4c57694954639a27916e499de31cbf92b4e4e0ff2347cf9193250f301818c68c992cc44fcdc959255dd145b9766fc0505193298dbd47c9e6778c72dcb50716493ebf514779a6bb26277b45eb09))
(br 54
(br 122
(br 198
(k 6 10 0x125404830c3949258e926752728ec149ca129885192875adc7b215518e98aa511b98a0a9c939948634a63ae1236c9)
(k 7 11 0x9bca4f926e34c85d46532714b16f3798c6c8d8c3709925451b94ce41be3675a969cc047c94a39636949298183466e94a82f9b4c944eca8cc491d054a2dc94afdf2214c364c2431c929564e26f392de37050de20c9f61a2e2e51611663192bb728bf17f291e75520abb5a87b688419228badc5aa4a45a14599de499ec5bba54b1d))
(br 130
(k 6 12 0x8f8eb9bc6c39495528e5489c3272aa2955593a02958eb3fcb78da2f391163ae371918e45a6e386363cea3250ff52ab32108547cc7618c226d162dda23e4d15a917273192d5cb1d)
(br 142
(k 7 12 0x13b3024668385484929098ca1632ddf0116ed116622e771725da0ab2978c39b84d9cba47792749a02f91d222c409923094b191c331a095138469ba475c662e49d5927719849172a2bf16ecb2ce4ae5282c08cb909a210325075312c465295ca5353113e26d7f251fea97c85fdac92ca5c2b5)
(k 6 10 0x79c045f901709214dbe4419e70918e2de368f8fb2e51750642748209d3411d57912a295963ed73318485fd050945e0210309504b93ac8fa0284b864ae5))))
(br 142
(br 90
(k 7 14 0x214aa92116e60cdd8a3ada221442cdd1b7a97c628c50a405728f5688c17cc9417c3ba7c654291b5b9aaef1de7c9cacb05b90521408ca38819484ea1c56235481c94c5728e5256618bf90a0442ac5ea1dd29085c224c2f9eccb2dcc1215f23d1022060a7c9c2988c23acef1dee113e7796e54be64a20c3b97e811843a0f6bf1dc5da129f28cb7628b317e9317e8b32840b14849952e27c45926bf25dea5d)
(br 114
(br 30
(k 6 10 0x3ac4f9d464b1459b54650933a9f2649845b8a67397f1710a484b34199638972216325464a1c58b09)
(k 7 15 0x1352522d1708cafcb3a08bf38e122fe2e324bf2ce4a54484d257213e84935d22ec599bc537aa1442982204289c24d928c217e5d9728145a12c517e858b727dd65447595253709ea5c84d39cbf1969724e2e244c21668b936127509f2dd0a628ea1d48321426ac4938b858934c584874748978b89f459f2a5))
(br 82
(br 46
(k 6 12 0x28a828f542b0c69c948b2830911721441955862151630a4a84d24a2885289623d6823a4c58489330c842f996778ef80be4d1)
(k 7 14 0x2148b224c530a91184618514a4c9849ea3d075bd8c148909212611e8c426945404e91823d6185925d167adc46392f2aa329dcc5848329dcf58b917211ea2dceb84a2e155862e497458bb10ac33b92562a043b88525c74922148f586524658bc17a044facc2998b218488125d161d09f608f65887b59996424a2c5d6e5feea0f4c122caa424c13bb443194582aa622e0230526f9))
(br 106
(k 6 10 0x93a33414ec739d7451de4ecf3818b77b91790c040ab270ba91c851b6194117e5d459218bba4828859087154a4a10a2cd052f5a5312ebd45b86e4a481bd52f4c5862064a3d)
(k 7 16 0x1f3250df171d690a3681b0c5da2c2dcbf61a2e3d16e608bf10a9f2249124ca325d86308cb1ea70a151654470be42eaa64a2152f48612205a213775a0690d3440cec535864dbe519253091162ff0a2fc8bb89f2e1a28853245fb847cc2449c947ab447ac5)))))
(br 130
(k 6 10 0x3d490d145f8953193924b515d8955295460491515f2314bf759fe4adeb1b24a61c9393a928d9278c9259084da29e48d91b75a1e43e4a3ae428b)
(k 7 16 0x3ccb18e1959e6f918e2fcc65d8b913ebb2fcb32a8c9386ea384d116393a8a95a37292def91d739193011627cc250a34cb10d1949f29ca021ae12853a8f305f4997ef90aa1656e25e16b11e6e15a8632dd0910a5ab44315c49552bd448485baca93ce02949454c4e17c87997e24d7664ca48dcc5eac5))))))))))))
(br 79
(br 95
(br 103
(k 6 13 0x3f454953274e22d50b0f246bb23a215c31b2a612a9d3849142440ac6b9939534585cc8d7623b092e4e1414b5276f98d8a92e6066705cc94ed344fb4a8e116b371f6b938891358533a50687)
(br 93
(k 7 15 0x9d90d93a5f0921a915cc77bd4608e2eb24f2b24e8ea0b1b0f25aa363e51d3d42ba146aa44848fe764247fa14939f49128877ae4f5244853a88ea133b46d1646cb9244afa2e0a49c92a4f3b52d0f6305f2764f15cfa05c574a98317ce715ce2932324ee124263a46dea55cafd6c232ce4e2e462d6ccb9ad1723)
(br 73
(k 5 9 0x713849b12ab518eb90861ac3e8e2b96389d4b9e477a4ed111da6859255c2fd06f13e36e7)
(br 126
(k 5 7 0x17129a3ed2e439c32724ec723640cb38e87521e467f91d2c72b2c71b48cd783)
(br 115
(k 3 5 0x5ac0d37207832371f)
(br 143
(br 104
(k 4 6 0xed0e32716ac5052a9102b71db23)
(k 7 14 0x1345ab54b5a74958e99dc3472a775305e5ad2b3383124ab3a984dc19716183f2cd6f27152514715992b61bac7f87d936a63ee46c709a8284da98f92aeff61c6c9792f16e4dd043d09ab54669a3a8f943c0c6aa1a4e9525cd452a49d3fcc3758a9818f98d8e116aeb3d47a9da92d4cc340e4e4eca96393b54d770632746d6f5521e6390e12a670a25724e87388b516aed10b0d7090f1dac74d876c9d6e79))
(br 173
(k 7 12 0x1230fa418954396e344a9a5c10d528707eb73583be468712f531d2c301c5f272e68b24a3b6321f5c25e4e93ed721ad52c715793a822e65e5157b25e4967727a990649f0620ee6eb10931e46545273a6a70f)
(k 7 13 0x15f1522596b3b21c3c8512c5227095326f6b3ed2e244a943c9caa95317c8b9dae6eb0e254b1cb190949429c6df22e53715325256c38e909236c37f829c245c9ea55d514b52b849364616a7598e830be9588c9baccf2474973ada219f9d8ff2ff6b34487b198727106abbac93a6f030ce5b90e21e06b9c6c548d193c8cd783))))))))
(br 75
(br 89
(br 113
(k 3 6 0xa094f87c8d634ed0b)
(br 133
(k 5 7 0x2474b2a6b5a96f730c829f6244873d69e97c9ceb)
(br 123
(k 6 11 0x4dc9ca4243cfb978c993d4c82bac5647798a68d1466963374893a54e83231a2405824a8c538d2cc68b7314c13a95352e0b2b)
(k 7 15 0x18a70b7c8723a7e83f6ae3b056570fe4637e56325d610ca0aaeb28ee4e0152c8de248953084e9447521c9a3b25e572be3ee1e6f8fc1d8fa6f90f2e2035312a6096ad51092d0e2b54150f689fc2c6423d45ac9ceb16a49cc19195c4ee12669ea75909939fdaa246df0ea3f59a439c25730e6f83))))
(br 74
(k 6 11 0x719d42ec14778a5688ba748a53bcd17e8fb37c6f384c39ea1a4eb04304cd779c63258a3160a31505738f91a5a238dc2b50d6465c6689c2b1)
(k 7 13 0x3dd0d4dce30ce5b867548fe38ad4294bec31be1458493ab5384b73e8b518e878edc63dc3a9055192f388a2a90a2bdce53eadc5b8e2b5304be1d4610ce8198ea937cc6a0684ad43e96ab735b141f4816285d0fe3893ad15a8244b562c1582589e6709dc2a420469249d2a55b83f49ca35a8f7619be3888e84d96a950d6093a83)))
(br 100
(br 77
(k 6 13 0x51389aab52764ddc6b11262b6b1ad74d38505718530e2b53161b0f304276ef40d6a58b7c7a8b36a9feeb1eac7)
(br 98
(k 6 10 0x1347e9447a90f77aec424ff5da544392a25522a5274214fb1ac7e1c60a5dc7d9fa7128aa4368fa3095238851429093d4ff5dad438cb32d6762ed0ee71055494643d666f)
(br 113
(k 6 13 0x71409c2b52c4a510f0109187f37c6c82c3c84bdd661df1b20b0f5a8e18198e1df3b06d0521d764ed629516283)
(k 7 14 0x10a13582408e256cf273ad48daec51a4e879057b9627e8fd6087e9252564e495d67f24a809ea739097eaec759adaa18442cf67b9864949e0fe83231ee2edde7ea330f276859be361c266a54b129438871429f48d9eea0c066e21cf50fe6a8bb38a2270a5470b047a92ab1868c33d4a53343e986529e47794522b3))))
(br 98
(br 55
(k 6 10 0x93ad4608df5987d5ab841d57254b551d1021a4612052a256ab0516a2d45d214fa4ab444dc9d304952ce0afd1362ce3e499c62e4b36f91626e06e7)
(br 90
(k 7 17 0x9d09526a3a4299a1e93a1f4749febb3449d2e85ca1d1d73c447f80fbccff5d88773a044d8613e90e4750a0a62fc44e5409d44283be14691b4931ac5190a7d2a49b1ce9d28881a6c6b3a8d13d49b7983b92b852a50ef90ce6c53a3a8753e95149440cb43ed04956888dae4df1c6cd242ff7387d1728110252dfe68a5577050714e94d1842d1d4fae1)
(k 5 10 0x1532a7253449338c5c89d3e8a5689531b29e2a9cabb16640572df1bf03172fb)))
(br 115
(br 67
(k 5 7 0xb5172771ac5d9d6b30fe779d60fa545c9e45ca1e6f99a83)
(br 130
(k 6 13 0x7720ced52b44953549087d57d1f8d8e387ae49b16685bac68bfc2a5a228ce31471f5cb342a5723f566bb)
(br 157
(k 6 10 0x12320d031de2dc95688b71d665e1e833bd724d9fc3f8b921ad13361e1a2b375a371f0ef2e6362e458b3606e30be5a851212fd3bcb55992abb)
(k 7 17 0x1311832ece391a3e8d8df60d4b95c7498a724e531b8ac447c5ac8e961532346eae2e6564aed6ed1664dbe4ff25a9c8ed53ee253eca37e5658c2c2173191a3e43e5620d0d9cc44ab91d8d916819bf371722e59a4654a589ab5327254e5638e6e2e52d1aabb3045ab44fd17226ccd958cd9bc44a2335f35f))))
(br 55
(br 77
(k 6 7 0xb520a415ee6fae47b895419521d43c9f430a556a2dd552a4fd82b3437c82accfd2c52a1e48b40d6ac1)
(br 89
(k 6 13 0x95081688f63e8f22690a4aad45a8d12e430ad4fe3e63e1d67585a0c30476b44fe7194d85bec554fe7195585a321fcc1688f2335fa24e60a048520c435bc14275823e99a3056a5544a9e632255f6e1)
(k 7 14 0xef42ad49d2a454b0c2fac4fb105355022d449688f20fa66861489c254c14548a948becb50da8b1a2932fae47089d464fb3e47c9d6b5182ed1f25c9827dbcc5b8815c9830568a0c8287f1f6f34ec7db84708f2305a3055c83eb84ed2e4c330460c143ea6274b456a2e4e1304d12d56295)))
(br 65
(br 77
(k 5 9 0x76ad6b916a2d4a55b90acd172df1f6749d66fb04214e9549821e572c70f237d4a66962cf)
(br 113
(k 5 7 0x2d46691f6193b5bbdc549a26692361c3cc718f03)
(br 119
(k 6 14 0x294608c1758968713e92b8ac9d0b22c43b7ceb68ad468c3c22b2737ceb5a915669aa87acca91eeb7)
(br 89
(k 7 14 0xeb43c60bdc9bb7c47d46565821dd0b2713a429aa668c23b5a228d623dd82fd09e1f4e93ed05938c17baae52dd70b0a26a99e2e4d1828690b275344a5214429f4d55a8d12e4cd0c2d5879fc289ca6a8d55c96a608c10fe76214d12e60a2d45aae59e439c44e87d5a9f66f8fb4643cad582172c113a71618a33f59ae11ee3964e29461bde0a3343cae43fa961eb7)
(br 104
(k 7 13 0x21ecf1be758eb10f2742caa0ba7d1632d1a4613fad48583ead59e710cd10d6aa91f68e905519277995233c9d3b4e2b90aa7e8e23f9be214a2ac8a596a023cdd6c115227452a15099391675a1ec304291552c147a9e6b593916283057b9372e45cc361eb7)
(k 7 12 0x3fb04b530c5a9aa6696e58885cb4c13852a354e24b5521547dc2cb11c4a93853a1fce10ea2d4fe415c23b56e3ee32c116e5861682b0c5ba325490e79b554a49c93b7ca33042bb54609470b1464750d60b845a8cf4e8b16a9c4618c35290f6a90b66adcf2b9))))))
(br 125
(k 7 14 0xe30a67d102529162697c528873064e518c16facc2a8b924ce96084d67a5442dbe4595229496c143fbe64e4361ed126c9394a6a99e345821dccf5893726e87b3c7089d7ba1ec335448b05664b4e316671182e15c867172cf1eeb343d367903fc9d0f5aa327e982549863d438a74e535442b04a51a2879beb5598708f3939be530fab31c25f0b3389c2795c8b943d36510815c8d617d36c7)
(br 135
(br 74
(k 6 9 0xef07b37d362f9aab90bec31c67b86767986b30be59909388e9334fe718ed21af9778ed33dc238536b5)
(k 7 17 0x1a2b52a4932ecb703ead572e319a618510ce40ca28691f3c9d2810ce930f4915c97c8483ccfa86a045f394ed3a470a2c4087c875c8525319a488e93ad6a1749d16ecd0aa4add6505de749c2b5245721de70ae477ad5c6770e3979de348eb58901529051c4e51d4a5488b90b2673bcb740871438811aa145d27c8fa7f071758fa429c674c64409c63390eef5aacc2c59a2c4fa3354a4290d2e56a9b))
(br 90
(br 25
(k 6 10 0x24c33859499d228d0a5f0fe3887f33c93689dc204fa6b102e31f25c9d27183f33dde3bce37083ba5a543fa9671a469b)
(k 7 13 0x10d2e4869c6951a2255de729dab31826b2a49b0464285124e77a048b3e8204fa5324e859de7722c9397d721c5250fe9b8e3271251c50a8fc2c38c646699eef5992d25b411ec61ba4c2c64338cf3ea5b0b1da3b5724b5d22c4fa7f1be66bbd2a12a55dd277c6dc62e4c14dc8c749de3b5722e5094a9362cc5cba47b1df419389b3a468be4f3ab8e926c9f4b))
(k 6 11 0x182952463887d0be812748b5b9c24ddc6434e30fae44a8f76f8856892509e5513a7124eb79194fa5acc3b48b4dd722e582759662cdbe9b)))))))))))
(br 75
(br 95
(br 73
(k 5 8 0x358cad51a232a742c8819176f8f6598e89d2261e0ddcab5)
(br 53
(k 5 8 0x548573c8fe1d51635522b121254c69c2472ad5d61747593adc4e8e55a992489413a4713e55287)
(br 63
(k 7 12 0x490ae5d1c4259c2b5196a90e554912629aa0b3093d47d4e92b0ec40bd475102e15aadc328d20cad5248208fb6fa5415dd283194ba0ea832e65f5b8689a4e2b112a35562628ea4e9523e9bec90978a4d15892f57d6a1d4409c4915b9ec1b862a5462a45664b4b0b949d54838c24431cb0f1d56a87)
(br 173
(k 7 13 0x11d1c48ebbce1186431d62550e18b2721a9610d926394b31d02a904361a3a409aa64a749b0c37a9d611cfd08610e5ef53fc3f12a1fc64d1aa8361d4978ea2f55d73297173fdd239448995f6b10a93147e65b1eb7)
(k 7 14 0x1860fd406824b6929bd5e46b5881ad49b106b1136b722ab39d8b37591d10691a1f5721e8e91d8bcde9643d8731d4b3ae5624287887dfd01ab901a5c8c434cb52696639a63b6a62d6527590f7dcbc90963a598675cdede57)))))
(br 88
(k 7 15 0xb525eb737c528ed25e8b9e7094a4869beff1e654bd58e1d4836196a13ad343d36e914631c85d3c86c3cff3549b4ab8c4a8fd488ee16e752042ddea2c9d2831ca7124e70abe3862e4259276a54fe1649513a4a9fc79378d507f38c3464a54e9878e926ecd3d5beb319a24e294fe38886bdc7f87adc5299c2fa8d061947e9d4f55992ad1)
(br 89
(br 111
(k 6 15 0x3851d4249bb0cd5919d61bea648e2e4744ec04752467620656572828a886cb4fb2d656a78c10deef918d58b9fc6b0912c2814750991a9e7da56f7)
(br 135
(k 6 12 0x6a84d8fc659bd0219a769969d344a9212915b909296d529654e4f6f439fc669362561206d4f5b94f6494b4250e4bd86f70870e277d3c61d7e46b1a6ee3)
(br 97
(k 4 8 0x1ea524eaa0bdc1f31d3255f4bc71a564e6f)
(br 55
(k 7 13 0xf53ac2cb849b05960946338d57792f65c74659a3014ac4087f3e87d608f20ea5722ea7c2c409fd2a3f4c132d12c913a65a027793749d011d64b4ae16134812250132cfe52c86b705924ee51ab013f8e553c80bbe168723ae3)
(br 151
(k 6 13 0x10b217170d54ac248aad4a58e134ceb1a70b1f94f3b54129631582388fdee1144a99a4ec243149d3367295bec28bb46486cb53fa046298c48deecb869a47734ecfeb7)
(br 31
(k 5 8 0x23a808439cabf4b106356be32517699ef232463569e75aff3b21a3aea72b)
(br 23
(k 6 9 0x202492de328d62197444a8c3ea129d8f7182304e12c8c18495c1b4093b12a75c5c91ad49cbb50eef)
(k 7 15 0x1346889116ac94a8e2809969da568103bb994f658579dadc21d7c7aa4e72a127b9271974fb18cdcf92345ca9a774fbf95748d2732ede8710e28ec65b860bb47cb46be6310253cb51fa354d38b89d324d333612335da0dd6a812b9094edce48d3baf8309da81318c5334859ab171823261273ad4354c1a5bb50e42421a174b3dd6eef))))))))
(br 91
(br 113
(k 5 10 0x58cf72d49b13626d3a2d5e66f27632cc73165a829ce20e468b9fcef)
(br 77
(k 5 10 0x16342d4f57c4e90648a56304a37b8a375bbc295da5a97c3f1237799679ab632def0f)
(k 7 18 0x1ee1d5da388f73eaa4c10ef418be23ad4778ef7ba1e1f4fea50a92d4fe779ac308cd0ca711b4459f4f7354e5385521f4688213890b3ead5023c8d520435612458d6b54487d394d54887b21e3cc7e3f9c434a246b4e93b16b2f3bc1f0fc80c3d4acb1de49cfe49cd6e908643c40912b5244a56585296a87bbc3f2383b202a50fab52f92314a7f31c5a97cd6c5)))
(br 105
(k 6 12 0x12a5f20c1d46a8fb4124e72a56fb6289b64a2e07153c38c8d8a7da565f20d863cc7b68aa417e3a4749d1a29123a7d62862cb41dcf484bf52a3a47ebbd0615d36c1)
(br 99
(k 6 10 0xea2f9864bc969fac505745cfee352b043e9da30d9a43c1f50252926cb3a476a227da6c7db165aa9)
(br 97
(k 7 15 0x544439c47b1ea81a4ecb3a4425fea7a1ee307b97c4b5ee7d8b2cb978b1b8ceb7f8e33de1e21e8190397a56cb3790f41aa432e1e3adfe6f8de9d24e719c2c112718adf43d961f5c64bc65b7c9e8c14a964be34494b144718c7f9967194f68964ee216df43d062543bbfcdf1c70f1fa8384a942c8593ac95978cb6fa121f49797cde3edfea3)
(br 96
(k 7 15 0x688894752f93a07090fa9b2164d8c518a4d8fe5e0ae97c9cf7315de4ec8bb850b26dbea505f3e9223bd0232cc52e83f9fea52b841bbc9624477a04c634468a94d22048ba12950fac5224ea1649b37891101394913eb14e914ad11c47fa252616aef3fca51bd0e0fe31a544a9d4a540592a3)
(br 81
(k 6 13 0xa51f4d13244a90b6f8d17598a0ec529264d9e62590eef1366f1265f3389b1decb0fed13146594ac9848e938cff3ac49b15cab5)
(k 7 16 0x26c248e22e8f6a09f4931ea8b12266bec4098a205de1fd0b0ce931ee4e24dbe8183f21f2b55c225023a8bb271ec49d02498baef08f1907e3ccf6710dec5848108ef68a059a4ec248ceef40c6f22edf4383e8953793a4c4eac94dad41fa82165167d877b441f8d1779f40e9dc68c649b42d6aa5))))))))))
(br 81
(br 115
(k 7 17 0x105212c12a46fb0cb505dc7c11b7e325ba1642cbb10e8daa66fa767f0ff2f09eb7298df2767f2dd0614df6b91fe3246f81a161fe362767fabb8cab94b404b78f94b20cfe294b52c5bed1068a1213dd6878f96e12a6491f97d2cdeb1aae6facc8e95322f5716680d2e16404abc74833f91d4994b1dc7b24d2f53c672dd76ef0a25a94a778b5649663bd6e9b)
(br 125
(k 7 12 0x65ad4728de648c518ae51828318a54926c93fbdc2b891588f6618e312a54ae47bb2cc537a16394338b11ecc3af9ca651628318a2f8f8b11871f42dfec72be204933790e638cb222b9294b3488872c63fae42baccc74184ead592df)
(br 100
(k 6 11 0x20c6f0afa07093fbdc4293a2d4e24047a94a87245662d48b96a4890ab34492524a80a9e7bacd174a90913a27612a7d2d36cf26e1dccb5a9235d962419374db7c4bdc6c7)
(br 90
(br 111
(k 6 9 0x1bc4da749d88526cde258cf24e6e5449d18a854b6471d1a2275020952ba051d1d59e55465c7d0e830eb0f69524c872a92d217414ecf2bb)
(br 103
(k 7 11 0x948817687d7ca0c7a91238c748494a7ab943bd02388a50ce811ed12152891ca6510671438bb1e50ab30ae3fcce48d7672926384f69523a4b434962bb2744ece4449271d216677a90914b1d77b444189d2127d47da2f3)
(k 6 11 0x8ce9106918334091d2aa812ecee1fd5f4dce11d4f34989337867296f31d68343bbc1e420cfe48e3e46dde89106876893a1bc3ea14871d4829d63e8ea896291f1074b3bd633ad36b7)))
(br 65
(k 7 15 0x1da1d69e334de3dddeb73fc0fa768677bacd032ed4a29495608b366b3c3eb1c76b7c5c8d1182ef3fd4a2ccbb66a1c6086721c8eb04cd1a2bb67842b44cd1a2bb1a2cf23ef95b87533d8e7f8cf6fc14608ed66885639fe3359eb1)
(k 6 12 0xee2e8b7318ea344f66192a5f22e68b3c9bb7c67bfc2f93a53c3a97d722e4df182cf4a8afb1cdf33cc321d9618e43ae5c6304873950119acf24e9513adf5987f30e75adc4eb7d366f))))))
(br 77
(br 99
(k 7 16 0x1261ec1ea04935cb4c8e861122cd1d2ed40881278ee498ce79071196b940a0c3a87b4a90a3b52634d5262afc7db540fa3fbd4e3928fd7da9ec918a76b04608fb1da3b5f6b93c875548f52e47aa14d525ac13f5a63d592a512367874c7cf758ccf40e1e43d06b7)
(br 111
(k 7 16 0xc93f8652733b43d4f0cd2685a068fad4c52764748a90364ced0f15f3f8d72b06f4850f39ea71f58afc8793b141a9c7c4323e7b5fae47ba16a51ce18d7e3b8fe3345a9fd4a39d023ecf62568ea0287ceca292b43ea6c18b14e676abc7d3737acc529ea4ed7249837cdc3cced66cf)
(br 123
(k 7 13 0x33c2522150252b4c7da0cfe48d313b442bec69c359eb90dea919e699f6719eab11f63db142561ee3ed33f8a53b8f233acc13c489bd726165286886c3c8f97ccf1724aec631646719be0a0de6094a67c14ef19a86c3d06b7)
(br 103
(k 7 11 0x304b12ccbf1722164a4c6132307e4948ec26c62e5e72f2ae296127d9571bc7c8e88110252cf6471dd66414e11813ccf638bb57215cc95287ea545fb943e5f6929e67b588b1106a5334b919a5c94aed17279c956e52d970f)
(br 91
(k 7 11 0x54d2b60cf30bf9413b5092532fb7afcae3852f7186695360d2f48d6a54ca9a0d7f6f8fc0c98a722e4bf9187d2d46f39e5e283035acf39b8bf16a5f99b5364c9bd8eb6424a08e5928f98496ac52d64ea06cb2b65bea606e0659afe3f0f)
(br 59
(k 4 5 0x204b13242161eb3172ef)
(br 95
(br 73
(k 6 8 0x47496a122156a245632b0e3371925c96a39491252b91aab59d8b99bc0c394e26583d424ed5c87b0d285274979956b0f)
(k 7 13 0x2cc95bec94c24505d2385fe3f5f24bdf6b11832031f1fd72379093ec7f08618d82e50fe4892f218da60c7563030ea21a2c388e55c86b15d664ac8e9cac11ea41863729c562eb1da3950a3e8b94892a3a58a20d3a5983f0593f95c318ae671f2cb58c3c33a5e54e3e2542b8e1a9972b187953759ec9589d0aea92ce1e111589f4a09bcfb2629dc2606c9))
(k 6 12 0xc925e354851c56a9498221f092d572d3166eb20c4a4948f69360c6ac7d05095ae471499094094a648e9589fda6e7172cb))))))))
(br 91
(br 78
(br 59
(k 5 11 0x1f431452e12a7a4ab3879ce7922c114878b8813e916d30fe4090f659de749c6b5)
(br 67
(k 6 10 0xc31e572530dee332c3acfe878511652245ced4147abe4c332afc44ad4828895fb4c46cb1c9d7e239ee405a66b)
(br 69
(k 5 8 0x19ecb1ace919ed304f14c91678eb35afce7048b3d7e6f)
(br 63
(k 7 15 0xcd2e4b22e4d53a9ca3ae02b338c588eb56d01378d5bac8ebd4fd3e64a27691a57272767ac6c9dbae124741ad2bb1c9c5cc3dda21258c91328e23b819238bafca58b12c8b90ae2247aae50137d04711817a90f529d7252c680c5d6619471224529f5d214cd62247d1d72540c5cc5d7ed30729c47d14d7e43d96134cb71927358bf7a8717094ab5109206eb1ac915f9c6e7)
(k 5 12 0xcf21e424879bcf209e7d47c729bc91699ceb3122c510537b8c87bbc8790f5a8cacb)))))
(br 72
(k 7 13 0x2245f0be43b4c68b9cef10e3290a1f5a2830c3419a6b31cee319a3de1ecb11b0de1fcfb41729ea68986bf067ace1e2f83b64e345eecf2065f3bcbb1a221e5244a6e6ac3c3a5a27197705418c520cb37390f0fe45d069bacda6a5)
(br 88
(k 5 7 0x1ea6f39cd33a42199ebf19e1ada274876a0d72a5)
(k 7 13 0x5f2161f56a7f16a46cfe652cc115213d96a793dc5a91f2e47f0a2d5878acc74793b4fd2a64e0a5197b8fd5da0c879061fdfad30c52e61e40c8fc3cbb418fe2e47f3a517345a620c779e6d13a56a871ea6792339c41c3cd3528de33c1f8656799a831126f23646d9e218d6adad5963bdd2608d30fa830ae42da615c768da3bb3d0677a95720ca5c90ecf09e6b5f905176829e58a8b))))
(br 78
(br 97
(k 6 9 0x8322c738e13786f45926df0d3ad8a935a1e1c4d30defd315260cf271d6d3162fd4192759afc6a9123d93937cbf10b0f20a62a63015c8c539c69afd6a87)
(br 95
(br 89
(k 6 9 0x811628b9be571a6219bc6a89e7533c3acb214522244e5588df3a8f539495a04de214b11d457318372459e7f)
(br 73
(k 6 11 0x34c648e51f2c9939fb091caf5182911820fecb1ca8530455938e5698768d38296476b448b388ed77ae449c93bbd966f9aa25582b5)
(k 7 13 0x7c8f56983f33dde810ce06f2719f0f3acfe0bb272130f1d5fa1caeb69ac47eb2415dea36875758573ac6f40992a9075a4e7f34d622a952b924e204c5728672561e21e7f4047ab4c88bbd7220c21a15523f5928702186369ac45ca1eb614c7799c876791d10ea92c669ac4d68b)))
(br 69
(k 3 5 0x4734cdf39c6f)
(br 67
(k 3 3 0x3ec5ab2ca9)
(br 101
(k 6 12 0x19e33d267f9fc599dc6f8ed3ec87b7d26858e262887a4c1f77ad437c933385724ca8b3c87bbcee7916254b2452cf7414b143d9e3dcee1cb0f2d505354ef37cfe83)
(k 7 14 0x10f1725a9dcef324699f61c506304cf1625294f3ec74c5d9e53c3ac5dded31023a8cf2c9cab51a237cd55290f10a38b3d62833f820a7f20dbe8121e3cac42c5d23c8289a6b14290200e4729870b94f6cf3791f0f25aa5e859f6cf1bef73bc688df6784e37ccd3796283338628a55a8cd418cadf34c7e90a1c491409a6cf10620c42b4d9e6fac4ee1d66f25258a12529ddceb3))))))
(br 89
(br 82
(br 115
(k 5 9 0x3f47f1741471a330f0f6465533f4e3879a652dde870eedf)
(k 7 13 0x3ec4a84d42c3c448ed4aa0220c87429fc3f4e93b8e93f8f510642c2414a1efb18442bb4d14887dba4cb4a8573ec7eba45ab2c5aa14ed4157716a7dc2d0ecf22e3e96a34d0f12769c248311287ad480c5ced439234247d0c245d768e91748b4c42c3c64a0c6aad4feef21e3b8e11de670693547e7f122574187d99c6693726f05449dcf21fd6adf))
(br 59
(k 0 0 0x0)
(br 88
(k 6 14 0x7d33ce71727a83193b72c24505fa49df6e127619cfb4264e4b636f51fa549c2ed0aec310aeb5f887982698e5649fc677b8fd1fa7085743c913fafdbe0fdce95)
(br 74
(br 97
(k 5 8 0x85649070f106e74bc2d50682886df20243d0e5bcdf3acae60c86bf)
(br 61
(k 7 14 0xc516a8735423a3e1bcb58d9a6879fc7e9da7a922bb2563e491bd6365703f552e12e4cd9287cb85111c56a46dda43df6cf17e324bb1e50f34e4a34cbf3e94b4be1276bbc4247d648a9328f2f70d3438ae4897ee71722d482ce50249d9edf)
(br 67
(k 7 13 0x127282489099390975b2449d9241ad49496a41c3c45d090fcd63fae6d307cc346d3f4ed848d57a87f34dc25955375afc1c487b34b9928f5a78b93e5da7db3c8f90f47e125153754c38c3c6f42dd6e70cf43da632c84b05063ed92f7)
(k 7 12 0x124c91aa47dbe2e99e429bc609aa6490a67afc5c8b9659be6690d354c11aa0a64d615de679bc851c5920aedf3bca09f6c907ed30ea428d51eafc64a1e07d76b519a4ad920fe023a8b22d475b24ae47192f7409fc679273f42bb84749a6cf39c2bafd0267))))
(k 4 8 0x18a8721e678e55f8fe6494442a0c65)))))
(br 82
(br 97
(k 4 5 0x93116c51061dce749b7c71926c7)
(br 99
(k 5 9 0x3ece310f3cae4b1062ae61e931263ce1e71aec7f1fe0a653cbeb9458fed3126c9)
(k 7 14 0x2f90f7dae4d11f6304775cad4c907f7e92634de63d9be1fa849da83212d31da79748b51d27f19c6985f498e93f8e941b3c106952143ea24fe24ccee710645b7c318cf37d06875c8df12b69a1e48dbe37c53495ce7f19c73a2c738d67f8ce3da1d8a16a212429ff3b47d2f48dce7f1de8b11f45c8b73a1dc6bb24e1dc33ad50f3ed9e324fb43cc519485ad5be37d0ecb)))
(br 90
(k 7 13 0xcf4245d8e11831d1c30f0fa7aaec1ed2ae55f8bb2fdce930d33057e799c67499683059394879265da557e3b9c6658bf67a2c379da0b1ad85d1951b35976bf1723857e66b3d16071728eabf2ec619ac74a0ccd2250e17243aeccb3f8688fb5cb3c7f21c67bb526a9)
(br 84
(br 73
(k 5 8 0x9517c67bec5c90ed30dee7112470e23ed2ac91ceed)
(br 99
(k 3 4 0x748fd5fa0c7b)
(k 7 17 0x22e3d5626898632c3ea3e76ac4c34a8ea448f54083a99621d6c2c4ce2048e6b18a45c69bfc9158aed1620491aecf6bf07fbf48185192b94ed5f99acf0b239e3e10af7379161928f8ad9b48e379fa7da548310a6b09a8923eed05e214d68b5f895394ed678cf0a23f5a28b9dabf38cc91d25f8e2835da1c11d1b3946f4a8d64481ed2abf20476a1418992872245fb9576162bf22506659ee7f)))
(br 72
(k 6 10 0x7a8fd84b8463c5cc333c698831d6bf3d4c93faec299ec39d0610ccf2ed7e8b1be638384faf5196d53957e194ee718bf0fa86a157293)
(br 69
(k 6 10 0x8787d5d87172afc6f1dce30fad11dab91ea19e70a0c379415cb4d8e6f87d14c759ca5d91c5f1bc33a0d7e2fdce95)
(k 7 15 0x849d6bf3cc7fb4cc90fd0faf56497234c7f1bce33258e7f8c96f8653543cbd48a9da952327e8fd4a8ed2cc3c84895232b95cdda255fa7f8ff7c93b7aaec24a7dc9c2cbf5ea7cb257e34c61a16ed10afd17ed57382164a195d27a87b0e2e11f6ff3d52abf1dc1c47aa557e7b9ceb938dca930e7749a27a9c633c10c36304ea679fd190fe5450a3ad8233b847e8eb429ca338ff6ab4d7e83)))))))))))))))))
(br 160
(br 86
(br 67
(br 113
(k 6 12 0x25ab732cff1ce50a2e8f9921bc7dbfc7dc7cef1faa193a8c8b1214969e5b8d54fa3f0316e3e592918a373c6c9889759a2670c3c47dce4693b7f9272e61ebb)
(br 127
(k 7 16 0x39c62a4c939d62c69749afc9b11b3ecbf49b2c9f0eb6490b5c97d3ad4e10d7e65a0c2354231454c552d395f642d0617d194b9ce384f91f2cb5a8b51ea7ea9c96c7d922d57239c5a99650a4c2f9170b1971f60a8c2d52e4fdce5cd7e4650b25b1f276a5d8d0617c3e9738fa0d46bb11618a934ecc947cb9518a35399649c4b9aca75dbcc9f8835d97e2fe3713)
(br 92
(k 7 14 0x234419264d99c5a926798e948c638d85f24c9f81a2c2a49d5f8bf3a44741885afd1647d9652d3e29d36df1be3d44abb57e29cdf202f53cd1abb1da6f860bb4e15aa5aa30f64d96e2fd16499770f131769d23960226d199292596892c0c5dc3e22e714e32d4628cce5f8bf458e1454e96fa1efb)
(br 106
(k 7 16 0xdf17a25d763bd362cd6e3cd4e4fbac768a90da54c552d1531924af93a4a245cf95664240cdf508eb40d271772d88c4c4b8a5aec2c95c9b47cf227cb72cd4244992a517646e27011766293116ef94464e3b45ba84e74b6262ddd69112e4a51f4c5254057e2865a495f640d92f5)
(br 78
(k 6 13 0xcb3250f17e5bc9c6489e88b92be52d206e7222bfa1eed5f8975b8df65c4c5a9a21cabf3052d88911648c1524d146cb576bac808cb7e9dae112e508697c879658971166fbe4aabb57ef5)
(br 141
(k 6 11 0x3e4a11bc59afc3bcdf9188b508ef64a1e40d2327ca373a9410d7e8196e4f891598ef51b8437d263596e37d4e3f4e95d8df73c4c498a79b89f738b38797eeb)
(k 7 13 0x4fc4d93c6727e8b0de52a8c72bac4b927495d63789345afc58e4e4edd6ef1262bc3c6099243cae26c6fc550f1be37cae779f33b47c85528608a72bbb4992caf91be28d0a7792d8fa964e0aedf126465762bc3c3e4f360a5b271da60c0e263048795ca490afd4f45fbe5214642fdbe8794725315c23b465d15eb29)))))))
(br 92
(br 125
(k 7 12 0x12308e1bd06b1294468ae71a168b23e4693a9b1153548ae545249c9d146932e8f53951522522195fea71ea4ee4a1a49f9bc8dca9311db1942ca9234ba4fd0f49c52a8e5a9f0bb9fed348d168193e45493c0d26bf1cae727e2c49b1fe8d7a894a0c5ea8d038a9d2df)
(br 115
(k 6 13 0x2024f54a5eb953911f146bd80c9472cb41f49f81c74b117a464b79293b8ebb45149327480a163ae91aa29d0f2dcdf76963291da9ea4a3565a24e2f11)
(br 90
(k 7 13 0x14410c89699a239437bb445b857e3ba4c19cd153824b84f3418bf1bd2d4585934576658514d911344ee8d05f1bd164d8709f490ba421d9d26ef0fa4683ca0c93758933387d2067945895518759e71168a7c4d8e9418834f946df)
(br 135
(k 6 12 0x234769d2830ed3a49d41afc5f86d2748faa4e14191a9f13e275da379be9b262779be16e6393e7d1ca5293ee9ada2c2a4e14f9dee30836387b5f8836faec4fd3e22c5d9f5313a57e93)
(br 105
(k 7 12 0x1bce93d4a52b685a5e8b26c93a2a2c5ca528e5455d622ce574889234937aa9c448379125f11c9d3d89118ef53a50644d2f45adc45d23729127089347dea8988329dd6bf2624d87d1ec3ea4c8b5fbfcbea2a152d574aceef)
(br 95
(k 7 15 0x4888aaa4c12149123ef5469d24e96e830a9ad88348c893854e5d8e13a4659c27d214164c6794695b44cde8b16e1f4548bea72dd1a10c90c4d2d45865a2d2244d2a7b18e1523ad16514193b819c29f1159486e899674c67e18c42b2222cf647174895d8632348b4660693)
(k 6 11 0xb70bf0349ca2b1c63b7c6faec12b6576a9a3cc45a5498aa4b2c84bd8a9458e8bd202e53fc9f94d2a3218fa9c88abe7689b9e492b45e670a7c7289f45adc759155eb7d07191365b98f2d)))))))
(br 122
(br 78
(k 7 12 0x29c225a64bd2232d6a2cc63a6c279ec72c054206b53b4e3e2857eb712e599961f4831a4b325d7eb11a62c4915fa4c2e8c52dc58bf6762d5e62d5c29f16e196690de969f52e33891458bf758c0afccb2dcfd819be99)
(br 106
(k 7 12 0x9f12ed350c5dadc8d1a68f8a6c8d1f948bb92836c0ced8ec9c4bd22988612c49b23e914a895226cb27d1fb88df2ec977c89511abb12327a4cb4969925dbac3c8d32c7170f22de2f7d3ac69a6e8a5545468b9dba8d329648dbe2de0692a2caa264da25ccb2fcd30f2c714abb968790553ca5aa125e3b21)
(br 127
(k 7 14 0x3ec51a9c35a168f81ca35292c4a5146957db1c28470a349f51ad428ec6969160ce4cb7cef22d6acb0fa45c94d3d392652e6f84c91a971eca75aaec11ac722d0622d265cc93c2d7689afc899931fb636389729c9b54cf3a58a79391542d1d27c96c7d46c90994551d44c4cb1496b2650932c94b91d28d292949b14a8b6396a3843f5c28d12e509223ea657ed3)
(br 99
(k 7 14 0x8ba628d4744595b514beb10d6a542c45897379be978834ed4344cf3a786f9c8a50de7965cb457c9fa34de245be53e3e4d95b1431f52bec18c97a9ef342d1a9492914e5bc7f2f1371f09f4f52b4c949038b8c63d90645c56d0b2f9bcfb519490f66d3e446a554e4bd36c910a234cb4b8de32d0611c31d94cb458d33d87b20d92bf0d62fca247676419462b6a129c9dbede69f)
(k 6 10 0x58a9d271a6b72fc3cb7c3bd7625d961f59234d6e2ecd35f8bf2c5be4112a3bc6fafccb588b776d144b9bf2b)))))
(br 117
(br 78
(k 6 11 0x58c74b518b356422fd525a9a31116e4f97e62b94444ba648c9344e54f92544c044f9255f9e627d8268bb4324d329cb73163a729dae1)
(br 141
(k 5 8 0x24c7fa8c5f0a2648c9709329f1de45a165993eb71464986b69a9c3d916bf)
(k 7 14 0x20c4bacd8b1677328d6b21ef340c50d7e25d475b23224a8322d7e5aa9c3b94e29d163b67e9324a25dc24ca2e8ac2c8891552cb326c59c3d2e26dde0b3b795d5b0be6b2ed6e17c36a2c6717a831ce7b16aef1131f538971cea70f2ed6f8b54fb54519172648b344b52c52e315be45473b04d54f872a4285a5d764744756a73b148311a3d93279aec8b2c54e24258e2a9391596a3a8313256d16d354d7eff)))
(br 112
(br 127
(k 4 8 0x1210aaafc5fb04c590a02e523625cd398a72fd)
(br 113
(k 4 7 0x474c518a49cb327dfa97192a712eb7)
(br 78
(k 5 9 0x1271f625c9f809f2e510a368a127d9664982fd064bf4c1aaa8a5a98b1d23aed)
(k 7 14 0x92ce545122fd45dbf63086e511d4bcfc498855f96f0f1ca6599260c0c294b1d145484b5f96f2521eba8a992d253d7ea4224c32af4b321eb72d449afca4b05da2dc653b4c5495e649cc11be8b28dde17efd2d5555347ec95f3290f92cdbe44c77a4d7e37c1bf3b58cfd0dd2689afd162cc8b47d6e0ce32d166fa4c3b2cd3e1929f1ed471b))))
(br 127
(br 77
(k 6 11 0xb56f90d6f12f4b1be29d1a2d4633cd9242d82a322c459decb0936fa7c6a8434ca520ecc6184af8c68d1ed463e626c70c94b98ed3)
(br 79
(k 6 10 0x3bcd538c6fa22344fa3948b4191f5193f71cec4548ab7d0645a646886b6396352cc7518c745bcc31526236939d88b71906a5)
(br 82
(k 6 15 0x2c61e6966a962689ca9746c8522c4996244e3229dce6faec464c94b8fd6f9cea319246d4ecb1f2324fb46546a9a26c70be2edde7d9ced3)
(br 72
(k 7 15 0xbb25c9d202718bf888a2c549dc44e56a8d57ca4c9692d7c9f62fdca7185fb949738e9a32cbf9b8bf858f96f9314452d46416afd371fadf9d91514e63d3ccb0c73937e2e39519455e68d06f9548d216ef3ce2a06371255fa644fd72ac431ca71769e455965567299)
(br 52
(k 7 11 0x2556234d326493bb2919277315951afd0e95aa0228d8b2d09325d6228c970b59220c974c8a737d2146c5434d0b5d8976098a4c501262bb6388b8d390a4c7b5fb943e90a3bce938e2e1d24e5fa71a4c9d948ef16ae329de71d)
(k 7 15 0x484893447e9caf90c2508d30c2bb49b545d9214b8ee538bb28d1212e5f184775a8c7658ef1e451a845d946891c6cb318bf1f2c71ca974de762ecc71dca72428914e47642b532c69cde2e28c9b96a9719662976a71167779a348e8857e8e78aac4638fd20d2ec918e17d762ec934499699))))))
(br 77
(br 137
(k 6 9 0x431aa8b0f3719270f2ee45b26df03f55dc643cdf275d27cb1c2d5c6879ce6f8c94fd2f538bd49c0c2b93a9b98ed3)
(br 142
(k 7 14 0xa738cd33cc5386f232a7749e65acfd0f47c6983eaf4b517ac90ce9337a3e38e1ee710f34ca75e90f6490f65bbc2cce33ce7e8f88b8791f81adc87a028f85f1170f7490f76b1c7188d638e379a7c3a4639ab712c8c73689354a42df)
(k 7 14 0xc9206d528c325f2a69da3cb1c81b8c81a1ea2cdcb30f2df0fd1ab4b24b571c72da794b2970320715978238995b97c2393cb6a9c8cd3c699bc969ca8aad67e1a72d233034563e48c699cf1f4dcb5a4673b8c9387864c0c4dd06508c13ca1645592c73553e324859dac71929d355bf31)))
(br 82
(br 137
(k 7 14 0x49c73c6d7d167534dce305da2cb35b92646cd33254e40dce29c50aecb36f8769f269ca52e40c8b43cbb719647785db549dc6dda4a4d51b5d27e8bb71ac45b8a737c4ddda7cca4ae850c6235761ac85a2dc6495f2c7)
(br 157
(k 7 14 0xca71a5c9f13e930f26d2366a8a732897338d536a2c25cbb3c9126b18220ce53a4ef6a9194565229c9f8d91d495c6b114618c5dc0ca34588b498d524ce34f867448b1358b41b516489063c8b35d8a78dd2c5d9466fc7cb596e43ce7284c98da142466332ce31f42f9ad2e339034f85719cc93ece3518a71ad16c7)
(br 147
(k 7 15 0x18cc128c315f225dda3e50a29d6228cbb7789320ca36f86534d6e28e3f290d33254e6f8d35b9471b0ee2456e6f90f3bcacac5034bb54a6a7c40c87a5cc61dc9bbe54669b1c1ac632c52e8f87b29d8e3ed46e3)
(k 7 12 0x2071552c2c469b1d4b2f94b27cfc748c7225fa25c9385906df12e739a6598636396f0f14646cdf194e3bbc7cb19191c75f28a7c87a3646c7ea0669b1c5bb8d7a4643f55d0f4b69a52c3db1d1f4c9034b62e1befd94d3c2791525cbb215de3f5be37e3e14377c551926efd1aa71ba62e16e6fc6ce347c4bb1d7a2b6ef3a51940e9a284df32d4912e6fba51540c53dfa95a2aef1a28cbb6531d))))
(br 137
(br 72
(k 6 10 0x4dc818bd6394ee34446f91581b9c599fa455c66a92788bbc658b3609459491939ca72ce362edaa4a53aed26e4593af32ea4a5da7e92af9)
(k 7 17 0xb539c7b1dccb2dc9f8d556d0f1cf1b2750b5f9962150343d6e3ba2c2254e73858afce7458ee6599cb32763be52264f34e9c61db2938f2638c5fcfd160d6cb2fc852de06971065f8e91dee33551b40e423bd6685aec29dd27e9de8db4c809717e887c752f26efd18b2d749f22657ec7))
(k 7 14 0x2f49b9325e8df85a5e5165237d3afd13a516525c55518ee58cbb47d9c67989bbb4f3b292f2dcc73cce3658e346d131528a9e8ed3ce2ad514e769c63b5157997e62979778e58cc4488982524c0cc5114b5aa429a24abe4779458194596856d7e87bbc4e5de81b9cf38aa3253cbb97a58b8c6893b37d1a65275fa35463bcc9d14ee339e221196392625d96599825918ea90ca1962a4eb45db1d))))))))))
(br 70
(br 93
(br 92
(k 7 17 0x91b7c2890a3dbbcc716a8aa02828b891d68a42f53ce3e0cc79b4d23629114548898a6d524d19892308b40a42d506340892289ecfaa707a9dad53ccba4ed0a9124c6f9da63a543fcc7798a7759be455de20a597687b124faa9043338ae438679183e24e1e2991621c338daf30eeeb3b491bd5aa1dcef286ed608c31eb236fa7c3cdda2fdeab123a1745fa147fabe7b3cdea3d4f327e0a20a7b37c82b05daa1)
(br 113
(k 7 13 0x639fc5aa9c84899359869f1422843fced4a9395f2de2627dfe618c5404d14391c89af22d4c534662182c5525012127f98689a5477968ff44d4327a8730e422d468bbc29e76ff93a5c44c7ec9cfe6190e49c9da9dfe4fc7ecedde8fa0c287772263152252d3c53a1c93dfc93cbcfe0fe43d3d7f187573cd3e8fc8c4f906808775ad1b295df0f)
(br 106
(k 6 11 0xf51f30118f132645e9f26f891be4eb37d8a31452be493d25217aa9c6f90e61884be4c337d8a405ea951122653e192f53b4fa3d4c548982bf2d4a9)
(br 99
(k 5 9 0xfac94c49505d1f4a3418f34a8df89a843e9ea5090548afc3d4f348d4e3fd2ac5)
(br 127
(k 7 17 0x3bcdf58d5f25c42afd930992d5055392a2d47d59434a257e5ccd14392629dbe2ff26124df50a0c1f52e5390e5f93b3e6364ac5a942f56fc4c528b55f92e2d4a543942d306346d3b538ef29ca63bd061f542a30f5538eb4f9a64bb0c6289507ca11ac914f90e2854e1ac9121d2ef3)
(k 6 10 0x5e40bafc75b443ec0468a5480a948993e34d4ac50ca404c5528a33ea846fb0c4c45f9a687c750b778bf12305315f218a2fd0f09295ca1947798d0521ddb1b))))))
(br 122
(br 106
(k 7 13 0x48c81b249f4849892344e1227e4e82af23dd09628bf908852429761a9c3687fd7d4d48c4bc5d86a503d916511a70523e874888540d3e2452b419174f50580adc14497a2e93d34ed5b6124ad1782869cae5a3ce42b9)
(br 92
(br 79
(k 5 10 0x242c73acf705119dd22987f5b85365c9c61a121448791b7c5f997030ce6596f15)
(br 121
(k 5 10 0x47433c8515538a74396ed340c3ed2f5392a58885508a74596ec706f539a2eb)
(k 7 12 0x1174b505454a68b8944812de830c6919692782a433920a24d7e31d36658bf6f82734d6e4e49191f53b7c639635396e6fc9cbf85393a2ad3bc93918f1516f0337d8632c4db144dc7ca12deb77bc742847da129b63905658df61927276525c28ba148eb7d4e4e434c839f8c38fc15175bcac246b79c89ca2f4d2753d4750a48c42c753981a2a3dd964b5bf01)))
(br 127
(k 7 14 0x9f24e9722c4d92724edf538ef22490a9d4649d4244d4ac5041b7c8ea8d6a49df645b2c51840a8c4da5d6ac9242d320ac714626d2e3b89590c8b28c6b6f9a64158e37d4220ac728d4ec325a37d960b496bcd9237c99618a768ac43f4a144d8e29c9719e4e1eda6bf)
(br 99
(k 7 13 0x105a68919c90a2922b612424163ae94c45194aa10be4f9424492a8b903142850be7b538a374b0c7983d44c8ba07375089687d51a849d2944db0d13828a369adc594fa4b9d27082f906a322c7f37c8ea15422852a3cd96b107d3242e90a9117c489132fa5c95589363851d62865a9d3a3253e1164fa149337d42bf)
(br 78
(k 7 16 0x29c871c28986910268cec9ebe46fa2c9ca454e14d4ac50a3242405f245b154ed32faa124621c8eb7c9b5aa5e4fb2c4b8de5190e4f906688fb202449a35127d4e40d42c30594d94e4f91d1e74b0f7271368510e97628368e5358ee45a9da60a67f3dd96b72c2748514c87ea4442a7c659a301136e54754e0a248e024fa3a6926445a456e4045ba44e559542bf08e9233b45c995f8c3688bf37d96b1)
(br 64
(k 7 19 0x4bc2fa031722a4f6435f1397593f6991d6fcac9c95f909fa82bdc1f4bf27c6b20ca329c659869529a8925ad15a9364885c69b153e48bc844fcb58a17424cb43521461c5509345622fc4fa02850aa7f1a2a3508d1196b17ed142d4bf8e962af88eb1462b2cafb0c91afc5b8a74fad4a25342a2a722c938eabe958c54fad490afe0b53)
(k 6 10 0x37c2c57e6199cb714e5b8b730d2e30cfd51cfca28fd53996518c55b94a2dd868b22ab6a3ae508553962f7)))))))
(br 92
(br 138
(k 7 15 0x22c9ca029e9c6ff43cdf1c61fc5f93e8b2de3646e4e50dbe8791d4e4c569bbd030fe214df59e022fe1e5b922414bf4fbac1f493c153e47ce187a3a46672ed045b4d035399622ccb5b869a9cb7638eb31c3cda5014fbcc38d3e878a727de629672fb)
(br 130
(br 156
(k 6 10 0xc729c539fc27e163b517b091b45e02314bd3b6333f1d2314e98d92d8b8ed878a98c8c5908818ea94639fe799c22ddd713)
(br 147
(k 6 11 0x2f27bd34bd3b4b8a1e4fcf49ed94749630f6b71d6a12570fa689f9f76114319b283dad49d236a11ee4fa44e19ee349e89328449a7dd227dd64adef2d1e63ac8fbcec28ea334529a20e3321)
(k 7 13 0x11d1da7bcac29ef78ecec9ea5679c3c88a2eeb04f7b9fe7d9d258d8e6991775cb4799d696c8490a2c508f714e7b19638cf6b7242f32e91b16ef724287bcc79bae9a3dd193ac43d2bb6a3f218892b43c37bcc8fa7daa5d49593e8ecb44fc3ceb74aa47d91b17eeb27ef71d30f9592b46ceb2eb0f9d9210be5b97e87dbe6e3a448aa4bd5a67a85)))
(br 118
(k 6 10 0x17521e48a1c5f98c87bcc91d144da8a58cc643c95438653ed0f79c44799223cd39246cb192eae10fe9daee4f96e5c56a32a8b1d)
(br 106
(k 6 11 0x14d206439be52495a6c2479a03191e7210a913e87a064298a02e9203110921e8f345d024ad0f88a6289a3218d9b90f0314e8537e033d13e4ad0f27e2249cdf84ae32d)
(br 150
(k 6 10 0x9512224d3e808c32469f6f8932864e40672c50bd1be9b28428a7d8b1d12380a9421cc6c3c28cac832771d4e5178891d49e12b5)
(k 7 14 0x1643697b0917b193847993e87c4491859749a61ef0f48cd31214288569a32a71391d30f34d7a386429d17180a1290a842c9029f628c118a34c60a7dee5f89f77b847b93d79c456a614c518e3a5a68c98c6160229dd25bcecc29c71752c7488a5442a72508a92f4a58c9a24de0345))))))
(br 127
(br 88
(k 5 10 0x3a441a323867264bf4913cc5fa922fd4290b9439539324f330d2a3f4fb151d2509a2455e71d)
(br 97
(k 6 14 0x1212a32713f1b14e4fa8c2954e202a72258a5a835c157e68bac62c548eb1c958de4197e4ba16fd16a5b51d314b574996df146fb03dd8c8b27d2e58e4ee3)
(br 95
(k 6 11 0x509d63ac54a2ee51531d4acc7430b555463345d63a5192558e8324e245425a87d2452e931ca448e51df1d5a9013851d22542d323713)
(br 84
(k 4 5 0x7d344e934c3e9f2709d2c7)
(br 90
(k 6 17 0x12ae31e63ccfa37cd237d3e4389f25d3617c90a7a75a5a88b24a5bcd1d3e44b8f2e551b1444b54629d24dd0e7789b10e954fb04539f2799becb09f798a746e0ad10c5779a2d3)
(k 7 11 0x13d13b5191d1bec93946679d2c798eb31e9631ceb8a89312aa393921429bc8e870a8d9250e0a64e26971533ce4e28dbe58c2ca8d433cdd7370911c2e551926a99e6fb0cb488c78e8c7649ca18a930cb255268aa3f0518ae121d3e3a4cb1fa828c5729a6871967f1122458a225d2971e6ef0554aa7d46c1))))))
(br 113
(br 129
(k 5 8 0xbd22284b9489cf480a331538487a32fd05d535ca809fa466223f61f1d)
(br 138
(k 6 16 0x2369f1795ac750f0a714e5bd8d1350e4e4589f3267e6389b2f61ef32324ab95050a987a3afd0a512ec34267e93a1efb1575390f6192e4fd6f01)
(br 84
(k 6 12 0x6198e87891a1ecb529014abf4b50c38d90f18f2d89a228ba3231dc24ee3e38643050e912f0f325862554a30d22d5196e5)
(k 7 12 0x5a84f45a9d0f1967f14a62a0a58dfac70a58d98eb71fa26cfd8e8fb52a8c849212df232c73b7b864a3b4f57c91bf55727d8e515092131709b3ce3b2d11d708c961c853b44e7e13e48d86b52c61e970a54b96e3ed4e2f464c9748adca99d2c3218cb2f4b521c5e8b541996a7106638cb4badc8eb0ec63bc91a127cabea721c35a3ab78d884cb54518a426227494b1d119aa94a4abf54727))))
(br 99
(br 116
(k 6 11 0x96c9c4aa5d0320a8ec4cb7a566f93e8185ea9ca12dc90a7cdf8e90f29b4b14e9740e622de269b0de2865626493c14ed4fa722df053b63ac3)
(br 98
(k 6 11 0x41491c24918a76996e5186334e9628e723850af720a53c9f4fe3a4fe2a12353c751543cc170927848b789bcc5f5097294a4860a2fe9af9)
(k 7 11 0x454f913e919aa49ccb1918689186378fe4f9be951ca3e5aa8295248d86a121e8e8f38a9aa7289b244e120b611ca6a95331508a51829b14a70a8470a263213e6fa94549f46914b1326d2acb1aa07d8a92ba2bf5c2769ca20ced27c70aa52a1f4e18c8aaa0af94742648527dfa8cb846090a7cb9542bf)))
(br 106
(br 117
(k 5 10 0x11916aa72843954e29d6e4f89f6192150ba44650945d214554e6090f5b942c5)
(br 137
(k 5 10 0xd33248743cbf17e5551b3f9a7271e71512a65aa43f4b55f98a80b7c769d303)
(br 132
(k 6 11 0x2451518a29dd2769bec319225c8b4d8d34398631522bf304458f74d9fa43986bd0bf808bd748f962adc524a720dd2b5)
(k 7 13 0x4c4b716e88b14bd2a453a92988cb7e8a740e0220a88a7c8348481c05d220c5f98c9d1168792241a1dda315bec320676a2a6f923122d322c96a32971e676c56623de769b18227ccb25c4ba6e4681829906b722ad32a4c1314a246d2d48481bb50e48cc6242e960d71232ed37d8646d0334cc337e2ea5))))
(br 78
(br 104
(k 5 7 0xb52947594a74c74f9186529f242bb4808df2f5220caed6190afd)
(br 116
(k 6 13 0x89154729a45e844bad7f01034c050e90b145f9ca6f8b709721646bf17edf226029b0aa2153623a9b27d8a8111d629525aa9482881c291d9097a20692c10bf37d36b10e50bd7e41582a1)
(br 80
(k 6 10 0x554f9242476027c9c2c5101a289b8e85b9b4f95252270c14a48595f9f698bb43849126d8a6599232c4da157e54962e5)
(k 7 19 0x23a7d9fa3f662cb0ca415f2a493b76afc7b91d414eb6186f698fd648f33957a11b4b60aeb212426464f996e53e57f011d634ca7b0c9b24e5652eeb82a623ac1ee5bd370b012f4854e4c18e8a7848a718d3f8891d7089390f1114f0124f0926f0579927385097d931222a2c247092298c75ca16e32e1ef71c225e0aeb1c216536e59089b42493a273d226a6c15f2c5))))
(br 141
(br 79
(k 6 11 0x2967665c9c5f92ceb0a92fd2681b840ac8b32ca681a1c43a8c32d1f3dd863fa0632ca72fd26186a1142cb3dc43a9d162254649186848bf75abe31435946a514b093ae762a4a53aca32de0a81)
(br 81
(k 6 12 0x1bc8fb14d1212244ed39509a79d623abd3242fb1476b0e7e3acfe4163ea70c52f63a43a0248bbc61a3e3b5a23acf7628eb475deb7)
(k 7 13 0x912a4b50eea524610ecb3456a3959207d5f18c931d67c932d348d8a22ceb5ea9c34c939be913acd63acf6226a90bea129c509ac508466532d0e474848658ec8c19613033ac7c84953a1f1312281458e1116394fa3f522a12cabd1a465a9c70ad526bf142658935fa3e7b8e91950e2148bbac42bdc43bb49153b0c2194a0cc21a2c238989f97e8b818f717e8b618891caa1345a6b7)))
(br 162
(k 7 15 0x4148e91d7e88f552565563a72a84bc8fd50c647e9ca82c04938a3395018ea2ab6b1461942fb048af5de618952c4b530d9641475b957e2447ba3a58a728ca94c323a8cbada22dc7f2a4eb1d6bf1dac3509151de4748ea45ca619198aa9c475d661ad4799366196a9f2847da94f9628a514e69b14a91d672a12bf0f7a6abe8bb0e02811da7e97a628bf729e63f60331)
(br 155
(br 50
(k 7 13 0x11110a1ee5196e856294b1d23a7baae315278791d908c59cc1488a328e9059cad2ed31a29ca928cb72df3f23a8b306aa414e1b294afd14a2fdde629f6314bf325d7152023cd8a649623156e8794322d0348d7e49d964fd4f27f1d4bd46e5)
(k 6 13 0x11955c629a2404c528536315ee9595228cd134cc552c7434d8a34c97106a352c9c7ea2a3f5be87a4e446063a5a71318a3a5ca5a84b242bf3060a768bf14ac58abac5e96a2fe2a4551d445dac3))
(k 7 13 0x16a7ec755f4445aa2a7e87b98a5496b1d23b150aae5186fda689f304a32a43ead45aade765104dba519404d11eeb53163a4e4df3ee2a29c91136c57289b7eaf4a68a518af717afd8ea4219634d8aa5938c51d25f93ea7405d624eeb22e2705))))))))))))
(br 67
(br 118
(br 141
(k 6 12 0x166778d5aaa845cb9c5c8b33053750a462860a73b94518cb30c61c8d422e477a84a72556a73a7c7489f5a93f73ce43c92a13bb8a7ee70c298902b55c966bb0a13bcf75993e285862e4b35d9f30f)
(br 155
(k 6 12 0x2fca89659ca8aa49fa8a8979fd8c729e644cf39fa2c48cc3a796e2de7e48c5cc95154f88b172e55fc0c4ec49c9ec6459865be0660e270f054cfc7bc3d662d5ea20d7eeb)
(br 106
(k 7 11 0xa7112b51767992273c4c28489ba6522e65b0f10f3965a554a5cc64f1125a2ee4e878b92d6631521e9f94b50c4f2dceb938bb2d49fa8663190f7728a94f8bf93a2639d762ede61865d96eb9296b324ebf3be1f250f7c9a8650e963cc5fc9509456066f9d71f)
(br 78
(k 7 14 0x7f1823ac539275fc0d07552cea2927aaa7c92a2239c972dc4ba7ecf3916e1fcbf0ff032dd725b6df0f16a32d6ef31d6306064f92247de627c94c0e1f852169392724a93ade83aa92748a5244468c9468bee722fc5b9c2b9878d179cfc8f93e24b615f9255eb946897e72a1ef92de2dc93dbe1e4fac22e492d85cb49)
(br 148
(k 7 12 0xbd1a2c12ccb912347e063a42bb064e645d648d5444c6fa0d52284b9142d13ed865294f3dd6f47d235993b0fe529368f9956f0f17224459a9509255062e4f22552e2e4c15f8611d2b95aaec8a8b5b68d123eb57a857aa93f43d233ece7929031471f24f0f74ce4509275a8b56096e29d76f3)
(br 92
(br 146
(k 6 9 0x13f1be44e7f0f1ce4c4f25faecf32ce8f9f6515cf390fe55d46738bf5d8a93045faecf39fb94508951b5514d90f938a12fd525bc0c5e9e62a52a5290b465760fae53cc5faeec349)
(k 7 17 0x51b94f343e0a43e126fa7281c7c9c905216bb152b54e65a81c447d8f596a771521f1310f2f3458283b304a1dbe125262a9c8950ca4aba6232727240d398894384c8c51a7a0bbc5adf4d2871123f39938f72df27394a6ce647190a544460c558b4f915223195d919305ca3ede731))
(k 5 12 0x294598a72cd7a3e92752b4452a2428aa491a729fa0a93a5ae92aa72a84f50cab5)))))))
(br 126
(br 127
(k 5 9 0x26ea3146649ca25d3ec12aa9b9ca4fa9c25d42898e16994ebf4e43a4a3b19277193b899a6bb)
(br 113
(k 6 11 0x2cd0f29c9f246f724e49e1f6324653ac68b0fb4664ea30e13f8ce5197154a2a93c6c539195b93e87c0c849862127f27c59c3d2e43d06bb)
(br 155
(k 7 14 0x1829f1670f236ef13e8091b728f787923454d54649f43d294dcc4a996e87a064f5797c8a318a9f3bd0f52c9d172c6878a532c958d897328cb4eb848d939325f2405d287c4c17d235b9de4f8d54a57ef5)
(br 106
(k 6 15 0x13d22644ce5584f793c1496c2434e3643e4e9e93689cc4f5405194544044197659a948aa6e62e72628a8b330ca7cc5093de1e4647bc9d09648df39d767aca453d924b5768da7640d9672a028c91317)
(br 141
(k 7 13 0x17e5d98aa72646494f8789f324bb2630f7c8bb748e973b0c91992828c57398b878a73bc9d698631972393a9477996808749964adc4a8d4e462caf993a7a3a62e43cbb94c2492c4c4f8bd5f8b34a8d30fa69afd4216ebf6593ae1)
(br 148
(k 6 11 0xb3274268df4ea8429ccb6fb14918a7c8e62848a17095340c57939099dc3c7489161a4e708c30cec57ace4528e192a2a28d27294ef4253b628c32fdeac924e538e939cfe2ce1e315be4257ebb)
(br 78
(k 7 14 0x1011f289a172550c5f85eb7cabafd4fa994529f53818bf5fc9fb3c8c48d3939491a9281cf6c2147633e4e54e549859497b832f030b32579a9c9c9193f9c99249e927ccb47ca1270a7693c3c384a5cc4aac2487895698ce51d9cadbe47a9013950f98c0e4648ca321f0393dbc9e9133d4e59296f3a4f55165b17)
(k 6 16 0x3d6deadaa23d4b7d54aac268b2324f0b4153d24f0f246a8a029ec4c2944fab75337e47194549193f738e7207133d50b49ea7252b64e4e592a0b17246849277296db8a032d))))))))
(br 150
(br 94
(k 7 16 0x2cc84bbc68bacfb1d27d9ee4152737ca917315948952e4a96a8efb79218dc3c7592516eb982a222e5d339186355d62a462a55d268aec94b24929aa29452c8491495155cb94519524ec47d46e71a6ef27ee93dd722fcc98dc047b9273bd466197620d6ee3)
(br 114
(k 7 11 0xbf3d4a524e24ecb52c6c5b5016289713e51b14835d8c56089334d7eff0f213454974694a85113ee93e84db4cb716ecb3054ab916623e59c1521494f75c8eb24ef9173055091b45d11485d2d514f48d722ecf746e762964e49dfee3)
(br 122
(k 7 13 0x47cff294b918a2dd3a5297244dfe8ac052916a2b8c53a5fe25572bb21644e0a172a5254c312eb518a4a972bb9490516f2916ef95bd3a52d437fce4a293a4a93e4d9fe4a58a2d59616ad13156625576f314a47d3e659ee32de64eb545a851d0ceb5ad133ccae32c9b284bf7f8612444faec59bcdaac9)
(br 138
(k 6 11 0x71a447d2e4408972fd1b2e53e102b99c8c965b145d8ff779a646dce38d0f7d8b375a944a8bf12ac57fa52688a55cad43bd3e658ef5c8bad5)
(br 128
(k 6 13 0xff2cc73ae48fafc3ba220d35497f1128451c7dfe1027bc15715ca36c51114f55225d6e5189537d72a4a747199644c3bbfc9d28d1b2e44bce45cc958aa528af9)
(br 116
(k 6 12 0xbb27c9face25499879054f8a979b142e45ca7f05879e69d24e52454c85675d91121321878c579b54c698d5d9e68785ca368bd8c9fc3cf3828b95265246c4abfc9d4c9456aad449d175cb2b39)
(br 132
(k 5 8 0x18d1933128549176b912e38c4eb2521888954cb14b294a56c52dc47d9ee954858aa490f2ed72d5)
(br 124
(k 5 10 0xc313b8d93671c9430d6aacd2494cf43e9373117eff097598b35499643c8dd2464c9542d5)
(k 7 14 0x43cff514f31de45d3a4ce34c94e4b293f4f97d9c93b38e1e39d7645cfb79877bfc54b8d92c509f486c6255924ee1ed52ca71a4e7585cb9ce349c8dbdc50bad3e27638d3b5ca9292986e766c6abad7629f1b44d3f3acb6ced278791f2b68991368cfd251ff49485e6102b946cad8b8b14b52745d25572acd845ca3671c967305)))))))))
(br 122
(br 78
(k 6 12 0x48d0518b2119d5a9aa61a0cb72449e8a73449732d6a3e56e38572f323e8994b91a0b0116e5f58a5c97ee518a5c8c57297e10b21424d5aa92580db43fc2cbe470ade4280a163ee4a3ee3f39)
(br 182
(k 5 9 0x2a245de6aa90b9cca53b41440a6e6a9727ba8b252122ecf390a533d)
(br 190
(k 7 11 0xf3192849150f5452d4f794a04105298a9f280a62ff1e680a1240ae4394d3544f79b92742450c865225472a146920493ca57214a8f9cb154a45d97f217f921214f76acf450a8a7b9294944bc04c9408a2c95aa49d317f9231a67baa3372124ee4e7bca49090a7bb54938bb90bfe7a7d)
(br 62
(k 7 11 0xa1176c3514f71e6338a52dc79ca480d152e2dcd3132cb30d461cab5146a145a044590917727324f7949ca3de6e6512a30cbb2dcbf8fa6e1564a3ae2e40469c85273de7ad516a52c69aee42485439391fa6a7eff)
(br 54
(k 7 12 0x5b8a75a8b5628a71e72920da244a046490349cf7949ca650f724e4d913031863d16a69408f732cdc939a62d4a75d8bb27d7eff0bb242e54e5015297e10a28a6c80a949f708d2b916e425052fe3e4262e2664ad5)
(k 7 13 0x215453dc64a6ea29865b9ca08250cfcd11e56a49d8a1f2f3244c994a0491a524a501528a3408f74e60ab91678aa2e7ca0a49e3e80a62ff09a25469a9481415722deb4b9490b4cb7d4491bde6e193091023ce13273dc5dc865240442c9cf7485aa50d1f4dcd31be5d9a7211e62d5ca3eda6a1c9dff3d))))))
(br 138
(br 158
(k 7 16 0x9db9cef41439e764ee2e61a263ce863963e44e423964e30d1350d1980b548289f799be49d5377ae4738e78189f47d76878e593b8cab9671e677a93631e6e5296d338e4e49d53a1a268b94b55ce322d5b54d13908b92fca5aee3eff0e13bd175f96f3be9647cef738ff69c6c759c28b9c64fa1e888a5739f649dde49d575a5ff37)
(br 94
(k 7 17 0x13b1aa2fe4a24a3ca051b21ed5628b52723c96a8168bac40a366ac0c8f9136aa370114e20d46df1024a61e225228d8eb8091b236eb9cbbc62931b28eb9cb945f8ef8db8481a3e8790f77b8c42d05729be404914e5deb91922fdbe6a972878b9729c6fb)
(k 7 18 0x1c6a91925b8e35da943ac7597502708818d93f0be7794f2745d1b47d214dc75cedfe25c70a2d1b71b148ca12a48990aee1629a244ad429602aaa4a2447fb858ae507fa949162a3284a02d50e5b09a280929294ef386323ce4a2952ab91254f9a680a1e34452a0ab52648cb54c57591b202ff21eb9708ff2e4e14a45989f5cb55e67d862976674248b46dc67d)))
(br 130
(br 158
(k 7 16 0x11f11f5f8e573a2e2aebf27e6e69c6c394a337cbb8fa2e75d2c46c75d9d3792a7646c9de0513277699485db0cf352d3b8fc3c58c3dec672a859357f1a2871f46d37a8b0234ed22e577a58f389913878ff24afb3ad6b24b3b50ece47d4b50ca8c4df327)
(br 94
(k 7 14 0x1273ac1bdce6996a4dd2e6f8e937d073916647d869da266f85b94ac5525d62ddd2939c70f2762cd1f7b8bf6f9c64e64e49df6355d6912368792e515ce0f2c5525451aae975aec938b6c853931b2724572e50b72fcd35b63654ce33de4a3de3f01)
(br 182
(k 7 14 0x14b3dcf918a5cc84d51d63dd726a8bb71c9487a3672a8b370e3928e94859b38c90bad761ceb938cd5878eb485e64a47fc85451aaeb1531baa8b923687a4329b8854c9602354ff485ca3cc79bac72bdc42c6c89981b18a9a8963b7c3e6e7d)
(br 62
(k 6 11 0x27f252ff2710b46d1993a43710d31ff215c936485d6f31433ce4e92925759c68daec384f338e4a7cae22e69274c3c3ace1c093fbad549ba4ab4aeb01)
(br 54
(k 6 9 0x3393e489e6c52aa952eb01182e924e204ff16a9d38d4a6186aa555b103191fed148862b8c80a75c34d)
(k 7 15 0x2d4a118a2d543315ee43dc2315f614a4d276957291f74ae42d50b18afb3a4e55c8aa48a045c99649cd35d8955f8b946d213858aff28a2e58a7f91b529cae3152254f92ab4d9ca9212a898f7a99f2b3b147bae4514b9a6ba64e4e62e28d4b43cdf21e3ceab278f8b92945c8590d2b928428a24a5548b94a913295f24e62f8d5664a2b24e58b552e49c9e675ab32517349908b9142952a4f9486529d))))))
(br 114
(br 94
(k 7 12 0x4245fa7292c6442602d3232849ef270eb4c64a65e463ee32496424650184b9c628a329c932fc539b57229d4a75c5c5192e5f87b97eb91949d91b8426c69ae6428c8eb80c2c4e8bf2cdd64889d3161311)
(br 166
(k 7 12 0x4eb8491296ff4e4709fe858a58b870afe3e2e452cc6462852347e730114a2ecd52fc9d2d52a294b51929d508d3355173cd235cc2438545164821e47ba9481292d55c8f91f29d50c8493a463147fa9436b56429ca0235662e913a928b71b602121a28dab6a62ff2458b11)
(br 158
(k 7 12 0x40c91a94c9236eb1aa9194b2724ee10ba285d6b68eb5285d1035113f191fea55c8c1265c3210f36a93246dc32524af914a64aa67191b6a98d48df274cc43fe3e8c9e64662e45e3652e762429929503132e11c6f9938a53e452d84e998c2434e368c8b9384f7918e13ae4b01)
(k 7 13 0x24e62973212c210b234fc74c847492b27aac245f9276292a80c4432c5d8899270cc484a0290be49d84b8fa508d35590a729892727f31256227cd94405d65cc948891198a424866e446725f48fc45090fa7c98b2122e88c668a0b44c9aaeb2e4153864b6d))))
(br 146
(br 112
(k 5 9 0x52cf931452a7ea29f271d3493cf4a5adb012728794b4e602bd)
(k 7 12 0x8327ab53145a8eb23eb541d547b9de939d70f20675b246aaec5c85498b4d2749b3ad135a9c6f30a2a069a294f33dd3a295722069d6a8b99e8d34650f2a685bacd546c87b8c9cbbcf75ec045a8e3548d5a583393e808a937daa5ab0c5b96aa51865b97f134e8b1931648c5808f741976314c92ed6ac34ee9a274f73ccb1a967b91390b567af9))
(br 162
(k 6 10 0xc240c249dc4479be48fc04888c54f8f9488b57991f80a7445e629b9018c90994a4e7c893ba6434d232445762e522bd)
(br 158
(br 128
(k 3 4 0x11b2af3152cf7)
(k 7 15 0x10f17649cff52c84f31fe9389bbfd2743c75bce428bb54bd0b93ae4210a5ec85671730f3cd8b292373123e618e9176ff44e42759217b90f81c4443ddeb19f65d8691c69f242bb7f8e32a6a5c7d3144e220d2ef3a62e4651145de70924e1e65d264bd848e327cc190b848996993a428891252e6219255e2670c845b61e79ca46acc42949f2ece190a632721e29d3a2edfe71c248790952bdd8af9))
(k 6 11 0x48493a42ff45c5e9271a74f90ca5310b92fc21aedfe4c49d799867b8951e6b994c2412a27d3a3ec6d0f9883e92b3184a42f911b2371798a1f01)))))))))))
(br 80
(br 118
(br 93
(k 7 14 0x2bf2514b1d4250514a2e902295454945bbd69e1fc7aadc812a56a12b6fa1e57186e72fe47290e93bca739c9f414b7528ef27c5393cb7849a227ca72dd0f6180fbbc87c4c95415231b1463057e538c14f83fa4cbf37ca727c9127893245d629c49afc548fe60a7e0a2943da9d06b9)
(br 95
(k 7 12 0x61962df25c84bac6a8d52592718654ad4cb9489740c4bc9ceb9d86570c745ba3e178570ae973d86326cb33f8431fd1626cb9385270f0474c7031fd0f4da4e24cafc0d722e4817585bae5c2e5116758eb829c29f)
(br 104
(k 6 10 0xa91eab710ac12cc7591d43c9f528854889f4ac6c30ca5489298e9372cc8b8792d215e66512e2947d28d66811624a4e7619229d)
(br 96
(k 6 13 0x42c7ca5ce71124b90a3f9062752220c7f5c8a32d4857787d74adc6a8a39387f73a062752e6fa4c738ef5b92965a9430cb92160a9f)
(br 97
(k 7 12 0x971be8b0a90da4aae4de32dbe3f6aa910b36f8b3425d637e372b25a3d67e26e49d134bd3d1f12e18ed6b716ae7948f740c4bcfd1f70c7424d2e37c8b5c9197dc3c8d85d215161dd2e2e5c232cb9829029f)
(k 7 15 0x2a454a448c88b79a7c9b10f394fe54acc7a86b598b32e4fe7b8b9296f74190f3a60618cb340cf54badc5287f4751f54e96b78a71729badcef9384996e539227f8d8d54f8b727e063bc9f458d51ee81a26b7204a72cd2e1062965aaccac82a7c5ca45becb17249922a3))))))
(br 150
(br 111
(k 7 13 0x7ea6505102c91163f4d13d65232d017f8cb8d87732cfb63a94528f51eaa563927176f57f8a58da54345f24a4ff7a8f574ad491ae27e93112ef5958a587992d517e20c419926f0f2bf31d860c332483378c935a0428901409626d162654da745849c8baf54054a7489d589aab9)
(br 84
(k 6 11 0x2dce52d47e8f33f545628b97296a8116a4a9225d20a27d86394c727d364747ec148348b546a8912d43eb966227cf392a02f91227e8fa1f5cac9)
(br 156
(k 6 12 0x3dc5998b0123675c94d116a56d6e899de2958e47c69c4dfef52522060a58ae492836b1d6f7ad64409712e2a531585172e57a9a245dd31d1f23d54a648809eaa53458a91041b0dea2dd222c5729d)
(br 93
(br 99
(k 5 9 0x20a292e93d5fa85a544c8b77a972e51ea4ca9452932c5)
(k 7 13 0x31452a551345c7a9e67495c6494a4cbbc3e90b899de1f5061f532b70fa75922bf1e67c9d2848ef1caeb424c33a68a8123a295f289986749cb1b1a6418b989995a265f1d2830f64c9ad2e1f47ac4d7e4144b9def330d3eff0a529afd1f4f6748fd60946424c34bd1f1fa915b8fd314b57783dd3d3b3fcc30fee914d3ee30b1748a59289f2e8e560946b9))
(br 147
(br 81
(k 4 6 0x21292a92f316a62a931d18ac9)
(br 117
(k 5 7 0x20c205725c627053bc40c9457d6e4757e2e53ef5)
(br 105
(k 5 7 0x2e424506354b53dadc7a909a4a26970eeef0f648932bf)
(br 141
(k 5 12 0x24c773fc14c529223eacd4348cfe9f30c489c6495f2b7122bf1fa749f2c7)
(k 7 14 0x59a2665a5c65dbc4bb8cff109488c13e8576189f5c8917190c4b97eef07fa28b36a91d5c87f7fd2c5a9ea629295e4a1dbe3a1bcb7dc477e3c94d26465964a32ca4c8cc38585fa447d30c3eae4862127f4bcff3bdc7630862e7160fade0ae799276f4aec658dc70f1222fdea3a57238d86262cb2c325086b912ac31727aa0ec61e6932dccb30c565951d47d0ba5b1c5147ab54b9a58f323b29c99ab71adef7)))))
(br 75
(k 7 14 0x2b8bf9493a638992526aadc4aac4b52fbd42f8c960962ff1f2394a32cd021bcb56a8d3588c564a6c718834f9a64a4d538cd35b8b73ecd1588d1296cb5aa942961e69a7f130837aa8a719ee48ce33e59244d233e60258d234f963958e33ed2b4be1ec329607cb54ee521753a47477e2daa3bc7f7fbac648c7114d11fa69b0d4a29452b1c52b8c41b556e4a48bb557e2556691)
(k 7 15 0x32cfe378ee518d3419364cadc4d9465bbbcff1a64160230e1e64afc32d6627a3629474ae47e98aa324a9b22d8e3542053645d22e5117a789b9f8f78f9971d117af9ee8fcac639aa51a0cf35b89d8bef72d44d87f4192648cdec703e2e5feeb2468b4f8772dc8b28c75a7dde3fc4fb1d3f2cc2cb4c7fbad7e3bc59bdc9b0c532d3e3ba2c6abac77b4c80a8c489461fe364cadc459aa4c99275afcc34b)))))))
(br 142
(br 112
(k 7 12 0x82d24519167baa4809b45b8852e4da1722fcb21693e58a16e2f52361ecb95f9921158e1b51b1266524596518b746c31ae50ae51522a60a31c42d24a6cf4c9728b77aa745b8b73ad863ace55fad4a290a9c879186459265d1570a228b709b254e5cac5)
(br 100
(k 6 11 0xd518a32e06e5292fd2361f5fa84bbc728ef20c6aacd0a2cd823154640d97170b332dca544f77e8a926d8a52460b8c6531d4b3b27a629024e9251ef497eca45d8fd1ef8524a2fe2ee5428813d9aaf5)
(br 82
(br 139
(k 6 13 0x7291b749c625dcf4f242c288312e5b90285424c7bf8f53a5724c5cb3f0fe4b98e9b9a6ff1ca39dd629da634e0663c7c4b8bb8d9a6ef)
(br 148
(k 6 10 0x3ac8cbdc698d33fd21428f734d6e5c5aaf51eaa4bf47bc2430cc14b897176855396e25d3629e3ee9)
(br 130
(k 6 12 0x344cb25d131fcb714e59976659946598a811021345d428b24dae49fa365db8c93a1e7bc7c9b86d7a9cac7)
(br 157
(k 6 11 0x1fc9319660b8c36ae4d516e59e4e7786d2d47db89091733f1fb2752e9222c9709cc668974329aa32d823d58e68a449fa1e77c4cb88fd409a2c5)
(k 7 14 0x31c974dc31d0a748c71fc6118e893f4639f5251b47e771d6176699963b8fdfe22c977186d5c8f56397472a442a89ac51ea394c73de1e2e45cc9cbb25dde24e893dc4d909539ee56d2e63a1f8f9f8d33dce31eac78f94d18ed314f3732dfe2ec7b9fc8fa1ec7137878fe77a5f0663)))))
(br 88
(k 7 11 0xb926ceb2e2fd206939faa889f246ef1e727546422fcb248c9d68bd44ea4e819ee0d642b515510b21525195ac249b8bb0f23d27a2143a6d0864d27ad512742a16650ee328b2368f29d5c8b50c6bf2edd60fe5348614afcf334d36e5)
(br 106
(br 84
(k 5 11 0x2e4c51d65c9225d1e69d1e62e53ee906516e855c8aa7f8b94d89f149224eb9448986fd)
(br 114
(k 6 12 0x1f431a7682afc7710ac112e3bad4b316a1f4b33f89f1dd161bc919ec21a050ab913e6556aff1665396a7bbac2e43dd6e4f9825fcf44bcc4fa32cca2fd3a91)
(k 7 13 0x2048cdd4c6902216aa5c98a8cdc450d27aa973210eba1a334909f24ec344c9b5b8c35984ba7d0f5f8429fc792968b5cba49fa4e3dd024fd273024dd163fa06e22a33f3bc93a6e69d3c82bdcbf48c42a7cf390bd4778851734b7b8c34b93b16f858188517f03a4c04329362fc93bbc93b8cc316ef7a49ea30cc53d502fd)))
(br 64
(br 98
(k 6 13 0x5d1392ecf74296ee510b01176194a6934429e5ca82ae45ba74278b7929162fd0a9b1eec307f3cc9f4293a49c53a1461a74972ebd4215867293654976fd)
(k 7 12 0xbf3ac699de759723ce3230d19a494d166eb176b982ad45b87b2f8bf5c8976181e916d322e4fb0c4fafd0a2fc37a6c29b0d3a48492c9c975d453a4b033ebd4698d14e9522cc8b9524fb0d0a5dbf42184314e6d1f57208642ad63cae58e5a82f93e3fae4ff3ad761ee5aae4219f4fd6595b1eb2312e1bd0a9f2d4cb5f8b90bebb1f4b5274eee5))
(k 7 12 0x2d45a9eaff2747b8f738d3a20d6a7a88922d8a6f1ee1eaff2e4e35a8a4c2c3685d90c9d510baa94e9fa1745c9e491628eb245ca931217aa8a8d9c612e51b0cb92453a2756a25d8ab718649d1b3acfd395fe0fe8596ef53958e2d5c62d5721758a9f)))))))
(br 158
(br 130
(br 168
(k 5 10 0x30ceb14fb8a771b44cfd09f395fe5350230c913d5ab2711387c948796b939faa1d9d17)
(k 7 13 0x11b47cff0a52e53e7b997271729d24a52c4facaaac647bb863658c9dcacb7d9c8f9716fd2d579399758c7593772c9e1f812565bc95b151938636237632bea791b232e12950fb1b03713e64e53c7fa36605ab2721e8fcacf923753a589ba535349eaf8d1aa46c5da04e35294b4d9252e28dacf2761848c6d177fa2627471b0c6fafdc2fd))
(br 122
(k 7 13 0x1174c472c7ceb3dc7b9173de4a958f78f8d5989ff4b0b49a67bb032991a267289d3564b2722e254d53955392d44254f32cf2710763948b14e8b15cc24b8a2e798bb2fcd37f89944ea620cbb9486d5c89f554f36a894cad171aaf33953b21)
(br 90
(k 5 9 0x42499484811722043ba949984a628cb943e9ca898558c90f94a62d51cb25)
(br 98
(k 6 10 0xd525237e4aa514a296529121e2554a4ccc4538ff22efd529ee798954cc247e89d3249b84893176c10da8b25d4aacbe41b592289024c972e5119a689716ef322cba4ca4ae1)
(br 126
(k 7 16 0xa8a4e0ab29c0b0c2abfc12e45b0daa2a8957f9cb3112720230cab650850a5552a72c247fa2652e624a6129b1ca30c91a1e37cab31187016a8e53559291165274ff195ca49c619752ae120225c7f2ec2c8852a40692084d57c86108485405ca22cd31067393e6faec539d28082f5dadc5b93ec12aa944250a49cff6a9c25248b2ed4a89084a036542919728c34aa8c8991b2772952937395c325)
(k 7 15 0x2e4f30869f21e3ce4e15465a9642f9225594c445953192461fd19878e38d91b7bc0481a1e176ff19487a2ee322f1b08e3b94a1e8fa65ae464a747fb86123ac5c9c24c94a7bc8d574247b95295c6c8d97e2957717808eb14e20d3665c24798f3a689b0fe7d34cc10fa8b6aae42a9f2a5908c116622d724db54a538632e51723adca49df25f5c24054b25))))))
(br 126
(br 130
(k 7 12 0x1bc5da0c8b10a46e569492b6a93b451fe3fe4e8994549eaa729f4619c64e89da4945274ba24f55253496aa44958ff94a6c629d23e8951cb1945e8a3171a46eeaa51861274f9065da4d17528fb252361ca31d3b27aaa2e31c4fc6e4ae1)
(br 106
(k 6 11 0x9731c6fc4c97bfcc31ff272aa27e95a277512355af869a32396376f4069a25c954ca773123648d173d5224ad068c9756488cdd58d5961f29)
(br 170
(k 7 14 0x21571584e51f4f50fa7ab1c572323e9caff162e31929d0c31f268e55711b4e52553256e764c5ea2473905b3105b2570df434e463861e13a2c6376f4066220323848b18cd347a922708f92bf2b24727386120fb813864a3163365)
(br 146
(k 7 15 0x948990b68a3685d3ea62253454c58ac30da2047d324ba13295bebd48d9012fc3957e548ba64df50a30c638ca5d4a8fa4a4369772ae11624082d05ac5bea6c948775da4e2ec4fc6c651eac710717296639f49bc052a1771708b61a77011f5024a692264e113e7d205f2a5059be449a4e63a53492054a13ef94297e4de0214a932fd8b651622e8e57c9929d)
(br 178
(k 7 13 0x1796697a9a4e89972d249db14f50b89b464a05ea43dd27c885d3cff14b3b23687c9c9da4ca491a3671c0494a2687872c8d13a1923b78e580ce46292f4dc429544ee9289528cca9545948b8a95095156319)
(br 186
(k 7 13 0x70c053b276e93d5492032f10137c9b1869d28ae39181aa54e5314a58da273121289909979fe9d8bca9ac1a953b98c6458919176b3528386628ca569a6493f6f8914e8a94668a30dd258465cc4649758a1be77c8deb29)
(br 190
(k 6 12 0x1d2809caa50b89b42e98e952054ac0b1430e52bcbd4989342042aa548542cdf04a8ba32a5132f55d99b464a94f919729394660345)
(br 198
(k 4 8 0x48b947d4e4850a598992c54a519)
(br 206
(k 4 6 0x2649d2447d302b09f2bca02a5)
(br 202
(k 6 13 0x911192747d26d62628814053244d617c82ea548570d14a69c23ea32e52326b5024a6e2729297c82a931c0929b0a7f4d5c491b7c40acc98c2d2aa5063a54e5859a2409098b84aca646f5)
(k 7 15 0x131103232c3172030907d0ba1550b5da723d53e9527562404536629c9d280a544ab453214d989229c97180a5498aa42d1229d7089d7cd147a884b0d3227d39425f230d924e5314d922c51ea48e1238471ac662e517198a3227e952c2815c5eaa48c7728b8971b7cc4e9313090f998ca51727272af3194068a514f93d4e5525795c74aa5)))))))))))
(br 190
(k 7 13 0xf92d4a28853ad4532652808ff988f984bd458a4a1c25cbd45cc95e640ce1426029c92564a742a82d404639277cae26888b495027fd35ea404c930a92af2aa9ea3ae623ce32466034d6a9f449458c246a9f453612e1212b94eb94708aaac270a4a496f24ad3565465ca1c325324a54a5194258a6d)
(br 166
(br 114
(k 6 13 0x6f2c44996e3fd0242a6c428b228ae482a447087b808c91fea526440d6e4c95420d458938612172e12047aa64b1928a59c83ba94b9315259083fd7665a94913860a6d)
(br 106
(k 6 11 0x514a4a4481c0475ba43f9c6b09f692898b0d3b2629b3fdf28c9711234fa1e79c8487ca4a2c15d20aa92c9d037a91b21f4b25c8cc0e027d)
(br 122
(k 7 13 0x48c9f8c7a8ac617e851a65c9b55f5165258c3694a93192bf928ff516632724a1b51f45c2bc96523843699194a72850daa563c0c699718296217f29325014148fb144fa9502eb186104c394881a28a55c86d63c24a8945939254a454656bca8a69c9d8e3245196ec7849d631c2de1269a5c31a8c84a2d0242dfe7d)
(k 7 16 0x49c3149d31d864acf370be4a5102549f30118a3ec7498a658c55dbfd1b31c87b8d4a16a5f892ff12a52b1ce3708c517e5d14ac71342eb8d2221451ad440b148d97e955c8b94043fe364664e95a2831e4e4add69f302bb3cca4c3d215544092b010ba913e8911225d3ace11c2f912e3e48537b0c29d86629225c9ec75a1e79922b72053b05))))
(k 6 10 0x90885809f23adaae50b718a64b0df2758f9729625cc941957255522708c51d6719c35523f016184ae0262b0c91186b93d87f0ba6d2a470b9480be4aac856e30c9396e2a4a2b93564b05))))))))
(br 74
(br 118
(br 90
(k 6 11 0x9d0c2b93d42fa04958bf4da365d87f17e935ccec1d261105724e8bf40c145d8f74987f40ca45cbcc74a162fd294d9debd25227d8627d721944fae57ee1)
(br 115
(k 6 11 0x21e172915194ebd27c2f8b36aa521fd3b27d055caec72976162bb5c93ebf172d1048b7d0fb1a068d90f459462e576c321f13)
(br 95
(k 7 13 0x58ca912e2c7092c661cb5be31ce12a454ae64e424e1a5cac8b40c4bc4b906c74dcd5589274e8b15489b44cc359c3c588d55c8b9708e159952e51364b98631e0a49dc29f0c70b23e8f6b90b2f55894e548b94153ebb)
(br 75
(k 6 12 0x1fa8aaf44090f22d7b371d2779ea44cc338567292a44d8b361a744fa1ed51527ab1c2f5d22456677aec20d8630d464f8f55db444f8c35998ecb)
(k 7 15 0x4f8a33e8a38f9d2b91a2a92cc6588b0de61a8ca92c58e5986f2f448b0d4e1a270ae4b32c53efb1aa43ccb26c5cb0cbb0c6d56f8548df2c4bb8c96782ae41fcdf5ca6c5e962fb176f532d8e204d57789fae50528cd1294b330d3e8318e31c87b7cef18e818e16fa7d7227d0337c82b0d4627c4fb7d3a27da24ad4e122a3344ef29d7a0ff0f4142e60a9f29d7679)))))
(br 150
(br 79
(br 121
(k 4 10 0xa298e6ac9c5dbfc6917c7abbc5ab149b)
(k 7 15 0x2049eac2749273e686b68f5a892595a7e7f1aac51ea6abbc9c9be50e2a9b1f6a58e9404f5496462e515396228d9273d4c38585337c7d0fab539cfb2fc97176295267914ae31aa719ee839d8fc6294f1f7271666ab1493c2d7249c8325cc5528fd2945a9dc2a9aa7920d8650c5c9224fdc652b1474c9cfd7f849e867dc7d630c363c2dea31c5ab7d370517684936216a32edfe30e362c58e30daa99))
(br 95
(k 7 14 0xb327459a4424562ff2568097a9b1ea37d363053ab92a42a60222d0648b0c409aa4c8b1354e5405ea22d863d4914e89d5c85ea5cc72e536186fd395532311b0f69130d6637d623e53b651f27f86915c811ea7d37cb95d89d8787b72ad4728b53fc72ae458a44c3b38f9152ef3f50b988e57da3ecb)
(br 89
(k 7 14 0x1f420e4ec926c8993697b4c5cc3c849053ee4e52d36f703fae45ca0e1e2e56a7d8672bb7c699015c8b93e8f520ac3405be6f1729da262e50943cdf44cc337b9c648df0c27f262519aa6f1a46b19c6d192794d87e98a4da04bd3e833863778cb3f90987a0458994e34886320d8697)
(br 119
(k 6 13 0x3fc202409ec7ea2ac126464b7d4a34d7214a4c9fd52bb17a3d4e95ca6c5489b5a90f5cb2c9c8a1a2eff46cb9b18a52d49b202b9a68ff858b57a9bea3)
(br 115
(k 6 9 0x314848ff2d58a1c6ff2a5d2294b542c41b7d72bb1fe5ca6cb18b96f89d37c632f46fa2cde38c9d324df4bb0c5c90b30e025a82e4ff6337d0b5d8ff649caa3)
(br 111
(k 5 8 0x971722e5fe830836389b61cac7a972bb18a7d9f30f1527a9a25d97301196c9)
(k 7 15 0x2e4a5a6c3d67232552a334c69939588b95494a2a48a952d31aa6097a834d8939bc8317ad322a79ca4fd0f6a9295461bc5cb4c799eb1545862a8c9b43cf2264a50f30f5d90164b1c608fd5d9864e90f18658becafd0e9230e0230ca31523d93a5a881608ce51b8ce5628a6ac43eaa45ea8c9d748c72d4d32edea205131f2a53d461a75a22a487b0cc120440a8c71a959697)))))))
(br 126
(br 112
(k 7 12 0x80b0cc1262bd17a4e52e38cfe32d3e6fbecb1898ac49f2a58e0ceb327c8b8d92b94854b1c8b25dfebf063ac57e7d966d319631d524f8cb5897a0c798ac49f5fc3caa91b13e9d3fce39e8a717ec738e4b05)
(br 130
(k 7 13 0x10237cf238d2e4189732cc531e4e37e26a525634c95a062694a6c3a4df5d97eff13e5f8e938e9a3161627dbec31c61bec538d4e38d522956638d76314d538d7a1ecbd5fa44155863ecbf48863b144fba54ac109f489864adfed1)
(br 94
(k 7 13 0x3ec5d966e743cbf1665db7c5db8c1dc7f738814b881698ef38ce92ce1e4a65629c9746cc780a945f83facc77a8d022fe36314763bdaa2cd3a71a4448d092131944d15808b338c89488e730e1e25d4b95a6c6f93f2752e69ce49490f4a6124ae4ef7)
(br 76
(k 6 12 0xb128cc130c772cc6f8ee4d9863fd8e4f96683166a68d54d9fe7a9bc31d4e8793e3158234cc3599e46396643d76650b346cc7918bb31d3e3fd12bf)
(br 124
(k 5 8 0x13d26261b4cbf27632cc32ee1e30cbb12eb3698c37385d48d7e63)
(br 82
(k 7 13 0x2443d9a6719169fa5c619e461a0cff0334b89727d0632cf33b1de5c462ce46183b5d9963f4b8c52ed4e256971e58f290c328d2e29c5dbbcc7395a66f8a730dce25c7f31df7171be37d064e46fb0c6fac48caecc14b8bb176a7226973fda663)
(br 106
(k 6 12 0x1129130ccb1f4f715248d3648e127a8a97fd3454dc4a18b32c6467f93e26dce328f249cec73a5624471b0d19878e75dca4538915898717)
(k 7 18 0x30c84b0448a729d22a464bf4ae5e32a87cc5614f5154945fbd449c5dbfd15989d2928bf3ec917a974495863a5fe7adf4488374d1d27a8f4489771994831e52fb176609369739d4d9d8df1a261a5c2e8fe8313ad3232bf39cc60fb2332c3eaec7fce434b942e8cb7aa442ea72928ff5dc646183d7ad362eb1))))))))
(br 138
(br 158
(k 7 20 0x41489a4e70cdcab8b3b14cb2fcb1bbcc350c5fb4d851eb4993a268b9271e6bb34e3e9b8d397bfc2f60655d1f5da1e4b93b50cfb93b8c518bf40cd3729be385de3bdc61f4c3325cf1b0409346d20ca54f8b11b57e295be3cd7ab9)
(br 94
(k 6 15 0x21e2445d9bf134250224636ef40d0117ee10f25f9be51ae42ccc93f9864054ee3226c70df488df38d9287bec5392e29cb163972f3)
(k 7 15 0x709769cbd453bccef08230c97b25112e85f7087f2a4bfb38a52d48caecbf9d8c32d516ff17e14aff728926f8b577c6c61937538619ec9f4b8b3378bb418c95ab8c588a3192b17aa0a1ec61a5cd35285d548a914a5d62b1c325223d58662a041e53e428fb34d4a58a22b90b918f015c44bb8dfe3451943cb9405de8184fad45cc14b1798c57d8b52ec91405ea7d)))
(br 94
(k 7 13 0xbb1de7bc94779ef3d1764ed138793b24b394ad0f7b9277d837c9cb979c14928c727aef39d3b2fd7225d5939d8643e6289c0424ec343c9394e5152ea524eb926e0aa6ba43bc52c3cc91ef391ef0192b8464a365c8b31e68b1253b4643e972539a65f9be7bd35ab09)
(br 158
(br 132
(k 6 14 0x38ccb10abf1c6bb17eb91222ec9389788d8c2c8d24890ac91a66d37dfe386361bc2ea5dc6384c14e8a55cb14204bb4acb3d8e522c5722153af5)
(br 141
(k 5 9 0x13e3fcc344dcf0517264bdd033bc698ef5f8c36494b01)
(k 7 12 0x2e4e124af5057b08b96a91fb79314eea74b0e54e9fe8997238537354c69c2f99296906f91a3ef5316523fd572cf812969dd44528f79597679c947c9e66fc4e0a31b05494d51729bb94294d572d24ef8cc9c4c6521ceb929ec31cf130df2fdf327828a58c88c9a64eb5495c16024eca6b0e230f1ca8ca26708b950e02466622fe522ec72afc61bedea1e6f543d6a2e62303)))
(br 78
(k 7 14 0x16331a6c24e917f01107110b917e2e606913848184afa162bea6cbe9f49188a72554bf2a4b980b9481a2693894be517618a6b0cf34ee0240dca314b15cc944fa2e708939489b34c4b8f38197f2913709b6bd470869aa8b954555809d227d1349e4a0f2e127e7c8488f221215c29f24e9c901494bac33569a2450305)
(br 166
(br 62
(k 7 16 0x18716b112366489271a22174c240be487c04a51623bc5cbdd03808f72cdf2d52023ce4a5165612ba2d8519615812c7513e4709ee79c9555938e1256f738cff8d8b91f2e12ab2753e1f0525231e964b9511e72925298c2c648b540c94b4c8e4e24a98b249124abb252f324b0181bd42c6522c58ea288da9c8b34d4525cc714e7f8c94faec58afcb90fe4dbddaa2056b09)
(br 106
(k 6 10 0x262c32cc464998084730a94296029b2a426c9f2960230ae44f89b5c8c552952910c9464e984a4ab1)
(k 7 11 0x3e4628e37ca0263b8470a6c3856a3dd0294962b9202a5162324ba27c64bfcc7708ff4d85d13ee1205720c75c97664967094e54ae51c22cca73bcba5f8bf0fe9f1a6a517eb15c8b11de8097c58ae4c3408bf3245f8a3648d3529758e395294fd39405177fbd42ce88c9c5fb942fdc2458931b7f8809c24d922a91a64652ea5638b52726f25dc62943d8933786141a7cbf5c85a97eb913e9125c4fb150305)))
(k 6 12 0x46c72a5e5a9c3191cb114a4215c2a8a8a61a26528d51ab032a5f240ce588c948f92b4950b153372ce364945cacc74cde1e2a485b1c4fae4d57bc144c85f93159a32d52d68b09)))))))))
(br 92
(br 95
(br 79
(k 6 11 0xd52740fc5db54da2ec68bb4fa20c76a04759f56a2a53b4d1d25888b40c3ea4c81a0daa1d277b55115a86d2d5ea2a53b3b1270aae5354b73e88120c9b5a9274ec145a8793e912e1)
(br 78
(k 6 11 0x14e6923a4046f3450a48c6f74af4174b2a14cb418cb37d36b10939031f5ca449038098cfe4042c896692c42c9bd1621536b71ca0bd65238832e96a1072746d0f22d961cb2746d0f22ca23b58293)
(br 73
(k 6 14 0x2f485304194796a9d23ed0a354fa1a6852454e5d0bb428ed3e91c3e8fb42982e10b287b2c76a2469a56b516a2ca3edc285224915e90331dda9b)
(k 7 14 0x3d8ef8e99c6aa4a088ff8ea0c75c0440aec474e5406b6204b53f8ed85976204bd16ae516a44aec98c054e8b1cab10e50fa895e8e52e8b730c84c8c61a254e65a449187b7092208e1ed1248b7c458ff0334daa3a41a7233d9aa5ba04419aa891aa3ed12915e881102709b494843b18473848a3a4fb90a16384749c27dc853742cd23acc722cc65849140af4394cb4091d709350a23a87b0d6a9b))))
(br 125
(br 115
(k 4 6 0xe54e472d2c9f24b0317adf)
(br 111
(k 5 7 0x45452b14b1b544f8831a3155289f6acb42c5ea70a229d10653946bd)
(br 79
(k 7 13 0x8114d3cdaa9d962709b464c48d2c62c5470aa67e6a9f41f60a315c258a743f9ee63dac8ab442cd4a2ccda2cdaa24c5185f76a942ab546d93882cb62a4ee0620a7f3853a790ed12782ad658b1cc30bad13e9ea15c609fc6d2068b5283cc14e14e9631528b40daa83)
(k 7 15 0x214d521ecb102315ca29506a307d10a17522bd0fa8113c41c7c85bfd461ca87a2d4a3f867618a50c1369872d21e72a229d10f52bb49fa1e3948fc3d063dda6bd4db1c428f54e9da10abd2944d26c8b1b4309c27d1aa2ebb420a75ca24cd324f2f18eff13b1f798b1b1c7f0fa4eb4e5622a454e5369462ed3458986ed27522a7))))
(br 115
(br 79
(k 6 12 0x1d684cf477a0272cb462a74778a714cdf3f87f518d54d8be2ccde34471952d51829d41ceced1821dd4628ceb548b5316722328587f3c9f4498fe3ca16b5166a73b57705)
(br 73
(k 6 11 0x45c629372f18d051a6ff1670f136ef13a3149b2c5863196320a60bad668b877519bc6a9055289ead4ed5487d16a82bfc3ebad46275367f0fa7688e9743ea15a63954613e06a7)
(br 72
(k 6 11 0x3b4a785d5ec151d1946d20a850a72e90a60b941fd6e588fa5d83fc74ed2c54ed50de5b96d53b148e94b829ca9d)
(br 77
(k 6 12 0x2721bc9fce490d94a1c8cfe4e5debd16641642809057290a2f612d32965492524aed9c867405125abac4e45ea14a9699865bc3c97a1e274e9354ff0311d5394658986df)
(k 7 12 0x20292af44857a9ec1490a023ae4a2f60a2f63a3eb948ea7ab50bb2d4ee13d6e414fe42442c14759bebd20ab516aed5387f1aa76a9d5214b1d0a58ea7b05106ed51a241d6b33b8ae2dd466187b1bd4e38c10d667729ca3448a3339010692c4b751896771a60c662945213457a194f652a9cfe0bd1bcfea318c5eb4ca917aa730d069d)))))
(br 90
(br 97
(k 5 11 0x890dea327423a4d9e4519c27d274a9498c12a49d1f5163848b419093d5029f)
(br 111
(k 5 9 0x11d1ea1ab4d4ed4e2ed46890d5528de9b1660b2a71dced408d541a7c3689f689129d)
(br 79
(k 7 18 0x8308322e0a1fca23048336a946a855494c11443fc142d5283dc7ca70b285ace7e0ce5921e7717d7614645c748ecb5a20ce5d9752d1b58a810239fcef061102bb82881a69dcba3d5da538be3689a17d161db1942c3560a7f4188322c7b45476c0d367910b829498ea1e9087f3bdaa4158a45a22232d50f6bb294a3408614191d1527bc1515689f43b90645a164158a68a069d23a4e98ae1)
(k 7 15 0xc10cb4e90a52952519a269a4c3e9bc65b545986712d468103fa246a9b4c506d628b29ea2c8e8d528d167d1e65d4087b1d28ca2ce1528d54d82cb14d12a4a51a6850b2215e672cf47285f9f8f73791b7fc744dc6f798e19585f1bdca419f5262a43f91681102bb385da4ea9c385263cc3ea2c7591d69a4d4e0de8bc74bb1c6f3385461fc3f91d429d2bb1270f1972b5291d196931bd36ef))))
(br 105
(br 119
(k 5 7 0x8908e8b25693244598da42a6c5e9ea770de24d8a205ea22a513d516a7)
(br 127
(k 4 6 0xc512245936e529ae112658952f3)
(br 83
(k 7 13 0x79b54a524305394e10a31cab34286a989d2628f31ea62a4462a2c7aa24da12280976d5294fb4d0fa49d1725289d3cde174a510272b5474ac4fe3d482b94f32ee3e665175265f3d14a3a62e5b85f1d28b0be9b1d2839f8e50f29316e9126cde20472a443ea2ca526cfe3145b9ca2dce57aa4442a6ca58fc74174224de458ff05444695b83cba54a9d)
(k 7 13 0xae14d0a9b22c930c24485720d8142a8c45c0c378e50fa1ecee9d225262f893927419bd1f4bc21491bdd7a619125f51952314619b49d206bd4d90923af53954ac70de3dd062251659882a442f87775a3a56c7d7995b7ba142e91f8ebd4895196220c41a24448e941a2d4a1ec2592214e7242a067f22c8b91f244de1be1e3f90f459dd3ab7))))
(br 130
(br 55
(k 7 18 0x3f85ea147d1fc593148b3a5462f56617a7f38c772268b4e8911e445a2427a7536b70fa933fc3e8598b3518fabd38449b450a6a8bd10ab310a7d449363552228c91628bd17a62a725138521244e34ea9c1ca80a8cfa28d0a5b90224ca590a7d3a4c14e8a7315222443b9c6385069db38c545b1c2e830a049a769ca152892453a204b8881548e91ef2593a2a49dab3f3e8659aa7d274613c8911fda29f)
(br 79
(k 6 13 0x5c4e50c13f916a525a22d7665ada524244bb712edda28cd2c2d212cc29d0290c9c8e9da1dc673ea1ebb4554a49dea7903f88b5bada7d3cb5432cc33ca7254a74c5)
(k 7 12 0x1466aa0c8094b52a6e878675183f9851624c45a15365d89b1f4a30a23fcf69d41b1c314fe3143e8fe8513d461fd161065f13d2220463916631ed521848e9e53624e7f26c7b2153ab714679966176b79fc449225dc7c8ebfc6628cff9b8e92f271bfc768bd296771f1d26a9fc3548b3fadd06a7)))
(br 135
(br 55
(k 5 9 0xb717a932cc31dca3cc458ef799e5aa9f02a8caed929c22cdca9d1ca9b1863dd36c5)
(k 7 14 0x226718c75d9868b19c299fc3facc1fdde464e13158e931aa9129a4565a4247f728a53a5da9b24e40d3613d6e166b73f87f6fa745287f13ab332c9b6f9861da26d3b251db150ae58b958e17a52a2d1f244c72cc4307e9b5ba0c419ee144f32a474a02476da79223252232d4f5aa23a792962a2a445a949296d3ea5a797289b3a51f0faf30d579a0c528fae17693b384510f2e54e98a9f))
(k 6 11 0xed0895d9471f1ca6f02f88b37af4c151adc72bdc79a4a4288fa8c9124c9fa6dcac70faff1da394fa109a230436a2d4a2a5036aa7c7590a5e9eedf))))))))
(br 122
(br 100
(br 99
(k 4 5 0x1faa50fe32ac41f9f29b1264ed3e70936bf)
(br 95
(k 6 11 0x1f475a6ca727c8125ce51033acbb1f9c2910fa2c53e2c9368514ec51492127f40daa40d029b9fe99)
(br 155
(k 5 11 0xff1963fd36b51636285f6988151a0661a9c25d4e75ac4a8bdc3dec626e06519c29f18aef)
(k 7 16 0x85216992c44d83bcfe3ba949b264d313297599222cc1fa7c81a6c97588369674b0b12cc893f9a7271fa52e2e45e3a97538f92469f20c9fa12a75db54d58b35d8610feb307d409c24cad4bb2c52e1fc2b92eb37b84c8996aaa22b9b4314b54e6c28124e355fa8ad254f2913e4b4d349d6a25c9f28d76589151e74b4e431c9c7e98689aec8ea8d4e28d96ff))))
(br 125
(k 7 14 0x13e97939ee48dbe9d0fed514b28d2e27dbe7b88b4ec82a2a396433d22b7d24e2662b4d2528b9ca95bf54ec514aa48994b94954d3ed114a799fa51b1c4e92724e37a069f206833dcf36592e49ca8a9c94bf442ba54342d8e4dac4495235398e294c50ee9728c994f93927c1fed33dd2e3b93ea54189713d66588c727ed395b0c1992612981d8c93588d359858c0c972cd3e275cabf)
(br 88
(br 90
(k 6 13 0x3bca693a85a7c971164badc8e9ca22d3e7f89f106814b86b20d3a4cafc7088b8e93e7289f2144d68a9c949ca7f9324fa6c2049b1ef3724a9d3fe3a49e5679b2c2fce129a9b8ea56c30fe3bdfebb)
(k 7 14 0x2dc61accd5065618b29b29cc7102aa8654893231c6a9029e899969fa9113e546067587ea44499fe4f1d1aa31d1675d542e8f64ed3e918ce3fd32bb3e92312e49c744ca463eaec3ca42689029f0ca7ea450a48c4d9064ed9691a2f1d2aa32d55a485d40a442de764c9069f4e9370bac73f4ff2468ba75cabf))
(br 95
(k 7 14 0x4747088b4a42cbfe3a5d9ca9310a4a63a72adc9f12e2163a728853ad034fa045a8b5354ff4f87d242d52e24fbfd761b432bf52d4f6029907ca9d2d6a84f9c2a711675add8a2464fb15669124e91926658815a861a46658b24956a810b293242b78e893a9c6a9671d24c1fe0693add2249c93bacc714f034f8972150320723262cb24c9190ab72069f80881a6f3b3e5ca9d)
(br 90
(br 127
(k 6 12 0x9f10a4b4539e49d4991226d3237d02c50be49d3e07d76d109b8ea5626d3e5d906c3132d30a31269b6f94e79916cb)
(br 78
(k 6 9 0x8926434adc499361e49a384511e54e37c673cd1d89b146f84d1be97628b74da06c31ca798498515b9326926cfe3149b6fb2c92ac29c9f234d4ad1)
(k 7 13 0xc5294e13e4ed1c2c318a990e9184d212ee1125915843e4ca614288ea95a21d251125614c4e119632e3a79976610d2d13e8cb146c526cc33c92d1b5332914a294a1cdd298e945968b727c7bd845d3e94528c4594e4cadc5992e2f9fc3ec2d962dc53a4c53a24b3265a637c75a7e8b25672a3a9714e3ce6ea2a7c9ea658a2dc94932c534d8681)))
(br 105
(k 7 14 0x17c9ea0c8eb1c95a728ea0220c81c7d2f4e86a90a8122c12d02459229d1393385348a945b54d7ca658a2143e92619d4ac563a9c09748912c5408d10de991ed3a2649b6a84891d68a9cd53bd4ab309ca041e90140a9c709e68906f53ba4474e9162252e106a70b31bc8b53a745f488488729226f30d4e9d20d3210629e6ea568adc4fd4a062a448953966a524c8fa65aa25dfebb)
(br 145
(k 6 12 0x297010f291113112cb9389d7b9064bd363dda281adc978b74f9bec312f37cc327d3a2967d13a6930d324a52231546b31aa15cfe3153ebb)
(br 155
(k 5 7 0x4748ec843dc4bb150b3ad4ac30c529e4e27e4c9bdd6b7)
(k 7 18 0x2dcd52ec40529629762e8da729fe6aa641ac459dc84b0d8a418c7216c34d8b768a949e8fd1fc9b1a566638c526d6e9d0d25281bd3a48b7c99296274f737a9c59a5c5392ea513a3dd4e52a7c4ea8c90bfd8a29462ca5453fda20de9d21662a5c5852e41a16a51d6a76191d12e9d216c320d8e1aa9127a25c4ba6c41408d548a74d113d948c54ea644da9440a0d6e2944b58aff51462b5453b1d7705)))))))))
(br 104
(br 127
(k 7 11 0x4ac3bc6d372ec4c8a7828799f56a46471a2ab534cc552d3417552538692ea54edb05464b11de5e51f79c456a314d30b2b532c82b044fc7cb152c745287d5aa7418a992254e3e9821c70547552265624e9a6fd)
(br 117
(k 7 16 0x992372d17b1d1ce96a36a514a2f50a295223e8a28a348af4b514e43cb55ea94a693e7d14634e722f6eb1d408a529a911f49f404175395a9ce69c76364e5753296116a4fc6e5b150c52c47d2a445912a527e3a5aba42963a2945e94b253dc51cb49f8096a9d17a4ec32d163a969251a6b54ec44528970aabf93855a18bf13e9d25cf328d52859374a63214e4fb9e36ed)
(br 82
(br 105
(k 4 9 0x973e48ea0a749f67b92d7ca047794f1b14e9d)
(k 7 15 0xc316e4ed3f1b18659c3c5ea3b03166df0772f63a9d986a315249ce38286f94e6722d032dc8e8e38297a4ea8cb227432c55622750a49c9da5a0c4598230cb7316525352d305c643c8aa8c8b40d023153a3b496c56c23dc8b0ff531969da58a72750a3b4771aca758a5c5351d45dde14659a04f723ae38292d415f274ad46f9ee20c62c3cdf32d2e2ccfe3b52d21ee32753efb))
(br 72
(k 7 12 0x5951b1868115c7e89f8e8da4291d23aa712e9f4089cbf54d20b2d4a440c05154cb144088554bb410c5b9346d1f483408672a638e4e98add324650545418c74c351af434ced1da65a286fbf51d4a58a9d)
(k 7 15 0xe717a4292d1c7212cd375aa5c76aa41e8c58a8857ea64499525890f3e4995fa7459a36858f754839d0f4c9122ba3b1b133290a2bf52d1f53281628408a331a1489415290858daa5da26432857202f759a5cbb0814dd2ea318a7b9faa75e84ca5c8b13ea92f5c608b76a027d9f259afca31a6a73dc5e899628ed42a5c495f288a3a76a7d3ac3)))))
(br 116
(br 127
(br 95
(k 5 8 0x990c64da746a89b72986b10676293a419caa912e75a5a3ae56aa89b2a5cab50fa1f4a6a7d26bb)
(k 7 14 0x415364854e7da9454936d50674b93e12f1d4043e9369f13e44a8d521531d594f33949f53b141ee0a9489b4c8c54b5865289b6aad45aac490852893739fc738d69f18b1133f49d132f9de35a5d8a419271c672a26a531441aa43e93eb553aec628d525a9725afb5484daa4a34e91958b1c4f90a5a8b12d452c4d493bcfb4d912c1))
(br 117
(br 150
(k 5 9 0x644c527c15d2e415be93a745e93fb28ba9c9498296b290764858ad525693a731b)
(br 95
(k 6 11 0x13a25d7a5384da051b29c62a75131d27cb52224047d4ea6e8db94458bd4dd022cc9f8d9659496a1131d4ad111171b14f2727d3b05)
(k 7 14 0x2dc77a5cb29a62f4c34b8979c96ab312e5f21e43d194b96a6990f22d6e2d5de771464e96a7d13d6a893a36bd1673d5b60a29487a5e3a890c35296a729aa77a0c5288161a7c6a91d5b92e5d991628c52253a5e89ec9ca9ce45bcdc52ca440c6c5b93e9d8284f62294b549f93f05274c55aa9c6a879b54c1465293156a3161e162a72ccef305a616f2b272a1ca60a9b)))
(br 82
(br 105
(k 6 11 0xbb136e71213f5768290572a728e8b54ea9c5d8d68486aaecb12754e7288b4191d18a9d415369713220441a648ea754eb7)
(br 98
(k 6 12 0x26c599dcb727a4d9fc338e31ac933f9821fd525123a2dc8eaec9b878df40489829e4408df10260c9d211c71d2c94f49ca3a594b37d362ee1e27612970e74fa1e3ca56fb)
(k 7 20 0x204ef0df38d36c31214b9f622d06164f2224fe20c794e88b9b8834752194a3649dc623a9720d86a70a76f946414fe46d86b312928a42b525641a3a5aac4518879fca322d7a204c340ce343d2eb72068d9272429743d6ed51ce16adf1bee716a9f20a995988e9da4195f3cb9c3cc14719aab5538739fc71bf4ef4baec4167e97a3e878833f9de6f93ec1)))
(br 97
(k 7 19 0x5135447553409c68d91d44495c5daaa913918a476369ca248b20c8ea147d54a93051a45d921425aaa287d3565a2a60a9908141482a155234bf462a6e8d9aa639c63f53d4146a8bb62df482b8d4e242c722d0342d3631c37a6d4620237ece404929746ce359af4539769588ea15554155218daaed085598fa5b93ec117a24c7d264ca166671a6832ed0ab11aa3552946e567190346cc538d3e415763b672b5)
(br 132
(k 7 18 0x29a16e4cb553d3b4a7b9477a157aa738c9f146114653553244b146283ca9d7e9d3045e88324ea76a8ca1b50a4e88a71ac45fa4272a7a9698ab517a5150a7288516e5a9629717ed329a4be3e90c0daa11320d7a56ca7319e69712f0f28c72a0260c0d3a2dcc57189d40c4badc9f28d8e2fcfd2c4c56fa6c5e98a7296a2d642394814e8ed554e518ac70c1428bd629ca9d2d462b8d3669)
(k 7 17 0x31c4b96e4996ac520c7ea4225d238e9e6a727a18a85a5220e8abd2c5fa17e63af4b1729454b5da6a84854e28cde394fa29c0f43cc519d1252d66bd18a5998e768c76aaa4378bd2fcb7538c72fca324d062a482cb6029d12ea490a4f966c10834e8fa6aac4548832cd3a4f98258b7e3a38c96a5c5bc3c54b1c45b7c4b98e2bb4ca2c0e269b1fa5e65b27))))))
(br 128
(br 95
(k 7 13 0x8dacea92cc61a62429c248ce18e891368ef10291246999691b7eb144d98a48b5445a06132eb384918d853aa647d12eb4098e6a93f10337355cebd0a75e8f246c5ea04ff54b944d8df0d70317b23116c3738852652d0b3b194544c14a59055490ac512e9f759134b5037c884909919969b27dca3adfe2dc37b54bd37d229d)
(br 101
(k 7 12 0x394c7276e314a9d13a1bcff5490638cff355863dc81355665bc37c6d6f050a7adca9638b3a58b781c8c6f9fa534a6b5437c6c72a756e31c6f46d52186d544c3fa471b59c3c7288323b551071f21eb35287920b1d62c645287ea744ea04ff62a2a4289f0fea76a84bb5566c9)
(br 113
(k 7 12 0x8da945394a73aa4a318e4194eb73948784ba751b5bb5454b249f9151866f82a462dc8ea8cc37383db1e1e454799329b14ea364af439c2e9f48dc147ea254a3559254820d12a514ec328c915e9cabb1923262a1be72548c94b83ca949125d76b3)
(br 89
(k 7 16 0xc90972263ea643f44c9f46d4b8976986d3ca458a448e723b3723b1b237132cb0930d7a4653726c7d1b46b18a7917a8352a0442489c6d3730ce15e9524920ae50f23adce1ee709f49b4b8eb264758e5708d248adda6296d31d66f20c34a128b94e70932975e8a921e9761836c14fd25c2a60a1443d739454bb148dbe5be9d17a2649d739e639e262643796e64a5cdf4d812dce7caec649fc73b7cb752986d5)
(br 83
(br 105
(k 5 9 0xc306da89161f4fd4cb14b7236a918ac903ec1472c7d6e6a86f2658a6493940d869d)
(br 100
(k 5 8 0x13b2f42f54a2758afd1fb3d1fa619c325132265764d8f761b547e97a315c22f5e715)
(k 7 14 0xe530cc724a9baf4618d55b87f5e8495d68ab146aadc0bdd689af47ba2ac3378a69328ab148539462adcc31869d3cc146293f9583ea3ac51ca3866ea99de6aaf452aec97b0e3298a5c474eb50d532751362892a3a8fa7445cdcd55e8ff1fea31234340d7657c4ec0d5705ebb61b9c7e9aa29497bccc53e4f73bd2e206bd2dcd531484aedcf23)))
(k 7 16 0x1f502989aabd3247b99231d2e778192776fa2a39d0f3e4eb4bb0cc7528c94f89b2748a89d9cc141ee859466f17d36778eb48cd6970fe22cd587a7ee75b8778c7186e71aac9358e731d1b3ba947f92e619929f12ea35d88b1f4185369709b648ff7392e9f0cabb26ea312ec71367794526c5f4bb4d52c516e8317a89))))))
(br 68
(br 113
(br 126
(k 6 13 0x10f0bb4753b52ac22dd367fa12e720a629166598e60a1e1fd666f17a828bd7d8a5879f24f9e4608c73857a2ed4a4c53a2f5f68313227cbb2458a2cc9b385491a53a97)
(k 7 11 0x12162a4a81c7426c7db0e4a2f5252a58a43dab110d5246a58e93a62c242374d98a2218652a74e11f74d92be43ed8a1f54a1f56a3cd0f176e722c5dc0c64b1c53bed7a39cf32a7315263b152b69c8ff2db1d46e6e47539295968992126e8dd3489af51d8c91da490f48461a26a9226bb3864b05))
(br 119
(br 127
(k 5 6 0xbf07d8aada59d318ead44b8fd529963cd3e2d546c5)
(br 106
(k 5 8 0x11b24c5a996628f75ba945297a5f8b753a448e92f4de2a2d4d37ba6c8e91d4650f32622eb)
(k 7 15 0x49a6c913244ba645eaa4b722aeb1368b16ea5182a31f22dc59af4a913f151faf94854a4f5454551d848a5324bd3e52217f15465d62d5da324ed70865a948aad51d3b4c12122cd4abd14aeb384931b24e4ada62a636a993d17b15152c57591b22b1d3f4ed5161216abb166cb34c8eb154a12e3f94e54af469a953681)))
(br 98
(br 101
(k 5 12 0x1f67f9ee6f31ca32dc7b8f97ea26972946a93a608c72454a519e44fb247c8f2aaa26799feb5)
(br 137
(k 6 17 0xbd4751b0977593a4598639daa17eeb9b93f8dc15094444eb84c704bcad7d3250f4e9214267af91665d8672dca92953932463aedf2fd186698bf8d976ff18ef3)
(br 146
(k 6 15 0xf32a66ac744acc94e4bb7ca3a8ca2a37dee3ddf6c31f21e53a6a9a640a94528da54a4254c5f9be2fd529d13a5eb560aeb14ac7192e1)
(k 7 17 0x11d3f56d1e6758a930c54baeb6d523a7e94a4f91d3f6daff1fa7c91db6b1c909f27ec6c7e9fe738be919e624c27dfa619c27f9f6df1f643df2971364f966f70fb7eb1ec61662cd2e2cd27050f315758bf1ce9f8d85f25c776982e8bf5e9263553e40aa44f9f279adc40ad469a95164550527a5bc847ebe442aa54737))))
(br 101
(k 6 12 0x2444744da0cbf828fb92a629d0b7548c37c9927997e598b34cb54524619f7256b53a8cbb4639054ac92c3cf227cc32dd0664a942951982a121448ca6c7f7687d799fe18689c9428bb5f2b5)
(br 95
(k 7 15 0xe11fa42454bace13f4918d853952eb37d19409f629d8ebd30429cc117a917387d7cb5459d27524e73ee0a7ca42848917e89b1ce6f9530540cd53ec95be4fd9284bc996a8ca92be51d24aeb98a743d8c795a1e4ad6e3845ea053d548b76085b994618eb958818796e4fa3b254e89718626e4a9d6abb46f9760f65da9c9726c88a7492a65d64f5fe2049db549d7687687d929072b4150f2edf2b5)
(br 89
(br 141
(k 6 11 0xbd0ce7cb0ce11d6c10bd304e1828fd8ca627948c2a47f465be53976b51c27bb243e87f759227e9c2d3)
(br 106
(k 6 12 0x9d15227e32464faa28d38a9da88bac8e8b51e5593ec2429cf95d90f20d6e64a944f91d4b9a66fa6c8a8b78789329ca912eb77590f7c9f6c3)
(k 7 13 0x3b41c27e99ec6294f225deebd0ed4b922c1324a312e30c9b106d31367f2c7375e93d12e7d1bec35a8df1fca32ed4a25c7ba94539f2b53b4d3a2a04a489f3f67a9090526e4a41414e514864a3b662a512e73a6c9127ae15e847cf782cf47589f6fc958641452a0d391fb0f245a69d)))
(k 5 7 0x769314e8ed3ddaac3324fd11631cdf958c779992bd)))))))
(br 98
(br 152
(br 124
(k 6 12 0x13e9b1867d10f17e73a7c7faedfa3f50f2ee9a38cd552cff9ea6425c30b4cb7b9dfa928971950f2cc87b9c699e99270a94548e53cd0f289c29d13a5d83cd35cab5)
(br 114
(k 5 8 0x7993732d258e9a448d22bd1fe3c8baa68f392b248e93ae1)
(k 7 15 0x12d53477a2aa5192b512d7b9d679a52649aaa68b5929c29d16339d4aaabf49fa46476a695832a3a8aa9471a45de245e6758a7b29c2bd05ea68e31fae73dd4a648fd1c663a447d3557a2958270885a52fd455325adc40d264df54d2f65a1b5aa29471bfceb3548996a65cb42eaf62a3dceb92a520f73f9e7118e9113563229c37d3c9f1444f8e33d821a64fa45a5c4fafdfaa9)))
(br 140
(br 82
(k 6 12 0x1e49fa5cbb27cc90caff1f627cbb103395c5fa46d6f9ea1e5f5058eb9c24a91bf63a1c69727e4e48e8a31e12f71398aa12eb1922467a3ed7ae1)
(br 90
(k 6 10 0x2e92582a22609f488a145392e4f98681037a5c7fa7d02aa90a395521e6e31d07d8287fa147f9e5c34d)
(br 96
(k 4 7 0x89a446f0913f536b72ec59a7ca3)
(br 84
(k 6 13 0x5146f9ee829e71d1fb3b1272744c9ea9a39e3aff0e540bac328670d2851edfa4147a14e81269135ea449e864bf494d35111bf05226bd1ed22415d66d18629c5fa2c9f244f627de6195461050a7d)
(k 7 14 0x650f761a1270a5c70a4c2ccf31b50264a6c7d992a306f97e5d8815b8f66d82a8a29c851f487c467a29a38672889643de22818e85389f6496e6d19619d17538e75b8a75da05fa1e71d102fd72863a8cbb44c89acd7a91)))))
(br 176
(br 112
(k 5 11 0xc92fcb59e89aa2c247198f254e45e96b150fa46d224956995a7305)
(br 132
(k 6 10 0xdab8cb4bd3946fc54fd1ca6496a1924fa94a2a64c23553d14a8b2dd22a71be264f93ddf6799ca2449d4b44ba95923e56acb192324bd4896a38c48b247fb4d4aef)
(k 7 13 0x39e5a94a369289164bf46fa724bc144b905958975d93e6483f1c7292f4649e66997f111f7150812dd4eb3c1523271fa9b0b248d1b177252522fa4adf12e5db8dfa889f648d114949cc15ee4f49ca52810c7117cb0c8b9719485d1c69f29af38a9171e73b176e359e0a27b151972d5b622244fd728fd7cbfc4b8995daaa3dd227992d9c92d16a4b672bb554f32462a205caeb)))
(br 188
(br 124
(k 6 10 0x14b254443fd13296e1909213fe4e2061f3d27a26c4cb0ca592859829c2146229d14561925709ff4d17e739924ac52c9e0afd)
(br 136
(k 6 11 0x4b4649366996a779ce79c749c953779e71313254cd325dee43df6c30919693a29d2d4764e5b52d1c69d47642ff)
(br 126
(k 7 12 0xbb0b2793548512e910654c8d2458c9194fa2ce71a649c98c77c5d2223a9b256c324473a944da14a2a912b4e9c623ac7176e32754a215134d9391f6e348af491a4e43e26859662272d6a85910b1349c7d6394b1bf2b1c7277fdc422e5ea463a7fb9422ea5b88e78293a4c9cac1)
(br 130
(k 7 17 0x116a502894a7f36916494faa90b226c289f428a94e14e91d2756a790d55e93a15586105362ed4a2f4fa275c2990a6498bd4c92e4e86a97f1d2f50f264f32dca923a9f4d91d27c4e9654a16a5fc945d264fa81073d4c73c6ce39285297a81386721eebd1f46138532690b2169523e9c640b1214a5aa04e19c9ab7118e09f3494a594e89b175023c932c1)
(k 7 13 0x31c42a7264a4490ad490a74b2a4e48dc2275fe2c84bbdc7b94d5aa72eb0f24eb84192f73ce9a910baff8eb944e4cb4894b528e343cbf7091d26e34c6d9c94d5aa044f6a634e2f1b21e8eb55d60e534e9a60c9c9ecbd2129a8bc75fe2e2c2ad4bd18ed3325e649c92cf4bd7d8cb1f5392f4648c94fa72a511765b1e4fd64adc765b15)))))
(br 32
(br 146
(k 6 12 0x644c8af4b52a4499053e4f34dc4d270df38dfa7d9057b8fd7cb0c8a8bd4ac7bc14bb454f93c87f6992164a9426f229c84da046f96a54a74bf8289d136813249972bac5187d5a8c952932e1)
(br 158
(k 7 13 0x52c88a6e7ea4660653531ee3ed36215d67094a54c841ff4b61eda46eb2ab94b5b6bf17102204ba369c23f54af90d24082e8da4893aa714a4897c7cbbe9a184c912237a04e53e5fa39509485293f4f9428df25e4ea5c48b4ce7326222a47f0f737a2269a2a911ce7ea75aa59)
(br 194
(k 6 17 0x5913f245aab7aa22f5321f4650fb6367ea5aa2d5266da27673055148e91d24ebd2cc445e89daa8db093e4b697a2f61248490d35114e63ae532315212266232d)
(br 200
(k 7 18 0xc33ac484add356782a12445ca9d1d655e0a88af4848bd29ae14250a26e231d24e49eca9785ec764649e72fd1374bd1b2edfaa5a8a8887ec253b4dd1f22f2d5554d1be79a964fdee3488f1d25244e5b0538496c457a0ada14f240c74a51028ec15459084ca9a7fc849fc74fd44475cb48ece5ca46d2d1f67bbf440c84e554894bf5f36d)
(k 7 14 0x2f436a528e9f24760b4d103891214e9f25ec444747de360a849f2d54e48ea0a8aaca9cbf42a5aa3569a4742891b7b992a921e3be3a61a26bd7ea426b62216e53af4b58491d708ff4248eaf4e124288b25ca3f5f36d0e14e5d6485fe274a9799057e8d52529c9eefd4850938490c46da3f5f39d)))))
(br 44
(br 146
(k 6 13 0x37d029d1ce64af4b50c2a91523e4f34dc4d271f22053916adf4e8e75e85154b0c15d1f8e81e9be9d2a60a2d62aeb13a17a932048b484bb3e5153c9a664a9438d6a3257a5298ee1)
(br 158
(k 7 15 0x7d057324fa970c27b1828b1c6328761bcd2305c22ddaa3f4d322d4a385ca444d55ea44498fd488ba52911244fa244e34587f6aaa414449b04fab50a226d7a2a56a2f4c22fc974891b60a1429c329544f9bd221fc5ba6cbb12ea75e8d31551d2f54a20a5d5aa04829f290a223b881394fd42484c446a9be91538eb3cc60c251d484878d393be46fc46269d)
(br 194
(k 6 14 0xbf3cc4087d6a8919c9c23ad1d608811034d12254b54c1b6c154523a3fcd5516db110f32576d8ec24f921227511305392a63ae510a32d52644e15ec543fe0a84a723fe232d)
(br 182
(k 7 18 0x408915e9531d25aff30ca79ff2923a30c4ea457a348bb3909bb5522354fa3c8d5a68ba26c91408815a85ba45830548425ce73ce3a82a8a8987d215ff11256549ee798c9222697f842a7260c75d6e51aa4a459a449d5e9ca60a425ac248b8918f851a263bbf65a37e524ed139c87b9ce9cdc43ddfabd0faa98e89723a811f642a51390915eca51b31e3a52a8a82b84252fd3554a4e53af9)
(k 7 14 0x244db054a4c9205113e4e5384484911234d82afa94a12535ca9d1c24544ec14e160885a69096a8d55492188c748e8819c8fb88a9a4462a215c23adcabd24e274192debd1cea98e8cb8a8919ca125c4e53e582fd)))))
(br 146
(k 4 8 0x3e44da641fca29084f4c8f29d0c2a913a85)
(k 7 12 0x28a22729c2bd0a270d3490a231d04daf4e548915548bd2a462264f226582fd09d348da3854a0da51548a5308b3414e51947eaa4899b522154a51ec6d0ca5da445f9844eaa51652c7ea44c1484e12ec4cb947ebe4f24445e93ae551430952fd42db46086514a4d9fd321a4c21fd5213a6b29c549946d4882fcca912744da643293aa9458bd23a91152ff122d5304289ca54a750b3d))))))))
(br 140
(br 101
(k 5 7 0x12541470b9452b54428ef6a8b572c742cd0a6a8ef52982fd0914e54a3cd6aed)
(br 95
(k 6 12 0x7291d918ba70992a72cc8e8c70f6bb3242cb85263547fbf53e1fe8b4dac4769ca3953ea91aa4267626d7a8b9110aeb113e817591b7089b3adcab518e594c75e87295dfa911aa729fa4893f42d2ec1)
(br 89
(k 7 12 0xa70fa52af4bea1ec310a489fac119225c51a6c92a2a7d5e87993e7d1d6c35a8a352819ea6bd2edda810c3328e7186fd5e832af5da25d053b56a244b752ca47593626d525294e5b8670aabb4f90f17a7d2de9b4bb541dca7325265b922324bb2453f1b1ee529361f5464f8915d86a94e7d2a4772c4792452ee3)
(k 7 14 0xaab0c76986b11cac9123848c95298670af48a87d3dc7ba8d7a7f91d6a93e648d5294b5698b52c6bd35521122c91d625d1b5ea42214bd4a51b5d925698fd355927d53bbc3e8b71cac727c60b0c8eb254a146c73dcef2dd7a146619924f9f461aa4619e56a1f5aa204a9244fd1923dd7a828b7529ca888bb25daa7e9f449e5e4b9ff430d55a86497a7d116d52dd4a4555248cc44fd7a6abed4ee3))))
(br 158
(br 152
(k 6 13 0x159196a90d359dc487be5faa52f5652aaed23a7097a174edb089d196a53b5fa60b947e8a5275ca5ea223f5f2d50ba40dc2306122a622b51965a9712d4bd6a870afd2d39cd38d8b5115ff15)
(k 7 14 0x4db553746d2914652d3a1645a9a7271a6bb6a8e11de70ad470b24d38d89d192879df2721f152a66e58c64c6e520d23f9da97a9cb70eb649769f25ae7b0acc5e4e55aac2828bb738f946d92e30b7829ca43cef3956a1fd92cb2c63dc7f38e4e38dc2fb1d643c8e9d69da991330d276a90f948e139ce513aeb1c31f8d88e9c275de66ebf))
(br 164
(k 7 13 0xf34b4b7b94e14a45a8c135460ad4c75e8b596c543854aaa9323ddaa8abf44c9ca2d65af907db2ca72cce73554a4544ea3ad5535625ebb449d865e9c2918eb1a69d1ce8a9ef2917627cfe299827bc6cc491593b55663847294b0f0f23086f54c148a9cab51ca70a1ec965893abeed3f5051d71b31c5abe4afb945489f8da524cb857e3ac5297a8ac6c768a57ea2b2917a8eb55df25)
(br 152
(br 94
(k 6 10 0x38c778b771c45654a4948916a9c696877b8cd55a98f1514e72a260762a77a5b0916a818c738e2ae118e5fa36ed)
(br 118
(k 5 9 0x3bc4ecb4488e130d62295824d89759bec2cdaa8da52e70bb6a927638aae14f93943ca7d3abf)
(k 7 15 0x15225c418e33bd2e73976a92f24a56771082a2a4af952aaafd152145f2948e33e612555c22e2a5a0646d52e18ead41b517a6a22928ef8e8bb7e8719964fbf6e2294c32dc30ad47e975597cb548e8c123aa5266e232d523556a32f0a2a465a94c796c54888d5b68d53864a8a93b38c8fb2c60b863a445259687bd7c5b97e60b8465cedfae5)))
(br 176
(k 6 10 0xfd52cbb22a3e59295976c31f23e54a5fc9c81a2a938bf39e563f5925d9e7130549f2bf638fd948bf8d91571b845b8bb3253e27c82a757e204a9455034d8a934ce11c240afd4eeb)
(br 95
(k 5 9 0x3b4a288ba98e78d98f1319240cbd769cec33944c9535aaca9bbac2d6363b4bd3958ee1)
(br 89
(k 6 10 0x1213b4fd3e45290a5ec745ab947c902c914e3f8b530d3e518811ce4fc55362dcc132c5b98269c9d3a548c11849f1250a590931c6f73f87f414a31aad320d6e52d152edce274d51aabb38d3e29)
(k 7 14 0xc134c8ab548788fc745bc4e0632464b1d52e3276fb14a6a854b85ca296a5264a31c237aa60a0b2b739452bbd6a30df624c58a7d92cb2067597661817a42889cabd2f2bb5a979384e53f5921660a5e5a61bc4dad5230ce26cfec96594b1525a9bd238f85d1db2717ae13e5f6a7))))))))))))))))))))
(br 146
(br 80
(br 155
(br 81
(br 119
(k 5 8 0xe13451d1f3014a48da72919d6a9c2c85a46f71ea659d693)
(br 111
(k 5 10 0xc9192c31cf570de649864d85741e0c6495a7d9961dcbe930e15690680bdc7b9eacf20264962a7)
(k 7 15 0x1ee72ac4adbe464b0c94893bd48ebdce53cd4e45c7a9e67b926b154cc3638fd5b88ebd4e540c9f4f206e70be419292b8f91eac9404e50eba986fc194d8bc74649ca5f539054751757dce55c394e137a9cb714e9363887475ef3f12633466c8427c0c81bdd4e3956e29dcf2f0f94351d4d8ad3ddc26694b7aa52475a2cf)))
(br 111
(k 7 15 0x2a45e6a691af75543c1c2770ee6b598cd819865f8bf38460a9481b0d263853b2770330d3620b4b4a5170872341e0c8284d98662e4e93a99531ea98aa72981ab654dd613f039d89f1fb0d54e475710f1fa9d2a47ab1d2660c4999f532073b4d90543d16653067b9594ed1b52d3e54cc34ed365fcac808b93ad0619b053e441b853e22c7ea0d4a4ec7cc04eb18e83498919c29f58992a7)
(br 117
(k 6 8 0x1be7ee71a6ef16685adc30d0e1ad368196621e16bf2a64e4e14c63a2d31d1a6839484f4e62e4757ea7)
(br 129
(k 6 12 0xab9ac3197ea71ca1cabf0c135a7c871df061dae520cc95393b29d264f0c91925f5396e978d516ee52b57e87b4c3cc9f19a835394d3cd26c71595153e29e5e3e67657e52f7)
(br 69
(k 6 11 0x85186cd2a53910f136c74195f14af9435539194b4991b42d875713e26ea626cbf9193c5c8f714acf4d8f5638855f8856188754b4c2154a1c4f314a855c8fd7a8c51e6b93d6721dab95492354d9aa7)
(br 99
(k 7 12 0x70972cf1ac430f537a5e274c66ac58b4c631eec33586f658549866f33d06a71e658c66972a709acf0bef7418a720d860fa70d8cbdb0d1b3ccd69f2fc219ee319391ef6391957618c32949969a6c5f8c33d45f9e4c1938c53d49e3cc9b30d3a294b926cc229458a74619c86f172c33855293)
(br 105
(k 7 12 0x3844d90ef70bf1b30cacc3c2d5265996e5f8b93b85fc2c70c5cf343867c752f4dd2c20c41b95637c8d5798a73863b2723a9497d0ad67a1f591fb174050a33c43a6cc34ece4274b927ae11cad54388729cef418cf09a3553a3ea1d363bccf2b526a9)
(k 6 12 0xa71524353fa5a4c42ca7c752fa58878daccbdc8c4753e1aa5ca7e46798c62b479344b1305261dcc18cd4da7ca5a0a875986f6595748c656192b1accb3146325eb3172f348c91b0d4e43))))))))
(br 99
(br 149
(k 6 12 0x3542fcb77098972bf4c30c34bd3b45ebe34e964ee0a42e5af50d641465a6d264190f4be464b676f71ee8b89b69a163de4634d86fb25a48f2620e965b9a6f3)
(br 157
(k 7 14 0x415256317f5524ef31f69189f5b1caf7246aac7caaca4709ea7d9e61fc7dbf4a9c9c954bd1924ef3b28f9466f23f43e5f65fcfc9fb7cb1aa727ad923152a38f91d48ce513efb7ba9c658bf246a57c9317a8e1306f272841c8d2d7b8fd49eb757)
(br 171
(k 6 13 0x1870524661ca45fb845692d2b54a315c261be49390544d6956e7e98a96a290b44e5a294c369bd4899274e47d70a12475724e51d4fd36e505689967a6e468d91fa7a7ef7)
(br 83
(k 7 13 0xd3172bf14acf246df0e52c5c21f4d37a8f53dd9a57d23528f35cd3c588bf708e54349d5c8fd3cd4a3859a3cd2337cbbc591b1ea8bce491cbeee4b11b918f3a59232468fc750d9c9459495f9f97c64a067c9f64bd397995382c9c7e929a295b54d2337e7254e6254d179fc4c3e55380a7e57dea4fc82a7df6c3)
(br 105
(k 6 17 0x49c5c99e19e8fa52f52c4d52b56e4c9868329417d137a9fc6295a5c8fe3047eab4d55287f4ca6c3149e3b8fe9314a182a535452a6493308ad096a52650a8b14b49d26bf)
(k 7 15 0x3d4a4b244bdf35524e5365a386626ab9497a067da0b0f2d290837a2c931fc70afc569329ba58387334b49d5f247651f3551ca48e967dd4c91d3e621ee7cd243e5465cd264dd2e5a30cad9e72f2b682d4d171471d47e7e2e4f72270b47e72294e12b68a65))))))
(br 106
(br 84
(k 7 14 0xb90cd6053fa8a528e8c34e869add5af52a24f894b7c9f29cfb6195a21d6eed25a899ea20c6fa7c8b61be44d92d6192d7aa1f2108b4a5611168176a4264c6429c9f2a8a73286f1fc872dd3a1ee45d24c0d44bb05)
(br 69
(k 6 12 0x87172628afa6c93172c53beae314ef3da7c879574641f19606bf2ae62a328599ac31727a8b1669d6405bea710e4d87cafc7739e06d3)
(br 78
(k 6 11 0x21c3f9eef51eaeb10e828b77a9ee8e8871a6a724dd63dd87271ca808ed3e6269390e202bf3edea7584f2dceb3dcb561c0c898bf42cc5618c953b7c49c3dbbd0b29d666490e56962cd)
(br 63
(k 7 12 0x4ed0121eb91ef1d17e5bbd4868b35b88353bac27d017b9d69b08e6597e4bcf9192f5475663250d2a31d172ed43ea6898c579c9c5a8f9404fa172e53d63a27c4dafc5faddda2e61b0313e7c92d829ea2e6023261adf2061bca52d53e49c4fe1e93bbc41a02df59864c9ceb3dd4ecd)
(k 6 11 0x46494c34f91364653e7396e27d1d172618c393ad413cef4f996cd7b82d64e3063277a7c8cb0c43addd648c932528bcfc66cedbe2dc5bc750d4bda679)))))
(br 92
(br 130
(k 7 12 0x13b2028c91da4c6ceb081b0895b2a9a0eaeb46d1da4a033f27a2b38194c3c8cc9c28c85474ba0fea958549304954e8871ee3fa043fa7d9a2aea4e061b3919a9c9825e6032d25a2925315b66afb3919a7f4650321)
(br 112
(k 6 10 0x6d0da3ce4ef5202e516a1a646e46f52731936cf4c6a027d1be37e1e799ca43e4e0f43d9d4f33945fa555251bb47a9da808b598a72394ed8c8794e513918ed5d5393154d87c746f9464be1e8d9d70d)
(br 82
(k 6 10 0x4a5011597a9b42ddea1b6b258cb47d1e67a989c2a931d04a4f6609fea23ee4e3051721e163056e1e632ed)
(br 118
(br 140
(k 5 8 0x13f2772752d6546c45927a9a364fe535118d5d8a30eaa972a5279d8422d2ab1)
(br 148
(k 5 6 0xbb1bf0f21f1d10f336a29b2a62fcdf8790f7daa41961eb7)
(k 7 18 0x5144acf342df62edce91a1f816c43cc96d7d5239d6e2ee176124ebaa8b5315328b045d903458710ae124be21cc6378daa92dc45dca369627f3e8b13c91d2e91b49c22c3c22c74f3196e54e8a97a87b29a8da2f2d22f3f17624cf72f3a854a37233d479bec95cb59a16427e9a3190e22d9e7b0da5d24e4f916cb176a34ad449686d2c62c5ca289178e9fea23ce4e1621d5774d4745145c878594b39d6f31)))
(k 6 14 0x55d5353e72a49399d98298c34f32562729d3abd5191513a8a89834f9d4cf7b8757389f79881808bf48cb57ac7496866a042ea5521475ea2745651d4e92af786a320d3a69b4a6a74a59515fc75cab1)))))
(br 78
(br 102
(k 6 13 0x3b441a1e7986f948ed42e0a3de3a8129c43905539cec3324a4a428d88339e1a3dcdf769217aac41660ac50e737d6243a02ad)
(br 117
(k 6 10 0x43cf52a4699865f9031361fd7e3ed2c86c3d031d16e3465a26cc3186875fbb4618fa8787d6f9ea37d272157f050875f9a6779265195ac9)
(br 97
(k 6 10 0x1030863f5ea8598adf3dc43d523e56a8710a1f2c943d2b6f9a643d16bf206219a63d546b702c9bcc9405463edee69906a7)
(br 67
(k 6 11 0x6797ef915a60b245b97eed0c12dd0b76a4234d237c8c582c4c7c9a72721e315f20aebf1ed93091024a56e568ea2de0a76872be5293b57ef5)
(k 7 17 0x779ca7cc9ca917f0313176a0adf17e8b1cad31f27d8b1658cb539035b9ca4a5fa12ce55f875608fd20ca764c24126ef5a95256966608de629922964a61e69accc909e89a12b13059e34dce3b4f916309167136f929086498e527c0ca9b7c25a2c72b4d7e272a343c8fc0d2b5ba6c819038994b25aa322cdf4d89b1cb1d2b4df4057e654754a45d699a2f5)))))
(br 134
(br 156
(k 6 9 0x8fa6c2eeb216953988f9a28f78eb0c228e714ef7828df4ee524163a3f62e96b3439d0277a1e37e0a4c92b54d634ee52eb)
(br 157
(k 7 16 0x7d3162fc28d92959776153473bad2db28eb8f9ef091092ecb1c9d2d19f2b13eebb29ee384ebad91b3acc93de3f592ca46d1d394ed23af7a59093b4f756ec62cabf1c2c93ee4e2c67ba9e8b491da4b6cb312a640cfd3deaf29)
(k 7 17 0x15523ad33ed5f29e55dceaf8769c27da127ed4476afe385fb0b1bf65918e13ed5f938ef207233de1e8bcc47ca62534f73951f13e64a6e1239d17535861ec77b247bc7517668d314669c9ca5c3dc32f21287a2e97ca4908e156e96485091fb51474a8bb4a6bac7dbde8b2b1554acbb2b5f28b8f93f5923e466d260b2d)))
(br 148
(br 64
(k 7 11 0x3e479992f5314c0c14878f95a9928c8b5828f73e54a4e5eb1d14a39d2b10f0f61861a147d28d6e2cd92294b76286fb0d76fd0512ecb12a5fa6793d2765daa3591467d848c93cdea1eeb3314bb82b347ba3a7387f30a3a8968b9d68519ea9598cd1ceef48c66b45761be792a48b2ed7eed)
(br 43
(k 7 17 0x3b42970a76964c29b469be4d110f769eb5919e5396e3f9f451c5c69afc39d198e8fd879ea4fde6525930310f76a12799ce7c8a57a87761aec1e96a49ac28b8bb15a8b3686197f2339cfb7c9a2df1163b5a23250fac87b196951b4b13e8e78bb347a8b11b5fa5a8fd4a9a2514b49f6aaa4df3391923849c9165dc6d511869dbde464747aab5a61865f99aed3249ebf61e18666bb4c951632a9)
(br 50
(k 7 13 0xbb1767999254bd5192bec6c14384f55aa0a43d4b1d0e121c99152c9186bb428ea17785524f9529392ec84a95054abf473a1e2c87ec3e06798eb30cf55d85943dbeed1662961e798a36496a2b27b5d96222d52cd23224cb49b43aaa5fa6889b38470afcfb7c8593e4d1385daad)
(k 6 13 0x24c5f9be8b99e768c373aec678bb2fcf6589ce37d870f19b3919e1dccf8786faa9cf1d1a23d5263d53252ab4215524c8cd39d2ac9186259ce2a4c339d9239d5a87))))
(br 162
(br 64
(k 7 12 0xf912a3d501a698a5d1467294a7d07a2e89b3d12b2eb8458b3491a1610ac32ddc2fd29a1f48db854d566463e4eb3957e2feeb3bcf73f6323acef8b8178eb59cec7b73c7449f122cdfa21552346a65e57f3ec91a5e7dcacafd54e5476a20feb35554b2fdc22ccafb0ccf2fcbb345f2ed)
(k 6 10 0x1090bf4ee968c9391fae591b844051985a7691d344ee463de964eeaa73c74858a9c8ce7a89c2ed0ca48d977ba9a52d2d8094f33e16f9))
(br 141
(br 149
(k 6 10 0x1eb4d4e4738e13d4fe2fd3f75982769ef0520a699ce58cbbb3d9fa596b2d34d385059fc748e98717)
(br 150
(k 5 12 0x157203233b4a4c149885ee9aafcc5214e5697a8619dca4c9d4af91621f5f33b1ea72a7317)
(br 156
(k 6 10 0x39d2345c829053e517528f5759176198118b6570c747a91d818876093b8cab4448e720af5298e14a9534ee32cd)
(br 157
(k 7 13 0xf91ef1d29c378ef27c8ea9c4fa1e963e6bec90814f8fd7c89fd263b0522e3be3a3b4709bd8f7c8ad4389ea9c27e0cf71f3574fc8ca48b73bcca3beae538ef2cb4f19f5745e46571c2386a648ce14f8e158c64988ad4f51f3e829871599fc49a2c9f7085727d0e47dd6bf30e1ae06a98a789946e7)
(k 7 15 0x52c54cad7aa1272c8cfd0aee704aa074ba695af909f39646ed09272aa21f59e3a957334ed70c74a79f27e8e5768933863a652a2a4c5cbb951a7a923d476b3ca5b863a39cfd07b47d57a89fb538295724634e3a61d3e2f3d1271eb653847ac069a7e9da204c324f5f44c8cd4e0a5247ca02a8d34a59dae1153a8983058e82de9e7590f6b57ca7c062f3f)))))
(br 149
(k 5 7 0xbf44c499670f0e139e5e9da0aeb0aa9d8fa76a9adf)
(k 7 16 0x40c72992aac9c67d8c61a9c4750f22d3624e4e75ae74b2074f17f5ce9abeab6585f2738c3768e7668b32a2ed3f60a2caadd44b2da63b3f07b5661e5463a64d2490884b9501476062fcfb878fd18701196e5475464bc54c15d73d1f628ccd37cafc0cfda596519309405199f90914f630fee5939095a559abcec36a0a878c33d5fa1fc93d4467a2d3f13f5b668a752d2343c9fbbe3b39)))))))))))
(br 95
(br 99
(br 137
(k 4 8 0x15256976f9394a49f262b84b9162f5)
(br 77
(k 6 10 0x1e52a54d2340d7a3b53224632606814ea9c3e51d4c47ac7d062752d91864bd49497b1d819a6a91028190f7d8e198a1a435261e53eb9)
(k 7 14 0x18af917ae516212d2a449271ca7cac52621e7eac4c9404f94c8a9c9d3b17d3e2649f404f954b8413a4fa0c5da4c9dc8c93c0c93a069189d96cc442efa42ed282c3487c7dda40cd37da02b9045cec4e93f3113b1f41881254bb0d69f819a608e9767d58c9c9d2e526f5)))
(br 155
(br 117
(k 6 11 0x274ad2649da0ca9a6c4eec6738ed818a620d1d6191d69a9c56656a9a4230ce534c4ed4d29aa88eb0cd362d6cb32e621da6a99870b)
(k 7 14 0x6b216c32462d51d18aa923b277c8b1475fa475de47443d2c54a6d617ab4c91972355ea61a3a3d4c38d9151eb4b46e7e8b20229c9f76867739261526a96af93b5863264e58ce714ee5405722a44ed45273f494b4c4ae0c93a4deb030877ea0a8191d385da475df0f186358862a4f52e5161ad362f48ea6cf5538b51534296aad2c48e9629b30c8b13af549b7c30c61a4c33a6dbe26da6b3))
(br 92
(k 7 17 0x5649dc7458af51922f3125620d764589d6f897a6c4d9fca9819519196749ca94349fc7e1e5445dcc51f96a32ed27e87a468cb844ec72cc47d27cad2ed1981a3ee725e446a68d87f2ee625363e4ae1a2ee1613e8354e764c652eb2569fa3e2edcf051d69da5a9fa0a5f569394df23ae74b6630113e41602535ca49e3af51a629d164989dc0cd322ca8c8dca6f872b4cdf9593f1272f27f298790322d3efb)
(br 141
(br 117
(k 5 11 0xb313ea715343a565b93a4594f29186459535993f1d42c9fa3f3b)
(br 97
(k 4 8 0x13f54a06f91a6f539c9f8b149b7c8b)
(k 7 12 0x23a94849bbe7639c9da02a2c8d3d0955d9de87ca50e10e69be4fd93c243be2a1f443ca5f27e8e7829295463a1f33b4fe13131519690548e7a0fab1127019d94b09655d0f232a30329a94b4d279887b15293a1c8087d4e9fc7789f57e4e7e90e9324f0b59854a1693accd38fbd44091f3d8d244d32192b32021ed2a44aa46fab50e414992c4949f260ab4d34996e2e6589029325443aa462c4d1624d3ee1)))
(br 148
(k 7 15 0x9dc0c9dc24abc547e89b1a2b524c4ea9cb1466060eb3b54dbe3848cc0c673f5531d10a434a2d5505759092c69b3adbf2b1361fd4e338fd0faa97a90d2a5be415d6c9276919928e898c0cb33d626698d370ab49e93d8ea7e1527f56d1f7591d7e9f626d19454a98654a93f45aa5c248dde26c93545bf0f0fd436122bf31276b347dea254f53e89fa1c7f1eca72a5d6bb)
(br 134
(k 7 14 0x1db03212df2ec7694b8594b8890b22b4b3ecc357e8b272470f45c75c7c1fd36709634261e939865dcbc699764544db7cbb3ae8b2b08784a4e445d649d872d0b32ddc243876a6c878188749c4f1067f47c41a9c5aa7dd626d1649c2bbacef1f5773b)
(br 106
(k 7 15 0x2cd319faef114150b45c81cec81a76b591543c45c0ea67d17a27e49e9a4b676f939d0e80c2472c743e5a64bcbd32a76c74aac4e06224889dab12d51d6fa6c818831be9d2a68b5693e2b5278e8936489910ead15c7f24eb10ae9322c56a9c9f5dbd4458df769eac3)
(br 162
(k 7 13 0xf5136394fe27c8333c0c80a3a2cc83a584dc763252e5aeb15229e56498a726e3a80b7c899f68e89f39476c748ec06063169654dd6405be8b2aac08e53d5a647696475114c472a3e19e037d13648ea24763e7918689a128ed549ead60656484cacf5404ad2127e97b1d6f82b622992a73b21672af4aac741f49b18e964465b4d7590b0a72f6aa9591172bac85b0c9dc747cbd64e9d111759da27cfabb)
(br 78
(br 169
(k 7 14 0x11d2f7270fe75d2c61d3448cfd2c72f0f35144e06758eb9090352caab4e4f312a22f63a49d11829317c93126351769312a31d20af58091d23a90d55613eeb65b5278fcfc5944dc755939d13819d6879593d5fa3e6433d1d6a59be42e4f2b0f547513819d63d64f3b)
(k 7 12 0x3b4c93941f29b818fd6fc24d32b24fe6259c4c76931425be459a6c31f630c9f7c9de72c9c80861af62226c61c469a446765a52d769018593f2435982bac75905809caf51da588fd649133d5be1db4d325d62c5a67d))
(k 6 9 0x608856188712ccf032263d4ed44e4e21c930ce067f27689986454fb3d67e24d013ee1e8b13d6288c9ac9b818a74fd8642d66eb22a555631d7013b51d9fa56df))))))))))
(br 115
(br 79
(br 117
(k 5 7 0x2cc5ba648de0c68c748796d95a37051aa8d9722cd6e3fa3f3b)
(k 7 16 0x5f2964b4f9212c92136520d7d14f5ca124d99b83918b9106ed44616334d5a9a1c818bb1fa7690f231c711669113bcf984a6438c81a62b91c6cd27f0988d7c2c5925a9aa5b982688a31a262a045d8c951b8c62a745b9ded55283fc0cdf4d8c52324355ab1207313459a2025a8a2d5232b15ccec46cdf3f49b9d85da9ee3176a366c1419cbe4d9651925d9f301172c134676236a51f4b926e0b1d))
(br 91
(k 7 14 0x1a63ae0a7b1a65d89faecf6a70c67590142d4a7f202719de404b118c77599a22e45d9fd12a327e1fa856999a28e0614e66a0697cfdd61f4519a689a9c81b14629ac8d8a381b8cfe9d10a334de1f546394ee294cd3ad133fa642b62e676a317cd330e7e14f3b44e06830bb22675ab48eb449e29c83344fe274de44dde8b2421dc6520cef2b53222cef4e9670f14b0cd9f9bcc35188b8190375a1e9b)
(br 63
(br 93
(k 6 12 0x12aa52e45ca9c62d05529261decd4c97d091c646d2340cfd37d4a519733b07628d03538a73595171a1c51a16eb172b1)
(k 7 15 0x274828855e91d6a94ab92c45e91558bbc3f4989d6bd808d522c98af63a1d68eb14d57292b6689b27631b15922066f85f1d1aa40cf6c93956a4744d9a701136e55c864a6c632149922d6234c4dc0cdf3ad06a704ecfd2b4bd72589de9323e778e32b685a46bd34c48d7aef13977ac45e8d38092372ae53640480ae509394cd14ec94383f5c6bd2c443ae4c1346764052f23e4160272ae4c1325d6a3))
(br 83
(br 119
(k 4 6 0x46c8a8b584a3ad319a8ea8ca788b9da56bb)
(br 151
(k 5 8 0x30c49b16064f2068b09ebb29626d13819f2d30d62326f5189d18b1d4051630d760eda73f)
(br 143
(k 5 8 0x52cdf46d5348c4fc64b7d5f519d691a6cafa0ad3)
(k 7 13 0x9ca06d32068b30ebb1aaa9a228e8849164f7d8bb59827bacbb22d8a4145c8a575cf494ab49d18652c75a60c620d4630da64f17a2b58a8b7e8eb40cfb4ed373f19a4355a808d55c89b2022f55a7912656ad49db24bb1768b6288147494cc466ac5017e93b166326528ecfd218cb7c279574da326295744da618c61bac9b1667d87d30dfa1f4fb4da8c61a0a8b9178eb4e7e6f))))
(br 93
(k 6 9 0x8324d3b18638cad458c5172ad3bd2638c93599193bd467726417c62ab4b39f8eb2e4b3236a58794f0c9599c661b163e2949330dbe37c59c2cfd38d4687)
(br 47
(k 5 8 0x2c46a89556ad43d8c543a14ada2c6f8b510ab93ece34d91b4c9233ecd138d0ec3)
(br 81
(k 7 13 0xd12cc52c9e69a7e4dc7c17cbcad9727d94f698877e96642487718a79090facd2e67ee34d8335299f9d76d1724760a56b4e3e3ad5359c7ed3e166f1a254d2345e1621c37ae5362f5fa59b7c9f88785926ef)
(k 7 14 0x214a9987a5c7cef24c9091d2f55a2f5624144ece5726f172325de871722c434d3a931a6459be81a6cde37d2f38d1f3b90543c751beb93ece33450ec327e95a260a59bc772530f62a4c33c7c9fa1e8f8b59cd4442c650b759234fc7743c53e9691c7ca7c2da61dc61a6c4167e4fe968b9f689a4c528774dc7dbeb3))))))))
(br 125
(br 105
(k 7 19 0x1e6b90b953b843843fb3c5f3dcc7958b39b8a714e7bcc453bd43fb867e87d8c9c832ad470a94709bc6a95ab115a4eae452b14995390f29a7ccdc82d4c9bd2c5492ba5cbd1f6787b414e53e58e9b23e1037c9c33f1c31f19d2f539ee87b0c7c84c592bfa42f55550544545384e53dcf39f93f87a164fe2e8709d1aa5ca1b053cd4e27ea763a3e87a1661c64d6d035ae5f27)
(br 103
(k 7 13 0x136b326e6320dbe4ec4db7d173fd8c95a6e3851157d6742ca9cec59cadbf4b13e7b9e68b13754cf3a592bb189b45c3c5c9234654e20c41a9d160a287929026ad29c96af6c6831ef234db1c3355237dfa4263303)
(br 111
(br 89
(k 5 9 0x43c4f8f7338951bc42a9c6e3fd8c9b8c149a3e9b16382c9c4df061fca353a3e4e5273b)
(br 73
(k 5 8 0x3f4a5a6e86b849fc2452f072724ef52963254e9b)
(k 7 17 0x18c1fb63086b24ad19c9d9e6c6630f28b9183f91252b2443ab60618e2946f6321d2741a9c42c5ac4505b190e2135f3d50521d3b9186b21d3b3e6069f1452527c90e82cfd4b0d32b5390f3fa3ec1a1629c88cfd0f18f3b192f91f31f8189ba9d1f3dcc629a6c5a8a931cc52c6721eccb3145ed64b118ea9649651f3291f32323e91c2d5a48c9dd6c5c9fcf70c793c2d3ea3)))
(br 135
(k 5 9 0x2cc61a1c8b212315c257ce105681b0e5e385da1fe4e32c97b15e69f222223314253642516c7)
(br 151
(k 7 11 0x26cb9866b24ad26e7e18b9f97d774f8c961a8c6695127ef92973b649863147aa76c914b554f8b972c0c59972798f33d9932aa64a126194b79a8c4f551b5aef0353c9c4588b12d4e16262cd5538c14fae4f57289348e56f7)
(br 79
(br 69
(k 6 11 0x16b112074d0a9223159f8a37ba073b20b5318e7b93b384f39faef4b0f740cc14d9fa62cdd0b1ee2158f23)
(br 81
(k 6 11 0x393041cb1c9dc0c9dd2c64c9ca58f53849a57dfa4f1e688c54af98b2e4c793a467b1ea3cc70b269a57e2218a8c87d70db5159dcfc5c9159fa46c3)
(k 7 13 0x5ec71893b96f661bdc708b932d0632de61c6c530460acc53b0c837bb1f6330620ec6515e685893256c1222c57bd2c2e4a50c317d0664aa49d94a851ea7914e2e50661a1727b18a6b0ccb1eca6a4ec91593149cadbcca5a5b1ca58ad9398a2daafd953d9d93129cafcdcafcee465b462c2471ae4c3888f5246791bddb03)))
(br 143
(k 6 9 0x14b2bea58c39fa52a329a3e6a693a970310e485ca6197d9cbdc28b03273234d94b9da4e4ec989635f42d175193920d86c7)
(br 63
(k 6 14 0x1635f3952b13939471b256b9f883a5867a9a56918b11626a90f3b146f9166355e7059392921e064fe2ea717218c6292c6497c588a5799c681c9d4e1c6609735f15d36c7)
(k 7 18 0x859866f13948d8f378be959ca394828b19dc9d4b45d230598ae6f0bc7b0ce5fb28ed44562425f28b84eb25873f51898986a8a2e6f22226d6226ea632586629277c93cb2a8e061f2ad3153917d16a726e395ee45a06771f228c9ca1293a43631864164f7b1aaa9d2d4e4dce552d3b7b82b358b14589ca56c30f631b8c93841449328306f426c63e67638c58cee4e1bcc961a8c5c8be79a2c7b8f971a6e7ec7)))))))))
(br 130
(br 105
(k 7 13 0x9d42ceb43d1f0fe8f9d679ae45ca1ad110d9c8d59e8e17e90120270a33393ce9e20d1d23b0113a5452159bd432a0268be4fd3867e2373f3ce3ea70a73d4de3fa3e30c80c750b5c8a72dc5baa453c9daa4ad4f47e524e52b86bdc8e91b70a024748ebdd2d5c92d48490a75297ab3c1f5ea52d0b23ef53cd723dd8ac7)
(br 158
(br 128
(k 5 8 0xb4aa4df25ac925a8793f7b89d6f8d55d89f64acc1bc70d8445e2d7264aa643dab67)
(k 7 13 0x810f5af8eb628afcad3f938957ece5991aa6498a294f540be44d9962beb73f4bb59a3f4911d3f4f34e8f513f371ef1d1eb53408c914eb3192f50e2f717653bcdaa44d1d325c75123e1867e9da7c954759f26916e7b9f31d5991d2d4a5628ed5cb0432c65b04c92d4c59b86796a7bacd1f1eec58d89f12a5a98b394758d5c8f771b84769e69d8f3899c220cdf194a77599311))
(br 164
(k 7 16 0x1e660e5a9cae47bb2c5c9aa7188cce4acbf6ca52d2b8593f94accafc3485c7c3dc9ddd485768ed7e8b99c8e329ab94a8ed4c8a9668eb528eb648c33356ae11c21732b52d3f7593f47de63349cde5eb2123654d1b59aceaaa1a13a31ecb1d1fb5f9fa4219a7aa275f18f779687194d4446c8dcad534ec8dca5664b53b4763e30d1d296aad1)
(br 156
(br 128
(k 6 13 0x3d54f554a51662aa813845d548835c8e35295362b3461df463a7630dee2e5d6bd0b7b396662cb41d6bd1c69daaa5a31ece65)
(br 144
(k 5 8 0x2cd551722cdea799c6cd5f4599c67b8b962af50d)
(br 96
(k 5 8 0x3dcb51d67c9ee2d63a70acc5289d4a86f8696ab91eec5)
(k 7 18 0x8159976659a44117a2cce2cd166a519a38bd44089d10a815992a20ae4ac9d62057266b14939d63ad9b0d0e27a882658b352841acd7265136619d638d9a7a94ac92ca7597a869c67cad42e6ce3acb5628eb86984a998319a759fb53103175993f16acb24e1ee52206a6b3b38714feaa37ce33dcfd6286698aeb3b4e386d44548fd4a96a166ed5c98ae1))))
(br 157
(k 7 12 0x355650b980a33534a47184aa234d4a6e6af8b3c049fbcd1da5bdc7c9d62d301565524fd6e54e3216f012d4c9475c31b0f7256ed88a3ab2959475f23b6332713e29459b85f2689658c96194bf47b8ab8bb95a7e02345f32d)
(br 159
(br 170
(k 5 9 0x11b3067ca334d1da3ae9b112c65464f5f24244453c055b759f27e9da4863f53)
(br 143
(k 5 10 0xa59e74d45c93a1e88d4c7cdd51d4a4a6a3a7b9c679d452d)
(br 179
(k 4 8 0x15fb0a9b6560d5b1e61eef36a8c563d4529)
(br 89
(k 6 14 0x485692ca27cdf38cf7909c238e327693788d3457c7ba2711b29c2719da8c8f558e03610759e74b6aa6e5ac61d7e3671a27510fe47475c04ed5391d405be405c7532a2a99762edbf29)
(k 7 15 0x28c5b96a23a809bd3753bd480abe87b8c24301a6901b0a52b91d60deeb38cf790a221e6322029b8b787976eb38c4f976f321efda8875c05274ac75bccafaeec21be5a37e524ac40bac4089da8a3af324e8ebe46fca56a0dedf202f9384f338d92c5)))))
(k 7 14 0x3b45999abb1fac92470122eeb3cc2b3818d8e17e98193a5a3cc5569e0d2b3679016fd64a8982add7e4249cf52aaed18e8c8c1a8bf4eba98f5237014762e5647cd55213ad1d3261a3ccf73acc51fa808b375d4c7bc361f372be7a9d627d555fc799eac71fb0f3565869690bdceb9bcac2dc75d461e7eb0329)))))))
(br 105
(br 119
(k 7 14 0x9d2a6296366a9552ba1c248fa6a8b1528854e53a7f1523ac8ea958a354a9648831068721464a556a3155a58a9c58a2c49c8718aeb53a4c43a7254a2a0e254af4a53d4ad9487b2153910afd17b0116af54e8f51eea9263156aa6c988934391714e0ed271d8d93917b1d2b4c548cf3949011631d4c44d8b57ace47ac9d3aa327226e3a45d2975c348b83294ea594a1abb)
(br 98
(k 7 17 0x9d172a517a8b264a31aa75a1691a1c9581be4e808fe326429d0a2d50879f8ff1b10f0d7ca3e4c5fa264872e5ca30ca52d452ae50d296d57b93f75a9c4757a4ca1252849ae4a8a95e6475fa2e51d445ca28b0917c3ca95f2c7)
(br 104
(k 6 10 0xb321a809e6872aa5895a46d763ad722949d474fd598f53ad1d8f8f986a9c7c9663d4f921e52266362b4f55ca1ab7)
(br 89
(k 7 12 0x48c8e8bd0958dd2d397093afd0d50a329476624548eae51b70963808e190bd41452916a873854e2b8b54a45ac34f524e9d2269b6791313651b3cb73f9272132926c7f97be422e8ea9e7e8fa1697bac978a799f1d4be9624ecf43c7f14f2f9589b14ab92722bca58b19f3721e464dd2f4ae16f7)
(br 86
(k 7 16 0xf318ef53847ac9c85bdc309dc3e94d4a5ea4c9ca202852a4214aaaa5132b8853b9f48e8a9949e66f2659e9b12b7ba064c4a5275e6729ea931e672936899ea85a2c529ea41aec4d9c24e83ca6c8b255624c4444fa869cab923aa9b8451ac4c92525cbd52618e9b2ed27192f5385324bc64a42f518ef7262fd44ce152a9c378c74c8f649d3a294708dc4b45a26b71c28f9324fc5f5b8ceeb)
(k 7 15 0x6ab0c61aec4384ae5e49aa58e6794d1c31d28b2324270de4c68c31b4b5a687d274a8a963a295fb312a691c7d4ef5111182a8c35314663a4a6564b672454909234bd1d848a3276227d1aa8893a8ecc488c7de6146475e6bd1eed58085bbcc79c6449c748cc050d7085193153a3e22d6e43bcc859aa53c05ca3544e92f458be3badca77592d101be8a55aa5a90c7deab9))))))
(br 100
(br 99
(k 7 13 0x1631363369f311528acdd2d1368ecfc708bd14aa72c5c6f337c6abe4e52aafd07d474fd4b5522963566e419767d13e4494a8ecc40fc7d4ef52020fa9b42d1d71931182a57c91f45c549470118442ac4539278191597cc5ea55452a9de6ad)
(br 117
(k 6 10 0x1dc6aaec4eab6a326cad0d5152931aa25636949fd666f8eeef11123243932b33bdaa7a93b43e3620d3a9f)
(br 111
(k 6 11 0x2746594f293148097658a04bd43454d1726f3b42d2691894a328352c8dc8d4e4ec8ea0c52c8d0b4f9135dbbc4e9aa868569fb3b528a3938fd8e8bb8491b43586f9)
(br 119
(k 7 15 0x3cc8314e95d2c59cb53d106e310e2964295293a54fe8586f24e8757d374993b465230f5919fd4e62452be55326e989c31d14e3fc8d0b4fc6c418e35987f252a5a9e373f26c2c4fe528d519a98a228e94b4d953939fd6654cc1c8d3f0f23a45e9627ebe87a26538831dc9f7190f21f11162f59494b14e4ab361abb)
(br 79
(k 7 16 0x1312a6b314a54aecc31aa5295a4ecc328ca52ec9da468762893a1cad5499e858d52b48147536f92ca85bf429cb3464fd8484ee3b034db949f885c6d0d7eb8428d1b3e5232472d4094d2066e5d92f2467f0fea92edaaf5)
(br 83
(k 7 14 0x404f9549fa8c9bc5f33d1f48c1c656a6d193156a4993220456a6d273f53a1533726f2f4652333c91c7ccf0321a4fdc661887385ca2729b13ac37c8e1798668d494c7c66acdeaa32be38ca9d7e7e3e46abd47aa0c33938629be06354a9bd4e13f50da594b13a94a1b03918af9bc7ac8e367f04f1ea7ea72819fd2f47e462ccf3436961fc93c7d06bb)
(k 5 9 0x3e4152e17e929799f2b31662ee529bbd4518877ca1e28de67aab455c5997a8127529435469b)))))))
(br 90
(br 122
(k 7 13 0x38494b13030efb2a8a858df94a7a70c6c7ca3a70ce47b8812529d5bc247987d262ad7c92b394ad26479a069a344cf16698c6e3a3cc33d17a8a3f1d4857270d2c5a652a28e53cea23e64227470ab539534cec74e598cdca28d1294990b272a6e81a69732d)
(br 124
(k 7 13 0x1662758a435a30913a356628ea6c3bc85acd3a3463aa518a2ccad2dc49b1636e10c12962de066a9be32cc536166f70e362a8ca718ab71664a54653b3c24d9edf7082153e5b56e95b14cb2cca9b7d860cb30eda7d0ced11a31d52cdc8d8c5a58d1819be314f3384d18e91d385135689b37e1b231aa49cbb848b71eeb338d863ccc1528876895b2d)
(br 114
(k 7 13 0x1211763ad4e5b9ee54a06d52f4b10ea84976938bb17aa72ddd689a071122240c62c4551206c12c536898c527e27de68bd44c15c95127dd71d1665696e3ac53a363fc9c8cce58a5eb849ba067b95a2cdc2cf)
(br 121
(k 7 13 0x3549fa934b4b53b4e429491d169a4b5c626d720fe96c9c9b6ac2484909719722129f3bdab19213291192dd0252562cc97a2e4eb4a5a262c748994b33d9a27d0e7594b297234ea1e4ec9dd2c81c8d1f18b3f3330f5c8b127f0f94c444a923628a771a1e94810a7ca75cb848c8cf29e6692170d948194e95a7cb14762337)
(br 117
(k 7 16 0x4ec7bcfd174a49ca3a949bc5ad299fa4e832169ca324462e9d8d54ac6ac5d0b7785c88759d31b5b17110df534ed179f8a7222435458eacc8ea8d8b40e3e093c9ac69f2dd0354e5f4b272205c22e49fd4e222ec4dade52534e12f52997c3ca6895a749b2b456b550f256b9888bb84a1b2d27242c4db7d0f4bc56adca78a8a726e3a4749cbbe1b37)
(br 129
(k 5 9 0x1230fac538c57d4b888b98cab4445894c54946e9693a331d)
(br 113
(k 5 9 0x27c8da4f1543c87c74bb19b0d23b0925248ca4b85278e95a90a1af7)
(br 112
(k 6 9 0xa2a428dab50913f5ca3694a6f1d1269ba432b13e30d7262c3c4d96e272a32aa9ca3ab30694757aa723ac54096345d2b4750f48e36ef)
(k 7 13 0x5346acbd1724e4551d4dc449691143d3ba9911a289d8ea370923b0d3065ecef919119ba323542e69696c452924f19568418c159d2d2328a4fca9a68b93a99e5ec44a29834ecbda5a530d8e9114dd0d4bcc59dea4c8e1e26f1d8d92919a516469692f3171da58cf93c2656f7)))))))))
(br 135
(br 55
(br 60
(k 6 12 0x37c4da3270a7c4dadc851363b5729d13e9909b38d72164b96589d68ac4619324aaf4458e337d3643ab4669314a9361fd1d3cc994f8ee1fd0e3ad6e52dbeb3)
(k 7 12 0xf73ac5996ebd162aaa634d1eecf12b779ee75ca45f6629c8f73ae52e10d1679c24e4959d6c1292e1186d194a9aed2b23863a8990d2ce68bdce3296ef9891395861d9d910feb347e7b231522b4b32de3a4749baceca5f493b1d234f89f31daaf309b55454ace3a4fe53190d538d0d919d72d))
(br 50
(br 151
(k 4 7 0x5c9165db1ca59329f966166f74da6eb7)
(k 7 12 0x1ab4b29638e063855ba9cdc70caca7cb4a99535b98663cfc5cabe71a3ea9cf477879236ef5997646d8622c7ba6c34a64a92629d5b92b0ef376f8f767ca4a59039b8b79f9599e8cf2cc9b9e6526abcc769571fa77d3e62958efa987ba3e2ddab31a59593f5019e9313b673230b37798e6f96e4a494b06fd3cc63b96623bc79cdcaacfd3d10783888a5688b12b4aaaa479709374f59f1d))
(br 60
(br 151
(k 6 11 0x1763b4eb3cd362cce31d6f38c8ed3ce4e2cdfa2e5c29f0c5528535ca26618e31c6b91daad4d8e315d3e27d4b458ed5db1c899d66accb3449f3f9237b87f59976b7)
(k 7 16 0x52cc19e689a3e54479d94a8d367e1729b19a9f70c74ed2a3530ef1ded52e48fb1e7e71c44a48871034e91f4dadc7e9e6c79fa272922271a1b2729a8c95923a70d55312ce2221cc72de5213f3f40d2116ebd79cdc638eb9493e768b731c77c466ea4cac1765b9be77d3cbea3686d2c86d26632326e2e461cdd3138e22a4969444bb37e472d))
(br 150
(k 5 9 0xeb0d5959e64fe6275c45131ee5258e525c66ac8d0d)
(br 140
(k 4 9 0x6aa52a998f672bf554e471cdc49aa667976b3)
(br 170
(k 6 9 0x3bc72923475c63bd216a8eb94cc4819d63bcc340e223f4eb8e9e7371da3854f44e53391093acc7888e354e3b3f)
(k 7 14 0x4c53713f30d7a4c53f569ca6ac449fbb493d253927227cd131de6ca8ed3f59e4e5c31d1ee9e9539caaf230fd4556231ccf8e96361ca4888ed136c71628e8f761ca42cb5468d4ece38c274d5a5a9e71c44b11ee395e66797ab2c74a7ca6622dc3acfe5db544fe9695cdc88d4c7e89d4cca566544a9ca475d3494c8e1b69)))))))
(br 89
(k 6 11 0x334779da812e42e54f3f4a4948434f99e9fbdc949724fbac9ba2e91a2694b7c768cd75b543adbe49d9e37ddebb)
(k 7 13 0xa52969d8d553aa6ef224588f7778c74fb8c60962cb2be334eb6a87d63ab49da065d9be968cd19aad4058e515aa1bc9f48dc63b4769ded531ca6b8e7e94d54b91be729c2758ad24ca50c75c9aa9f1db5318e22dda7b89f72a546f98e9b3e8bb31cd62c8952ec9fca4d5778fd2772924f532e5a367)))))))))))
(br 150
(br 86
(br 125
(br 105
(k 6 9 0x1ec7aa34a52529b2b64de2a8b1364a5ea528833d5fe971eab3095c45294bd3629566cf24e25dea52dfebf)
(br 92
(k 6 13 0xb19233dd0b38d16c724222d626fa22528cea339c3fcdf1bea551a1c6f9112168b1ee4f4190e3dc28ac47aa95463a52171a7c58c4f43c67418c6cf1467b86f43a1e4d99e93126bf)
(br 127
(k 7 12 0x10e4d9c6a32861ade6c7126bf29637eda253832536f47d8e4659a5a89367a0c11667a3e8363897222c727c4db04b533546535be950c5499aa199067194b26ce30ee932970b5199f3713e49c9bc2d1f51927499e6cb)
(k 7 14 0x4fc27e2258e1668e46c72c4b32d491a16c11ee6fb3c315317e84f99f3b8a8cb909f2a511f51966719aa4f89763871966659aa9727e20e1e8fb1c49afd23271aa5992f252df65851a3f291071742c90bcd8e24c6faccc75f89d1e6c767bd49f8f914697a1e97136df12ee75890d216d54450e31c31a6d325c463be5214654a20d9ecd))))
(br 139
(br 99
(k 7 15 0x5f0ff6985d799be6b38c3e9c6bb32c2a4dfc194bada3e122a9265394556e162f517a7d38d2e284fd48ce35da0c8a93705f4b99a6fc4d631a74b48ede48cf35d8bb37c41c4d23ad8d38589771a2c1d8469bd9e458f585a3e11af51eafd23b3b48cf3418f5659c6a3)
(br 143
(k 5 10 0x1ce5dd9e7f9c6a315b3fd46719e68732c4399eb310ebf1eab7)
(br 121
(k 5 12 0xae7185ee456f5eda6354e35d92f598ef91a5c5d9aabba1ccb0d65d9c6b7)
(br 117
(k 5 11 0x8314bad8767388741a8cd329697acc4e9fe4461a9705f1a6ff4bac445966b7)
(k 7 15 0x17b452d4d5192cd4851544ca5474468b76a8932d4d52dd7247626e9172e511633d464b89926f292a31d6f9132dcb328e7e355761422cdaa64d448d8bb6ac869642c4b976b728c5bb3cdf58bd43a473a963a54491ca45fc6c58a75ea1be9d2ee26fd14b4b88327a24d2e41d2cef46d467183e88338d629705d76474d30cebb11da5a76a36794b32d9b3550e52469cf52944d7eff)))))
(br 111
(br 145
(k 6 12 0x8766a3af94341ab3d66a3a2c5217a9297e8f52e61b832264a5f24c4e73f4b9868a2bd6425c5ef572f44752990a1ae92c62ce7625e272b)
(br 89
(k 6 9 0xf44b97a1a53a6a86f8dc749399a528f5126bb898bf8dca43e89f2b9aa6789b2946f0f95a86f4b9f52624d773b1f295)
(br 81
(k 7 15 0x1151927c94b93a3f0b39c86d64b2865976ff12ec72e6e24669a2351924d9e242ff2e57a50d37759430eb012631585c755f27e8f8669fe97162a110eb53245c9fee7a1ca4588b19489311acb22c9b8e9ce1a5f33b)
(br 137
(k 6 13 0x24cbb25c90863a5c83126bfb889b236939d97a24d7653cf567c741844bac5ea8caca594ef749932939c5fa52738eb9f8bb95a4f0b)
(k 7 15 0x4a44359273a6c4757e4da2c7596f63a5ca198318e60d3e2ed9e5ed0c9bdcc516c6b9cac9bbae3a1d70d1eeb93561628a8cc7475c54858cfa1b2731232a1177217f8f9af93f097218cf3fd8e56e3f4394a0c2d4cb27c9739c43aedfe2fd0d455210de309627eca44c56a4bc75ea1dc8325c4ba7ccf528571069f758ff1fe85b2c60b3d3693)))))
(br 104
(k 7 16 0xe733c3cccb4e45d8ea44798f37ca947ca22870a34388352962cd23a4885ba941952e73b34b57c899286ef2c62a19479b36232916e498b739cbd488bd4393e1a4b16690152b8c7c8cf3e4bd8e8e9898d35299a718b7738a54fc6c51ab25363688bac889624a8ba7c96a9d1f216af938ce71759a7491175c3452c5dbbd6a588ef4a9c6738952946f1cf1f808d38a8b58688a94a9f2edd6b9)
(br 90
(br 96
(k 6 13 0x4341dea31728b1ced37fa260ee43d2dd6172ef272eb4d9a9465e71122a8899e64ca51d0468e34dd55fe26e3af9)
(br 80
(k 4 7 0x2421e59ad54a497bd51d1ee5d87dada5ef9)
(br 144
(k 6 12 0x12329a354a5c4529a294b326da53662ff19251623130a952eaa26df31d29a2eca93de224359e8e8a994ae41fe6946c9d2e63a25257275f2f5065265317ca32869c63e5eacd)
(br 136
(br 121
(k 4 6 0xcd14650d9e4fbfc595fe8999b2912e9d)
(br 77
(k 5 11 0x43cef19a7b91691a9e87a7c7bb2caa8e9a79ee739dea31ded31de3dd06899d6b7)
(k 7 16 0x4fc77aecd31de9cbad130e954a1ab92f23bdaa15541afcc533ccb02be44ef35506bb1768b27a324cf32d2fbc88332ccfc3a8c3eb4dfe3e4eb8e90d3ac7cbfc41b559a3bce928b0d1b46790e46a55734b13e61486de44f99a2a573711524e9465be0cea1d4b727e9eb587fa7c5cafc9d2de9a3345cdad0e194a5a745dae59e2753377)))
(k 6 9 0x3ac8d9724ebd5794346a8697fa16b28ffa68eb38cf54663a2ec45dac5191d9b89b419a47f89bb5a55f3310922973b535236a8690d2f54663a61)))))
(br 76
(br 167
(k 7 14 0x4324e0871348c93d8cde20c9f2ce962f562971931b12f4b90d2751b5b8f54fa2c7a8a5328e733dfe2c4ff39daabb04bb349b394a57ca027f9d24044dba62633cbb799eec71fe2947d2447fcc5ea53602d3)
(k 7 14 0x11312e739f2d520c899e6c72227a9fa7ca7424e6e9d9135f8c72ec7cb349167875c8529979314f67e484f94ed94459113e5293289728abf7f8f54e89399a831428b63974859275da1e2ed9e18e8b1eabb23eeba187f8bf75a0ee624ebf39ceb26ccf499273ac9559c3452d0f3cd2e7f8f363b2c4d8f5498975989b6998ef71363d4691fec7192eb2b68b419669f))
(br 55
(k 7 12 0xc1334509827ca5c7e8ff7cd543a494aa5278e99a5ea1b450cb31d2e8d9ee235462354d69bd44991a36901648a95eb14908cb33df2e51e624c79bdd5ba58bd1eb294767221ccb27d522c469a6ce3196874b8d54759a1ea7fb2c97adcc7335f28b)
(br 48
(k 7 12 0x2ec51a6c6a8bb73a2ccb136f72cc26efd4054a2edea3fc948c971a1a7fa6c0cabb15dfe2f61b4b1113a90d5e91194964fa971ee3ddc669a365c877ca466b551b106b90af2f45adc628b92b697b8cf345a7c3c9a65b83ba4c8d5d93e12546cf)
(br 69
(k 7 18 0x949e6bb26ccd17a8e87ea966aaecc52f54a4a5ea2c59a2f53608648d370f4bd4b65a5c91a76e71cea312e44ce71c6ff5dd4b3cd764d92328546871e62ec89d6e1e2ed5b3ddde34e5eb71764b828d7c2895cf312ebd1e68d1a67b2f8577fa5ec70c791879518cd12f453cd2f7187d304b939d269f)
(br 105
(k 5 8 0xb723abd1362a63acf2ca58d7c63bcc5d92eff29290cbc5d92f4d)
(k 7 12 0xa514654b1c3c946bb11d51922548f72dc79b1cbb395071915256549468755246d588c749cc17c8f752a8420c9b638b75dc3c63b245d99a3346694abb4393648e1e5b93ee7113949f217abb28d632276d274a6a624897a609f38d2c8b328d2f1eb0d2228ea7451ade24d76ffa582784f59c3d4b22652bbd2f1dea33fd36304ff1f35f2874d1ea7ccec52ca491af58e97)))))))))))
(br 92
(br 93
(br 81
(k 7 14 0xed3fc0fb45294a97687f82a1a0caed10f1772865668ed2ccdf4ab9c2cc0cd2a7f1be7b1dc4fc8d0220a9d8ea9f2a2770fe50e16e749838bb44153ee91d2e73fd0eb511f296ff4383e94a7aa1dbe638fe58a0c8b9866f9dea1)
(br 80
(k 7 15 0x10448934cd2345290f7689785fa6bb42bbd59e22691bb5095f8e32cc4709d3e351ea3d56a61ce47684abb5056790503691c84c3ca67f4f9dee91091665aa12859ed9e1527b2353e15d7e5d02f76882bb5094f88b4257e3b5dec111a5a8c3424b1126ed4f8e542440ad57e710ba728e538b1c2e96a48ca6c2d3b769651dac342e5211a45bd562df)
(br 79
(k 7 14 0x1271db191c6ef1c46a9da85a3a8f8b34ed2f30ce3af9111d63b5d26aa4e961ec9daccc338e1e16684bb476bd4e391ad45a926298b5939865ce16444d1548f562c143d89357cafc153b246872556a415da57c8eced238493b21dbee71a23e8ed415013fcf529ee743ca61dd8610e4671a342fa7616a4a9ecc10f6e907e17cea710be574984b0aa49e164322e46bf)
(br 82
(k 6 10 0x39443b9c69bbc71b1c2e85322e8318c7b468e74390f45b7c464849fc76a1dce39d01455be0c5311659e4a5dec10834547b46916498e71c6ff439ead5)
(k 7 14 0xb539c82b04d51ce3b42bc44f6df1220ed3da559e20d02354344c31a2b53d9be6aa550e21c768b540afc61a0d1608ead4be418d543a2ee716aef16acf31d263b42542e9f5da778837a8ca7b1da445be20d0ed546aa43291a3e8cf1ca3b4f63adbebf1db0f1ea8d2126f966e73a45fb4d2a1ceed3d48d33473b5522b1)))))
(br 114
(br 138
(k 5 8 0x5851923b312167f9829da62fb1619ca625fc5d01)
(br 147
(k 6 11 0x41434daa4e60a5e94a2c5ea8cbec43d264ee3282a62ed0d50fe9348c3f9ec833153e659a627d7eb5)
(br 84
(k 5 8 0x354b8a9eed3dcb5a2e7685174c743b6e3052a2f50d301)
(k 7 14 0x2dc659ce5fc6cb0a2e7da02d31f73f16ef721616abf1dce72ccb76990523eed2dd177594d29eb70e23e98a9f10e21da6a193e3b56ee75189f32c59addee4148cbb4b9a86fb0de41c5c49b4d8e1422dd3e4db1ca88b7149170e305294fa1bc82a7ce721df62f50576a8c26d8e26da66d1847b4b14228469bfceb39e2e435197d8931ce9f106a50c2952c5da1055298a9f44c474a5519664db9d6b39))))
(br 128
(br 111
(k 4 5 0x10b2765fc747598a8a97f11)
(br 132
(k 4 9 0x254a530af49d314f523b1529acd)
(k 7 15 0x21ca120a2957b4b17a4fca34860aa920acd1363dcefa5821313051a55220b4d66a728b27e335c6749de73c44828b766a3a369464154a5e93a16954c149d196cd14abd13e52c54fa19e33def05464e33acef20a75b9e860bacd2f49d2956614673c14bd4763ed120a2cd7a528829a252d345d584bd18ee321ee717a82ba462c45522f489c1473c4482a1688cae724162ac3)))
(br 149
(br 105
(k 6 10 0x3a4549ee3f91d679de3a54b4557e9317e5285fba4f56196b7d96b84a6c419ee60acc3d542548f7378ee1fd3ab7)
(br 141
(k 6 13 0x1211d689d7cb0bb4acb442850f2fd26c30cf39d263b5665b8935f986639be2cdef1d20a57d86b59beff0ff2fce73ad265b98717)
(br 123
(k 4 6 0x2c286b17930b38ea8631d7791d2ceb)
(br 99
(k 6 11 0x9fa1ec365d13227231360dc768ed475be792b73f4189b1370b618f545d3949d8c498e989a462b1422c6ed3d4ff3ed17418ed14e463b5274b)
(k 7 16 0x2d450d132df16b1bb45abd4ff166fb126ef113678a58754dc1fb19637fae6834ecafa77234f89f3a49b1daa10fefb39d1f5996342d1f6189d10631a6d7edf1be4ddda73913778b5a0b3748d0d2767fb1849b558b527270f0fe2227fa0a7f4f87f26cb527d7e20a8b93e7f5b9176187495f4fa4e8330eb64e47f90f9c8c230e4e8aa7cef49a3eeb)))))
(br 135
(br 125
(k 4 8 0x4fc8fa924567ec7a13292132f2c73b)
(k 7 15 0x20a77a7c8731ce70951665ac9ca94e4df7495b474a4c24a4d3dda252accf471d3539525de4f4ed425ef232125a87f0fabf0f6b72a25ba2dda6f9c62dd05738ed48d3f77c4c599269b8bf27cb724eb656c5bcbc5ac149389bac8e8524d15499a9cbdca4b9ce982a324ddda4dd3986c6c598b5425d26f95f44d8313eb31da84a4dde2cc937582ba0d132cdce22c9348def3b))
(br 156
(br 115
(k 6 13 0x9d20443a7d1d1d6227491186ad4bd222c509b3f91d9f9fe46d3e2f48d27c5ea76c20fe69c34c5888a33149d60c14a487da2e81828eb8c9bea5)
(br 79
(k 6 13 0x414f537c4090560ad420cc340a628d1ee2ddea8ca848285ae1d4f3dcdf8e91d8f9628c9154652f475da2967f89b75ad476c16233f09d4199a3d51a23421c456ad1)
(br 104
(k 5 8 0x3b4295be67922fb1467796ed316e2dd4a30d2a8d10e475deb5)
(br 137
(k 5 12 0x1fec345ccf829be8a96ae920a16ec721d865a91d6fbd45a9beef1beeb)
(br 82
(k 6 13 0x8b8cbb4df38cff3ac4c4df8a98afb22a719d6b534c33a3a60c14194832d434d8e678d55140bd47b8b77aa32a1)
(k 7 13 0x1d7050de2347b82946ed2967fa3e97bec5ba5e7fb0c91b7c43462a858634d158b90d6f831d2ab0bd486c54c57d94f29efb828c37682a50e28d02df1dacf5aca47aa228c9623d4a1e1ceb61863ca463c551f2c519445f641482a76e93ae2e42d11037952a36390e49966fb465da4548a9eafb285be1daef30c20d46445368e8b23388159b7d6b3f))))))
(br 142
(br 138
(k 5 9 0x162ed3fca93d4bd11177949769eab51aa779fe7ab4d05)
(br 102
(k 4 6 0x28473942d514226ccab5222c51ff05)
(br 111
(k 6 9 0x2cc9da7c4453e3b536b51ee3b537190cf4198625a76484c7275368d1de3b6328b1d25e8e91a2f53bd3a5888fbd4ef3a536bf)
(br 147
(k 6 9 0x18af7232ef2d22a34513ed5a4bb50503ae45da445aa62a0ae91622fea24a440d256af516a2d5ea60a0ad1)
(k 7 15 0xc327e39d6e91a8c7733c7a9d2d30cf292e7498a145c6c28d315b94f67bdc69a2e464cf14ac746dda7fa0a26c4156a768774f93a5990548936a31467fc6dce22c82a761fcd33aadccf22ec77a9052928cbb46aad48cc25ef4b29245d22565427f9a22d46ad44a4c844e91ad17aa628c898ad4d1888d5294d1444b5769214c51f3b5d2a9)))))
(br 79
(br 138
(k 5 13 0xc1276832c219f61625658893b9891168a1aa4ad49fa7653622fb1f64467e53692525a305236bf)
(br 102
(k 6 12 0x3b545102204753acf73fe224443aa05aab5171419c6356468d2463d5da1f562a10df3ae22acabe1fe76e72f2436222e248a8d2722cf7688abc4491768ed39e9f05)
(br 111
(k 5 9 0x13f3acc32972730a2d47aa947ab44e7b8c8c4fe225894a49e1b0b22285bfc629ea616473b)
(k 7 13 0x28a6393d9fa122bf4375c448ccec888a3849167dbfc88a42759ff051da849167b98f230c23fceb1d276c6cfe4147fc6474c467e48d8f632768494d919daac90d858c51fcb31eeb5888ed828ed1962d565599237d8e9419fc5a91b768e982a8c418ed7a8ed7d8fb5188361b1ec7271712466aa37493a5217a87aa7e739ff712847ac84e982a321f4939eeb50fb9fa0c5ab44bf39e22a9))))
(k 7 17 0x2c251a84bf2c4e725e9bb4c8ccfc65966246e9344ff136ef3ecf5698769d2b739c85bbd465acd14fd1616e5f9743fc35d6444f563d2c2fcd119d2661876a4d8e1fd6e2dd621fcfb598ed29e71adc873fcef51c9c6a8ed1a6d51cec5889492e3113460a22e311df237aa323d596a912a20ce75b9421fd367585bbb4eb21c82b9cef2854639dc63bd66cd17e65aca46d662fd36759463ee1b15)))))))))
(br 80
(br 93
(br 113
(k 7 14 0x1fca30fe0d67f47e460f946238e947cc341add0f07c8fd84a2ea5202cd1f4fe15c62d3cacc9cc387a5c9383d95d2f45cfe3e44094a5745d2e20c915bbbc28c3d98241a94799f48ba4423b0d2eff07b528a548901668e9618c33a8cd829e62dc849c4539d9fe9f)
(br 99
(k 6 12 0x14c82bcce50a64b8df2f8932527125cf311aa34a99111a8e9f4e5334954190b4760224c58a0d1d1865ba5e26f52521f5fa2660a4894d09561ca5057aa3a72ba41a9d23a5be2f932bf)
(br 127
(k 7 18 0xd322c6328c6b20c9383e9de61a92930ac6198c8b13f49c4d2b2f87b0e2f526440ba5061e7092644cc5cd69716a8691320c3fd3d6b22d177a899425d2cf12a49c899067f7a91362b7c5a847298477785a91c8121297799869f0fa4252645e26bf)
(br 64
(k 6 11 0x1b45fa5c7712a5ac242f89716e419568a2d4ed8e90d848973ebac4b96e5a98ac31d625c769164f9ecdf24e997787f59a94345da389298698a82a02434778712c9629727dd6415e6cd)
(br 134
(k 6 11 0xf51eac33ac619297a9d67e9cab10fa17cc31f652992343891737ddea49cac912a37cb5244be34586f912e30cbe3acc32452a30e9305)
(br 141
(k 6 12 0x7d17e4f9431da7d22e9177bd46984348c746f93248c044ad2459865304997796e3e6022de92a52aea7962b294f50e3a828b19dc4c195da7a93ecd16ec3)
(k 7 15 0x1dc3ba94990b1ad8e94a8d65995f4be263a47a98a5f126912cce214b2f778953be2e970f32e8b1749824cb3c77932df2de17cef524fa48afc0c6688da5f1ad2e1f532b705f1627d7a893126951b4b71d5da1f56a3258a212ef1da62adcc11dedf528ed6685ba265f43c7737d8657)))))))
(br 102
(br 98
(k 4 7 0x9f13e8ea02811e6991be4ca948d)
(br 99
(k 5 10 0x86845bccc90e32b1069f7aac505404106a326c29a7dea7b9c6235f6a9)
(br 88
(k 5 10 0xcb1062d4e2435453d5664c8832726551a5c87b7c7a8f351b3c3cccf3c90b4b8fe308b54c8fa9f)
(br 90
(k 6 11 0x2042b94a6a894a0486c14a59c8cf95a0c54a32465da7d9d677c3c7688138cf64a4ae6abcc769718290b1aaef40971308fa4a8950f2ef4ca7c7787799477d5432c653176a0b1d)
(k 7 15 0xf54047aa029737c65a7c7a8498481fd0295595451e695bd5da1563a4ac769ec68c743db0e0a21c7b0f70930d920817989e3ce1e41992974ac7b6a9551870f4ad016f8d5102768fa7f24e8585d77a5c914facc659190ae9b4b9d66f8df1c66a9fc65a4566a5)))))
(br 84
(br 118
(k 6 10 0x1131069127a8e92220d2b27dea37d1b7497b28df6c32365ab3c1d48b3950226d1d4eafc2b93a4aa0ad1)
(br 124
(k 7 14 0xe26ab0c4fb7cb511f9f84594e44acc841348d196fb6a93f9c8957ea3a7285d4e56a6548dd355fa2cc45a8c72d5ea3d4b51f4fd28d862d63b5510527586a2a76355ea7f8d53fe62356433d0c72aac317edf7a9cb01)
(br 148
(k 6 15 0x6248e9c7493148eb444e851b0cbf1b44e47a0e8dac52746123a799f4ea1f451c7443bcd0249c475866f8f461a75aa5843a8dac3184439363dcf6799f592f51224e43eb25eaa2a928e98afd18b19)
(br 100
(k 5 12 0x1ec728b5d45237ac5c438a30fa41a5c8718e9f7a9666597e355c6c31fadf)
(k 7 16 0x2724e662babd5193f4618f5baa3438c845d3a43293ad111725648d3ec32cc8badc4f883639e68d10679a75ea2b290aa293bd63a42d2f45d1d31c918618ecc5fa5c6325a89172b54235ea62c043dc61bfc72c76926291d18f13275ea48c3951a4ed6539748f523ac32e23ed8a1f6929edac7a8c374c4ea24748e9ff491e66a5919fbd64219489b8da244c89b7c37cc7b588d89b0e0305)))))
(br 111
(br 128
(k 4 8 0x31cc12167ca12175eabf28c82accfd)
(k 7 16 0x1324a5da529f2b5354619d6528817c9aab314a29652c131c618c35a98216af9314c19884dbd4fd2cc7fa0d4b392c4bf14a42d8642d434d8770fa7f2769b598b50fe93accc741cac3c8d5608299df1b20b0d106ff3556a30d8e26c65a4c4098e6ac8d62204d11967f3544db046aa5d669f27661905898ed26caab0eb22ccd1314a8bf54a4ee123f467cecfb3ae630f1fe638fe35484bf482bad7e58946c9))
(br 156
(br 88
(k 5 10 0x1551d5a92af94644a8cb1c73d52bf48eb94eb1870d)
(k 7 16 0x11b25282a321ee7b4da5d1f31c8091d728e51ff054647fc054a414953153186b04518f9c19a63a50d1ee44d017aa7426cc74b8aa358c21952260a94869d6c5618ac9c7053947ea962e47440b14a789746dea8ca95a2b722e3dc37a5cf5618fb102c34e9ca38c5b9fd4ab318655471d25f28c89ba948dbe48dc143e726af9872920b0d2529d7a88d8fb7f9c64ebe519436623e4408976199ef52e24eb163ab5))
(br 147
(br 81
(k 6 13 0x10d3ac58bd4fd3b45b91a3d60aaa95576a447c8f947dea828ef6292976bcca69d2a88573b4cb2ccc7315223b51b758f97f955316131d1da14e3ab19f623996c3186c9)
(br 99
(k 5 9 0x5d2b6a4adcc120acb1fa2fd2a2c5ea628d352c247e9ca52a645f906fb1062ddd24adf6c3)
(br 105
(k 6 10 0x8719e4eacc7730c1846aa1d6a344d5488e94eadc186b527468a45265987ca447cb950ebf16e3e4e507f1d5f96f59d0d979097794f44e7e4fdfe1cafb30e1697)
(br 117
(k 5 8 0xb325ef513e44d6eb521ad117eed0c943d0e49906354813fd3e106b11bd2ec3)
(br 123
(k 6 9 0x952d46295b5b966f51e672a1c6596e56c833f8cb3152ea51e6474ed658b7678956498a6aa44598b72d53e1c7494663ac3)
(br 135
(k 6 9 0x415311238687d949c7093631d21a6a92e418935f84e9ca719fd66911022ddaa9b89771a9460893768de48dc6c3)
(br 141
(k 5 8 0x3d4c3a947ca1c4f966659274f2276b1de65a26d11825896eed)
(br 97
(k 5 7 0x3546ad552b4745fa12588deed1262fe1641be458cde7f906e3)
(br 177
(k 7 12 0x5a8be48a5c4390d488c97794ab33fcb119659b3c4b8e9314eaaf8f34e9aa23aaf9fd2f7191d53ce39badc418916a91d9b8c17fa7c8e8d54883e21e6e7fafc4b89d434ed3552215cd543860accfa2449953e6e2ddc643)
(k 7 13 0x29265a5c3f9bcfb1135f99e5b89765dbc4bb8cff0973d6169d8b312f9112f5b3bcabd264615d063b50b20c15b94c9899c625c4badc3da7c8379dec7f8a50e27f4f99e25e82c34aaa3a9d35537598ff1fe9bc74a4cbe861aa355928e9fc3fa5e6795e463544bbfc49cdde74b19e25cf58489d689321ac469da4b9aa910f679906875b884c34849da3250e9d1dad51db375f8d11f56243))))))))))
(br 75
(br 81
(k 6 12 0x7f1844c8f58b9f664b94379867da0a4c992c5182ed18695129768ed7292ab31e68e91d6591d6288168986b518e619dab1)
(br 88
(k 6 10 0x34cd11020f4ea2fd2a24cca2dd6af509d3ecb5226755f9a664a6c768b53b63a4a8953b61e958f564b0c6a89f5b8d5186c77a8c77d9a2a5)
(br 90
(k 7 13 0x56ca7a1a5738c91937898fb98dbc61a2625297d24953bcae26c7db0d13719fe16330ad31d16e89b94b1bcc8bb7cfc878c38e9e62b70f1aae53cc65c772695bdca2aae959fea4a76eb23a212cb16ed1315023e51d4e8870baa53adaa3e61a2fdff4b)
(br 82
(k 6 9 0xe329e628f942df6c718e459069f1ded31ea6a8570f6e330937314e3355179e8d31c717264ed72adc169ee17e7e4fede3b4e356c80bdd0b4d92f27f0f27c75bfe1238d8ec3)
(br 91
(k 6 12 0x1292530d2d2c7204898b31699b9d4caed0a48f3b7da5da409f219501828c34267a9d12364ed2828999eb147c8a49031d43c9f0ca9118e83618a5cae2ed520a3ae2e4c89b3cddae5)
(k 7 15 0xe52644cb54699fe3d50f27e4ec4c31badda325133fd1d8b895274e984887bb4d54cafc21c76922b3848b389936cb0cb3e92ad108689a5e10cde4f8e38782b7b90b758f54ac49965b7cfc4dc3c3dbad7ec31aa254ed848be898577f8874d8ed6187d265a6c1132266d227e7a265d67d9cac51ea7d932c7))))))
(br 165
(br 99
(k 5 8 0x3fca516ef50c552962992fc7f97e9dbec8b1fe13c932fdea24d4b17)
(br 69
(k 5 9 0xcf136255464fa1a6ab04c513e72a02bf16a33dca196cf8e93e2d58a3dc65a7d6250ce534d7e4f)
(k 7 12 0x40477a945bbd44fbfc3d459ad4c1678c9212b37783e922931327da6c875f8a5106f54256ed31ea424ff3d42fac43d49eb56782f9179bbd4a289b9bc7440a0d095b89d1f2911fef3405dea30a377897d24adcdcef5b8d513c5987cff4f876a7485cdc614348fbfd7eeb07a1855b354a4b44ef5b8b36590964826daa8d9fc7da75623cd8a3ac9d9d67ab94629eb1d2472b3cd6af7)))
(k 7 12 0x1deb3202b72fc3f89967923182cf4d926618874057e395233cd015bb4c30d135a8b73552246ca7d253d2932f3fc3c5898634c6a9870f213015fa2c438fb1e6b5698871586e2cd198d90f3c916f709bbcd1b434c9405ea1ea650cb1b38e3a2c4fb7f89badd86a3)))))))))
(br 95
(br 91
(br 77
(k 5 7 0x3065995cd5c2c8a986898572d47cb0d2f3f12f0f1222cd2e14e96eb)
(br 79
(k 4 7 0x2fa773f24661c9d0f46c49d86eb)
(k 7 17 0x244359fc69a0c84875c3d011871b4362aa5a2c5a9663f8ae2d5628485884b85a0c8b13cb31064318c2c50630cc65710e6b9b89912361123091d6b1948b56a9273ac75cace52df0f86a5c2448d4ba1e378c345872ad469c5c7ab0d0258c4b9f276c9d0f1f2d3948871667f2268b8daa43e8b5196899f48ebacfe0d6971d2a9458eb22e1e2a50e2646f30d2230c84a5e029d)))
(br 79
(k 7 15 0x7aa4ed13b4fb13b7a8bb122c71eb239394c9d9f65aa4c4c893b44fb48acc3e98e8324e49c5d8f9639f5322750f2ec5dc34d5106c79d90f67c24086f5167094ba360ae86a36b35d92345a1c8d8b549885ad50931c8b41bfc918fb6392659a6c15d6a4e90b4b9162ec93a744ca0b0d46d66eb0b0e4c41c9d0f2a52e49e3656c9346d0f4589925dd6c3)
(br 84
(br 101
(k 5 8 0x8b1be58e4e831028d98e9116a9b3fc4a5376f9f693a36c304dd55ea989cb13)
(br 90
(k 6 9 0x12e4691d395024cbd440a1c409d295a362363a87b0c3e90f4765272a6c7a9f2749314663a9589522c43c4d76ff)
(k 7 13 0x16672bd54326294a6c8bbfc80a1e45b0c58c8d936b31a27db4dea1a27d93ab393887b444093aed0e272c5e2645ca5bedfe42d0112ec95550f61dec6187d395ea474f52ed8a1be7dcf5431374b25680d846f8e98e9a626e57454e8ed102913248b9da40aec76c3e5217d17216c38d89b63c8c638fd394a2bb6262463a1024ea1c3da5cb7a368b619133ec7b30dfe5d)))
(br 93
(br 89
(k 6 11 0x25c498f6951134a96a44d02328814b8ed12e814c9f445ce7394ed4a94b4ec4aa02f51ab134ca1c1f52e648954390b10f290ab0d4cbac2050d62840c252a91)
(k 7 13 0x8124c34a0c20d02469c4e93547488334dfe8983b20b217a8329028344dd6991a6899131aa4a8e28305a63a2c2647141a4650e26970474352a254e23ca4c8d7a83f9061c52632bd4e73a449bb441a64fa18c4ca0d131fe89a5dd6b111a19489b541fa561244e2e91))
(br 90
(br 114
(k 5 10 0x7fa6c34d0d3553649a3645d2c7c9632718a1f4954dc83409137f8816a9113561a97)
(k 7 14 0x13f3acb789da47093d4ffa59d6970da52c9e0f6359c4ef4b89d3fc9c9d8f5949873d5fe86c5452e22919f2535ea3d652df1d22c6df24d2746cd36189d21a6ab7cd34d8977f9113fc88d6d1f75cac9b96d6195b47d31758eb8996f2aa4a67aa4c9e130f106212d13d4c522d3a252f516689bac34a26ff1ea628fac34b8f91d71912938a42f5315371d))
(br 78
(k 7 13 0x1eac71fed326c769a2eb1a68b14342e3a3a50f4d8f549992df0cb489be87992264769d28e9fa3a91d7a9f427b0d0727041a6dd2688fb4352a1a5aa43461a4f1d7aa5c4d87f4f5d6498f58d8c304b4463a1fe5687d943f91c95a1f0d187236f8eb0693e9227f30c6fa3a95a1e23a4e4e30c9d85748d17c192685cac4090930d2fb496588a4e8bc7461c043fc3d2eb3)
(br 88
(br 111
(k 5 9 0x5151b31cfd3547e9ab0f226235863d4e94dc742e89b87a4cc9)
(k 7 14 0x46ce521289c3cc91a21ff09344e53b5d63d67e3b61e3ada63d58f151263a4e56987fc5cd18d8ff2658e2170d4dcff75d2c6a8bd3d43fa54264fe36a34c32450644c649caf53fc4ca450f1cad330d27270c33ad2a749171a31d12691255ea30c9926e30ceae95e87f1c49b091848c98b9167da3af56a846cdc4db54c77692f276ff1d28ea27173b5ca97))
(k 7 12 0x22a414d522e76a02bd22ac94a9a27f1863e936434d51fabd0f56ab252a68a5c324d5849f68bb0419c80a1c31a0c9360841a4c41a5680c2c869d66b4ba64629ea2e97a1349723e5d18a650ba5709793909698af239489945e6e12ac13a43e8ef4ba661a4363691))))))))
(br 101
(br 91
(k 7 14 0x9b3063fa0cc190eb3116f32b615cf318d8338e7685a56f70ca265064885bd0b59a26f5186ed38cb7bcd2e4aca5bcce330def2722620c41a5c3fa2c80a669e8c841916975ee1222e2e25d0576b1c4ec62cdc62b1c9d798f94a4d543486b46464ec4bc8ca5598c795937899870f0c622e26619671b)
(br 99
(k 7 13 0x1da72a449b3fc468fb37d8a1e4999891d809298ca94469013d4fd419c63cc719ec7d93248a0d2e11a82bd482c0446c644b8f74c8a2c512ea511a955192637c994daa43a88b528ed8a8931c63227c49a952a3e61a58c6fa7deab1)
(br 88
(k 6 14 0x79a1e9ca4e9333493acc9ca8c126275a31d4ac755a9398c8f23461e28df625592df0b248a32244fa13af51224aa95662351643d1943536cf0fa6890f12279295f628c79c3d0624f0937d929f)
(br 89
(br 141
(k 5 8 0xdf1be438fe2a4df05464678933b9463f90eb50fe8a92261a2ec9)
(br 106
(k 4 6 0x13e3350e9730c4fc3ca5)
(br 134
(k 6 9 0x871ea7da7c2d64ecf13e58df28587dc9cf997a5c7aa127da56f7212669ef0f09f668f97ab7c939eec3)
(k 7 11 0x12310e4b8913fd2c7ac9caba023da56df1e695bdc0aecd49d0f4b88749cc37b88144cc36f8573ecf742d473710e7784bcfeafa5cef938a51f2973be1e15248d8697294a3186996f96b26ef37bca425615b7ca33387b4bd0b3b8fb122812d4fe37c90bed0f4f84523a97a04769ea9f2169915f43cce41b0d2e9d))))
(br 84
(k 7 14 0x2643e9fc3f94a48a4cb591d0ceb56fa6c7c8f53ccf93ee52414f971879906f54089b6a94b1aa9390c80c4c32a4c48a8c8bb8d8a971264dd168d946256499317e92b8092b7cb7cf749c719ef0f4bd2ec320a24ce328c3eb0d2e2467d648f5468c94d89741a7ccf)
(br 90
(br 103
(k 5 8 0x3d47f14a992548710b4250e3d54a23460c74e53e92aa309e3be2a8b)
(br 127
(k 5 9 0x3e50e64a3aa330c8e98689a56858837db7c37946899871b1de8b)
(k 7 13 0x9b14626e964246f1f26ad7d131aa9b3f94b2bf2344c1fc9c2fc5e9e3cc848f36694a4dd2c51c9e5e4ac8cbccc30954dbe466986fb87a5ca78e53f9e628cc33cdee30e3e8711615d067990d42440b344ba961e38dee03b4bd8d4b939278d90b19b3925e8bc7546ef1a23165615cc314a61a8c7ca6e6e23af514ad1466521f6769eb671eb172232b4e81fd9a42e6246be4ef3ec95bd61a29636df)))
(k 7 11 0x246719f70f0fb1b216f71922047bc8482c0531b092b4d94d84b7d1f0ae4989492371a5c4db3c9f878b192658d06a5a1697939052031d3b5be2346193e8b194c98d884a52ef2968ebe50522ee53ec46bb546c1)))))))
(br 104
(br 134
(br 155
(k 5 9 0xf918a3dd3e3e61ec32d42d5057c92e37df64e5eecd1f24a562f51be87a16eb)
(br 173
(k 7 12 0xb78de67a0c7743c10c5ea0eaa33482a35762f4f545672a319a5151a4c9262f62a2ed2b7aac4414bb4c91a6091558a7c23446ce5061f466c449d87766c14e34f877212e320d2e27ceb49ad43287d5893e609295aa74718c34c92658c46aed464e860d447bc453ec5)
(k 7 12 0x28ceb16a2f59a8494b7ab7c5ab3c49d199dc3c629664e92f5d9be314eb2d5094f93b57cdf9593b8793b52d0933488d1494bd47cad466c545a89927cb5669c661c15062d4bb3144f9c6cd27687baca7b0cbf6d)))
(br 141
(k 7 19 0x8b33c951dcc32ecdf18a4a99e4ca7c1fc80c7d6e24479679be2ec46b04c519a62b8c494f84cadcc116ebd37c1485c648e82927d2892af90fc7ac14535ea7c9c71d0ef3dcf93ea9485bad3e4759e3e52b0f645a7d6e16224caef544d76b50fe334eb4f8775b90561c3c3fa3e4a95f1473b3ad3e1ec8b28d6e43d86e709f2a4a582a324dccf44d6ab305a97aef5197614a7d264529ad6e2f566d3)
(br 113
(k 7 16 0x14f2be9f29eef47c3d8bd18a58b345a9de164b14ba944194d668c18ac254658c66a0a58a5d6664c51963418d659a949dc256e39c669629f25d168989f0b34884f4191d4fa5d873f2122cd9a1c58630d09808a59cbdc218834b8b723a31522973344bbbc8c9f2875183fa5cb75989761c9c588b127d8658d670f08d799d27c88306e93a762fa5c87519622c5660ef46b14fd19a952c466ad53e1868d2d552bb)
(br 78
(k 7 13 0xb11d620c7c94ab51069bbedbe698a5424eb738f507134d023d5327d4bacc21d6a6691d23b390edaa9228eb35ce7b8b510e3357a1fd6683405bea30b36292a609093d56a3ec7ca22b53344bac4a90ee4a92237b068a2cc79a949116a879ba7c62845a5e4f3070f1826f4b94620d0e3d4a32953ec312227c7c9627d1167aa956a3d5f61fa54acc8722e1ecf)
(br 148
(br 64
(k 7 14 0x23a1fd2e50c6f419ee2aa836f8aa922bd3cddea33143dc7f0fabd2c52e28d221be97498e737d3252acc938878f8918487f1ad1faf96f23b27a2909889493bdeeb7082c9c41ad546459ee9c9f628dbe2de1ecf12e1c5624254a454f53156e1347125546c30ef5e897768974a98a25e0a2f5a647462bacdf41466be56abb)
(br 72
(k 6 11 0x3cc5997a7788352a5d0f0b34b99efb146e718a5eb4c2e8f72dc97304c35289916ea5629611065d668874a994629523156e3ed7a6f)
(k 7 14 0xbd0bb5ea3a28a0a7ca5c5da4c5aac4475ea30d8a438977690f66aa442582a695517477d34c18e96516e58966629259d174b2b05e60fab730cb38787d9943ba5e72a505ece4f35189367a1e1530f21ca3618f517a3d562972a4ef5da549194a314bd14aed9c8b7314ed798b322cb120aa98783e9e658a5c5bb4d7699)))
(br 155
(br 43
(k 6 13 0x20cc54b8ee1dd0e20dbea3066a04b14b8814894a43acc37a1ec30f551b3c6994d4ec69dbd2e2d53f4bd4f4ecd351adc588b74694a67aa45a84337d0629487306cd518f5498b5459869f)
(k 7 16 0xbd2c4418b107d32a4c7795b378ef34e5e434b8ef3e50e2d6163bc669bdce3ccb57b821a0d016fa8c19c8112edf498f94bcdf7b8e785acc418ee439467591d2050b379ee56cd33de5e87b0c2228c90c7abdd6a295826296628e162c526295869f05f0872712f3f22c79c3c2fb4eb644ca1a8d271ead385adc4c905294529ea5a99440a5443acd46878f544dbe1f45a96e879be5499516cf))
(br 89
(k 5 9 0x2d4a50555e9275291d5a99b492236d14f0feb54b8bb4c89952c4c6294b01)
(k 7 17 0x1f43e83b90eef21275a0d055e88d1959a212bd404f93f50508ac14a9ea1771f1bd013d49561a8c334995d90560a7c4b897749ea4f89f2a87d3d52ab124e545820fa41b057937d4d8e99e28dda4159a4a91d12a6796f093b57a2dc9f6191d58a94bca3247505608f942519a68b8c156529b09b08f3084b2dc51d55622b51764456a5e94ac5))))))))
(br 98
(br 128
(br 132
(k 4 4 0x234b8af49d23a4e966c9)
(br 111
(k 6 9 0x15f4751f14d29f11619116389da5cc951aa446d4a234e74f94663aec8293a63a22c113a828a5a769788a36b3)
(k 7 14 0x75bdce71e69f14a1368d39c975b97a2957625d520c75193e9723a528c751aec1954672aa488b34fa3cc51903370bd5198252bfc459054f9cb1b308519053e9caa91464159a9cadc8eb04c93793b13e909058dbfc469cb1315282a42f54cd3c4ba2257c74cbd4f9b8e728ceb4e875a5cbb27dfe27e36c3)))
(br 119
(br 90
(k 5 7 0x48427dea4be1290b244c43f92ebb7f927176ff84c4498a120eaff426231d)
(br 132
(k 6 11 0x38c9f27438c94add4a38c7fcbd464e89113b2f5987fb8d0d4f891274cd2963a9713a4fa1b0f27a7fa1ad3)
(k 7 13 0x7b8a95d96e4694b51c4438a52f514afd14652b048989f3250f918e99d9fe273613050f3a4fd9496113eff44e222ede69912e50cf35b85da5c91b9c6f4f9468b2de4844359279cf51159885a5ce70cea52a57658c979fe7190d8595b8ea5c46c8d4614628d76975bc5c126a913eb34b91a21a975197629592df)))
(br 137
(k 7 14 0x52a9ee74243fc995493660a12971fe485ea445d213645b7c7e9ea870ea37c7b4da5d524853d4457a1fa9752b0c97861a524eba4e528af525eeb4b84d8973554f1ff56430de2b8934b9433fbadbe4ae36b30b22d4a5424b36f8e316a594252e79aec3d48d26d4a0e29734d52c70fe8d92746e9e44474c5cfd4251938ceb3cc88ad67e22c9726e1e2f65eb7)
(br 155
(br 91
(k 6 11 0x11730c3cce35a8a338c8b2ce2e25d873f15b38d461bd66618c71473f79d3c5191628d869f2c63ae2e3ae42869cf2f1670f)
(br 99
(k 5 6 0x3ec7daf4df23a8a9eaa51369f1c64f8de1f49f07d2f9bd4626d26a9)
(br 105
(k 5 14 0x14f216ff1aa8e85f6190b7f8f55293a2a5366084a8653e97c9b51a5c27acc7fb9c2d5fe599dd0f)
(br 115
(k 4 7 0x414c30775989b4f916df2b64550b59bad1b)
(br 79
(k 7 13 0x9b0ce60dbe4ba360e2b545b0c2f936648df5aa4c3dd6a95bcc1f4be2d5c617d2a4451d3ba8c6196a30c4bdadee21de630c9328c9b7d8cd378a364acc7991151b044b98264bf48c882b0d4b3052e21d92a5)
(k 7 15 0x2d50b216b316a7da8c4c8e222d2f43c7d9bc7d5493a4d97a52c729d66f1d2475ef2f1f70f598f55288d4751730c21c911eb1d1eae5329296694f45dc73f29f5f0c11cb21328f586cbd469713623a9326c8eb8ccd8c1b2a1c7dc2d46ff11675a568d85a47749bacfd3ecf75993144490a227bc7475b2546df))))))
(br 74
(br 152
(k 6 11 0x1a34add27b88d79c4488b946f917759ef0d216436b23ce23151320bdb8ab2971e5be5369efd0e9919feb6a2e3fc9d324f72d62309)
(br 96
(k 5 11 0x469fa1ab61166128c8df4fa944f9d6b3274938f352a124152e4fa8c4ca0ab5)
(br 136
(k 6 9 0xf313ef70ccdf1861d451bdd663a57a30d7697176e70fa1c6ff30ce75da344a4e77f85d9e6ff2c2c3a284fbccf7668ff4a612b5)
(k 7 13 0xff3f475ce4324f3599655ac24cd18611b615299a5c44bc5473c34fd949718c8b374a047398e27c7f93e7b0bea33a471152d54b86712ea326c9d2ccf231c5ea8c9f378e720ac31f43dce2295ab0964a449c9aa1663fce36d5644ca960a43dd2728b3295fa2963225c871769f20454b5461b248ba952351))))
(br 56
(br 173
(k 7 12 0x21a9734c2f86f47cc59bed5618f55d85f2edc6a91269d048aa52e2d45db7c9cbde1a23a97335c64ea8c48891a6472a8e1a22d0247482a450f3cd3a6a8a371adc908bb4747db0d09304b76a9095acc32ece78690971a7c45c51926a92edea2659a8497ac7)
(br 96
(k 4 6 0xd2ff42486a44eb23a9d)
(k 7 15 0x25c4ba651d03f9d52e1d625d870d39532b319232532829f6738de9f22220b0d31ce54c8d26aadc4b966812c28d8c94a5ea46e7624cc3256970bb414be1da8c8899282a7dfe14388bfe6230c2fbfd1b4a63a39ca8c159aa90c388a3a6a8d54447d474cd549469d0e33cd3e25c71a8c4f933055ba344388d186f72454637d6630d3a28d8e2656ebd2fab28849d4811b49d596521035122ee921f2182a3ab5)))
(br 89
(k 0 0 0x0)
(br 173
(br 59
(k 7 13 0xbb132b52f4a525e30cbb7a8bb6f9ce45d6f291866997a5d8bb4f82693e992f45ba45470d05f485194254a5b97ad513e39ceb5ba74b59f693a2e49e12e317a5d96ec713e3ac75b0d4a304df122a35d8c310294bd48eb9d1921eeb5a90d2957a2d475b0c75c5d6e3b)
(br 53
(k 6 14 0xb71be295762656e2353e8101f25c4bb4d526082ed2e4d9fc84a7cc35297a45d6ed509f5a97a48d6f0d1215a89f5489f5ba741524faecb7918991769f1ed867992625da63b09f7989b69926c7)
(k 7 12 0x304910be25d7625d6e1f7113d4a52431d4fa044c8992a5022c25f5c52247582c70c33a50225e422a5222a42fa8cbd186b7888817e891294b560b8c298b7888a57d92151a745b921445292756a22cf755cd325f792d69f28d865851123b210bf0d2daf31c6e5a7895b0ca3304936f8c11eeb5246129b)))
(k 7 11 0x25d2147c98861468fb4896152af46391d3ed466fb048a8fd3b8189f546bb12e6387bd0d4b4ec4cb1d3625cfd1029900a9118ef73eaa426449946a93069e295f6086971bc8d61a7c3ce9e38e2e6197638c6b26d2e264c373adc7f921828c913281306522363ab5)))))))))
(br 89
(br 128
(k 6 11 0x2a4bb2749184ba75d63de1e3de36c31116694a4c9116197627c95b0cc14e84ec1636df23a2f53a64c248d8abced0f48e12e3)
(br 122
(br 119
(k 5 8 0xd52c2b5236c91ec94b4c5d89d5a89922ed56492369cc4b0a2e8e92976a446696b21)
(br 137
(k 5 9 0xed414748d34c8bb16ad3678d35b8c32c5bf292c2938436f97b7589969a74d52bf1b)
(br 74
(k 6 11 0x948cf19a9f30cd5a48cd2d4c93f467b4ec219c7f20adf1aa8dcac5ab4ea28113e34cc96a8d50aac98693b311aa37df661ac41f669b3c3fa5e524f8cd86a361fd3a91)
(br 141
(k 3 4 0x1fca78cd5a9869f)
(br 182
(k 6 11 0x12f0918b9598ad842d6528689f6adc4979865ad4494a0a8ec8448891868b725cdf1a70d3487a204cd244b1a2951176b16a894923454e86fbacfe83)
(k 7 12 0x1042ec7db4d4a1956a2049166ca48296a698fd61a7455d9e4ed3e3f5bf0d27e1fdbe4f96ed50fe1fd3e275bee916a3360a7c9621bc589fced4bc5da4e2d5a6cf23af71e669ade525bd611f727247392a49716ecd1ee75b0d3a31255e1723217172b2246527ccbe1a2ec3356264865549329710269addab49))))))
(br 134
(br 97
(k 5 8 0x38d0b4bc91c3c8fa1eeb16b1b16e4e53e87bdc758979ca5648e1e4153edf)
(k 7 16 0x1ca8289f4ad3c5ebec1d4fa748879ee7f0fa5e9629737c3ea7c4f9a45e8f9609d24ca1d2a3243ebe469ca56a122c12f53a4edab0912e5bcfb91a160978793e64a5549296ef849be9b1f2354889aaf95a858902f9848978b92912af96fa0a1c517425c653cb742495b7dee24f393dc6fcac912770f7db3427cc7c450b4a56a4acbb47e2e21e5da2f0524e95c446aca5be3549dca612eb))
(br 116
(k 7 16 0x10525d7a60a2adf1ab1717a8ea7a8ac246f93eb50a35e92a27e5aa5ceb43c82b7c87b3cd34e939476520fe97454d32a5aa28dc69b13112b093ec73c5d7a26c9ba556a35473aeccf2dd3233cbb54a1c424ed4a9051f67922ed34e9ca912de4fdc658d2644c954ddbe24dd637e36c3)
(br 140
(k 7 14 0x474aabf46997b1128a3dd6a66965102b5295da2c745595fa42d3b39e2a2f4c172cdc938eb0ca2568b115aa3a6694a44c2f52e7dcbc89b0c5db9d1d7692737c6fcecb1bedfb290ca37d363348a8eb329621c5368110e61aa4335627786a209e52e3bd4a5b53e0c937a1e973bc5db7c9f4ab541c5f69b96e778f33ee4e3bd175d9437b84bd8e1ee31de52e171b)
(br 152
(k 7 15 0xf917a7296a21c77a5d2a4555224ce3112ca9cc2d171a65ec743b6aa5856a186679659bc4491bf48796af94a8b53b54a9d2228589522ea6cac4abcc88d553b451ca3e47ca556a33cef3ad176983ebe51564c6c8784d99a4e9d67f20c61c3d2e8f911779111f30f4acbb6f8c94fb547296a4fd1b3dc7dc3e6e425113f49d335dee3)
(br 136
(k 5 11 0xb515f43cdf4b9ce355925aa6c38d3e4256d44cfe44d9f4313a15e5244daa9b9c6ef19e61946a9)
(br 170
(k 5 9 0x204912a466be4e5186fd45460c24859f23e5fa544b176a1349)
(k 7 13 0x38923292b24be72848f994e448f881456b2a5a8b710816a91313a91829ca769131eec37ed443f62e849293cc8bc1461bf4ed42502415aa25cc930ccf588cd41461a44e52c466bb4fda892944c89c5471c24eb60d24488bb1d73952d451ce4fdd661d260a4bc9ba36718f393d262a534ed2ca3365276cf612526a24e5091da73a13497e8ed2d5cb61)))))))))
(br 113
(br 77
(k 7 16 0x8b08b20b5f91ad69b9f6b18b54c4c1056a52c45aba67e48d437ba5c7721e8716225d6ab787fa7a6e77a3e3ed0919ab11293cd5f608c164a5c60bbe7e7ba8c6a8716196219d929f0849aa58d873f4b87d51adc4e6c625d1653d464f89512e351071128c4fbed5225d6ec7)
(k 7 16 0x2f4770a584a2ea7aec1f42fa95825499a4241ad4384a9484a8c3d8c258ad47fc5d769724cf71465894a458de8b8a9122a322df6624b184b1c6393a5a9527b9633dc419773f2c62c67e5dbfc0fdf70f1166f4b87749b0c50d1552a2e868a5669aa649175e93a548cd3e56a49bbc308ff8485d8b8ff30c973ed524e926870a519a8fa4687c2438b0d764156a4ec64bfd629f))
(br 116
(br 77
(k 7 14 0xc1252868bd7fa5d1f2628ea02e7246ef12a355295a952d337c434a37393f18344e7e6995d2e4745abfd29434a36fb0c5aa7ca584ea1ad3212a337d624f9522a482a8d7acf27213d395e9864ba2a6f8914c4768c337d0669c4469a8ccf2227fa76fb5493ec71de8685eca49ca74d59f8445299fa5e572266b4b8c307e974549963929246c74361e1add6b7)
(br 84
(k 5 9 0x48b1c769a6bb083379162b9ce438833ed2ec304caedfe9b892698cab5)
(k 7 16 0x8d3e9ea488ca1da8337d763f479bd463a44c12f4eb4b884a5c933ada61bc41a2c318713b52b20cbe2edfe37a5cdf6199e25c3fa0ce71e6bb33d3eb11020ea913ae0a468799f46fbac3485f5d8dec3186849fb015e9eaa320a27cd31a6975890e28d7a9d2222220ee4e59e3277bfc95c6c58c3494995766085512ebb2347fa7d862c5a6b5)))
(br 125
(k 4 7 0x13733cd510b4b93ec32424ad773fc9f54a76c7)
(br 119
(br 77
(k 6 15 0x3fe127ab4c246799f57a305153350d3dccf849daa327ca5946679ee274f54a50d8494b76adc4fb24519a65e49f7f8d33d53a48c88b4c93106a38687113f0d6aad44b9da4c49f3556aa91aadf)
(k 7 15 0xff17a8ba5c24dfe529ea4550d2024eaf6124c62e25dda555be34d9e4e476a44f3213016683350684d543ebcd6aa30df27298b34b0a22cf30451b9d6a6a8df52a7c2352e3fdce3b517132536128bbfc60ca42c8673e8d681529310b24be1a3ea049892e6515d6a11c9328cf313279bfd3ebb1262d4ed1eadf5d92ea9))
(k 7 14 0x1467b9be9727d23076a5d4a2349795f76a5d3a4cadc7b8df0f723a1ac33552eb10df2626f8fabda46475ee9727d8606a37d469763aa46a8c721a91a8d864cb2432a1a9593e42cb1b7c43a2c33a8cf727d8608d255469727d92b509724663aa4a3618875a99ed3)))))))))))))
(br 80
(br 67
(br 144
(br 130
(k 7 15 0x6ac9cadce4a90ba970ebac8533e8537a944759ea5c9fc5f96b450ba8920262be45cb0458d3e54caf9f73748dca276524dd9287873d3c93a96fb182df9cc34619ea5c89f43c61ce61a8d14e39c6f9ec51a9d86528d5195631ec51c6d6622c45873854a5724e4f343d6acd2c254563a1aae7f880a2eeb2e45cb94f93ce7e9189fd3cadbec7fc5e734d)
(br 134
(k 6 8 0x13117eff26ed516a5998240d232d67dcde1e2d46296a75266721aaf53fccd3055b291de728c52b4cd948a72fdfec9)
(br 122
(k 5 10 0x5b8a9a04ff9e9013cd3a15d5af90bfa9b543e4d57998d9c8fb1f6bf3555a3559b291376aab317)
(k 7 12 0x56a12a6a8af94642753f8093e8c9d24655a52ca7be50f49d1917eaaa1ee921f29a690f3cd7930d1717e2762e7b89d79c04878d34dcaaca498d369e43ef22fdbef99eb546a99226e98b54c94e88bb54f9568d52627d8c584be489c8c2dcd325c89e25ab179e8a52d4f916a649729d1d648d7e52a345152e8794675ab69ae51e63246a987019ea8acd))))
(br 143
(br 130
(k 6 11 0x2a6a19e6324f351c9c5f8bf598c6718c93950151c6c6345c9c2e52969fa7c91bce7a30d238c927355511f2f351652f71063ecf964a02df0b39d9594ee7b0f)
(br 134
(k 6 12 0x27ad53e5392169da73192a32927aaa8a37fa3270a2e3d652c9296555d6618c36f8c981afc8da8aa8a7254652e72a61fe770f15143e7a52e7723)
(k 7 13 0x7bb34b51e45c9ee4fc5f8bf87b549eb0ca2b9e52ed1aa355daa2b94879ca9cba4544e53dd3f648a3253037d90ba58e5918ff18664ca672f52523b5224f9fe45c91b85ca4a4c529ae56493d3161f09206629827698d2362b5ca49dab4d15a6a9c67fcf4aaa7aed9890f27e73a473d2129ed565213af529ae59cbe44e509465ca668c93fc9d48d397a91939e8b01)))
(br 139
(k 7 13 0x2a4394a54158a27592a715acb0eb8287f529da5c662b72364666e22e62bf0e543592434fd948c1395da4fe0ae707ea073d2a34d1a7458ca1a4349ea1ac951437ab4f3948979d8eb21a4dd531b37e62d51fa1aa4fdea86ca484a073117f37648fd2333f21a7eb7e724dd4f80b0c3a5013b4f58d9fa434f5949374e6630b)
(br 148
(br 121
(k 5 10 0xf51097aa324fe0a4fdda7b13d40d552b5eaa6a1e4f60af921ed5)
(br 132
(k 6 10 0x6fc8cd30753161a39d237e8e77689d7aa4446e7a24f0d334fd3b4e79d8fd9fc3c28c869ed665f982102fd24ea1c3586335cec9)
(br 100
(k 6 9 0x9717efb29c8699a8cb7c4c94e49c69d4df66f9ec53d0d4c87f538f77d9bed5127385fa384b32fdf63edc62fdd63dd13435eac31be314d53edfae7)
(br 86
(k 6 15 0x10d11932c599390b7b87bace1e8d8e1519174f057a9955859ce3d4a333df2529136ab7c6f92e2fd16990933e5966a9662757e4d99efb19ad1136294f5555f2248972fcb36a9ceed)
(br 135
(k 7 15 0x18d6a96af9384619d6adaa62d5033ee721867bdacf92734f1c2fb40e6e53ca7cc6463ed4f9dc3461b341beaa564e79d94fa68852ea739f26f9e8e916a3350a60cf67eed12729f3b48e1a49c61d3c67b7e7a4dd3b768cf66c1430c9dbb4fb34d66315523dc7f3856e4c57efd)
(k 7 13 0x923048630cb228cde76c9c9b1da6fc0c6fa0a6694a7086576854bf4c51facd0deed918fd2fce78d8a2bf45cb361617e7699a629ab271f66f9064ebf4eb1ab038688694f619a23559a1bddb271da6190d5fc0c304d576c6eaa9108546c7ccf43aa75ea27e48a760a50c60b7c818c530e4efb554619f6d313ae71f27d986245ee819d7371eea7cee1a16661a049518652a44e1668c33a46fc8c5bc35fb39))))))
(br 140
(br 133
(k 5 7 0x14d2a2f721a2b6367bcc45360a569ca86ce4a2a633f)
(br 121
(k 4 7 0xa68f782ae474a0482b8cff24ed5)
(br 118
(k 5 9 0x4f44fcdc518728c327cc5438d8a35c91b262f79bc8c5ccae2fdce49c4bcc5ab3b)
(k 7 13 0xc521a9b872c6c810df519094bc34e3918efa68ad29669c344fb35fec92a674a0253cdf73b542e91b668c54dc7dc8e1a1f47b425cae106fa796a57d867393b6f8f746c9cd94b2d3d452fac29459e93d3f6a6b2dacbca9f4d29f3b1eed19b88d1fa58df69db7c7d98f74a5c1952230d3e64bac4fe724367aa2bdc5390d5a9f6e593832ba501384e33ec9e91a49cb94f99ef737e4705))))
(br 141
(br 156
(k 6 12 0x1526185330f47053e491bd482c342b2afc14f54e8ff27e40eaaf5a695a2aaf5668aca1ea5c167a5461b4f1de585651cb451459e99a85abe2969b711ce39d3a37d1a7f3060a5244e9fcc140e0379)
(br 130
(k 6 10 0xa7a7ce51459bd243f50a9d9512a3594ed52a58a59fb4f146c32d4ed919516f8e916661a7ca8b24acb964f3d)
(br 158
(k 5 8 0x4dc2a2ed3261a1db317ea03230a9d2d6939e62ff)
(br 132
(k 5 12 0x13b0f532646738c53d5555e4e521efd38d037c923265db311ca546629fa0345)
(k 7 14 0x4dc9bd4491ba44fbe47ccec4e86aa7cbc986c92749bab5ea6682696b4d29ead5adca68ce73dd511cf0b0d37cd3c27e1664dae1a3fc9d8f938646698e187d3c4fa1ec32176b7e94d21675cdc2cd5a72a8630d3f23172e776cc47290b2df4d4edfa669274ed231aa64dae1b4924627430b5491b34fd146b7a78ffb58fd40d323e50b5ad86515bf01)))))
(br 145
(br 113
(k 4 7 0x8b20a9f2726f5bcef2730f0fe77a1f27)
(br 132
(k 5 7 0x4ec7c8f91ea49df6c986973312ae5349998a8745)
(br 128
(k 5 9 0x4147e8bf4e9729bb0c81972a1a769ba92a9a0b4f)
(br 134
(k 6 12 0x52c56b7cc90aea495954549aa89d1d351304df568ed0ff631f2c14f89d304fd64c9c49d92d31515644bbecd393b94a888d26cbbd7ddaac8b72e5c230d93031866686195c7f33e6215e770f)
(k 7 13 0xcd2fa3be72fd4f4515ea7299a30ca28d19cbe5657ea9a144f97693964a742a651e558637df6145a2812e443e7a6694f3dd0f1861456a7dce4a9d0d3a14e9d32939a4a7649c5a8b54ece68a5ec93bdc7dce66e524879f666ce57305)))))
(br 147
(br 132
(k 5 7 0xf913a395f23e4b938e762e4bf7fcf452d0f7c8f5799db31)
(k 7 15 0xfb1372ab531a74d7a9373edfb310c3b19a63453737d4ba994f2aa769f3452e22fec669cc468ce6164c4a5a86b1a734d1ab5f2a669dac56aaa28d92df1397cb45fe354ed28af93247dce6770d139297317c9e70f263132a2546aa545ca7c9512be58d5f5553ba89632a21f5beb27cc3457df2a8c4e7a3f4619f69d146b91be30df637eab0d1026f9d65cc4ca8c3e7305))
(k 3 5 0x769fb3b1a6ff2730b)))))))))
(br 158
(br 81
(br 111
(k 6 12 0x4ed2145cb887119552908ed2b5f24cca43793230d1a39c7095ea23251784916324ad7bc344a53b42632186589f29f95464c264e52e2e5349fd4cfb90bfc4991a619629d162b9)
(br 103
(k 7 16 0x1092964a64649e0a45e6ef51eb0113a4247293c7f3e8854d922b31caa9334cb19ac919a4dd0940dea72ac484b04948e58b91976ab47089323a7d50c3e9218e9e7297a99656ad42f87f3cd9a17dfe15d22bb)
(br 123
(k 7 12 0x30c919ec938c391a9c9d8cb34c9da5e534f1863d902698b194970b0cb52e4869725f53cbc538c3304629725aa9cdf3f18a3151b8292f919a6b71066986f3cc8353c7c8fa3693a4648da6315f6305927f)
(br 91
(k 6 10 0xed2648d0f6418463b8a745cbe20e3ed30a747dea7492241602c321a20b0d7a90280a36415c6bb0868c34ed6ce33888d3ace10ee915386f0de3ce2f5b0ee9b122e39b972c5)
(br 75
(k 7 13 0x10664c24d3304538979dc891fd2630cf6334d3589294c9948b8715886f61889499299b95c418cb3ccc9378c9729761e680b34e532cbb3f9a68124215cfb848c97285f698b5315363250620d76ff18215c9f9bc379dc379947d668c94d862a4d22e3)
(br 63
(k 6 13 0xe1154cd11abb2ccb519664ac43347d249c699204eb1a6b9162424fb668b14d899609d621441ac5055cb9c5d9d693)
(br 83
(br 47
(k 6 12 0x154c322ccb2ecc946c27855214de56cb1264ee24d1622cf665162234de4491622cf61f13239592548ed5a976491194dc3e91855938bb1632746dfe49cd39787d9ee7e3cc7b8f95c1f52642922b9)
(k 7 13 0x82a0c9924c6330c599925c8fd629371588cd4d0348d86554e9324f3246fd9388d18a5ca44abb24f3232e5af883172629931d17262c1462be5179f9bc40926324e53b97613c919e627593271f681cfcdf2f075b14e92cc8db2cfb3ccde23446aecc9418c33dc7c40916335063e8c331527102573b85c9445cb84f33d82346ca5a369dc9cb1963939d6330569f94b9394cde1ec8db0cb92ecc6ff))
(k 5 7 0x711a6619d71f143b78c38dbfc9b1d62b59a335924a5866f))))))))
(br 93
(br 68
(k 6 10 0x10523a3960a61ba4fd186f923a3d4c337cbe324f94154e14e66accada48eb334c3245070d23a7e9027294348cd339cbf538e5a4a271b15b2f8a625d86358bf4662657de640517698a52648d20506ff)
(br 113
(k 6 11 0x1273f98a971f35f23a476128da427eb9c86a4274ad425d3b7f8a7978ee8f94d3cd3f1908b2d5174847ec6cfe53d3e8fc8c9191f5bd574fe3648dfb0507e98b4f2b32730d2e12d2f30d3f0f)
(br 127
(k 7 12 0x11313b41506326961ede6a727e9d8df4996346d86e734c9591734f0922cd310869a0ca71272b1ac82c4cf39fa5c34d26359163d4a61547ab4d1341b3c2990525de66199273a7cbc96384a2e46da648626bf)
(br 141
(k 7 12 0x45d1d1a634cfe8f9794248ec5d7e34d4b5b85cc8d054fbd45894f21f3b8e8b530e0a2fcc394ba445c59c8deadf23258e464ee1eacbb48b8beb5aae4a6c629d8640e76e72d63969a3b4f59494330cb38294f8ba273f)
(br 92
(k 7 12 0xf521a7aac4879ea3d603590e78ba7667a021a673a95d22c4acc8dea1cb3979c74409d66f9e6749ea3d54b29296939528c91d13f1943e7e476b2ed18639cbf1d69f43e7e3b5161da8c9ec8ba15ca30d8305)
(br 134
(k 7 13 0x15909214f1d2c4bef50425ba447ab341968693ab28fa2eeb1ce6f92ec3256234759f4d317ccd19a48986654a8e714573d0cc343cd3ad8cd13eb31cf0334cc353e2c4686534cb13acbe848656688d488a76187c8e9232c309326b22a92334c552f8b721eed1f2c94890f2475915487ca46345d862c59a571452d5173b5091f5d63e4eb3a58639d9a81)
(br 148
(k 7 13 0x73a9c7aa55491d67a99a3e6122107b29e7f22eb61ec8b0f699538b52b4853888cbb4cd4acfc7a98a8295284d644988b2554a22d32551237a9fa569092333f21f597685abd4ad588c3669130aaacc8cac98b0f4fd19528fd37d9257116829a64bc699ec458da4a95d4a8485f0f6a739c64919528aa573e87b24c97758c52b4996692466927849a6242f9464f3414eb3358a3f5053add21f57e81)
(k 5 11 0x768a5424853b6f2e9212bf3143ae3a84a336327e7e9da66acd21))))))))
(br 105
(br 103
(k 6 9 0x15456521749eea523a476362c50245d3a24dfee51e6385ca44ad4709727f9094dc34bc89b7b91f849299098b44c93818b72ccbf0fa5f9ec5fa4e4ef5)
(br 91
(k 7 14 0x13c258eb8b9e68510a8d264359dc258a52d6722fc53c5f2d5ea5f9ad0a29d1756e9622e97bad4f2731359a067f16f8b86b8493217d86970d53d69a2d5c229481434ad2d4a916ad5948577c9594a5e644e2e832be13dc24052f2068da3e6310a4eca44eb8586434e14a61248d6a7b)
(br 123
(k 6 14 0x29cf90e21f9661e6489ac31a4c2f1e68b538af2f1867d8649c279cbd4e5f0d65291a4c8c62fc7c8f9dd0f1d63556a18d726498252d264b8eb295667f)
(br 75
(k 7 14 0x7b979fec32b47f10a1ed867da12bf1f218cf62b54ac50ff10a646a8a526d8a588e12451744c9b5f8d5314c922efd1072714f0361cfc7a95a529622458664861c3497c764e30dd6394c331613591522657e2658a648c556a244cacc3f4c552932c1)
(br 115
(k 6 10 0xb5426524ca6cb3206c38a5c5d293e67e2526b18a8b978838f932a70d55c98a3a56a45899499827f)
(br 127
(k 4 4 0x15b23649df69325e54e3e9b)
(br 59
(k 5 7 0x2d4c320435885468c64c9fc5990a618e558955469331f)
(br 63
(k 6 11 0x1330318a14a6b408429ad1a2e506226d540cc631532a70c9538eb408ae3dacc289f6169c24ca6c8192ba5a2e93)
(k 7 22 0x14b04f2f93f759ac408fa4a8618b31d234992c4bf395013cd0a648c3548c54893f274555a8a51e60853f40ae42c9e68d1cab11624e65e9fad48e9aa4283f12d0258afd16a71162246a98a449929127e5ca2cbe2a49e2c62f9f7035dc8bd2c4ea5f275fa4c3ed26429ec2d684c7461c8cf9a689318a819487b709329b09909ea7358852a4913daccb885794932af8e98b8f57c95352c27987173ce3e83)))))))))
(br 117
(br 79
(k 6 10 0x11916ad51870d46c40b84618d530ced958931661f46e4f0503e29cfe4991647606385073b23a13d72a29196acbc499925f8bf1270561bfc4ec8b5c9fef3)
(br 95
(k 6 14 0x1362e4f62eaaa46922648952e4adbb4c74304096427a45011ed4e319be4750143d164bb0c212e73f84b20a949ed4f1325e2c6764650f24653031da1fd624b8ba1fd0264986b3)
(br 100
(k 3 5 0x9312e355ceb32b49b)
(br 96
(k 4 6 0x2e46a9ce7b8feb30d635517234feb7)
(br 91
(k 5 8 0x1aa6b43c9b0d67b1dc61848b0d030de6b1ee7ea72d68b9da87a127f)
(k 7 16 0x20c62a4c5cb9c5c9dcf715245905488851c28110a799eca520a548f6931be8b628a912670916c52956a588d52c4a56691923a4e8429d26f489073f2331f10a4150680bfd86a70ff6296224cf72747fa9d8656a5c434299e70562906669627f2323b849c49ca4de52b0cb16f99a7b8712a4b786f8fb0cdf04337b354e3dd2e3facc529269b))))))
(br 111
(br 127
(k 5 10 0xe719658d7264a0c48a7e4ea1245962932c693a56c30fd2c4ad45c4c379ce1bd871b)
(br 139
(k 5 8 0x3a494bf490a62669fb011667499f3913f425fac912ea5a372b)
(br 92
(k 5 13 0x10d1db1910f3ddaa2e99e43d4a58ca44e652e7272e11ce9f2528cced01)
(br 157
(k 6 11 0x4644acae3d562265ce548852b4a57cca42958a5696a608f55f9361ad66d509b22d6229d1a49d1349a7449a3ea78933d501b88cf2869f406071b)
(br 130
(k 6 13 0x9ba4d2320cb327ca2a027b9011dc973292320c37a5d3ac32a69b124326468c89d869018db844a4caa52365989d41a024fbd48d9aa3d6522a71b354fdb891b54e7f13)
(br 124
(k 6 12 0x14a32dfa2fdeb290cf5988b5f9822155b0d12a4a5fa30dea56a742629143c994057e52894a74995995a49d8230d92d5)
(k 7 14 0x1210912b5c2609930d0b3769d2529ce908a57ac6c54927869557aa4253632d514d4c5fa2361a9d0ed294b1324ca3dc7ecacae4e86517e5912452bf47eb170a49d196a87124ef531436c6436916465ee3567efd1eae9b88c9262aca130f16681a3e49a86a7d5c598f76a94361c9c7ace61a3ec95bd4e9908f50852458653926d51743db84c4b3c8cb255329)))))))
(br 75
(br 123
(k 7 14 0xa521ec30c6485276589b5982f6185f29e98a969dc3c52ab4a9a7684b24989eae527e645a852b247dc3d0120d861e681cbd276593e7b192598cb335da2cd270872313f431970361923304ad2cdf64745bca61291192488ed2949798c21a02319ec83618f35a84f1fd66a72c64bd0f9d8b34d93f93a972b)
(br 135
(k 7 11 0x10cb50fe2ddda9b3ec24d665b96a2c4b74dc2476a0a3d93e6494f6aa44658412ddaa3ecb73b66ea51da73b3448c62a3b8339cae58c8332c8b44c5fc0cfb49b0c749534dd5b44d033a6523ede626cb330e4630e0ae3)
(br 129
(k 6 11 0x18a9f26d3f13ebf17e4dc61cfc394c635afcae1ea6b4fe0c5a8835b96218d7e7f1821f5372b5012457e17d8641a4c47491628636196230c915fa9c4d996a794e4ed3ee3)
(br 165
(k 7 13 0x58c918a59387f9d936434e72fd7c354424483e936b322c6596348a4cde29d372fd3c6695f07e1a1bdaaa9a6e4ecae9f2125bcbe4252218d36bf04ed34e139c5abce3a8294d8cabe3562e426a73f14e0be93629360857eff)
(br 69
(k 4 6 0x11d71a0c9794d90a7ca715a30d3ebf)
(br 171
(k 6 11 0xff1e658dfe42486ced2930cffafb24b53565ed3e5f9ff371c2a8a1a1fd2989c14739fe79a9aaa9553ce3a8291d414ff898bf4162f3f)
(br 177
(k 7 14 0x474b5cdd394acfb4a49b9293ecf3bd8fba19293fcf3afa33211da41519252fb253619f8ed355822ddca3cd5f8487d9eae52de41c24c1868c92de7a9f47ab34bf1f2c34e96b06f91d3c94cfc599263950286a7c91afe6e3cc7f57d3b718c914ec520a106124eb0c61afdff27)
(br 33
(k 6 12 0x5fa9c65d3c5bbb43d5aa3b61a53e6e71d44bca7448b0491a56c30e38cc24618e518721a9a4e325830c3538d73725e8beace3899e6a1909958848e354ebec92d493c14949da74c67273f)
(k 7 11 0x12cc3126598965acc648dc67fb94378e35286f61b04868c33793e5f9c67fc2453a9e8e92b829da30d093b63215d7e26df73f14a379867187dc8c5fc4cf329ee37287b1f6cd30d3a38c9098647427533cc8287fa994f45d3a54c8cd7c8ec5e6e71c4e7f7b)))))))))
(br 69
(br 97
(k 5 10 0x38c4769a4c9c20df1b828f7919052150387a7c9091d1269f12c9181a3687afc77)
(br 123
(k 5 8 0x2147a8d55ca7c5ca4c0fe2fb5572a719e53b2c2e53e3b8912769f1c2e53cd4ec51c2ad)
(br 135
(k 5 10 0x40ca91729b23a53d311ed4a488209534f5e4ed5c8e384a7c44dda489f684afce7)
(br 159
(k 6 14 0x27cfb0ed8c89f9b8de3fa0ab92b481a4c4891d46d3ec509f66b9c6a8c58ca6c82a36c11c217c49c86c64753645c852a626bf)
(k 7 13 0x4f2a53726e3a59e45cfe7fa9c538a72f92629dfe9f1fee71fe24d6fa188629c9389ac629d1791afc0e29b58c10d367f23a97b8c5f172934f8a7cbc27a7c474f52449f6299a5c97d135391d27c13d3e569f458a024fae4394d63fa6c3e51a3553e915f853c8c931015c922bf1234fbec79c659f03)))))
(br 63
(br 95
(k 6 12 0x14c58e96932dc70acc5a9cf1323639495c25133e859c352946dc232c7da4cb72cc7b4889324573270e55c9f63e996258d62e60248c0c9d9264ca6c26dda989f624d1b26e1224d72235230f)
(br 77
(k 6 11 0xcd16ae331476ae4728cd76952525f6cf15215cf325ee387905a58cf918cf7dbdcff18ae70c51dab93ed3f03)
(br 73
(k 6 11 0x324fb12243d72cb0fa3856a5298249c93c3d722cd5281b3c5abfc384a521eb946d05938b57fa7ce7)
(br 89
(k 7 12 0x14b196b7334a58f61ecb7304cbb1bdcb78cf3de9e7e9c31b14b20d4e23665a9e0a1dc3ba9c6f918b78788119ea53856a3252925295c3d2f8492f19a97a9c3e9829f7dc9c5c92233c6e5fd2f2c2b519f0913efb938cd24eb9244a520c6387cec8d8ed1dab787a4713)
(br 79
(k 6 10 0x46cf349c6694f197032586a8a58dc8cfb939ac9d825ae45738e1e7b83e96aa195cb92964e8310f3dd9a46ce318479b55015292229436a55727b196158d62d5e68d9c6ff)
(k 7 20 0x6f29f2352ce743c31a364ca2e13a81a36a720717919233cdf6879ce54b1429c9962ad4b1105739fe489ca474768f691405036a9237ba1eb910f0c6a75ba0c589f612d6a73b34468e1236a52458a41b244e91790ac62f8913a50649cd6c11c2669221bca7a3681c8c849330f2d56e52dfe43cb541b2c2d51718e4646e0a32e1ecf))))))
(br 123
(br 79
(k 6 13 0x465372033b54c5ad362b856598813583ea14a91b50613cf61ed224d11997a3a798fb82cfc33566629015b95a48d053b4e154982fd10a488f6a5)
(k 7 17 0x32cf31861aa4a50ac3204992196e5a9ac468c346c48a764f3798c30cde2396a2074b48d0f46c9e214b5539ec5c8915b9921ed9661a0c2f91952d2343c9e9b1064d8f6b306f1aa4f6185492782b55195c96a9317223e6324cb3388d5298c3186c54293a334c55a9dc5b8373b8a18c191bb4992970916652e8654a46434d8b52a41f5729127526cf))
(k 7 13 0x295ca215224c88d2053e6b2dc1c522631dc5a9095b9867b08912337102b95f8ee17cb9678c14f89153a4c2e4cf264e14f8b93a49953a0c7c8ed72a1e30d224c8309224756a511aa993853e3b848c8798cc3b795c5ab8d6e9b))))))))))
(br 130
(br 148
(br 118
(k 6 10 0xcf2eb0f123550bba2a562fe86cd92743d9e4fd455b9ec1bd229fa5637d764dd3f87b0c246365d4a8cfe1e53dfae7)
(br 126
(k 6 12 0x4743ea5430e313dccb618a353a764748dd169e7dd2430d92a29451ef518e8df5dc646f8ff336c214932c5)
(br 125
(k 5 8 0x1d47bbd4c53a5490c32e4915d6722872764a570d)
(br 102
(k 6 11 0xb3063428e33d67229cf56ab0c6f9eecf18613a7b539bec90fa2a30d595490db615a8a96f97568a0430ce75d8bb5a8f5b28bb3468a990a7758d17b9e6a5)
(br 134
(k 7 15 0x37c545ea1ecadbd686305865c9fe605f32723a30eabd0e4eeb172649538ebdc24dd67c9ef0f2af2b26e1f32743ed63d5a2a7cec53cff43d861ef4f539321eb271730f5a9d630453a74c0ad5bf3916a4764349)
(k 7 14 0x16af55145f8bf759e67ad54e924239e727c9e63dd937d10a18a5fbaca8c9d1b2e9497b99646d2743d3713b6517e8fa1e4723e8cbdc7fb2ca1ce58655485d24aa8a96aa3260d44ce9d28ce347c9ce8c92774d14215eaa8ce69e32254672a7bd4c52eb195a91b12ea51eab5315a31d))))))
(br 156
(br 126
(k 6 11 0x1531f63858e37d3a7f8bb89c9d0f18e7c945275864c96f538c7276c53a5f72321687cac56c50dc379538c730ea1d2442ba4c561c748e9d2619ce5361717)
(br 139
(k 6 9 0x1451d2a8d350d1d69f96f2edbec3236868e9a6a570b0fe2ed9a95b9c9f9d2679fe53eaeb390b3acc5ac8ff316a31d)
(br 142
(k 7 15 0xde4f99eb939c52b04316862ecc73ac75dfd3e31d9e2edfe31d193a4b71eec503e31cf7a588b4192ea518f1339e9ea7236146639bc3f26eb72329739c31cde4b921739828ce1c718977aa93959f8e738ceb7f94918f8518e5c94af531442aed0d4f8bdaa349434c187b0c2e502759c246c81275ea3ce32226921868da76e7172bb3ae1ab5)
(br 134
(k 6 11 0x514af9c654dee2ee17215350f4ec554bb28787618c32a3552edbe2447bb0c5ca7c937d951a7c9c27d862ccbb6f8a8bd4cda7c6c3ee16adabf2b)
(br 78
(k 6 14 0xb90aa19a8d33d7223522a712e4dd1b48d134ad2739cde2561e3d5fec30afbd54d2e64233e46fb21e0eeb329e3655646df22658572749eab5)
(br 70
(k 6 12 0x28c29ce73293e63863a9d657fb0c31d4e24b14810515393e4dae4bcaec618f51eae963836b14b71bebb40890b0c7aaedfe3a57921e32e3690d3d72315f74d)
(br 102
(k 7 14 0x324f63fc485c7792e53e5e5cea713f10b1b328f771a1e1ece77f8e3638551753ec30c5329fe3d58edf032accc9314a56fa045d98a40a6439e42879d67f93f959799388b4acb0aec85d163638e32b52323dcf6464a585921619cefb)
(k 7 11 0x236952f2c50c33ed2a6291b7acfcbc98c93949bc8c56faec385fe7187763972a51ea3d4eb2aa3154b5314a75ae28cc6d0243d194ac61c6ce5638aac6d217f91b485c66d12a1ed4a4897246dd618e8da9480b845abfceb244da4d))))))))
(br 144
(br 149
(k 6 11 0xf5334938f37f8b928aa1c74cdbca9c5498957eca526b65152e12453ae57663b0c1f63a3dcb5c34cda28f9a6ad43cd8e42d2e435eefb12e3fdea799eed1)
(br 155
(k 7 13 0x2b67a92717ec333c53bac64bfefa404e5a2945609729d24e7f90f7590f5c89f7ac34554a24fd922e93f4694a2ab272349b2b2566aaa92988093f7d594b5d56b62cc7fa7c6ac068a39e32cd2b650c13b15aa4050a6097b1272996bad88166b5442e7468b06aa214b8b042164e4d98a60d66ca49c939aaa73fe8a14eb720255edec1d0e931d)
(br 145
(k 4 5 0x16f534b95647da3a7caab45)
(br 159
(br 78
(k 5 10 0x2b71d5147d8a9759fe39d9b493143369e3362f010e2b928a2dce539d45a7ab755202c1)
(k 7 14 0x14f525feac8a72aadf45dd614d496192753ce38c880bfc8cc9c72d3d595c8bb1ff013968b4d1617a97257e925650156d7352571b29013ec63bce9a30c5389f5997653d8e531167f56eaa5c471d3473d56321ea7fa7c739d6bb29a7a9ab01a2b342dcc1a794f8b83fafaa298950eb62cea36b31253e16a8d948096f79d369250d8a53cadd44a8d0dea2254956c7f983595ea7cd3eaa39cf33d559305a31d))
(k 6 9 0xf52a7551f31d29e556a6e52eca99531ed833ed57ad88112ed519a9d538eb3dcbb28ca6c747bd657343)))))
(br 140
(k 7 15 0x2f6fd2931b37c37cb88dfb2c6c75bdea2546968ea9a3347bc74a4c04205fa86b968b3714e5198e6fc7caa8a9baea2808fd18952571b5c755328a8ed366e2ecdf8fcfcb887fd8c61c6cc723e76cfd3bc692359448c34d514db8cdce52875359c72cecaf97d6497672cfc5346acedd6799ef1da88ff44d532f2689da6fcec7e93ba89da8fcfeaa13eeb384a89a31d14e435d27f9fabb0fd5396a7db968b27)
(br 142
(br 168
(k 6 12 0x3d4a354846dad6359555a494b43cf786979a98a7c357945dca3f5a33b2b6a793bbc94faa9553dd863d5a327)
(k 7 13 0x52c68b1aac8abc2ce1296c18d94b7b94b7ecdc3a61628d6e70a563845acadee385d62ae8d9ee31cbf9bd25fb4516a8d8a5adf1b9ba3e919497ed0c075c2d4374cdeb23ad4f45e025acb53440a672dac70e1f02594b2d3cd165cacc5e8b37a4a3f3f2ae4fd873849fd6c5ed4e8b9a270d1468a2efda4cecb28a51ca604a561ba49fa96a1d3c40b46b327))
(k 7 12 0x1ea48987274ec3edca5d85cbb485972e98d8e54add7593dc5c4a1d544eb9553938489f6708bb72c9ccd9191f8b86fc6c4eeab273ad1724ee59bd449d97f9387f959c6adade7bbe4aaa1e5c5515154b3366e50e4749))))))
(br 118
(br 140
(br 155
(k 6 12 0x6ad44a8d24938b9a94c32e491a88df4ed2f98a1765276fd15a759fa30659a373b2a3275de1e3ade74d07922ca5cfd0f3f69252e631d)
(br 141
(k 6 9 0xb928c6f95a729ee2b4b1ae4a35dcc415c93d4d9e1bcd52c54e4c5ce4c56f3b13fa69532e343aaca427e9a70a7f0b)
(br 148
(k 6 11 0xc33543adaa5287124e75b54b5a8ad2546631d1aaba97387c342eca53564e4fe1e545fa49e9e5458d98d34a8a9a634748f36ad464e6351755)
(k 7 13 0x30ca3212eb47d233dca68bf9dc9c7bd0c5557f3f057244c35d93b759be1d4546ca852d45db964e4bdee54d632cc2ce92a6cbd1f87c349d81d4b5bad44a58ead25453bb2a62b093f25e425767992f87ad493d9445a969ab92766f8df276eb3967e534529869737e4e5445bcee1ed5))))
(br 148
(br 125
(k 5 9 0xa533c9f97e3b9ce67ab49fcacf3175868c333e9b0f)
(br 155
(k 6 12 0x2445ac3d2b39ea21365450a45b56b38524e799d69f9498793f95d34afa5e17d7eac8a93bce125f51878c115ad50de87b0cf393d54524eb43ce96a96a7aad263662274c122eab1d1aafd)
(br 135
(k 7 15 0x852a35b47c5d8bf6a9097c9959795167893a995393d543bd09646aa8f9d31d09b1337b24f23386ab6917549d2f27751aa93b8ed249dbf4556a22dcbb346d34f2b249ce95265e8daa34d29a31b1d17f4da49a33f)
(k 7 16 0x10928a8489d93c7481ab475aec30e4e8184d875a2b0ccf186a54894f354f9568c329ef95d9e629b45958bb2a62ed7f0914e67c9c6f99e56c6ca2bde8654c67955a9c9cf7a489b244a52e68d94ad59dc8d3f1d62b56a42891d24df4c44769298bac37e631ba2a123542d62691c0c6f89d77a3f1b17e77c245dd3eaa5246fa6ccd424d521561255fa54438ced234bc5fc261ae7))))
(br 152
(br 125
(k 5 11 0x9d2a212f232bf2f17ead28e4e49e568bc3458ce593a06f906ad1646fd)
(br 155
(k 6 15 0x56c2ce53cc4e8a71825f99661a5e4e459515be06354fd545ef2318633c38a9cb3918a72de762b6171b15181cbca28ad17ee56b5fa79c4c86c5c354e59f98d8d8e15551b22dfb1d)
(br 115
(k 5 11 0x46d09b093226d5b0d355550d52b6362e6071d0ef8dbe447636fd)
(k 7 13 0x14d23f2f21b0b03a4d8bea6be4a1a1670c74a891a4d879424c13964e3844ad46061fc67b2c7aa3aa723aef057678ea4ca7e362cc65ac4a7234c112e95a3ac34e8b524ecb166c3305aa0ea1461272d34c1584d52071d5cc8c7a90b15a5dc8ca5cad17868b11cb0d5c8e56a8c3246d5195fa394fd1fad58e8df13e5d98727b28973d4728df619d67a9038ea76aabf))))
(br 142
(br 155
(k 6 12 0x12f550a519769395459390b54d137e87914f6955c799c33f2af45182fd7b8b72d7573a61e43d0b3f5162dca72e2bf75d2477879e364ea29ca8b93f42d1628a85d25693d5ee515d759)
(br 135
(k 5 9 0x2a25c87b2e5c279d248695b30681d56a2305f2435d254e933b1513551faaab25ca933f)
(br 172
(k 4 6 0x171173274bca5b3c81c5c5162ee7)
(br 115
(k 6 9 0x1d53fa89d2a4cad2f1d25b87d3ae1a40ceb3a5aa3a5035c97f8dcec8494517286a8b3b4ad6fa49d317)
(k 7 11 0x1091ab4919acb0cf32982b9136ad3e44d89f5cc349dbd433ca9caca9c9d3ba48f57c9434ec6acacd12570da88329f30d2a2679d2849869d0ead5aaafcb891baa91b21b452e6125545cd0d675e44359e5fced2b1532f2aa52b46a215385dc56556c5c903869457094b79cbc13ebb93d0cc9ceca9cae9323)))))
(k 7 19 0x11a45ea23968670a3f3b1ca274bba4963749eb2f12fa58f717351386468dcaca8870c8d4b0be595c243d733b93ade859991d70b3e45cc8e6e0e55c986aa95570c9e5e5552339d0f55e3e8b9091551c2c3286b91d261d264642df6a58bfac9f3272de48c75c2cf993cdc8190b3e64f2f2465464e3edee75cac2e3279195137cf99ba571b13b5f9097390991c7c8fa6e97c5e8b0d246fd)))))
(br 126
(br 148
(br 132
(k 6 12 0x50cc298a4a8c92c72b2ecb1d46870d1df2f2874d4fc50d3b6493f959855dbd4544b1d0eea48d0fa68e7becc47d87ca572398a3b45)
(br 76
(k 6 13 0x4c54930a3fc64a04b1355ea7c8d5a496386aa22ecc6c3e634d2a2668cd8698a30dd220493c34d52c5eb652c637df669a3648cf55d9239c95b45)
(br 139
(k 6 10 0x17527e325f69194f9bbd4bab8473a72709eb1d18630cb72a481918e7a498a47633451194de868d9a6ff)
(br 125
(k 6 10 0x2c4c52ccbf192ad1ea49d925fa5631e1ec308318f377a94598a6c629276a94539ca76194d64a44595864ed394c59658d275fa8ae113932d2e5989b638c95385542dbea5)
(br 111
(k 6 12 0x165ea6294f14ebb988bb4ae860fab12a4f935676655619cc8c9893986b9c7aa0624c8186cdc3a875628ada28cd6ac64919539ba76436730f)
(br 167
(k 7 12 0x1eac715acb314a9304b1a16389ea54aec4b95f69a32879319191d255cec31023254a434a4c75aa3555250c6192a61499c2a72a258d0f27f710e387b849fd8487a5ebbb2887a329bd9487cc569354f58e93743d194bcb1aaf31a69f4ca9ceaf8e90b3314f5b8aecad3be462ce3345)
(k 6 10 0x30992295771924e95cdc95b4c4ad2f57ca4c6da627ea1c74a1aecc98c93f4e50d73963918ca9c3312633f1c298a4f494e61ec3)))))))
(br 140
(br 139
(k 5 11 0x3a4ef0e52c55fa2aa2b08e9a6cdc40677232de86a8a80ce4ba94d6aa1b2f)
(br 157
(k 7 12 0x1c6a527e878a750ce7a8a9e53d8e9bc749fa1e639556f91d536a2c918e6f8e33ecdfa8b5420463ac4c110a3ab24fa2352242453982639127d528589f43ec770a49d1b53cdfa188b26cdf6ad943551ba791d849bf01)
(k 7 11 0x193272ab314dcafa72546e255663231c69ba367494514a77cc4c94dc71ce6474d1866893f48c345c6595fe63ce471cc6e29b8ff27e91a6ee306d52ba69b1d27243592555aa2050108b619a2e33ec52ba69b2f)))
(br 152
(br 142
(k 6 11 0x43d3b18ee1292555c255537a69839d949a89f452e9aa79379d9373349d38dc2a732a555a65e4a7d5d434e52f5464653d4d4bce1878e373b0c53eaaa4aa248ce34dc49a6a76d1)
(br 166
(k 7 16 0x4b95787977233e4ff0e526465b1d3721e778e1729229d1a672b54e391923186bf4dcef16f0f386365fca71f7494de5e46dff6f4ac30cd529487b84e3396463965e7fd4458c8b4e6464e48b50d2f7d9a3a59279b967a89a648d378d92395c2c9b871b0c5be36abd3d0991a762f2a7c8e5f01)
(k 7 15 0x1449f133010bf91a26868fb162618a7d56a6b3a1b23be9534344689561e56be5f6d65adfe5ad754365e27e76e111b2d72744ea61cb0d46ce31c75591a77712ea46c7294b38cd54deaa396725c6c323b78384b1dbe8b2343dee435fe2f3452937d635395565e113a2aaabec8d371332f85a76f9)))
(br 156
(k 7 16 0x2c69a56e5efb29a68cdc61945275be778a2bd4619f2a89cb55288c5554e5a1816a74e53dd52536022c54d29acd3d49168c8cb2a766f955544e5919234bd459b8a2cbd014ac5169c4c4bcd189a9a54e76a7a4f0f276708a93853b538f52e2e718f0f6184fc8cff4dd0f68c74b093b3fe9a3a4b4c2d518ec5c42e9a9d9ce30d277c8f91f72797a2f0d)
(br 134
(k 6 11 0x59453469b865697a764de4e594e33dd6f4eee2f925f0912317e69b86562654d3fe6f5110f25f4f0c33065e9da8afb0fb709f30993a2f49)
(br 142
(k 7 14 0x15130d09236849c263d2c70cbc594bb5fa7e545492aa5fb851797b4caaa9653d099792f5262ec922e1ab4997b9d0f29a3d4a8d365f2314e56d49546aa27481b8c8bb544fc6dce688a8d3cef9191b122ad9ef4929351344d587cec3a6aa849f2187493e592556462b73b53e1f2716e5260258a8a6094914f31cbfa4885809eae12933b53949459451c36928a516c6a6d262e2aa7527745335a337)
(k 4 6 0x4bd172a31b1f270a368b9f72b)))))))
(br 142
(br 139
(k 7 14 0x4fd291ab312372b2d24fd3114b21808b5296125e5ca355d2e732aaca9a20359203515a46ad250d9794fa29491cae9386722b3092a31b9590d2cf1f9dd2ca78814352f354e975969041819d7512774b56c9dd15ca16b4d2fb49206809834584c64bea8a30aada9ce72934575881294e13fc74a52869feeb9c8679dc9ca4ca696f7a94a72a72531d6c10d3779ca739d7458d8f52fb490e780d164337)
(br 132
(br 148
(k 5 9 0x2a287ab30d5356934d451c2544cdba9825d4bf306862d4e7a2a9b55)
(br 98
(k 4 7 0x50cd12765e5f268d552130a4298290d1559)
(br 102
(k 5 9 0x30c9ddd59d0efaaaa248ce7a19232e6023ceb2851de9d99e7b9ce3fde6a50f33be86b5)
(br 82
(k 6 13 0x30b3f5544664e91a8a48ceb3bcc797d34a59192e46529ac75665e9fbcc3a65ecf1d24645898e409f474c04ebbd8d1114ba1c65119428b1d2239592525f33b1e63cda633e469d9932b)
(k 7 15 0xe91d21c646739d49197e73a149d9c34507153692292bf324e7538c7ad90d419c640d963e4e743ef240d72204a18fa20eb3232762464f0f0b95665ed3515d250c27ced274fd49385453a632e51028194d0ea4fc77408857cd54388f94ea8a60d247787153502204b13a9f260c343892f1d73b3cd03193e865ac4329d5364fc7cd358629a526a281085722fca4a751b38dc2b5)))))
(br 104
(k 7 12 0xff23e534f63a8b127d5a60bace315a4898a146c51f5864dd0f0ca751973b26f291c6f32054af92aa4844bbac9156986296739fca5a4467a2c619829724f1f52ba431b3440c3dafeea34dd20a5208b795952a710283a59214e51b918acba4948b78dd345a91b5bce66ef5)
(br 97
(br 112
(k 6 9 0x292b52e4c510256c5fcdc37a6ea76289d59bac899665558a43e1af91ee4e66e91aa24feaaf528a545495160701)
(br 148
(k 6 12 0x16e2deaab5274d328ac50e33121e47c9bafdd67190f7c92143d0373c342d5ee73a071914f56e7e5f9fe486aa31a4e54fac85abeacaaac8485bde6ef517e485274e4a59b9718c9cee9)
(br 166
(k 6 14 0x3150f17f370ff46d1f6294b010531773126f398d84eada5e81a7ea8bd4e32564feaa22ca318a51c9e6e54d0387be49f8a952519939559091f52a1a469eae9)
(k 7 15 0x5449fcc490d0c698a38da1f3747c9bc9c8da4f2b1f33911b28d4f2fe6e8189769a1f590c59f8f524eff9ba3e4fe324850349d7e214cd73a1e32ce31c6c50caa531c9c8eba89ee07140bacf938cf75a91a3ddab0d13e4da3e24e8dcdcbf10b21465aa5261a46ba43552e8d95281c049c96b1ef4f1bcff1ee9f9b8f79191b5f8bf81bd4eb71))))
(br 90
(br 122
(k 6 17 0x27e2ab3b59d434bd2b56e9652d4d5cccf69d44959519dda5230a53854e3fd0677cc4aac8459c5d54b4fa5af229647392ab2905195c81a6a522b5899094d989ad5967337)
(br 134
(k 7 12 0x511954f96f3b30f2912624dde39c5b93ef7126ef4d8710ee9b3e8a3272e53bce37f8d5275d6750e2515391ef3b2d74d4a5723bca6ad2a493b9b8f794dadd63ac95ca59a8113926dde515ee7294d1a6ef75ac434e1e7fa36f9)
(k 7 14 0x40cf72fceb1623dd9e3ad9a1957f490f76793e452921957e6693929b196449f62927aaa04989b4778b9082cf34ccda4929aaaa41445cb843cdaa60ae270d24fa1032e4eba4b55751ab2119739514ca53cba8f3409c2609f440a62a29c267996323849d1446593a8162b94569c6989025344a5136797f492733110271d55c22145ba6329196e31a660a753648498a6dfe4e4609f460d55794c54af9)))
(br 69
(br 181
(k 6 12 0xb4cfcb48c770cbc34cf327e424a53b7b9d68dcdca79297b9d71911b9ba7e979033ae762465270afc3154ee70c53053e639a6315770f)
(k 7 13 0x46c529ea4ed778d9ee316072314991aaa75a26d30c717f1b3ae862fda64bd8b371d6819ef190bf2ee7666b9c818f748555978f785a2638479c0d3f1e6f74a63244c859e69dbdc699d27b8a9679df219b87a9decf2f2a9ade9da8b03918512eaa8ced4521660cdce14a63625c658d5629829f272c734c62aee1e2ec66ca5cf4f))
(br 83
(br 188
(k 7 13 0x49d21525453545c5c27c91b3dc79be54a4ed4d2e31b7a8a96ac8c718f58d8f9939497ba72c917227323555ea4e9452158a4c5aad3256e524e2444ba95d2758977f9ee34c973acf780885315f2514c555531335013adc24065f37063b15c249dd24dd511034538dca6ac649c94546d393a676e7)
(br 149
(k 4 6 0x1270be93b4c8d85f9fa5e7fcdce7)
(br 123
(k 5 10 0x9895b93a3ed325249ce10df294ee9e3ae7e2cd3f3727e516d694c6523)
(br 162
(k 6 9 0x27470b4d4d2df4b24e72c64237014669a9d8eb70cdc429d26ab9c90a468c863a94cd678e570919949cf4f)
(k 7 12 0x52c52c84cd2ec52e5e2c64689a7e3e67694c0c90a6eeb29634dca6160649ce42067298aa23cccf90893cdc2069ed339dca4e63252494a93814e4a4acb21749853d4a6b9449ce5c21a651cdd234c43950a2ea9b4929a52d55f2410fa53c71988818c8817488546c35b4cbb0e2c92fc89c8dea2042eae4eb2458a17c72a44b96a99aa9)))))
(br 122
(k 5 10 0x5d527544add2c973dce52962de4e67a5ed32625da0697a4e90c8c638977b9ca4a64337)
(k 7 15 0x4d9d48d292566ea4a68a2ee42a527426d6e58972d519e40949818d57b84e94a759087554c04a293621451c9c972edde3bdc621469b5575515ee8190f739fe3fd1b0d02ad555aa28753cd4af928649d7116751486922dc819927fd44d350e620ea3ca92b98c9490b79ba32a1dc5214edd21a6e95d459b3e8ae50678b127d0b6520755568cb525cae1)))))))))
(br 134
(br 156
(br 124
(k 6 11 0xfb1a69dc6cdf0a74ac6fd6d1fa695ba9a52c304ea52c393a3eff0637a8454e8f5948ea168c3186750ea9f4aa44619ee9da5e87a629b)
(k 7 15 0x2368bcdcfb43c25e951d6b5618eb4d8caa8b1742c87aece75c8455159a7fac42a9a67b885986b517295334e74187592ab9564cd87862916e71ced35d8b916f551f6345955bbd4bb1a61be63d447db4d725bb14ad1868ba54749510f6935cad4ea30c5db34aa9162b5eef54c8ad0dacd2d5632915a315224c5363d4fb668f7206f539d86315be3962ec9))
(br 162
(br 124
(k 5 10 0xaca772b38d315bd2f18252cd39589130d76b7c9c5dac6aa89f2972b1eabbb2c6c48986f7)
(k 7 15 0x5f3d51b424e51967da6c5fbac3ece5a897f98cdc8f9871519d9870991856dbc95c7e5e33cc3858eb187098b92b49c46d277a899729c6739df232beff1a291923849098cceeca42517212212bb2b5d217dca959c62e5df231a649e464be2f5f0f5568b926dca3ae57372ff19a6ac498a3e4ee562767da47511be619f69d15ad319624a9e568eb4cb964e2e30b4ed233be361cb234ece33ae063fc7fcae12e1))
(br 144
(br 148
(k 6 12 0x10f3ec7a8d5738b53d5235d8e7959f63d55a55593431f67fa9e564eb2e68666d244ac93ab6a2a18834ac3a8b1569b6ca1d6fa15af53acff1eb4f30f591aacdaa86d64a921f58337)
(k 7 11 0xef3d46f9de818d57a8c52c4d58596554d5f73cc4a6cac2bea5c9e62ff2aa526ca297654c899565652aac32ab4f6a9552fa526caaa99b5f648b7a17311f7433259e132e942485bbcfb3969b2f13e5a9caaa856aaa95e0c6329f5f6a8cd648b7d64acd247ad565e594cf2b6c94bdff37))
(br 148
(br 132
(k 7 13 0xf92fefb2cb532aa7098a43cbe90fc0a5eae308c73dc77c3d9a586065d9532ed0f162a9d564e1ef0f48cb1d4c5d99ae7a8cec499752ca73d8d27648e75d8fb959231a35b12aa73bc77a4ebfaad0c3e9765aa1e8b9550f564d8d51a195f43e5f4d)
(br 135
(k 6 13 0x163a6927a78f995cc4604e11eecd12727b287bd4d83a88b4d4e9ea49872a6546b7274c4c2d654fa68c31decd3855153eab370e9a6a932f2a23accd5a883245a225d2740df65469f3b)
(k 7 17 0xa19d2df4ec1bb456b1374c4baced5aaa9775126ec31f274919498c36a8f51627099a61cdd492d73b29a3a5aa91aa9551be4c96a7d93a69bd46fa4458b347d9be69b855a29d531f677a747db4c6ab059248cf91322d4ea7917f51132c134c74b0d77271430ea6aa46aa50ce75dbac3a8d5498f6ba86a8d37ad45271628cb355a13b1f731604c116769b2c9d92f72772b)))
(br 140
(k 7 14 0x59497c9d0343ca7c6d372c73b2cb532e34b0fb938a79638d24ee1426ca1c48fc6d6f58eeb4925e4ddc243c56b866369236625614c487ad6125c491b850bb4d3447e761652d4d19dc9dfe858e13a4e543e5f550e94a845207235c461bfd0b45daa254d543e9b51)
(br 152
(br 139
(k 4 6 0x55d4f544e326f0b29b09)
(br 133
(k 5 12 0x77c8ce74dc594b2da69ec0a923e69b271de6349993a9b4b13e569ce7fd44a5ac6eb1aa64bdd2b)
(k 7 20 0xc92df6338cb79df0f1632c7097d9591c233d7668d3c7a9ca5c986709c74d524ef918d1122f9a987a9f74d53e5e3ecb4d4dff2729a72d2c53ce5384c337cfb919cf031926a94f778a5a9af54242d6e2afb0c48a5448d4df27086b81909729d6246f971909738e79dc6cafa46759c2739fe9790f9dcac2c47dc0cd5918e57fd44848afc9e5ef7)))
(k 7 13 0xfb2b72329653ce1a8963ad91b3955121eeb3de3e24643df309302fb93cec104c334e4eff42cb28b2d349b4ece17c94f859ce30dfe5955591cdcb28e53250b1aa3955350ede85d3419d94b2aec61d564e4263f2f26e8fa5f17)))))))
(br 102
(br 132
(k 4 8 0xc912a2772762543316472924721)
(k 7 15 0x22e71a566f98687c846aa434522f3926e30e462ca1c6e25929ad15892342c6ac5d92355325453f46cf715a1e49d3de4e556068dc8c102a393a061bc81aacde5253453425d0679c8d0253d93299c937166d54e60223693a8618dab2325eff45c6a8d5a2afa36aca1f4815966f2926e20652b52a2fb90bd4e108dce46555459c045696645d6b490f20d56627d6a95708a737dab19))
(br 122
(br 166
(br 132
(k 5 9 0x813e45898650df649da63ce46a2aab290e24a9de12a729f2a724701296ef8d88d34cbf3ed8f31)
(br 148
(k 7 12 0x3255509b9f7392ec69d564f0b24e49e6e95a8622cd39c881a2c8c2e93f75c5c3f8c94c52b514a7ce5a6325399193150eab1b1921e6463ec3cc8e4e4591775854b25554ae367d0571ab5b5152f93a0651636ad)
(k 7 17 0xc34dd2f52c61c8cdf1a62ecd317f0b939be8b8d31be2b51651cdd7947d4b0fa6f97929eb137d6554cc3b78c30af4f80c8c2b939b2aa28fcec2b8bb779374fc2caf84f9ba17171465f9a6ff8d9031a65f92a18e6e5e6771b42c649cb17638a28fb9398d55295ab31)))
(br 86
(k 7 14 0x4bc9b9fe2d65f5503d5f55b4be4e604c395b7dcfc52d3d2f90a364ec9bc9c5ac97d3cb59ba472146eab2916214fcedc57d2272f1216f96b5594d44356463565e3fe2e44c8d8592a5be5aa2f23132d318efb94d148ba470124e91a3627e8307a5ab164dcdeaa55459643374065e31c9d81883083beb5441b85291a701a2cc44a5be648e12645d5a89b1c5f6133292368b39)
(k 7 11 0x3e4978b72a5aa13280be480b5517a28afcbc97bccffb2c844a8a393849092550f6aa1fe99a29276a8a2b5553312562fb552c365247592c2a2be4aab56624ac63bccff0753febe79b543a99e79be517908c318eb12d4e11d21d6ca3edab2b1f26a9c2911621c44925ce1b29aaf31a63ed9d9390334c90a0ce9aadf652385550d13aca6729d)))
(br 114
(k 7 13 0x8dd3d2329a70c5ca69aa8f94d538b2ab44e8a73edc246dfe4dd35f25362f31246e92d68b9f61f69b3acb94e8ff1334f2d45f4bec5daa45d63455693f1f691a0279cc45d8ff3686a3fcfb56a948b97e87bac53c7d9b5495898a6aae69b2105ca2f3f3e52314a5ca924ecbe9a9592f274469d34d4ae8a0b72e45cbac9b588912945fb2d922748fa6df34d98c24a284ed17a2b555a1f59319)
(k 7 12 0xc33149d2b4c693a3cc93a574b28a56c8d5543e9ae90b515a9143c5153ac32969ba6cc44eaa237c69bfca79beb9246c390a061bf1b2066f9823e53a2955a2e4c3a6c868a27430c8d98a074daac04959f22b49395a4da8af9a6ca418e6196a7d2c74514a8d2a69a2b47f8795c9be61d360319)))))))))))
(br 75
(br 134
(br 157
(br 123
(k 5 10 0x1273bc2935f93ae69cb2465d2c40d2b97a9efb1468e93e95c145b8c70f)
(br 113
(k 6 12 0x3ec2ed03739f729415111ff192af1714f739f277c745a8538a35abfce58c909232b5778a77dc9cbda4f23)
(br 129
(k 6 12 0x9f08d2c69262a6ebf344518b56286b0ae835f9fc5685f20d375f97a395463d58e9310f489fa7390f758bf7aaec5aa6c4d8c924e9118ae11f70915a9b2ee5e0fe4dc8ca8c652f4469ea7)
(br 135
(k 6 11 0xd116ebf08613c431dacc1da6c318ef394eb1d6ed344b1bed679718e31e4664ea75b13e32d6632c9f0fe424c6b3488c115ab170859a33094389f75a4c7699a739dec5887599d6bb)
(br 117
(k 5 9 0xa32cc629635d8c651bfc629fc2ce322cdce82a7c45bbc21509358333f84ca9c7f418e52ecc6bf)
(br 147
(k 7 14 0x3e5431ea7c8f93d6a2465053d44b17dca5e5232cd3aa72967f9433d57e4a4b0bd4e1394fd91a3309151247091629d7a982314afca4bb7cad48ea129c9234e49bca5f2d106393e65d8d23418a759926126ff2132f51bec688f5518d13f870d7c870d7532dd7e2b4bf3ecb597bb42fc432c7231db4b4e8b56096327abf2ec554aaa9d5bb18bd5dc64a48b39ed2e12ef)
(k 7 13 0x1fe46476c8cc93d4fb2a28c9ce16719555debb84d8c3d6c7153f44995f64a6e2fced91a0a0de3262e8e8e74fc2476c54ff518fd19b2341577571fa3b458cfdafa6e7fc56625e42cd0953b565d8f549c565e8ba222bea765cbb1da5d8a7a8c24e5918b294f093d63b4b)))))))
(br 149
(br 127
(k 6 12 0x394af9512be82cf449ce543b18c92134318cfbc9c9c30ec6c9b7ca188361a1231bac286a9a0d4e58d734bd2624eb74b20a24e96bb)
(br 117
(k 5 9 0x4dc3fb4ce70fe7ba122ed7e425a7292869c9a7112724861e4f8bb5fc14498e73fa6e6fa8b17)
(k 7 14 0x48c6f8a1a472f1a75f1eedf7aa1e1635150c63314b3166d38490b0a73fa0c23314711be5d98cb36682d5f272951769f7091bd8c6f8bf14edf3dc7bc3d0615876921af97f4b43e465b5ab1ac87bdd0b5987f17afb2fda69b0b53ed37c789318c82acc84b4ebe14e859ca849f6915f93d4261f270de14f2f2fcbd2dda64f92f5d874a7c31afcbb939be18b632ee1ec3)))
(br 139
(k 6 12 0xc33fc8eb94fb0dfa1aae4e697151373ee52a5939176c397bf458c97b9cbf25f19a191d3034d52697092a2564a6d2e7a94aae2af3184c8c2b345545294549cd2d5b42e6eaba12eb)
(br 135
(k 7 12 0x1391073118fa88a9a451d608eb56e7aa5ad658e63270a59f682d8d73b5a0610eb3166c317e3158630dd693a984358eb7370a9a6d27598b310d862b89b819035d8fb293091f6c349953adcbca89da1374f3b63a6f9272ed86668bd2cc26c76c5e5c3f94f7c94f77dbc77b8ca5971255f271aee62544df3b6b62df094f484bb4d130e5f23)
(br 145
(br 129
(k 6 11 0x13ca4afc65b7c58a7c20d7e2dd963858a2d5367f09b384b2cbcdf2fd5a3145fd45222f4e74185f64a9c21d3da79734f9732cb0930e5ebb)
(br 132
(k 6 12 0x27d6f1da6a97a3d69a2c67f38d3e67d7f2c69f1f2bf5d9711634d21dca534a5be5933156c9392752c5dd8eca31a8ea9ca9dfc61b2ede2423963b4d23b49adcbc53ec65359222c7aaee8729)
(br 126
(k 6 14 0x56448a4ea8cf52f14e26c60d3c993ec5eb7dc25444dd5d9a515552764e4a5eaad151669ea619c69f15134e9e22d86608e393aec60aaec913798a32245f6e5)
(br 111
(k 4 6 0x324a88bd45d3c45a1cc1116c3)
(br 114
(k 4 8 0x1c2f539c1664fa444f1ee4efb196ed)
(br 147
(k 7 17 0x53c5fb44c31961f5a25fbb45db8c5d97e2fd86e90bf977455669e58696b3979a489f5ee6e9496fa18b2a9af509a953141bd4e53edeadcdc988d1a6cbec63e5793ec58bb458df2cd3851da89e4768ef1f2ed2aafb488d18e86f1aa9f20d864756ac119a438cd2dc870c72f14eef2fd5a61876b85592f54d3a4f58e95f21c3db34c34f8ad086ef18d929d1663d55a5d88d0c6ad324b13854e122f568986d3)
(k 5 11 0x1d4b514e5d8bf4591d4e91d69bd456b849eb8ce72f25c69e136a769bbcfb)))))))
(br 151
(br 125
(k 6 10 0x2b7271fa28c7ab4c2fb049d93a4248451c9c8b1c3034fd5493982458914869a53d273fe53390eaa69ee17c62b4cb5ace4e34e32e5)
(br 133
(k 5 10 0x24c49d66519295ab24c324ebf1d2769ee728939cc6459987371ea384fa6197ed3)
(br 129
(k 6 13 0x52c2fd6a589a653a9ec5bd43e8c5a7c24628237b9265f83b538a765b0c698b565cfe4745f22d4e4ddee9b1264a4c3aa8539ea6b69c9c3d592e1)
(br 161
(k 6 11 0x16f45458ed647493849a261afcf72968492726d663d509498f561b24608bb84a3a52c84a43637ba927290970c643dcff2d4b3b59a261cdc779fa44696e7)
(br 165
(k 7 12 0x459763be126889b2ec633854ed31da1dea734472a3b093b6b262cc5c245ea9c7f3e98b2d4a7b79191a24c9f4cd5da8c669767b8ee3de9e3f9790fa7732cbf938848ff6f1dc433dd36b30753b4f99395f23a729227cc9c53d3e12122a6c9c4c97dea49c5aa134d2f5fe93)
(k 6 11 0x39424509a6982306929c9cb190f6bf1273e8bd1f2b32de12324e1538f9688a761b4c48853a44c36999a4a56a4744996e91196c3336324e66ef7))))))
(br 155
(br 138
(k 6 12 0x2faad94ebd262d53246fb84649f62f539162ad458e13a5823bda729119698d145d3453b9461bb4325824c516699cb0b)
(br 133
(k 6 12 0x38477bdd3915330cd317e9e34cc37f95330d7f270d3302c94e64f311457ba73191ee2b5fe30d7e77ca47d95393a62fd)
(br 127
(k 6 9 0x20cb52fcc316a0be60ab5a62c5863457e9316a7d9d2a31c294abe1bc93936832a293a995fa1986a7)
(k 7 14 0x57cc0d4c93a9aa29819cc64a2953669c22655129ced2dc8194b77b845bb0ccd93c44a99539c8bf7299213d3e13e72b847d992c333623211273dceb15afb32503379431d64dab67e9ef5317b90dadbe37cb1a4481ab4c9286fd5f93924f4f24eed77ca4b59391925fc9ea649df63de96f91be3ac69bbc2f8df90afcae2c66f89d77d4cde56d6e3b54356c49ce4f74f8a79a67597f5350f1f1d))))
(br 165
(k 6 13 0xa729f5f56c85ab23ae3a8acc4446f257ea27fa2a5254f3fe1657cafad67d9de53b4c77abeb32aa61dfe8ed4e8a2cc829877fd34b5c767a0eeef2aeffa1c9caf8a790b6fdc63b39)
(br 147
(br 125
(k 5 10 0x15b5245197c728b3859fc85a7c4fafc56c38ec74d62e7a98a8a34ed630c84a8e86ff)
(br 130
(k 6 9 0x30cb315b32e3a32ca7aa8a772d4c758c3629535989f6582ccdf5317d4e3adff391db3d1fe30d2aada9e5ad4f43)
(k 7 14 0xa8acf1934ca8a7a98dad2906f94d7cb7aca3e4e5698ff8c91d14f3863b19a287f8ef8edbced456aa5bc61b4c7faa276c6673530a73bcb50d6bfa9bac2b4ef698b4d3d5f3b4345a6ffa9955948ed9e8b13bdc64747fb8d295a8aabfcaad4d935b2523d63a28d6b7f8ef17aff5f8a727cb5afc5361228dc670ad675bfe334327230da70b)))
(k 7 16 0xeb1beff1ee9cc2c5d8e7ab8539665fb7c51b1c719fa77b24bb8495f758df2123fd5ccbd7e0615b517b873b3464bd4ef186519faff3ae73292b2759ea20c9cb9cef332bf1ce61aec77b24ad106fb94911324a7bec94b9d199ea63212ae048c26aabeb9c84b246f9d70517f0394a322cea7c155329f199c93998c7454c7ab247ec64b7bee524a67219275ca464d5d397fa7b15))))))))))
(br 113
(br 135
(k 7 16 0x9ea3298bf4e958c9bbdc7e8572cef6938d529b15b1916fb27f0322b132aaa486f94a7a9c884acc5727c59a6ec3a98c34f64e1c2fd3be26396071d12930e7ee707b31ec644e7e4766ef304c9674f1c2fb23ad11f658a02c39bc445a8d133513948d1187013ce43051597eaca90a928e94fa68c997644d174f12a2946580b0e7a2f2306aec33467323)
(br 145
(k 6 12 0x30c6190c8b31caf844edf092bf175d927219ee7f2620fc9897d763e551087932a27287e7e87b3faecfb9387eaeeaf4f09caed09ab8431edee9f1a293adeef)
(br 147
(br 125
(k 5 11 0x456c72956c6abe4378e5b1c2c106c3394ad314a3a694d94bfc8ab1e25315b187e455ff3b29f03)
(k 7 13 0x18a7c9ff1d394e91fe9fc55031317295a668384e53e52a62c253744e7a2b5554263a5e4c389561a12ff8ab247f9fa529ca35428dfe949eecd27f1d3956a4747fbf452c55a22b6a9870ad4a577a871d57c51bcc538c964c79a8d6a6098a1933b2c51d5dbfe120e98ecfc7490962af222b6320ea625363a1bfcb8c458719))
(br 129
(k 6 13 0x3ec9886f73c74989098aa524253618a546631d1c24dca63213a2d5931d44d3d46539aa8a77d9199bcfc8c91190852b9d198ea7c8886f212d53f6535f)
(br 123
(k 6 11 0x105061c15113bd299b8c39fc646a8c504f4fb0e0a72c845e66e9cace4dc4f919315319fb0ea64fde71d1933b)
(br 171
(k 6 11 0x14e61c5484ca49fa5285a2289b9c1cf298a9cab526273c5c9f88acfcbb73c848a9465389fa169dc54f9395135acdc1fc689f4fd8aa9e29c7fb447fb164305)
(br 93
(k 6 10 0x15c3f17c9f1ce8730c689433e5864f5397f90579cfc8ca0b1309f232ef3fec63944661272c75299fcec8b86291d73d0e42486274f)
(br 159
(br 144
(k 7 15 0x384709523ad3c62c24c315a5387c8ef709e71d4a56a1062e0d3155555229cf9384e9618f3a2cdc3e58a3fe2a315cafb23a42daa3ecef629153ed9ae723a6196e58539554b69fc5bd6d8a3fe030528a28a4e55161c1466b853da991516b05355454245ab84b13169b19)
(k 7 15 0xff1ff6b42ce545cc991968919619552aa44e6e9ed2462a2e2d5a3395662a465ca1de4059b19454c9516131d08bb5461b24a9cdd5515a30daafb8a8ff848e17e9f255461bf4e58e93b45d1d42ce18c9094de273115a4163a8c8beb9c48bec48a73051f6f31e6c91f7198a8d14761329))
(k 5 8 0x13b0fb41642849057ed3c4860a7d9fc6189dc26c69f)))))))))
(br 127
(br 95
(br 97
(k 4 6 0x3d90624df32720a3d91631bacf5)
(br 137
(k 2 3 0x8bb1cd3)
(br 105
(k 4 7 0x384eb3f48e976d115afb137091f717)
(br 49
(k 5 12 0x1431f620c3d6c7275ed4e24d76549a4eb0fb45d5a54b843ed5a5da1c1cb4b4554e9b)
(k 7 16 0xa71ac93cac45517358fb3b2c64552ba5929475374add65acb19acb50d23da9e4f4314b07f2753ade49eb75305726f1d758c3ade57a5dcc5aa4f0b25685ae6bb153218a1d7c1078393e1d17257731872b90e689432fcdca69432f8f72fa588e85f97d2ede1e425721466aa94a2ab50bed10fa4bd3ba590f0924317b18af97d5313c874591d2132745eae31477ad458c25175d8f50ae34a9c9d27d8e93)))))
(br 77
(br 105
(k 4 9 0x35a5f5b5bc7f2268b24297bec7a8aec31e709)
(k 7 18 0xc52f43a6327db1c56833a2d3b60d7a29cad14ebd22d8e8314e2421c2a784921a79bf531cf839f8316a6a79b8a71827296b4f14f092dedfa19090cea722a7f9d8a195c7f7d88aad4fb31c21b7e16a318a1934f41421ad67e4583f5e8df2570563c4c2a67e639ea958e931cf53ed374acae465373ee160be4e7273f074d4c48bee7f7b272a353b0c5e52f518c6eb14ef3))
(br 104
(br 93
(k 5 9 0xef1def31de336768998620dd62d5e7190fa799f27ab4c2d64e8a9fb05)
(k 7 19 0x60c54f9414c53d4758eb3162a7eab48ea0aa911d3f4d2b10fd24c1b425062f8e242932608eb5e8a94e88e9ea7ea0d623b8a921b0c4e62a8e8831150c4d22159abd19a7eb0c0d862c58c8e93f4f39b91237cf3226c51d2c382a9c458c5568f6295526690620d863cd629f0ad1de7a9dc8e9e61a55aa7498f33d8fb0fa4ea4c21d6c710e27f19a52a623fa9d0645626b5))
(br 83
(br 97
(k 6 11 0x1191ce8c992465073f1eb1518a475d273c248294fa1a56fd20a39e56bb091474837497695993270a5a6a528b8c50cf4318b2b8293a849ceeb)
(br 93
(k 6 10 0x4fc95cec1c4fa3f8d64fdd36305717c73cbc3dc9d17a59730fe8318e76a32522d4829ae4ead9191deb597a2ef318e486324ae0b13)
(br 98
(k 7 14 0x790be670792f95c7f0be33aa61f4cd119f66f2643c8e77295a2b4ee2870110aad19c73b9493a2eeb2f9052134f11ae148879212772326717d4a9311a5449949899529ec38632739f66b0e5709631928ad0d7b5288d66922632f66f8df319453d94f4998f13)
(br 100
(k 6 10 0xdf296f32022c89e9a493a13193e89f87ba59a6623fa0c31c80ab6861bead0bebd9898c9f8ad3d490bcec62aabc98f13bd9ac4157a25479569277a922a3)
(k 7 14 0xfd1be5550651949a1c646abecf528690a2638480c548b3f480c2474c849ca42df8c8fd3cce14066e22d7d274909d7013360a2a48a85d549a4a533456b85f6bd1d2394a54993b418e1458f50e27aa0d2b474ad66ad4798fd749c215aa31ac8b1314655a630e2831fc8aaa5f64043e87d4eaa60ac7)))))
(br 98
(k 7 17 0x37c89c14fb099a7a2e7d84869e8b9f63d9f491568872b4c12f53a1acfb45d0952b4c2f8ee4eb0c42c8cc4c34cbe93a78ad8ba1261aec11275a265f498f61765f3ed86b505a8717d9865f14a771acef49a7c4dc4bc9bc75193ad27c39115153d4c55f4be9e24dbe4de2f4b2226fa9e8bcec8aa9e619be3f62f432330b22a24d3e4bdca6ae163fbecbe0fd8c8fd828ef5a9d67da4c93a5e7d93e7f42ceea3)
(br 116
(k 5 8 0x3ac5ed34619bf0520ae514d4a63273a6efd20af51be7d96a2d4fd39d764f91124e7ec658ead)
(k 7 13 0x14669993091771710620d4645ad41d48b6993e34dce34c94992709f4992027a9f32111369b969e22a8ea0c8cb1c2ba6e49a1615d06738eea36f919316a5b4c8ea8c4c5a69356c778eb8caee2e116275928330439483334ae85a8c8ca4c93a32464fa2ca62bb5a8e5384f5063254d634d1941921466b685b1c419156096a9f06396a5741a8df6ad)))))))
(br 99
(br 95
(k 7 14 0x358ed3ed3f2587b9386b12e76a71329f053c9c58c25d2355057c87b7da4412c84a7c9d8be630becb276bb81854ced2112cfd2132741848ac49d498fb69bd47292a48923628b192749bd519588b14c93f34d522653ee10c916254b85fa2b522818819099da7e90a4e97d553723b17415ea15c58c24997cc4c7d88d0964747f0968340a7462aa43886346b2424af452e46419ed4e9b)
(br 135
(k 6 12 0x658ad3ecdf418c66298653d27109919f661a27311db2fb795c4751337ccd27c76adcb121d6c53c93bb55a44d8abb0c52a596419d293)
(br 77
(k 7 16 0x3f20ae93e586728a74edf61f32140c729da39646649f6572de9e5f109404e117a769c27e9f32309ec934d4e14ee91a6f53b41b0f55393eb614e3db4c6340ced3584f0fa172f019c8c8334cc953882a9c61246ed549f6609fcaf8e923632568ad649f6df)
(br 101
(k 6 13 0x29c47494bf69ef91fae53cc3f94f091fb170cd2a513424e17eb7c3dbb47a92724e9d3f55260c14538ad7e9be0d6ad335db1924e2b5e63d91627d4641952fb)
(br 86
(k 7 17 0x20c8ec64d33243f4ed3e54e238a735876a8d0144d0314ef9324d3a785f3cced3e67e4f8fd1fb236fa946a8a7a327cc9cf2609be3b67e13f76a2f193e501728ed8a91d202e569a44918c98c8fd7c9e6cd1a63cd292628ab254e458798b9da6fbd4699461ae9e15dbe2794a42d3efb)
(br 98
(k 7 12 0x754ac9f465befd23a48d224743e9fb2384ba45d8bb14e7ba7a12f92a229d134ed294e5f224e913f5d30514e49d21518fe89bd42267d20a445ca8ea454e4e85f5497a3e54ad30a53d52272a5628d3efb)
(k 7 12 0x3a90648ac46fa8c94bd49d0be10d2210cfa2c5a64eaa44bde64bdca395f24bc81be5866f83eaa4a50e24546ac7662474fac924261c15ea2f41be7e355a63cb0c48d87093d434d195893f1aad354a3a910fa8b7492707f22ac348a5641cfc48b7df6a7)))))))
(br 78
(br 144
(br 130
(k 6 11 0xa7474cb1d75b1d6659fc39e737930491a5629cb52cc1eb167e2d4b73f8c332d3e5549fc757ef51863563b491d63d491a9ccba78eb21f2b50d863962f01)
(br 100
(k 5 10 0x1113e4988c380a227587d84b54bd2128b901be8e7a88c34c61e7cc7480986cd1962f58ae5)
(br 122
(k 7 16 0x8eb14b723a97b0caf91d206b79162cd4f551e458a369e314a5accb184a2e334b1688b30972f27d87231270d2996a89930df243999196ad9496b8e91d8bafc48dc216e6f1ef2f1fcbf9492929681a2ca5d463a264c37cad45946d7094f7c93f30c97d3d3d21c619bc6998a7f286bf9495b2fb6364c94c0c94bde4630e2efb)
(br 102
(k 5 7 0x101212f91a23e4eb9e955235ab0f0a762aaae71f23cd1a87aaafb)
(br 114
(k 6 12 0xfa6993643b1445af44dc3c70a7cb117a69862c250159adc5a9ee6288b7d90f80b2c444f93ed365acfb45d0e0fdd6bf)
(k 7 14 0xa50fb70a5689a1f111de70c2456c5c29d1a56be42f6122f54e1ee7cb147561887b15c23a4aac04e1348fa1a23e94ee9297013e54a30ccb29efa5545fc5ca73455a38487a46f752d0315af339c44be452b456b1d11742602132e90a5a7c04808b7749d673c24c3aa9551f2c516e618ef013c84fa1ec518ae9186714689b5a8b521ceb3e55ad5))))))
(br 147
(br 130
(k 6 11 0x1f4c11f2e118687a543888e92af93eea219d0f475c229582c544494a7a52a3ae90a79c881a88718e91d34dc2f5)
(br 136
(k 5 15 0x14f075cc57e608bf61bb476de4bd10f6128ae918687b44a6b14a2b54a2b34619d666875689d31d)
(br 142
(k 6 10 0x1f469a96f51927a87d4258ae118a849da74b0459ac47a8f2d10cb18cd368962a51099199276b342058a609623e5a2c3)
(br 132
(k 6 12 0x799924a9ca818f376d34b7bd4fd1495be47551927d97eaca5e3952fb7cf47a8d17993d315533461e3f59329)
(k 7 14 0x1233943ed4f91a9b3d1a210dc23556f3dcaac2e6252bf4568aa8bf72c8cfb2dc688b1b2a9af998bb4e909b9a7650ad394a7a796a58df6595a227cb5335db2398a269dbd45a67a3ca8a5a8d317e2c6ada796568c8d3f2aa9cc2dea2c4a4d54a4cf4d17485f8ef9c9e72316f0f768fb1c30f325fb29)))))
(br 135
(br 149
(k 5 10 0x22258e526ac2465c4c599da82b344fa94948c549b0c6a9ca76a0aeb212a9b164da6f4b)
(br 145
(k 6 12 0x7cb3441a94c327a4c53d1db493a4feadca45992fadd4c9e87ccc51d29f3d4be962ff264743fcc52fb1883458cbaddbc629a258d66f7)
(k 7 12 0x10930e7a72c454d2de2f622608b54453d3555a24d0330c9cb8455e769cd449ba72c1629114e5d24dca530da31d09f276b329675a4cc33cd038e96f4f6273111d3f5663f57e2a44d8637baccef4a96d30477c44e11c2889fb3162913334e15691d44ca525eeb748c3688e1206fd4159729)))
(br 132
(k 7 17 0x44475c754d2272913d2869eafe3a9885fc76565bc5acae2f4b0b1d151150e564ae3a514419ca79a033156d431372f25eafcae9665c80a9cc194f3b2c331818f32c72b4051d7b8f52c72b3dcf394c8c5a97a669de7ea3a2268bad245e973d2ab1d3f58a29c62af4bf27e02c90a29d31d44d11394c997a4694b9c978aab7c70c0e46fb)
(br 123
(k 7 13 0x58cc92c64f672809ca648ed94a0b114ac6194976a0a50d497aa765944393661be479a572918a4d987111eb05a28e51a63bd369dce5fa38529272f5406062b72f16a9b08e872cf3ba5c8c4c4f530e7e52d4a4c6524eccb3acc36493729cc3698c53d54927a56a93451bf4b918c528b013060b1d)
(br 117
(k 6 12 0x4bc97b9d7357d3723a4466294af69591d45da64451d5a92923b0173870a031d4c66e4ad294460b4520610197d163a7aa0a4762e476574b)
(br 129
(k 7 13 0x2fc70b7c9dc444d9cf1d44c9e9012c21ed3f3126f11356468986b192bf4fe520873b4a63b830348b743bd45aa6ca59183e96ebf32cd18e8838b9ab899fc568ed3945fbd4a797a556a661e531d17a649a64bdcf134d841a0489a644d8e1648e7899ecfa344648d12cb1468ad54a2471d0f65465e5fc04c961a9c2d4b189ac6439a65293e4758693)
(br 126
(br 165
(k 6 14 0x2f652bbce11c2f929e9da7b6754c98a0214ea19674f2fc3fb7ced4d8df29ced529ea54d0548e771d11d7091d7a90f173072b)
(br 105
(k 6 9 0x1694ac95cc5010e54ae623467323257051ea64ca44d8a515ab73e8c9538f53058668c74404ad29dc23154a4398717)
(k 7 14 0x2769bc747a993959932912b919f69bcc44d9ea48d1615ca756d0b45ef7390c917f375453b4e461b9d058e8f5304ad384c99491d989132779395cfc858c9286e74163a145619ea4395913988d12272b54ca2c5e475722e8982ce1631cfc9ca6297c4c2a2a72de7f17187232468bd5ef76f)))
(k 7 10 0x26c8ea4d1317a4744594b3b9185739e26a720a2c4fb668697a936b320a294e18e8f595a7c3b49359916659237ab0c6994f3f8a5b84a5978a54f91728aa6c45051922fcf55a9d24ecf517aa55393b3162e76c767ee5)))))))))
(br 106
(br 77
(br 123
(k 5 10 0x2b4a730c9790114e7f849de768c561c8c9892356ad49f929a78fe6f96b05216fb)
(br 129
(k 4 6 0x2d4c33ed4f25e6b1ea529527f)
(br 117
(k 4 8 0x849de6f8feb329c8317ad3)
(br 111
(k 3 4 0x16517e830feb3166c3)
(k 7 12 0xbd0ae6f033539fc90bbc4aebebf2124ed5f538a777a9e2f4a53fa0c424ae4be16425013facc1f88495c5e98aa73ed7e778c53798c5f8f93a56a58e9e3251939cf5849f639474ad48c86f739eb090aefb598a717f432deb322afb319093ecfd17e7ebe5864847f79cfc326d62fdea8ea464492122c28a9e9e3f5f60a93254ec1c8515618fd2f4648bd79cbc7aca463d6352e5e5fcae12d3)))))
(br 67
(br 144
(k 6 10 0x27cb7099758bd849ea1c59a33552b3202849be729de7aafc33472bae9645de6379eaad042988f530e6e85a2ecb)
(k 7 13 0xed21eeb1d6cd0eb27f098893f0d31976a9a24501858de21f19799f23ed434ec75c245dbce2f312062cd09799f2a98c31f71582865b0ca5bb509889492ab3141469c4617270c133460af4849d2425ea995989518648b15522554a7b87f2fce95a8f5245112955a1e661c9c8b40d173e59729))
(br 117
(k 7 16 0xbd0699f4c31a435a173721295978712561e254ed3facc2f83ca16b32ecb7295861bcbb2dc35a962e2de12c505f8b8f37696a2ecd3a58b787ab4729e634cfea70b33262e256d3539115a96eef1262f4669e462c2566648b561b7c0c3389d2b5264b1598c93cd5a9f)
(br 97
(k 7 16 0x43c0ec4591d4492aa92f4b7102a56297c4258a2428c89f84b1485528de6097a772d48310943c85528f509a89254835487ba25195ab2c46495ba4df3e56a21293a06b52456ebf2a28099a7686f7c86f076d32bebb132f71ec839192f4fc90a12f917eed959092c6f7a18979269120cf77da9c8e955848c17e9317a9539096348d7b6f89f0de4fba4fb192fd938768f9406a6279067da4e1eb3)
(br 102
(k 7 18 0x43ce70463e8efa18f54043eab4d6405161fd767d88b035b18fd9d89e7ba4f3104356d0cfb3187f1f63d4fe77cec22cf7778ff4f41a9c91a2e31adc359be2d4b141a7c8bbcc5697a54a545684393a1e424208fab5086ad4188aa02ad79b2c77a1e3b4bd94e5d8fafd246a196e37e33090ff0f9d95f37c9ec3c6b2ec6e464bb12a445f27a9f7091df212130fa787917aa726287a33092628cad479bee4eb3)
(br 82
(k 7 16 0x7b8f5699f2ad0fa53d3f7a8f3213232bee727f197487711a4f2465f568ed87aec9f2a4b507b1068b58adc5385f0fea7212949ea85ba5769530452d068189340c499eef35694e548935ab2c458169ac7b22c23d2da622a994ec9dd2d261ef632333b0ee9dd2cc681898a32fd45422c7612c5)
(br 122
(k 7 13 0x34c2b5a67e94f599db274050528a2c53134e4e315ee3b607231224fd5234ca5a9dee5c437a9e4e2b606769bf1d2522ecc1c760698c5c133316048112b0128a76a447e9a6461b4fd29a76ca54993c242f8d32fc5d9a65f97c37c9d5a2145d9e82fab4bb2dca915ac5247174681e4bb9197e53e4ead21448ca23c8314690a36a64fa4760b21)
(k 7 13 0xbd15b1737ced18a5d962a72222b4cb4c9112fc69c8d4e41479c5479ab4f97d8ad304b776c9c628c5538bf5897a5b8bb1f28aa3ac52765151a1858abd29a205823ed7a1c469c05324ecbd4551d4058ab318a1fa9959a7c31566b71ee3ce321c5d2b53e8b10bd2d4b75f871599964a8b32dccb808b5749f4d309))))))))
(br 64
(br 155
(br 116
(k 7 12 0x31adc34cbe77845d2c2d18d7ea90ed3957e3bac4858b1418eea514a7a96ea318a5e8bd30d469527e27e8097d8620d012457e5c469c058a17dca4748cbacb1202bf45a9c7691343cb74897a5f46fbb4b76187934dd6b3)
(br 125
(k 6 11 0x304c3334b51fa4554ead9117b91585a544e505395c2698939390f455864bc9b22d9ac50489bea727cb5628a74ac8327d8658bd491893ca62a34e22d1)
(br 89
(k 7 14 0x919174be963cd463be4e475d637c9f982ef12a5abe4aabcf065709dc75274886095cfa3b50e898e16185eb7d2f1e4ef75a4c7ea32809d70b17e77b4c25a9e3b4992d5de19b635651d53cc38791d1a27692a914ad3e334d1202c326dbef722617a62b847930c25bacde2f476c4c5abadbea7)
(br 161
(k 6 12 0x11716b1172f539363dd86c518af525ed10eb58c7c95d4e61a2edf24e2dcfd4184594a5f2dd8a9f146474955a992ef1160f31d759f2819157a8a745dcabf)
(br 98
(k 7 12 0xf71d6a714ebf2f49f0cea50e2779a65b90344d965f91323aa553a2c5f838b844ca44c3538a730d4b304995296e63186878c33956e04b3287e234f230ceea7429822a5be9b0fd1b4857a92f7c9d63d4eb0eec321c7d5a9825e93e30ca5bac872455293)
(k 7 16 0x1bcb726c2cafc7aa0a8a9fa89146952422257f6d29a24c4b5fc647e8f394a2ad11a25357a5bc04879fa3b57e23ab5244c92c45bafc22b3d334edb0a9a32d327e9f5ea41476afcfd1daef4a88a9fa49ede5708610dda10dbf5b17a4756a9323a48a9da22f4c337cbf8090b1becb24c8eb448f55115475a2344a72fe0224c799dacb3bc29d0b5fc64a52228eb441a6b76894e72c04fb79))))))
(br 148
(br 116
(k 6 12 0x21f191365fa322458a3454b1d23a26c7d4754b1529a951de29e4e2f632ed14f328f28c8c1938b143e3afd0d323aa7619465996e2457e58bd4898bd3d8a7529ea2961631468a963a42d6e53dcf05)
(br 98
(k 7 17 0xb3414fd33429ce1428856f8a8acd963da442ccfa7e99a9912a4c90a8eafc3f8854a91d3254ebd2c2c110a40cf95387975aec7d87d246f53e69a829110faf53867a1c4339f4da1f4d14663a166674fc8b66ad418c7f598f64588b5a976b71662cce253632458f52d4cd19b2b0ce911fa75a42c9466c2a9116829a63c8d30c7051e519b0a94655861eccb53845294b36f8a77d88b304fa9b)
(br 140
(k 6 8 0xb50df759e673c144fd6a528eb1dea5a68ef384b55ec544f4a8cee1e6053d4ee4e3453b5262a30cbf584bb9fbb43e8c350d2359895659f6fd)
(k 7 13 0xb51fa15cc93cc64c2cde414ed192cd3f8ac9d67f2ecf787acc7699252982295facb16a76962bf17a555da64bbc5a8b5588bf25e89acc97a127d14f4264e2d6075564884c9cef192f740c30d6653a86df27abf919552fcf34adf6294b72fda65b46f936cd3b45494b1d82bd48894d16abd3362a1233e89b4d1decd34dea0fecd2f4e7828a8a2a77c3cf534c5ab9c5ac163a3bca72cddad1))))
(br 162
(br 149
(k 7 12 0x58d091d66fa4e425275fd2c8aa9a315558e94d7c8b779899858eb8bb4c90a022d49f1763a7c8b344e7644cdf859398bb9c426c654d434edeea59be296df23abfaba2f230d352e2a394f59093d7c91584bec689f63443facc5d966a726e7e4745abad7f05)
(br 140
(k 6 9 0x45cb7abe8b9032bef73f67b2327a426b61d6ef52cb2b7e3b3b1763f6b73f18a8a95582955888e1166fd0deef3a63a415e613e5fde44fa1dcb270bd728eb82a7b21)
(br 125
(k 6 12 0x1279c97ea7c8d3f45c62cbc4f5c26199aa4a0a5b53d335ea74c849ea4648e2e9d93d97c4497c24669ea5564f15)
(br 147
(k 7 12 0x474f52422f4ed3f5824451d7b8f93b6a232dcb231db150bd598f96888eb44ed29dd24e5eb0512a414f52cda210ac52a4b1538832cd321bd86d30f5296edaa8eb3b57629c69d2cb18e8f50b2a73b5cabf)
(br 144
(k 7 14 0x314aa9eb2f44c2aabd748469c31d1e58a315ca3e59a314cd7ac8c5e8f940cf762a927aad4728c33ad8aa4a027a943187231eb179eafc798e937d4f426aa3d56b3f0eb1d6a723b13226ef4058a47432af47d74b9c5f93f7aa4705)
(k 7 16 0x84afc59a02e72c280a3aa49111db15396aa454629d31d23a72c45a62ec8aa3b4b5a90952ceb111819d6346124a9518ba2b631a24508a9b22a5daaa809fab373cbc8e8a72cc9b182315a2305d31d738e13d54d3e468c44599d31d69ce480a9229ee932e73050e90c3699da72ce49cc75fa23a7ece5516fa224f4b0b4579414f52734918b1d7b93d187113d427aa7629a2a4c76062aad129a76bd4a4ba61323))))))
(br 157
(k 7 11 0x14e4067b1527b112aa45462d2d923f4eb828c524e1e64cebadc74848ed708ef7590e3948acfd033ad4e4fc8328cebadc642cc9344e1e43dd72b0ef3f465bb63224c53be4b33ada229ccb12d0362c9c9587d8e98af7)
(br 147
(k 7 11 0x3e875c75053f5663bc97a9d7e4bd97190fa424f93b63a1231943c957e9112ab1d5262a3e60ad122a3f6323dcfd39672556963dcf9296ef9f905958b320aeb1270368e86c51de524ed498c52feb62ab7d4754e4e616e9)
(br 149
(k 5 8 0x91bb44857a9b21220d4a37d371d16642536cd126c304b599863d8ef29d26eb1214e5d713)
(br 145
(k 6 11 0x20b3920acd2b672a93592a254692a5853ba4adb14adb46731d29a7e9cb0910523adf39673132c74f0a52fcef708f7668b51eec33b63a58e9e5be273d23a97a1343)
(k 7 12 0x43c768a7629a24150f74cfd4b233430b330c84c0519212e99f8f98990539cfb2fce920b19a191da493f44ccd1d275a871d11d384c362a025299af99ec841c266acc81b2c961bc15acccb2fc8e8a5a8a9d8640c8c9d265c243fbecc30e98a9daa74d8bf56c62877599fc59bdca69de93759111fa8ece48ec869e544c917f0f1328793664cfcb30fe49bae272f))))))))
(br 148
(br 36
(br 130
(k 5 9 0x334c5264768ed528a54a9528eb446297a7d90a4cc847112a2ec9b3cd4ac1)
(br 100
(k 5 8 0xef1d6c53ccf718b1d2625555b151864bed64562ea787faa93940e46f50b17a8c18c98afd)
(br 126
(k 6 10 0xfb152c50a915a9922a8edf4569c66221e9eab5391f5c225499609946295a4c8ad608a2254e270962790a90d2bb47662186a5475822b4e319)
(br 140
(k 6 10 0x569451debd315c31d0d1528a5a69c23bce15ec543a9c2cd27b1126e4dd4d8a9ee0f2c0a7b633de4e4554d5867eed155295db51)
(br 50
(k 7 13 0x264a92c45287d29532c52aa2c43cbacf38a8c59e8588f3237ab3453df21d469a94cd8aab4339ee214c53a4ad5f8d1136ad214f5152c5698b5116d12c6c514ae94261e2d52173c7431430962e92d5098eaf4be87bb451118479212c1778a53f8ad304a55b8c1388e95a9493d5c2ed)
(k 7 15 0x1d4334ad3a4ea4aac47d0a51d4fac10ea294fa6915a588da711ce69aa468a1421d15568ad428e92146d5295566871628459eead0c245a94fa5114a70a123845d7aa8a568b19e97a1c4ad1529576884b4498c44e12c59a384756284b2ae3064e9c9ef3717e5698b0f8e93d14f1d3b5ceb50bd314cb5297e608a34a96617a7d0a4ed14ac11c55a19a8ebd56279))))))
(br 29
(br 50
(br 132
(k 5 10 0x2aa5a92b3d182ed1dabd24649d76fd2aacd132669da689630f0713f58b1d)
(br 105
(k 5 6 0x2547cb14548e952c7470af42f93670ab4384f5a787161936fd)
(br 96
(k 5 7 0x628a556c54bd15a7c92768bb4218435da56fd0ed30d66519363e54b05)
(br 60
(k 5 10 0x909c2bd17acd17a4cab4658159f291484612c9c2a515a5997e9b22a5f9eab1)
(k 7 16 0x256106599db639c88b8fba1a77638a9fa81a42df2c72f232bb1623a8753d8ad43976bf23291bbc2fc61dbccb2bab659c3c4390f0e93eced8aa4e87d8d86118df418c3818711d45f3bd46264712c57616e912d4e11ec68952cd26c1f5521c50a3b522c30f69510a4659a4a9eab11ea5a95a992190523ab52c462936a52547c9057aa22cd16a52bb4633f)))))
(br 105
(k 5 9 0x853d4ad1fa245a29ea127dcbc6292b2b5f6465a230e2f3f22e295a27d9fc2f9578b8a584936ef)
(br 132
(k 5 8 0xf527abf0fa2edfa709db230c548a567ebec68b9c7e9db0f)
(br 96
(k 6 11 0x22aad15ab52545e9fa76d84899225d9135e9865b8cb3454a8515a619226f1be5a94a61ac4619f27790f76a069b)
(br 60
(k 6 9 0x19ab32ec59af462a145e8fea30853b50e2457a37ab46587b0fa5d0c6ad2c8e142a945f8ef568e2b1)
(k 7 11 0x2a4cd1eab5122b11ea7699a9512aa51ce254b57699a2cc6292a3528dfa2d5ea1d464c0ced206769c242ddf1923a40d86e71c2619370f9f90c378955891519a629745f9f677b8493c8cb1b2e322f43a8413eaa42090ab10fa611e8eb1ea87b0cef1eaa72de53b7d9239c6f0fcfb18659b7c419d65dafc5fc3d6a67))))))
(br 22
(br 43
(br 90
(k 6 11 0xc15f9f4b12943a8c37b9824597c3eacc598f53e90a4d19a1a2f53e8694294a305dacb17a2f4fa52a9c668a9709a26087f1a56295)
(br 100
(k 5 9 0x3ac75c54849c2fd2aa2158b1d166cd22a61a4669aaa3de9e1ac529f54e4be12f5)
(br 122
(k 5 8 0x1092562c55adf24e84d3c7bbbc5287956bec569693c8ad9f9f684afc7e95ad3)
(br 102
(k 5 8 0x88ab477a5477b149f9be455d6515ee54dfb191de4a8a962b9c569370f)
(k 7 14 0x3a48caaa7d1192ed4a5f96617f191455234582ed127a283ec4c60a6c8c9f6a58a8c170ab474879256aa1e43cab4d12aa3b57656c662abd10a5552a2454a5496960cf4368a95e90f7087138491183093a45e953199eb149c8b1749552aa229f2852334513715568ad1d2914247117a8562842936ad2a5db1d0a51cf4914b3d56915214bd21e65a96321c4c1628911e4529b42ed2442af5d2fd)))))
(br 126
(k 6 11 0x3149fa8b190dae928a2a4a52e975918a5849457bcc45d8c5488e24ad53611d2bd21e9c8e27ab84529f226d7ac1)
(br 130
(k 5 8 0xd114e91222689ea38aa454a54749a2a514a295dac1)
(k 7 15 0x149223192468ca42848428fb849d2991b44c9c456aa4591529162cf470899529e61745a9631316e9b31a3ee16a5568eb43d392d458b9d113cd9b152c25f67e55e763a6722b6b254e921c4990e24ca2c569e679426aa3367a4442b536e749c7788793c8c68bece1a2bb476a62244768a970922b71beb12f55a628b13b4e21f5a21c448b4672314ed74c742a4bb384f32c67a48cb5768b18e8851624ac8d9af5))))
(br 15
(br 50
(br 140
(k 5 9 0x14545452bb47b8ef8a8bd7e9daad0fb3b64e81d549f8ef3b64e4fdfa81c74779fa819d6bb25ef3)
(k 7 14 0x3d46f9835523b3115ab31f2c518a6892a255da4757a2455a4adfabf1272c6f766a1237d273dc589525a92a42b35ea51493be46897e9ed4c70b0dda6445faed2b4e5fb232123163a4555a5e8c321691d3d172af097eb4c6197e2458a7e8c3769a24ad7a38452a2cf956bec5e9da30c992f58a4551d1facd568cd15afd4ab9c66899176bd1e6a52a51d68a7a29488af460bf52a2a468a94993058b05))
(br 125
(k 5 7 0x32cd32fc7aac47689193a1295af453cbe568a7345be3fa941bcb59caaa5fa56c3)
(br 115
(k 5 9 0x3f45494e4296e4d8f95ab145991d538fed127e4c5faad)
(k 7 14 0x1ea629673f4bc4298adf2c6455d6818f548458a12eb16b03aa915568875dafc49d03187557a96b554df3ccc18aa428891547612315fac91da458c3378fd196f528ac5345be4245dd3cfe4f481bf4ed5f92722ddf231be2d5d6819e67b8959e8ad8e94588897c54379df274fdda262a1ab4589c5fa4558b1910a314f5688eb3ce2e315864ad234be12d3))))
(br 8
(br 130
(k 5 10 0xa7294e92fcc524e2a4ce43dee69b44619526292b111ea7119b211da2657a3e54ac1)
(br 126
(k 7 14 0x21ead2ed3909b1eea7c3cb0a12bb1ef2b988f92123fa94669752243dc2265826524e3e936669ea4fcc11865895e1e2b4e93d656792622555a2c479194997a98b6917a5293b30d27878575dc645c4a97a97aa4a322458ac9)
(br 122
(k 6 12 0xc31872b3ccf710ead1862dcb1488df959e63155b2316a2958a6896219d86fb0573faec588ed5d95abf18a56b4c388412e937544fa3dd5a48d9ac9)
(br 118
(k 7 13 0x29443871136875a8a35e8f25494a95111384b238aea5a98244c5eb84c1aa8c12fd2f39cf998ab43286561857528c148ba47c8bb2fca377aa2195552956e54b449e94a546ea2d4a5546aa54ca4b0c48aa62b19)
(k 7 16 0x574645997e3461e34ccd1a319778b5222cd328652d4c91c45ab4477c65be192c546487bbdc244c87c9d5a0f245a12578187596a9caf477b342bab5ce26c98a12df535f64c4aaab497c65e62d4588b593ab5d3150f721ead32e22908657c8958484a9c4852f4a508a9916a590e2a924484b249ba2665c658b3d)))))
(br 43
(br 126
(k 7 14 0x49ca7a72fb1845d452d15393864634e6e5aced4261e524a7ac33115a71be852ab582653222b45da1e185151ea56624f6c211684c8cfb34dea3058b691ce48c6f2155a34e562b4e92fe1e589e498953939536698349c76d4d4340e3a30c52b2e1e48d771929e1f49fc0c7f2cd2f7a9278c861a9e84a458ac9)
(br 122
(k 7 13 0x10c8b21ca7b0c97caca1bdcb191d75a0622a8199c589e6aa84afc254f79f9de9791781a9e5ad4faaa12c921230c61b15436f8a2c9cdf22ca1c269e485095f8f777c8c5283aa452b629a2589862b57efb0bb2dd4a1b5523ed5ad3)
(br 118
(k 7 12 0x21468af47b8e7a29755153926eaa2449b8aab428ca748b3421d5ab52aa1c6325568a1e8ad5aaa47c88516a612aa915e93f43cbf618ad3ca54418677491318d5a48c3ea9f191e4b54286115ac14da12a5)
(br 102
(k 5 11 0x13743c8c9159f91691bbc9fb9c91a4e4fe1ef9444879a2f31667c8d1a28cb8ebdc77a3a62a4709)
(br 158
(k 5 13 0x2f442be474a9479ad5092124262281a327d9ce74909244e9474852b4e27c87d549161c582c5)
(k 7 13 0x34426d825d9f4aa8e987992346331d1d226d09182a51d311384fa3e452b4436c663ab507d52a5434deeaa88b779551d5f25288ca949b7489b3ec34a44b5a2e6f9367da962aad10f7796aaaa62759192d66f8f253a2eef12a689a645bacfb8a91d849651bf0f4e5d2bd090965095287914b39174a95e90f708e164870a4475ad42c9d22457a30df2851d674a6c69c263ac5))))))
(br 155
(k 7 16 0x24d2724f0355c3d4ed5f8bf97836c55be4bc8ab7c9c9ad2710ebf33859a4e1e24c93d64a31666f21d8c939e660c599e66b1ea79a4c7ca9ec656ef654cc3be4ef3ecf35187acf4bd16eed81cfc418b735861d6c8632d263ad174bd4e8b0c58e92a4555a5eb4c2962a5e8e95bdda3b60ac11d2979deab89fba4f5334f99398775c2c7c9198e919828b57aa86f70ad708d32070f98891b08a560a56fd)
(br 169
(k 7 16 0xad256f93a509164910ef739452c6f74ad092ab392cf3d918e17dbb4768d12b5ce39ced7d9a7152aa6295a4855528aed42646cd29e8a9f634e565a672fd1d2628ed4853daa8888e260b1460ba67295c1440c3cc9c979f270b4d09aa8e93460b1d28a69a4e34c69bad03aa86f2ea4f67eb31867142e3a4548a9d66fb1c6431441afeb63444aa0c7b3f9862c69fa12b3116bf4988caccad345ef0f)
(br 183
(br 145
(k 6 10 0x182ad8f590a127b8bb7ed14ad8f94858243d16515a67bcf458555af95f18ac134eb634eaf390f719d4637d1653c7ec25395d9e743)
(k 7 14 0x13d2aa4e642a4cbc4be7234e8b5b57c858f930f49aface9c94997c4cada32a4893ab49ece5497d8d324f0579abf3f24293a1237ceb424fd738b0a3a79d9539828eb3f6322fd2f28c8b7d8ad4bcf37bd0c5f90941687571069c9ce34c828d3b4b0e416333f85873db4a73be862d72722d09486274f25ea49f6b9ad6adaae4f5579c913a7c3c44dce456d20eab4cfdf68caaf17))
(br 167
(k 5 8 0x464e734c69d6c5191669bed3b1fa84a432327656e470f)
(k 7 13 0x12117ebdabf450ada2a1e95acf230aa8d35dd16bf2710b27ad34264e8ba5f5b2be2fd5f43e568bd5c978acc8d2f4aebe24ec134eb645eaf39116ad89329e062fd7637c5fc16ae10c76a12bb1775b878b13e4aac24afe1e4e7bcecb0a1e82a8a9ea322ece7186d3959614661659df62327da8c85b0cd32ed0fadcfc55e7ab4a2a939272d73f23adf829091d2b5213657393f8c8f749e4743)))))))))))
(br 95
(k 7 14 0x28a9190b93a1e8bcc42b64e9592772a1e9ec4442c9b30e62749ea3b4912b6229e8769ca8bcc53d405c3151d65864e8b96391c14748f972a2a759ea2f60b210c654936244ed26c21a26b55b8df1171326d7a3d4eb3b49b16a8561870ab4b30d2b549c74909f288a2a39522474eb748574a9a24742163b3f1e45ab95eab1)
(br 135
(k 5 10 0x618b730f065712f4c51d19b4f3bd66464fb61bdc6291d3ed8619c61bdd96931075b)
(br 111
(k 7 10 0x3d476c6498bf43dd9a4e52b7695f8ac449191588a5680cec444f59192390be43d5139c9fa30e3240643051537b9633dc9c8679f9457bad4a7a7f192b8a58293908695aa73f296f722cdf1d1d65aca1d7d26d5b0632e9630eb717)
(br 119
(k 6 14 0x45cfd166ed454147159f819d676361ca39390ba59d649cc5608a2c75214adee2dd16b5346c38ed7b91723222474f52c5a248e9e3ae2ed3)
(br 151
(k 6 12 0x2223863a95a0247632f71398e9538ca02eb2322142fd3c9b69bf451470cf4e5889ea7e93d80c0c3dc7e9eeadb4e3a40e221fb658cd2c758bd1eee13ae3a2d4b17a99b211d64451d385a63b63315)
(br 159
(br 55
(k 6 10 0x1da7997b1d2d6358c3538e9599db051532a731525458eabf192a6fb18a49946608b361c2c5b91d538cd59abe335622ce1717)
(br 31
(k 5 8 0xbd3149b12641a9c85a3a4dacc344be4dadc4d84359b34709da7ba06c3)
(k 7 17 0x86699ac631365f0525b8cd30652d6b1d55cea1d31d564fb5e94f3edc247559768fb1d4e17c8b534c7d97e162f4a526c8ac64d33eea623ab53ede65707d9db651daf930e2285a3213685d3c59beea68714e2cdda618b3a9d7c819598990e58a16464a597a79c74b12dc69c2cc32fc5c5685f609620be7ca4c4b09683538fb42d1d54ca757d461da8ba3b1540d862f)))
(k 6 13 0x1550d6c122ca9b94a297928e463e642f724f6b45c7b9ca7aa3a9d926668e12c4f9216c16988b3dcd3538a5a0c9b5b98649d0328cc307eb849b5994689a06e522c6891d7ebdcdf4f)))))))))))))))
(br 74
(br 140
(br 81
(br 115
(k 6 11 0x5e96f3b8ceff15a4a4cd40d7a4550d648bd2cce5768eb252c3829bc5c9fe84bbc379da29d9288a0adf2769f)
(br 119
(k 6 10 0x434ed0ed46c6c869da2d622650cb292ce5d99659cbb4187d5a86f3aa043793e9bb8c70ae445d298694a8a94ed3)
(br 111
(k 6 13 0x3f4fb3072726e4364e8fc44ed1451d737a59f64368624e7e8fc14988769f67793a8a7e931849ee53e07232469fa2b0b1fe7e9d63acff468649dd8647e17170ea80976454ed416ca4153f3b)
(br 79
(k 6 13 0x9121ac322ab91d33b276eb0bb74bfc7db8c7da128a98649eb615a7b0e2ff4dd2631d3f859675f5ee3edc6e11da3060a0e4f21f51a33506750e15aa2a31df6849a231ddaf31065a9a2cf)
(br 103
(k 5 9 0x8d1e624dcaa720c5e9528b1c2b50bb185064696a66bb481a1717122d1)
(k 7 13 0x15c6491f1f72f1927d95c97c5e1a2f4ca8d8fb718f72a43851a6495cc32469bddd170af3f2768ba0aafc7d8e5f24e3ccc93ae528d8592ccca192e15449126ceb344c3409553ec70acd09718f31ca76b84829f68bae476b345c982389930920274b0d8e6f11a41917709f6455e61ec2b51a2b56a3315a25ee1468bd3160a6f0c38ba9f3722a79b247188d24cb19ec899388984bed4eff))))))
(br 79
(br 93
(k 6 11 0x49d314ec6f92376a17052da41502669232471b4c5da3ad62b5076c54ff23893a58778786f9daa791a34729d6435dec9091598ff49a0629e46bf0679d9da858df91a0ae7)
(br 99
(k 5 14 0x7b3cae4d530ccd30461a9487ab43c94e3055a61a34b115ac91723cd6282a0c42a0a7da06bf)
(br 51
(k 6 17 0xb1166bf324792b475a12b0945b69da415238da6e4d8df19e68c5572748937f91b3ddc6b52765c9aa2d4d1719fecd1622c4de334f22cd7e911727f9fa6ab04488fb888fb919e703)
(k 7 12 0x9d9fe6aa0b3f19a61992608bf68c9c9daa686a370f1da30dab2f0a75683d20d0a214f260871ad4b12b4f63247b48bdc869114ec8d97250cda4d2629dcfc86d5482b456a33c769116ab345561a56b04f24450521d0b0df3b0a723428b92cd22df))))
(br 89
(br 111
(k 6 11 0xbd18249d7a671d45e9bc34b3cc3276434d53788133a4c7089399e2219e467b26e4ecde67a6c5a8e149a02a7)
(k 7 13 0x32429d6a48bb491c24bf0670cee71d4cd3790d3550929dde97856ad48510e56c5433a457eeb08654c76b3ce733c3c84a9e878b50f6ed45d9e45c33c24438ed8abac43a457e2d4ef47c79a1d4ebb16a3ed0945d7e2526b2ed0b16acf43d0e19dce3ace110237d44c992424a1d4ed31362154f19e7794d3ce1eb50ce848f661a0c87bec91a16d34383f34d4ef7))
(br 82
(k 7 14 0xc121cc92a497a1e39c7fc5c8fc2441bb50f439274bdde25eed1df1767aec60a6c439523dd3681b2c2b47faed1a48c9140dce20279b14cf2f482aecf2354ad344cf2c5a62c592a706e2ec913254ec308b22a164dc849da61c3c45becf2385031fe9319ef30bee330d1a0ca8b30c3ca9c93698e326ca924592c7)
(br 83
(br 100
(k 6 11 0x105334708f38a8ff829ca3fc589f5521f58e48ccd5d99d0d16a4359a498933e9092088727acd1f622426021f5626d29a1c61a4358a205ca30d9a91)
(br 105
(k 5 9 0x434f3031a461a4a5fa45ac4849d661b54245863a626205d70521a409864598ee1)
(br 115
(k 5 10 0x2fcc31167599aad1865ec04309223890247d1a1c4f248d7e6faec5f98ae5)
(k 7 15 0xbd2623b646b547c5a9bc7eba45eb144d9c275c145a98afb18e31cb52c5365f8b5444f743903759291170d70867b84793559aad24e385ee8186f345d6f318a5e86798a8b30ca92b51a3ad1f5fc0422ccf5a90a549aa6390d2151162b94638b130df63c89b30d7e911e60e31358c6338d4b19843ad4d530c8d91843c4d6318d2340d7ebb))))
(br 88
(br 77
(k 5 10 0x30c458eb48a0647c9387992bf1a6773dc5a9fa6ab7c7e9becf)
(k 7 16 0x424b93fc7eb3ce73ac5d8c776867739d6435c219ceb48afc63b2c30b0c7d9e637ceb568849c28b9f6c73bc3ad7263afce7868bf5a8618e941996c73bcfb2d41ed0f5cafce77686f1392edd27d95ac72fdfa1bc37bf4b5718bf3fc698ff5fc246f176b93adaa8b116176ed3f4d56f8672ec45cde115fe8334cc9638ed0bb779c22b5da7da145dad41d8df2f8ae6d17237a2d7e18c86c5dce93))
(br 84
(k 7 15 0x3ec3b57264936cf126648831728d4a4d33245cb9ce3439de1da8d3259ebb15a5c8ae4db2c4593f42d236f86fae4e938cd543b0c75905395155c868bacef3f5fe4a461b2636bf13634cf65f8ba4451a378c33b526c7)
(br 86
(k 7 12 0x216df3547b90b3fdbe931fe454ce384da4db3c45b4c238b521adf45cd3418ed3d9f63fc9fa370b458b522670a2c6ab7d26bf22e1a622222b93ac67a45da2e511534ff468671fe915e8ff17e871dc80b7daabb0bf488d24d871172ed3d88b182b946992c7)
(k 6 12 0x8733c0c97e1159e73885438c785bec7b90d87b0c3390f3d9aa75bb44890d6a8d576c248699a245da6ab7c779863b48ac3d03206e55f93943dbeb5)))))))))
(br 130
(br 148
(br 104
(k 4 7 0xbb28ca51725a94e5daf46d2a65397e2e5ceed)
(br 118
(k 5 10 0x93c4463a44244f549d9e4ed4e2a58e44ceb4ad7f5321e1bd8e2ed4e5fb0c5d8a98da2a53dfae7)
(br 125
(k 5 10 0x5254521b3921b5109d1670d2f555488bf608f5a8c9c5ec54a8a4efd)
(k 7 15 0x710bf759154d89b7f8a35cd846487d40d44b0a1b11136c10a92cca3379763a4f56395118a6494a910f3115390f24f1f42d0e1c453a45115fb0c4c83f9e6759bca29fa86b4d111d73753a1e2ecb999242d769dbac61c3c37be4fd5f8a73d4f3638872366f2771f43dee49cff3d47c916a767dac5550a7996f879fa244e90faf35550f9395342cf91231b21a33e86f71f30f3f6721f51154488a7462bf5534f))))
(br 143
(k 7 15 0x27653ea2acc9cf71ee60474afeaa9e65fd147fd464e87a4660657111f61f69dc9ca59be719ceaac6c6a8e33551b648b572bdc7bc3ea22c23557fa88d572c9c93986f714b0f7c8e143cff88cf48d8709869fbdc7b8a973c6ca8c3e7b490b0aab3f46e4ebbada709fe5845d2356d2f68a516026b4e79da7a56468cee9315)
(br 145
(br 134
(k 5 11 0x2ec4ed164eaabe460ba429d2228d3e24577512a2e518650ddb1127b492570f)
(br 136
(k 5 8 0x8093da2a76f727b0f44ca9af6b3a763a68a9cc9ce5)
(k 7 17 0xe15c64e87be459cfd4e9ee878ed8d9276a8f771d447a986879ef011be2746fb846fb0d1b1c2e31bf139e95324efbaa9da3ec6f93e71b0c40a949b30e5ac4d3b748c30b270a76ed3ed722748d9663dece275f73d6145ca374d7a90f8088d30d3b8bce42e61e30e367d8e5236f543c76ced1345e734909126ee146ce52e4e33cc6fbdc2464e61bee7a29a18df7397a8bd1ef3da48fb2fac1749a345)))
(br 149
(k 7 15 0x638e268d3444c3abad0f408fd2f50f48a7644da34916176b8430e9a68c048a8a745cb3b0e02878879224067670ace933d176b59f6f91fe46cbb4f843172c729d8631c7096b1b18f0b1d30f768d37d8a742cc38bce459a96167272ed4b43cf77c8b5748f729c9e99e7fd84769817da2e9122ec19cc345f8a7638c7a58c33fce55d91575937878ed1d70d9c89cbac76c3e7b11)
(br 139
(k 5 7 0xbf40475b24a6b94afa86a78c724cbb468eb858df3fd8739)
(br 147
(br 138
(k 5 12 0x1be63d348d081344e92c6b92c2c73969a5ec44555d2709615cd65851733d)
(br 158
(k 6 12 0x4e4b5ab3514ecaf88316ae52ab5f2eea250ca8bb470beeb259eca2cd3927ca5aedf254451becb53b6770d2faa88b32edf3131865fcc3394eda89969c9730f)
(k 7 13 0x42c5c4e5608df5a9775113b59176f92a6a78c0961a8d4cf39b94b4dcbf3fcb9a1886d45839d9512cccb3dd5b106396b65f6a2e91e6b91d2d1a2c44408d34e8f36396a21e20e16df236c328ab57499654c4fe1d0f17a65966df15bc0ad4a8d3e1a4357237c8dd34a7c35ea28c30d22e932c86bd565555da56d551269d967aca9e30eaaa1c35f739)))
(k 6 10 0x181101548911bf0d709557e95962cf4b89133ae931518e31d866f87acdd4e1d2a942c61b84de555433a45cc34bd4682fa9cff33da653ca73fcb090fa9c4cbb5a8c321ab932cbd0e270a347aad5db39)))))))
(br 156
(br 100
(k 7 14 0x710e338a62cd2241fedf34df6708c74a5e675c54988c5262fb8ab945689b72be493a3e49e2229b27455317fa163e65e949111fea7ced0b1ef292ee8649cdf40c98bece5ac87cb0d3b498ef8bc34a6ac2246fb53c8dcf66242e2a2b4a6cc515708e116b29408bb1865aa061a2a420566fb1bd22f5)
(br 90
(br 148
(k 6 11 0x2ec709a23e4bb439153b50d2ecd14086f5e86758a9c76a565e8afbd51545da649e6e7db3c669c30f)
(k 7 16 0x7fd34e13440ce69b8470ac4539a2bdc39866f8bd302e18b9f64fc9fcdc8b2171b76c54e50b29a31b1949d385ea628fb72861c6c9d76be4709e6819f61be2e5d73d22d9a4dc779f679cfc98a2c4697a56b062a33440cdcad2968f86938662b9033b7d034fe629d7689d1da65cc4c572c44a581bd2cd249d021a66e49df20dd624ad7a3ae1e3e5a624e7cbfc4fb0c76baccdaa92b22f3b4bc5eb4c75c3d770d))
(br 105
(k 7 13 0x18668ca48aac486af461be4869fa394fd315f621a4ea9cff618fd68d5424694d1491d55fa53dca1962a15430d7a7c9961b7d21a7c85d202ad1c2fd15b0d1eebd32da41d6619fe70c5c8b9fefb8a9313edea17a70b1c58a04ff7e9171864dac4ff8691b3edf2405a28d)
(br 125
(k 7 12 0x3e468bf4a6c35312c494c5486c4418eed9494d2c47fca494bb62a1da94d4494b0463ac61a43622186b1186e10de4c58eed7ed54888cd19af7222df59962515722b488a04b1639a24358228d8665063972ed2b622749ca48dea3d5453fc6090b45cffbd8ff2ecc46fcae2a2c4c37e955186b12e61a8d)
(k 6 10 0x5c93d76aaa72c4456bd4819cb011455e9862b95258976fd2623a5fac71be4c4aac8d3b4a5fa37e2a31c9d16674995da3b4f98693722a76ae4768e97e98a98986c746c7cc351b0f)))))
(br 148
(br 100
(br 138
(k 6 12 0x3d509245111c23ae623fceb2d692bd2226d0a318efb4dca6b4c997a982718ff73c3459b34264f339d17222b5988b560962ad)
(br 134
(k 6 11 0x3d42c6063d57709206f71c60d4bf7d94d30e488b3709e45fc24569aad37a8911267f166d3122a37b97b4dcd348ddf270bb34dde619f6709ef0f)
(k 7 14 0x3344c8915d90a104e166cf4389225a8b14292354863ac4915d847d4e1ed6a712a23a94a91236e13688fa9cbf27eb30aebb2e891c9d7527ef7326bec6c58977099e8fb2bf1f2133db68a721c9b104b2b84b1569094dc53a44215668166bd460466c3c66c267b11)))
(br 90
(br 121
(k 5 10 0xbb0d347cfb7aa2aa7334918fb8a99acf222f725eed)
(k 7 13 0x5e903769f2bf3347cb3c33833a9c77136bf2a2837584dc54fe64ccd8d8cf29aa9335ef2b21a7690d19a7f5151527a86b14888c258aa486c2dce1fc768fa73972bf47c76b3e464f458c34bd69aec2c55186a2a2cdda18a5362a88bac5c9c2ed10ef95f8ee668cd22ae16783fc34a919eed7bc3c879a6688ed17e2fdeae126d260b5ce434ed1dae143835849194c33144532ad))
(br 60
(k 7 16 0xb33e4ed2b4b4969568ad2f4d5424f94357622f152bebb42656275e65150daab4c869fa45e068a8a71d72b132ad5f9e7370f53f69e8b90d848fd17626e067ebb5175fc8c29c6197251c0c53c55222f4939fac718ecf166bf569157986745656fb21a628c130d4a3893a2648b3bcbf56877a94715d8bf3dccf30d670f1361d72b538d3599464345e8e2a72cd763ec5cbb54f568bb2ce1ee7)
(br 50
(k 7 14 0x3faccbb30c4d9a2cf11730c77c261a9f8b930c61a750d7aa8a16685166568ef53aed037e90d2b62ad30939770921261c3c4dc0e1a304ad8aa8a30c61c5c9ec25fa16468aedea43cb9222ad2aa9d76afc8693a3f498d151528d5a3b470b3e1e43de654cf795887c3493bb4a92f715516aafb1866aa365e84d99b55769571a70f8690d3362a5568a17da79f633613310ba9116681305fae7)
(k 7 12 0xfd4351507ab1c674d8913cd4e498f327ec71fd46fb0fe43546568ce878c342576e72124e9525398646e562a515878d514ef54357645c9956afc1e9669b90e3b59e3b58e2126f2f451a1e63c3453bb424f3753545bd98b157d8a906f5e982a30febb0eb37976b30fe56a9dce4f43ee4e5d8c381a130d031434c3386d66897b7da131569884a1f0d3e4c521a849f71540c539a2bb1c2ad2a57f55)))))
(br 138
(br 164
(k 7 11 0x424cd2569b2b2a93f4958e39dad68fa62f30f234ea62c45ec9c69c6eca4c498becc364927171344d393bec69cde9aff16b15a3ed7b6516261d6662a68a697afb938bb2e53731e570b26254b12698eb859224ec69cacfb47e9a1ce5f9927d9972b1f6afcc6b3170ccc34b931e6231e5649d3717f3110fa9b445f96ab121ae79d9e64ec9fcde2eed)
(br 158
(k 7 13 0x79b4c9da5e2d2d325ee71cf553eeb2296ff2c470ced174be9b090c98b9ce799fe4dc44b9d0f97c04555fe5f47fced923fdc279a2e9797222ce546cb93ceb33123e879f61927dcfca5ced171d71f1cf2f7f8e7958df9b9373cd0f5c8c93edc711)
(br 162
(k 7 14 0x4bd014ac46c24a99094055597a363ae5693a6258460c9d2b15570cc56b4b22e37d0338e22445d29594d80cdc6885e9c279dad17988ad3cd17ac879cbce13fd315561238602d316598a129da2e426b280859cbc6fcde22e72125c66237c9b98e6fcc622fb)
(br 152
(br 161
(k 5 8 0x172ed3fc586c695ad488cdc5d497d947fc46be436b256696c90c7af94b49eb2a99befb)
(br 165
(k 6 12 0x40cb8b4c979e66595a3fc7fc6d0d31d32c90c163c3c858e19dabe3fe5e3fe22b51769b8e563888ae445c349dc6d6a4345d73bb49b98e859e62f6b9889717fbecaa9372e6228d91b76b443fe2309)
(k 7 13 0x15f2aa57cfd315cf3b42c9d9536489d90b619e73f7d9176989930e1e3b517abb1c57d55216a9bee7e4ece72feaeff15f54df6b4a1eb0aaeb90739f687acf63ac96babc348188b3a6a65c8c1ad7652d6b4d4e161bf3f7f8b1d4e5e8b87dd8d5f0ce63d4e762da6f9a33b17eed0c19dc46af37)))
(k 7 11 0x4cb4c4adf68fa5e6993b2072f0f2ed70d646fa2e4dcc522e99649a64be1f012a61e472afcc93a50f93a2e3acb0ae4a1b1e560872752d0328c8b9bc44a18a1d2c7aafd5f3ec50cbf1d69761939a62d5594ec752d279b4c80b265f09)))))
(br 136
(br 158
(k 7 13 0x5aafd2f1aa978c395b9c8bb245f8eb2be5da02e7979317da965166e234e718a739c279d145daab5191c0c27cc9b8afe799373ee5e234b51aac991bdc9d8b99193f8f96f11ad5988ed1aaa923ec51daefc09234ec6abaea30f1924adf6325ce4c61e256b54bc71c3c5d83d4e9c6c92aabf6288796491555db09)
(br 162
(k 7 14 0x2ecad39509131569d229672c9c72c0c98bae1a3ad7a2e470ab4bb2c28fbcd9ab517628dca5e891d34799fe98b345dc356ac51de7bb547ca0611f42eab274c5d6555371173147ca6c252345dca2b602bf0993ad0113ae52ce5e4be6e8f931918e584b9c33853e07234fec6b8951aa96d849e6fb)
(k 7 15 0x16f2d281863a975517e5ada64e49dca3edee48d5317e779cf5584909b6bb5995d440c5ac9ca931cf73fe6243dd2236021a25b5724de1e40df679127989d226221385095d57240ad5da234939feb545d8a2d59b4d1ca5945f87f986c90f45c8f272ad7024ded34d29b59302b1a7672d564e0b5a594d9bc9c64c7d573edef0d1928ba1217e9babe39647273ec93bde1a3a461ac2849c2b57699b51)))
(br 128
(k 7 15 0x14d34c8d85da34dfa68ca6345388d84a2f4d7297a14d384efa797184c8c89a132f39ca69cf3b7e83bd1afd5159a236bb212426469bafc53986276468fa12d37a8cd1fea5a6e46e2e9186d236bb275ab4d315552f593311927f9a61aae734d4b8b9039b8eb34c5fc5e564ed2f53e1e22e5f9674b4ec8bcdd5543e363551b19b0f14e3569630e61a3636648ef27e1f4f11a1a6a733cc32fe361f53181c5e473d)
(br 134
(br 162
(br 90
(k 5 8 0xe92ec1ad02468c2748bb3ac81a6cc31770958d3493995424f74f8b230c93a1d76f9)
(k 7 16 0x8b94f98a12fd162f53bc939bef915a31c46b7c95badc23fceb5e8c3256185768d5892737df222d1740c8bb7e6e564c337d093e6aabf21254e4e5547aa12e12f6463861649dfe55453aedf21de851debb8bb4c2fc9396f819cb2370891b869a2fc4fc8e76849517f870c8ce51c2ff989231c3559792731cf734e564adf25262efb25648891a6491247719880cd543fa3562424cd1a72b46df2e7))
(br 152
(br 139
(k 4 7 0xed1de9599248d763259b1b1be66976eb)
(br 149
(k 6 14 0x13d1f6324b54f5bf4d1aad33dc3fb3487aec849097d9db2321ea5cbc42696ff2a30b18e7b9d63b5773b)
(br 141
(k 7 14 0xb532487a7464d4cb89a3ac8fd54e9abead253cc32ece50c6efb2965c184d53cfd3967a58ea32315a42646e7296b18c92ecd3a78c939dbe2ed6361c2c73957849035469e5a9099e9ef3b1ca2e4c33ad6a2e5ceed)
(br 135
(k 5 10 0xd32972f29a2eca8b7df2818c5709ca2e4b3738b377c8cf7)
(k 7 15 0x5bcbb334df30cfb2ae76a7a3b446b958da8987030dfa6ad240cdf2eeca768792d5750d2e5a8c2417279234a37d97e5a9fe5a5233d4768997d9e47ea34d33547cad55a162651e5222bef5384ef2134d5f46f94633da618e12f9286ff1de7c9ff3d2be3ed4b97bdca794bb589b0b648c325e42646bf2c6c92c661ad441b4ceb5d96f52c5f9725a8b9639a642577232969bbfdcb27)))))
(br 158
(br 151
(k 5 9 0x53cb591a1228df640cb5beda658eab2712758ad2425830f)
(k 7 15 0x10f21e849ee5dcac7bcdc4e91a6290964c9c424f94dc7cbed0f0fe5d946ed2d64e73927324b5236e73dc7cc3e3e324fb2d4669cf0f212eb3dc41aee573b1ca4e9a639636394e72fb553b42b5c239d728d24eb5a88b516a87bb451916fba494b3345f9923057669c9c66c3df3232963e5490a7519516fbec84ad4bf1f6d3939519baa67e8a7212df3acbb95bfca89513952b8d93bab92b75a3e52e1317))
(br 151
(k 6 11 0x76d2d0b1ca56cc4d4d43b7a1639479206bbb28c317669ac45cb06fa162519a6fb2d4edaac9c84c7d17)
(k 7 17 0x212a1887b86a243c5f8bf7c9ee63becb52aa555f633cbb87bb64f3b1765f8fead9876783e6ca395f67196a1f5db272069b1f23a5da2fc8d6ad443b503589f2e150e77230aaaf6fb52d5330cd3939faff2a31742c53c7bcec69947277c94d769ce53ca7c9e16265fe59463bec5fc0ca8bb6463262f37)))))
(br 158
(br 126
(k 6 11 0x4ed1711a7fcbc6f89b1768d1956991923938df43cd3898539872318ae734cbf8d8d3194f94e91b39dff31)
(k 7 16 0x39472861c3d134feeaa2b54ff1ee13e6f8dfa997f2334e362a71b7f8bf1f6652d53af524e8dbb4b90f54be3e898b51e65f8cd979cf6127687d4c32dcb4d4e91fa29723ed1f39d0f44dc61ca6497f271867d8bf2e5ca5ed35532a7311f72b4bdfe0e12a6c9a597e69bfd595a4e743e360ff38d935f29b4b39e2e54c5cb9c8dc3c58afddb09))
(br 152
(br 126
(br 135
(k 5 10 0x256df4bc63c0c46aecaa94f1f261a745db544db1e46898c74de5f6f236f7)
(br 137
(k 4 10 0x1aa95aaeafa5e7f8c791afc6fcdc85a06d3)
(k 7 16 0xff27f0b2aa52dfe2ee16d31a7373b485b9d3b0a73b476c24c34697e2eda6544729762955a8d212bf34d8e10630d7e2eda7550ea5497a8d6a96f1f67934ca94e95918e8d9a2619be849f75529f0b3dc5bdc27cd14cb230b7aecf76a8bf639554ecbca694d34c769eec7276472b08d919da9b8ed30c61a123b57ea5c8d2f3feaa42e8a7b8c72ab4d2bf454246acbdf727)))
(br 122
(k 7 13 0x669fe76c6c193279b9770b4bcafcac53e16afbec7b824ab4652a6ed3363649cb13353a2ec84c9dab230bb2fcd1326962d484b24d1918c99b8f96992745c8b9e6c90f2bf1e6d36385dc255123e6691b45ea27b86d2461246eeac96a8d30dfa5c6d177fd342d4d38d93722e63d35627d8bf27eff194c7275c248c4cb354d7c8bf15a5fa35ab45)
(k 7 14 0xbf048891549b5924e91a3ccf914e1be4e6f976c91768d84d3448ab48d8c98f9ce5356a2b493d369e43df6554274b32ed922c6aa2c56a1c51b4d84b94469276a96a62ba4a6af430859922c9235f224673c6cfb3549da2b3458636329aa0b15ac6c5fb56aa2ec5f8b15a8b946a93232464ed6a4e98e3557f555b517848b511b5ac269a40df6ed)))
(k 5 8 0x6a961a68c55e8e77ecec584bd3f64639d4b8b96d8fcbc45eda2357a48cd33dd4b3edfb2b)))))))))))
(br 86
(br 67
(br 125
(br 69
(k 5 13 0x5392679cfc3f1cf033dc818b951926df1bc48dbe7fb2d0f14671a7c3186349a46bf)
(br 135
(k 4 5 0xcecf1c60ed069f0c6bf17e52d26df)
(k 7 14 0x47c2b0ece31069f27e9b24c3e4e7278349ce85944b33794b06f2764f635d44848a87c6f5392627cfce57f9511fe344c94ec9c41cfd3ea31fe26e7e18c9b4dc8328c9338e066709b19c6b4f93b107030ad4e65929435667192627c6f51bdc52d0629c5ca0ccf4d84354ba189ebd83b81a9ccb48cc618c831ce4a5f2a70775b0de1bc5650d370b1f28ac7c52a76f75184e98d7e29d7f196a319d26df)))
(br 100
(k 7 12 0x40c252f57b9362cc91a7c9b338ff252f52231551888c54f575ad426cf23f53a49824aa479275ee13670c34c53f48da52f526288c5546a71f2405aa94890b34c1384a1bfe1a4a5fa0b2e7435213f62adf1663d4adbfc8ab8c8ab5552434f50e2cd3c89f3553a990f51ea7fa34e7519aa45467356065f88d2fcd56f9d717)
(br 95
(br 139
(k 5 7 0x6b0ae8324c729ea899febb14e3562685926919ce8b)
(k 7 13 0x81a22671ea889febb1263d6068b25224dfe3e5297a8f58988b43dc21c486c44e175ad455e0640e7e18cf53fd135d89da0d1375a9c8797640d0f5ec9d8bb94a4687c4d16207317a90f70888c3486a75d6ed091868e18c8e17a8f59093d43d1915c21d4c86a1e8cb54e7948489294ea0c93a7f138587a9da81cc5211ab3d7c88b2266340e764f49eb84f51aa7c94b85843a9c9d26df))
(br 115
(k 7 16 0x17a2f4c641b7c7b2265aa7e819c68b206eb276419114048dc34e55c82fc0cfd16b0f47d9a758e37faec3ad8a5c8889ff3145d2920d76931113e576769a250d722347f90c7b5e90d40ca2a3676c64758de8dc2c66bf4ee4646f2730b238ff17adf48d7719a75a2a7fc7c5c9bd0647dc62e5dea30b96f9d62e437af4ed445469b22248d1f46d72294ff608e362a7c2ed4a2d50d4ddd694a26b3)
(br 135
(k 6 15 0x830e3086f74191a9f0ec5b84338dee9b18c4c8ed4356a9319ab3236345661ed3e67222eb04318d6eb78437b8ae719268b1aa5a8ed418c143476c6d9ebb106262f94ed763e53620d3edf)
(br 90
(br 145
(k 6 11 0x3dc3a493c3529769cab91e6cd1cb130bb76a5290bd43053a8c9198d97242e5289b845e6363293a3d5da5261af9)
(br 165
(k 7 14 0x1c43cceb6691f23ef724eef86845bfc5dbadca49ceb8ac443ce423de623ad153bcf7485274dc8b40e22d5127a8a624c475c7e221d693a6f111cb318c9eaed1465163228c9d2e622465da485eae114d1eaed43662688a8cc64e49e225e642f9)
(k 7 11 0x889da90a148bddc2fc7c94a7e40e767fa6cf311f396224fc8f9de716a93f1733149d29768b97092779a0c9e93176b121ca52335c2608a9689bc799533948bcfd1551965385291e74f938cd19a7aca45389f272a67cc85ee32c9f996a72dc66a7e061470b31a6acec59947178d8d51cae13b5d737)))
(br 70
(k 7 13 0x18c70a8cf30eb1c2ff5193b8196b4ed1779d2c28dc24edda6a9bc8a85ea8cbb868fd7f8676aa0c7c8e53b54a4c5ea45dc237cbb1da7ca42f518a49c8551b84aba069b8690d29476bd4bd5c9272edc7231ee8d9d60f3111bd3b3fe9e18c83b5a163fcb78b8fd688b77688b06f93a074f146d114eed45e4737)
(k 6 12 0x3f4ed454385ca3aa22a699a3b62ab90ba10da28b8eb122bb768c15e8e528c6d70c34b19ee3f49b1bcf3b286fa9a172922e2f5be3a57675bfc7593b24c8fa9576d5))))))))
(br 69
(br 95
(br 117
(k 5 8 0x13f27f3113b3746c53bfc418c73b2b67f8b55ccbcb5915769bf0b)
(br 127
(k 5 6 0x14b464548b98ab4c69a26bb22efd1760deb549a2f1b)
(br 112
(k 5 7 0x3b4fd1ca87ae46f98b2f86e87a770d09dd2d1949a271b)
(br 122
(k 7 14 0xb10612c4fa338da3da9c9f2645388d8ba4469a065de2c7d89110ab727cb92464b538235dab62e5273b1be09e3603f0346d3b6a8c0c5501485293b57220d8e5f26e40e52a2a028a9292d543909a6486464dd7313)
(k 7 13 0xbd1db2924cc11da3b54e7cb54b58e76fc6c5ba747cb1c20c8616218c83468f6a740c9f2591728aa74c503404df2c62360687bb48bb94be2f681a366fa9c6faec8ca4e761ca8ca4687bb4ef40626b9091a35d27290327646b7cbd1d269a067ec5e3a4a480b7c9fc5cf9898fd3e5324edf691)))))
(br 125
(k 7 14 0x9d8aea30ae2c48d132cd096f537865dbc8cd6c69c2dfe4a53b87b1c9ba4c5a8790b94da768d2969faf4932783eb185dcf94688d4192c46a6dbe13b8aa2f310f59fa2f214a52f7fa9c7c9111bf153b5723b4f94545cc854a31d157a87a9c686c8519708a5c5463c852f7fa7c232cd304de4a5be17adf16aff13d4e26d3ee7)
(br 135
(k 7 16 0x4e43cc9188e9e0de7658cf7242f33b5034d8778993b0ef135dadc9319c4d8775db9c30a965d9311ef4b1ee71a03392ee9e22a20e3a912947726ddac726e4ed8e48c91c4d3b5d936df15b344ed2f8f711a38ef6354ed2197d7217c83709232065ab8c573dcc14da7c3b4ef5b93e6f926eb)
(br 105
(k 7 14 0x1c50b24c5d8a3779dcf70f21f5195c9391175ccfc798d5214795ccbc9ca5eef4685f1732fae4eb0fcef4988aa34831de889ca790a319588513d491262185aa7792221652a55d8e12e221a9b2169a2e4eb8b9e670a356aa72de8586b3de9e26d321447a88ba345da797d4ec712f10b133ac6b11c772795b29e8ba0c6b4bcdeb7)
(br 115
(k 7 19 0x29441b34315133fd1a475313154a44d26689d63fc28a94d1206eb5e8eb588146327e8ef41ac47b3159a3accd5aa9c2f99c6a85f3ad7a5aa6c6f84f7f9de5a893608cea317a4d88e5a919669bca986f81a2675adc528d54d9d64debe26f5b0b741a9e7619b3146cff3ad329f)
(br 90
(k 7 17 0x1467993f49a06475ee8d874cfc799114cabf213952f276f72230322b1b9b911354ed1fee18c8608e35c9a3571ee469f126cb2ec1385f20e7e198b926cf53865e2ecd1778830ce337f8a9152cd1f2d11e6c53853e52c4f99a7aa2670c8cf62e526a723627cf93cc99669ea194668da71265363cdd64a5c2b7)
(br 140
(br 60
(k 6 13 0x2f9727f9dea71de10daa5cadc6f17aa30de2950a5db1c79a069f11391a42df17a4dd6e2f8a71ab3f3dd3e3bcee27d8e4c5be48d4d22f3f90a0c7793f5b9bf29)
(br 55
(k 5 9 0x28c9b2e51adf1724d9c2b71aa355723fdc29f0b11628d4893ec71ee709aacd)
(br 50
(k 6 11 0x28c48c9b9733f1ee9f9772f1c2ff3bd1aa708e97a5ca9c53aec5ea8d1adf0f73ccff3b490b7d2f46b1c3be26819e64fd06b7)
(k 7 13 0x8d8b946e7e17c5db565e07ceb2edfe77a9c15cb93545ebfd4e29d7632d3651b7c919e676a2a3f5be3cdfe97b1c778ef89a0679adcb88b91c452a14a232c9b3a84328de646cff70a7c6a8f73a46b1d65dbfc6abbd4e0ff5da34cb28c7526dbe061538ae8599ab93049db2cf74f94f3fced1dadf04b539be76a7d8e3553727e7ba7d6e83))))
(k 6 11 0x18c9da9288d14c50be5363a485e68b8df2dc2fb1e76a52224063aa290376879214d12ee1ab90b15393e6a9725b976f50cb38d4ee129e2ddee7794629d8e9b11d3f53d3b5be5b9df13))))))))
(br 79
(br 81
(k 7 15 0x46c3b4e15c9fe86a0c41a34629a2930a277182669c21d6799c2835c90b8d870ad441b7dfe3b4df63c64638b9689fe3fdbe3e454a345c9c27fa0c1d99c419dc2f8ee3e972679a2935acdc63866a0d6a3d51b231c64193a1c2ff4285f4982894a8324c869ddbec92228ca3e6394a4bc5cc7c3e83e7631cf3314c921ae129476a2ab993927196931070b1971f38dfefb23e23468a0c7d99e763b45ab34eae7)
(br 99
(k 7 15 0x3242ac0c3e59224e37c0df65f9ec29cdf649da445f65f9ac7f91d7a8b91ee475ea8ab24a7c6467c8d4e33cb949c90bd48fbfdf61aaf923a9b2e4f52c6ff6f87cb7c455fe04d36fb2fcea1d491ae4f576875454cd49c9d2c664bfd328313626e1e58ca57db8c938ed1dae545421bfcf533506464d6f3)
(br 65
(br 111
(k 6 11 0x2a268a146d16af701d90d9a759214d9e4429c2c10f743ce78e87991ae46491d708b57a8e15c92775a74a7919136758e9237cb547dac61f2b532cea32532325c2ff)
(k 7 14 0x5a8c132cc97099a9d17ca526c2959e49a3eb913ad52a688a76e31aa2a4324fa485aa794fd6a0866aad486c3d197690d21acd295a24ed237dbdc27a1646427afd0f2b8a742c5f982878436886890d6a578685d1ac6d4e8279e6b51e699222ed6a93b1a33f193271a260e7e4f7f8708b5688b56a9831914e5a90b4cafc5ab242bc3c3eeb))
(br 111
(k 6 10 0x11d1159da3a469ac608d56493a1f56a4761e3fdf62d49b57dce93093214d55a93b7d9ceb31961ad9a5297323)
(br 117
(k 6 11 0x17ea70d71f1125a90ab313f1735f09e5c94e6ad2d6a2e61e16a75738ef64a4c1726ac648e13e1ef3)
(k 7 13 0xb50c94e97e4d96a608d5469ac71a142d5c66a93a5ca4c658fb938794d8e32f9ec598718f6851aa68a4c9d086995a870ad46aa65924ec6aa6cb97d8c1214309ac2f90a549729346bdc3d937464fb4984b598a722a709965cb8c3fe326495f73a4c4cace3638c2e56a529f693878e3182fb4641c2b53edc676c3d362747094a38572fb1ea4da644689b879ce5fbb60667))))))
(br 95
(br 73
(k 7 12 0x29c39cfa8b9db132522496a2d53af50f5394fb4287d488634eae4749ea70ac61ab2715c7297d22444ef474f51fee15a8b54c8e9384ff8b92f0de27c9df6d30e15a91b0aa5461a3b5824a636e14289496b1b12942c342b355ea44c6a8dc3850d2b9aa4c4ca550d646cae418c48a8e986b05221f2f54342b906914eb7c6a85f10b5534dea4c485297177f861242b50e2ed5c82ba1adf0af171ed22bb)
(br 61
(k 6 11 0x3842262620d23638a6a3529215762e4ff75a9cfb2cc0ed5db55ea7f8b5708837588363a64639f691)
(br 89
(k 5 7 0x35486bac3ac98b7cfa9d224e110d4c8ae2ee2e91)
(br 93
(k 6 11 0x1233acff20669a448505c9446a984b52143b5727faa42b93b8b8f96f99e91468f524e69bfd131daeb4c87a9fa31dda8ba656283)
(br 91
(k 4 10 0x93a5244a9d1726506086f535b4ceb)
(br 65
(k 7 14 0xcf3b12c793245c8d21f4eb1ea8a9dab91eac722eff5496b3d47094eff434d55a9828d2c491923a68b10fe76455aa949c2679037c9370514697ac73f49fb4e2e474f921ae10552fa1e3caf5be9122a6a833b4dfe0f2356a2918691544c6abfced63a64818ed216f51f27aa44eb4c8d53d4eb1277a9d6ed2d317588ff3ad929d)
(k 6 14 0xc70d3469e43ca243ec0c44a74818488e154a2a195d6d30f56393b329d703469925e86d0f53ae06384eb69a350a0f303122d34c8c73846d3fcc61ea7f9d67d3253a6b)))))))
(br 91
(br 77
(k 5 8 0x539c6b543c20e3287866ad646f739c768c53cd6aeb0832070f768834ca46c7)
(br 65
(k 7 15 0xa71f4a507aa1b2723e1f0dd4e3f5a28ba448ba24b5122991192c51f488ed2d4a76a834e1e8f9de91246f5869c6bb2461a291236323561e0dea72d499345a6f704b2ed2223a913d62e1ca8a90d2e47787a44f5768729a69133532c7)
(k 7 13 0x1224690a430f20ca86b4c32bdceb468854e9ac1f4991e5a66f32c38497a2410e4e770dda65bd763598c9191d23af53842fbf4f7699ce2348993ae7768b910f5d9ee215a691295a238c3ea74cd3856a2d4eb539ec8791f1229969844b4cf6b3)))
(br 89
(br 55
(k 5 9 0x19a386360697aa749b6989d26d46cf13a24c62ad5c220dea66885518931e536df07b28d36e7)
(k 7 12 0xfb12642a0c7da6c448a514a570ae9d435063ec8c992275f6572264299451c34f63249d3ed264db3c529174a52629536e70696fa5e7b8fd17628dbe6ac65061c24d98a930df709ea66b3ca35a89082b28e520ad2708e46df7d8bd1629d1f69b13a99698d36489b294d321a4e5beeb0cafd0eb54e3e3ad265dc3dce77))
(br 93
(br 99
(k 5 11 0x22433dda89a067f9e613c2aa26719fa72a0ca31ee468d1223ca7f0f)
(br 83
(k 7 12 0x44c7c9fadf47c5297a4894652c9f93b218ff4284f8fa0c9da3f2346c6410ab9276ff46841bfd7a668835286b0ae3b8a57c9c68d4886b0f67590c50d0691c7d4b4cb9c47cef4692220d32198bed329a2a2771be6b23e8323e7b3cd1ab5)
(k 7 13 0xff8ca0c2f4be2623b572899113e9ea5f5a91a5bc769d2b911c69bfd0d0ec429293fcd348a1a574191b0ff41c6441c8d46cf28650d1f41a46e71be194b147c778636fc346fae4d548841c64a78f54a51777b4d2f1df0f29646e1edf22e46d0f5c9175292f75b9d2614a75b9d1b2d54677)))
(br 73
(br 115
(k 6 12 0x264488819cab90be9b295a6214a93242a652b56f91775a9c673041dcb937c6e5288d9dcdf29dfe649d6a3)
(br 111
(k 7 13 0x48b2cbd33cc12a4678cb3dcdea33543b83fcbe6f0ef4b6787f9df37465964dd363543bd2d4eb507f8ff8c91a33ad59e136436334b19d0b6597a830cf252fd1fb0d7086f13acf4d94a384a95394675b249da16819512169d518cefb2523f53a86a36384c2ced133ed970f)
(br 83
(br 117
(k 4 8 0xd15abfcef18a5acdc68a0cbd07e8b9ded3)
(br 105
(k 7 11 0x371ab3f45c419174a4d15a8771f5462c50a491292435f93a564da2e29a4a5c31d445179f8f5122d54a65e4359f5114f94a22978c53967e52dee1f45c8b9218ca62a1436aa49e1b46a99e912a46e46cce1d2b925f0d4a48bc6d465f)
(k 7 13 0x329730319e3bdfe4fdc2a317a1f57277bdc519fe678f728c674648e984e1344de3dc688e12e5474b1730319ad4678d17ba0c5a87d8d8388ee44bd546c92763246493c339bccf8189fb8486bd4b927e5e97265bfd46fb)))
(k 7 15 0x16acb1a23456aa32363d5721dd3a7d8b51925a9944dc3410a8e97c831dd6a879f6b91363ba75ee2447083b886aa3fcf31ac6e1c2852747794ad45aa64708e51b92b27a5f172523fceefb69876c6c8340c5556a4ae2ed31da4c56b0f16ac93ecce194ff06f7f9ea3dad4671de3fd6a52e2ed332546cf))))
(br 81
(br 111
(k 7 14 0x432323ca34b504d6783d58f51468a75e88d1d4fb11aa79f8f252a0c33d1a7d9ce6311f649ce7d8b1bfd1a1fe8d3e88d0552284546d8c21cfd0627215e328d0a2fb39d224fcb94d8631642fa447fa6cf26f0912a8552259239d4a344915e87da947dac43f50abd3c9dc3d42fa4446a0cde538c92949114a893b8cf4dbdc7c8f539cc9589a29d)
(br 115
(k 6 10 0x8d279fe349de8317a7b17a3ecd3305fe29c5ebeced2d53640d1522e911ecb5668bd5c9bc5c88d9d896555fe3b5365a99c3fc91d2dfa474c9758ff8da0677)
(br 125
(k 7 15 0x13b11a2348bcfd061628319d8e11cf64f0668b12358e832b8668c6a73d83dcfca1a768fb1cce2e49da3e8332c9eff129938839d849d062395c7eb8e9eaf8837f927164791a68309c9b18c42af4384d31e46a8d0aa4e8f2c911a38d7a7b539bc588bd274de1b95f6389d05ec78f92149c7a9cac77f8ff529dc2763331cdef7)
(br 100
(k 6 10 0x573cce3294455eacf19a545ea275c2b51dc8a8f92f29b0f245ce230a02f527a869c6e14693a21af50c6cd38512a7)
(br 90
(k 5 9 0x20cd34647599e26e1a164a90f9aa8f2cf7f8d171a343e4cd384edaa89a3c9d477)
(br 105
(k 6 12 0x639bc1bc8a54a0c3b26c3793c5ebbc7e9dc6791f41a16778ef17063122cf45e3a708853f4e52aa7e9cb4f0bf1758a9cd1)
(k 7 15 0x9b065378f71b0f5314cb5389b24ecf768838b9a30d28a3c91f1cb4f4d86f3e64e53d4a8bb1c2f8e93949b638bcac49da7e4edca3caf48e8c72071d4d8e97f9d63fdc28d5385c89b53af4cb3dcef21acf1d4a52361448ea6ca5639de1c4e167a168d7688d1e7451d4c5394a527290a06cf3be2e2f41952286b3da22151734453af453b9475294ef19)))))))
(br 65
(br 101
(k 4 7 0x19ea9a168fb7c8eaa70329e37e32c7)
(br 99
(k 7 13 0x1452e51335433d1f0de762645eb7d1f93858c9c8d2a5fefb0695e9aa2e51a258fa66842a2a445ca8d33523191321f51a3553ac92a2264d54885f63a8d7ab4c6495f18d1a4ed7a245321ca7ca9c889f291bec8a9158cbb48a8cd3ca659e9f88abed131f6d3465fe1fa52e327abb4c92f9293fd1d465be9b1297d8cf4c93b7689947dbf0f)
(k 7 15 0xe7192252cd274d12e4b59f8cd2d4b98f8a91f65ab34669ea52b245ab45ee1aa4eb24d12d5be3fc6aae4b57586f37c9dbac795e8b9274d110a4751a4549d649bc4886339d1a1e54a3550d275931f3bc544e1469deb569a9c5c81bc9efb265a63243b932436f919274bfbecb5067469325e93adf1125450a488994e88d5ab4d4ecf)))
(br 61
(k 7 15 0x31c63b4c23486a64ff638de31d9f4f10333d1aed206194ae274ee3784295d0323e671bd72fb2d47b89b638a90de1bde6319c61985f91b1c818ef9199d921033cd8e8d8c77ba363248c71bdd035a890d0d2b48d3f38c1f94393ac66399f031e74b24ef77d94b75a9cafa524c94e8d89ee7)
(br 77
(br 111
(k 6 10 0x4747eb248cbec9cb9ceb1438ea7eafa6e50c58b9d0f47c42cfe520c6a71bcf79dc0c53d4c06675b24b59b8de10e1e275cf13)
(br 115
(k 4 7 0x222b53aa525e94f2d532d3)
(br 103
(k 6 10 0xed3ec1e51a48df66344c162a72648cbedfa29cfb8a8a790b4c698f37d8be3186376c3c18e8d76a9e265a625ed350df6f7)
(k 7 16 0xa5234b12d4249518f99c2d50a5f0919928d11ad3538d33253248dda1a691c7cff7db1c908319a6a7192991caed23efb639dc919f609ea50ee991f66714a5f2344de5e9f98d4f031a67fbac38cafd3d324dc94ae5f64eddb0f08515f384f3698c72f43cc7e468d538c74c897c8dda31c979dc577d84f1e4b59dc6b19d6a48e1ef71e62d49119c33a760613a589f479a35a66f086132124de33b4ceb53996ef))))
(br 53
(k 7 15 0x37c3ca946f0f22a337589a262b4ce70c740cf318e549aa63152c99b844cff35632c73dcde33c63a4f033cdf620691325ce10c6735421bde464341f63a588f547522888852454ac734463911428dec51ea70b25a63d50d44c75b54e15aa34354fb1bee734d22244c9668d31a6235927d1c552990e70de7932c62b25329d)
(k 7 12 0x46a4446636672c69f9fe3d4219f691232a91851a23592c703e97279184e146932474e12a2b126522d308d0f2fb48a461bc6fc8c395224c912fb11ac9638f502b9ca0647e4e9122499698c248c48cfb46a4467b4ccd14ac9339dc1e4c919c8918e649bd329d))))))))))))))
(br 77
(br 148
(br 140
(k 7 15 0x8eb7cd30857e879669557693b37d6f38cfbb191d226df23aa9a8c3cb1bac87bdc3069da3edf3eea3032ea53e0a708f72a67bbf50316ae13a63a3ac73bf5922d4fb29efd87cfc708bf81946759da535be54cb1d353187843ec73b52440ede97d0eaa1f6bd3ac7fbf4cd64c547e8df6687d5e87d3ace9aa8df27e69bf5033de3b451057b8c5879438aa06f3)
(br 100
(k 7 13 0x11d07d4e67a8e8df4e60a245312f62a5846fa05fac51c54903ee5ea747cbf818e7878ff6998e17c7dad4c730cbf305be37ddf0d0c55399e29477accb52a5a6244c3aa411549c39f630e1a84902a78188aaa4a5639d6f5)
(br 135
(k 7 14 0x2d4619f66fc54fd2aa8a8769d6bf1c4e35a9033bd6e4c53b0eb4283b66a2b492de7bcdc91bbd670d0ca335494c4c33ecbd2162a535214253d44473c74cd29b155a8c14554a4e4b6986b31ee4ee7266c3490c7e0ab91064148aa0a739633b5c90d758bd2a2ed898b17ea624e49db7c52bb63ae917244e9e4ed371fac36f8f93a49baa4bd2cc7cc4d7e1e58e658b956cc747d6ec5)
(br 121
(k 5 10 0xc51ee3ad37b59064e69e76c1481c8c8e8993ded647e9e48e12d32c6fb)
(br 156
(br 90
(k 6 10 0x1beff4ec6fc74eb334908cd4167ac2869214eb86ae4418c36f8718e89d2c8eb5bbd4588b15eaa2609a6e91c260952c5)
(k 7 11 0x28cf73ac2656660b7ca9bb4a19d653e1a6f8df7a8df74a0c819826f8f5678c12a58e1ea67a74de1949092295a9cc762bec768ed31df723186206bd749033acdf5c8ef1beb9668a720a1dd665cb7c5396f033ad8ae71fe2948fa9dea295d210aa76290e20a9d13b0d454fd7d93744e9ed3))
(br 149
(k 7 11 0x792c6bf17efb0acab9fa84a7e3a486bec74b9c5f8b39bbf486c26c6106fbc9b7c1bf637d963918cf4360af70bf9b90d4453f73a0a4dd05515513ddda84bac7d8fb7b9d619e77e4e123d43ab2684c74bd3f50d8a8b51f65a8c298ae491b1552d3)
(br 142
(k 7 12 0xeb3dc90b7c75adc379157598e1525abd4f9182ed818c5848b5baced0dedf31e6ebf14f56c75a06a7d565e40e7e3ae3e126b522ac353c8ac4e6ed30b59f93f3ad0b51475d0e42544eb7b8e97e8e98ac14848df212eb34c97c0e1a4858a35662315fa455d2e7)
(br 170
(k 7 15 0x419da17ef5314cd16f0da887dbd59544491ba47db168b0316a668739537d9f6623358a748b1122c14ee1a435571636321ac11833ba4891a68c5a28df33260ad505a1a5f150ed336763d69a24515a296548e863d4cd9e8c740c4197f431074d10640e768fcf61a3ed8b090a92069d37d6d3366e2d68aa1a4610331dea738f5758996f8b523d0cbda06305bf37868bf48dd321)
(k 6 13 0xc35ac6455353e1a4366e9f93f8586fc34a34fe2afb28a2076928a797dc8c8a8538ff434ed2f86991a790391b9c8490d29f23b48f29ba7ed31ee86a2b05)))))))))
(br 149
(br 105
(br 132
(k 5 9 0x2e50d3548f957679df4514e679675f9de446be384cf21b5f97d2c9e967978b98ec54c7)
(k 7 14 0x52a1696b18d5af97cc50e2429ee7ed44a2be47a81891d5f91d73a3442a9572485114745ecc5aa4846ac75794e53a4e52f43cbf454f786ad42fea27c96239d6a990fe5f9ee3b8fd444449eea927f15538f544d3125ec74cdac9892f5c93d435113f42fc554e3d51543d9e435ee3dd8efb27229c4c9d26aaa6424fc47d7e739d62a39e1ec3))
(br 117
(k 7 15 0x3fc66c142fafc47d3f539de304218b9498e259d2ce73253e435154457eb50e75ca6e7a89f8291d445515fbb44757e4e53f18b1d739929b9fedf14e778ff4bd7e2cd9309093a9a6e4e61b0f09e14d4e7b9e6b7)
(br 123
(k 6 10 0x1676331647e5f4b0c7a58b9768d519f4531e1211ab9275375ac8c5a9daa594b8fad667a7f052861fd3f37ec65de96fb09ec3490cdec631e470f)
(br 135
(k 6 13 0x52c739de5f8bf8f8b33144ec048f9ce779f680a12b93f859cec80be5bf531fa7d8e976b16c72463ec5ca7c6594b41afc9ec8c5cacc5cb9cfe2cdbf0d18e59986898af37)
(k 7 13 0x1134fc4fd7e2fd92238a791e4cfb10d7e8c37a90b7d9da2fd3f27f39728fb84d8c5fa463f5da3fc5c9fe837dd2c418afd557e54c61d5d3f739839b8afa170d4ec9d898bedaa5c880ce66e86c549d98e9b9f686bf49d90d6493b7dc26c620ca1a7ec5b9cfbc98e713e7c87f3799ea1921af8b57fa0c5398c889013f99e9bace96df)))))
(br 145
(br 135
(k 7 13 0x2ab4d1552d61a80d24b18ef39c3fae427b369e4c8e325ef76191d435da54cb938e273d1725461a549c657d8631ce71caabc7c45b8e9e1cb4d5555152486d2e13311da84a9a8285470eaba9e7f56c84b3503868e94258f3b23a828fd292f747d864f53b385db39)
(br 123
(k 7 15 0x978fe4893e81b145289d8290646ae4b72c48eaf41b91d14b398f963243394065e04f529fa8d19a7909e834fb0c468a314a6aa34a2c1572415ea59bb4355723e98a7a8b784f4e945719aa791ea7ca963a13eb91f476c64c57993727cd52f2b9232ed72ad481901a48d316a9f3cc7ec06625c51fa18a2d7ca2c7ccf9dc2457cfe26f634f919485ca33d2f1da57e0a729eb811721fccaa53f672fb)
(br 129
(br 143
(k 5 10 0xb79da7a8ed5ccc498d151943476a328ea9e5e58753c9fa58f9394fba8cf44f96eb398f39)
(br 63
(k 6 12 0x20c4193eb52bf0916b2f1775f94b2fcb597a9c41d3c265095f9ce63dbcfb2924bd72264c953931a78b98086553d019ea72d31a6f31750df2f53d4ea3)
(br 183
(k 7 11 0x4f1970d14ec72e4bc9da7d8ed476973d14e32dca8ed1472cdc639ce26486d549e97b1d1ea9ec04a6b254e79cbd5f04f28c799ec8322d4e63d3c808749e64f0dc79a2c67538673b867438d32fc4b19dce6b)
(k 7 12 0x19e929bafc9d9374c6ae2fcce9f1574dd7e19d3e3ed870b3ced7ea5c2427d3caf831164ee1a5c8ce30d8e54476aa3570c5abced4b13b3d263375f95317a2fd3a54d726728c7a9daa893c749da669f22794d4fb1c63ddc2798f4b9785f13d799da8690d7493c6984f4fd5c2fb1e9ea7))))
(br 105
(k 6 9 0x47552a591d25f395a8e7132bf6190d33b3d4bc80a0aa9a7c84b78efa5880b14c9296b153a725153961bf47a8b91ab011498e9932fa587cc74f33250b09)
(k 7 13 0x86870c369e3a5dafd0cb3bd6a3a69e335cf2114f3fb3e53c9eafa863845cb9cb79788cced3167c240f5bc986a7a9e421fccf19b31849cf571f62a4ab8a727dd265a346798b053243e54ebf14efb7e8f912f7c8e574d3c4fb0c9c8e5b18b915946fb9094514a80cc4419927db3612c7)))))
(br 143
(br 105
(k 7 16 0x5f93d84986a7d4ca5a1e7bc74456963de7aa2987111cf0523aa6905a9a233f2128eaaa525ee90cbc3a56b3916a849098e88eafd397f92197baca58bf9ea22828e59fa724e65efb0a77a9d25f9ee1ef4b404f514f5543e3b0314ef322a526964869e172a753e7261a7f5b)
(br 117
(k 6 15 0x29c41c64e732455420ce75396fb6c74b92e2ff9e8e7564c99c8bf97d0ca591d445ce5250d5f86f64acc9c880972bf28e5f032bef31e70f)
(br 129
(k 6 13 0x2ab5348490cf53921e8cb06262b54650f326961f3539fa8a52e8650c5ad2e731d0de5b9ee14ef538d923d4b530ced3a57e4e5f72f172f3)
(br 135
(k 6 9 0x1312da2cc8499c8691d5cb7e7b534e419ea6318565ede73b18e0ade631d6c37cc72bf3ba9a72988c74b)
(br 123
(k 4 7 0x15b1074315f5153f9dc14978b959d2c71a96fb)
(br 111
(k 5 8 0x11d3273b55d5b50ca5931739923b6322cdf70910580a2231d923e6624467b2123a30dce649f739)
(k 7 14 0xc3af63fa2b3b42c548fb5f276caabf2f0f52e2e59ca2a848e54767a61cb0c25159de0c2d6728a95f8492197d0c76909394edafb2e39ece4bcedb7d4c465d27a9f27d866c2482d3c71becc3738e51f30930c5f5bcfc3fce33cd9282d5c718832be71ded3f8c8e50f2ed1eac9a589fd2ce318d39057a59c685a8c51b0df64ed3f0a74360d7e10d4b28c5193f8acee0ac7)))))))
(br 151
(br 125
(k 5 10 0x515311db39272c9424819034f8a734d932114669c6486bdc2fc679ef2186919768e37ec3cf3)
(br 115
(k 7 13 0x28c84946769fc48afc45adc80a9c3b94e5198c7191d869d256480a331d1dec90ff0f848339bc77618e3a7939768e327e64a8c8b53af4768c508e3a9530127291262c98a91532539272d38986ac0498b264228c9ca2e1a2dc7f87a648a8b197e7f07cb714ea319e064267e8ca1f3b)
(br 105
(k 7 19 0x103057c9e5193af52e4ff3dd864c91d84992c7296355322f526ef1928983f2134b18e671eac91f291a684691564922f57088a9dec93e4914ca9c75a1242484a14c3a13151c2a940e3abf126709d6378fe7bc3c5a919243153149bc0d4ef30fe474c91730f8491d5394ba797b798f545626cf)
(br 135
(k 6 11 0x2ab151c70d21a3a48899ab91f30d4f9154357e5bad440a1a40c8ea750d31dd24550d5c83fafc6f59bb43dc62afcb54e91d315724848b8698f0918e719eec3)
(k 7 11 0xef1c257d873f1da7e9fec715fb7a723159a24e96f718aeb1fe1bcb77590d7b8f30dcb6a3a465e6f716eeb9b8b713b539fe40d6e5ec743e606599d658dee9fa5ad41faa71dcf9a58f532ce3086e1d4b1ca12a78187c9c70113761bd50963859a7dd6c911d55686898f561824e42a744c74c548abb5096390d2931d2130123a5e8a776867618f95ad547e9db37212c98186344cb32428a99d3f16b031fdd6bf)))))
(br 144
(br 133
(k 7 13 0xdf3ac618f77dd6474c745b94652eb639c27e0aa28bd72959a4bed72454a5c74eb7484fd3cdf23ac92fe0238ca7a8cc73aca79d63862aa29aa80d36333f29e535f6435ce8c8df29e8ad546fd2c2f62afb1f7199fcc48c9cf13)
(br 137
(k 6 14 0x40ce7394c931c59c3c37c3854e49cdd7e3ad9253da63a461cfd314de1e37c3ad3c6fcddce37d9f1d3cc1cedf19ed39b94f8cabeff103206e734d5f6291d5c9d311)
(br 161
(k 7 13 0x3d49ece5013249fb9439662aa95552e7a80d345f875afc9ebece74f90d648e97289fbec62b9cc99c8e54348aae66f110a71eab5a59552a70316a6fcfd315f8cf14ebf2d66e2e4a32029c8eb9b9d4849865aa9ebd73c7429ce30feada8e7e4745f982811ead5435be56ca8ab73f27dd6404e57b95b2b6738a767a8c24b7ceb2bef79cc148e8eb82992848cf8c9f6f3)
(br 159
(br 121
(k 3 5 0x2d487a0b6b3ed5b)
(br 117
(k 5 6 0x34c8ecc41fba4b30e743e3a39dff091721bcc92fea6df)
(br 125
(k 6 12 0x18b3d17e638fef55149ed3430c8ab4ca3538e73f92658dc63d6a258def050c734ea631ed6ff0ff51464a9d8a5c9d311)
(br 113
(k 5 9 0x16b1924dd163fdce414e74f96e414fe27d8e4161f53)
(k 7 18 0xc531c7f2e484d8c19aa71fe5731f062e4c973a8c5963a29d313a6d63fe9ed31a66facc5e869a0aa5a1ef930ce737c7cb8428c93b886b60a33376286193d6fbe48ec057e1ca8ebfd055c8cd1bebf30eb5b4c70c74b09755b47f62893aac15097a8e75995543c7398ecbbfc69c75d353146af8a36f8829ca87abe8cb150120af5233091eadf2335521e7fba6a75b)))))
(k 7 16 0x54c669538e94f7ccf4b5abf31163384e59ea6257c53b7ccf7a87a8cf7db1c51d2c7d88b1eb51306a659986df2b30f272f7166eb828a2b1464c349e89f869de8a9cae118a5a97953e724f61eb921e37dce7cb362255434df27a9ce3d5bf4b2b69ca6261dea718c138e03531beeb8e979475113ede60a917f87a99f6d314e55c5ad4d1d69d2ca895149af64594661b7c6fbadff37)))))
(br 152
(br 137
(k 6 11 0x73ceca99fb372724766e84bac9d8650835389d49ced7e39cff0315f277196f95f466124766f3f26e4553f40d0937d7ec72d633e76afc3c8aa7ed3)
(br 140
(k 7 16 0x13f2d6354c738e7e544a8a9cb9a1a6f1d28b651ee4f67e87a6f5f2969b94f4de3a67d4c8e91d9b971a19ab4d2966f8b9758aadc4c9385112a71d9f94b37e6eff19e45509639092734f38e061f7159f8c521cd51aa7ea4ccf6f9372c6c733e1f3b1ca7b9438882f94b5fac6c719c5ab7e76ed29e40e86f31d68a9657b94b296f79b96b54cb5c567f0b)
(br 135
(k 5 9 0x31c63cec9dcdd0d39ce33cc2f6962ce765acb1cecb5cfc7bcdce35a9514ecb7cdccf6f9871d)
(br 142
(k 7 11 0x4fc539ea7594f1ab3b1727acfcff5ad2c729d62e33f1466fd2d8329af75a9fb3727e3ac81bb481a76dfa593f2c6df3ae6ebf27e28ca7a2adf18aeb287033a93f27eeb40d7a40d0d4dc81b8e76e7115a98a72fe9615cbd9f9e62e606d3)
(k 7 17 0x37cb89925b6ca1de5ccf6227093d555d24fcdf2e26f8d3119bd4ceb2e3032fa649c2404b92c672d8539556225f43bed67dc466f4b0eb2fcfb192e588d0c52d5539e7e71d6437e6eed1ce318b52dce73b4fb5fc718ff38cfd7dcfccf519374fe06554caa069bbec7aa1a6ab258e2d4c926ee733dbf3b296a9ace14663beca5dacb8b7e7e52c51cfceb9bc2c7d9a6f3)))))
(br 155
(br 125
(k 0 0 0x0)
(br 138
(k 6 10 0xeb18f3f2d6d3222b50c77a9cec32e2779829f9713d6724ee22df222ed2969f8a33acc737e0a5145a9866fbfe9a514df524b59d949768eb31e1719)
(br 137
(k 5 9 0x8c97ec727e2a6a1c7672df119565398ec3c8593f43cbcce63aeb05729ccf8eb4d03)
(br 136
(k 6 12 0xa78b36fce44f8869866fd14a7d45392866fcfe3269bdc594a6b163a465da72a0a606ab0f0f39ea8637e1a6a9cb03)
(br 135
(k 6 11 0x7999f3b2e22de2ce97492a76929759868c0a14a4b04fd21b4d8c98d564e15c8e12aab530cdf6288c8fd62a1b532ef4b3ce731d)
(k 7 14 0x149a18eba9a97053f4a7a8a4e5ff4d2a6ed145a6bcc6fcec548f56394b34c62d3cabde49fa327cb7ced7e867bcc27d674b4edee18b3f182b527ea1aa6acb7ced3ddd618639dbeb3172639d671d0c8c8df488df708df60b146fbd6731d10551905264ed7598e5c45ac75ee7ec2c6088e9196f987810eb8eabea8962a9b9d559c94d23237e9642e731d7b9fb0d0e752e7703))))))
(br 157
(k 7 13 0x1031c6639be1c7030c99fa8c9fb1ccf37e338706f7b96e4f916639bf051aa52612b598e28c45c6463b24b3a787f0beb5325be67d2c22c5abd5013b4f98190952d8e3b48cc0d1552dbe82afc62ab6678769bee916ab35c8b71be84a4c5cb3d8e19e49b2ea79667f31c76c0e1a435ef0f03faaeb3dfcaacfd4f818b51c74f1fd4629c80ae45ad15be4361ee7)
(k 7 14 0x10d173530d62dcc7324df628df598d337dd31342c2dd6a619ea39c7b9e6859eab929f5321e73b8cc76291942d5321e72d3dd230d661bc7fc64c920ae76fcfc5e8b91da6f9035ca0e3237d924fcdf30d791bf87828df18675187052f5cf43))))))))))
(br 81
(br 100
(br 89
(k 6 11 0x435ea485f28dad42661a80c251706517a812250e4c832a1cc548a9c7d8e1295093acfe28633952b54259ef70f51c4eb2874f5a87118b0d38e121230d3f45d214f5295f69f0bd409c694a1ae7)
(br 98
(br 68
(k 4 5 0x1be1dd0eb527c7f9bebb)
(k 7 15 0x2645a91f38cee3eca93e415d1f5a9dcbb7fa1c7d8bd7e8cb3eca19ddfe0f291234b530cbb868f73ecff14a429de6e4dd3adf0f527a3d4c3cb8f51a4f25dc34485c21e50e0c50d3e4d261bfc1c5ea61a3e7fc6d1a4343da1c7ab0c469214c61ae14c83d21a288f2e11f252e123d9c2871f2c34e8990aa87548378770f28d474bf0d0ee278798ab94a948a9c5a85d97ccb7f8b5718bb868b53b94a1353a9f))
(br 101
(k 6 14 0x8d23ae51cafd294539054e8871f2c35a9cb0d1061fe40ad4a5678ee1c50e5493e61845e1a30df6434ca8d3954ef513a21c52c7440bd56a46c7abfc81275868914a4bd8701)
(k 7 14 0x43c5cfb0ff3fad49f04346962408ca4888122a72a3432a45f6334ff2dea19f27bc9ce110e669227089d61bee1a0e2b522a4142ab356a7e9cafb4490d1028909245d154758e46d277f8ca4c47eac4c9b0cbb868aa8f97fcc48bc251d2c30d48e3e47c9cc35091ff157da348a8654a437c6e624e48daa63e2461acd7a88a91f7aa3466846a12e1174998a8cd82af482a7602a7))))
(br 115
(br 97
(k 6 11 0x4041c522808ce7722447493404de4150e5b9764350528a52c648fb4c42adceeb90eefb13a5c97a3448d062cd2e468a75225d9153f602a7)
(br 127
(k 6 10 0xcd2221d484a94b58e842c25391764f94b8ead61a4845dc2460ad5ca4fca7952b5829f6b907da0ceb22b013957a3348dc14e55c8e55a88ea5f4b0fe31cec3fc6d76a7)
(br 117
(k 7 14 0x1dc5e8ef1d2449f252485174dd152873b1bd7a5490360a0c2f61a3b5763b5224ed3e45d21465ca50d1782ae468c04668a1ad4a98e92239482a4476aed72474df1731f80a9c43886a1c9d94b3b93e3e9796e4ec9ba528e93b3f23f2f378bd2a46f465be21c9fc2d1f2dd3eb3)
(br 157
(k 7 15 0x6f0ceb329c2cd012457a5a93a7191260848af4b568c242cd7a44929609c62f5a28710e23a7d0ca836889f2dd66a513a21c7f20a89718bd16e3fa0cb12d441a7da2cd20a8e8b525f432dc9fc66122f5059c871abe7f23a9f818cd1d281c75be4fc2791d3f84337a9c9894c68a7e36b9)
(br 67
(k 6 12 0x38d1b1766990d48c86ca5667190d68c245d8b52462cceabb345da3b57a528a5212ed7291f2fa34ceb2146e0a71ae420c46a45a22221fe0b3920a9f5c8671de3ba7ca75a83f93e8fae576cd)
(br 167
(k 7 16 0xb71bca71761ca80af4d32c4912754e2cd12718912d5a30905b909378df3bc757a425657684b1bd6a13a6f2067714e937288e9bc7196f211dc72c7e0ab921a4e8a290a5ba0a83245a209e37a9dc620c912ed722dd12cd1de8f9373bc85ae4eea51221dd763bd9a414969f)
(k 7 13 0x37ca70de29dde2edbe29e5f0912623ae54267e293394f531af8ed978bd13aed2d5de475beb913110ab93f9661fdbea521a446628fa46978a7948831beb3224a74884ea1a4fd144e57a8517a81b944fad472a6e8f86f1da9fb1c157227c5ea1a1fd765886f48a9caa8ae4fd4e4f96e8316e4ea24a2a1a829634fa06b966822e8971861298ea345067f19c344cd82a7d4a4b286a5aae9e911afa0a56e6f8b)))))))
(br 125
(br 111
(k 7 12 0x3fc43b4443b2c2bb1c93acc2b9772ccf61f4a70eeb33a4b9588c72c48aae616335f231c41af4b146a4431cb985aca2cdf23f5622c51a4349d5a8a71c252ae47ca9eb331d073910d0e2d120d6a1fcf75989d5890b6390d455729f)
(br 79
(br 89
(k 5 10 0x4bc43c7c314fd4be762d50f3f2c60ec0ed4fc2ab257c194f59e163ce3f27106f7)
(k 7 14 0x86a2ab530ca922ab10ae2f98e1449d295063d4de3849d20ca56098631cfd39552cb13ae908d244891dca5609055485f1dc388713ba743bc356ac50a5c84f716b274e60a24305628f38a9ea1f4a524e8a9e42f9153e9bc88986b5769271ea4e60b213b5314251140d3a1f4d11a29d32ab53161ab910914ad15a915395725885f2c58ee3))
(br 123
(k 6 12 0x4eca2a6e9d9199f9bc43d3c2e50e9d9290ce58c8d0b4ecde4a521445199f8c524267978528b93a99497b4c8d14a46a0cfe3d53d8fce47aa1a8c92f18b231c31947e724660646552e5)
(br 99
(k 7 12 0x49c489092467ca4415bce4e424b1a73272cb4b9d986a718624e52ae4c1b2c5c93cae4852771d3c618bd0de8cae4ae294b2962b920c7ca25c6554448915cce4e5858230de84a442fb942ba0d4f3f0f3395723e5961f2911ea8ace48aa2ef328ae5538b985bfc44a46659c662945454d318a5cbd6723d5314fc58cedcb1f)
(br 83
(k 7 15 0x1634bc328cd1fe8db0cfc499326f47c8fc0c46b4c6198a30c4e97262944f927e5f378c50cec3468c32ccf22e5a62e4618c35c929629bc5364e31652ffb1a44435fe27a3e4ec7e93b9f90e6f1552c64e52e42ff1327f1731f6687f69a0c8b917416424ee323852162d099793f34e3e4851518a82a128aaf5fee50ff212f9938b1a6eff2432f5ea3e58d2721da6f3)
(k 5 9 0xf32a49138c8f8f3262e51ece3b290d33616b92ca59572bd1eacb))))))
(br 105
(br 89
(k 7 15 0x2d5171327ca9c17adc49c75a9d02404b13948490975add0a20d014c881778e113af5679bc4c8b7429d66316a3451f5b893b3cde33dee779ec4c95317b2923b1b6799c106a742cde2b9ee3d47e9eb4f17b09678b54251777a1c20d4e3d6162b94f3ad018f9ee7722e4769e3449fc5d094bdd645c7bd5d0e7f)
(br 65
(k 6 13 0x6f1554c64e3fa7e4163e74ad437b1c75ac43fcf749cfa3dd6a53c9fa1cb15388a93f8ed2d0b8b93149e12b910d5abbc9f879c9d371ea42cbe5ccfd6e45ca92c4b9538b5278b73f9532f5ded1)
(br 83
(br 121
(k 5 11 0x53c3e48b17ee72f29667cdd1f49c33cef93e2c2fa3f232729b85f53e5e4be3f5b)
(br 128
(k 5 9 0x11b2729d20a7c9394eb1462cdccf18ac710a7291d4eae437a3ec3)
(k 7 16 0x38461bd5051d654b14fd07d428e146874a04c5234a619e70a34b20a63e4764b18aeb3f88d0465911a5c9fcbe12c4e9fcc6204ee2e4e10a64b11a5f3ad165cc67d4d4b384eb4995b0cf8d93963a6e8d1d68b33c7423a3ebd55258972234435114697c54a2c99628629bccf1053d4de67adcf922d3a9113747d3f8ea0a7c88493f75d2c74c6cfd8b8e13e65ee5)))
(br 104
(k 6 8 0x93a465f14c799fc3f8b94888e4fd378091d798f52d4eeb716a24c3e923271fe3a223014762a2c5faef)
(br 68
(k 5 13 0xa6b52650945c5c87d2fb1c43bdc314c77f9ee8f9dc5c9fc7aadccf17248a02ef0fee9)
(k 7 15 0x216b91864c90245b1d1f2468fbdc5c8c57b9fc7a8cab70ff172b5246c343a2e3dc29c5cf510ac36386f5b97c3dc7ba3e42e2e6197d8e29e4051729bfd0e3acf73cd095b8f77a9f429e6f17d7242d0e17cfee933c45cca4e87b54d723048d901a5a46b923a79a467d3f99eef23684a2e3fd0930d8e1734f7ba3e3f91f3ad6e1865aa12b91f5ea2e462c24b5163177786189d5b90e3fae45abbdd277))))))
(br 130
(br 65
(br 113
(k 4 6 0x1574eca78bb68d548bba50d2768ba171f)
(br 104
(k 6 10 0x29c74adccb1e6b33dcc10a50f31d93a223b62a445ee810652f4ed93a427bca42f53b132749db513064e7bc345b90d7694d3b50d7ba2ab9)
(k 7 14 0x19abb33c75af47fb1c9d10e1825e9db19408ed948a54e8df13b27484f7868eb45e02b31764356a4098e1f53a24e9d13a48b34bb59bd4294916f8cf8b8f57686f9177590ebd2ccbb2d4b753ba47f87fb95273de9e6094f13ecd29d6a5d8a290d9ca329e9e72727a9dc7cbb12329768872431d42ceb8bae43e9668f8f53fd6a3dc5cc9d3b7688693ab331dbe4dd3b42e2ecb)))
(br 70
(br 113
(k 5 8 0xa72ec4fa7ea791b4563a7fcdc709ff210899da7b1f)
(k 7 16 0x1942fa6eff31c9b89f868df19d3a21dfe3058e711ea1bd8a5543dcb286b15222d47a871bc9f27ba72c53a63a1f2c57991d728eb242f55d89d13b215c4f910e7599abd19acf27691adc7fa3ec31febb80a9c338653e50d2f854aec40ad4e913ac353a242028eb14993954e4dd524e56a434c33fc7fa2582cb1ea3d53e1f5225d8a74842f8f3539ee4759e6fcdca29770d3290126f271c4cb29d02d1))
(br 60
(br 148
(k 5 10 0x30c5eb7d150534de4e29d0a8a8c5545bf1d14ebb29ef31e6ed)
(br 157
(k 5 8 0x13f24e455ca80d4c215a264e9e6fa7c52e2e56e3e2cd3e5469e545bf1d1a2f9)
(br 159
(k 6 12 0xa6853a142f8edbc2cceb4b13edf4451518a7297631c5db14d1a68b92cc5a912c51e6d116adf8e8f73cd7a29cb33153b2110e7a9871f14e2cc8ea9d7fc38545ea74c749f3ce9e17ddb27)
(k 7 13 0x2cca7bccbb171a7ac2b915f91dfc5caab5b0c59188e2f9235c9230cf1d2ed4f431fecb24e4743798e5ba142de3a85d2c5663a79c9e9e384a53d4cb678b31825c96665c9c3a4f3a7d2d3e06eabd2c53986d1c9ce37f82d53e72de467c5e2a2b28cc7490c0461a7dbf37))))
(br 50
(k 7 12 0x913045491d305225f13a6095b9e9dc4391f488e521717202c33b4a60dc6316e76ca4eeb91223dc548b74897cfa47d72046b737ceed126e1fd8a4863e17b1f434b927ec5298629a31d12286ce46293af3ada9c5c8a9629824cb2c31ca75e4d15c99a7fb8c6091d429324389d679beb3)
(br 55
(br 89
(k 6 13 0x7d03e33cbd298c63d8f529d0140a74a90e2232711f4e55e9a22056a3ad5234572852a63cd4e5b939859f287093a7e163ad4e8fa644f94e709323350ee3)
(br 113
(k 5 11 0x2d442cc50fb1fa7af2b932c771ee57e362f67ea713f749ff1719a5c9eed1)
(br 101
(k 5 8 0x1fe3b4fa4a63eb91ee72ad49c90ec516ac12027298299)
(br 104
(k 5 6 0x11d1ea61c6cc51325389f5a9828112242880bdcfa3de1ab9)
(k 7 14 0x4e98e7127254c041f47b9ec9f22d8e5f10e4090a3dcb530ceb3b4858ed93ba44891d3eb167e3b4c61f4ed9490116e2dd86851ec859da3d90e911ee8b24c6291626a7cbeb90df4846fc053a639fe16e6fcde5227cff9e84e6e6add7c9ec7c631224e5da5aca49f5c9dc4c8811d2850fa938e8e92e43b8fac5489210be7b1eaf9798c71215eae5ca46c5e93b374ec630f58d9ca4ed539fd3cb9c5c29b0e02a7)))))
(br 155
(k 7 14 0x37ccf27e709fe55dee718ee30e5f1dd8a1267d2ae749dc716887759a7c2f881538a75b82710a9f3b85c9a29f37ca749c74278899c8cf54a7ee518a678e3458965b89397d0e59bcc314a52cc4588149b453e8b94e67)
(k 7 15 0x2e4f311d3153e8b9be67ce47cc7c4553e7b9be56cb98fcec438cb67ca4598598e26594f1b9c9e69d8f98fa7a11ca497253aee535f08e11c8d97cb34f91b5d9e7271ea3d45cc6c598bb8698b1d9c91716662c767a4763e1dab927ebb1ea7cc74f3938238b9629669f2dadf2dca79dd2c3884fd6da246e924a4439ef4959817cf67b92774a7d1f5c8f347440aed4e4759723)))))))
(br 140
(br 70
(br 98
(k 6 9 0xf71d2e322266a2a455cb3714c328bd7fc04688f7202ff435c21eec734475c345ebfe3a4750d3fe22a7121394be3fd9689)
(k 7 16 0x20ca92d41f6aa5cc3eae697d55fe98a362dcbb868c317ae5454b57487bde51721cc7394914245563acd2dc7faedc60cacd4541f485aaa3e5e62abd39602a70ca17a657e90a08175c756a5151b6690d7688152b4430c43ad443b04913889168a022a4c332866922b12a50139443ad54e19e43ad4c730512cb))
(br 98
(k 4 5 0x214749cb1127a8e87972b841d63a89)
(br 60
(k 7 12 0xdf122ef40c81bcc7592f2c5765353e0fab917ab322477b463ab51c216af35ea531521245ccf2d63a65a943e91523a79ad57220d96748b968bb4429962f61233e2e539da2f4e13b56ae50815e9623a90a32d4a37dfefd)
(br 55
(k 7 12 0xd11c658cb33450a45857488ff5caf448894995de5c909718b1758b72cdc2cd17a2633b42c9dca62a31d0a2f4eaed27e608bd54b94749d6708877686184d5cbb441af45cb84d19c8aab2cb92ccd18e8a7345e6474e1728e1134d12c53eb5)
(br 50
(k 7 16 0x8710e670e9438ce49912bb123539be3456e52d9f1d23a76a6ef31d65cb941da871c61229dfe345d6668810fa875c8816085dad4fd1dacd305122f55210ecd48876a1c948ed68b3ca9182b7528cd5882ba9c5f08663ac4779ec2fadd0a83)
(br 40
(k 6 12 0x5891554922cd0a92462a1a8eabd18e1bea734868a9cf717cc7588ea3bd6e4fa142ccb984a2e19f1d335a22e5daa510e3b4be2959e4253ee5)
(br 35
(k 7 18 0xf73cc14af34f90a3ddbeb913e819e67b85e96a2f94aed2148fbcceb10af75ca0c2f57266c04408f33857247506ef22a428575aba445c4393ed141b8c528df33d6a74a243b51258883528869dab54097a27d0ab314a428673956acb)
(br 65
(k 7 15 0xed678ee9f8ed4f8bd6fa046f9fa7bc34438bd7f96e474eb3de7e3ce525287539576b910221cce27bbc84a2e5a93e6fba45e9726695219e812e45aaa50e335123b52215c5c98eb11ecb74293f72a9c7f8772e49f5a8ef47d3f8493f3be2ee31722f61a4356254922669fa2d62a4a5da3dcdf3bc9f4287799f1d172ed3354ad10ed439be638ff679ca52ce531e2e2d4b92c47731cce47e0227d52cb)
(k 6 10 0xa713e77428e13387d29d261dce527d162dc751fecf448cc769ee7788710eef3a54e335a2665961da9f3dcef29d73230678aa1a9190d4f8f727e1f48e3a798e1475cb37)))))))))
(br 155
(br 90
(br 114
(k 6 12 0x19e13e9ea1c844190e98cfd1b0ac27a3a67c5d7919e2249a384ebaa88d2dd4a47446b14bd9fce432cc58e91d88aa47ca2303)
(br 121
(k 4 7 0x314669558ec44f9242539724a58a8bbd4e9)
(br 79
(k 6 11 0x11b455214451d0fa3fcbec513a335a27718a7c9d2e309d7a90e54a0c294df40e2a385ea869d23fce93de22b91c63150d7c9277b9d2b3)
(k 7 14 0x2227caaa2de530d1825b9bf1512930e34643557aa7a74a225e9113e438a165bca5311ff211eb2386979664df4fe2a3045cc362e8330e1ea454f543bbc7f9f27aa5ea79c99c428d14994a5e83b89db795c62bdc11a4dbe22c25917379068d172811febd18a9353837b2cd10deb3678708eac508b7a9f2d124ee35b870964b113ccd1f250dfe97a9ccf1d))))
(k 6 11 0x37c93adcc3304a2af47a9bf0d16261955808c3748b1162cd23ac337deaa711d2aaf524f0d5890e3458242d86cb173294be1d9962be6f15c3b18c8b1ef2f37d4e27d12c5))
(br 145
(br 70
(br 99
(k 4 6 0x2723850d53b1483122538918698acb)
(br 98
(k 6 10 0x1f2a73dc3f96e43bbc2ba7c2dca63d8763199612c70bcc3463b010de91538cb44a743be3a3453e5d9cb0d)
(k 7 12 0xbd33c3e9de4e467c25074516a3f443af4f52d4b141a746796f1b0fa5f07d17eb6c894513f3b13f3141c34689ea808f574866af468ad47ab0d3a1ee475da5ab453d2ab010fa245a261976f517a5aba6362c4bd0fb1d30c9117abb86a9c4759e19d4e6fa723450d22465609210fadf3bc8ea9d0d5a89f47c86b7d86cb)))
(k 7 14 0x3e4336528d8a54ebd4bd1ea798bf1d14d475ea7cc340e570d25ea0833fa17491c53e4c4f52f4d17b8836facc708f594a1a4a47cc34f7adb143ca3a0fe85952ed3d454bcd3e474e57bae420c3eb85ea3a576275a25e8f52e59a3d58a46c62b84cd2e63a2f4cd16e7cc74439f2bb3161aa721a2e5216f866a731d27e36594a9a9c539064f9de4e2f5eeef19e81a123b4f93be72538cf3e493bbe3a3d5cacb))
(br 141
(k 5 11 0x1dc47572599de68a7c7aadccf32c3b4e94f9de67996470cf2ddca3d4b98e9a23347cb453e6f)
(br 127
(k 5 9 0xcd23af523a668bb3cd1d889c2b923ee9093539de2353e13e45dcae111b1d3e4dec50f541a3acb)
(k 7 12 0x2cccb2a6539968ebd43d62a3e63ad1037b14cf32dca48462be5ea3d4e9769492f46794ed108ec51eacb8ea748b8c13462a98a423d5153b5c222a669da9f102751da8313ef3888ed07d4fbccf5102df8eae4938f924e7529cbd8e9312731d49e1647ea624293a6311396be1761fd3e5bc7d312074f9d8b8c748ecee2e394f53e49cbbe5f0d)))))))))))
(br 79
(br 95
(br 89
(k 6 9 0x4ed1f9394361c6c418ae35a2a1ae361c4c12148fa74ce11242d070d1c49eeb13b0e280a1e12355ea20522435d6bb)
(br 117
(k 6 11 0xb51527f84f8695315273a7427c36066b1da8291b8a90a4ed2f2e6068b10d42cae05c609521550a572781d56a8293dfe13a5aa64710f93b3fd168316a2d5fe3c90a7b06b86972bb)
(br 97
(k 5 9 0x17d6a6b24c60d3a6a8960f929a9c54c2e368799c4e937ad90a499194861627e6b8190b8da1e8b)
(br 65
(k 6 10 0x15d0923ab917c7a8d2215c25ee0a2e460b847ac15da3b5322649dc9d1538612c703f3e8d25c8de33c84cfc84b1d03259152f9317fa2c87)
(br 129
(k 7 12 0x17c5c90c335cc2e6229da46871322d41faa411a745397654a64fa2a4b52ecbe448f511a5e53a3e58ea718a2c5ca12dce1c5f3090ce63a4efb48809aed0e6b1ea33d7224491bd467ae6762e4964fc918a78488d0e4dcb912c668b127358ae2d4911acbe49df693)
(br 73
(k 6 12 0x414e1378a62c4f7270f2ff2e42454e5c8c1d562b0914e1e572ed21e4fd6343cbe31dfe8b1fe0e3273d87b278f50b93ead4ed2f85f16b3b0fcaebb)
(k 7 14 0x49c355227a8f53388d5caec3eb1cff17d4b27e8d8860fa53c9c4897d767b1fa17cff8d8ed9fa2c1528dcfd1693992871278d87b4258e21c6790d0942c3331c2a59f0f4589389d84c6cd631c199da84d8c638b91d81f35c9c458d73b03b5c9058da1d7723)))))))
(br 115
(br 117
(k 5 12 0x8dae4a703fe227521b3b415728098264a0c9093f8e84f8f93f4849dc7e324fc9d8584f5bacd03)
(br 89
(k 5 7 0x9313241496242b91fb094390903e879daec48905258b92126b1be76df)
(br 65
(k 5 8 0x434b938c38cfe6498303086bfc4b086875c992df0d15b9828b)
(br 73
(k 5 8 0x3148d9095c91b4ad76ff0b5338c55d97c3e85f236ff628d11c489609725dc1482a135f)
(br 92
(k 5 9 0x53c86a1d3b1050cf3b5d90e9194d531098d93d0fb1d314b516b055db8c476769181f57cf703)
(k 7 17 0x1fe7f2eedf35c6c4c8cd2f89637cabc6e76bb18a338663145a9ac539edbe1fe1e18a3b14f1b5dc8c6684b3f90e10568ad4c52251653c528cd9fc248b4e410f3117e767fa228e93f90a46a7276b514e7713f46cb522eda46ddeadb15764c53f4f61ee329e37ccd0bea5629230bb334d63151671cec52a1d4f03))))))
(br 100
(br 101
(k 6 14 0x2066737c359fc40dea6f9fe0e235a069399c7cb7c8361aa4790ce6fa94c123221af52149d3fcfe1f4ce6fac4619090fa870b1869ab2743cfeb3)
(br 89
(k 7 13 0x14b1871b38c938619dc9320d0a2d582431aa48dc649d39334790e54299ae37b8cd19a9107d1c56a2d53284c9c4deae8aa02538e348b0c0ed8648e12b5a1e3667122455ea6687d0fa3e4ae668930d18a538e2810ba294a282b564e71871246a713b91c256b24e43e1afb439fc918c57c8998091b77853a032357deabb1ea1c42151538913193d47a9fcef6aa021c51d42e36eb)
(br 98
(k 7 13 0x43c8c70c0c93b0c4ee0646d2661a4442646819fc19cdf388ee0e30329af737cd648cdf0bf033d8df2368549ad433a1e6f8871237b8c3818ff6f90c819bc7a964d63546abd487274e33fcf630c8dbd47f49aa48091b7c88eb55ea72898bd4df10ee5869097790943c91719febb12340d7648a6e7f93a718672458616552a5)
(k 7 14 0x13223586b58c3879debb27a8e903729033fc19d6a54922fb16aef8c8ef1f67f99ab58691d14c9307f419262459eb120649ad5ea448f5809151aa63a64235aa8c9437e99c9c9c4298de4385149c6c63c9c3394b03618416029ca4e819fa46d0d7a9bf2352d76a7))))
(br 65
(br 99
(k 7 14 0x49cfa7ea329199a7083ebd482bfce15481361a9cb70e14647ebd562415193d44ebecfd54b2cc10f37d8ed1da7f2748b828cd8c94513b050c28c96e4148c9b42ea7470ac27d93b9482bd4f24fc9d8ed88beed6b9)
(br 69
(k 7 20 0x30c5abac9ba0461a742b9039b8549be709e71d27f2187888a7e9dcc49b9aa85a7675c342fd0c98c563254c7bc65670870d82ae41ee4ee2b3129f215cbec5c93f82bd49b8c30a525986b9abc8c9f84b5c8ae4dd032f912619d6e9246ef0ba0fcb1358d5232289f682cfc91b7c964350575a9c9d8becb1721e6b520a8cae468b0e7e75bfc474b9abf19172fb9fa06096b930ccb878cd53e46e3)
(br 63
(k 7 14 0x19a5c909a9c3ce30ed3460a2e646215f64340fd6e356a270ae470b2cb1b8e1e304b1a1e7dae5be27691ae4b71c2b58192c1a30f07d62468cf29d6a608d13ec3e9f6b319e7094eb5212c14e8868cf769ca7aa0674ad4529cb0f0f54561691bec88a423a67e6894b055cc9c4ac5cc9d6a14ad17d8fb658b558bfc6893b5c8b31aab9829feeb)
(br 117
(k 7 12 0x4ec869d2c1262cd256d1098bfd0d2753b0fda31d11d5a9d210a70b361a455023bdaa354185aa68ad4768ed6a94d6faa57250d5f6187121ab93bc86b44e960c6437c6fb04ed598d5619fe4450d4551948573050d521aed21b0930cdf5c9a30f)
(br 111
(k 7 13 0x274689c2b5294a932cc1212708b98189d0d1669c2b5304cb23270ae4864b053b843aa945aa16b9a589d3048a9eab92a487270d1219aa52ca5c2c68c8d7229491a32b9609968707a9aab521996ff246c3)
(k 7 13 0x3ec7db2ce92248c927466222d438c663ab919a1c57243da2598c116a3b42a9e43ca9582b91275ca127eb449ba9c9db569623a8cae6067188116a5749c2d59a4298254b4466a9c1c2796099a468795b952b9172d519a5c8be43b8c86f7))))))
(br 90
(br 69
(br 83
(k 6 13 0x105335c6a59ee498877981f818ab370e23327214c29a1c5f20ae38d8cd3cd1d7b8b781c8c40d8a08d9efb)
(br 92
(k 7 13 0x92144ef36b54708e3369ec289e4691e62049d2399c1767bd848ebcc54c8ca661a0620a4b30c8a976ff719c4548e21767b3045d9c48e38cde484f37d87127a3922282ba49ba62a4c545d9ee1e02e378f27b3040e3cc81bec49cdc5dbfc8a8f387a06e327905236cf246bb16140a4cce3541c9c5ee5f)
(k 6 9 0x13711c98b8c4dc8e3351a5497c8e9ea91bbc3490d455024e9c40bc619ae6e21dde132810ae5b47b409f46f434be30c299e661a050d23a84b8c81a74e2c5)))
(br 104
(br 73
(k 5 9 0x471bc3ccdfa5c745cc34f51fe4857248693051d23d5ee2cdbf371befb)
(k 7 16 0x1150fa528ef38cbb8a9eb4d1543d4f33fcce5d8b375c743d9be5ca167796ecd10b3d9830d1662dcf6359e452d0f8e86b668a6ae4e33361a7f1c638cee3fc812470d16e770bea49f4f6388a54dc849c566850ba5d8bb3d5727f87b9f275acc7cc8e1a871f23e47b3ac6b8e98a37dea43a743388648cee43837d024ea1a5dc8c53bcc66b8cd68d))
(br 98
(br 93
(k 5 8 0x15b0be4857253903051723e8ff498b979a874b0e5868f58d88d5c9c7231e677a36869f30f)
(k 7 16 0x66a047ca863e8212e4538e219cfc7d40c9c2312c4759a475ea852649f8711f4fe2e4ce870532c6b33cc59ad71b3f840a1a8dc9c5f21dee444aac8dbe2e4a717e067b0b319cfa21e8299ce221e6740cbe166f737d0e5ac8d99ceec30fe5ce36858385be1f6069d1eee346c9a3ec9bb7c4652f4750303206e326f1b1f6719fe7e6b0be5c93f3393f6f8b9058fe93))
(br 83
(k 6 13 0x8d9d66f93f3da04a92343d90d4291acd2dc3e8924e9026b08138c8d40c6621d05166f340c5cba4f9172f538e46bb0fb1edbe79a06cf0fa46d9e93)
(br 113
(k 5 9 0x3dc77aec7f21e819ee48d7635586354bb1fd1a4e854b5526b9)
(br 92
(k 7 15 0xef1c4ce19cee43acc46e7e19d4a2783e99cdf2950e5304b3387142ca943aec17d766f8ce0ce610be3baec3b90d027b0ee1de7a8ee7bc9d660531f479388f652acc4b10d0e819fc2ae74c9c7b599869d0ce1bef756ca5298118a6770fa7f21d768d07f2ed02534f21e53a3a47f1bc5d9ecfa1fc5290f339d7271833940caf91b87aecee4fc27aa4a50aabb102204f611cea7d99cbe93)
(k 6 14 0x1c49d1c29b8d57786199c8daec551ec6113c791868538c643c8d57790910a3b8deeb10ac338c3443c6ac250e37d865293ae921a3ad02709def5)))))))
(br 70
(br 125
(k 6 12 0x22c7f35b1482b4445911266061d9e622d26a738c27e6fce414dbf2314f033cc6ab8d163dc9fa2c609170349ae43d515459034990338d8ea910f24f637b8a72e4938186720a6b2258ec3)
(br 135
(k 7 12 0x14f21adf1237188d96e537bb0c1fc75b0c3c94aed1ab095c8cb54a4c49986415a28a9da22a38e0632dbeb90e95caa423adcfa4e4e3454df2dce28b0e20f376a0275a066fae4ee3cda21fdde1324b30c98a1c439ddc6bb)
(br 145
(br 93
(k 6 12 0xa487d90b550d08638845a9c84d6dea728d579b140ce3661c04538578d9861ac4ca9c711dac386b44c70a7354864586619dea81a0221c8b79ae45dc7cd7c4888719d4f3b4f6362427ccc50d396aee3)
(k 7 14 0x629727f14a53952df1d23a54e7185350d63081689fa3c90c2b0de4f7b85cc2cf76f8b963a06c30ce2ae81ae429572a92dcfa344e214a7ab7d031ee7c8538289d439e6c52a4b753a2c81802ca59399a7f22c45891aa89168b7c4ec0c66a06c353868bdc8b37d52345824ed2b0c532e4e7f22d6e6b))
(br 155
(k 7 12 0x1be42c14c71160be8b46d2644606258850e382c6c74b1d0361a9c1ad4e23681a9d86465963dda245aa47687d6a8cb668ed8aa1a3cc6d628671d250dee9312ccb0fa7b8e28aa2c718e349996c782ae46288b18613d17055cb046191629a06b7)
(br 165
(k 6 12 0x1027713c8b1e63ce0a198f301f17247a1a7719458de5332d530f731c799277688b68c15721e437b154e0deb954877224715da4c5c99703)
(k 7 13 0x22c8db4449bb4df286c327f2f1166f8df9d8939ca3e618d195c145c8c338c459d6d51c6e1978c540e224bdda2e4ed345e629ccb0ce5f0865d9dc8722c688474e5155c8475485f22d4e5da4c68bcce382d7c1c87d79903172753ce3a2e5da116b97089d314c1196a916eb90d15c8b954a4c61a2c338fe6f94c7b98e2e5267599645bcc5cb8e0a6f))))))
(br 125
(k 7 19 0x1323db154f031276392735a7e87bcc4b14c9322c31d52cb38cd110324d96689c6b1304918e3458f722d26b910f14e2b58dee81882ae58ec30936f84ad722e6c7275ecfeb319633c98a5e45b2e0631c8b79931499c649c76a5e45c0c638a745bcce319667a4d7224c4eae4e36890d345823f47e83d8a74e92258b2cd13064e7f0f598a7e466768ab7c19c96938fe49982f7598fd09ef74545c94b0331d8679)
(br 130
(br 60
(k 7 13 0x16e409fa7086d90a949919a63a745d9ea4ac75c55275999649c3ea94f527572c30f348e962e59a2e64e435674f04994391c456921b19525727a9114654965bb4274d53d4a1c35195991965b7c30cb72e8ea30c869fe409c6bb2cc754c912524768b779b34f55c982d1)
(k 7 13 0x7f13af324c639161ac8b798e171adc38d22314429d693a9d3ac30e9619e6499fa27e459fb4f1eec36291b3f59649cc568aa4768f33b4708f73ad222458e14d3ac322e7e1f5a2b90c334572c10c34e9820cd93a9c5cb44ed3f84ad3ac3272ed265d6b32469ba02659a231460a029d26566df))
(k 7 14 0x8b1aac316e458b12e52661b2c6a9967719632d265dbbc1d8e53b8bee91ca1f43f9d69d09ea50fa911aab921abb8491b1153f9764989637ced376f8e53553224d86b313f4de3a9792f91b8c4850a38e2ad1)))))))))
(br 69
(br 76
(br 113
(k 3 5 0x871097390ebb162c7)
(br 101
(k 5 10 0x30c7990661ad4df16e6fc145ba262f9870f21efb16e4361e2a49d414d580afc468835897ec7)
(br 104
(k 5 11 0xb47e99434a6e8d90d34d05205ea3f4329cec52358666adc5548324ac4618c358a746999ea5)
(k 7 14 0x37c3bc9d204a62372317679c1475b9cd6b734c931525296ec331c389552f5520b5622d432a1a589aaf53fca198b135d8b72ec75ba45bc361e22a6517a8140c9d214618912ea46195c2a9246bb80afc1fd032b70f5b9266a98e699dc548e102eb52c4b721237e5231e2ae9aa9552de1a0ca7f9aaf524576244c3878bd2a4d5276028313a274cd5a8eb2270f17b012ed7e34d4a89))))
(br 78
(br 90
(k 6 12 0xa705b94ee51f27ac747fbce42d329e4392379bdc5b97f0f0f30e3214fc6726f1b53996878cb498e761ce444c97b94833cd4e394899063a9f4b9096875f9d644d261ad8703)
(br 130
(k 7 15 0x8e29ae46b0fe29828a174f21e8d3b4769bd72b711a831e64846391d6f99f23272fb468637387f6990124252ae506a70cf3ed7235a4c5cb0c27287ae58e739125493f31d4ee324246cff4dc54b7c60b3c6fc3d1a41b2c2e63a485ca2de02879011871b394fd43d524449bc048e90e80a9dbebf)
(br 70
(br 135
(k 6 11 0x658ef3d5248310e5b97e67cdc6597e5b90f4b0c532e9e619da68ce45b98641c0c2e4a58e8c543646df172a9)
(br 125
(k 4 9 0x20ccb37c295726297a3fdca79a9c93172bf)
(br 115
(k 5 13 0x488e54389162952668873957aa7092a52c4c124c5fb0c898ea619a6b7)
(k 7 15 0x15240ca93498637d723fc9f9beb9a5c748d87cc76066fa441c48e40ca92e8fd65c044352240d0ee51da669ea869013cd0323adf628f55484b334875e99629c3721c4ee3a80ae57e0dd033dcf314d6e2e441b7c62b358e3348ea12df2de2620ccb1dabf61c8c6785b94b5ca9c9330c9e5f8a724cb730e0629cbf27261897231725fcbd0a164b934552d3))))
(br 50
(k 7 14 0x708a58e9ea499066198a779a209eb731479a94c753b4c9da064285bd0f81bb4c31da855b8f56f85d202693e47ca1d4e0d268a031d1eb291cb110faf954afcbe94a2f4a92fd4e44d4f34cc35bb9c21c79af54e6090f5f8a548485c5d8efb)
(k 7 14 0x34cb732ca718e2c4ff1fa1fd6f0316e80a148e9a2df0876f96e729430fe87818b742a9c6f9cab90f52e63a8791172aa57e38c5ca9ccb3449321ebf7d88310a7dafcef1ead11aa72a3a3ae1aa7698d3152a720277addce51)))))
(br 84
(br 95
(br 127
(k 5 9 0x1f2475ea8297a72b4c4c56a72aa290bacfd20b1b)
(br 92
(k 6 11 0x3d49f8857a97a76a6274c74749ea2048d37ddabb2528e915768fb5e8eb82c3c829d298c0440e2e5a9f61c5dae5)
(k 7 12 0x590be5b86f89bd4828bd89a1c94bac29b84c3071629c22f487bb47298aeb1dac31d68790f72c763220dea21f370ea6f14e2ea160a112bd3d4b51ea5da14a23d4768917a934248b537d4b8c923749f51a810de3e5115265e43e46384eb9093d4547ac86c2394c508d53a17130e24ee3a82bd4bd1058aa1ec326282bae6e2ec8197c8e84353977133acb7b0e3620a7d1345a8e14299f1d18afd2f65265)))
(br 97
(k 5 9 0x8343c46c14e90d12ab0f418f743d96b731462b9c2d58a21572870a2e3)
(br 98
(k 6 11 0x1fc4097a5d99aa70f62e8333e8bb4389a66ad472bec1744f47d32a048753b4c2d54e7788ecb1de6f)
(br 113
(k 5 12 0x41889a0c2fbed72488914059a70840ce48cc04bb7fa9c7d9ce9316acb1371febb1ad1a87)
(br 101
(k 5 9 0x262b92c48d8f31ba061ae26b73ecdf1192dd1a1f4cd3fd6aa70b987a0683)
(br 83
(br 125
(k 4 9 0x23672b9554b51fe832f48cb94f3)
(br 105
(k 5 9 0x11d2ec2c87d5c8919f962355765f0d539572709ea89cbc6a9d6589a294976ef172cf)
(k 7 11 0x164a18b91771318c5c9ff4b8c8cc5e9ca6a8e51fef3164cf5acdca28b97a8e96a8433cc79c0cf75a8f717b1317c5dad4cb23176689d2344679fe2f92374ae4808675c9f51a4845d9645e9ac7e9f4cb052764c5fe07f3f2de6e3a45dbfc7f9025dbbc5e9aa75b7e322d4ef1761fb7e461727fa345da04b782a0c898b7489d64fd9a2dda2e7)))
(k 6 12 0x898488fa831c6521ae36b710eff0fe4387b8f743ca637a348293187a0d6eb90898f387ae45ca0c6b5b9ce77b4c8e8bb16a5f1bcfb5cb3c11a214e950c9cbecbecf5c8d693)))))))
(br 82
(br 99
(k 7 11 0xc1242f32450f08537e6e3145dae67e29cf99d842b94cd244df7d91d176c51facb176e3879e4659c64e4e13ed211e6879397dc54909c260c15724ec3199a5f4bc7bc3cdf6291d48431becc37aa343ec3cb949cc14f51e71d5c90f28a7e9268bce489c558ad3)
(br 97
(k 4 6 0xff46c329961fa1eb72723f4c582a1e1ddcedf)
(br 101
(k 6 10 0x3fc3c90eb9314df1beb11c67da324bcfb62a0aa70cf8d8cf81a1e239deb516a7ba0a18d0387a26b706e83)
(br 113
(k 6 11 0x62b9c872623a45ca346350cfd9b8bb16a669fc7ecbc8dbbe462f49ca1d37262cd344b52c5ce3ddf6a71f693)
(br 98
(k 7 14 0x53964f32423a4b71e6f716f0337e4646c3f9be238ef233bd76498b73dcbb8ca34b7a126f8bb469ee498bf0f29e818330cb1340c2c9e54e46d7646d26e7139339e6fb17219c8aa12d517424937338ba651e54ed3)
(br 104
(k 7 12 0x8d2723d5e69885774ad48ea0a8c9a6b904d19632bd0ae53a1620d9e40cf748c749db0f414d3948832c33b29e678dc8aa1f1321d02474f30fe87a0c7ab4d720cd0318e36b719e29d6a455f6239ce2e5a693)
(br 83
(br 125
(k 4 7 0x19a831a6b92f45cb949125ef3)
(br 115
(k 4 7 0x20c81aec5bb4c5dad45baf4b1112cd)
(k 7 15 0x37c5b91d5cb3c6a9726fa5e3f49ebb3343bc80a0d233a576164836699e20d621e46a9f5731911a48d9e66cdc67af4276ef33d064748ba3a8346e960fee9384f93dcf5236ef918b99bad446cf55d99e5a97a50ccf5c8bd234b574c1433d319b8b7948836a87292241a04d52d5d27788e96f6aba46527ef51eb295d85a9156a91a33d02e95892323b2f22a90a46949378ea0ae91218a87d729798ecc572d3)))
(k 6 11 0x113286772861ddda215ea34dd2cf21c7a92387b7c81879b4c8ac3c44ce479a1e8d2981921f0321e8553d06215deb721e4dc29c3d9e2c25f69a4cfb))))))))
(br 72
(br 83
(br 98
(k 7 15 0x204272df3344f4da68a1a7132c97ade462de321c5f68d1262056e24ce2475aa4e4b723b053551a2dc66e70e24e4ce1c42b40d1ad327a88a0a7e88d21cc72064614c8eade1a205c2bf05bc75024ecb74de0a2dd1a389961c5c279)
(k 7 11 0x3a48abb446c343e8ae235f6f508d3edd27ab94174f5434a2d511a455f622a5da360a0cad33ec3cdf669a3491a3a7da1b056a85ba1a8d195ea2c4fb4151972ae482b445c9116a9737a8b72c6322ec3f99eb74346916e86a1e0a2ec3eac5ce3b4d50fc7aac5f6cd))
(k 4 6 0x4647e9ca1e5aabf38c469ea729aab9))
(br 96
(k 4 8 0x37c3e8715d9cabf3a4c31dce3)
(br 83
(br 68
(k 7 14 0x3ec394935f96e2dda63c9f4499ca8521a354ca148f26d1763f4899d681b94674057e414209fa3fbfceb21ae14187d3adce25ee53cdf6bd0fd5eb44232bd418f6345ce1a5f6cd1065d9e61da3461a7dae4f5272eb0ca659f5021e6758bf5b8ff3f9a57a4845d9ca2f9e6712464097a7f2dcf623a79c6475b4d26b5)
(br 65
(br 91
(k 5 7 0x4fc2f1850311a248bf414635c9fc3567e7bbbccf)
(br 64
(k 7 13 0x87192344563219d1aff13d8cc24fd3ac6f9d6e11d23ac72d0ce94357ea793f184bb7f8716793721b193edbeb91fe5c9ead11da1b5aa7a9ca3cac40867593ce2799fe2e5766788e8fce106ccf3ce06b5)
(br 88
(k 6 11 0x391d2258d6339c4d3384b90e23cc5ea14f55ca34aa93f3fcae0ba8ec54cd2158e31dc62f5727d1ea15cd11a6b9428c6394e279)
(k 7 14 0xf338b54e315ce13442861c51aff34905758651befb7088d3e88d11ad51956a19e7f9d63e9c2692b8e12eaf48c91906f1d15c38a3a4044e7f9012bcfc7f9be214e98e9319cc4c38b44f31be7aaed1ab92327e8fe790693384b1e6ff38871708d52763a57e3f9be4fcdf7f99e8d5c8f263))))
(br 88
(k 7 13 0xcd45491ad4d319a7a8b211b153d46fb545ca157e2f435a1a85164d58c9232471338c7f9c240cfa590f79199d6a3549fbace12e5a6515152e4f31d2465a8b57b9f6758b9384eb235a6f3137749c22d4fb7a8a197a7d9e572e5)
(br 90
(br 114
(k 6 9 0x4bc88cdc8ebdc8b94b9787da1a762fe36bb081444fa4dd0e759c23a5730310d1dab93acf52f50339)
(br 121
(k 5 9 0x3fa07234dd150b9978fef73ac918cf9b85f1c26b14c4b53e5ed326efb)
(k 7 14 0x2fd091734b22a7d3345c82fb15029f8fa850be5f9ec4299ad533c7baf4389a229adc3e8d18aa9639d9a39e062e4e169881afcff759192e47d144d19f85d2e531344cb209054ed3748dee5926e355a616416b146b428e348cfb0ac469d6d39c819a347d9ed9a34c853e99c1eabf4153989a9673ac62fc4bc90c4d4fb78cc4315c97ce51b91943466061f5c640c5ca3aef3e446bd5a6bb)))
(br 94
(k 7 11 0xbb1d2e518a484a597672c64664145c99c8cc04819d6e51eef39b8fd1fa671ee67c047ba06f31e6bb91a34819be52d15384fd2592f25f214c45d1fa75b85ca394eb1cb030ce8580afc918ff0f2e9315763acff808bf18b3972b9c709fe3fde6fb)
(br 102
(k 6 13 0x11d91a3210c239b9236387d314a1a026a9ea628fa5dc8c90a3a1fd8a404fb055ca3462bec25976e7)
(br 104
(k 4 7 0x40a1a8e9d61ef054650d4c5728d)
(br 92
(k 7 14 0x813b43e8f362a1a4dc9bc0480c74a5bccbb8291b0cedf226719e6bb18b0391a34469173bc97bcc2fa4e3a9488d1de204a6f32ec49c75aa27f214a60a084bb8686711af327f012ec5dc35ea53c3c9c32f72b4ca59be2351540d762048ca46749febb6a90a4760a2edea2870d10ae17286aba602bf103469a6414ed798e13b47bb55cafb)
(k 6 12 0x28b1d22ae52ec81c5d053cc8e923a691d23b233ee764762e5cde61b60af505f90c7b3ccfb0922e4060a6a9e6eb25e4bc80d648ecfe8a2fd233cd8e0861ae1113485aa1a6f939d7634c57729e687)))))))))
(k 6 11 0x21e7d96acb085879a67dae431cb53562a355be819720fe7789e409f42d5fe249025f0beb95d85911cc709e1ebf1132e57e7b9ce718eee5))))))))
(br 73
(br 93
(br 95
(k 6 14 0x7b11c7f85f7aad47e9271da7137ce728aef3f4b51de7ea2eff2325ac4cfa2145d0b5436aa20e967d16a354aa7297dea1e48d0c68513b1450d769f47ab443ec5d72434869eb091eadf45d22b1)
(k 7 15 0x779ce7f21c808e7779dcc71be18643b9d0f389a6a90fa425a64761e475ce8290520ae78b9864251943d057685311a8330c4194a46bb552b9042b3c2425f54b9c8321a46dce67a1c6a9dd72b50e7548f26996a991a6355174a5ce63ac48785c90533a9499678ae3b841c15191dc3ca770f6f8f94390f14a873bdceb30675a9fa768cf469a61a4df52d622cd32d1))
(br 99
(br 95
(k 7 15 0xd5394aabd47491d7a93b72c5c226917a9fa8c9d21f61e38992df0f539562448939c2f535470b14f9488e10e291648851fae15ea9c8490f10642a1e72b856220deaed07f1fae1419222f46d244c953a64395223e5fe8991d21291395ea9d1d282913425ea7087d0753964e87a1281a75da3d47aa568540482a454eb9)
(br 100
(k 4 10 0x19cde2790313c6d244a97a99e2f4a9809bea7)
(br 105
(k 6 11 0x855e88530c774e93154ae499294af9054a4a8c74f9939298ba564247290979c9c7ab0ca88b930c9137d3c62be65e0c5939866f0de7e2a252ae59ea7)
(k 7 14 0x1e4fa348bd61922a711acb22a769cab91fe799cac530461996718ed5c98aa91fe67a9493949445297691b8b9676188311374ae555315524c8430fa1ac8dba5524ed7a4c89c95243629bc49d2b3782cb986fa886f9dd2caaa1a7caa22e69683538c51013e98ab911aa752c1470986385da6291a84837ae4cb3155220d3243442a3246a2ab95883eb2c3eb149890962ae54b0f))))
(br 95
(br 83
(k 6 12 0x3d63a72a14993243d4c538830b5417d72369c4f9488e51ca749f6b93150a474855a84f24532d31c220e3a809624a446e5240e235124f9341427ac73b3e435a767c8ad224a470c756adf)
(br 89
(k 6 10 0x23a9d2c42c95c9112261a2652d0646e1e4f12280a1e2b1de2f4b285d93a129d488df292425de5a88f277a90f1bf1b8987d7090e7f)
(br 92
(k 6 13 0x8524e48a56739f61aaed3ee1e7f2567d9d23fd1772b4c3441db4523af5a59ca7d9fe4e30c68a4e829fe362161e21e72a14c11da319c6069d07d938e969a06b5)
(k 7 14 0x27c3c70cac7f26e245066191d0e2e50be831066486ac748bb25ea556267d21a1f49d994812f61252e2e7da443e9f64361ee13f8428f2c31fae123aff0e9429aa32a44488fb748e2e56987d1c27f30415dea7e9aa911aa35632329d30f325beb11621f214d6a7f37c3a63a3a9caf51068799237c3fc0d6b133e9a62d5fe34c69a1e41ad5861944cc34e51326fbd5225e8433950e9d))))
(br 63
(br 105
(k 2 2 0x17c87)
(br 115
(k 0 0 0x0)
(br 103
(k 6 11 0x7d106b30a5769fe7aae47a820ddb270eb1b5c83dd725e9bcb5548d11175c9a279c74215728d52c143e901528e15c87d5a8b95496f659330f21e2d606fb0fac9)
(k 7 13 0x8787d5aa743d5922e61eb10d198aa4fb041ad69614a75d7c878295321ceb8792b7dacc6487d5a9063155212745d063547aa747d37c14304cb1d6834e96a588c552c3cfb59b7c938fb6fbfc9391b599d62d42a4b523ab9b1c9cb191b4391b8988375ace1eef))))
(br 101
(k 7 12 0x2562a419c14c9afb3c8729c5c8c326291539de439bc77cdc10c54ad4c3378ce49c431278299c2fc659e13c6f4393713c5490dde7dbdc938b93ed9f0f0434691b5a864c9d174ec5fa591b236c99b8c311a64ac432accde0b533cdc49d6a54d2d0b418ef262f943501878ff49df6df)
(br 103
(k 7 13 0xb922e6894f05172b5232c9172346362a48c9527dae493ace960b3af953418df05b185a8dea921bdc2446f2a566608671f270952b323ad15a8a98c992485f6df1f62d448bec675384f1ef1911afb5cc0c3b86544c38c6d01339ee3b4798b346dda671db031ef093ec7490d730f0ce19481428a723a2154eb51824860a2625d8ea9454af48ebd47a96b0d0775aa2e7d86943a7572d3)
(br 83
(br 111
(k 6 11 0x9123a475225e9628d2a43163ab526ec916a469921f57a8311d06e3ca458a589923256ae7122418c918a91a58c99c8cefb)
(br 105
(br 119
(k 5 9 0x49ceb14a3d4a5464b9938b9758b5439248d8b193922438cef9)
(br 151
(k 7 11 0xb92fa2d4fa58885529221f74d1f729296f35cc9c648490ca3f33922178514a4dec317da987649cc327833186648ecdf4f0d5175225a94a1e67aa149e3d48627ab9326f53392b325865f0b549c99325ea5889952922f9)
(k 7 10 0x13d4ac9c992959fa8dca45abcc95c5c8ea525456340de6355f2324e5186f98d8b98b92723af31e7054a474a3a3e6ef1b0e5324f327c5cbf4f1726285d3e522414b555413cb2445ca4e522c510e7abed0a2e5291f291214a911a3ad1b2632b2197ce22146f2c5333f)))
(br 117
(k 7 11 0x3546898a2e4e109ec59fad49d8d55a9194de7e8d137629723556a2d4de5f1726889ba158a2be34506371aa67083b1aa29fcdd6aff0b5194be418c32762fadeb90be316a2d510a6737862ad44283348b0c9fc5dff050c530c629324f04fa88ae7e3145a952377fb9cef)
(k 7 15 0x1aa5c9230532482992b516a0ccbe2e45320b2b378d14186f052ae454ad5aa8c8fb5e8f368d2c3790664a3253e6e4346c9e2c62d6be3320c489bcfb3391b2371977bdc0c5738e57d96a53d068525ef312241a64c92784889137b248324e2e4c3978852f92737beccf03))))
(br 105
(k 4 8 0x13ab9264388a94e8d64c9623b94ae7)
(br 119
(k 5 8 0xce5a9070f4641bc76c3c833396b42517758f721a1ce7)
(br 111
(br 89
(k 7 16 0x182224cf0f4644c4f22729d354cee7122464488eb38a26e733994358770870f89876b517a2181ba4e17833a99d76344c43338768326e304b528621a1e67465063f21e0530f9b937738670b94b418764f091117a1aa6673e5ce152830ed6a573ec4ee3a3043b8789d0ee7503d878dc9c99ce21f4f5152eb2c6c34189bc753924e9dc3cc321f1b8991b356026f)
(k 5 11 0x6b27a39c8dc3ce28086f35aa499044b9d0f1bd525f1dcbd0eea5))
(k 6 13 0x64aa4992d44c8a9294f987acc2e4ce7585ca06a930454ad4b137860cbc6f46cee30d1321e10a9d27e769ca4eaa427c64de3b8ed85bad66e71525bceeff)))))))))))
(br 67
(br 82
(br 101
(k 4 5 0xc920d0326e3263667202df)
(br 89
(k 7 12 0xb70aef746c67216d312320cce2d5d61252345da6ef14e15c3dca4d5649732a691395a67d9fc649062e6467dc7c1e476bbcfe54d1b2367b2e5ee1fdc70f07947c57919063e5a6bb1d69d93f46440bae3e38e1e48ddee7106298fe9d8a2a64d13ee164647dba4aecf)
(br 93
(k 7 11 0x1ea3fe0a8307498d4f8da8b23102e70fa4c65215dd2d314e29e067987b698165a6609b43e8ed3d51a6999c7a9da79418830bed3414df31ae42391b0bac991863879ce3fc6a932a769b148f87d649093fc84c551773873c7c5f8c8a782a1ee3)
(k 6 13 0x7b91b3e49991b14bd4dc818f3192c53a471becfe759ec1925ac8cfb3f9ac668cd344895a84f5c922831024285f3e58a5c8ef41b4c7c9231a30f2d45cb4cf61e6d335906b70b50c62bb4c46b7d4ecf))))
(br 78
(br 91
(k 6 13 0x30c3588d11b273de4632e967f27eeb4dd03196798eab51ca29e06bf212769863b9723dc3c40493be54e8b93943d862a4429fc3fafc89358f6d3)
(br 95
(k 7 13 0x8798c2920a314f5262fd80901729ac828ed72a2443d03918e544a0c28a496fa0669a76355111073b3e5224c498c7d1748482c8ccb808830e7819fc24b4cf9729271fa86a0adf64a9c878633b5cab92963acf593a4284843818cb52ceb40dca1be69a0e1eb5)
(k 7 19 0x21e1ac64b7ce75497ac520c214df2987bd8c60b4d06b938c38d4b10562c8c31b24fb226e73f89d99a80b15be324df8185d37d7237d6a18a31592729f6798c95a9fc7cb7cf6264219395a9f2df19a6abdd063cc62b9c41ad5d63a4d52261464e0a6a921479c9df275b1424ae5a640c430de42b4c80bad86a716a2f4c9245be2d5a6cf1ee1326314c7b1eeb540cc34dd4ecb)))
(br 84
(br 70
(k 7 14 0x1ecbb0b22ecfaa717620a7e9ed7e8910a6b3bc53ba43d8835e8831cad35f9133cc4ee26bf5dbfc888f37aa42554f374922d50832243da9e72214df809e68799e21f053b4f55f8531fd6e3d4f3222ed5dae47ba0609ea72657647d86415375bb8c5d99a0f642c144d3d5722b945769fa3f5c6d1)
(br 76
(k 6 14 0x17e66bd46497e7d1661f469acdea1f42891569a365314e7f2f34519ab56288316f0b39cc374a0464976799067d96a679a60d6d320cb55fbfc59905748bd62b544f50164906e318ad1)
(k 7 12 0x1551aa5eb7d033dcd30da3e9fa5eaec415721bd7a2a888bb56a3eb947299b011276a9daf31727e9660a26d3946a974bd698629c26d1747fbf461af48bb957e2e4c52f4cf1d23157240b0cbf1026a9acde20a5b8f76a9b45caf4e5418e30528a89a204d53fdfa5eb1466a0c53bd59291)))
(br 72
(br 83
(br 105
(k 5 8 0x3d4074656a90d3560a415cab9166c91296a8d51aa409ac6314cbec5)
(br 117
(k 4 6 0x3345d87f59c145da0c6698676966e7186bf)
(k 7 15 0x628c5738e7649f66308d18d8a689927c99a6b0d2b316619a7f47c859181c476c24fd31d0c319fee32cc8fc8dce47c6abfd063e421c4c835faec7a8c3648f55c8bb47c7f27e8d8d6651f6f5669ca3350b0318a07c8fa0c5b8b9868b2618d630d8a6f8286b11b1f11aef918b30bec56486f193233f8b97dbdc3546694338856c50ba91ae5133197e0c6c52e4a618e062ed06df)))
(k 5 8 0x20ac520cd32fccb21e315023445dc346d3b462b94ca3ddc6b3))
(br 70
(br 51
(k 2 2 0x21ebf)
(br 83
(br 65
(k 5 7 0xbd17ad517a6d127b193f89bfce31a6b90922e8d62a8d21caff1ca5db54c2b5)
(k 7 14 0xdf34ccb2aa2e5ce2e64639dc6354b92dda67f0c531996699867906b1ce7f5e863629a6e506299b432372317f0338cfe69986c920610c4f649a6b514d6a8eb7f96e71972f31f24146ac25ce10ca896b0933482ae6463d491c3476ae6060b28da76bf1fc4f1ae267f9237984f61825c8cff718f54e462a1a5cafc898d5359fda6bb))
(k 4 7 0x435d906bf32c728533289265906b7186e3)))
(br 76
(br 51
(k 6 12 0x7a8812266d3b57647cc587afc7aa2a7e8eb768f91a70b9b8bd1fac50f462ad4790530ecca85408833b4711457ca05763d47aad45fd1485aec5ebb4698d8eb212bb1e4739deb5215aa215c6b3)
(br 63
(k 6 15 0x48c315766897ae74e4e53cc629bc628e5738e76ab24fb18a24b4c8d9136a8d340d7635592bf1965f881699c6b721a7f9aa779d22ed7eb5)
(br 90
(k 6 9 0x43c408f2bb21e425761c4d3678f343dee324f743cf377acc61adc47ccf878f53b48598b0d5dafc599becb)
(k 7 14 0x3950f32886409aab330c5e8f71a6e51aa75c04f318a7ab2566658c9618a75fa1442b3439472c34ed7590f1ab0120da6c123e47e12354629e47d20289a147a9b485bb57e3d4c967873b246186b7399466a0c32afca18d55f9b49197e738812ccbf194631ed8a7906b739035fa14a58e95fb4d4ebb053aecf318a5dc3cf21e506214bd395a643d7eb7))))
(k 7 14 0x2f4de73a463957e7d9e67f24639506394318f2bd7397ebb11b4ddaad30fe1e4f6c9096296e56a911748eb798532066a9ee13dd6710e3271beef0927cb4d065b8749e6d51aae716ef95d8c96582faec3090c2f9e67f2dcf6b5)))))))
(br 83
(br 61
(br 78
(br 115
(k 5 6 0xe32df03334899066492b80b7c619ca81a522f506eb)
(br 125
(k 5 10 0x1e60ddfe3f99ec70ff222f363d2c959fa4ae4e9f883a5b7c6f986f70fee30c9378fe679bf03)
(k 7 13 0x20cf33dc6199c35903808c7339e67f47c3fbbc628b9a899a7cb7c31cde294f2418c76193f20dd62343393f809bc808df59a0d9a1ee4fd8e599bcbd98e7f37ccf7c86f48d6e31dc7050ce758565447f0ae962372320d4b9c8838188e9ea94a0686a5723103053e5beb5037b8e62778a53f43fc14d58085ab8ccb86951206619ee6f37d233e58ac9)))
(br 76
(br 125
(k 6 10 0x868e53ce4e95a46c70de31d92419cb031273fcce81b7c319ca18f27819c63b5e67f0fa40d9a5286340cff4b)
(br 115
(k 6 13 0x40410d3f618436693f528f21faa51e446a1612bb1233fd771b25f030be7fa267f0c35da02eb1d6e5)
(k 7 14 0x86b84bd334bb30c3d5527d1523fd4b1cb113cd2f0bf235d891aa5ee315be1fb0163888d2c629eb231bcfec90c6598332cd5329ef3a58468f3a79da7f1923cb7d1f9189c8859f8f27bb7d0650c837f89fb151b2f462bacb337c145d8df0f53384ebb31cfa2fb2744dc22edfe4a482d45d619d8614c959931318cc32f8e130c419f5f2bf)))
(br 82
(k 7 15 0x8d02638d76235d7050660674354d03468989e47d1fe7f1b5922ed6b4b0671fd921844097a7f464b73456a162316365ca065b9fc5cb1c3f9c282b7c18cfe3e5bebb46c8c234fe5a9ee50cb3a58676f87981bec3387f5a83fc8c394fe0cdfe6fc1480b8470bed1a8510a32505215761e4205be3adfe48dde6744a0c8d87f2cc8db7e0ae7)
(br 66
(br 70
(k 7 16 0xcd0ceb93a42fccf1b0193f9e667c0c908a970915415726683362b1c9091d618b166bdc90986bb05eb9d19908c37f9e62e60aeb1d65a825a46e13fc544ce5db0c70b34793cd8a38ceb2ec5dbccb1bed720b2cd236b93ada22e4c580d34434b23ada22690320ac72ed722e59a450be30d7e19c33b84f32ee463445bae4cd828671fdf6f517e73a0a2e4e11c32b2ee463349fae50648e06df)
(k 6 10 0x384cf354405d671911618fb70af47ab44739f6cd1c25b8bb3845e9fe0a3957e1fd11738e11fdf6b90bd3fa3234552b5))
(br 65
(k 7 15 0x77af4b90ca3dc7b9f43294f20a6ab7cef2dc6e31cde5546aa43088d6f87d5d88d7b8df1bad43b43eb2505468cd5e87f893d8d7b6f92330cbd5d9ee47e068d54903588550861f5767b91975a356a07e553845d3499c1446f9a237668b531c298c6bb5c8bb618df186c7259b45c96a79)
(br 70
(br 93
(k 5 10 0x57cbf1f425b9c48cbf939fe63226669fe7c9c7051de8f9bebd1ce89ac681bac0fbccc3)
(br 117
(k 5 8 0x3fcbf23257d398292b73c4c82b0c73c0c52e32828bef3)
(k 7 12 0x1526f3bca99aa1bdc641482b0ce319e5c986bf0c35f9de2fc8e3646488bec8fc8e066720a7a8678e923958f5648ff79882c742fbcce51eac93c86f0deb919b23368635fb1c31a3e8198e798bf2c4b524e71a065f04331e46899c64b708891a27db8cd5668319c618e72591c649e467d99c91c042c8cf035c9fc5545ccf410cb918ccf393244e45fb1cae464e6260be5cce53f44e06df)))
(k 7 13 0xfa673ac708b3669fc14503394f354bec339be44cfe639136aafc72aec8286aa0aab97e615d8bb6f8b90aacd3fb9c33b246f85f5d888a3266aec431763ad7a66aa42f99a5c9c42f51f5dadcc23d4cd19a5cd34768d566973053cc76af4fe2fce33ccfb1ea669fccf2a288c64bd13d3d502335aa5eaa4ceb50b930c82b357a2a8cd2e56a79)))))))
(br 68
(br 97
(k 7 17 0x793fceb1f6c705ed320a38ce93b4c9464c65f833c151948cfb215ee324fb48d8e48c64a734f4fd2f13a1e49d19e0a738d59798da634cc78186734dd61ee429c26716e42b4c2760aeb2584aebe4add7053ecc9599bc7391abb0a63ba4607163d8d053ac938d5829ced337895aec234ce549ceeb7f88534d7e83)
(br 101
(k 5 9 0x8eb34f51bea514a648fe4c8f537acc46cb53fa06b711ac723a709febf)
(br 93
(br 59
(k 6 13 0xc91020ce3f92cb746867648f22d5661e4849be8fa34c72305aa0a7f9389e14e266f9de2f5d68308d236e314cfe2790518cbe45cb7a791f75b9c7a87f5c922d3)
(br 51
(k 6 12 0xe32585c91b7aa34669e4c7232bebf25e59b4c2f94c11a47d92ff264f5348b32659a5dc82bfd4a235723d4afc9cb1a568fbfcc6474b1bfc652e440b8c9917a4c5fa54b547e83)
(br 47
(k 4 6 0x11b2fc52b4c2e879738a56997e631d2295a653)
(k 7 16 0x1191c6ff47cdf07e529324f14a106184670532438c66e716ed32985614c97c9cff1d85e8baa507fb9cc929a0464a647e138d239c1dc2447451485ce8285964b8c9384c244a53adce5308d91c4c84bcc3a5aa408815c85386b4c46afc967f23e1ceb93346919a99212bd204fe1fc3fc1411b5f2dcfe97c8c5bc646aafcd39384f1186493f82927719e67f7f82ea3448992e72c6d32fc9663))))
(br 49
(br 91
(k 5 8 0x939bc6a85f739015f8b93549d699fc938cd7397e3546ac04f36990c69bdc3ccfe40dce6997e4f)
(k 7 17 0x6711a2e4de414bd418cf106bd7d8bd73a742025cc157a37d9a4eda237c6aae5ce7d9fc4151a6a8fe40b4c1fe831e4a58c846bb4a5394418b972af47f7d87169b1c294694e8c2404fe1f4a53cb243b8de2f46f3c88119afb1aac944cd33facc19ce352a441aa698bf1f1dafb4c57231dc231cfa489a219d9a679051cae71f63e8be6f1aa835e87d59aa46393a4c992202df4146fb5572264d32a5c20adfebf))
(br 47
(k 0 0 0x0)
(br 65
(br 117
(k 6 10 0x1b46aa1a68ad45f9c29d04b1fd7219886c1425bcd6a54a346899a3456aa52641bd72214e723505276b5348ef3854a47480c159abd)
(br 127
(k 5 7 0xb5324fb0e98c8bf648fe2f5f6c70c9464ce298e1264862f4fedf)
(br 37
(k 6 10 0xb52fcb7124b1b8cbb8cd17ab5219222f45eb54492a2b93fb7c6a8a56496652d6ef7172234a51a62e738b9799278288d264b55b8e1295f2d3)
(br 137
(k 6 10 0x7187cafce96390c66b2610cae2f63a88993828e167b7c5f8f5648e38c87f37dce31dd30327a49e0ad3)
(k 7 13 0x21b7c6f3dcb731c37b4c468b716e552659a7c8bd0fe638cecd16af5348d31ea82b448e8fb82cfc795c8668d2b7275222d41f8e15e972df172f707e7f2dc82b4d4b2724e10ab9286b56796e19d7ea793f218552fcf5102b90aa692458e13d270de6731cef7b8339a455244a50fc2fd7271adcfe2e4e317248b1c1f3b)))))
(k 6 11 0xb7102204e2b51bee73245bb4c1dabd2e4e21d9524646ac145bb9dd619c7a9d701394c9699bc649be0662f4df0519b230cd37b264e325f669a2620482b4dd67f)))))))
(br 78
(br 97
(k 7 14 0x633fc808d318e433ace25b9bc3d51a2456e79202404f5389226a8f264a042dc713786b1ea71354c9409f421b2c13c75b352234d92990c97d903918815f8919928298a12df68d2cc7d1f6355925fa04de670de1c5025c88110232c3475b44b248c7bbecbf33a141bcc939c3f2fec63dc3e50538ce47ca144293327698d523e988dc6f19dd683)
(br 101
(k 6 11 0x450244fe63c8d8a52cf75ba3440e46c90677a86b3e86b52ad47987f59a06fb2021fcfa299fe1ad22bf)
(br 65
(k 7 16 0x414d53342668a339da688fe6a99ab314ae7234c92763bcd14059a3edc239dd6bd0922661a08d4ca0a6787e5463b272764cc0c4cb7c4c8fd81be52208a749ea37daa9924686992813eafc409be818d1529c2206811a6a53ead4708e73190d23a86ad4652f49da14908e1869d27dbd47d9eacd0870520ae3469212431d11d699cf510ff3b38d4ab9)
(br 89
(k 7 12 0x48c5b863919fc17238503273f9320ff272a46aa148eb3467759bc9787d279de48899102cf3b90103e81378d54044f16f3914a853fb4c5e9a63787618cd33fbec5283e9c4d523a3fb7d02b52427e8429bc2b0dc77758812f4b9295bee7)
(br 105
(k 7 15 0x33cef04b1531308ae13e91a0fab7324c748824a347d5c9bc58cb92dc9627a262de067f1277984b80893a04851ea99324fa2d4c5194992345104f2d5029891a77c9d03344855288e8fe3f602b7324c7708b71a27f47cef21a68afcc3ad5d61aa2657f2732437ce5226b)
(br 49
(k 7 16 0x6724e2a271ae4c540c19ebe174962e4f74bc6e25eb9938df899fc122df40d8a549ad1a5bc8c5e87f5c8f76291b1db2717a5b98b13242f338c47e7693bde0a819bc4043bdbe5489e89a06c5918a937b24648df0c7b1c8cf340d8a294cd5e87f2f572fb1fe5c9a23344ed1ab944dbe1fc4f086315bf1381b9c279fe648ce206812a2990feb73e88e9ea828b7729fd72bf)
(k 7 13 0xf71226694b4d0de234a6c8c4c9bc37bcd8a1a57b051e60fa54b164648d13819033798ec90e5279be0992779bec226df21a7e08c528fe138188090dd6e706f629aa6897a40d4a1bdd6324fab51d67284309121c9e4624458cdf2726eeb04e06bf053759ca1fde648deeb7)))))))
(br 76
(br 105
(k 7 12 0x2953d2027c9f4629fa368f53f4c53454a3241eaa4bb3ea0461a348a82144d54bd43e4fa48b143ea967a20af909f37468a52471b2fb3714b297e9941f4eb3f90a5494d1773d3f4812c4bec04921d262c2482a027eb0c749faa53aea217691294c37cb547087d8986e1be4e2a50635586c7)
(br 125
(k 7 16 0x4e4d62f8ee91192214ca7199c4265e8fb94830649cb0358cd6244c6598c341bdc40cd65986741b7c52d031dcc62a43c92261c34939fee941b1c37d8a5897e0be2fc634e4c9939ee4e58e4e5976391aa60c6c50c672c3493b1e06315e67183e9aab1325067f)
(br 115
(br 55
(k 4 6 0x63212668bf032cc8990639566eb)
(k 7 15 0xcc2730c68bac7ec0c728b34896f1d6b309ec32af23256ff5da362fc42922c51c432a360612266b147fbf48d6f9acb796f419fe21432a345dadca19528375a960fd138d94c758eb899036197c4890921ac33fd762eccd818619febb17f034198c75864cecff1f866b992301f3b5dc80bacff44cd61aa719fe899f484b3491204c63345dbfc5fb54e3419fc28a062f4b36f883202c3122b32ddd677))
(br 95
(k 7 15 0xeb21a425bf234041948148c0c849fe70b252b152648fe2a484c34ff31d05468a9768a90f568c34ff31d0a21aeb3fcb75e8f9226df4fdaa831d649c27c247aa1243918939d6649ae0614c7d898692267fb5448d1af941aec3f8c55da56648c789881246bb2a5ea314a919dc220dfe631226a9dacb1d23150575a36c3)
(br 100
(k 6 13 0x1013149131cb32421fe1a548404f3918e3199fc7aa0d765998ed50fa434e54886a244f204441a446d1fd765e8f56698e8d0a926f034fcd65998e5dcbc9190d81976244c740cee2ed06c3)
(k 7 13 0xf338c219c6f70c53fc6c8d95586c0c35962df19e671067498ac70f731e5e8f906c3046dea869fa769f479b14fe3d63e2bef5345bebb18e1e58647cc637d663ac919be6523ed5186ff14a81358469c6330c7349f20ec62b1cb71d2e346c8cfe345014e4fd202eb1ea688f53f4ed599d23563e4058f3f0fe6fbdc47cfa329d286b950624e66af4cb2969fa4e244d6c51ee71adc8098a5bbac75accdf05))))))
(br 66
(br 89
(k 4 6 0xa88515296ed31a6e71a66787f5b8cd3494a83)
(br 82
(k 6 13 0x1765b84f719aa831ead32027089228922668b95896e34c74ad4cd3fcd51a26aadcc73591f1d2829ac75a0d8633cc737d963fc40ae5768d)
(br 70
(br 101
(k 5 12 0x13b3f90c21b7d530cc19b1cf70ce8bc0c93bcc3787f6f9ee531eec3)
(br 93
(k 6 10 0xe734c3319c831e6314b93ae9a14c92729fc758c548972df0fe4351f21b054190d1fe961ac7f73bfc4145141923154d6bf)
(br 97
(k 6 13 0x315023298e7f8d1959ac5c827b4c73bacc70ac3707e3a4b20a5fa441982f9ae5e3557e3ec537f99c758c54884b828cd5e8e93ecce6f0bd38517415d613da683)
(br 105
(k 6 11 0x31c4891d8bb14b72d5092c4958c58b94d82bac5ab84a29a4488b15c8d223a4b152692fa5524821ae56e2d5f283)
(br 65
(k 7 11 0x344e320ab91433a4fb5c90913ce58687f71c0c9d8ffb184f172488d4cf2a89172b1c5f96a67972172cd5eb7c639724346b68bdc5f9721febd3447fad4b59ceb9232d59d8922d422c14e1172553dd9aeb)
(k 7 13 0x1d6e70ccbf06fb148badcbd31e3212cd55a821b7ceb45dcf1358c219aa2999319a9593b84d8dbe37c349fe361ea811231b355ef230ce3d4bd2d41858a5499e68a44489a5020cc21b94ca58c70a461a17e914758f0309bc0d02205ee4ddd66a9fe639f6f3))))))
(k 7 16 0x650babf0de39ccac519a18e83748cd2fcd38c93732883334b4883a88bebf7a972b11553846d699037386b5f906314a23560a1bc37b9c70a0cb1669f218e6f4bce73fdc6c31a61726a9fad324f030dc10cde778fe1bbdd06b71863d57ecb1065b97e194df2fd02bb))))
(br 65
(br 82
(k 6 12 0x3719e415be6699c8f9016f96ebb162345722ddc64845bc04b5325aa7f1c65b8c9354bb166b77a86aa0a8caeccf1fec319c33ace022dc81176ff3543fb8dd234cb730da291)
(br 60
(k 4 8 0x81bcc5c9a6718ae5dadc329a26917281)
(br 70
(br 91
(k 6 10 0x91ae4e320a47cbf548b96787d5a8d51cf1544c613fb4c5493b38cff03086414fe1463e77bdc868e33fa3ebb)
(br 111
(k 6 16 0x3b4d508998daa8a9ea7fa3aa6ae418c6aa8b4b59572cd19ac91726499ae10aeb51f2668d55ac146687e90ceb1b4ce19ab52ece21aaf415d6a84922cf)
(br 56
(k 6 11 0xc6b930c259ee6999e0862f4faeb34ccf3384b36ad44749c9c705354d340c88c557234d86910d2218d35c866c65235e8ef3acb95a843308c336922bb)
(k 7 19 0xbb0fa18deac717ae32c64ed76ff33c7f8e567a0219cf51c7055c8d35a8cf68881bd501648b5262b9299755ebcc5e9521873f15f9dadea7a7e619fe3d6964fe27311925a8ff86cac90a26bf8375fa9f231f2909cabb9fe61c7d76545133d5053e4c3698b931cc37b87f8de8fa423fae482bd5d6d522a1ea72a0ac70ceeb14cd3488771da82ae4fe34daa6886a9fd7a20a6199d2335552434d52e56a40dc6e9))))
(k 6 10 0xc92e469adc7107e6191d0ba6196eed5c8f330d922dc33bd5627d069d2d155b85bd2d155888a9c70d176f5648f554b54354eb2ed866787db54b939d19588430b9219aab7bdd6ecd))))
(br 82
(br 63
(k 7 15 0xce2e9acb70d63545b9d22e98e2edaa6b698e9818409acb779a34e3066244718b746aedce1aa5d9728d698919194c8e85d8d52c4c71beb9154ba0fabb334c7338c529c8d1a0fa62923236486a88db189e7c8924b1d24897c5cc4cb76998c354df7a8f308a91629217496a5cbec148bb699c67d992b3)
(k 7 14 0x9b86791a0a5b8c37d8df598b30dac564a4484833c8d1abb1be2dcdf48b9c5cad4758c5244e9318635d96611a673a4492dcd67906196e912ed1a0fdf6235ce31465b1c33aec1e6c533cb131cc33388d6a83365a44d63456a810ce5d8962796a2045b9e4d67d))
(br 70
(br 93
(br 59
(k 6 8 0x918e761825c8e5e4f246314b96984b2985cc8c66b9cafc9cc67f0b96999a5b8b7739c6ef20a544f99183e39ca612626df)
(k 7 15 0x2eb54b70fad30d2330fa4d12205ab9334da0d8f2328d31994c8c9a6899860f5699fc1bb7c572e923798911227997a570c23330ce21a67f4bc69c7cef5b9ac3f85d109334ff739e6198978924b2925fa3e7ecec9dc9e4658da67f6a8f2244b90b91ea493fc8dbe1fe3158e372043695ce26325e2e646369922e5a61f4b90edc6198ca298bf08666c8ca8b4c91b0cd667))
(br 97
(k 7 13 0x34c33495bac5bb4d222e553050cebd0e20ce4317d523258e38c2e8d5388cd3290d22631921fa7f99ccb354b7165524547114ccb2dcf2314813547f98ecd489ac378658d11eec5272b98286390cc66f4892c5e8259c4cb31ceb03d37b4d0319c63bfd2218c35b1c7fbac82b4c31c0cf277)
(br 49
(br 59
(k 7 12 0xcf324c524e81b1c64b349bb7c3e9c2668490bee13fc7d3358a37daa14d7a3a46a9bf014ad727f1a617281c8c81b4cfb3f8fb6699c868ca7a8373fcdf6293940cdf172cf334f93383719cd319a6f9ee5f3e4a691)
(br 53
(k 6 12 0x9197e7d9fc6d202793241ea8cb1c8106e651b5621f57e1027f6297479864b1c7fb34f217c57489c431636315ee2fda653)
(br 56
(k 5 5 0x10ccd22a66ae42c98e5f0c73fc8633498c557291)
(br 51
(k 7 16 0x2c87d1aab93d64657c639f57e6483fccb2cd8d037d963699fc3f4e90d4fa49ccd1fd72349e458972628c22ca44bd837918695f9a65118e7fb3c6d096159fe06b1b34cde6794c2f4749eb233145cbecc90fa5cafc89b4cfe4d)
(k 7 13 0x31c1273cae50d35474a45a60866aa44749e4611b58e0b12e50348994351349e5d0c52458ecb1272a44f6999a5319a31592799ca1eab92a4d12c4bf18a2e4cd809cad505f3dd0362962f32e91b24673a0a5f89343192fb2372b256ff6f8491ea62c8c62c1458a06fb192bf6585c9bd171ee1be368bc8c52cbec92a2256b9326369fb9cc5a86bf1223a4be89b4ca67f)))))
(br 53
(br 91
(k 4 5 0x1a6591aa3cc042d4f569b9408502f3)
(br 105
(k 6 14 0x18a6899e648de54962811eac71ca1fd8a5896ae91d2fd2a28694c17d6a3258e348c9489c45a86d21a9193a2a3d552d5)
(k 7 13 0x174d50d5338fe20486df0fe1399e37c6c689fa388fd6abdc57d1d39c7f90d936f9191ca3a633373258e4dcc91cedf1fc678d8332d4d52f5d71303610d1733d9647466245d224464b1c81388c718e571be2fca94085f2fc55638cc6390ccf0316a335d646ceb2a47f5f8d5122df1fdce1fcde19a334ce7b8ff1b9194c378c78186397a5a9bc862985a9bdd6f3)))
(k 4 8 0xe512c5f99e8f98a3fc6cdf1e6f7)))))
(br 91
(k 6 12 0xb348d373e4c30960ca314f246ec66314c713f966e703cb0c1f0a6eb82a06414fe659bc18ca972824eb93798ca59fca92edaad3186bf)
(br 97
(k 6 9 0x414868c9384de32d02c51a65f99254b54314de3ddf6588fb649cecd1fa3ed016abe420a7e9f6f731cde5d9fee3)
(k 7 15 0x369fe19e7634cbec52fc31cb32ecb93e86985d0df0531ae46b31ccb2fc5db25aa1b45dcec1e4c6598e7358c9144eedf20af31fa454fa36b547e8f73e82b9acda1f7262f99c319030666b1fc819bd923cb2d8a8117e599da5cb3ccd06f0fd659e663b2421afdea3d46fb24e76686b19a1f46f1adea71b241bc194e73f8de408da5d31bec29afc3e87da8b4c49c7ec35925fb2daa194b93a4749b5cab1)))))))))))
(br 93
(br 76
(k 7 14 0x17cbf39c8d0665fad475ac4a51ce6395244c31b1c495f9f4898ff5a9aa6f98e5fa2431cfa3d4be484d248d523d50d354815aa0c192e731c79234314a573ad4833fb8c3f886a0d135fa466986582b443f8e3151869a6409c683688e31eab519ae743d8ab71ce44ceb39d060ce1aa57e36673d9f4eb244475f8a2994814359eb3)
(br 72
(k 6 11 0x2fc2b88d5fa0c41adc829925f9a20bf2cc1adf07c359ff17344ed8d9fc3f814cee35a127f629094185d2367738d66a5)
(k 7 13 0xed0b5222ed5c857638857fafc5f9da77b44e30c371adc3e87d5f87d718df10a831be891f5727f12339c299dc6a9f4df14334ca6718632a4e33e8e318ceeb93f92311d8ba76828f6e71becf418e31fa8b9be48e12354df20a635c9097485ad8c5ad34c91ab31719fc2e469bbc44d6adf3f9ceb310f21298b8cfe18ae7324e3599dc3386fb9ccf5c8b771a0d12a5)))
(br 89
(br 76
(br 61
(k 6 10 0x16a618ef1b1ea19cfa488e12457e44cee2fdde274a573b4c3791b5f91b829ce19e3e3ed9edf20242527679def7)
(k 7 15 0x138e72c21f886df339a66b1d6339ce69c7c75c2cf70273b49d204cecf19e47122b70a58910fc7dd63ae1e16a6b0913890580a4f1f2727d96af76f8f70970f1c2405ca44dead367867b4d6e7707d19e693ada61a67d73875c3c82c05be34c49d136f85d699f485861738ee6f90b77bac33d3a86b85066f))
(br 82
(k 7 14 0x939ee6708f8f28921491163af87d9cf632b99e8f9d68333b7c1e491275a675adc75887a36676790f5b8791ef0513a3c906fb23ee71d27090ab56f9dc8b9be20309276df3bc81878f752491bbc91c4d6a3941ea75a634c4eb7cf77d8ef648bd1d27984944dbe759a69d35493add060a254a74b920ad31aab53250a37cef13a828ae8312941bec748c242b4c62b25227f)
(br 78
(br 95
(k 6 12 0x1ba0a810b1758676f9f472a0217b0917adf42c42bb493c14a590f6f9da899a5d62aa189557a88586ac489adcfa7f09e0df2bac47520493adcfe9103599d1f6fa4e27a1ec3)
(br 115
(k 5 9 0x1527e97b3db7d4b172d3152eb0fd6f891699091bec534d0b759dcb7)
(br 91
(k 5 7 0xd5336120ec8ec5ced829fc3fbdc3f83b8f4852a62ed3)
(br 119
(k 5 9 0x2a90d3a4eb589221aa6f3c9fc378813f89e2967f67ad453c42c4ceb3f8f6d3)
(br 103
(k 7 13 0x3f9ca435a32724efd0863e47ec4ce51f2df3f8fd76a0c1c30d3f5553a441bd5be43483768df8bc14848f75c840c9cf77a8df205c2b509bb7d4bb1906a792b3fa763361efb0ee1dc7f7d9130faf55aa2ed3)
(k 7 12 0x17a7917ab524e833ac1ec749bc66a0d023357a20d86474339ec750752f64e2f5c2831aa5e9fd6a0c53f4ed5e8eb409627f1521fdd676c7e1e1ef630ac1396f194832ba3e7723e6f2765c90620daa7f7db7c3d9d6d3))))))
(k 5 7 0xd30cebf1623d4c53957e31517649fc408815f96e2e4fe83))))
(br 63
(br 91
(k 7 15 0x1275ca0c689ec6b38c41b2c489dabf1ee3d8c70f1232308d335a2e70fab514b2e444a34172899f4c635afc5fb9e1216321f135f8ee631aca5b2dda1c675c14bf0e55c8d6d38b90934c7b0d6e15aa74799ee7198e1f5051a2e734cbf1a65f9ce89318d3274e3204919a6f31eae5358d121e40d7e3b3dc82b8cc741a647398e2046320c82b8da20772a51a68a0c851527d2747698d721ec8d39c3bc3d8aa5)
(k 7 11 0xe910ac71ead50ca8b8e93f4279178ebd47ab54688f586a14fa3a46f88d42c341968aed1278ea02f522e818fa76b95055ca743d4b94e9c2b519237c428e93383e18996b9468e94c9ca24eb90faeb2253aa9))
(br 59
(k 4 5 0x33c76b1c85bacd31a683)
(br 82
(k 5 10 0xe35a93c6531cd30d38eabe8f9ca80a1e8d09e91098b443e83)
(br 65
(br 91
(k 6 11 0x244b5102415c69908d618fa5a88d68821902bf4cb4c48846bb501384f73d572245d271866b2d32c7)
(br 76
(k 6 10 0x3542761a275da555eaeb0fb031aad30ed3863e21b1c4e98e2750343cc7919053b5c227596a91fe3a5d67094d2349d7a85f40e1a4361eb5)
(br 72
(k 5 8 0x3d5051c245cdf5e833b7cd17a8f917b2910cff7e9caa90fd8498632d52b1)
(k 7 16 0xdf4fce50fa405be659d2811a6415d68187587ae4475ea98a323d5da74b1c5abfc1ea815a8d30ae3d5be33a04d51fa13c67246716386387a167788519dd644da6b11963d50264aa4fa3948e9ca750af3b4150f212425be69a0615dd64160215e1e8d1d619e4e3d50f46a1669ac487b3d722a45aa12df0cf270cf0f21e4f152d361a746f82337c5f32d726185e96a829ca67ae4154ce37b0d3a89))))
(k 6 12 0x32c5aafc3a9056885f76ae48496a1f5ca2357213d969d1a634cc72a92717c9e12cc734d3a891724e98a09d63ae461b14d1829ce30ccb3c8d1275a65f96291)))))))))))))))))))))))

theorem closed109 : ClosedState 218 (rootR109, 0) := wholeCase

end OMA.W315FirstRed

theorem OMA.solution : OMA.R_Green14_W_3_15_R1_H1_R1_H2_R1_H1_R1_H1_R1.H1 :=
  OMA.W315FirstRed.endpoint109 OMA.W315FirstRed.closed109
