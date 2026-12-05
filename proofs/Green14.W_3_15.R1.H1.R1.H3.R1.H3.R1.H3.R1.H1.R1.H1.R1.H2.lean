import OMAReductions.R_Green14_W_3_15_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1

/-!
# Red extension of the 217-cell board with 102, 115 and 116 red

The counterexample search adjoins red 217 to the prefix, with 104 and 108 through 114
blue. A new packed certificate eliminates every completion of these masks.

The lane propagation checker is adapted from Michael Siebert's Green14 proof.
The first-red endpoint argument is adapted from minimumnz. The compact checker
and the storage of its case certificates follow the earlier red-109 cases.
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
def guardR (M k m : Nat) : Nat := Nat.land (Nat.shiftRight m k) M
-- The guard band separates neighboring lanes even before truncation.
def shR1 (_M k m : Nat) : Nat := Nat.shiftRight m k
def rawL (_M k m : Nat) : Nat := Nat.shiftLeft m k
def shL1 (M k m : Nat) : Nat := Nat.land (Nat.shiftLeft m k) M
lemma masked_shR1 {N g k m : Nat} (hN : N ≤ 218) :
    Masked N g (guardR (tiles g (low N)) k m) := masked_and_M hN
lemma masked_shL1 {N g k m : Nat} (hN : N ≤ 218) :
    Masked N g (shL1 (tiles g (low N)) k m) := masked_and_M hN
lemma shR1_at {N g k m j x : Nat} (hN : N ≤ 218) (hj : j < 2 ^ g) (hx : x < N) (hk : k ≤ 294)
    (hm : Masked N g m) (h : AtBit j (shR1 (tiles g (low N)) k m) x) :
    x + k < N ∧ AtBit j m (x + k) := by
  have h1 : Bit m (512 * j + (x + k)) := by
    simpa [Nat.add_assoc] using bit_down.mp h
  by_cases hlt : x + k < N
  · exact ⟨hlt, h1⟩
  · exact False.elim (hm j (x + k) hj (by omega) (by omega) h1)
lemma guardR_at {N g k m j x : Nat} (hN : N ≤ 218) (hj : j < 2 ^ g) (hx : x < N) (hk : k ≤ 294)
    (hm : Masked N g m) (h : AtBit j (guardR (tiles g (low N)) k m) x) :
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
lemma rawL_at {N g k m j x : Nat} (hN : N ≤ 218) (hj : j < 2 ^ g) (hx : x < N) (hk : k ≤ 294)
    (hm : Masked N g m) (h : AtBit j (rawL (tiles g (low N)) k m) x) :
    k ≤ x ∧ AtBit j m (x - k) := by
  obtain ⟨hle, hb⟩ := bit_up.mp h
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
                   (rawL M d (Nat.land r (shR1 M d2 r))))
          (rawL M d2 (Nat.land r (shR1 M d r)))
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
    · obtain ⟨hdx, h'⟩ := rawL_at hN hj hx (by omega) (masked_and_left hmr) h2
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
  · obtain ⟨hdx, h'⟩ := rawL_at hN hj hx hd' (masked_and_left hmr) h3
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
    Need N c j d 15 (guardR (tiles g (low N)) (8 * d) (guardR (tiles g (low N)) (6 * d) (tiles g (low N)))) := by
  intro x hx h
  have hd8 : 8 * d ≤ 294 := by omega
  have hd6 : 6 * d ≤ 294 := by omega
  obtain ⟨hx1, hb1⟩ := guardR_at hN hj hx hd8 (masked_shR1 hN) h
  obtain ⟨hx2, hb2⟩ := guardR_at hN hj hx1 hd6 (masked_M N g hN) hb1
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
  let st15 := guardR M d8 (guardR M d6 M)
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
  let st15 := guardR M d8 (guardR M d6 M)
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

private lemma gateNext (g h c : Nat) {s : Nat × Nat}
    (ok : rejectCompact 218 g 4 [3, 3, 3, 6] h c s = true := by decide +kernel) :
    ClosedState 218 s := rejectCompact_sound (by decide) ok

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem nextBlock00 : ClosedState 218 (0x2000000000000008000002000180040000000000000000000000000, 0x7f100000000000000000000000000) :=
(br 77
(br 85
(gateNext 7 13 0x4343dc65092832914b172063f99ef70b92fc5f17afb3dabc40de6419637d94ea99033cd3f1513e799070719e530f39894f90aa68187b94a3e2953d958736790345e2b0f0cf17e8679854b14713395e60d07538ad81c6c58d2a5e9432f4fb1025e84c3c68683c5c5ccace60ea952e5e6164673ccee97)
(br 129
(gateNext 7 13 0x86cac37d1461e56b548c9594655d433cca35d94557d3c5c6324a56a41cd42ddde2dde6574e65194f57877ca5068b28a919458d90d8a9312d652a72224c6528d92b53d2946e1a53dfa53e6b4111b50e6a9195f090915189ad0d5f17)
(br 145
(gateNext 7 14 0x14f3f478dc445a1b2923617cfd908b79594f2fd1654a6453d7651a1c95a9e46d3e4ad16bd1468790da08754cb46454a7ca444a65161fca35fbbc3f54628d7a5c8f1ab976cf16395bdc2f6862f63e3892a58d6e90c24519762e4d54c9212fc84d1d7afb)
(br 91
(gateNext 7 15 0x2d67314f4cc8479c5478a0c515335d0e65aabc778bb29494a253253cbb50d4f0f12a77a5c9594e5fa1e4c53e37906f70e63bcf3a78734c94353906446ba7e8bd7b9f4595de2cf4f121b59c5e660c58e42994191dae9ee475fa8b2d63bec6be94ea9890a62ef2cb0d1e76b8a9ea29cb587aba0fb217ea8c53de65661e0bf0d90845bce564752b7e841cadef410abbc63a7e96a6a97d7aa2b09)
(br 119
(gateNext 7 15 0x4c51d2a74526b5721a912d42d5e6295468e879cf532176a3539634ed5e2bc5da66832114e6791ba9bc4aba8a1f6a097e54d8cf32be42832829093578ca48ca361e71b9ea3a8fc24c9aa61033d57c3c3e867a95f61d56a3d90e8494e2d51a4263a3555e327594c8bb54e5315)
(br 87
(gateNext 7 13 0x11946ca3233092da62c5c8bc5441e36286278e9078c879a05533929e9ea1261c84d0cfe5052a58d4f54839d3e32264b5bcca320d41a2c8490a0e8dceca1a9e29e812f50f20a8a28b4f90a232907f22c954641b57a22d334590bec1d8a28d45cd3c4aad49d574e6ad9063f490bce82255f6567172b)
(br 79
(gateNext 6 15 0x1cc8d82fa36991bc299f48da9ce646d21799073ce2a48612bb0bd399433cd76ad8cf0f12ba1bdc399ee830f32f97e8b)
(br 69
(gateNext 5 10 0x3ec869bca71f6799fc39cac798531e72b56d7a6294e8db3c83afc106c94757e5696aa3)
(br 139
(gateNext 5 8 0x86bd15291192951fc1f9dcc50b929d4610e36bf)
(gateNext 7 15 0xa51f64ed147dc5484c74a79f6cf0fe7b853a659e1cc875d91f2ed0741838a8c5388acf25440aec539768314e2fd067d17c4e2367314e41aec5f3b8cf4d4fd16190afcf77daf4438fe1ccbe53cde1f59e29d7e4085dc851b2428d8ec774c877324bfae84cbcc418dabf56e830d0b92f52e2e5ee3ce1e3f9461d4a514b1b0ed7ea923e12efb679522ed7e398431f64384ebb2d4bfa19e72b))))))))))
(br 125
(br 139
(gateNext 5 9 0x3cc485e6205221ce327baac2fc95558f55c9214ea6e53a32a3)
(br 85
(gateNext 6 15 0x1111065097e455ee2fe124d5fa5caa4a2af499ac6aa883a545da84b92a4a8d14a1d3c4c51691153399a81ce86bb1169141c76ce533a99394ae7626b4f4ad453ce832112151935798ff1f)
(br 87
(gateNext 6 15 0x1210874ee427a89d8aa0cf30d6fd13d103432874f556427a9fb4510254c445e8954e879c868a88a8c53e6a264bda2ae537145908f39d8c9aca832b11658d463ce7727)
(gateNext 7 16 0xa7212bb444a92fcf309777c54fd176153235f9195e9e68b49c1c5764f4831ac67a5d551ed3a177355c8b69de1029d2652abb19e97116b52a44cb14b910639a9d27a28bd54d237fc84a794f2f46e078712e64e424ae4d44a853af68a79c844ac545ec9c6f21d76a3))))
(br 119
(br 69
(gateNext 7 16 0x6b6286b5095a410b7798e62b52a4e9d42b4a74508929aa48197e253455d91d9e9454a499afd378acad5b129818992066f1dd760fcf3579295f8bb8a8991d612831325a5e646a5c4ed062966660c46ca606a710679b3c8ca53230962c6831aca796e29ebfd28bfa596b1540cadb78bf0de6e8d86b7f90e56d5ea3)
(br 138
(gateNext 6 11 0x6aabc6ab0653caf7990ea31e6bb1aa7985fa8cbba7ca49e8bb98a6e95a462eeca3b6423ccbb8e851aee529911d84843d3cfa2ed323984b5398acf)
(br 103
(gateNext 5 9 0x28ca1ac62ed324bafb2114a25ca39ac2441bc448a12a7)
(br 132
(gateNext 6 9 0x58cbf26290aec55686908ed9bc745d9631655eaed4e5697eaccf49b8b1e4d7a3ce764388caf4eb35)
(br 120
(gateNext 5 9 0x4649d97b3514fa1c7440e1b412d22f4a59accc99cac9093354e53450998ea5262a6a2f68b3d)
(gateNext 7 17 0x4cc2663a7b2d503133aa9218781d63a5ae87219e97a4cd599aa82277219c9212e662475218f8992833350d0f95a0617b0323681ccd631339dc84b193b90e0c99a06998caec8c91d2ecea2fd3253de64847f97abb2fd4fbe90e2dc6a92c873cec62e47b27a8c8f3beaec878791d3cc43df490d8d5e2955aa329e40d0f2a7335d8bb53d7d2b5462dc90c7479c368329))))))
(br 143
(br 85
(gateNext 7 14 0x3f4514e650dfaa72322f44fa44b1c85e2518a1a9e1f4f12e83a36285195e9594d52aed29e7685cdf52e52ad4529e628cd37691b3cd2f4123a29d2e25643092fe798f312a734b92151c5c3b642242ed878ed8e9079c9214c429d85fa25e12a91e63b4a787a0e3f8f341d761da835195328d2e87)
(br 93
(gateNext 6 11 0x27d2149cf51e70f14f869074a850a0d7a991435ea3662e1e2654f908bd439079da9c3b8735eaba0e7074aad487953485e2798f55f8f38e879af66b4128243c9578a4309)
(gateNext 7 14 0x39adc3f92e16ea712f412d61a2dca74f94f3b483151c2a9f4190829a9d0717c9d9e64ca0e835484b9ae2ed32fc7697e3d52a0d675798ed839074e90f0bf5ebb45e95290d050917eb5be85fbb45f8aec620412d7abf5084fd0509568772f45ec3c5ec242a5da7ec854e1aca71329f2b47e84c5ec259e54509135b6c862ea3)))
(br 149
(br 155
(gateNext 6 11 0x2b4a92d6799da34e663dadcbf1e63f4699e6835b8f65fd7469abc41b3cb2a224351d7ba728a9a6839297e93340d7b2dd7f34e82ab)
(br 173
(gateNext 4 8 0x878993b5a6832d6f32d422cf341d054f)
(br 95
(gateNext 6 10 0xd53c4819da79a82505fa2830d354fd1e65da9515c8a0c5d9064ceaa516fa445da3cd03a096ab917723)
(br 131
(gateNext 4 7 0x129111908fd8eda4abdf4ed26755)
(br 59
(gateNext 6 11 0x9707f3b5062551634cd6b71ec4a8d57693e5fd6a568733e89f3b5722c2952e666bb1da2e4bb2066722cf62854a295e61167b10aa51655a1ccf334d2eab29e4b8d320d56cf)
(gateNext 7 14 0x12a3faec971025f2c279adc205762256e4bd7450c52a1c972f576798f35799e0f34a97d6f3305f4b97f67879d753e0775d57a2c0fc5d9f559b58973d8fd5b8bfabc86adcf579879b4d53411aa5cbb42f9453f5160af2fa545ba2ca9172bd9997f23af32de820bf7f222b9214a1a7ddaab))))))
(br 155
(br 139
(gateNext 6 14 0x39a55032a49f22c6094c458a73153b4cf32fc5794f10d7e2bd4e29d223b97b398fd678aabf4a646cfdad8bfa1a8c1fc8b2bd7e46d434cc7f539555bc7ed6e2aab)
(br 121
(gateNext 4 6 0x4244d6d6aac9c8eafd07)
(br 156
(gateNext 5 7 0x252a7106a92123f4bd539158395ea315341a52ab)
(gateNext 7 16 0xc90668d9ac5c56e57a0cc1a9c4f932076a7d5281a67711ef832bd064760e27e1ad31325e971476ca27d1d9e88eaf53a2d6bf207711063263284af507be903153831525fa1a998a881afd5a106af43a8c5ea06207570bf81dfd93ae8ad47683290fd53952434bd19256902fd51b3c53efe3f63a40c7bc753e838a9aa883a7c43a4481ab45edde365545faa476aa69f4362aab))))
(br 161
(br 121
(gateNext 4 7 0x57a67210a957a52819ee1fe2ebf)
(br 85
(gateNext 7 13 0x1194cc5c69f2126b1d2ca99242b52668d94f9091948612bf22224499922bb9a97f207773fc87cce362367320e423f88dc850f4cc2957612a7399af63a484bd0ee734ba9c9a9215f8bb46d4e879599c8ad84d4ca9a9ead91b2bd7e0567341c8794c2f4e697538bba9d0799c5c90a068696a41d354e62e1dd4fa590729)
(gateNext 7 16 0x1211faaf29e2b4248cd8d1b206579032bc39bf4cf2295a3f6c67fa9c29f214a456ccd5e53d6f0714553829e6b072fc14c9983daced9084f97aa78d878af6ba4345fa0f215a9072ca9493583af6664861e0eea78482f4e6a710c837b8994a44195e2fa9e06bb)))
(br 173
(gateNext 7 12 0x11929c4590746552d3262a7894bd6c62e7262f6323f51b236a9538ed4560ea30f19a8a38d883aa62a3d64e94d4c46e6294bcc54652b58ab4ecfd4548aca54e93c3420e53ade8dcd44ed7f3129e57a3643a1f2927a98c9d4717)
(br 179
(br 131
(gateNext 6 13 0xf30b790aec8714f5da5c5aa7cbf14f799a6ab3b4559764cd72509a65fa8c2a49510ebd998bd76a0c485e6b190628dda51d6999e8c4a97a0bf2169839ccf264cc90a8f078b)
(gateNext 7 13 0x989465316e99c75112e3150a61dca434ca63c663210a7230a6cf40c69a42998735ea06ab2621faa39aa6628d7a28e523ccc9c345bd47314664217725a8e461319d90e83818b1cc499a9f2110d2fca48194719103518f73b0a6875589da8c25c0c51dac51e4c25c8f16bf))
(br 131
(br 197
(gateNext 7 13 0x12a5314f2bc3254e738b917234b7b890e555320ec7b54b4c9995528e455f642486528e9da23b3527e2e1a6958a8d342aac5d957555592a5a78310d5397d5e93e266c92451d2b4ed2369f35890aec76a7ca6a3)
(br 209
(gateNext 6 10 0x16303ba78ab4a61a8bb4c5a6428bccc3aa42f322a908a7242bb22e912c69f131a7c74a6a314f58e424fa63112660beab45da620d4653de6a9)
(br 81
(gateNext 6 12 0x2f44ca669504fa7a9c5f95e8b2b42f6662c721488a12e6724363a5317a8ca0c8dbb47694f2991b5c9069f2423b54f1569529aa45f95e2bd4e2fca717)
(gateNext 7 16 0x9514445c345fbcc5d869a9c79ad52a2dc5aa94998697e3ccb529d3e530d34ca0d5326a3552945ccc4848399857c85e68d9faa9af490845a9c4ca0da6a93b4314b5204539725369c5c8a85dd3c14d7679af66614c83a99a622ca7ae57f54853b4e1a13e6b5a8a797c799a6579ae2eab))))
(gateNext 7 16 0x27e62ab94c5b8869ac29c84f54a898bc50d2b43f2753e13c8ca7d161ee2b22d52d321e7e8fd949319090d8a890bfccfb1a8c459fa5857a34d53330b7459520fa6b518f65dc8c1f97651c0c354a61aa535ea2e818534f8d32de1aab0fd40c8194f7d2b5151727e94c4e9aa3f6522358d461fa0deb993a8cbb918bb999035586b2ec5ca8de6bf)))))))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem nextBlock01 : ClosedState 218 (0x2000000000000008000000000180040000000000000000000000000, 0x200007f100000000000000000000000000) :=
(br 125
(br 85
(br 155
(gateNext 5 11 0x284f3504a71da8ac1c8d8c5969713162aad0f956cf433d2279d3c8da2a84ce446eb32b212ff)
(br 139
(gateNext 6 13 0x3fa3e90c551b4c52523e8a9465388acc52154476d3eaa2fde658d3a7ba443dcfd2c7159a8a79e93a2565aad23e679633cd5346d8a5c8b97b921455429295a58d4f3915a20e739caaa3b5473b)
(br 157
(gateNext 5 10 0x4cd030c76a9034ad4a4cd639a92b7c8712754715115519ee99c7ca3a5628e732511fb1a1321)
(br 127
(gateNext 6 10 0x27b2104aaee0e20ebb8d84ac1e12b1cd426b338da1296d041789acce425ea9c53a664453ab9ac747)
(br 160
(gateNext 6 16 0x51cbb1354c57679a127e871a3947538ed4ec6c2ed338caca31e223f9ef2b4e488945147a2c66369ca131f212a2909a7c8447e132d2565d9e725)
(br 163
(gateNext 6 14 0x98a3e7126a8fd8c455daa322ac713538c6c9d23663ce41fe072d2132518b548738d8bf27546426c7330999fd2d5497a92bcc22b113893a929fb2b)
(br 149
(gateNext 4 7 0x131159a4a631522b2d4f525)
(br 156
(gateNext 4 8 0x4845863e848a9a791b50a42586c735)
(br 121
(gateNext 5 9 0x133274bb27b4322ac52872d494595531f20e4cca12f47f2b4b95d83890263c558b35)
(br 86
(gateNext 5 7 0x4444c6071526a40d0f1b1f29d14f7cc7c3e6232d)
(gateNext 7 17 0x4d50711b909199996a4cd2d27a96a4b192c24293d8da134324a53d6362c862231d3322247e5b210ed4aad498af483242a516a6388a628b51c54e7914f4c5713dd2a45a04bf12eb909e5fa8c24a42679462058e2550328e2aa19a892c0d1f0e25c943353faec83a66aa9f2455558c9073e6427e8b1c465a4d64a44439cd4b52424866b558d8f92237f2228a9467ed8e3e91)))))))))))
(br 81
(br 157
(gateNext 6 10 0x117464c71d481afc9106b638c76a8293e4af31e8b1520e848c72762a17ec992ccc1d9e6224bf63c7c8a8892b476c648fc24ff2133363a0747)
(br 139
(gateNext 5 11 0xbf18e5fa24459fc31ae41ae2b370c31ccb947c77649222e6726aa9c5f8c78a8bf79a3e9d)
(br 163
(gateNext 7 16 0x1151766aa6c372b2c311538a62c72329ea62929fa99a5a8a915529194953118f3364d148c86ac65da1c4c78ac9c46ca738bfc778fd4257b1f2328aa5a456667f8d5454b993d8c3ccde0d4ef5f9196384ca05123bcbd528f69d)
(br 136
(gateNext 6 12 0x12a10f518189590a2abb09eed1f22e4bf349d45da0c79c7c192bb7cac612ac9909522367348a9c5f98e9d)
(br 160
(gateNext 5 11 0x3e5232330327290861a9cfd8da06ed12d84c7c46d238ca127a8af7ea5a466424263f332a2f3)
(gateNext 7 14 0x485090bb839318cbb42ecbd8da6f3d20ef318e4c63631cc35d8c3538a9838fe46d07a28b8b266f150f38dc7c17aa78d8c95c9aa4258e96a4a798f38f8bddc5218accc5f82fd8e4ac5421cde5ed4481cf5763b4bb212b93f8891dac729e5faee66455098f85eaec2f4e73306b5fa6463a1c849fd1f4e88db0c61d8c5ec242e5326a9869b2364ea1d4f23236233715388daecf9177254b5274666aff))))))
(br 129
(br 153
(gateNext 5 9 0x495191195de9c97a335f4ec96a4b0926a9dc552309d4dd067b)
(br 163
(gateNext 4 7 0x39a9c46d361bd7aaf9633faed3b)
(gateNext 7 14 0x5caec5d8de08ebb438a92e49d4d8f622a8741a44595762ecbf8a8e657ad44395f465ee57923a8a4e26d1992891923518d95344426e37352a2af17ef71235fdbc7bcee2b45192fd1178aaca3f41ce2a91aca12132bb5c8c39b93a1db1b25ef70bda8c948881cd231b1229db8c548acee8aa70ceb795e29d86314af4d915418a8ae4a8b55767f1ee46cd524abd236a117a9d5d9714dd5a4beaa17abb53a2f3d)))
(br 77
(br 87
(gateNext 6 13 0x19e132bb909437ed4445e433d19e9e91b1119f2d23654577091e67f13d5ea9c5d99219f457998f1527a7e8cf84a2a83)
(br 123
(gateNext 5 8 0x18658f2667163639ec18f199199f2b222569638ba57430c71ee468fa7618f11a1a0c88a2f2f)
(br 63
(gateNext 5 9 0x551aa63c2448d8e48d451f8c750c5420d8e9d18f1717663a2c63992fd)
(br 138
(gateNext 7 13 0x2ec8b1863a8c91c5323db1c6394525576870cf63916a91767a8c762992ad1f21debb30e3633d16a5246418cf48864aec6aaa68a9092152a745d8679ce3619e73919863da9c8da4646c819a8bb528bb6a867c7c8329e2215acf8b87184a5c638c746cf35d890bbc6aa0d12324bb1ec63a353aa1)
(br 150
(gateNext 4 6 0x11944448e3e47d6a45a7b09)
(br 132
(gateNext 5 10 0x4844be4248ea248e8e88b3c5ea771f19e9d1e631d764463f250bb3be368f93b3d)
(gateNext 7 18 0x4bc1772341e8a4466b511867a92b79c7d6f494419110992fc91b3cc588a825ed1535a8883cd4a2d053b45c67a2e978f86499e4192e61d4464c7d4e4451f92c842e6365298a23e7353863c7d12fd23633dfa4664b3912f48e3283a569c945798cf9285ec6d0758dfb472328895348c91a6aa70bf4595311908c925dfa445ab3d)))))))
(br 83
(br 161
(gateNext 6 10 0x354ff0bb5ec6cef177250738cc8d1117a56d863dbe44d5764d662b1a6e20d72176732473d4d4ed2e68b2123717)
(br 65
(gateNext 5 14 0x8ccccf73f47b5ad370fcb930cb5a4aff47c90953111865d9162a5f307)
(gateNext 7 16 0x1c433e3246dfb3358c6312ac3064d4c778ef57e666330e363e62a7b818dfe7c9de5fc6d072bf1190899c848dbe4f797aec99986ad1de46c735eabe1771b4c48dcbc7f61d1c46d867ca7630e2e54cc330abb0e6a990ce477ae221c9931815945b8932afa2f1b1fc90bfc6b3dd860e22ee66b19cd169118b64aee7f8c517a635d897618737793d1eaacc65114265e3dac646cbba387cb0d634ee7230d5b23)))
(br 65
(br 87
(gateNext 6 12 0x1214248ccbd2b2672d20e84a752720ef32bec518ea9c5499a0e58d3341d538acec58d9e31576768c784899b14799fc9ecd62b11)
(gateNext 7 18 0x12ac71433dd769d09918ca55d9fa439daa13541275dc8cce3d9e6b5abe1766719ea51ecf39a83fa38f59dc545692325f33354871fd7617ac745c24548bd33d3a6a935254f72b49d356123b4bb142d51e6f98aa5c4bd7625ebb84bfcb91215d862aed3a31c5d5085d9fd5a2edee2e29754897aed171109ac857707))
(br 87
(gateNext 7 15 0xed18679d6c959e61ccd623b3c41d19908ff93a4a79862c862296a12bb1e667a742b99e50d765e916242bb79cf41ce2e14c90aee6a3ccf63ce762ec54aa7511e65dcd45dd7e23150c38a9079d9433cc61c549d889378b9167f1099aa929e88b1358daec79d0e4215339aee32177219785e9e7219690946c84cd64a325fa1e71111b5291a64cd4798a73b8a8f3454ff2ee5733)
(br 75
(gateNext 7 13 0x11b3fc3be4e3562a8390e88bcc10e638da5697a4f4309626b77319e646435c4487848a127462a94bd909713ce2b330b94c84ebe4ff35c8c29aa61d6367f8cf7c91b8b9761cca90bb5a873528cf47e431b14529a04ff17a854a9212549aa7acf176ed0bb29c54f71cc2fa2542c3122236cf3b884b3c7741de67b05097cc61ce724cccf958992f5125689d2a477952a12b5e68b)
(br 63
(gateNext 6 10 0x2b62a8497ec3222848a5778ad15a60d14d58a90918f153cccf50aec379276397618ebf9d9319a856bcca98492f2132310ef33fca98892183a2c2fd1717)
(br 69
(gateNext 7 17 0x18ec51772b17e913243dc6b5f8bd33c6397a1ccee67c645ec9cb1bbd7658d33959539c8cf2ed22a10e618e635f863939de1bd8a324bb23527246ef50a748a9152551141d355dbcc232995d9111ded53262a3bd8a56dee1be6ead0e67986f62879bbcc53566a93a9467a36a9)
(gateNext 6 13 0x11b0ad158314e6adaa4678ce9919e4f2f447d8ead8da4ec30d638a4e3e5122fc4ad326b568afb1c63b3c6b1cd3a274d525873314ad08a4ca554a2957abb0ad15891cad76f7)))))))))))
(br 129
(br 155
(gateNext 7 12 0x1573dc56ccc99aab4312383287731da58edea98c541c88afc569dced999335cdee18b1942533554b9c9439a0f1753e6c57e4a30e7a69894c96324ce0e4961a4a62a232bf0ee7b7bcac929da559092b9153b49d28ede157152473d156ed62d4328cc35392ba0c6ca7895c45da44652aea12869293b64a45d292c73554e2a4d55154d0d223250ab9aacb153fc88a2f295392b29def4b)
(br 161
(br 123
(gateNext 5 9 0x125539114d5298ca12bb23288a52538f69b0e74b13f17)
(br 153
(gateNext 6 16 0xb92fcad1e695b15561dc41d2b2d465763ccbb5b95f6b96b4654e5acab51c444656b2332d5d871629db35096cae229a93553be42ae32968bb51ca4b5cbcc5a0f17)
(br 83
(gateNext 6 11 0xb58ab9a93a7fcf45c50e17687546631b036aec87bb6229a83d8bb52c44d79ec94445772f26213e87aaca335e7b171da929114d925518bb55a1a8c9598bac63b5174969729)
(gateNext 7 13 0x5941c56a9289da28b94c69f1111b5a96d92cd45cbe48687f4be4a84d44a796a8ca4a4966a8b8ab2eea2c52de4ac83cb496cf51b2bf252cb2f16b533bd355dbb425b3d54488c9c88c94b2d2576a30634d96f28abb929da274ed192b552d4658d561b8ed4958a3f62f29))))
(br 167
(br 153
(gateNext 5 9 0x4651160c96a2a1778723283e2ee33b1075d8bf35aacc5c3c5fbcd2b)
(br 123
(gateNext 5 8 0x372ae8b0d6325251f8f6a71319dafeb18bea5a6c5d97f2b)
(gateNext 7 14 0x2832524f6b2e72341d31125889199aa4e9189ac651707b5d8ee6bc954f3d1864d4ef5dbb4464d6118711eed662d36c50c55d96f9aa2e26daa8896b146bb5bea715176969daa898b8b8f32e6aba9e4a222bb2228ba327ca9e2a4daac51a2e4466226e5a1ed3d222f39292d48cc7cd58b4b10d9190943dda5f56f2fb31263534362b3b1238a8a2c54d634c26eae0fd22618f7513b48c9dd273bd772b)))
(br 179
(br 177
(gateNext 5 9 0x94cad4b4ec5165341222ed16e95bdc419de95c5491a3309)
(br 67
(gateNext 6 11 0x1333b4999ec83a6691aec91a4a86cec3f919929fa5c907699e72b222878bb9292b2ee3253aac4ad235d8d753a12558a0c36769b2564d93b4ac9b156a74692b9e9595d9234ed464ae222ee1315)
(br 149
(gateNext 6 12 0xc560c62d758730d412d25768a96a2a30f19bfabe43572bb1418ca2af72a25cbb4256327e8bb5cccc2acee456765aca08fc8cb0c815768a6ba6725)
(br 107
(gateNext 5 8 0x8b147b5aec9b177232469493d92a9c969338a90d4554f3b14e4a53a434e34b)
(gateNext 7 16 0xc30ab9dafc2bcbb9992f84a22949da0c2bb1c4c528dde22b3b3cc64dbc3ce76f715ebb64d775f93b4a455afd4e831de558c9554acc3e6666c98a0f1526371233259de2c929251fe2aa38bf53a82628bb7ba6c9d909292869158ccec20536bb5f9ff231da839098a9ee192b7192bf5ad4f4b107949298aa3241d119892f848bb919190edff73)))))
(br 83
(br 107
(gateNext 6 9 0x10d28298a2e576332926a9da525fe2f152762e9298cc94c5cccb193a4d52948d17b9961117165adf22369b4cd533d)
(br 65
(gateNext 6 12 0x13b2dc8c8a5459a70748c83dcc77af47f9079dca483a8c5e864ca53d77a0e9b1fe519361debb839ec9288726e0eb18f6ab)
(br 119
(gateNext 6 16 0x4ee0e9e9accd9bcb758c772765db4c870c635b0c08c4e9ad76399ec8dd2c5d931506524d62a2632992a6c4c97a264bd4e90e56a8c8da328a8c9236528b)
(gateNext 7 16 0x46c88ca488cf4fd23664c5452888cf63646e2b451770922b6319222a7122287559727e9e24553197955324b5aed470ab8abb4c5aa6a5d666a46476a2e45592c78bb43a2331274d6263354bc9abb49ba28bb46c88ab51945c9f848bf22aab2e54717f8a8c9a3cd48acbe760ec6b0d6ab0d7459991b45c64d4d3d192ed23287d64c5d156326676cee5307))))
(br 123
(gateNext 5 7 0x2e5251e66b252918f35da6cc59768327693941496a220e2a4a52548cb5d045fcce332b)
(br 153
(gateNext 7 14 0xd721d776b54c8ca2c5da758f1775722a5d915a28af2ed3a6b0d66350fb69722d6bb1935728c225769d778891de92a749dc5464addaf8b20e5bcb79feef276d7316bf57d775de8c444fe4561e8c8bb948359c58a644a8d24a9d153aab0abaf862e158b5253188a0ea38b0d7e2a2527b1deb73231149632456af2b)
(br 98
(gateNext 6 12 0xbf15630cab3f8de156bb1fd162dcaf3d85dcac5d9fcef1ec5da2cee710ee1deba179078b8bf6311195a2a5ae32178889c64a8320e68ec69b0f94c93b4464a4460e2ae2e9d)
(br 138
(br 146
(gateNext 5 8 0x274a2aec7f2134b246ef4acabcecbfa329e93b5fa56d7)
(gateNext 7 16 0x2acfe2ed3a41d2ba2873518834fbb41fc77a2299b5ab4769471dabb1fd911769f83898bb5de2dcef4ea544c52b7693130d32890be7784fbb57e25731222769acef4aad44ae0e3be969a86b2fd864442ae56ed61d3b4c9492fd35257295aa841c56a2feb55d93a9b0e24457646ed6d71562627126aa15a88d956715186b2ec5256b7320d0e3bd3a3bc6b9df83abc241fcd79896d5267b17))
(br 158
(gateNext 7 12 0x5652751495d1cacad6275063544d622b55c907b689f2d52349cb5cb692779072f488a92a58492b444d74d64abb1464389f2ae561fd1a27d2b4257e213072972b50912ed07f2d4959076b48d76445da2ee1363)
(br 68
(gateNext 6 10 0x4944ae82506a23bd8654424c646bbe66a2d50f968b58492b1ff2992aec83a5641d8641d7e49542ed)
(br 118
(gateNext 6 9 0x42494945b0a362ee6b070bb8da228bcc4576522ed115c945509655fa461731196cac5cd0f7788daee5725)
(gateNext 7 14 0x4ad0d25b4113b514f62fd832524b1741c9494127e324664688919839272332b41c516565055d458de83d441b6ba5256a83ca45fe56c38697f4648cc1c83ca65a25ad7546122fc5f9ab2b2575714a30a6c6aa743ba8c465733da62608c15f9362fcdb299296541c52b5c77a6c83a635116aaeca494c966abb)))))))))))))
(br 153
(br 149
(gateNext 7 17 0x3cd1b1a690a522e4595eb3746637110d33ce5a5666e94a8aaaa37070c741e22f147c839f22ed72639e25151b496530f3dc41d863b5a6449ee595558ebf43b8a12224ba36c56183eded2954490b557612177aecab63bfc515a646dfe78a321531b8e869dadea7b855986773ddfa4b5e74126252551839297c8f55ca8a92a32455de8e876c6d07225fa7b83da0e8daec1f636639075e91b54aadff47)
(br 157
(gateNext 7 13 0xb696d77e2c77d6d67236bf18b5d9e63bd065f9eeb3cc48ba364c62b492367f9ef250ed298a75254623369236879dc5ec248ca8c8dcd576799358a9358bc1c7fa467e8d78a9193be0e5f9ee43d0779d3c22aa3799564554522ab7574ef1f3354957621ebb8e8fd46da71f)
(br 85
(br 139
(gateNext 6 15 0x4dcfd0cf8db5c0d67f43b166195e565ae76c1c6bad4c59ae7711b9b895838d75ea9c79ab64ded71f14e5551d619e64e98b9e8d776d0cf7)
(br 123
(gateNext 4 9 0x5fc743f2ae2b51c4457ef334d0f23a879a71f)
(gateNext 7 14 0xd71fb370bf8e8ed84d0d1515ec715aadbe490921948a7c8490bcc5db5e6a568cd97eaa46cd7a99291195dcd4f35e931186a911935af68f072c63cc8cbe488e34fd9aa123f5098e8f9a0c7c5395a20ef646483399075a907237193f57a46c88c1c8dc648dcf4839cc7ce2c83548a946c6bc76863cca2aa6f94a69e63c3c96aaa2dd7a54887c6e8635e4a222bba78a918b90cd490c767a29e6eff)))
(br 93
(br 143
(gateNext 5 8 0x87b1d1d48d3541c8e91b798a9c3d9ef923a79a46476129aa0ebd)
(br 161
(gateNext 6 8 0x42453e6b2125b11252f923283aaa5563a41df31b1f25385cbbe123258e79853d14c788c3c83a1e62e4241d0f5a9f32f)
(br 95
(gateNext 3 5 0x8d98ea7c24c1a5307)
(br 99
(gateNext 3 5 0x4750f2eb194c51b)
(br 154
(gateNext 6 10 0x2428caab0724296a474f1f277cf47cc54839ae41d3d77c248c8d53c51b2332928e0ebd1de29e12889e725)
(gateNext 7 16 0x8ebbc29d19ad9194b5de24aef78aef0f2366bc4477c843c5df6748c94bcc69a522531977897a522e5aa4bde688cb53d908acbe6363bd19253215ec1c20f217f9e63e52925b072eb592331187a474f11b53894c1d3d33d537790790c549ea2a8ea4a1aeed5051d48e3241cbda88ef41c83a94ee41e9e4f52d4752523715409493bd3149491c6483cf4839dc77d9c8ea4688d3c4eab56f09))))))
(br 141
(br 161
(gateNext 6 12 0x47423d7d871af192cb0f26f490a7b2ab43d95ab5232ed1de54a2435b1c1eca32aa730e2ff3c54e5fa3ec3)
(br 143
(gateNext 4 7 0xa9232a0a6a639f2a31e6c3)
(br 155
(gateNext 6 12 0x14ed319e8cac27a8f9426923bca714ef92d55a354a54498e4447e952a71aebf8aa8c7aa123d57eb69e6c32d707)
(gateNext 7 13 0x22c1fb3d51aa5172f4579462bca335898a5cb0a92448ff56a1ea3c5bbc578ef0a7779ac879eda635c87cf5251de3bd5f1914e6bd25462bcd7459ff5b2b6424ff51b1c35cadc5546bf15225a2e5e87b22d7ec31ae2aa87538d7579473245688c539935b619214553515a649af195195351e1f07))))
(gateNext 7 15 0x1214752528d1f45c5195e639555fa3f1543c5ec399e31983845aa47fc84f131e224652120f47848ff9298b2135b27a8b0ff53bdc7fcbe3a2aa9bc1e2a2fc8390729cd75b31e2e28cf329e3ec3137116890d545a9c7ca42c524294a74446b63cd16a983845a9dee29cd78b92987a3ed31de418f75b86b699e723))))))
(br 157
(br 149
(gateNext 7 16 0xd522a6abb48ed746750493bfc83afc86a0e41e2a41cef39d8c8c8b787c8c8f8f7436d647e82aebcc2336b4c9293de8243f0e8f9e626e2a1370f1dd6a43cb5578f97688fc347bc3d6ed323e34d7f868d37b9de47dfac19ff4f1fe83915b1a1e3dcf969aac9c9295061a7fa32778f77e95725)
(br 121
(gateNext 7 14 0x22b0735c86a0f6b25e87d7446dde4368e839078a8bba8c2487aa34110787a2a51d5184d6c84a0e41ea24b68e94a833128e8aab6236bb8498a93c94f726a4a5365f98e7791d1df0fad929b78f1679ef4f21e90ae6a88b9c3eba2b687ae6bb2faa308ad45766b9a651acf875756a4a55114690a24f948caeab70fa095b5764a5ecb54550710d4dc3c4ea8e9f1f)
(br 131
(gateNext 4 7 0x10f47c5d919768a15456a29d5229ced8ba8ea3)
(br 143
(gateNext 7 15 0xa3a8c3be36d348ca9a8e57453172a3136b569bf49291b34d6b1521b170a0b4e363d4fd1a6b551ab6b187eaa71b20ebaa78cf33c3cf710fb99193bd77090c63b4d72fd46146fd699067baacbf9463b47bd051521b2507727e1abb0feab69adc7a9fa93a323e4fd5fee76b)
(gateNext 7 14 0x424f70a3a8a52929e31b22a48453a8d53262cf1fb0d2530f8d8a0c3469bc525918d3b390f1465dc6dfed71da9492933caf43494c3c4dc8c94cbd2769bbc869514d90f6b8a37f9094554e3f4b2c8cbb1eb0f21b2921e86c5445d4e3d96ef769d3c5acef434aead47c9df418791d7b894be50da7a4b5b)))))
(br 149
(br 146
(gateNext 7 14 0x127332c54a4b385da0d86ff0c3a8a530d12179a6c3fd77231eb1512161bbcb9a865b9234d9df0f11d629da22d42fd22a779e245a2246d0f4f90f6a9e6454fd8691196b4c69876d162a8690fa7a4e34e8234e3a2ddfa7fbdc7f97676a1e7b8ed30cf31e6f75290f3fd8243d9e4a62aab)
(br 85
(gateNext 7 17 0x4b53d4dc57a74454e33121f6323683bb479d74afe1c5963e87d3cb595b83a868c883bb63641cc322af39ea1a7899e3c4c78fc7488a0e87aba445e2574ed5aca447d457696e34d1b8ebf4445e6a8a5247dda3b63246dfb4123216b0d948d32d4c743e821f5faf721a8a861c760e76a3246cd37e84dbcdef47242b1883aed8687a366b91ba19eeff)
(br 160
(gateNext 6 13 0xef3fd11107190ff61a1e69bb4136fd8d9de1debb7f97b471da7ed4491c348ebcc87a36699e7290f388a1e43d0d699da2a30d61c7c799a63cea234d6a26e1e465fe939faf7)
(br 167
(gateNext 6 13 0x77c548fc342e63e3c59f2308b799510f94cc7d765451f4e91d3d58aad9db1112333e2a789237e9a64561b291e645652f724669c3c91986ff)
(br 174
(gateNext 6 11 0xfd3b478cc47fa3634dee67cbc3b58747107592365461b29151ac9ea96bcc47dea9491b9e8f17f93d968c7434ff5a91f76c448c911a19de3b5293bda70f)
(br 195
(gateNext 7 13 0x83c543dad643e5e436a34321e76c8c5d8f98a91b629159793d4562222abb918a4bd5452363fd0d9b2fe52246bbbfb0c4445262ac54349dc1bcc4760e869f2d31da919153fc7a9ff2949c8ac344dc6d8613f1b57d296992d2d6779af15275e74713d88a4651c76a5345b28fd8e95152ecf1f)
(br 118
(gateNext 7 16 0x20f630a946d2a445425fa4ec3236d31a71f1a7230958d88aa868a6391b69bf469bdc177514e62a96a228e8fdaac64918b73bda70f1218ea368389723a8da545da85864fbfc87a0e7ba4646d07619ff43)
(br 161
(gateNext 4 9 0x1eb115949e9ec9ea3eb510788b0cf33dcff)
(gateNext 7 16 0x484779e67bc550d2631f464fd20e9b98e789fa3ccfe8ca1a4363ec31158da4e8f8f55a937619e24564286879d6c8ab0cb5968acbcc57e0ebb56d1f9e88ad647ac9cacd96a31122a888d38e8f3939154668a3cdea8d8f63d51b1df452e76528a8ec35863ccf95152d1e7655ad1c57888a7a93b0ca4d8d515d9eeff09b4190d33cfd1fcc298aff23abd618bb11262d7cbd5a9ef2f)))))))))
(br 85
(br 127
(gateNext 5 7 0x431acbb0d6a30b976b5cad8949ce8645a9c8389f9a98a35d533d)
(br 141
(br 155
(gateNext 5 9 0x7ebb4a30a767b0c30e0f3d2e6c518ef30f388c7c475fa4760e41d8a4450745d4f43)
(br 161
(gateNext 6 14 0x165315071e283cf492e0c4963b6f27a83a9c5dc24acd444fa2e10d1733dae2128e9cd4e63bb486c7c8fc445ea2e22ed77ea232915b8bb0e27dda2eeed20f8745d5b22f2953a3ef9)
(br 143
(gateNext 6 13 0x83b5ca0c25734c4bb0d77890953a0e6315986952d30d776a12a0a22a31daf918a4ebcc41d76569e626d0ec321e83a324368345)
(gateNext 7 14 0xb9bb44359e711dab9c8476a1c9d2432945476c3c86bcc6195e1dd172a6af2d70f628c318671768ed438af4e8bbb993e172ed172af1c429c3d4707232146712e59e56cf3628bb8a9494e8f941e5228cf330e4abf0b54a843c1c83c251120f0d2fea62b695618c31a683a1c9d0e339485f2a7))))
(br 121
(gateNext 7 16 0x4866aa884daa49530c8b4362a22aa962931121b5c268e456530707f5f8f141d8ab788eafe4a3dc9b20eb7b167a2fc4dd6c92d2e53172426291794a13434dc8bb5c41cb545de22d5177b9822447f4b96b58cb57c9462ee4230d1714646db48352461a2e9523a88a64889214aa92b54945de1e2a5ac31536b52432509b7c89b54a661e242bb2b30f45e871f)
(gateNext 5 8 0xa322a88c7c3fa2e45e3e23b215391d57c1c05ec583a3e7bcdc2d55e7b))))
(br 141
(br 143
(br 97
(gateNext 6 13 0x10921abb3f44b192076635182b48a42434fda28bb84a9ca9a5307176839359c8a356d0c39afc88a522d74732486a56324a6964a67212b1179a4a434f9a0a129b176678bb3b9dac7)
(gateNext 7 12 0x3d5093e45ea52565317c9cc7ca1e83a13432521faa7768755a92992a82d321e1f2cf9a8bda39474d6b23e7062cb09a0941a287ae0c54972ed54c4b88831e4a1ce8a3abf5070eab55051194a8c2229b4c84f89f4d9debb35d6a2ed0f10f453e6822225ca4a9b5f844d045a94b11454b5b3d2516b4dc3d462833516a4ec44a0be44dc3c5db3d2ef3))
(br 155
(gateNext 7 14 0x6bbf48be0d2344448dde3e57e212ef678ef4ec54325fa3f67a3e4afdad254246bc8e2aa722b071177ed0c57886a54679723d62273539de14f15518ed3b8af8384fa9d2519eed9eb4c568bf1f2a733e2a41dda21aad9e9153b63a1467ca2a48a9e72c311677bcc5388ec1d86799de30cf98a835a9dfac5)
(br 161
(br 98
(gateNext 4 5 0x83bb55d4943e5762436f8ea72c3)
(br 97
(gateNext 6 11 0x41d3d1fa8b89b5fb3ca8a524470eb29fe848fd3fcc99ea9c2f54f252ba29d1dc38bb949219296b6f12a514fd4450915283a1273192ff5398eed)
(gateNext 7 11 0x495090ef848954fa4e8cbb5510a776be43bddb291ea848f9769af110f9678bb33dde114fd3fdae136cfa495a35c76a6abb839511facf5f8cf20eed2d4bb46476c4467c9435bfe523b5090e2228914395a64bf457bfc464cf768ed8bb0e3b652576927fbe54ea3)))
(br 131
(br 97
(gateNext 7 11 0x7cb24ad2529115539c745d0bd9ece469a3234f0e2d61203d4651d293b936bb27a8aa3a4d529c385f0764da9e2e17aa784857aed152a453c5d2a892d6948f9a39599c9218e88edad2ac50a79a8bb5e955548a931672ed)
(gateNext 6 15 0x9a88701aa6475324a5150d6af30629d533d8b88acc4f551c8bca4c3d156ad318f9a97aaf935a9a429e8edc19537f983a3877bb6521aeed4e9a634caf15eed0c6258af949daa725246a762ea3))
(br 97
(gateNext 6 9 0x3f4f915a5dbd498b251713d7a9e30d0c97e95986a2e3e6222ee128719e3e6ca3f4f92bca72e96a4485eb3e12bf)
(br 95
(gateNext 6 13 0x10d48c8a89b2ed3d849095a931a090d4564a33d1535c9d3153e1ce2e26abb88bcc7c9de3bd094444fb5cad45d9e434f549486be62a9488abe50d53a8c22e7117b2523aef4859e26c64e0c39c8d4efd)
(br 83
(br 81
(gateNext 6 11 0x2330f13d77c247cc441dbf45dbfc9ec34445f256cef86a4a3d62e2d46f235fa27aef7f91422d923e4ef43ab47e8ef94a82918d3a3a224c5297c8a97fd2454e124352a648d7459528896b3bdf315)
(gateNext 7 16 0x232c91933d136877793efd1930d10e869dc86aa5171176bc541535b7a8ef112e68c88754c4ddbc359367d0de4daa6b6f915b7c8638689b1f243d458c98a4266a265a75b24a4250f9e98a8abbc88ca424a7d34d6fadd7ea64d646bb2327b))
(br 119
(gateNext 7 12 0x57bb4a9aec5da75450d3768ed84a1f311762ee52679e684c94aa89ac26b6919a70d131849314c9315aa4b1515d8e8bb9492948e2b4909769b14b99094d8ed5ca2a568bb629254253a146bb3b4d31095da6448576b53a9253b68a3b5533d)
(gateNext 7 14 0x1ea91aec60dfa3d576a307367dbc28dda8c8bb9e8bba4dcc9e8bb51e2c67a1a5497a3b4a92f717470bd5da7467a1a5e85aafaed8bd6c5dbfc9e8a95192724a4a4889b90bcc28e2e5e9e7291fa28e124364a768f35a97715)))))))))
(br 161
(gateNext 7 13 0x11f3dc63a1a04dfe77d2c2cb9b545e2939f23d4f727af90f1a7b0e3e64fab23e53d2e22494484f5a7a4b3d33cf71eeed23e83878b2af463bdd512c2b7bb612bb1114251d918f78b93d47642486524359e27af141d093e4c53dd17978952f45d963516222e5f2f7223218f888aee4e4945b5253bd773d2d6f714f5dc7c8310d5d9de418f75b31e1ef3)
(br 165
(br 131
(gateNext 6 14 0x32445d4f353e48aaec4c62b2f13db5a631122e9ecb422d4e26f178ac749ad6c2229b989ae456c68ed1ca7a2f1f26aa3aa297b0e1aab521a9945c4ea2e2a4550f62bcced)
(br 155
(gateNext 4 10 0x4354f173d5113dc7ec7cb73ccff)
(gateNext 7 19 0x1e6698fd4248bae67a988d71369d2261a4250d1af17b69ef4f1ae5bcbf79dcc22e9ba79ae2fcd78a92384c9435e2f5b1460fd86a2e26e134f91ab6a717630c7b538bb5f84daedae79d9c13b298685dc34fd93bbc7c8af1de2ee1a7cdcd177994e4d9ee91b172f0bb86a12ff34629f2979c3c28cb74db466299e3bcfd2dd862526b1397ea8e8ea2222efd44536a369ad71f)))
(br 121
(br 143
(br 139
(gateNext 4 6 0x30c4854658da64b9869b)
(br 97
(gateNext 5 9 0x1ee5055d2832586a535b2a277a2a1fe6a2ed2f6b1cd37)
(gateNext 7 14 0x88a7c88a1e9b21ea30d6d3223231a620f6b3bd765751128f21455360e29b21ebb4551149e3a4770e91a645b96349d7641c49d771143c7cca523a788a9ac5da6cbfc389b5ac35c4546435294d6bab50a7d6c88a52a3a6e1a5466a5964243d7b2512a9a949909de4b13586a42779259390d4b4bf3d486a8d214d9ae28c51c3c87c46b62ed0f91898aec43a1f5b48d27d590f264c521e9d4de3b41)))
(br 155
(gateNext 2 3 0xadc1d23)
(br 167
(gateNext 7 16 0x4dc3c77ab68885dc1e6b152b7512622d717495364c5de45e6b3d13ad7146435178791509977c3d174e90f5b9176b9e26391717687a6cd7b1ca43bd17272d677b3cb1bdc3dd36bf312a897a629159a9355f9eb23)
(gateNext 7 20 0x4349aa8a56e5a2c72184c1c5a96110d9aa222fb21a2dac30a238783a4b1533c3be8e4951642576a0c8c4d62a33e46add44475150ef2d31d1733513aa19090d968d54352d8adae0e67a4a91abb3d23a485235da1e2c30d495878a85ec267a4350748d5d1df2561d414ecbc8790d5fa226ba0f2913583b0eaea4a91b14f72d62ed1577c9cad86ab5c57afc4c65292a24c70af4da4a9d8a845c1d8a27def17))))
(br 155
(gateNext 4 8 0x33c7c9eebf3fcef24a5f252b716ed3)
(gateNext 7 14 0x1154350f16f091fe78a123e62a2dcffb9eac8689f7c94633cf9c5a6ca4a1ab38f759c3dee78b4d9214543592907b35eadf34f1f286d9c7aa9f095dafc5a81f29994a4a8499f9b3478329e9e92193a6a8ca4bab0ed849093fc849fe41b98849cece13d0fa7af576d71a6bd91542486a8c539366b88317cd718f25d587ac2736b75dc7c7ea1a2d58b14e22aa3c5b0d36ef))))))))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem nextBlock02 : ClosedState 218 (0x2000000000000000200000000180040000000000000000000000000, 0x800000000007f100000000000000000000000000) :=
(br 154
(br 85
(br 138
(br 99
(gateNext 5 8 0x19e57d3c8194fa4ab665cac48a067cc65131db1f)
(br 144
(gateNext 5 10 0x16114e81c647f0d7839f2afa071332c65aa6fb47c39a9e53996bf)
(gateNext 7 17 0x3cc88becb4ad441e22619961e58a48847c44b0c7d6a1f7110e28f2457ea929e8fa2657c6bd3d4588be416a71549f34b2563ed07b0a132d2be4b63e9e83ea347ccb55285b048591f6097183a13190fb5da1649996244d720ecf1fcf31da9354a84b0a96a78acd8545959078c9075c67a54d617d835d3d4e51d4f2b62703071a5ab652e563168b46e7a57e3f17)))
(br 99
(gateNext 6 10 0x537db3c8dbe43dd9e315f257c4c899f2ad1f2788bb67a568e8c5568ad7bc7c446368f9e28b91384a84bf)
(br 124
(gateNext 7 19 0x2df07aaa8233d59af9461de8665c6c2a297257414b53b565078dc7caf97758caa47d46acbec29cb912aa35d8a3489962aa722ede72112d88b5caa95b41cfd8d9e7292c290a7ab3a3f1d15a3fd112aab2f70a6485670ee568e6720ef21aa8a8d7c1c4aaf7959890a35f5bd4f45939474766bc4c8fa0e89913a08af47df646d0790c64908ed899135694e44e5215ebb226ad3de3303)
(br 129
(gateNext 6 12 0x2fc8caec88b15213b4608af8395a798af88883aecad1dd3cb7895629da45d252a4bd29c7f9dd8229d09594b552d0c92a2283caca795352beca3890d1d4a554ad609075797757e5713)
(br 139
(gateNext 7 13 0x31f0931f210a635d5e55d5b5fabe41ccfa1c6c4a91d2044a9871a256a20eb0762bc4aa8c52fc9578a949591b838cf47a3235e7a569075fb543b5393160e8c8f329e7a1af09898ed65dbc34e0e89c7c788ed9c907538752dec18e9ae3c4f752af4566562b307a4a3215583a06863f5ae4862644d824e57b29)
(br 144
(gateNext 7 16 0x19ef129eff46c0eeff1068b60897498a352c4c60bcc50d4f678ff52aa65a57afb2ee6b8cf2452a2ed7a79c7c7f8a795e9515ea11dd762da95679393f96d2f57e12a5f5c8778f82faec2faf44511648a548dce54e55d6f25caf47ea659d5330eff7d840aed8b07)
(br 94
(gateNext 6 13 0xbb3045dc250b0e27e90b60c947b884bde7a17cbf1e260bfcea0eaa55d8c31d4b460ca43ee371f0c13a8a0bee7a949db192ce11e7520d827d8be46d4b130a77ea16176f1949093063307)
(gateNext 7 14 0x88a16cf216a556c3dd9e52c4c7b94aff04767c1c4b94a92bf4529114b9ee7e8e669b0e3b60f1f20e3b4cf848f74ae222572d899111fe4f0777bc4c8dbed5520c95d0d0914184ad33d8e86bb3c67afccb1dac33d43ab043ee22c523648c1e3220ef533d131af194e4565ef1d1fe3e28d0b12b4ac74b0c7dfaa9))))))))
(br 82
(br 139
(gateNext 6 10 0xfd3bd0b57c77d0c2bda6d51a661909a4a3262bc484884c6d869da270715b55636899aa46cf185a3e8aa8c83a2703)
(br 94
(gateNext 7 16 0x494fd0ffc2a7a85aaa2855192c6c2a31b92c8c545258dc7c8ec4d0715392c0c408a1545fe2ec5b42c5da1e37092162eca77dace89a3e5bd532a484afcc983a87212121f68920ebb1df0b8d8f7a2c648da3a474953f4eaa88bb8f96590a32f1)
(br 157
(gateNext 7 13 0x3f477a16b0d4c77b546ad448c91957dde57d517ca471b0f9898fd8396a8cd145da1292bfc8d9fa60a84a99e68f8ef8d8ff91a3254df7211ae42d462fd92a38f6494ef465075d92179a8b03051778815faa22fd8af1)
(br 129
(gateNext 6 13 0x7dd4c9307f6a92b7f96f8a92b7b8a385a1c57a425dbcc212bf3bd7622dae7bbc45d91ea724ac31f62ed2b2230b7f9074ad19789e67512788a324462b45)
(br 120
(gateNext 6 10 0x4951d4641c577091770b14e1770745869a252b2112a33d1279cac5dabe8590ebf2164860e79b144957751)
(br 84
(gateNext 6 12 0x45b150b1aea332cc30cba98cba29fe6b9d4a29aaf31824784aabdf66b8cb61cac30ce64090e3051e519fe33dae7707565ad4859967988fa288f1de363ee56bf)
(br 124
(gateNext 6 12 0x11311e83a32afa1cf31154650e2571579d144a9591febb2bd57176a3256d35155f439e71b2364091b439e743)
(gateNext 7 16 0x67becc12372535ccb286bb30c8dc1c8ea4aff161afbf4455fa123150bf8aa05f654d4f41e46aa87ea44abc2d07ac87930682514d5b486a9fb1544e4e54cc4a36fb2e2fd3fe92928afbed4517148abe60c56323fc8d9fe454c13ad7c8742c8db3cf384bbc8d9fa42e868aa3e8c8ef89895888cf3fe1230c7f9aa6ba2c679a69510ea383857d4ca9c6d432fdf646cef41de721))))))))
(br 94
(br 131
(gateNext 6 12 0x3c457caca13cd0b2166192330cf3a4a8c8d90b519af21147031e6518c99092efb212a28af3bd2d8d87fc6d2d2bc53de4d590a56285218f89cc6e324651b0facf28cff2be52bb)
(br 145
(gateNext 6 11 0x17e2ee9ef523aa7a92849e629e895dbec78a433d212858cb2ec38b0d4e59d4f51c948bc7c7da127b9868ba066b9034257719)
(br 93
(gateNext 6 12 0xef33d2f19e57a5277a3628e4f0b182859258e8899ea56ff15baf95f7fc7c4b8c7a1a9e789023bd46678893d47ab3d4246cff9ec2478ad225df62b71b28c8da8613190894a94703)
(gateNext 7 16 0xf70ea14e7561947519931b1096593d46c67c952b61c7465c84af9ff1f1af1919e3de3a6b861caca32fc94a25fb1728e4250629e3a958cf4254614ef765c4c789253bd9ef30d753c0c4659240d0941996a3909143612bc8f92f4119f218e946285e6fb14e1de65d8d4633cef798a7818cf7d8b1a8d7f0b))))
(br 97
(br 139
(gateNext 6 13 0x29cc520e7a9559e8ee53a5eaf95f33e871b292898bf7aabe8c91ba19133d65729107ad8f589a3f6f25679b2c3de3ec7)
(br 148
(gateNext 6 14 0x909df07121839078aa9c77afd1120f4349477a2a88c64ad95a7ca72a3c4c7aa9e88921a197f4b1137cb2c8d9154655a46d155a9e2ac9075f91b41d772b1de8394757e5703)
(br 184
(gateNext 6 12 0x12112a78c1c95c6484c4d113dc43835a9de3032568994e658755f9e6a920e95888c560745182448d222a224860e0f2a91deb512aa73abfc779e644e067ba46c7)
(br 127
(gateNext 5 6 0x2448308344d6c53b04bb23e9591fa18a93e54e236f92ab215862675)
(br 99
(gateNext 4 5 0x33d032be79c548ac7d13)
(br 129
(gateNext 4 6 0xa5bbc83d142ee0f8b29ea29e32b28b13)
(gateNext 7 16 0x11f42447a3f152a68d977072c7111235542dd4e3623d1b4595b8ea9646d76888abc6c46eb3073d656cf095be4505f26d2848b2562fd96fd426363d6c2183612a68dbf5094862b5f1f242636f31524251e23df241d1b2376150c8dc4d9e41de63ce8254e2244ca1a271b1df53afdbc3d6268a88abe6323e62229dee455e64e4f94b45862af38388a8ecc6c4cfd95d145094ef1)))))))
(br 84
(br 99
(gateNext 6 12 0x51996454cfa4921aabec67d0c28df71f0936591b8fc64519e6bf11579cac6792620e77131f620e5703)
(br 127
(gateNext 4 7 0x1031f611e9343a7631abc29d46bf)
(br 162
(gateNext 6 15 0x24c4648b6791341da651c6c6995e6ac5469c9c67bf47d9470b2570322a15ecf3e4f240e5aa0bccb52be4b5e66a87ecb116bf)
(br 95
(gateNext 5 8 0x20ca322c7994632e171b11b4591b3d8be22d4e85972cf)
(br 101
(gateNext 5 10 0x24d5f3e47554c24e36c12e43e5728d8d7a9c7c469733b1f6799f2c5)
(gateNext 7 13 0xfeb90835c91e20e7623e3aaf2127b85cc4df2354f622c7b83b4c4592641c2c5c849d54d751c7dcad5f0311522a67b555e5a98212e49b3cc540c755cbcc6986abce0ea1a468f85cb4e26538833ce076f15e44c1bd5aaf498a73d45b15e7b24d112269595ef9698f53ed1f7990785c6c49a3e35446a3c9dc7da644d0712efd14f0b3cd9ea3))))))
(br 99
(gateNext 7 16 0xcf5da84f72bc5c95ef345c2ed43091971340c678ef33d1f5d8c95ca8c84afc799f65d864bee327f850a22cf84a06ad0a32b4af88867a8e262b6322b606f92125199e8b87dab6328fc8c46df68fa525d51b2bd03426e22446a99f7915f03b08b8bee267c85dd3ca49f65da072b28d1f888af53e4315)
(br 129
(gateNext 7 14 0x2fcfb4acad2528caecf3314d7142518bf15ea72859256b045687db254679a161acfb5d8a36bc8c94843afd299295a9e91e35e2e4a6562b3298c96189a4c88893578bb5391394876abd46f91922c28f296a4ca5535788f4a4a48d7b0a8d5329d7e35c6aaa658652af1e5091dac15089332494a8ca13bca75d9614468b15)
(br 139
(gateNext 7 15 0x24cf722abf27a959aa88a327b8a73560e3bde2292ef41d728fb4c35d69499a62bede67c2c77877c6d0b2fe7a35c60b3cef2fc4b636af4ec85a1cb9839298ca3e2bc5f99f1ba1a8c51907948d35c91f130a3ada2a91850afdaa23572146c148e52cb)
(br 149
(gateNext 7 15 0x33c3ec4aa4d9ead12646e22838f920e889fa7d699ee22af341cef858f39283199ed3898fd3dc478a1a2c55f6af0c643849a559e3bd9224c18a04691ccaf99e7fa16ef508693e446df2cf568b91847db3c7d3a877c5507126f19490725daabb0f33255e12e935d92923cd38a9426aad4779153e51a6a8bb3bd42cb1fa8588dbee2a838935a996bf)
(br 124
(br 90
(gateNext 5 7 0xcb2a3070c9a8a83131771f454569e6699075d9966352311)
(gateNext 7 13 0xcf0c98d996c13fc8d99eb9236afaec41de641e361ee2624c4865ecf12b5f7d883c4446c545dc650eaf20e57a223062a172af1031f27260a36be46c60a9cd71078da3d9e514b979a8c34d13518f3243133ed5e1a6a75c915146cf3fd76658af34cbb62cec8a8a33f5234648f44d8244c91a8a823eca8c6c8b54e227fab44991b44d5e41c772ec44982af2e546226cf568932463329))
(br 144
(gateNext 7 14 0x2444a8ef6154350b3c64c8c94c544a943071da1dea76488b4990b41e5233cc9408bb7f8cf22c659fcff46b047da363eccb918d58390b42451b04ff1f723212934550777afc44d9e25e7a28e463cca3838bb24c49a8d2ab9182468bb5cb148d9de93a227a9fe33e2646df622cef798813545d9e6ef19e9583846b54fb8aabc6a88d22e0e22cef2373d918cb49883b562ab5)
(gateNext 7 20 0x19f1b0978e909678cf64aeca7b4c8499f3d19f250cf2b7573fe3646d767da8caba12cb172f319e8dc2d2d216c9ca42c27dbf52d8dc7c84992608c956a3e69c647fa17131465691b85862bed0215ad5122b50b548d1509b88fb3cccb2eccf161205f68cafd0950881425821af1994c5432e2a8d9fe28ccf5f8a7648bf799a72315e3252914f15314cf6988aa844ee36c95d8c12bc2597e89b3d4707))))))))))))
(br 139
(br 142
(br 158
(gateNext 5 8 0x212ef216c5b2c799ef5b3e462e164e58a50612b92362f7555c91b658f953aac84a4337)
(gateNext 7 15 0x3e47ecac3f6322be36798ef8495b87d05391866587cc6e568ccdcb3aaa1fb2ba0a722d7093f485d04b5d2d399bab446cf39ba324dd864dd1565afc4deb31f09e5d477adf0b44e828faae9ccc45f9e66390f17295a5c7ca9d9646d0b2167724e913e513196c71fa7ca26ad5191b3c48d9970f19689ce487bcc5fc245fabc84c7d56304cf26ef931c9bc251f3ccc544d874322685a36555dead85fb55973b))
(br 138
(br 157
(gateNext 4 7 0x28c6baacb3cc4d347c6ba3ecb2635b)
(br 156
(gateNext 5 8 0x15513d77a3f5920e9ba3f631ab090c19e90f95a42cb107b8a1e3b59731)
(br 155
(gateNext 5 10 0x4a42bdea46d7eafb5c88ae2ad1ea85b247a90b649535555b312d32b0a3a496b69a4661ab763)
(gateNext 7 17 0x799a63bcd31dea324d5a819860ed56297075fd24778efa99558d96d559276acf446e227c8c334c9da4a4241d566a90794877d24d6a705fbbd27a48afc448db0491a867a3e4799933d61d6cb7888aa67acb27a5655f5a52d88896d652252cf5508bbd4d27608d3b1caca5a56565495598f1f192889aa446b63cd9623669c1cb79a7114a50f40e9331))))
(br 97
(gateNext 6 13 0x1145d236c93ccbd2343e6aa752527a91993a3e4a6c615b29a1a12fd1e64991162907426c72d20eb8aaa539de3ce6e326873d27acb29665865d667a89ce4465294452d6292d67a3f2b)
(br 129
(gateNext 6 11 0x116d75186ba2d5a55cb494a3255929a4bf50f1297ed0c83a6ef317e26e6b6b86be2c88b5483aad3756a1e42e873d)
(br 133
(gateNext 6 13 0x29c57a4c3f60ea19559b8ee87a8cf314e6b99e20ed75790f2b4a73faacaab2c50d5650d4679996bf1aeef0b98391b45907548ab3557a958d565898c25de4666f3d)
(br 137
(gateNext 5 10 0x1071f27aa56cb29caa9ea183554896b56a76b8a72a31ea2bf55c895f2bd6a6592d7bae28fa72ab)
(br 85
(gateNext 7 14 0x3f52d1fcaf1fa445ea8f47c8ccec554ed8d9eacf1ee6791f9092d889e23152d87a13311636786297d965dcf332d1e50d4e3ce3e9719690a929c8bf3d5da3f6823f65211ecb5eb04aa887b2d2b7e9e6a519e409595395969909798fd6294a17caf76c1c1cd5e61d7e4c51195862b2c8da3d43196a71dab5879092b33135672444a55695f23687a127ba868115e8b355e62131b1ab431fc6bc657b3d)
(br 149
(gateNext 5 7 0x444f50f94f52e3e55e7eb4c77a1e7e91b7b8d58f97ecb)
(br 157
(gateNext 4 7 0x7791fc5b4c7ca1e9c8fd8fb2c7ea135b2af07)
(br 101
(gateNext 6 11 0x3e48f24c849eaf30b57694e88a4494bdc0dc4f6bbf41faf5a4a962365f1aad73bc39a767a29e86275470f1da7a98a9493d7e929a1a227bc9c9e9237e9aa909377c8f998a524de3339)
(gateNext 7 12 0x4c4a8c1caa9ea57d4e12d274319e6bcdc8d9071af3747c78c65637eb4c4592662a3ef31f277a2235cbf47cc57993741c8dabd1f69a1f2d13a8f96f79831b4c67a0ea32fc938d8d36a91ba194143c51bceb656c9747ca5a9cbf9197721283b4c46d7ef31098dd6e6f3d)))))))))))
(br 129
(br 138
(br 137
(gateNext 6 12 0x5bc8c92b6194b459655597b51ca48c90f519f645cec556535f15fa58c6cac579deed3e4afdd68f612c24a55f452774f2772f)
(br 152
(gateNext 6 13 0x7f5b6de4257e41d161ee9e2fd8b110efa3bb476b040b757a5a8aa394b2ae6f29107a998e6bcec5b92d9ba1ea298ec9)
(br 162
(gateNext 6 12 0xb71e649b1c43a8c5fa2c2057e730a1aaa4a1de739ea324469e3bd4f539479b864c45f6554444f371614aaa843caec9bd24b8beec25ac50ca656af)
(br 158
(gateNext 6 13 0x2dd75222af4b4acd4c53daa4b6b29d15388aad090862ed5653879b553aa12e2c12b291a5f61247370a7a7a6ef9)
(br 157
(gateNext 5 8 0x87ca4aaa4afb4843ee4a5c51941a42a4afc7ca52d1a12a716f519295bd1635576d7)
(gateNext 7 18 0x85a237164497b069e419f7592227999220f472ecc9a98c96394f6a8ef5687dd1ec27cd242ae0e444fb28ec147911568fb629495fcb4b094957e9e85a8f2b2a685c645596d1532d88a4685a3292aaa25a8f7c9556496d44488cb4ef4650b4961337171aa947a4c8420eefa4a16496965554b10249246562930714b46cad828cca488a8e51e525251e51d294e9254ae963e5234a66ed7))))))
(br 158
(gateNext 7 16 0x28321282aaab297b0507444ad25a5f9fa929673ed77231215d8bb3cd829195b2710b778a548d762477156c64838a7a3297a9d764655aa4be43564246521609fa4edf23e65a84a224ee0e13aa3918f910d07a1b5c2ee46274af528ed609fa305073e6330f0c1859378892d83cac8cade29cb95d9e65055a485ae959234b52b888b97b9419392d51478b061f31)
(br 162
(br 152
(gateNext 5 8 0xc52876558494aec4a5de3252b5f8815da2c8791176965445772d0f9a7d4485953a7a26f7)
(gateNext 7 15 0xf7464495e6446b2c5594b55e47bbb493d045f82057f1192a8ea092b51e324961f7711349cc2d0ca788a5626e8f43ca3a1ea72a74f8c9377e889c6652f929e2fd4f7d9fa9493753e3323116a8995979568996d4dc79be5554ed133c488a8677aecbd9695543c4eb14aad0e52959237e8ab3144ec3c2bd3aa329e8b322918fba7aee3307))
(br 126
(br 145
(gateNext 5 8 0x3ee9e879febb107458ffa8a16b71f73708b42d9242d5a3fd76bf)
(gateNext 7 17 0xa4bfc92ca40de433b093909872f176a7d5ca7cac9495553d4621c9c90d042fe530b24a878b7959f683a24a1a4a5669e9592193894b04f9a49214a5423e507b0993a09298585954abc22507949e476aee4ae52629f24ed415292585a0e8b07ccdc95b5d6d257497fa9e7da869d94313757b061683d445da52928bb4a6764a53b62c6492a164950b5058246529496ea4a444b061e3045dcee9e566a331))
(br 152
(gateNext 7 14 0x1093bc49e13552435d2ab5116e5f8ef2fd764458b2d2ae3cc51ad655a0c85d0cabaecfb5fb0a54e4f2524af7112b292b6297a3cd3b222ab316bb50cb8af64a2fc62a16aaaaca9a9496a1224d7ea376d3c42e9e3c529608c73165b0f)
(br 131
(gateNext 7 16 0x4ecaf43d6b3ecaccaca3a2256aac9da4688a568b0afa3aa29790fa49515c97e7788cc44d748e9e20e76bb156578b2bceb2898ab4ee52c511125347544c521ea33ee5a5fa5e91916325862232d5d94795bb4a7)
(br 145
(gateNext 5 11 0x1210835d96e618ef518ef53cd753c953724a96bec77ab4a899253d7719)
(br 106
(gateNext 5 6 0x1513dc5faeca8abc5f8a25592179ddc444bf426eeed)
(br 140
(gateNext 5 10 0x2f44aabb295a45584edde22aa97a55676545e2a50c5949377ccb541)
(br 82
(gateNext 6 11 0x2fc79b1462a57495745f98a2653b776145a5e653d7654dae8790fc295195d649795185af42edfe545114e8bb27692ac8b4c2e6ec9151928ffa1921959259b8312d45557e8343c751ff2b3e692ed)
(gateNext 7 13 0x2e3252423fd76484c99dbb427725769ee8d5643fe4a4965ebd2832b2f67ba42b2ca48497192c9c2fd2b29ea32aca8aee4b0b0c2d264a78c3c4a58a51cbb43eca44eaa62d2126eac9477da74f735ca1aed294ee5af9)))))))))))
(br 99
(br 138
(br 135
(gateNext 3 6 0x14944479a74af4c52b)
(br 137
(gateNext 5 10 0x14729e7da2c2adf29d2427dabd2d1197cced2f35509)
(br 149
(gateNext 5 7 0x57ca395f35a3ccb2fca7a3ef52225ba3629f11969114e9614455efb)
(br 155
(gateNext 5 8 0x3d55522291a3b092232d1218eaa6af222c311d7c8efa495fbb9871b)
(gateNext 7 20 0xb6b14892b45b69f472da92d7c53e928f292b0c9c274a7a44712c32127289495f6b58c3a592d4257647542ef29e45a8e53d3a51d1e4b45ba750991aae424f54452193b2cb69de3ee4eb3cc43ee8ea29239c9ea242fb9d93964a53191f23249d21281b89ea192fb5087cbecbd9f31db090998d6c77cbc7ca9265a5f1b222af84ed3e3a275099188ebbe4e978ef8d89d2be42bf0f98e92d648ef9ca431f)))))
(br 145
(gateNext 6 12 0x49ca4a5b091130f12d84c7d1d1e6ef1f67c9ef19212c31f677c6c8d85bc7d76618fb3bd4687bfc6263a4766e7792d98a3321)
(br 152
(gateNext 7 16 0xed49d214ecac8f9a3a3a51d1d7d9866487b5696357cc7cdc9bd0d570bebf8da4f112a246df62adee4763f132bea788f8d9f62a57ef33c465854b2cf218acb968f18f92d5d6b6152937b9253d5292b69232e962ecf59d92d18a5152d7c8f62648d2fb2d5632cab898f544c51a3c8fbbcf38d8f595c3cb3a8e24b6523eed34351a48a3bb6a690925524a3c848fd4e7709)
(br 132
(gateNext 6 9 0x87cb4aaa4a96a1f530bd478f55092788b3c778f11df0f4465a56dea971414a9635552e67937b4a4b1d1f6779558e8a14759f21)
(br 135
(gateNext 6 13 0x8caeca79118c9ea5d8bb51b2c8ca3c94a33131f27a95d8c9e2122f9778c5478932762676a5c2d4a9274a1658ed5187ab2d7644e4aa9a2428556cf0cb7ca922aea69d87cbd5771f1fe4b8f567a532b)
(br 137
(gateNext 6 11 0x8f25c3e4d633e368fb0c23a997cb2c2bcad7c89d4ba2c28af94e99e9d996225f6788cf8fa8c909fe3dcf91fca3678c51ff1b4b919959e2ab)
(gateNext 7 14 0x3dbec7cc84f124c7da8cab2fd253dca18f93beb71b2923e4cf909ee3ec17e9ef9658fb0fb8da4e78b3ccb9591b49d1e5f965474f149cf75148e9eaa7a5a4b55a93be66e4acfb92c448e8f9a091d33d4253d2e909219d8ab3e47cc6cbf4ad27889e3192827f87aaec5dab44758aab7c878a371123d9e1ea7fbe49dd6d46445871f)))))))
(br 149
(br 133
(br 103
(gateNext 5 9 0x1e6a7a5c909de93aec69c3c584ef173775dd5d371e641a0e9b88e89abc88a0e2568620eaeab)
(br 135
(gateNext 5 9 0x4547aa8b310b2a5263412628ca5292af4b4a2aef12a928bb779dac1172658a1aacb2a9)
(br 95
(gateNext 5 10 0x12506e126f357a6e3c4fe45bbc41cfebd3dc46556888cb8a93745a4e455f6a9)
(gateNext 7 12 0xb924c32d2eb721c14d2aab22c30526838b4d3d3741c83d1d56ff05ac552e9b84cd848b4dd6e83a8eef0973b916165f65c90e12b7720ec12e5fe4544a62a45529ab84ea668f61214bd77aec5b996d31724a84aadc419e777528bd4644aca48ea4b2160a0e495de1594a69eb596b9b8d5a9a8eef10228af3126998ea8e5292988a548e9ae354be4c93d88aa62aaf))))
(br 148
(br 135
(gateNext 6 11 0x23634d1b41df2ab20e779f2a5aec5d926126ab7cad47c8fd698a9bbd76af2b2bd0d32c9f25e9deb7126ac98f7c8bd5aa223f56ecb)
(gateNext 7 16 0x23c7f1f31b0c1a7a622b49d7cbbc7ebc457d57899768dc84f34449bc1c46d7625cd35687f1170755b3c32ca2c1ddebf1e68394f7e87ec86c61274f7c915a28f346e3a3e63220493242f53549bc1e26af29e678a2c4df27997ef71ee1f35f51e361f45696e9320ec5445864751141d763bd7e236c3a1bfc769136591b6199e41d76bd))
(br 163
(gateNext 7 18 0x4dc93d149ba8a6abd44de22f3226186f9678e60f38a8d38999ef91f2a95797f1b3c4a0a4a98bdc9b9963ce8a3cd6e30e26ef0cb7caf42fe3634ccb8a91555bf4585de7aaec678834b8e654c7cc6cbd5d84bb3c3992ea92f4399fd56fb0fe4b454c551b3f55e5f9215e876c55de1df15a2c1c1ed071113fb158641cbf49d7624dae3e47c9de5eaed5e2be26475071078d9fa7baa490a3a5daf556ff)
(br 127
(br 97
(gateNext 5 11 0x7cad7213c51b47c8faee6091db4a6f410ee8fd4d071f2838c58d9e31105dda45db063b27)
(gateNext 7 15 0x45c4441c9c83afcadaee57df22ee9909729d7ed620cf646d0e1329314b115b96b46d7a83aecb5a3a7e88f8d9112ef1b528f96093918b1114f7cc755b4b835d2f1b549417ba0e3ed7aab2224452d5dc3c938472fc9cbbd075d85dc6d075583be825ea96bb1f6ab4dc49d0a8b8e9eeaf14146ebe3e57762a0e8784bc769f13))
(br 135
(gateNext 7 16 0x12a44572929dcaf8ed3f682888868f41c08147a226bbe4479ae23d8341558f90ab47d055e0b2f95b9ded32b6156f91fa3f0ab24d2d7cadea6a18a9a22f9494fd5c91f2335356cd7445431f277d7e36445aa3e60ebb0fda08769fb415daf45dbc47a9fa3e6329c8a2be56a46e7a23ef9968a93e622cb2b62d7458ca5a78a9713)
(br 137
(gateNext 5 10 0x29f154c44651e67ad6f71f3115045863a3e5ea165eeaf1a6ef25b07)
(br 131
(gateNext 5 8 0x7ac84c38951428b678b2c85535797e3ec33da6af18ac354c44ef)
(br 138
(gateNext 7 11 0x8b1defb16e77aec4ad5cafb4c8fc6c5d8fb6088daed2247d56ad0e260a42cb15f798a7d7d2a9b8957d87ca4247d3b614dcd55b80ed594696af91f6952a72d6296929efb2be7dcc4a7cb4f91e7211f73d54c4496a7a7d8fb908ef56440d54cb4e8fbb1a36186ef16e57bec7dbf4abe3467d2e6e3cdaa1de0edfa7cd856b1fac146e8b1d)
(gateNext 7 12 0xf94748eb54a09df4549457e8254d56504aba28d39b8bb788971da5dbbc5063aaf3dc476bebf47e36fd16512b4310b2d8d9514f4545f3214763e2dc545f31b9b92dab82bcaaa1becc332e9e939e3110f13e59e294f9628f99b896b15524b5212554f49cf149454a953af3)))))))))
(br 124
(br 138
(br 144
(gateNext 6 14 0x123246a3d543e8cb34e2697a4e79ca47dd4cafa9e2c3557d9e6ab2bf851859ca751f4643ee6e3ed3a798a7559973d)
(br 136
(gateNext 6 8 0xb1d2496ab43c9497da6f4f29eaca2c65a6e3cdf6f52c20ed27a78fb64d1454a5a18592246b732d1a1ad8b3d)
(br 176
(gateNext 7 11 0x51d1d0ea309134a8fba9d54aaa8b192265d5164a855a2f1a44eaa5563222cef9e95554a3497a52a98935d851ce4a92cea49e7224dc7798a5791ba9bec952f677c4eaa44d49293372275525e91cf6d216e7b14a6b46c57bec5baac52956c52923ea2c69d4d1a81)
(br 158
(gateNext 5 8 0x8cab296a6e8e852a2c62a34a9556e214aa732f42c1)
(gateNext 7 13 0xa3aab191de3bd67a28f528b194e91d55a6e3634f94b04276529b937515828cdc46093b8c8fb1f694b069e4654f899233d51d9ba2c43e3293843d4e46d97193d5224086f4e51b57d4b7d9819b8bad263f531f647cfb4091944e521761db0418d76910c677a8e3653cfb25313459191834944c64a8d3a0ec8da2c47d235355860c4cabc8cb8bec60c6cc0cb66ead1594e43ea744a5162ee364edc52289)))))
(br 158
(gateNext 7 18 0x2ecfb9097187c74aac1c90c7d3b4bcb88ef3fe4261c8c515a187a432d15390d444eeeb410a7608bb558a73bcfba98c59b95148e8b1914ea98f32ed7221f23a2921b0cc46b8d71755da9c62d24b92a457d2e1e6194f3fd23908c97dc448f94524cb7a8b8928b434e45cc461e4465e2adf6cb17230cab2473b22d4e43d1d4655365967a18b298a5c63b113f66ef7)
(br 150
(br 123
(gateNext 4 6 0x43d192371f28b3723ead2cf43)
(br 86
(gateNext 5 8 0x33cbb4454919f37177432ac3bd763bdae5585aaed6f0f)
(gateNext 7 18 0x28e1debb6083bd76555574f9097b8dc1c5d9ae0df078dd246ba0e76cc477c7420ebb2ced7879fe6192f90d0c90a53370bb8dbec6b9de34d6a54907619f62750f5bc8c2ae1e2870f5d88f41d6a8ec7c28d7694b2c94a3623d565ed962aa95839537d839c1c83a3ccb3ed31a2c6451495838958c907c88fb9888da5521a19072566e2559641c83aed6b11)))
(br 162
(br 140
(gateNext 7 13 0x1970f29f5123a87b143790f8daec3794e49d0f43a4c8d8e65d91b5192746ec2cf1fa43d8a28f1b67ddcafa8e63e1e2a64f8d0cb87aacb7926919461755e558a73156f2917b8d90fa78e61931b9b9b177a469d16e8791b57865c3caf0eabd55a86f7)
(gateNext 7 14 0x1434e4a1c44b3d454122644cef8da923de5e4464e2ab1d22727bdd8489a1eaa92f5ad3d072227dc8c2d48b54e3644e4ef520e2d54f4890260a83291764a547aa894c3c89d9cb0bdd6a44d1b3dcfda0911a98f746d9331))
(br 170
(gateNext 7 18 0x33d432f65edfa57e871b3cc89d1c67a375323630cbb2271b90bfc7aa63514ec46e432f1063f6374120f4923689ce4bd8a1c4e3a69883bb51d51c7fd0e3679ca42371d98a724755a306861831da79eb0f26e46cbb838c37fa92a08d346e724c61e5be53231167796fa0a8e68cefb8832d7d47bd947a98a3bd6ba2f7132366194649bf454e370f47a3a5d551948bb9091b1cd1311cfb41c76d3d5719)
(br 140
(gateNext 6 10 0x50447d8a3bddb5d153a89614c6ba8ea3c8ea74989da4768656676908fd43e82ab18a8ecdc37a3a4291d43d8b292a6a39534455643d1e939414ea6ef5)
(br 148
(gateNext 6 10 0x20e6f475132ba8511d8995d9b975696625860ec521e44d316963b6521e48c87cc5377ead47eaca83d0c44e42f5)
(br 152
(gateNext 6 9 0xc5282bb16aad2364decb0723b1149c8e8c98da8293c4c26f138e91d7ea9ef723a4744770aef56e3647446e3a77558c70f)
(gateNext 7 13 0x12343c8d91f46e8249c4e8d776d06bb112264e488aec32a4465bccd77a9377e859e22f53f432627612c30720f3922276913aed3ecb210c529eb0ce626ac94f21f598f862ce4caacb4f9b862c84914491f0c16294b3956852a3446a429d21f630776294a56c6c7fa1e79a19755a4b0b15653a96943d2b1d)))))))))
(br 144
(br 142
(br 152
(gateNext 5 10 0x29f6350cc13cd1b29e556368abf4a5a9e25686fb15585cf45c5de46dfa799f65ea5abf)
(br 158
(gateNext 7 14 0x3fcfb0b77d90b55946aba3669a9c25d322c2ff33d2352884da4a7c8d434e8fb8abbc778ff3554e3fd37274ab5f8ff50aa4888ef8589d1ddfe4de36c5216919377994f9d956afb2c7fa4642eee48daabd1aa679399198a60a22b9)
(br 94
(gateNext 5 7 0x3fc89b3cd52176928ebf1557ec8c9c891bfeaaa5)
(gateNext 7 17 0x34ced2bcc133c53ed2585556094f77bfc7f99e32e46584ff6087789a2b370afc5477b0ad20b762d84954bc5b9975d22a67ce44cabcb0a72aba79833cd2f26eb0d7489acf39a584c99e595574f18b4b182b71df239696f44e7655585a0bec3beba1965ba9653d84f35052f46eaa3fc8b48d1559e6ebf057bf4a7bed9e46d1342d820af7db3d092aac2b0485bcd5242ddf43))))
(br 148
(gateNext 7 16 0x53c649230955796f2d3f57616ebb4e845cb45dbd58a5952d1fe555162b9e69555c1c839fa2a307969da444a7a22a4d94edb68efa198a3d6aa89b3cb2c2c89d747ea0e858f5898a7c1dde2ac9ba0f6320ed31ea89a4c9baaaaf4a91342cf34ec5496907aa907117558a85e65b0720f15236bf3cd0bb2b043f60e41d8655996ae91360a16bd)
(br 94
(br 106
(gateNext 5 9 0xf484a0e33e176527771217253129dae33150441e7b23)
(br 146
(gateNext 6 9 0x5bd1b227474dc7e8bb7f97185971b4b045bd9e35eca5de7a42d7e2df0b50ed2a516585a3e89cc52f)
(br 150
(gateNext 4 6 0x6bbfc89d54c94647fa8f07)
(br 90
(gateNext 5 6 0x13d1eb6914e858a7b8c1c85cc48d9fe1ff1baa8fb8590b46e7b23)
(gateNext 7 17 0x11322683d9485a83551fa3f4f555b5c50460a3747aa9ae186a728c89d051f7a9da751da29cd71af312cb4fb79653ea3e051b2bf60e504eda1aec268ea41dea595db392caf317641df69ba3e0eb55b8977a0885a55da79b241f617f077fc2cf3b28839d56e1d541648c1af8f576883d954a3fc89ca96d678b4d967642d079891b1fe85a9f653d4ed4648da1646d7ea5506473d)))))
(br 160
(gateNext 6 10 0x13d3f45dbed131da2a67a779974f54b6922630b3d5293d3f6ca4a9eac15543be7a445ea2373d3d57e4f63323143848f37da3e306272d)
(br 136
(gateNext 7 13 0x53c3eebaed0fb928f33ecc542d2a54b3cae951576d244cfb76a5c4e8c2d96a30715150c55b14b2a760e2bd9ea98b1c1c5dd3d4b325534586ab3c48b151354cb4b29e61cd9ea9abe176a1528a16490754cf45da9664a4e798d73cd521f679d252b1514f5d96e6493d538c95f8f317ef51e7151973d548a7cb4a7c552b23)
(br 145
(gateNext 6 10 0x4e4f52636526f155245dcf441da6618bb1619e83ecf6caa72168dafd164552ac92368490720eef4ee7a42cf5aaa2ad50d58384cc1d7641d7e659f72d)
(br 157
(gateNext 6 10 0x11b42444a62d71f677d8c6790b3fd4a98a37471de8cce48599e3d626779fed51de8c94f465f6799fe3bcb2bec9ed8ed21f72589b243b53a192fba99ab15)
(gateNext 7 15 0x55c35ddf4f1df4b3c4954e42ae96ed2ce768f1354bf4e51b4594f4ab2476d4476a4a53e0e93aae29eed57d4c77896c1cbf46de658cb39df612bb8b25b093f55315ef52133746dda3ccef3f5934727aa7a0e648b8a95071f6c1a98b8bb4b8aec76d945da375f2ae8eff0bb83896c251b7694f3f4ed465253556964a2b2f))))))))
(br 94
(br 142
(gateNext 7 15 0x4bb2c44aec7da9c31bfd1317665a8c51ca45d9131f212648f1528fba3b3c798f132ccf4e4894de16978a1505f6283093c64e3ed0b7fda47e9f646ccf4b54679c8c8590b8d8f23c4fd5da5b310bb7fa3e65a26c3)
(br 148
(gateNext 6 12 0x3bd0f10b64a8e53e1e48dfe324832370f2d60e42d07182ef9ca8c3c6327a8cf8590f31a42bbe0e43cb72d5079890f919fe4664ebb10f8990f8d85bc2c85c1cf7a9aac83aa69c9eec3)
(br 150
(gateNext 5 11 0x3dc798f391953182a0c7cb2c953148d7649454d2abba3c248da2654646f11da32cfb28ddf19)
(br 152
(gateNext 7 17 0x3c5095257543cef2a71f2132744c918ed6ba1e649235d9e63be171b246554c69d5fb711da46c2adfb53544f1aac647e91942d71a9a922261eb29e689d7445946aea92d51fa55449e16f5466a6a4d14a096f355458c90714583c648cc26a73d0d7849923bde642d764263e54e4e89a1f25)
(br 140
(gateNext 7 13 0x56585584f542c87d047ea8e879e23d6175d1ea8d91b7da1642d5491b547da1e43dee355e24e6133d0de46d09a88fd3ed82c4c943ee8287a3e838fd918c128d934515e49452cf5965053d18325518f113ac12b7415d885de49d4e4c9282bb2473da28832ed86ef)
(gateNext 7 17 0x41d5b9e93d1da755491a9b949a190f85ae26a9497ec24878a151cf743c87cbd9e212a13dca4c6d4a424a4a7b1b3dc84cbd5d2e284c2d832513b186ef92a0f131e63eddea993d618ff54d764943fd774924b5333e1e3ee264261727065ce44f612bb9d9e632c92aee5e3be831f2168495917751216bf212b72a349216ef928ef42e7b23))))))
(br 148
(gateNext 7 12 0x141514ba95f152828c99651c6c5c62a8dc8c4569e306322e43cade625755a89864aecf33c51313acb1e6ada4c3c569825797221cc96186b34cab99f1b2365667256a2d463c561262851493da757629f0f9d9451475913ab751de70720e46d468e92693bfc5f8ad2fd263053135a4ab2b155d840c555e304a1658bb0bb8aa74b91e6c1176ad10f0f19e8b0818a907a9af6aeabd470b)
(br 160
(gateNext 7 18 0x294ed13baa8ff5d89927aa535cf327b3117676b0637090caa24f32c6cba19099ea6e42537b48fd988fd43c8dcc56949d8b1d0fb3f487b14f38ea932314a7695b8ec7c449fa91ad260ce448c5be37312633b424fb237438ec2c849098791da1a932d23643e3a609099693185c4c3a86d2a54a5552abaa4655457bb51f2c71d4788dbee8a9b9ab19)
(br 164
(gateNext 6 12 0x1071fa84cbc33e4b47227313162fd070ca83d85db1504dec62fe8e3b64e2469efb8a9e27fa0f230ed84909989ab3b)
(br 152
(gateNext 7 15 0x16ed529e60d4d3746c92c3cf126f090ed7e90f858ed3f5458cc8c858f135487ae69e3c51b9eaae1e51b4dd2d3ce871d23679a268fd7c47a6e2ddf65d915a29e25c61628d723b4425db7157d6a3254e548fb4b50b6a8fd43d0b8ed1c3254e5b9e629e1634ccb5a8cb628d3678fb5f91b29c46dfa84d8c53d4d773b)
(br 140
(gateNext 7 13 0x85b56e22ed614b48ed152af122a7d8bb768fd2a63a4545bbb45b9871d4a8a72dd928991d878a53b4c943e16910932b2af3552a1a755c2876d56762fcc3548d59c8a5324a9a2a843c5fa3eed24beb75d2169e9522a53a9195d25487c2d92c1)
(br 150
(gateNext 5 12 0x41c8e88abec8aadc84c4cff48d5340d84b0b0ac13243560ef1)
(br 158
(gateNext 6 11 0x5c4615db0910fb8a1325574f13542661248d029c891bc440ad2ffb89715495b2d279dc61f1d07dc748d9395863a5561687a0e7edc5025c58315)
(br 162
(gateNext 7 14 0x137b08b0a96d242d5967913b88ff42d0f91c747991d9c8afd549bc8d472d6afa8eb8bf42be6f0b23a85c4ec31514b2505bbec7db5448bb62a979fe5844563a7f993713b4c19c913788c2c564643d0b92d3c048c75f67ed852f8a95942de65848b918cb9389bc7636bf05dbb4c892f3b6aa6aab7594e62b07)
(br 146
(gateNext 6 9 0x45464b04296b2142bb678c1294ef852e2217718a9096790f42d0960d3c848ed8aaba9c8c960d5426f5984a1654e2a42636bf2168d9859c9e323)
(gateNext 7 14 0x42c4548aa46c2fb2e34310b528ad132b38fb488c350d862aad88ac2d7e425ff3728e59e6e9dc8c67a9e2ec78a375ba18cfa391b91a2a87a3f5908ac26c24560ea796508da7c5450b3c5c62b3748c7dda49d9153f50fb8952c530af18e9074759210b67c76ba43cf10b77d95f15555ab39))))))))))))))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem nextBlock03 : ClosedState 218 (0x2000000000000000000000000180040000000200000000000000000, 0x820000000007f100000000000000000000000000) :=
(br 133
(br 75
(gateNext 7 13 0x1271a679b5c91853699e70729e771e691a6c93aae435ae831fea70af4d9ae7994f55d5617da624cd30a6ab4fc4c1cec61219ed5d078d8b79195741879d2e2648612ef0fb799266998aad879abe261e6af569134f89b5a889b14b5558af34c29a4d4f17)
(br 127
(br 131
(gateNext 4 7 0x48c832ac76a9ea32ff2b15f53256fb)
(br 68
(gateNext 6 12 0x20c5f93b959234191b35c0c5dbed5b44c930a2a326a9e8a728d831829f294bd8e8a72ec9f3682cadc4256ea556d06752ee27abf2ed1391ab6243277d8a5519254f8a0a955e99)
(gateNext 7 14 0x2d3372a4aecad5b29e8d94b518ed29ab7230952fd82adb5c4aca52be061ad1b51926adbbcb18bf93a962ee72fb1ae770a67b9f648cfead95e56e36a71ee2bd57608a7919af1316e328bb338a62de4e518b712751afca9a9d5b55caba8646831329587b08381a643aa94a727ca391a764a44f976750fd8256d234392b56d56ad)))
(br 119
(gateNext 7 17 0x12b41d1704c455767d9e26d276911578dad48dd2c8d91b4ef02243573e8c5a796e4a6569bbcc17eae8da6e29f215295746c90a9512989e2932764553babade9ba0c4d8f3a59e3130f390d9d232422bd459b9254ade615f2b48cf61ecf3b58b71215fd3cce2de962be3617d3babc0c9da9e1e737a5ace5d9173fa425deae1fd3b092de137578d812e968dafc87919035b957898bf11281abe6ea3)
(br 63
(gateNext 7 14 0x578cfab9a6b7857d5e2b0d25721137519262be2653c5c519a6898f791977670835196f7897626e8324c56a8c3562b132255e7d11548c6b9233386b519e2bf256af9b8bf8baaf0313a1dab62b495c0d6348d0635d4e4dd4b3dcab29e26205369f2de7992b579466992b788d352e2e28d2334ece2432324295abc9b956a334cfb0717e1829357946435521953e1d45f13f13568bf2dd3b27)
(br 87
(br 131
(gateNext 5 11 0x39cad4f22e9591779907575bd370e74b22ea9c6c32841a051253a8c8aa9713)
(gateNext 7 17 0x17740c4994f40d361cd4e4dd7e7dc544de365b9f6c11378d96e7d8932ec9f2b4438a9f48d92646c9bbf6062dc933ea245397e7dd6cb5b3c1f64e33d367da6e1fb5755836cde068305bbde2a55d82b7a4e52c4c4965649df653cfb126c12962653d2b0893892a7da27154d91308667cecfb41bcc538be24c7bc4e6e4dede3ce4e4357e7b1125683695c6b53881cdd062adf633d3664d4b49c7b29626a3))
(br 79
(br 85
(gateNext 5 10 0x4dcada6ea717ed70a729c5d2b17ead177072967bc4c819ee83)
(br 78
(gateNext 5 11 0x9303f69a9c2d94e892b45f9ac5fa427d28c51c1c6bc4c6097a5f8bf81a0e83)
(gateNext 7 18 0x60a04205ae67cac78c849ba2683a424d5aef329cbf0069b26e329e693067a42bf40a8c9294ebb1462fde2bd0cfad8819b9ae53c6c49d467b9ae4dd9e6993635e2653c5c6b835afe6e3cd0617d2b256d717e9b1279ba0c92d3d0253c0c81876498a556ccf6b9e224667c955b4d90334c5f9d45fbdd062b4d78991b838abb4d4f0d0fa13d5746ccf2ecf75392529d2b3dd360c569cdcd741862aee0e73)))
(br 129
(gateNext 6 12 0x1153dd2326c919738a97344ac64dc6d6b2de2367d93b04bbade5bc462d33724eb74199c49c939699da0e6ea30d64dc5c19d3728d7e2fd4e2fcee07ebf9585d9bd374f)
(br 55
(gateNext 6 9 0x34d572970716b1317f271275f8cf4dc5c5b8a35f99e5d9068991b29e733dc8344d370d0cf519265b8b72fe1aa9)
(gateNext 7 15 0x256bb1ee20d2315783c852710741a4f2b5d98a48d4e4ad5620ea7a4ebd2ad46cf2a646d274ae466b90624a41c9d0746e42bf176236a31369592baea4a53dfabb20eab6796a5b8b5c1cf72de935f8a324c20d7e7d93c3426ca76796e1472729c93a0d7e29cc526ebf8d8cf26ebf574ad146b72d4f386aa443883d5c53aacc50e66735d273dd2b3ed9e2364f2362d4ad93a4d7e28edf17)))))))))
(br 83
(br 129
(br 71
(gateNext 6 13 0x1192242b923072b5113e45eca435d7a2f4c63e9a416abd9e8c288a7c6b9ec4893eaca0e44e36ab15a53d3f17082304fa1d95a3c8a58b8b71c51275)
(br 85
(gateNext 5 13 0x20e53cad2df162317e3b2ec41e768346cfb29f130be4c5219da262462e7f2269ba36ff)
(br 127
(gateNext 5 10 0x6e5d8ec519ac5be467cca46b9fcf71ee3fa7513123b3aee2966e83)
(br 134
(gateNext 5 9 0x2e290c54a8a944be2a75246bd0b72f6468acf44d5119ea2b071579197a8392729)
(br 148
(gateNext 6 10 0x13abf0755fadc4d9766baf44ed7e8d1765711a39abc5f84eb262a91d2c4c67691915a5bbc5fa3693)
(gateNext 7 14 0x4ee365709f8b89f29449c5cd79b9e2629cc3bde217f373991b13d3b4f8fe750af2b8d7324e64fa1c789da5f90646d3ebd13e4ee2a6287b9e8af4192f4ec7b3a93d5e93d788af0ba738dd1416ebf64a9ef7276a084fade77c867a192c12af23122870b6bd9293b4bc2fe76918a8b721d0710ea51f2529d4bda2864afd462b4c91925bc549f35cfe9d))))))
(br 137
(gateNext 7 13 0xd534c27d6e6588fa79fef714652cd3908b7a28f73547bc5e7249ca447abc5e898b5ddb092a64a5ae4f8f6498a37d8971b1e27ba36c526a9d8ef2b8d328d1e1f257948ef32e3615cd52b4a52a647ca61a354a94ec5434d1b2234f478ed3dcc54f91b3dcb724dfe2970723c7abdcfeab)
(br 131
(gateNext 7 16 0x62d5b0e6435e29096f84aec48d771b090d5da655e4648dfecfac74b2aea592f33da69b123abceca98c65dbec6a9e21571730f23699fca9abc1d5a6559fe398d38e95e2bdf6971537d9a683236699062dd221d51e0af1b2bc8f8e95aa3)
(br 127
(gateNext 6 13 0x7cc6c972bc9d91b0f98dc64a92dea6732763595a5dcaddbcef8d91b7b87b4bc8c0de363e4fb76a8cbb85db2e4646eb72907bc8d7683060b2e3693236ab)
(br 81
(gateNext 6 12 0x7f1de6788765c8caf2be57d5784a2256d15869092fcf54e90d275f26588d3f42bbe47a9fb3d0af2b9ab159b8649d51f1b11b9ba46fb)
(br 65
(gateNext 3 4 0x1eefb34cab)
(br 145
(gateNext 7 15 0x47bf47c9ef152a68aa424d66f1b1fa6995c97bbc5d9ee90d24b79a67ba963fc5c5d9a63f6324559e3f57b1d1de8bbc48d8a7aee2a45469bf517474f99e8f146d363f51546d5a2fe522d5de67c344e8bb8d91b8691b8b8592ed4f909573dc699fd4f4d890aed0a2ee97111312dda6484f75d8d32ee723b4f74550d8e8f756c24908bd84a227d9ee3edf253e1a32e2e325de97)
(gateNext 7 13 0x10d10da7a6e6b8d73fc5c6595b9791e5799e0a73732c5fc5c5f8cb2fee75362ce60be438e6bf0be5f93e3163a2bb2caf49c6cad832e6e733dcd78d839bf4f72be2e32cbb1db1b84cec33e364b91e9d867c6c57c5d3b28af71528f4dc8d8ab1eaaf9bace6597e5dd8ce622f4b15e22f1b399565bd4cd549b06fb0937d8a5c35a6ef))))))))
(br 137
(br 73
(br 85
(gateNext 3 4 0x5f2bcd70ee6b9eeff)
(br 98
(gateNext 5 9 0x32d270c179c548d95e2be6efb0cb939298a9862be36f53c4939e64852e989e22bd4b1115f03)
(gateNext 7 18 0x11b1eb2916e1942bcc32915ef74a9293e8b72bcf744857569273dd022b4d781be45b9ee3dd3e27d53310b56595e6ba5c569963fcfe3a93e32dda6ba942bcd73cccb94b04ada62c71ae5698e52a741526f25e7f27d966b8d76095e15f291f26525e9ac3457b1c63a752a30c9aa0479cbc48bbc9d35d5a16ecb182af35c3293a63a563b15)))
(br 98
(br 85
(gateNext 5 8 0x5f0f6ada3c25cb6f727c206ad4785f7d8d383957959fc819ee83)
(br 82
(gateNext 5 11 0x1fd4c8d9ee79a068b9117896c3e6ded88c3798ed8bcdc9d1024ea3678c846195e7f)
(gateNext 7 16 0x23c9124e9092b81a0eb709ba3d864dd8e3e5f623cb781ab416e4516d1e2de5e908d3378c33fa6c4da34c11f2112c73bc3fc0c7d5ba743791e568c77d8f7408b7469de69a5c2055a3dd6e1f25ab1d3660917698f734cfe2de063e5969f1e64a8952b47bbcd6e10c571fd1a1eef340d5b1ac634fabc1331540865a06a61fc9f1eef32be6e32d3a30e36a9)))
(br 138
(br 78
(gateNext 6 14 0x4a91e1adde23cfa484374badc2456e31d326ba12ad29e5f19231d6e65cbc9d8ad359ee8ea7c1956e2b53e6a942469fc5156ea91aa23d82a516eab)
(br 85
(gateNext 5 8 0xaf2def726a959355089ad7d5a7f27c15a7fafc754f)
(br 99
(gateNext 6 12 0x16eaf2b457c64478be9b0ea9f18664898ab5323bd364bd2a2d4ad4b8c95093e1eef30994dcec409f55e8927630cf794a3a26cad7c89f30e6a3e4f3979fc5b94f5bc86204aea3)
(br 63
(gateNext 6 14 0x1034bd270c6605e67da4eaf16e2655e5491e56a8c2be6e5aa34579f6a52ce5b8c69f0d527d5e9b0ae478a2cbc96cdf02c3102948634792993b04328d5469374f9f4978a330edec19eecb)
(gateNext 7 14 0x3bc5aa3c358f334d034795b979deb70c9478d344a8c47837bdd6e528c35495a9b0de3dcb74785797982cb0715b8b6295961c56a52e42970f756d6e2d5a69f1462b6b744982d72a23ce4e4753ba58f31aeae13279dbc769f45135450d5cda0d4544da6106d50bb68a2256a20cb527c3e4ae798fa89518649acd713b26502474ca7993b86a2642af)))))
(br 78
(gateNext 6 12 0xcb306adadc6bab6bd103608adade462de0e2dc8d7c890add2e206b74dca42b522f71ae658d7848cb3050316ef994835addee4d9fc3e56e1f2b77bb1c544feab)
(br 123
(br 75
(gateNext 5 7 0x16c7f91e7515e5b9ac4ad6a711922d8ca2b86d40a7289)
(gateNext 7 17 0x2bcc32b4ff06b1d26b3916e63cec41d4c8e9922be72fb0ab4c9964093554871448af418a9488a99c9923253e1d49a9fd5a2444d58e5b1c48123c1c66b394dbe42699632cb65a857da4b52851228b1d7689f2dcab4889b32cb7324a95dcea23c2896d37256ff3fa949ba2e515574dcc94e45596f5319655dbd1e32cde26f5d1a65ba3c2da6d3f3104ddbd8e54d6e6185f2f5ff23))
(gateNext 7 15 0x157122909ae69dbc35e361471b579377d9ac3fd8643057b78ff1ae36699ea57d2c4d8ff0cb8dd7c69cdcd62186b7d95f56e962bedf451ea358f53ed5e4f9af270866ba6e55c1c2b95e959565b8579ad361ad3f0302ccacd75b8b765a3a5091d519034d8a1558d75785eb2c9b2ad3e7f1de54d1b4ddae2bc659ae6b2e27f4f95709))))))
(br 129
(br 98
(br 140
(gateNext 5 10 0x13d12b4ca5248cea8bcdc578de950d65dcec9592b4ed179b8a592cd49ba52888bb919f683)
(br 148
(gateNext 6 10 0x47a4424e565dadc478993faac5da7492a0ca4a6e4456a2feba52e2ead176958b74e95a9b08990a8aaf)
(br 136
(gateNext 7 16 0x2ecab2744e9867f1e68d13293176951329b1e6af11ea5156799364a9d45da5683029468ea2acbb4ca7ca29e2969065152d4cab42d8ae4ddee908af958af30cfe49aa45284cafe2a454f683846c566230e6a2b4da4565a2049d5d85bcddda91)
(gateNext 7 14 0x18cb6a773d123959374fbb4769213b532242edb8956799074ae77312aa4eddb253dcb48ca469564f52f29f372ac5aad73b7cc5448e432d1578d88d55446bc441aae42968b5103212964a256f97b8c323440aac95cdc5593f3b2962b351f22b48d9a9da2fc6b34d3f17))))
(br 73
(gateNext 7 16 0x52c5f22ad746cb5bbc4a697a31ee94935979ae0d4992dcd725217ea19abbc97a5477a6a6bab62a2ed4a4a44c956bf35e623e455aec5fbdc9d5dc5fbb4a13b9211355f9af1517ef93dced2945b97677448aaca44f57f1b2a31929f1560cac28d7e45636698d75792b1ae95c552734d5a22abf4e856d5dee28cee6b12b5d9152ed7e454ab508afa58a32acea46cf7192a1488af2eca1448af3bcab2fd5afb)
(br 63
(br 78
(gateNext 5 8 0x4cafca50bf648ab52c54319566b9a65f2467b1da949154a56e5e8ed31c1c488ad408e2f9)
(br 127
(gateNext 4 7 0x3dcbb1765f2566b25676a24771f2d7)
(br 123
(gateNext 4 7 0x1374ac5797e8f17e64a0c959dc5fa6cb3abefb)
(br 68
(gateNext 6 11 0x13d1aa9ec544a676ed252bd1db17276abcdc94d2c2967a41e52485da2b298ced3d2774b8a9295e9293b62f670d24f9f4455de4a8ae2ecbe15d0663)
(br 49
(gateNext 6 12 0x12b35cef2562fe4a2fdde23d424ae5c41e56ed2ec23c91bbd079597c2fd07c591e6b0ab5f8d6fb16e5d8bb2b9075593e83)
(br 131
(gateNext 6 10 0x10924291cf52925a958992d65e3548d9a94994c549da464ae2258e524ad3b177234445da46ce27d233e89f9bbb45595e29535cb93e76a4717)
(br 124
(gateNext 4 5 0x4a4ed22efb22e7dcdc23e6e2b62a7d)
(br 61
(gateNext 4 6 0x6b8ab2dd1f1511eed1156b891dcdde255f767)
(gateNext 7 14 0x13b20cab1da51c8c768a116e918a9f44ae2a434ee8b8ab7d9099b89b3b45dbbc8f1da77b3a94869114a62a2fcbb12ab50818ac349f252325292525aa1b811f5358a8a72a1c52915b3704625d9cba2d4ee6d246478d72fd4b17e7d1ac9b5ac9da56446ce1d4fa8f25eef8a90c97a62799631072f136f31ae5580e2a1754a1e697c555a26c559f4ce12b55c551e5f)))))))))
(br 78
(gateNext 7 13 0x59642ed0bb92ca4a31766b4f417d7e26cd327d222d92916d6e1ad47231767ba9452a322a4b723c7ba6e8a2ad0a16c9194945ba92b1ef11243194a8ed51be49492d4a45bbb5224a547070ae698bf219562acb71aeef17e5bc6440a6c4dab5221929b35c572acb751877afc769f4d54b57715)
(br 68
(gateNext 7 13 0xd6bf0d6954ac64a0c2dd3630d4a51a443bcd69f1922433d868ef7f9293bca515e52a0cca3253d6a92114a3acf502bb1de2d636b5a764197326cfb18657a5437a0c479861855e519f7832b89f60ca50c95fa8435d3ec127631ad490a6eaf13e7d3588d9943eea681192d55dc545f8bf27e6e6492a30cee2fd3622ac941bdc5b9766b8f75484bd6ebb2a42de56f74d895358c11eef95794671)
(br 77
(br 123
(gateNext 5 10 0x157256a514b8f13e5b2562d97c95a622ed6e2ed223a9457c9c457a569515795a0c5da9e87)
(gateNext 7 11 0x4c4bf29e6f2469f2369187727c6e30cce5f1aa5f8372fe7a41e525b90d4852937cbca7abc578ca41d02a7be42657e3793b53d5e17d3e4a5de3bcbf0e287254830de5fc94b708192abe5f15083b5440a8437a94196369f5d84f97e37219573bc5fc1c2384628c6e631467d35897aed6e3ed073bd4b45c77a7d5eed))
(br 107
(gateNext 5 9 0x14b2b14a83cec9dcb452cd460c9c95be49ecc494a3715)
(br 138
(gateNext 6 10 0x12b13e48a8435a3cbfae629f352de56192bf7d8bf2bc9f16ef347bdc1c542156fd157195f8a4cadf62852977aec358af7b9921acfb29eef5d8bb56a549ba762bcab2befb7b8ad2fd7683)
(br 148
(gateNext 6 12 0x23c3dcbb5f906a117ead28c35976c116e2fd763592b2fd6a51cc4959764ad06f912f6185faedda8bc1c8d9075d946ef)
(br 53
(gateNext 6 15 0x1ee5dafc9517f07176ef0ed5fbfc5d9dc5d9f4831ee8f0f72d499176d523c2fbe45dc1d7e41a7c4c90e4a8bf7b91e4fab464a8c2fe3647a0e27d46af)
(gateNext 7 13 0x48ced1222849f918717c89998aec7c8f7768768f12b4bc389dabf5dc1c185ee2542fc1c6f5d9dc5692117692a12a123c2ba55daef1ee2bca50ab5f8eea15d91e256f70a1a8aeca3488bb56bec27d761946d7b9375683b0f63694af74783e57ef73b8f72b847bdd2a75276918af0fd22ab4bf0ada8a4437a85764ecbb23291bec9d96dee83)))))))))))
(br 125
(br 73
(br 81
(gateNext 4 8 0x52d1b0ef9391b5785fc9e6a2be2e8890f15)
(gateNext 7 13 0x33cef24f5b3dc67a5ea91df3706f8d95f52e6a4acf9a9b0715097c6cde958a52b48dabcab429ee4f4f79ac648d876c6e3a2bf1ba9bfcbba9e48457e5f4b5bea69b8bb33f062ecaf2fd0a7bc444f57633dde4aa6e54a2a7bc24af9deb3877c6e6a84a6e46e2297bcc1bcbf192af4d4f38d953558c53cccb192a115ead40877c6d2e2bcbf938a92ac5b294ad1fd3b17))
(br 81
(gateNext 6 11 0x11d48c91197391277f9565795c8ba4e7f15e52d273589dcdc5bb54cb14a8f197232acfe23c2fe4e639ac939967f4e8bf484af15c77a2e5b9fc4c8ae1fd4af915e63cd51315)
(br 63
(gateNext 6 17 0x27a9d93b79c9d672be91a0caf107370f393a6f3512791c5c9bade97c4448dda88bfc485770718e19e8f91956fd24e5d8cf909525cd5e3cdde4ec24b9a2ef71159395f4b)
(br 65
(gateNext 5 7 0x48c6b0ef95aec83a6eaf2132f2322eec67988f8a95f2715222b2b4eea6f7)
(br 121
(gateNext 7 15 0x1352de2b2748d6741c84cbc5491546d37508bb46d361ab15528af2867a18ea13e8a947b3c49d1b4d495aae2a5be2e83acac5176678cf4d88aaecde479d45da361774f3791e6b14b4e52315e5dcf46acd4b7cee2a628ef678bb83a2484a368b91748d3b8a8bb938ef57c56a3cd631491a5a9dc55229d)
(br 193
(gateNext 5 9 0xbf31c35adc53cce3799e979272fc8dcbd674acc6bb0cf2ed8e58d2e2dcbb93b14adacef7)
(br 123
(gateNext 6 13 0x4acadced0946c17d768729e4c65e9ba12257156392fa291731c75369172a522731925d96f638c74a8bf8b9174888f5a8bf33d3a2ed4a568cf4ad524ad6f23)
(br 53
(gateNext 6 8 0x65d6f3fc57c1d3715f8d91b67a9e9d98c33e4233cbb0ff5dd6d378d85da845ba94ad15b5d96e2ecc69d938bb49d2f23)
(br 138
(gateNext 5 8 0x2ac5732caf99ec72a62426791aec958738ba5c8da2e958bba9abc638bfd3d7727)
(br 98
(gateNext 6 11 0x97956bb18efd0bba98bf83a6eafc6c67abc888fda9ab68bd2c8d9238ba4a48e3a56e3339246a9923176678cf4bc46432d2b727)
(br 78
(gateNext 6 12 0x52409debb19e971211766798ea62b6cf918632d891b3e7a4dc2eea69b9cede18cef1da9b48c6c4f4c75dc240c6ff4257727)
(gateNext 7 13 0x48c8e9936f11b97a9e46c3e6a2295fea7d4ce64bca797e978bdb78c3510bf90cf6461f35b17e3393aec8d9632ec4098f2123b094e6462f54b5487331d5626c5dc8d4a11b97a6d5ecf0bf679230e65fc84a9a46fd243095d8cf4b8bb1cd8e2b64e752462a4bf2bd9e233213f44ac1c48ec63552a46ce277c249ec9d7689))))))))))))
(br 131
(br 63
(gateNext 6 14 0x4246aad648cfaf32468313e631295aa464352384867c8ece48cfa31a6e4ae2ed319e8a9093188ac5cfa41abc9da9652da6a317a95bb42f92b799767fa76ab)
(br 98
(gateNext 7 13 0x55d6f15255b3cad9de6b1862425f919e656cef97aecad8d35d956a99e667d2c2ad7630d9e29ebb4e9c4959fa52e2a4a5f248d299094b8ba545299e55cdc2c9764ade6af22b3b18654c9197eb60bf67b0cbb2bce217e47b0e6e48d3615cbb4a9de61cd71b)
(br 78
(gateNext 5 13 0xd32b62ec21da69b91a6e55a774f45ced17709122919571b17a779566989ec6e5245cd38a9daa3)
(br 68
(gateNext 7 13 0xaf26c26e431b27c54afcfd16d20c77906a529e959085ba6ce24a4d54893d1c4ef5a890b0cb527b4f13f3b7aaec5da6a4ade615cbba59178d8719dc54958daed246409325794a204a59a8af30dda568d33cc9b95e2aa3)
(br 141
(br 81
(gateNext 6 10 0x434bda1a61e4647c746b93661a6e479df3917e48d398ba4447a7c3bd36246cf509530d6214ed1e4d4ae2452aed)
(gateNext 7 16 0x18cb28958e8a547a72c32562aec39a9578c9debb151618cfa9dbc23acf3fc67a3cad152bf61ae63b6a619ec39cd6c5f9761dac3186bb4dd4230cee568c347cf4778ed9196f55c910be4abb491aec2fafd869b05db0e920bb7c9638bb0c55d4eb61fac348cad2d48d26d2a77ca43f495a3ced6192930d764ec17d9ec34dc544f96a6b))
(gateNext 7 15 0xd31de9a887252a2d8e5e3bdfec32c630e5eb51152ad2d11f392ae6d6184b6ae33b0d7657b3c253638abb44ad5b25448aa5296189b1572ba1c4bbfc1d9072f10e2f8673b52acf0be9789095d9ea10e69f212bf5dc8c50a6e5ad5e919213bc2d537235dbcc26c47b0469d5ced91a8c53de613e5095a4c5fb4f424bf2caa88ef8acbc55cac8adad7648dda3b66f4b2aeb5891bf47fd5c7ec6486a6b155d9573b))))))
(br 127
(br 85
(gateNext 4 7 0xbf46c20e56431fcf712b8da4d37)
(br 81
(gateNext 4 5 0x32c9e9df230ef8dc94918434e92729)
(br 73
(gateNext 6 11 0xfd434204ef5d8ed618cb42be46ba5c65a1a43a9452e52c11f3110fa4a8ef56843b2d4a1debb24ef92951258d2e4a44addacb608a530cef1b)
(br 78
(gateNext 5 9 0x294bf2dc7310d91ca452bdc2f9424850d3e4bfc9d7e6b95b32c959972735d064f5debb)
(br 65
(gateNext 6 11 0xcb294d72fc9192b5292b50aaf3d0bb918d712b658bb50c9d4a57bb432d76f715a32e4729091c664e5792b43456e572710d95bf57648d3b7b8ed84a249198697)
(br 63
(gateNext 3 5 0x435972335d11)
(br 148
(gateNext 4 7 0x246bb0bb91a845dabcad25c48d76c1)
(br 68
(gateNext 6 11 0x127132199eebb0ae35a12b79237b976c31965082bb2dda256cb7b9233dc5d93471254d73bcc2631968d8d73dcef1a8cb308f73b9cc61ad223acb436464848ec8cfd52865c8df33d)
(gateNext 7 15 0x464cb23a65bb465bdcb1c44658735d8cb308d7196ed6086335c6c3b596232ed5e84aea2bb296ed177494c8c70615dafc8fb385faed0e14261a78bf3de6e15ddf230a5768612334f59cf749c91a6abf1f2d73bd773b12223d324a8f75495a30c65976951dcad35d4a750c35282fd771913f1d1daa9186ef4aca0c364617ebb2431d445f33d)))))))))
(br 136
(br 132
(gateNext 5 9 0x8dcdd4f49479b3c52636971e68da943b6373122a90a5a54e4b23)
(br 145
(gateNext 7 14 0x12ea9294799ea5deb663a3c65a9e9b256ed14f5b8cb4da744ae5e1f36f478cb4d9fc3e69e239150bf2f1fd573d536bb14f5db3c7992b5da0c79bdc1db2746cf71035b5d9863dcf5569273de3a46cf951a56bf)
(gateNext 7 14 0x5a8c54358649d972b09f939315d9296b99e33cee49e6e45dee4a55e33c7c9ee6392b5ba532722a7bc5c5696e9d478c187f579414ecacd73dd064ad154dbcc4359e2ec56b0c5dc648a9772b1ea7b8ab9b98e30d6b313c57e2ec97ab75327461afd3654cf36b8cf18ef335c61aac6b478f93dc7bafc49a7c399868f3c59619ebf1dacb3c4adca47ca749bc35471b)))
(br 132
(br 145
(gateNext 6 13 0x30d153cc13ebd2d5dacb1da2ba6c7989bbb5967f2b432e6e831fa1057f1fc4765aec7697632e6e2ed369d3dc3b53e28d063b53a7b8f74352f53d764555abf)
(br 141
(gateNext 7 13 0x2a4c124aaf1ae35d82639195ea8cc326a77986bf17eab1468ba5e9b865b0c98a8e723be3a1ae77a8cab4dc734fbb42fdde45d53768af2fc8bb0cadb1d5344c54bf8c7798ef2d4e635eb62857e61aec4f8a5454a32a49babcad33dde2ec9ec75415fa4c2f59e768f34b94a26f1754d0d8a8ed398bf2ed269d)
(gateNext 6 10 0x1db170cb7bcbc9ea6e778cf3de5e52e2e486caf31762ec475eea56593d26ecf798ef3b5823de623dd7f3b1de21a6acd5e64be763bc77a849d9e7351e69b528ef4de3b15)))
(br 145
(br 134
(gateNext 7 16 0xb531c3bee2c32fc77a8c1853d22af3a797e9399641aec3cd764752b3d477a8d86cf1a649cbb619fc699766797a5f8ef3f5861fac35aca46397e34cfe2fcc96799717064d662a788fd3c59e1e2cfa487eaee53252a6a7a5697d046992131d765f890ca68217f158b9153c64a9d)
(br 139
(gateNext 6 10 0x236cb27c3598693a3c96b1c9d1de7f1da678cb63939618c32a465a36a56297f3fbf4f71866586b33ced7e9ee23cfebf)
(br 126
(gateNext 7 15 0x12fa2a7653d8f2b0a163c944a69e97cd461a9f3d0bba7a4e7799e3c67a768bd3be524acef33d8e515ef191df1b08acecbd4a59667cdc9491e4858e9b850aecc323ca0cbd3d4de3232cadc94ef4de362ec738eafca785fc9dda29f154492753e3a4dcfea3)
(gateNext 6 10 0xed1fc24532b7099618fea50fead17e465daa318ef32561229d10248a6ccb31e9e61aec328e6638bb3b522b518e4f854cdd864bda6479e627f0ef7))))
(br 134
(br 148
(gateNext 6 13 0x3e495c5c958f7b8a042ee568b9464acf74edf2911ef412764dcbf1e69b32ca38aa855b22eef257210a5bbda72719e7cab67791590a4e97)
(br 78
(gateNext 6 13 0xf30c95dcbc8dc74a945cd32ac5187d3890245d22f90f32ed9e34df251a24679e67ba5c8b90264581488f345d931524278a2a478bb48956a5)
(br 73
(gateNext 6 11 0x2fd9633ccb34cee35cacc322a45469aee5ef322aef0cf5d92f2d4c357d9622b351f32f475415f89bbe49b97ecf15a973bc6c2fe2a7b9513b8a92fd9717)
(br 63
(gateNext 6 11 0x4544962b2f0cb958d332d1e1a72b3e8cb3b92f4d8cbb397ef722aef1e62454b285678a99e2d67626eb717)
(br 68
(gateNext 7 15 0x4dbdc27d7a31cf348542186a18ea2e699354a8f354b3c67ab633d2a6b92ba792b8b9de971868d8bb3dd364e5215453b45de6a511b3dcc216d021775138831d4522f91a63cd8140976264e2065373d5615091b192c35845ba952290c54585029091b3cc7e34f563e5ea4dcef26ef334d9ea3)
(br 58
(gateNext 7 14 0x32cc30a92f63669992cf0cb698cf30e36bb0512fdef4b3bc95a365a92fa0a2e5bbcc6a89f7c99e519b46597e2b51e7796e7b0cf788f72acb7389358a94190867aa4ab40a5c548f71ee79265e233cf390a2a3bcf723d0223d22a5)
(br 82
(gateNext 6 11 0x12f658ee325066b9debb1379d8f7978f14f4a995b3c9d85dcadee8d947271965459f170da7e89bbdd0290935778cf8b9f23dd2315)
(gateNext 7 14 0x30cd326a4a984959a67993d979debb0af4c8c33cc619e73d1e721508f34a93b4dcf33bd466984ac6c815587cc6c5ae42f33dcd354b3c65986354c927cab308af2fc956793553cef3cc648a19acbd761e6c923679d45614bd214cc54619767b915256cf2ede6236cf779ec659e6419ae56dde30cf918f3553d9e20cf324f1d3589b3be2e97))))))))
(br 138
(br 157
(gateNext 5 9 0x1352a45dd4c659fb171971b0e6ab19645c32e6ef98da8c69a4a8325625f2b25f3159c837ba36f3)
(br 155
(gateNext 5 10 0x77c5c8b9ee34d964a51732d872b22e8e91747a5e3589330c9f659ae58dde32cbf2d48bbf5471b)
(br 154
(gateNext 7 14 0x237270ef498737c865d3dee314ad2d5a6418812a224eef43bf5863b54f0cb8d87f47956fd60caca7ab6af97e32cef34cb57ecc43e6ae21d297b876cae63531797b8f3b08fd608b4cac69bf6632f1de9389f45dee7ca9e3e5561e6b56acf4959f319)
(br 142
(gateNext 6 11 0x11b163938f767831d3ca7bdde63cd563cc7ea9e31e2e936587ed843ce9f454b47bcbc5da6da653d49244a28c764a4241bf5872b22e958a7cadfa90cc4a2a5e8b917558a4c5c7cb2def3d)
(br 139
(gateNext 6 11 0x12949495aa2929aa94cb449840be5863dd963f5a655494bf47f6092b2ae568d35598e5abe65b491497c9fa1f32b618accad97391fa7c97154c9d5292b559ab3d1966991b5295731)
(gateNext 7 13 0x2fd5f465390ed53e56f74853d29234c92afdee3e463afd6f35e363e64e53d1b49d962465a28b2b1e68dbe5de15777a372b9c8ef90ca434e8a32c9b1a6a97b895be47cb2cc38d83dd972b2367cbbe9658cfd90851656f930d25798f71271b3e47cbcd8f2f))))))
(br 126
(br 157
(gateNext 4 6 0x1ef170cb39c6c45d9ea3236ab25283)
(br 151
(gateNext 5 13 0xbb3dcad898d4c67a4ca99267729277afc3bb0cb6c6439cf5769bc6c4d953262c34de374b1df27)
(gateNext 7 14 0x53d3d2622e74549d397b869ca4409e2c531c61aae2e90cac2fd8a1ae7330d76294bf27d964f5de17ebb2955b19f6d197174d894c9d3d14aaf8c554b2ccf30c93abe659862b66267afc5a9ac5f9de2fd5a774995357cb195e43a4c33eaed72e6770ed61a3d5632c57d96ed27acf59423d9e9f0ef93935678cf3be528951c6c8b8cf15a9323c39b2c8eb06a38d8a332c499471ba5aa62ac67c6def37)))
(gateNext 6 13 0x15b33c49bcc5259ea318a90aac79a74ed0c53b636cb12996956d3095b2dda4ae53392a24ae628c8b5a0bdc4dda69393a4ad56adcf42ad3769869bb5973b))))))))))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem nextBlock04 : ClosedState 218 (0x2000000000000000400000000180040002000000000000000000000, 0x820000000007f100000000200000000000000000) :=
(br 138
(br 99
(gateNext 7 14 0x40d1b51c53e06206717d9173ed7e3b50665cac95c3440e5629f0398a373b28e32e5630e3a20d8a56cdc95849a6e365fa76418ad519971f22e40cf320ccb30e5646ccb8fa1a40cf747461c6e6e43612a116a3e4f74d8cf9595a3dc7f5088184c4c54dda3de2624586868a984942909f319)
(br 139
(gateNext 7 15 0x32cbf16a62a6c7d18262cb448a343e8f21c5e68f19e769aa498fea10fa474f3628289c5520e2c52928f528bf1352223a8f5b51f9b8916b821d4a791832d568f73b4cf35c932b5428129c3ed074855e33d862bd466592b628af33c79a5d1e8f88156a544a8a25a8a5a88c2295426ac34a7a9614f4f98a1a3dd7e8fa565ccd30ee6e3dc97ad90714cad4a84093546315969f)
(br 134
(gateNext 5 9 0xf95ad4451a128112d40b0c4989653d766597e23f5961946910f761a1225652a1)
(br 144
(gateNext 6 10 0x53ced20e20f4b89aa48198c9ba273b47c69a0641d37578c62be76278d38c8d38fa549da0e8f8c5898b5579e69f)
(br 143
(gateNext 6 13 0x671da61bdcd324cc51fc618aa24636f91597ba7c4faec3e9fa514fd619963ed8a34dda950fa7c8914c53e8388d9c8f73e6225d8e23b56b2ec46c44f74aad48d8c64f96aa3)
(br 137
(gateNext 6 11 0x12b40c7c94b46d522be062a4af50d147ca0691206a30f92a6a298ad49592b40d527c9fc205da5386b29c539fe06305f27990346e1223dee52e169f)
(br 79
(gateNext 6 13 0x41c818bb8dbb441e36a723669a566b876519ef3732c3154e5f99629e0e4194f51c2c3c87bb4eb63dc7ab507d81a36659112052a50c2428ab595a12f3)
(br 155
(gateNext 6 12 0x12b2543e96d409224abb42782fcad2ab5206a7207090ad4794e1fc6995906c325685d4c8d99e2d5455790351bec859f767)
(br 157
(gateNext 5 10 0x28c83a1657a363e632ed1f2a72070925698ad42fd5240d5e519f2fb)
(gateNext 7 15 0x41c17ec33b49b95d2495a0ca4bec285da8d99638a1223cbf0ed47d24cb30c61a0c9a2bcbf0ed95bdccb0ed959fc8d9f6cf3e94930cb553e7a18681628cf35caf1f6bfb6aa47995f6188d768a95a9497d95b2fccb5be36f929c3ed4f95a068494e40ca791f2b3dd8619f2b6292b6594912238a3d6a18624d6b2b0b595bec53e569b4655e95))))))))))
(br 124
(br 125
(gateNext 6 12 0x54d311da8723f375048da3f212570311f8d88fc6d0e40c721231b569e7510738da864859ebd85ac6e56bb05db1cf38fa865460e9bd6c486073d23e83a4339)
(br 83
(gateNext 6 14 0x30c4fa3f635551d11d398ee4b9632784fc6c3993dfb7315a5da3a4f8ee2e69f9be34b9c4c3b35c27cd3b99ae34cee1d9139dc842463647e268e8d346e433927a5d9ee26f3d8c93741d3b94a2703)
(br 90
(gateNext 7 12 0x3153718aad41c839eeff122bb137a08ed3de26546225061a1dd772b1ee889da48cb43dd1ba8ca49592b4f976a7a0e7ecc494c843fd6395931489634f92b7983bae576244bb0678dcac7bced133cc629e6a9a8a724e4f39090d5065b1f)
(br 160
(gateNext 6 12 0x2561e6f73e9762ed2b76c6c76a57192367b9263dca6c5c4ca8c7c7e8f747cfa76ce4769ef2d22631e3e5297321)
(gateNext 7 17 0xf70c1aaaeb1b2c71f515694652d1969bd4498b4c32d072ab432ee369b90d176a29231b3ce564663e5451119f2b50c7bc7c3b96b0c6087ecad86a79ae1db1b699e646e627d0f2245da14c63955ef130cf8d9137ba3a8f8c57688db04fa30dfb3912b6192b23dda4ad4f89c0c8daa25da868c90311b1325a46a5489c65da46d133e8ed9e846bb44ad54f39491b30e3f21)))))
(br 99
(gateNext 7 16 0x8c855a3bec50df71712a3ee3684c4c830fb4acdc8ba1a88caca8a4278c7c7f9f63163a11f8dbed9eb491b32e2e46e12798cf89a5c7695f22289bdc7ac8441bb4fd3c5096789b314cf207132ed3e22e9b19f133f87e99f1b45d135bcf13de3f3111b628fb3dafc7ea263de2e20612254629ee84a047bb56624452e34ab4a388dc4c46e27254ec7da27377b9e24463e46e2e3ee4218612a1)
(br 152
(br 144
(gateNext 7 12 0x54c67b5cf309f1d1526b9e6d31fc45e3757216bd0512048494ebf8d8b569a2679a7caa90b4f8c53b472314629da9fa39e70320e89907819e61cc9ea0e9f23681afea620f3d42edb4b23642e0e418bd6b90b40e767d8952063ebb)
(br 162
(gateNext 5 12 0x47c88bdcfd3b5030a2bd5a47bc4c7ba06b53c43c6563f4f15eca43dd1b8894a6a8a75e9f719)
(br 165
(gateNext 6 13 0x42d0941c83cdccb20f1344478bcc2d62679bdc849ee8eaa476a1646e4a3b62694af483a527aa232b2a2859137ba7aa7a8e446563065303)
(br 129
(gateNext 6 10 0x20f6f23684c2cb1aa6466ae95bdc4793e27dfa14f578ccf44785ebc57e4666e42dfb292af47222124abc652b27b0ea989192d3c7ea12a38fd9e98a495097688f94892d3d2b2fd7a45d4b51)
(gateNext 7 13 0x2a51312b40951cf8f722e54c1eae3b50b19ea9518a93b9115a8f72a30744c62bcd3f1b0ad408f754869b3cabbb4abbdc7b9fd3e236755ac248f9ee444f7217094faec769765aaae2d4a32ee12bd2a242c4aaec5dcad7a236ed205410ed8dc9485c2483a3ebb12b8dbdd3e2ae75548a92067a3b45daf652fd)))))
(br 129
(br 98
(gateNext 5 8 0x41d2d10216d8325236ed15760c64a29832913e11a9f555822ed4b2111a4a9dab5)
(gateNext 7 13 0x42c5da1725217211ef1721719232859d48ba428ccf48498651df63ecea5addc51e12a79199d847c6ddb0708f8d92b5d9ee186322fd2b2464a23d2b898ed122f711f1341878a049ba0cbd8590b56b042fe0e236bb9293d1a70730450bb64246e2620e9f8b885a7aa51a7071e283d1e32a705ac4dda8b8bf538fd2345ca2e56a0447af58329))
(br 96
(br 144
(gateNext 6 9 0x3b4c520f390bb50af4539fe14e0e18aed898ff44e4a9f216f30ed2353e3b5531f1079e8af798cf29d3e48a723ce3f17)
(br 150
(gateNext 4 5 0x1daa92b29f1db0921269a3f17)
(gateNext 7 17 0x3b4a92ae0eab94f851a7e6f0914e46e0e3dd099b8fd9582dc2c42616753167a1ef3d5490b0973aa9d7b1d2364f8f78ec7c33e7a425da1fef2424ea628fd4ad52236ed34ccb1fc69a9cc53dd3e29c8f5ea3e42673170c52bc57a153e3f57a7b90b69c947e90b46cfd5eca47ba363dc29e12754a428ce57a1470954c649c82dd157a3b5254f952514a91da914a6362d31746e1313)))
(br 82
(br 98
(gateNext 4 6 0xc32a48d9ee3fc5c8b9f65dc84a7)
(br 58
(gateNext 6 11 0xfb45cf31525c53d3892230d02fd14e445f64ae2654d2b23b778f9412f4814462ef7051976bd1769538917408953cbc455dee29ef29ec643ba2e479174091767aa68cc242fd525d94e2ecc34252b21)
(gateNext 7 12 0x2a469a9c579a67f2368c90746e4241e76254f195aec8d8ee3f5523ee561524d90b3c6191b0a78da5c7f8685dc6d7a5491b41c4ab4e431f21a5e84f2544a9dccf388953c9224ac4d409512d552f715e283697b84abdca747c5e92aa117a792443dcfea9a8c5c54a1a2370d3edee434a949519849512a479c262e4351747c38977517e8a933c50aee433d)))
(br 84
(gateNext 7 16 0x1ea84bb43ac2c84cf47f0a8cb5db0711d15948bec5b8d8a38491b8690985b3c8382dd5cb58db142459e628cf85907425a6578fe7b21241ccf505da4458a19f1b9e90733e174b20f690ea23cfe45c4fcaed217e9167bdc44dda544a3a3ac58388d986b6c1c8dbec7da559e1dc7db3d26217078fc8446875409171da40c6c7699ea31034b186f7b89555a45c92b6347e425091b3de82fd)
(br 144
(gateNext 7 13 0x11345c57a361871b3ed762ec9f5385dc6e3e27cb90bb38a54fb62c1c44d862368110785a7d1f143398b8f1929da1029f8485c8e2957e85da55f6cf1024a90b2ecbe7d840c1c7a97efd22f0b3ed9e2ec61b3d2e91)
(br 139
(gateNext 7 14 0x11b2967f236ed29d1f25a8db14838fb3c636b491b16dee217579c8d32565a16e123b840ae46199cd33dc78abdfa15e83a0469a7d4323cfe12ac344c4ac2d46cf10d388bd1d4c5788f1678952e6221a4ed4887f3dc48b3c48bb48eb15022170733d1f2727bc4d3e97)
(br 131
(gateNext 7 16 0x4652b256fd4242853e176edab86e3f4b5218c3bb4b59589f19e5f8915a92b8f9cea62ec6761876a7c27d9f5317ac3578869c495a4431586811229f4b8a2bb4a7898bb27c5cbb4fb51c6c7e92b47d4f1033786b4c5d84ac75da9692ba8a9e4b62654d4e426234b051c6cee79aa76f)
(gateNext 7 15 0x10d27c3de1b2b1aea78fe53c2c958a72d56353cc38684fc6e162f5fa30cb596c7c8dbec5e93eff12a5e88dad47f958f74f8b584c4c7d87bc36564ae2624633692168d9118ca261ef0d9c84fbde4a768a146d0d848f746e5a4945fa871b34c92c35297e8bb46c78a1afd8f9f6cf))))))))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem nextBlock05 : ClosedState 218 (0x2000000000000000400000000180040000000000400000000000000, 0x820000000007f100002000200000000000000000) :=
(br 82
(br 132
(gateNext 7 15 0x2bc6c2ed13411864347f9fcee8ca065052a7111914e891e5761c5863697af10ee5e8f2690ff5d828a252a5485d945372110338c447b8cf61825d3668e4244a23532e30d20eff5d8cb3c88f255e22830d9ca044a9e241cb2255558c93d33c3c52af73bb045d85260a22ad)
(br 139
(gateNext 7 19 0xcb1962b5a70b2168dcec46d4f2344cfb136f311b9eb0c909f64351b7ea4c3c642c52431f1a68d84bc6d863c5261971b1e2c339902f708169a2646d967d8f7a88c37ece465a6e145821031b6190d64c54435265f9f646d87271ae789378c8c317c0c56e1a3f66e254cb2b4fb858649250d8a8f18fa8c8694e7984749a06788cb7b91d62a3e8f)
(br 120
(gateNext 6 13 0x9abb17e42cee3693eb511f46d76305a62ee4681921b8a9c29d762ee22f71a6cf10d5e88dc34ee50cbf23d0233dfac318624622c5176629825e87740d8719)
(br 64
(gateNext 6 8 0x3fcfd1df0342c2eccf1eb0ca08ce49ca21485dd047cce5158dbec2ed710eec3a0841cad034e5f6f71764d829aecbf32df626d8679)
(br 125
(gateNext 6 18 0x485de4c51123f214a9215e975548573bc6c3e4a98dc547f4dc45696a30cb54ce415a492f636fd0cf8da3c5057af70cb8d8c37f88f5f90b90c9c3991e3bd763de6f03)
(br 160
(gateNext 7 14 0x1f28cbfd133150b2eabd0714ad762d4bd85a3afd23627ee227d0e2ed7a1c586958c33b87747bdc51828c34479dc3bc75ee7ece461a1657df289c9c3889527d4f111235d9a646e262a622176ff8597b210a28888da9ee2216495e9712f632af9114349bb0def03)
(br 71
(gateNext 5 7 0x11533ca88917b926b508238893698cb48a9c608e31916b11)
(gateNext 7 15 0x10324c2792e30607790e248ad4678de8fb0c5d96b112065aa4657ccf1ed8633c6f5195c2a56a32cc31d84fa9c5392a57489512a2a2ad6230d0f2464f9488f713d5dc0c7f5383ba456a46cbb232288774ba9c2ed7e61ad64232cbb88bfc5d8f941e3641e6e658d38690b7f81eb05fa46d2e13c9f7b8d3819790c14ab24792e31912a21193310a586113212456a0d34fa9e2273))))))))
(br 86
(br 136
(gateNext 6 13 0xfb19267d44a89f6f71f25ac0c7d8933edee41e074b206d30c2818cfb49f4989f25a4fa67c9c7b96a18ecf7da8233d8a94cb47ba3681a631709f478a340a5233d8f151a634d6a5d879b3d8f09)
(br 148
(gateNext 6 12 0x2e21e65aaaa7244992c3206a78c37caaa4b5038cb041f2c161d443bad431d032d58631e9f3118621c93608c149cb8a8cb58a91598860a4d7e2058f17)
(br 152
(gateNext 6 13 0x5ac6c1447940bf464d147c9fb370c940c5481c64678c98aa3e7aa2ec71ee30cf261206b90b92ec953cc247ea2aa09720f31b639b1a58fd22a331d)
(br 64
(gateNext 7 17 0x85a7c7c88fcb48dd0571869717fa0e81b0ca09417a9927d21b1712d618c18bbdc33ec28ba8230d76506e221ac3419413ebf4518c111e79324968a5865c62f150bba0941282291ea79226a35c5861eec36491b187156387bc34fd31e2f3911b7c867d85fa584798a8937bbec2d90ba08c730cbb255413c85309)
(gateNext 6 14 0x3e4b915c858d33e4792ed4e40ca308f7c88f96c6d8623cfa23ca0a731d8b8a70c37ca3d178c90b84b0445ca9464c960aa261176af86121261b063a9dbfc8aa82c7)))))
(br 84
(br 136
(gateNext 6 14 0xcb0a7679cc6599e8115cff0cf49ae429d36bf17ea98d349ad453a3217ea73c8f75adc48f8637db1c4558e6794e83c241971b628cf5c8735f881a6cfb2fd8f1719624d721f4b95f8f77f8933dd8e8d)
(br 70
(gateNext 6 11 0x6245fc0c65b4c5fbdc29d9e28dae305965fc6c8489f60ae4538cb28bfc2296a25642254c2c718e6092a5cbe42e5966b8a75f9711f4ee91)
(br 99
(gateNext 7 13 0x33ca197f1b4ad2732cc5109678834992a4252e51840b153f130cf3b5363b5463b5266598b172be62a27211962f8cf3b8f74184d316723f6631d1f65a8ed969022d57f151865e99e4f8cf8991319ec39c92d5063a3b4c3518b59d9415462f1f)
(br 127
(gateNext 6 16 0x8ca9d8628e3e2267a628bd8590e1f2cb49c6c8d9ae6299646e7a85d2c6592f091265392e4393ef712632d3e4b90d7c90f2712b61c0c20d3f3b)
(br 92
(gateNext 6 12 0x11d33cf519e69c84a09a6518a34f96b09242a096b391da67a132d1fc699467d8a37c97e28d7b270ed5fc0c2059e6597a79)
(br 162
(gateNext 7 16 0x3e4810b57ca168e8f98ca831b0a2a091b5ac84aba16659ea505f3390c36797e4e6a641e56fb2a30d1f2454f28592169931b491da0a1b4b051c1e3618b07698cf41df63b6972d18242e82436d2fd0d36284fb2cbf8d8b586c9c5f96d31586315268597b03)
(br 134
(gateNext 5 9 0x12d4db0c388cf5ed442f4f97b8d38f8b585d0461887a887bbe682bf1ef1d18691)
(br 94
(gateNext 6 14 0x25a9b47cf721214f0927c494b6ae5a8732048723f497e90309753b0cfb90838a6de629cbf3d883b3c5fc2c26d031f51c6c3049f3990337)
(gateNext 7 15 0x29ccf504d727679be44d9710429119e9b61849498b531426a8e7234d3e6b86721c67a4c4d9dcc112a2fa5c8f99ea313967a9ccb0b524a7df31b0d36791f33e363f8f219f55243411872d0b679628f747d96225ae81236449da42d03454793dcf522a40e423fcb50215c4b4fa8148afc419a629c8320ea352ce612ecf18662a4c9f112bf4e6371d)))))))))
(br 79
(br 139
(gateNext 6 12 0x3c469ad4bd0c169a9c5ea1acb1e2c50e648afc2254629cf1698d381cdc62a3e679ee8994e81a3c6b9965fa043b54681ae45c8895192e8a99e8f8c53de26c7)
(br 90
(gateNext 6 11 0x3143d9370344d0b35c4d98a47bcc2edf241d1a2ed2626cbb98ae42457e42e622e507889e43988a904593cb4ca3)
(br 83
(gateNext 7 14 0x35c318c18591b869727f8638388ade6762f4ed2e53b9196f84aec56d82236c185937a58c19da26244c591b4c5f9a63fcb91733b434f10c2bd5d8c149c0c42646305a6898d3819fc2450b225035da266991ef7)
(gateNext 7 13 0x5eaec60a4cf7216c508160ae489be432d2a07a813ba0e5f865b054644d0b22727227035c9122257aed0c533c96bb5722441465b11102ed0a2615d8ed5e8bb3b4d22ed12505ee21690a0511699f40e51232c895e8a98d241e22955d8c12ec7ba1cee11ebd4d8cb3e86ba8d1a28ced0da678ef5d91b83a046ba34918f67d5c94332d134558f09))))
(br 92
(gateNext 7 16 0x21a62ad51742c89b3c31d9e8b97efb2364999e31e2e18ecf2a8bb968b569c8485a0eed040dc5171033154511679da20ed39ea1665c24988635d8c7768b7bb64624c9224e7a24cbb94a162ec9343c0c2157e2ecfe4787daee3e6b9a62d52912a7cb047c9ed26a30c911af96984da36065192624c2e982d333cee1f576a70cf3ec76d063628e1228d96147099884dc6cc79089529e0632e4ebd)
(br 64
(gateNext 7 22 0x13d109379fa46e268b86f425173251ecf1fa146123065a47e42ed11f5d9dc32dda32cb2870714d9fc96ca4778e20fa971dd970b12e42c3bc7cff5d8609bcbcc5c83678c98a8cb0ee67aedda95186b1a241dd2a47a4c33d0960b5c67862659173bd12d31de678cf2546794c773d467c7d295eb1c4b536bf19e478cf3888f2082da6e1a46d7e8507d4d8cf0567d608c35f88291)
(br 99
(gateNext 7 13 0x5543f41286a24499925d98af90fd7cce462912791126d2627b1da84a268690d8f89162c8c868fa3891b1508d1278da15121928947893324d604e893e8ed454c53891b3e4ee8487134a5c658cf30cff4a88f09567996715e876b24bd5fa12a3)
(br 94
(br 60
(gateNext 4 7 0x12e5d897678bb309062fe06a7)
(br 74
(gateNext 6 13 0xbb30c8597b3c5318d8c1848d2731c4610f1609fc1cd76f7177030ff41d032f32929ea0c2c94c5d822eccf25317144ed192fb8d8cb324ed1ccce2ec3111a71308d242e12a3)
(gateNext 7 19 0xe2891cc0ece278aec38a1703112f70cb35d0d4491e78a5c2ec26e4226d2e287215dc6c619ae5d9fe9ba1b09176849ff390bb60bf51225cb53e88da5d1e1f4e2468fe186c1325ee1c439906619ee8923c3fa3606a717e4685d97f0723c2b861c6d1acf11a7b38982a3)))
(br 129
(gateNext 7 13 0x9111e77cc43bd0464c4c711de369073bd4caa9926b8c9216e2237790c148b0e523051e54c48929649b494be41aa54fb093949dd1234c8f1ecd7468c1234fb9d84ab04499929135c8f8ba9c608a3b0cd72d5095385fb25763f8952348923691768c18591b35cfb3b50b1aebb498bb3250ea3)
(br 81
(br 139
(gateNext 5 9 0x23695078a35deb520e85825b3c0d617294548f47d2ac1182bf)
(gateNext 7 16 0xcf60c6c44ca4f10a761bfc39996498c3b39a63259e4690a5a831ad512f92427888d38865a358230cbb24cf14a87107146b0461a54235833721d1eef0b5318ff3c5debf19e5d83054ecf1771f7c82358273778ef7885d98dfe1de67b0487478ef5fa446484ab0d222ecb521d125f8c367c348685dbe43dc1c4acc4f3618f925d26244cb1e2ef608c15f8c323693be50e77))
(br 90
(gateNext 6 12 0x970c6712c290a62c92629314e7919669a44c312e8749c208ff1ce421931b98a2226cc34888943be4848d38387bb261a30cc924c69a1df277)
(br 59
(gateNext 5 9 0xc3112d33dcbb11b779eef10f148c346193178a1b292367bbfc57)
(gateNext 7 18 0x324036a71b1fad311b091a651cc9554bf2ec6089334e8e13e3a30d925fdee36176952362a1a6910f2609b67250c61c6dfaf92366789528885a427d986bba190e34cc31d89530c8f1fc873e926468bb5f869c6d8aef0c6699138d91b19283b4c699872977d2c8d9861771b48c34318492332923d3b11287235f2f7083b4d8230c8f4899624c33e36c31351f1a4c58e8f53f9ae52d1b7797f17)))))))))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem nextBlock06 : ClosedState 218 (0x2000000000000000400000000180040000000000000000000000000, 0x820000000007f100002000200400000000000000) :=
(br 81
(br 138
(br 139
(gateNext 7 19 0x14b14e658acdc6b73d126539925ad24adcb460a44a4db483a7610dde2069648a84526b6fb44483ce488a0684b54649391aa79e450954542969230d29212373aba765a8a92b5ab3147ca8a123f5a6858ef6591b618fd918cb7d8b7d3d5181cdc4a881246e260a42a8a222061642e6e9894b81ca41adf65699e40e6e3ee3ec7)
(br 148
(gateNext 5 10 0x246fd21b07186f329f2144444dda8cbe4578ef53b2b0b14b46d864ecbb48ddb030c94a9f2b5)
(br 99
(gateNext 6 12 0x3b4bb1da7d9866797f1b1da7d99f232be3ee3665a471f21221df73712667c4c7d8d63ed2a41846c4d1e818bb9191b5fbcc7d9da2274f3ec76c7d5211afb3b57e425763ed5b3b)
(br 129
(gateNext 6 12 0x57c931ae112afafc4ca7c8d372370b192a716a3e9f6424fe2354e17f3785cec8d9235f98648bb4a7a36af8c99d8bf4faec4dd3b1d8bb418a72edf62ed3687)
(br 79
(gateNext 5 14 0xb508da357d6097e56a325aa470916a5fbb4425030b182cb1967696abb)
(br 144
(gateNext 5 8 0x12347d3717e6094a3b52a4ddf68135430cfb409aaaf)
(br 157
(gateNext 5 9 0x76b0486aec23552bf53c8da1a63182869457cd9c47df23e582a7d4d31)
(br 67
(gateNext 6 11 0xf334c6bbf52728afb2361f681938b552a0e6abbc30d030d10277c2c8d9f737182568c9919e65296a57df63ee22f9)
(gateNext 7 17 0x61bec7d8a9c6ef2388cf52a6f074450b1da4794a30d02fd1090c667a047355e3646c8dd7c84b3d1e46e0e212cf528cf3eca5a291b9b95f6a88129e16ef05db0d094094a48aa2285ab0d21a3b4a8c4c8dbecc65293752d0d22739186769cd9e91be460a1a225f611b77afc40abcfa21a8dbbd76234ef5a91b23c54d158616140c3449a3c6496b454a913222b5514ef305f2f3)))))))))
(br 148
(br 124
(gateNext 5 11 0x204909832d0c14692d5d86a4497eed0a246a9c2458230e0696c6476ae45685118512b5)
(br 129
(gateNext 6 10 0xbf176ed2245f9073bd4e9bc8c3be36326a22ed7b3106d64912af1de5fa4c618c9539438b8934ee4a2fd234c4afa58a75eb0460a2f0b)
(br 94
(gateNext 6 9 0x2ec53850a5576fd45c48d1b5d90689c1c93c343254e53cfa9287f8bc2c91a26136cf858ee46e0e1558339)
(gateNext 7 16 0x2ed8653c1cfd3b4568abd6cbb8388da36162bdaaef24e5ed5b44d1f29ca1bb60e2b6d72b441e36c97e9962c71b102fd1e2974c452e36c11fb512272120e78ce43d6272785c5c618af30cd72b4bb24ddeff0cf41e2f1119e7e8ef3f64e19e83a0672a88ef0d23e49e1a89a32ae867bf62e3ce22769fec7))))
(br 133
(br 129
(gateNext 5 9 0x10946c57a944ed7e3ccbb9e95a8cb043055a892629b17f23)
(br 139
(gateNext 7 11 0x11b3c4d31438d86d5ccc424d7e5ea9447da70711b658fe15b047314e50e0e529098c9f63562620536af0897891b3c63a2055a2b5519c8c1488bf3c53ecf0fe56d9641da65454b6090946d9e10d5144d5f37)
(gateNext 7 13 0x1da3fd764f23653bbc5d92e839dc5d9da5f8e69f20eaf21293bec2349e1fd4a54e1a3fc27b06422b64f1dd0754816a24bb0a2c14953e2a49f1f8a92f4b1a369f0eea7d2e633b17a4a86b20d3e4d85fac73141d1b3b91b2ed0d177452373977bcc848a72fc9e0fa6b4f9212a61cd3e2b929570298dc256f13784d2c5dc95decf10650972549222f4bb869e641caf778832e4611cd3e13ebb3bcee87)))
(br 143
(br 99
(gateNext 6 11 0x1fb1b286971da3ecc31da8dafbe48c97b31186cf237132b7171f249df65da363b59e89cec545fb23)
(br 150
(gateNext 5 11 0x76c6ca0aec79ad454e1a44e4e5db0c33e1ad348d19236fb2365d96a769f70719717)
(br 147
(gateNext 5 12 0x10d12686afcd72a6cf2be4397ac3065a1ccf30e36bb34d1d1da86cecf310e7999e3f8f93cd7711)
(gateNext 7 16 0x2f443b5cf320ecf1da929f27a8ee8ca0ec1192ad1f6798fd678c9538cf49afca988733d2221ccf56a7263de65eb0c435078d9e27d84faa6888637fa8f1b1438d8b5a9d8ebe3c4ff4347dc1c41e37215e8a9b0d9ebd88dc4507798fd544a8d8e462d48dc348dbfd079daec9d8fd46e1a898cf908f1798f18889b3ce0ed3))))
(br 158
(br 129
(gateNext 5 10 0xaf236bb0ed2ab0476a4e8ca228bcc41444e5ea9446676f91766bc8c83a46f3)
(gateNext 7 20 0xef1532a35b5de125568e56d099b9098cb3cbb3d430612ed19f1121a7ee1427e13310a93bc9f3b63650ca79091b29da68884534e33070ef474c92867eb3cb9bb63641ced698d333e7679c5c35c77d8cd330c5fa3c6b8cb7ebb486aee362fe7635de67cc9c65976ff0ef8d8fd54483d2c8dc84f53cd256791b7697649df25d63214f1b186bb23751177277fc8c84a3693a2e46d277790949d5e205fa46e6efb))
(br 118
(br 139
(gateNext 5 9 0x48c84c6c7eae46aa5c56e13311098db0433e37072b610e6291ade67b1c6498f03)
(br 131
(gateNext 6 10 0x2b62ee06b7c8c89c743bd9e192cf35d1a33d3e50d0f1b1f29da96fb1fa35e367da8b311714c63719)
(gateNext 7 16 0x286609f64b95f7c8a1be5fe3be125852713f0998c6c8d9fe67ade31d0e7c8877d8bb46d7b231aa7f818df35f33cf58d8f59391b33d528494b46ccf4f90933e5a3257b130ff31e3646e3a426622bf1b0acbd52509899f73b22690864ced1b21c896097a4ed139894f3ee47030cf3ecafbfe36a7a461f71b5e91b3fe7646e5a3fe7319)))
(br 103
(br 139
(gateNext 5 9 0x7a93f090f18dc348dc44184898da27070618dbf53b1078db0e44d2eb38d34d9079ca7751)
(br 145
(gateNext 6 14 0x86d3c7ac2461c6453d3e4a94f4261a63a242f757849096991da5a72899074265a4251390d945297a61d44a7a128da4e46e6efd1868da9c30a36426a248a328991325)
(br 146
(gateNext 6 13 0x183270bd8991b52c254328eb9bf484b4c46e133b212b2c75190898d889508f35fc345fa4f3722711)
(gateNext 7 13 0x895e587839535f98e2beef08a52c1c21cc477c66123bcfd17a64c1ca4a326bac6a1d1d4f1b20e63d8628f1b908a92f50d8490963883c6ea253c84d955196c4c54cadc4cc7848d32375356d675391b0a7094b6a33b1ae5f8fd539862764f30d53838a8c2484b1d2d89cdc4497e7a94f889fa2135b86a7615aef15af53e62727))))
(gateNext 6 11 0x57cf3434af97f1b1f292a1aada633b2069d9f679c1c3c47cc9d0386a4214b1b29f239285ec24a7c0e6248d097d91b8889f424c34460f51))))))))
(br 93
(br 157
(br 132
(gateNext 6 12 0xcb0f34fa467f9273fcfe83da42863683a4e3de46a892598bf4a1c0ca897a48d1598ad426e468a91b98b1c8caa62253d6088346e622fd9e5464721)
(br 83
(gateNext 7 15 0x28669aa65550d7cc6cc2c2d690fd8dcc450dfb1d28b190ef8dc1c86af68dc8caf9fe5a48dcc57385a3a5a6323fe47212a67c88fbe507398952ba526ac548d9727f8ff6b8b93fe8e46cae46cff5e8572e4bfd160f03)
(gateNext 7 14 0x4acc141c8ccc44fc7ca5a5b23247211431523e8689b47c30d3e465e48948eb6b4a161371b243031fb29989291e4f95452d8389f4846acc4a18a95ab50f1679692369f3be1655e1aada321e3537f8fd1ff6931e4242c1dd3e52b0606236a12369f2d440cdea521b4b9191b18efd2072998c94409071730316b154d881c1ccf19f153fd42ed)))
(br 148
(br 94
(gateNext 5 9 0x284a73bc91c341ce9e3f64a3c56a98c2c85c643b6ae284b5a2a5a90c1c8395e48e5629e6303)
(gateNext 7 14 0x24c9b1363ba627889790911818514c4617cad44a92e50c6941d030d240cac7cbbd5ac30ef85895c1d86af19e204c995a4665911798d231cef20e86a048698f11127030ef838c18fc85865aa848195e2bc9b8392b40c22867cad2ab6c549ec84f55088da8632ed11b778c9908879188730e0650df2a718e91891b1d422555e539de54e06254a76091b40e6325))
(br 94
(br 158
(gateNext 6 9 0x3c461ad478a1b4b16a2dc24435ee3fa6284d44919e661c9c86a468caae83a63031fe6aa3ea8a4e30e466089b4963721)
(br 168
(gateNext 7 11 0x8928450913631128548c618a129d824954a91bfcf324a908ff418fb798fd919e246cf198c2ca7ab6a492597a46289e2144639e663090f18f8cf8da962b2c395871968f79382b4ad4991c34a7861959f646e6303)
(br 143
(gateNext 7 13 0x112514e63f545a18a70c730a6d8679c6c918b5a2abe798fd61dbc78a625961ab0a33635e4b09434b8ff608c3529e691bdc5acb4528a58593e79c9cb2836a0ec33ce36bda4e2d498c6c8cb0565b1a5b21)
(br 133
(gateNext 7 15 0x1ccf7107224eda19f7210c284a363068f1d14e2368939c64a29e28dcc4a387bc6cd5a19e6356d246e62b9c94ab83dd8e8e8324a8d91b98c0c9c90d819e32b0ff41c9c5293e32f2641ceda29ee515039594f46d093dd3723)
(gateNext 7 18 0x4c5da44a1a848cf7d8ed30e0e1c444bd4d7515091f7633ce8f1b21a3f662b090d4263a92a0f2f20f2d107424d732e8e425da3b5f72118e50e5e55e0f190c3232c1295078dbfc8687fbb4a0d1e361cd437b91b8c90d969e32b076c1cd73bd198d8c141e5e1dac19596546e630312b7e8fb46e122263a475fe909038691b7ac9c8492b44850c2484c84fdb28ff26d2b46481769033ed193fdef23)))))
(br 121
(br 129
(gateNext 5 8 0x1df1b2433d25f252aea7a8f3148d272a24362a5cd8707)
(br 131
(gateNext 5 7 0xa1b0c90c24a59dc96a2a426423bcf67d2429f242fb)
(gateNext 7 16 0x2b6afa8f1b10d7b8cfa290d619f677c7c47e373128e8fc947ba964351d84cbc678ef8d87bc7e3a7d98e47cef9791b7c98b390f98fcb48d98288957b498e7c94397c845a9474bd0b8685fbbc7ca6c8fc345aab68a6a8ad6391b4fc545e5de18d723bcf9a29aa47cd51deb51ab254f8fb1a58f270bf4253e3dd4243509528f956896c34a7c252546c7cbed3723)))
(br 129
(gateNext 7 14 0x12b5dca8ae28ca1649eee8719235d0e5c4a29e94385a3213eed95b0495a868c9199e8d73d8b513e9b464ad296bef90fbaf88dd243dd3c76a235751d452c73d9595f3550d97a171524e204a5256a7a7d0f310c94d8ed12aad2bd0e5a8b8a1d4e29cf64ad4220ca1a5e8730d4a5c55f4254f51d3f0729e29f2f7d957959ae5460e29ec929e83a4eb7a1ee323)
(br 145
(br 124
(gateNext 5 10 0xa743495bfc52c6cb914ab525661a6c4db1c5a98c50e3686a0e625029f)
(gateNext 7 16 0x8ca1c67c545c50e1e2cf256a54248dc95030d2167ea4e7a9929690b868ed8a8f18490b46d154247692c53bdd272363b5964d8ed5fa4e63b88ed21725424a5679572974509d2b2d60e9f14aa98c63b59e42d0714e7894531a0f7133d0909d3f210ed4253e529f637b546589f64906618e63b48129e619fe87b88811f6a11bc9f67884a055a27daac7))
(br 184
(br 147
(gateNext 6 10 0x11d17e77c6d0b0ef95a0c8aa3688883869099cb4c4ae164adfe4adde0c69f3be3763236fb0b58db1c31a36c3)
(br 99
(gateNext 5 9 0x3f4f74547d8cf49a128a9861269b30eae1f6cfa39ff1b)
(br 134
(gateNext 5 11 0x2af1b33ca1c954f107c7b0cd33fca78a55a99e33e4a3f5872b1478dc5455e374b)
(gateNext 7 19 0x10742cfd1a7153fc2b267bf55b8da224969e46d119890b8ea323de2a51e1208cdd5da5ac6d09839fe9f0ed0a1d7dda9ebf63684a8e41e3227afda5849c6e2a1271b7d91b7fa16ef23a1defd2b75733e3646df646e1255d4f8aa8e4543f6bf1b23709236fb14f1d988abc6e3363083c6cff102ef95b0c41d3d3b5318d89f858c334d9e46df721))))
(br 99
(gateNext 6 11 0x5ecf77dc7c0c68710e49ae53650cc310e815689314445502cf50c6c24c6598ccf3fc8fa1e369f14324c26df6cf8dd2c6793e30df72710e3259e57e323c6223f4cf988873de2b2b)
(br 79
(gateNext 7 14 0x50c3de371123709213190b58dc55070ed24a62286f9888c18491b8c8893562a1db1b8398c42e5646dda192fd3c4f72232b1aa4099261236859f4ed9291b84864c6e0ecf1f2698d3ca99e4d97e1eb1b15fa1bdd2754e2250d1b868d38a927849fe0c71b8394f11b539ce1687)
(br 144
(gateNext 6 11 0x85c1c54e3693be454cf93bc3bbb477c26363bdfe23f1b23f637da4f5f1a634d2a7c9da54c8fd8df64250b1f68da5542cf)
(br 134
(gateNext 5 9 0x4f42263646d86f925f6941d0b45478a2250c8dcad8614af11e2a192a12cf)
(br 59
(gateNext 6 10 0x7ea4c8fa36ef3e424e3646e128398c46e0e9291b8c8f988a1220e16cf1925294347c8fc450709efb49df28714ad5)
(br 161
(gateNext 5 9 0x85b3c7bc7c7ec1c3b63642cfd67bbc47ccf19f078da2233e8a3de3233df6f9)
(gateNext 7 14 0x41ca50ff9592b55e2a46dfa4ada64adee46e0e17f5393be47f87ea4e3696a32698c3838fd8a831c6c8d8af43b0ca50638dae5f246cc93eca71eca98ed9c8eda2a5a8487da062a4acf65177d7c4bdde236fb1f2af2e4f11e311958fb41d095088dbec42636ef528f99388abecfd1f48abbc46df6a14963ecf1de1dec3354c63fd260fb8da626ac5495c448dc2484c1d9f4b084bbd9f0b))))))))))))))
(br 125
(br 129
(gateNext 7 15 0x29c2b4d61eec944aaa95a1c57c5c979378b9fcbd14e30caf0fe53c55920ff1556951aa8f795a6c7b8c912152c54bd57a0c43a2e21cad29d178a8c67ca4c5389b958935694a4550626e76c522a193154d8a72f58649d1c2f58630d37568814ad073d)
(br 147
(gateNext 7 14 0xc31ef231871520cb91265f8619fe461eccb18a9311e838a8bf31cbd988bf7caa42f5867ba3e2f50620e7a79a1630cc78a8c362a5c102c38a88ab0e6222ac37c8934192ead22e419f27988ba4cf34b8c51e6a125695102ad1267cb251318e47a0ca2a5e2aaf18649a3e778c34ac23c5eaf12ead8a87fabcc345d8aa5)
(br 165
(br 156
(gateNext 6 13 0x63a2e9587177c54fd22ef742c95a9e8991b2a4b1b1e3a31dfa7aa13710914689b30d5b63d4457cf3add0450636f92368b91542d524558f21)
(gateNext 7 17 0x24d512cb6d61d530914d9454996aed1113e6a2c54f465aca50c4aa4cc329d92237514891d4b91b476c62bde72112e54426d9eed4f63683bf4236f367c245c5511367cbb53d8da1225de633d8b4711757c2c678cf90a132d0ce5f93746cb3d1488a372b5788db3d4f3552e1869b28447a2633e6ead2fc9dd4c61a5d8e474f365c544d96314e578d46924ca98e992a98c326e8e204c756a56f7))
(br 144
(gateNext 7 12 0xcf42d3b3fc7b23e7691f278cf3395357879b3ccba889147d175458a3ce7b1b15e4da46152578c38bb3c489071fb1a2ac7091a991b579e697a5c679e615ecf64aa647e7213c6799d2233d3d5294354d2e93)
(br 150
(gateNext 6 13 0xad3cd3b07f3ce2a7fa0e5ca044b8711da7cc6ca3bdd523e55a5c9151c55e5ed4446d5a46ec64897246de64572a44e2f1118f0911d7b9db41)
(br 138
(gateNext 7 12 0x2fcc345d450e613caf99cf745d867791757c27d1d7e54d4765c6c508619ad3b3b51e32d7e1c4f7186952b4ef20d134db1c679471e643b0cef32e3628f1b6391b8ba5c57cc741e5646e2e46e269d889c6c8b92b41d8e6eaf)
(br 156
(gateNext 6 14 0x5c49286598b19496b6918ed83a2f1b0cf638c35694e142c757bdc768a97b9fb411ee63c24929ee5692254d447fa0e44d22f9)
(br 132
(gateNext 5 8 0x15a44d8e5e947a8bdc4dcc77bd8c97a6e30cf3a3951a9c6c33e373d)
(br 126
(gateNext 6 13 0x2bf53131afd84b2dc5472c33d2eaa119f4923a95977a395b4117a46d234da166592656d44122cf295311db518dd148319e5e867d4d3707)
(br 123
(gateNext 6 11 0x5ed1d2ef47186c911d8b95f488cfa3dd454828aa52e85a4a95a629197b510bd8c919988c34c62345)
(br 101
(gateNext 3 4 0x13d10e8bae291)
(br 73
(gateNext 6 12 0x67be4b28ef8f8f9628c5a38f976d147cad433df3510ee40a44578e64752ba28674896aa919e545225a94b1725e4be8a30d225aa863e68e4be2e97)
(gateNext 7 12 0x3b51f1db4723a97142a70c98f87cb1e8e9ea6cf3282c523e56d1f619e62d67a2f4cf20e9b3ce8e1e71162dd4b2ab66491f5688fb3d1d4d8cf7988f2f45859e9b5c489bce8f451114394e33d2e8b975515174d9457988cb3ca4a6cf3444f9a3a443192e4962e798f90f9a9a6c7b898bd7f8cf17d67a5e2351)))))))))))))
(br 129
(br 138
(br 139
(gateNext 5 6 0xd520e61cdc8da6f3111b9ba4c4f9ae2b66e35d273d)
(br 157
(gateNext 5 11 0x9b1ae57ad509292bf1828323641d4f4da9c53a9f6b1a6a7b145f95eed29e5fd2b29f134da6ec7)
(br 148
(gateNext 5 7 0x3b44092696ab4b8a2298ad443926768ed5aa8430eae9b88d32696a7)
(gateNext 7 16 0x12695abcc72fd0b2561ac7f47926c313e7b87f27ebe0fe8fb88a54497e2223cc9e34a632b42c77cbd134dd26b51267990d6191b30d0b5e44c5e72f2bf13b6863a99069b11b7986b44d26418abc6cb554c41b1c988fc799fd3651e17092de3f91b5dd2655e167b90653d4920d53256934da1c4f97e1c45adb47d0c6914d9514a8b8abc54a44c9192bf50bb451e362af1b4bc9bdc50ea7))))
(br 98
(gateNext 7 14 0x30c419f2931e657a2e8397e9f11e76a265f906a91a6949867c8919da9c409263e63263ab4a78634ed3e7990b8889f899137c92127e0e49656102f956876cc50658cb8c845396d2b3dd0b91a6c618f3232a79d9feaf8c33c62ea5)
(br 158
(gateNext 7 13 0x10d1fea0c2ca70ff53c8450c647694e7b97a42c46bccd329cbd256c318653a96d2c10a55691b76a566b9e70713e42cf74d9863dd5a4850679c8c499a635cbd3c54e619ee2f4a58c88ba9e221729f768a72d4ad94cc44a6424ee32f9)
(br 133
(gateNext 6 14 0x15716af314f3b45cbd0f149ddc06da1a4d7e22eaf3ccd32a5122055a252938c9de3b656c10bf79a762fca78b853b4d6a34d529497a17e8156cc453c8c46e6255e4641931287175f95e9b)
(gateNext 7 13 0xd31e72b50ca1a567cafcc3182698c398c4c84a4a8311b8b97a9d906a70c77c8bf529311e698a26da44d2b41a469b2422bc89a6cbf2e6be29cb92fcbd60921919472368723661af66230c878388da425fa56928c920e469b9d8af2629b262935e5078bbb45f8bd2fc64ab6626091b578b52b5197c8c32be0e24c9b09360b244db5c8dd1c8dab48315e69cecaba8e9b9ae9dbe54f29)))))
(br 99
(br 138
(gateNext 7 13 0x1e6af1e6bf2b5231ef2d3f44894290886a4d963dcf94d88d1230d485374c4f629ef3889fab5122ed22623e365487bc4e96918f646e6e3b4f3958f74ac2b50f234db0c446561eef36595a4acf3619db171e62b502888ad3ce6309)
(br 145
(gateNext 5 8 0x17af717ef31fecb09f848bd7fbb42f4cf4d8b5a5a56c313654612ad1fa89af71f)
(gateNext 7 16 0x8933c4dc6d69152475fa4bb2c4bd1b67a52f3095bcd9f111ee25ef36792f0921220d9f3b0674da96478f38da4e4945e89f15a8f46d36f71eb276792e24acf90927779fe13e9b0b9498ad4d8d523676cf84997131fe798c388a3232e429389f8f8afc7d3626c679eef389890ad42d6269b94890a6e76f90b57c8ad45c5ad2dee1e6f993a427892b30dfa44c4fbb465bdcc32d47bab61331)))
(br 147
(br 97
(gateNext 7 17 0x3049116a97236a508f5791f529271315e4ae36fd23e2bcc5295f31115a2fe36f71e7093c495bfc579972122a3f8af23c97678ad2bd0e4ad4b0d1137c9fe8894b48e1a2be37292b6959e233ca125d51112a8a9450cf61a32cbf94c5c8e9e695a52106a18faf4a9a561ef539b8499de362fccb869fea9)
(br 137
(gateNext 7 13 0xcf34c45da6b522e848d35aa94679e65a8f362a2ea913ebd0d3a790ba08d38bab419f69355614a51b798cf3b5a629ef319ed311579cae8a1eef342d174a4bd5a885bcc67b4e42af0f74a88f22262bdd523b57a868c57a879a5d312172334d152953ecb)
(br 145
(gateNext 5 12 0x14f5251543476cf485b4cf3196c533c3b47f33cf34fcdc79bdcbf)
(br 121
(gateNext 6 13 0x7d07d4fb3d3113ead23aa91e2a50de8ba5cb519e608c9a7e6e34d4a33ccb19ebd9893d578b977c245799645e629e92b4fa3e419df1516af912e27d6a2b58a27d4a22a41cad5e424cb1aeb545d5311)
(gateNext 7 13 0x12b2c6bf17e9f11b25c4ac554257c33c5c85af4bf4f91f3dd0b12f17549092d4832f54acb33c678c142d524254a42d5a46c8dd7d6a19f0b35d5e1964259f0b19e85c347ba171516b11b88ed948ef3dc8da7c85d8e2ed30630c68bc6cd74a5261deaba6e90c2494be44ad1f111ef0d6994f85d2c7b8bf4189f2bc57ad47ba1aa53e44fc5477c5da73b)))))
(br 165
(br 133
(gateNext 7 19 0x15e5386b8c1454adc4d02af25c35d5eb7aa5265ec5c4851b799da1e6af8994e1a6d7c797a9f3fc35cf6cf04ac5da70716f4f91b3dd2691afc5392e34d9e3cd4a34e0e770af454a541c978ba761cd7a3b8d759c7ba7c53d8d9e45c53c86af8987ba7e469b19e839fe5f9275312e46c84c4d23246532fd36ef)
(br 156
(gateNext 7 18 0x2af093d4f93f47ec5c4d98645ccb34d534ad4a498c3578af7c8bd4f8451c4c1212f5545521871356889af4ad54c9f53bdc8699e8d91a1e684abca7244b5102efb890da899643443503715448d618cfa98f953d0760a431518246e2a46e3a8b972928f97a947909e2c521a22efd778ef3baa23bd829094f305f229d7b291fa849ea7fa0eed)
(br 169
(gateNext 6 13 0x77c6c7c987133dd371872358cd72272b2564ae2a8392b97895b4c95b2ca22272b35d9f5f12b65992bd2e6484f78985abe62a8891586ca4aa9a73b)
(br 182
(gateNext 7 14 0x69bcd711a68d8b4c26f27ca5a28b13112bdc26cacf0ee8b941306f29b8f35e6e22b71748ec61870d3e5374c52f48c9f64bdc33e3646e4a9d9099891b97d1c8b91b83a7646d079b9f27f91791cf469a3626f09898817c9fe6191b48a4a83bb44f97145d313bdaa619173e4f79b8f9187115a68a0d61b15)
(br 77
(gateNext 6 13 0x30cf1197091ee69c3484ae4f90f78dc448babc67993071da7b9217a87bbb68a46cf7968895461a84c4c3e62634e0ec51aa8686aabe266597e43587150ef8d95a7b9ea88911869f329)
(br 97
(gateNext 7 15 0xcb15e7f909478d356c4c65c6c4b8811a4577ba1247a5a63d378d91b17a697f943979dd231ee2869712f2334d4e4787bca6263ce6e3dcf365c5c46c5a44cff629da968af222f924c3fbf52f3b62a3c59f2b0d2539093fd5eef)
(br 137
(gateNext 7 11 0x1ae1a51e77abc8d9ee9f1eec51722b59e2e51a25c8d8d68d5383db2433d936745c67cad5e29c7b528d521a7b9ec8f4fb4c1a5ee3dd2e2f4d753879a3ede25d3ecb10967921948f73f96a628b58a831bdcafc6c7cca494c5d9693)
(br 145
(gateNext 5 11 0x1a435c5c53ca4c5cec7694e1fa979e8d3b489f5cb2c69bcc83b14bf20e46c6a95b3cf7)
(br 161
(gateNext 4 7 0x17148bdc7bcf48bb1453ca488a0e2fe12f3)
(br 177
(gateNext 5 10 0x9bc5c9bc6c9b9ecd30e6cb3bc8bcec24e36ff1ee18d294991545da72b)
(br 185
(gateNext 6 12 0x236cf20e41d3d8b8d46922e84bb48dca45be373b2222a612f30734998a19dfecb11b29d074bda679c844a95295a1a4f9f22bc4ad5e692563dd2495a55e61fb172fd964accb1963dbcddf15)
(gateNext 7 16 0x18d1f2b33ca709f65a37175ac4b11b8ab5c12e3645e12a3a567c8fd45e2a19717b59154a61aef236959de3154a7b92b34cdc2bdde7b12b8b9ef2f1de2bccb33e2f3b18a18b1719f2b2d55e1dec90698b9ad4f072361df091a857c3465c2495cbd3b257377b849b5c6a8d483a564357f4921a95236ef32c4456b458a84ac44f93bc8ac365214f959ea9bc4469c1d8af3))))))))))))
(br 137
(br 138
(gateNext 7 14 0xc518624636869aaa719e182d353a943dd4e93256a98a762a6c34d4e9f0a97b9de3ccd360a16a10c364a6e85ab4b3a5659ede3b4c37b895b0c76a6cf38d90790abca88d530c86abcd7af846a3e5221b511ef3148676b516a988814f9515098309)
(br 132
(gateNext 5 7 0x3bced0af76cdd0d1da544ed90c6ca3aa296840a255a9cbdc76a36b5)
(br 150
(gateNext 6 13 0x3db0c5ed5a30dee3dd529db4d1b15e8d93e7697a5c8c5548f3a0d146192676ad441e3721172568c33d5021a6f5436a25a454c76823de2290a6c2d5eecb)
(br 144
(gateNext 6 10 0x30caf91f3fd86799de972a679abc4bc1c4f91f33d2e3cd07579de9b08aa7a168ba46be8f933e6e32d1b9485746e76d3)
(br 141
(gateNext 7 14 0x4f1acbda0e95abc76a5c29ef623d6a3e68a29ee229c8f678bcbe6523dd7ac319e25697619ae35bcc6795b51c86ad462ceda69f28a5a8206bef9768cf838ed948f9252ad4749f5391154488e3c88bd58a33d7b47dee2e469a9cc519ead19ef71a661aa5229b282928465f2cf618516b633e5eaf4da4c7b92560a6213e637c8f927d8a4c6764c652cb)
(gateNext 6 10 0x95e348699e1ed5e4da3c65986ff11f5312b4795e61cdc5a94e4acf34a55e2058630c5acad1f868f330d7b450f64d8a9d6d8642d260b69118b69658a09825ba291715a9f2a5a739))))))
(br 145
(br 65
(gateNext 2 2 0x11517f0b)
(br 123
(gateNext 5 7 0xc34ac46cf6bf24a0b6a769ced0b22e69a364ae162fcc64e5869b)
(br 105
(gateNext 7 15 0x27c77c5477c1d0b42460c8464cec77a13171230d1fa6190241c3794ec14391b8ba122461a315f2455093e4c59d9e6a508753a4a4acc929c873162eb923e62891254d75394214eef52853c353e848a785ad4618ef27d417e8c329e2a3f48125e2e45c9f9c8819695b45612ad22a6191bab9155a8f5768cf8590bb4917488c533e8a4ed0b32cf53ce424250b9ca3e3e5073165aa9)
(gateNext 5 9 0x13e2d4b9768ed4bd2ecb136f331484b3c16eb64a4cf19ead2f6a69b8972fe2ec3))))
(br 157
(br 123
(gateNext 6 11 0x95c5465bb42fe2a46e8632da6b511f69a7c859a7251378e9ff0921627da67fa9c29da65a59647a3696c5c9ca5629c9f69a126795f53)
(gateNext 7 15 0x83d5c2fd4a3be3acb18af317e32e2a54dda13ecb6299e67286838a741885a6c67c243be174f495e6af1734363629d2523709236a94861642e524dc409e2869530b4acf99e853bf50b4adda434989db1b3c48da1aa50a77ec863e4858a2bd0d8c94f216b5424ed09f8dcdca7a1b1f8a83f5df1b13f371fab91fb0d26f15136af21a6591f7798a6aa9485bc62ed3))
(br 123
(br 94
(gateNext 6 11 0x9b09765cac85a563f5871d3249f16a25ccf2b6b52051f4d8cf4251e19f0d548cf4fbcc32de64f8a1c6c61cbd1f4da56a5)
(br 79
(gateNext 5 10 0x4351719e20ca7698d349c2d5f2564d89597d7e50d5e2fd068499e23b2b9298b21e6ef3)
(br 84
(gateNext 6 10 0x40ab539475372c657d178d91795aa6cb19e8bb4c4d9965f9070b15e47ccb19ebf1ab2b16aa58685fc7c7b51d2b4792b8d8b49de6ef3)
(gateNext 7 12 0x47a0449a1a186834aabccb08db0d2aa711757846a36af30d2a3ba6cd312b32486c5464a4c95cc52ab510642cd34094e3cd0b1a7174ad2a30d114dab479a161e6c332d0295951286788cb8d8af95a5461936818ba945691f79a56699da1124891af312288a1cff5a8cb57d4e23ec33cd671e72b33e8634cf332ca9a9e52f9))))
(br 121
(br 138
(gateNext 7 14 0xd309b57a1a2bd4281236951a6a90938da7c6095e9732c4354a4395e23c898d83fb4d2ec310da890d8d91bab88dc36c64367a34e223551b8591146d212468a2352eb5046a4d5e18d4229eaf4a95a548ef678af2d47f29e734f8af4b8af21a8911e731fc57a5d8646d11969f43bc17636af4b6ae46d6ab48fe46e8f09)
(gateNext 7 16 0x10b25e27e16d30a3c259e4258213661849bbe175bab96a0bb09989577c90b33d231b2164dd0b444f98d93d5785cc2e87212228b96a2d5f2c521a47c3eb14cf8d90b90d148da3e4851b859218391b7ca124248fc6e8e495093e6a262ce45a8898d90d2bd9e6291b2be224be132d25a8d92a778b9909215a9f245e1b29))
(br 139
(br 97
(gateNext 6 10 0x4b48dd4434d9f3d18a3267b6f27a2b707958fe77c551f2b61fb1b4e6562be87291e2454cf24e36a18af29e52474b69723acb)
(gateNext 7 14 0x6794f46d5e7347d6f06714a609525d2b660b148dac7152864357a4c21aa73b453bc51fa796725b5761d3195883a56cf2632931484bb50b8d88f9272b4254faf8fd17384c6e5e04f8d8fea74ac42e0e6b9518aabc84a36868bbc6d157ea7e6e4550d2ae95c2ec6d30ce21d2e1cdea27c778c53d52e931ccbfa1849ad453a7ca9315a6cb))
(br 94
(gateNext 5 9 0x1434ac1df5739a8e50c29ce6c11da85a564fcc453a95961fb1d20e3fe56ed15e4ba9c5ac7d871b)
(br 148
(gateNext 7 17 0xed2f665bfc65c2d110cb12a7c95f2b1f3632bf472b492b263685bf45a8fd46dde888fd7cd14ab8c17cce47ccb48395730dde1872b7c8ef65c5450cc935e362555e32d6a32d7232cd35090750d1132d154dc848a9a70d)
(br 184
(gateNext 7 14 0x10b16d67b4c8da2ab3a0e42ced41ee72b1da85d0c41c6b9eaa2c6da685d1c8a895b3c33e0e1da63aba8e3b656a98d91b0a98dc1d11a29e219f1b86b0ca18cb21633d87578d90b698cfa3d8c32cc38dbfc3d50d57ced19f0719ec38d886a171b1a6f132e8a34c27b3c5799f0b41cc3217513fe121971bb1885c6d0d58c85c248db2e2b37)
(br 133
(gateNext 6 11 0x242934ac7727c4fa56d31a70d09f69aa427da71126c47ce6958af13753a7d2b14f1523f2123e8114f092a5a6cf)
(br 101
(gateNext 5 10 0x895a8a71cd4a1ff1fc98b58a8789fa7fc7c5a94e7fbb44498a53d44c30d331d1ebf1b)
(br 97
(gateNext 7 15 0x10e6790729e722b63a14e632b5222b5365288724c41d9f1d15f839fa40a227fa4457ccf2bf5983a127fce55257c679529117b53c74af2b52a57c53ab43c59f1d14e9186c6c2bef910e67d455d3c4ff3f4ed2be679fe7eaa63633cf1a287c9db1b55cf12bcc59c90720e5695e629ea7fc6cf19688712643b4c8399eaf1fc549cc46d0e971a667c362b2b)
(gateNext 7 15 0x15f47c8fc1cf520f310fd8fd144bddf551de5fc8fa0f534bebead11f86a13390b977c744f8b2b3dde33e0e21a84adacf9ed5cada3e496bf471dad708ea9d9e3390e3d91e6b8877787b56c39dcd1f15e9335d3e29caf2b47613cef372be679da46c8fa375f4456a92a0f2b))))))))))))))))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem nextBlock07 : ClosedState 218 (0x2000000000000000000000200180040000000000400000000000000, 0x860000000007f100000000200000000000000000) :=
(br 82
(br 136
(gateNext 7 14 0x53d4916e62cf49ba930d216b526e52537a2bb4a09da9528b1327b092d25067b6d18b1727a7b876afd0e177453f9451fd6e2dd1efb21a649226289edc53e214bb244979fcee2829b25f0d424ed4aa9c5f96e6b8b5478fb568b5538a72d454cc53e648ab2ed2b15)
(br 132
(gateNext 6 13 0x17b3d1da951557692f8690d9190d3fa6c98a1a16b55769dc9e9da0a2bd3c54e89076cf68e8f0c15390d4da7c5a66246d47153ccad)
(br 138
(gateNext 6 13 0x4dd511373b0ef2049f76cc4ca89b0dc5fcc48912a8f768915a89dbb4de3e62e4b0a3cc5da4c5324e9318b96aa30b79ba2e26cab9dbec609033d)
(br 133
(gateNext 6 10 0x2aabf21aad2629b1a6952362d33d90aeaaabb446646486624f5699d9239b84ec84eea71e23c64298ad47e9db170ed9094186a3299)
(br 134
(gateNext 5 8 0x1c5232a248d3da091b64aeca8a82f70bba0a4ca09329d)
(gateNext 7 13 0x1028da6c9527a2833d5f9454a824c6cf14daec1467ac5169288ca4c96a78a4c4d97e9d28246cff9e93d5591b3feaa2468a5053a78a9ca8b24a88a88f3450e35576921052f945cf162921b292128a8da2eed11b90a9c2adf2931f2c59e838d15ef3104dbdd8628236cf49e9dd4e2ae2e29d457d8a7244f14c9454f498a9c4dc5d77498f70c17ccf53a3058b19))))))
(br 68
(br 83
(gateNext 6 13 0xd328c5198624a2630cae41a7627da65b0a31b873499ee429ec35ce6698bdb491a2fc2d9a6372b93d788c9518b7879ee9b0e647bec43476434928a8f14c53b949f24f5febb)
(br 81
(gateNext 6 14 0x5e62b29252b51658a9f5174244a62a8d22afb02da557649a645f9323e9135abe420d7e5712d5f89695d6e498c7849822fd1eed1de4185bc55370b)
(gateNext 7 17 0x5ba4c4f57e638b54693d45490c1c2d67b0b18729778ef2a45a952ed388d50677789137adcbd4a84bd6f151db0f06ad31530d89a6c7798e1b49524d6e990379b44ab5d1317efb3bd26ad1524c8bd266124c469aa5da132ad7da0c19cc72fd262a5062d90a5d9227712a5d8bd30c38ad5363b522871022050d7b98a102ad7c8f97697a8f11584877aed322ecfa628bd8589b8b863a6cbd1adda9f)))
(br 126
(br 133
(gateNext 6 14 0x1293052317ea9132409524fab44f9f42aca35f9ae699ac629952b17e712527710e4f91a2a4774ca0c53e624a68695a6c2b6523b94f48d3695)
(br 73
(gateNext 7 17 0x4a5412152117e53a44485f2a92364851576941454fa7da0471115769217c915a78e28d2423e5155a8f278a644d95a3e54ec927b2729ea094130e5211ef910aff4c87d4f91a45593192527c9492f9763889f419214a9217791b539374a62a7b252779da4a87b478ab53915465370f1aea79378da4e7dc5d0d)
(br 83
(gateNext 7 11 0x38be494a44bd2aea9132c91763e54654907488344a52a2550e769923e4c913e7748b0426e468d8c13e94f8b8ab9b86d3e676d30ee369825523646d29559432fd3650d0650cfe30552305a65d53d5b62e79)
(br 63
(gateNext 6 12 0x132ab1365d8b74a8b72e93e671564d8f94f90756b4c1c556569deb690e265061f4835d915518bb455365510669855db5364fa1a79)
(gateNext 7 13 0x28c4a5de484e22db21a494f35a6c5a8b5276a38aa3c264a98aa4e90a0c839518aa42951065f841a65364397a1c4ef429822369b489154a4f910f234a8993b53ebb16a5b952419294a88315695525364dd3ec5129568ed5b952558ed2e945455f646e82242ed15576aed154f8bb1da4cc6ca9152795a8953b57b31)))))
(br 138
(br 83
(gateNext 7 14 0xa3bb4a9a963b54ba2877bb68f29132769214a52b3b132488ed4acdc4ca524a426e0e351852a0d5df2f12a6497e8d17ea9276a795a4a5369793b54be454a8e4dd273d16a8d8c94e91e558ad9485bc1d2b1128e918ab4466e26e2e26e769f)
(br 74
(gateNext 6 14 0x2dc5ba345b9e46511a7b18e5113651ca4559f641cfb5bc4451be476a0ec92622de22ad0ed4d8ed838d64f9de144fa6b911848ef7daec51a524fb045d99294a1319)
(br 71
(gateNext 5 9 0x1db3116f1107f56a048896e9f0fe31a1eab16a2adee2dcfe4e8da9115a48b046093aa3)
(br 137
(gateNext 4 6 0x10f3bc9f0c3949fc5693b2f1865b93eed)
(br 107
(gateNext 4 8 0xa7b54f93bd2915277ad44f91b51cdc83)
(br 65
(gateNext 5 8 0x1deb7156fb18e9f16ea31f6a92127da1e77a52ad16e55946bf)
(gateNext 7 14 0x2dc2053aa30e24e9fc3f8ef0a8ef1f8e28d0ed55a1c769f22ee228ba7c3e9324f94f518b728ce2930fe499763b444553492f8bf2d4a33885f1c51a5245f8c6714885dd26562ecbf45c7d4253a17c8127d6e2dca4bb52925e94cc5de9b2224f5074b4b596b2ba4881445079b89b17ea797c4d4ae62778ef60ab4399462750e2dd267792b17e918fe71246ef263170df3b4d95a3be6efb)))))))
(br 133
(gateNext 7 16 0x5bd1446e22bb2329b2d683232ab10e648ed468bb4f488adcbf2342476b044c4be24721c58a2c8d06baaf49ea628baef2913e539454a4a2c45363c48149945359453b506555453995151509519296b94f3b4ab8ce9b236a3426463b5826d05f5d820aec4aaac5dab54e4dcef3fd063589f3b477adcee27ced14f9eaad366997555498ad45aa65ae7b27a76a5284b54a795753d361ed3255d06275470d)
(br 83
(br 61
(gateNext 6 11 0x3fca31820b7872f87e3054646d457793748c91aed3e371565d8e686bdca58ab274e6305465d8d742c3c9e93686921434aa48d3a2ee1250dee7f)
(br 134
(gateNext 5 9 0x14f4d955419a661cf4779872925e4bd239e97994c1cf7)
(br 132
(gateNext 3 4 0x48caaaca2d4db3d)
(br 148
(gateNext 6 12 0x4c4c11318d93158d7620f315584dc1ef73d12f3b60e485deb391b89877c6e622fd19a0883bb6874517e304f916b219e8a3be68b3b2624c5639ea8b4b)
(gateNext 7 15 0x11345c76c6c46ced3048bc1c51be47ca747cb4e7a3e42d5f2d33c49d5068a4c5924bc76a7a42c6c7c9da9d5dc8453e461858a234a09f22364f919523e51b551567fb1490d167b191219e9317d931a59214c4d625ed327a79275363e52f8d8d3369453ec8da8c69d2e462dc978a7c8e7a76a648723683dc4ab157315dc4497a46b3a9e89a2e9d88dbe66ef7)))))
(br 98
(br 140
(gateNext 4 6 0x9bbe52116e9528e9e9452fe22a926f71)
(br 148
(gateNext 5 10 0x41c2e60e9b1f25aaac90a4c555da9520ead15176cc447b04aaa7b17)
(gateNext 7 15 0x97d1446e8a0ac679ec84790b73f85bc453626d224b52a4b51e177214fc1c3e53ec11da41e226d09eaab217c855c448f25a9f46d3b839ec5d8c72d536568ed0b59ec452d4f9863ed6f230f94b5da136ed2232d222935a855bb4768d496d4e9e172ed2d45cd3cef9e8ed618ed2233d30e2f3116a15698bb642be8918ec7fa62369a73d8893d4c6ca8d27af1)))
(br 96
(gateNext 6 11 0x1291bcc30a376a3cb7c5c3b65279a423b4de931dafb08f5197709172948bb283290fb0f9ed949495a187299e9da850c3425765493e95)
(br 152
(br 93
(gateNext 7 18 0x20cad16eb51727b28228699408fe8493ba796a3ea6c8729e77b0c40946bd0b94c8b5618b55e9ae56a1431d32ab22290893c4496c3d197c8f62b4da931554da5a3790f5b9466ba445c96e48cfe519297794355a1e951221da9b5c89a778f93b52a5e89b88840a6d0e9f)
(gateNext 7 13 0x3c4889f2a7d947ca147cad4a39924668278aa2a7d142e6225bcf45558e5556a4ac47d1d565545faac831569349d321f35525b452d47b518c7544bd1568d49c5fa4c50d367f3bd3e4443ee23455556e515551724ca7c90ade7aed2369192b46c2e636b1bb68a45ced2f67a2cb4327ab749d6b29))
(br 73
(gateNext 6 12 0x18b242888c787d155528244c2aafe228bbdc44d364857e61946b095b2917e8d9ae51d1128b29959117daec2fc9097e291e532378ab3e9217da2e61cf441ada89a6e2ed2b19)
(br 61
(gateNext 7 14 0xf90be1dec720e871a69f18e61956839fcb74d87f2acb72f47ca5b554a923418d331c3fadd1eed2362e5ae244b93b83ccbf073e887c1d0646ddebb0bb7f98e41d3e3e51e6b0c37d8c730cbb27aad7ca1af7)
(br 54
(gateNext 7 14 0x95123948998c929889079e842cf4b77688cd15ee53cc33de1a9b15a4f8a9769457ba1c4a53626dee86a3c9ea8a2edf68324648cae2fcd627b1b51576a30308d53641c379866713e4d9e4439557648dee3ddf67f)
(br 123
(gateNext 6 12 0x12d4dd2b0839ba5651095afc899bd36514fe4ad0e4ac9bc451722f194f92b2fe7a50c88d04f341855cdc5f47be50d)
(br 93
(br 74
(gateNext 6 11 0x12b4a4ed53d1b136a7cbc4c9db3b1569f097c254f4ee0e2dcd39592b41d061372f7d89f8cc8c3b50e19cfe3b53ef9)
(gateNext 7 15 0x16d2e45ca8c9127c53d3626cfe55d064f97c5c94f3b5025f9234f9de5e90f50ced264bf46cef2469f9e911958b5264ed9d840c449dc3c910ff215465f0717e46ca8c1c4ecac83c3d362425f27c559467128a7f17f27a185fa64bd9e8912e4ee6b95a216322749b214ad09d91a8d06f90ff958a328987102ed2660e27ab92b45faacbd7c907619df29))
(gateNext 7 15 0x3e46f20e9ec5c2190231c572aa4390ca39867f7c87c9215fa6cd328c94a42c391921b491b2522e54996881aabe68217d071471da6ca31a691a0e5196e5fd16222474710a572aa969fc7d1525ca8c96a34548ee910ce41cab96a54a230c5f85f4781a99c6397d36f90ab96c1c5f87d4d944d641e121865ea565f8ab41a6c5aa348397e992dc5fa8c2f5f25ba7e7aed)))))))))))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem nextBlock08 : ClosedState 218 (0x2000000000000000000000000180040000000000400000000000000, 0x860000020007f100000000200000000000000000) :=
(br 99
(br 68
(br 86
(gateNext 5 8 0x12312e4ca0c4ba1c78a3c9f1de848f9455f6504f18b8513ea8c2557667a2a7b)
(br 79
(gateNext 5 9 0x16c932f465bb432d46991e29092abb1525e9323b643090cb5d9da6f1525186b4b9e2355227d)
(br 74
(gateNext 6 12 0x7fa6476c5451c3428d871314154c6c19e2a22ab7899137bbec76c5c6196e6f0a6619e42dcbb6a8a376854d6e3a8ac24bd)
(br 72
(gateNext 5 9 0xf932494c4c5a953170c654a4315354518c3548a99b8de8bc74549b45b9530d)
(gateNext 7 17 0x2edfa879318aa1a3bad44542992ea965c5c5e9aa6791b091520a2cb4d90d789f484846ad536ed0e2908fd4544dc750d5ba644d8bd1a8cb938b5468a941897678ef130b54b8a9c5477c25170a65ac4d36fb06a5b8ef2ddf6b491a2a47e54e5e3e59ec306d468ee265f67c89b12e813c50d21a715ba3c1f31545c8dc3532102d55483719d762a59e33d865b91ea3)))))
(br 138
(br 95
(gateNext 7 14 0x1326495a28e6e418aaa64931445aa34c938d444c883548fb3f8992d51a93c4456952324e252623171465a91154899568f72a62e64cc45a9523ccfb4ec840a451549de4464e36a045a9f624ca34689b549233f8a3938a32d5de91)
(br 136
(gateNext 6 12 0x152651448d1328325646cbba99063ed2b918fb5b8fb51a6c958f35cca37d895aa62e26d3211b4984a54328a94dad44f9361356a51a3c919e6518ab28d36ad)
(br 148
(gateNext 5 10 0x3bc48a5a5193ab7192ad12a8d2631709ba7aac4d95ab5)
(br 86
(gateNext 5 7 0x968ca810a24094930b247e8a2196e24de631d272aabe469)
(br 74
(gateNext 5 8 0x3dc7ba5afb48c49a471b14639a473b13a51b24409ee3dd224d93a84a431d)
(gateNext 7 16 0x7f2ac6a9eca321c6aa4c2c9f28d0b7488ca549f4425523b53a834740f93b4e3512e2814c46ac85520e2ed102f916f231f27dc853a1137c9aa618a97d8c9af8a977dcd2248d731571330c5546838bec930e28316ad50e2f916e8d21ac90ab214c8550ee3a354ef106991969123443a7465c3d469b1921bd224083906121a649f1227b1b4975a9468f))))))
(br 61
(gateNext 7 16 0xcb1fe8daac65a4c8da8c919764b90f98a423dd2d628f38d84bb2d26b52227f87bb2cbb262ef8792333de2222f31070d33c931e69d28e4e3fcf39082fbcc9b136a38d841aedfa9924633e364ddee485fe28dfafb129658cf4d91e3b5de2832933c679ee99868f746c4ca8c7baac28e36677e8f943dfe7d9f44d867a6e36988f79191ec31967693e33e6e3dc9b3f9434987db3d3a1f6cf478f75d94733ddf09)
(br 54
(gateNext 7 13 0x30c54a8d5132498a64a0a7c476623f6724752278c5c7ba3a7a99f1323e8e856c7456a56463152eff1968b96a56906768bb3b54646ccb1fa94a65131dab54dc3c3dc6595a3e53625de2990c57c9e24bad43de62fba28a2d263b110995193e3dd365452a5491133cf21363533d26444794b9513dd230d172569314a8ee48d1d3bd0d4d84db3cfe2a5263b52f09)
(br 148
(gateNext 7 12 0x4d984aa89b186429908279146568ad4ea044e9563b53651a447b8f93f61e768ef8d94f8887ed04a0a761b232268d941868915a8992d451bb4ad7c8ed1049d192ad91a5c32d1b15713499025554626ca3918ed2d49d4b8ab28d5b171f24791343646c323a514f7899232d5fa1329b1e74f1fab545e1e3ce2331)
(br 75
(br 71
(gateNext 4 7 0x30ca32b467bec33df66b19e6193b1b146f3)
(br 86
(gateNext 4 6 0xc506e790bb41a644c9a4c91329d)
(br 59
(gateNext 5 10 0x24c9d12b76a264e8c33e840c6e12274ed7da6c18876cc612952365d906c5)
(gateNext 7 13 0x4eaec7abb4329262053a7d0fa4c952831da618c33b461c7e368993a3e4ed45cf1146fd3e8cf152ed19e76c6e122a4fd23717222911527919f097da6c275da30cf217c9d8b8de26cf53f5f628cc38d876b2c91c6cf344c4dbec76bbe1295196898ff3ec7f90e5a4ac9b3d4aa26cab3c89b1267d264fb8db14558f528ce22ecc54899244c55a441b9e5366b))))
(br 142
(gateNext 7 13 0x2644d972411563114437bc47f94555642f91fe76a1e84876a0c2edda9b909e22dca923d87232ca6294976896b3d1f3ddf61db2d4bd1fb58cf84c44a49f267a425c91a2058b391365593a314a9c68ed518ed33cde0cb23469e2156cf8b8a961a44b88997d97a7990f7b9758f8ed618f73b4c528d043dc8dbe5327d99e58d21a78cf619da46d2d2930f88887b162f31)
(br 136
(gateNext 7 14 0x1ef450557b8cb87cb45dc9ca397647e272f21e8b88daaca39b879cb656978a32ee4ecf0f9a29453ed0653d1332d0f1db094d94733c4fbb4f742496bed2b47d7629ebb172b5868cf3b5472324679867d15f67aa2e1f6f75ad2d4ad172daed3ccf58d94f1f32d4ad1f3d61e3d64e33e1331)
(br 132
(gateNext 5 9 0xed15576a6d0d11335489c8c89a64fb4d965478a4a055acf)
(br 139
(gateNext 6 10 0x9ba3ef93c47b92d49aab0d2a27a8f9aac84555ea7b8aabb5f6899e24b61e506eb311eeaa93176a422a3557e8fd33d5b39)
(br 135
(gateNext 6 12 0x4348f98af933c67862be642ed096a8af9a08f93b6424352278a64868c53b5f2679bc96a427692191ad49cbf47c88f98af94acf1a09233147cbde9e53cbb7e8cb44c732ac89a4d6a3f59f31)
(gateNext 7 11 0x3dc3ed9f211e3311f3270cb8f8f33e490cbd9e242bb078a65774115ac30f14dad6470d0f57c8b0937a0be61a262909214c532f97e90d3244db3e762d4fd30cf5978a32ec7ac84c33f5fe136fd30f0d0dea333c47b0e471b1962d49f485faed))))))))))))
(br 139
(br 97
(br 147
(gateNext 6 10 0x65a8c95a267dab43bd5b0d19e23c7f1e55a95077518febf2f47ca3a86aa49e99e5f9463e62a434fea5)
(br 73
(gateNext 6 10 0x44c204cf1b1ded31158dc346991d8d8d386aa4539525a8a952bdc699467f11d548cb868fe97296699368491d47dee28cfe95)
(gateNext 7 13 0xa32968da9cc519ccf14ef721a8d88fa9c8f4a9dec91a66787ca8d12648ab33dee811294d85b7b915519f63dd567f11b548a95a8c953864a9ca98a8c919294a461a3dccf55a5c51a2a25d1528c62a248aa5555bec744b91d908d3848a728cfe19f3d8d91f4c523153389933d46ca0cbdee4e44ab048dcc44755277a449bc862aa5)))
(br 73
(br 90
(gateNext 6 12 0x2fccb2aa8a9b432df219d223699244851c354a53da67707755c848d8f95c8f932cee51a2a4b912568d353aa4699da9f)
(br 98
(gateNext 6 13 0x2b4ab2366d15634cad409de5393e852829091b8e867c6cca43e3243e5a27e4ea90875589b478f153a4e4754a791a62e51b8ea22910fd43d565694a2a4ab8d8814f94e4b5e29712b699fcbf)
(br 82
(gateNext 5 12 0x304ad0f2608cb53a229f1ee6592e60a1e2b636539dc46df32118286aac3f58295156a9)
(br 74
(gateNext 5 11 0xa3156988d33f8cfab8f99091f51ae451a1ecb1b4891f66591d859ea2b62a19f553d636c1)
(gateNext 7 15 0x2045f8eec11a633cd318d0b4d93a868cb33deab92525597244e3e778cf24ebf1fc9723d022e4c11f2f53ba8c23c895f9b433cfe6b8d78792e2ad1b3ed0b518cf698c112d60a062a4554177ab45c8b91b5de28cee6591b60a9c489553e55a3e50b5c91b2b62a2e6223dcd353a7c368895563a1a9da3b490be50b1f2f55c860c755a889323e682a9)))))
(br 75
(gateNext 7 14 0x710a565a5442d363048911b76cc596bd09b1baac2959632d7afb0cf2a57a649f49919655855b4c64a8c6998d8232d5228df633e462ae26a72163894a4392243e229488f8bea9146772f5564fad47790d678ab6096aad1965a8ab6093a7d8e6798a364a3c4095246c6e32cde226ab4c89eb4cfa18df644d6a44cd33bca953852b2cb5236a723e46c5)
(br 63
(gateNext 7 17 0x16d0b2163b8ab96c769f19e254f747c3b93eb510278ab4a5698d77992d89833d7252b4d8a9b10226de63cc9d9ddee8794e1368183a86ab11355a3c55afc22ab52fcbd33d3655a8634c9b89864b3c25afe16a30ab255eefb17f27)
(br 71
(gateNext 7 16 0x3b446992cf076bf1de890cf3719ea72a6236a384a2228dfa182a34e87328d128f98a43d4e275eecb16a33d4678c4c5f94626d222f61ef31137b94628ec6315e63de1e3dca352aac7b9361dacb29d46fb)
(br 81
(br 83
(gateNext 6 13 0x90b4cc12ae69a7427aaf3909eabc5467c244291a19e4f91889649da3b4c97c827b3d222febf1b192770d33787c9bc739192242cef0f0ef69a1c8fa1f11)
(br 68
(gateNext 5 10 0x129324ed0be9ac40c55323989f3eafc4397e3b4eeb517efb0cf299f64a4faad)
(br 67
(gateNext 3 4 0x9b1970b15d1f)
(br 62
(gateNext 5 9 0x304bd1725fbb44f9326a8bf88a75410df291f2609dc4c5da94a830b)
(gateNext 7 15 0x18bb44a9aa34df288895242bd21ea527c96afcc1768ed23ebf1a6c9182ad4ea04294cf5f93e3b4de3255a2fd6a5ca142fce25c9924f8c92e490ac6bf17ead408a54c52a2fd830b0da838774e8ab85a6225583290de2b49b4e8ad4f89f4c9563392b1517a4d96a4f883c6c4dbccfb3f48daae359947dc9d7e2a4952f6168d23a2adda2fe3e3e4ee3e4ed9489d8a8bf33ca519315858ed12b0b1dd8291)))))
(br 125
(gateNext 5 9 0x558de33c4f5390e73077558cb5e8cb4a9434090e91bdd27)
(br 85
(gateNext 7 14 0x65e247bc748d8e255d8233e422e4cb255221cccb9891b34e161cccfa1895c6e1eed21e43d8a8a90f53d8f456161cd9e43ccf304ee5f89f13e3e4c4cf45439afdee8121a968cb3ce2a54d4398a0f111827c8f97bc4c3990e3cdee10e9b0e6a7136ad3cc799de1e4883cb152a3de26a5)
(br 83
(gateNext 7 12 0x46c2d9072973dab91b87877d5cd641d3727883cf439d2d1f23737858ef42d0d236f90b64ddac1ce7b579db4c1fac11f339475a6236d3262f587b2c6585eb2e720e6cb21ad39da46f711d1e28ece54b699eb13)
(br 67
(gateNext 5 11 0x1acf71df3b172cb1a6d72f4ad1e70b0c12d5a6878d68f9ee9f1ccbf)
(gateNext 7 14 0xd734c355a6cf1531f1a71506f398679ce1e89c2c8d9723f467c3cdec5196bf19e5f8cf4a90233d7a33cbd9c8b633bdc6792a2f5529d0ce7ba1e34d6a2a58a6b97a2e5e67721632dee67a26435a64a869aa58aa506793a6f1dcd7698cf4a96a34cd7428b53eab4878c1698ad678cf178b532e3e3b62632cd644dee44c305963bb4e162d5ae5f85cc2ce69f)))))))))))
(br 94
(br 147
(gateNext 7 17 0xed146283092335325b491fcf776b2c8d8a522451a469535e1237aec65cac515db1314690a1286c2c54889bb486c2d4627d767d11d849093ea1695bcc3053a7c8970eea322576525fa2f6a325e422fc89906774ad2152bec319467d8a3858978992179ad4519094651e5f8529028f679ee548a94391d46897448ed1eea51e4894a8a3948971dd76c3)
(br 97
(br 68
(gateNext 5 10 0x90c1cf7137291198dbfc53c7425d525dcb425e3640c345496a26cbb90831a6e1a46c24ef)
(gateNext 7 18 0x1c6368f14e46c18c778d8bb96a8c5d99cf738a1432aa45393632d133b97e478bb959fc830ed388f754a1c7b84da8c7bb2d524191e7d1361c54e305ee94a3432e368491b0a34dc8d653cc8dcbd9e26dee26ca34acfe7783b3bc8da94f75da0433ca760867a8c3f54ec11768112f2b19e738d8fe14ac11fdee2ec529ee818491b34a543dd4e41976528973dd2d4a9de79))
(br 125
(gateNext 7 14 0xa7146bf1478faac97b2c33c741372120487242899e94546c83d24f90de8fc86621372116f4dc6e5e26c3795aec8592146e629b9219d89b97a565ec5dd9d2b8ea274b2421dc8f8d921b18fa29d52484fd20d124c4fd3c884c6c5da372108390d8c909f502972824f69247656f723290a3a448a3c7e962550916e5bd37210beab225765bed22ed6a475ef2d)
(br 62
(br 90
(gateNext 5 10 0xbb83c8446e430b10b909ec5dca50925af919296cc42093d9895289)
(gateNext 7 14 0x29c6723643cf57691b67a8c8390630652baa1b0b1965d521859cc9094e7f156518ab2dd02484ed0e71b85a5c8dbcc909928d9560a250652a32ad024f8a744aecb898246d4e30682baa5a1034594bc4558ab4b982595523e5195390d3fbdc54a1a42cf54090d7b867a6d765049ebbc89c851228cbb1528996921768859da8125b21182611a52b09))
(br 90
(gateNext 7 15 0x2143b91e2ec7f0fe3ba8c8f29cf7429c4879ee26d2ea912e4790a7b12e9f0125372323c65a8c4d9ece2434ca34a1c988719ea5a8d11a309e4af8ae434e29490b2ec39976411c6620ed0b15cf34dd132fe4289)
(br 48
(gateNext 7 14 0x5da745d9468525a90bb487976799bc2750af721e790bb28d4e7689f7e9ef4f14637c6c2e5da8117665a16908b92a4793254e32cde8705db047a9e521182f726d4e4c5293d52176a5425a595061a2a5ea2090d1ea813b965153b2cc67a2a47f0fef53544da1cca121968e549262fd5452b0929616e1e7ba36306128d)
(br 132
(br 144
(gateNext 5 11 0x539445244b946654da6e26a0469146b911bb297d899fe9ba24409413b636899e64761695)
(gateNext 7 12 0x1eb3921a8e9e4a4b04528fd3bd825cd0486982a4aa42e6ca11f1b60aa214b1ba0a333d17252582304bba0cb42ee5a47dea54cb99ecc44c6363fd7626e5a0cb651fa95295de2ee1a8914a3c5136791244ccb4e96e799411473d2828e9daef858a97b886c8c77bcc77883379da9d1539ea3b0b1463fa16875d8ed23f0b25a86c4c29c755681))
(br 121
(gateNext 3 4 0x65bdc5baeca3)
(br 123
(gateNext 6 13 0x5047698c77474378289cc63354715388da9e3e18ceebb14e91a6c85996ab0717c88e94496bb5560e2a74d89f3b4f667c4c96a332b)
(br 55
(gateNext 6 9 0x3b453afc51a36465da1db1b43d121e61acb19e6588db3c5bbb476cb546418cb3fc4c3f90a29ccb3899246cf2434ef274ed4091b0498d9aa41a9d12bb)
(br 118
(gateNext 6 13 0x7ec643d4f927b518caeaa29c4c121e7eca43c8fd514958dcc451a1e42d0f7e92321f295da042edea2edfe20d3d8587ca6e260c52a4e5fb210aabe483a56363fe432d)
(gateNext 7 13 0x65c8c8313673073275318584eb264644aec7f9571830f33e163c5211834191a8c868bb43e162ee467f090b0529858c6176c115244d064697086b2e1e48d767909f5d9472fd464349b176f10e6fd1faf914aab1de9717e77a8e831b21e5588db3c60a371f518c155cff13))))))))))))
(br 84
(br 136
(br 134
(gateNext 5 7 0x46c3de824854e7d16e8da6485c9c9ea4246d263de4e3e65ab5)
(gateNext 7 17 0x32c4855665887398cb4bc6c8da425fbb48a88db15f29091a5fa647d9daa30659592b8c8b78a88abb51a7d1318d85b97e8d90a9c9e8ed41c53a5c69cbe422372b4bd313ce2a1a7213ce1eb5076be6364f4ed8793d51887a36f969891c863a79d04898ed8ea2a5a97e65c9c9199f0927a8abdc8d9a64564e87876c6cd332df241cd33ce42454fb2be9b5a9fe26ccb7ba132d))
(br 82
(br 72
(gateNext 5 6 0x554b54c5450c34abb4288c38d90d7b9a649d554e6331d)
(br 64
(gateNext 7 13 0x504290a29b1daa0c8476a2a618c57e88326df72b1ee144e30d062d0452f928209a513de3a848397ea1a7c9dc41a42848f4699da3ddf68489b28c7761a248e9e45190d1fa8abe51d305868496346cc13ddf665)
(gateNext 7 12 0x2d42fe32f91f28c8ed8ea72a4a12c127a85a1a21b1b7e860c64869fcb57b90d16b1f2661e3f50d236869c48db05398e89e8c5a2aab191fe186ff95c749d5264e4dc2d4e30d84d042ad86136b56b9413b4fb26476c252a304d3186711f6654dd8a2c6895f8fb3fc5fa750d938d318a67b0c61aac8f99efb264b535c33afe37211fa3de564f5457c89946c8dd063a2662b31)))
(br 147
(gateNext 7 13 0x21ab526519425211ae484d7698b9519f6ed22a86922678c51a67dcaee2608f342c5cbee431d18a6bbe4499da32e46b49234c9233069248546989f23b4f96bd043b50b51996216a3a0afc7d97e25e561f3154088ec566e84a4247c49a3f2b3bc629fd0923f213ddfe2b51d4861ac3)
(br 160
(br 152
(gateNext 5 10 0x46c5bd1b87a26f926f1d3543e63651d1fa29ab191df0b23709)
(br 123
(gateNext 5 10 0x12bb28514b88144895d94c30d21b1d1757ec650921a46d0f7c8f94485abe50f2d)
(gateNext 7 14 0x29ca2a1a1f2c5899e7211217c8f97698b2d11390bec86ce49ec2446e7a46d8a56d23a2983191218d876c6df24653286bf43bdda247219e8f98ca9223669bb4d595a1a3b4f93cc76aad458f890b144b9f31f1ed330f1de3555517295769098f890a5cd3628d521ec544c74306422429f16e9716e892acc2b052b8e85192e69c8d330b)))
(br 134
(gateNext 6 9 0x5c9842d4a271172811969927246d472d6f723671a8be4aa861d5430a646590a331d16a236618ab7fa4669d45f23de3a91)
(br 123
(gateNext 6 9 0xd326c772fc8a9618ea626aa645ba3e5fbecb09f44cad497a6e53e62314c39c8c334c8d9e89143e5af9)
(br 142
(gateNext 7 16 0x9b32cf3226ab21e4ed0b1830f52c60ce64221e4f21f697c90f8c860c851a4865aa32ae52cc32dcd590a623155697087b05f214d0726e42227213b890be53e20f3d85b4c265465592d3bd2e5c4c7c844cbcd2629cb94f85cc853a9c8613bc60a551b1b1f69092130da625cc32ac732fc9f1f69d8d89d3fcac61a1e7daea9590f4865a33c8ab2ca730c61bcc8d1f3398d862ce5a691)
(br 70
(gateNext 5 10 0xa7254c12426112128b54306365a972305a6f90a276c3c4aa648a9da5fa44484a365)
(br 76
(gateNext 6 15 0x1517cc5531069a04b57c9ab211f2fb296ff0d390c2c242f9699ab19146fd1ab091f66193e56921769aa1c56aa48fb41cd52d4fd3cc76bfe571b14e67869b15da6aa4433d8a1568cb15f26a95b0f)
(br 149
(gateNext 6 11 0x89b0cfb0c3678f9769aad3272a28cb7f8fb136c35965e55467956ed3547ebec30ddb45a3c6c698ed3fe363e62646dfa85ad45162a7f17133cb735cb9768ed34cb1c2d6b0f)
(br 64
(gateNext 5 9 0x25b21226d33f469cf48da467d8fa96c550f0c59097e1f3551e92145490cb4a220cf2ed242d5)
(br 135
(gateNext 6 12 0x9cbe469a3625ac576a126a869a9d6f2121331182305da7d22a7c8d59697198ad45c8f95a94e514ed6998a9107349)
(gateNext 7 17 0xfb051538b528ee25c52e2d7132123628d1b488726993914669c543fd6b452d25acf4899ff2d90bb424e3646e467faa651d4655e9613f1522b45555239d88cc6e5e484fe3152e33d15242a89cc3fe8e4ee2a91a8c46dfe83a4697246d39690728e6228cd39e9450b58ac6c699949d2aca29fc46d865a956a33fc41e372d9c83b6aa61c6c8d9874b1e5faf9)))))))))))))
(br 79
(br 90
(gateNext 7 15 0x28236c8410d330d176769ef2b144489db071418d8d5878ed8992185cc44ca5c908f33b52234c548a921245da8d2a2315e64adda96a127b895aee0e4ad2e525218a90b98c4490a94446864442e68b2116c875d946485e62367ba447ba661a2acbb8a848aec5dbdc48c565a3b6265b447a65a6f9149889154461a77911a094a446622c9311aa5cc44da34cbb11e61235f279)
(br 62
(br 68
(gateNext 3 5 0xc524297434f91f291)
(br 52
(gateNext 4 6 0x311761dc8488bc48f2da2752a628cf3e4feb9)
(br 124
(gateNext 5 11 0x19e1daab3992f1b17e628a340a2a672744cab45c97ef713aa714ed3)
(gateNext 7 16 0x96c4488c3469a9d09102242ed4352242c506373117f231aaf334ce61fa8117721246ef3397c4e8e6275723b531489ec466420f50232890bb5222461b151da8d89106755c44ed3bd764852b4361e3b4913fc1c24499659ae244559a721628b7315de56a5c5c92221ab9122953dd09889444aa828490d488ef24389465aa25455a44b976984485227894f16e5cc86222acc28d))))
(br 55
(gateNext 7 13 0x10f3e4a71727f11b908b78691b7c8ad62b4c1f2cb768ad8a96ea323665a127bbcc6b98a539465f8bf5c91b2dcbf52dde32c919965cd061b0b14a4c9f232dda32d2e7b9ac878f746cb62dcce6995a314fe9b0bf4c8b932820a644cbbc3cddf0b4d87cae47ca6446d3665bb4a626cb217291358a52e485bb4ee242a505f77a2a869aa994491d434a1be41ce42868f28509b24a2426da67f5389b22442a9e12bb)
(br 132
(gateNext 7 14 0xa1c8c25502282814c912d512e919718399f1d1124099e26572568b95ba0e8a84ed5582ef11f4a9822e63a304b9858994486aae491b4d36504d51831d0a4512254f21085c76428d1fa304bb3f5022ed123c9e215a81103418691f3b414576a72a69b90a946797633d365394b11)
(br 83
(br 63
(gateNext 4 8 0x28f211a70f17669dcd311a67905369bbcf7)
(gateNext 7 14 0x121304ef10ba19a6888a1c6df20f3232d71b3f469ce61a18cd377aec7fa0e4ddf28685fc85395d90746d0d919261831b6987cdccd30ed0d9d94324277c6c86b4c60bf493859cc1dec16997e3b51135577152c6558bb7f8d34391e5c88db4dde2ad41176ff3c469b54b7182b91a6a5908d33bd3a2dc7cc6c699e490a743be36b93994134c505771b236911e2a0a761b0f1565fa26499a64ed3723a8fd061af7))
(br 118
(br 133
(gateNext 6 10 0xa1bf42eccf151ef390cf271370f0918a9395c982ef22a2ed36919122ed826bc845b8c19094614dde931de3f5eebf)
(br 137
(gateNext 6 17 0x23a28ac52a70f5ccd595a42ab224d72dc5c9a67b3bc2e5f2a31827ca4c6596ea511b5c9966994a9b)
(gateNext 7 16 0xef48c5d9a7191ef11247072a665a222fcf791893aee9655a0f1513626cef0a677958b7698bb55c3c1fecb1f3075c91e698bb3b9ae4492d2e5152a73117741177114a8bb41c48c54779730f0bb7cc45361f25c8f53baed263fc5cbe4d75188711ec152c6c7f865918bb6995612abb8d91b43cb72253721)))
(br 136
(gateNext 7 13 0x49cf51e30f3fc87c1c989ee2ee5a3dd2d25b0f47c62bd6822ee9e1774593be4968b92ecbf7c862cb60e859697f8d37a8b97887caad1b2119632cbf28e9f1525a4f52b1e32d5d8435190b8d839938f746c2b4c25b28c6d246330d)
(gateNext 7 14 0x314f93bc5063aff41c5063a3fddf0b1317a8791565dcc5717c87caec5dc2dde262f948c3c7fa3a28295308822edf22ecb77785fdad23192865f8ff205f2236bb77bf43e5765b8813e6d7151f2282b92825caecc22ed2d2fde22aaf124e793dd1b8e87cafd1d2dd230d0a78bebb5f96e6b8cf2ee3e34d2a21e83aed3625c5dbe51d448d58a96b34c5d973418592b4b5131571b2370b34d8b21))))))))
(br 74
(br 97
(br 85
(gateNext 6 9 0x11b28c9bc3434d2f2b19e7312e479e48f8cf95a1a9114e3bbfc6791f6991d252a0c7e364752246dfe4761321)
(br 144
(gateNext 7 12 0x60ca4304bb51a0469c34539fc8688aaed82a51f62dca34089b94896b4e1a971462eca760bfc409fe3fd4a69a1a4cc9c1cd822252254d2e48dfe18c5326c279fe775187dcbd1341d375287795c6c3b5768e9e6506ab09)
(gateNext 7 14 0x4348a9f2a34ac6d0f97b8f78aa448694a959cc60976295ee7f9fc86a5a4ac95a05318aa5ca3a86988d3a09f62b6561a72b8e869cacf797bf424e564adfaa1a5a29dee790ef3e43f9e54a1fc5dbfd5a295a62edee3fd6e34d5186c9ca094a14b41455317798309129a98bb1831f2a68f5189893d4a5ed5a224473b89312e9b8e2a5958a72ec7314552a5c6d19f1d869434a47d4dd2d14f0d4ad231b)))
(br 132
(gateNext 7 16 0x3dc48c51d45762b5ee50512d524c36912994542de6283bbc355763b52e8f8b78385bc8d078e8ed1124caec875392721216c10b990a3498a0e8aaac91aaa8ea2a0e2bb1db3142d15779825050b3b4fd90a9476a5b11)
(br 62
(br 134
(gateNext 5 10 0x2ecc90e2a713b4129f153e464946970fe25cf75ba6c5ba6496a52a2a2aa09f2ab)
(gateNext 7 15 0x96a747aa8aab10788a6c64a526094f96c64b2bec7abb45da163d69e7d9da4b58a29c96c7d0b25b29838ed988c91464eadcd7062ab1cc89b4d2e27483ca48d3d583210ab5c8c9538ab4b8ab4d92d51be432cee2eca64a60e242b74d8f95047cc1ca0a6e5a76bbc4c6ea958bb5594190bf45189d4b9323f8997b9a62aced233211daef5d92b609f315))
(br 85
(gateNext 7 12 0x33aec409cc2d9461e61f11091948717ca9c5c84b6a29125aa4c3c0bbf656ed21a9589b5c99647d6e3e5e66114e5151d3ca524a52e19e7912e4461e39bb656c510f6b8834c94e798538f9117f91517d070cf313fc48a5d6e1c499628675cc8467a3e4ae2a7e8bb1f2126831f256ff28c8f32e3633deefb)
(br 125
(gateNext 7 15 0x32c464ce49c833556e42d1b224ee33d2218d4e46c9343aec3059659cef1832748c4b5febb90a8c5d8cf4d9215288daed4e959cc7f8cb93927519153993a7f2563e52b8a94e32d2b8d8b8add1b33c40a74a790a5ca0982484ed8d91b3cbf43555a33cb74e8cf52972f7)
(br 48
(gateNext 7 14 0xa33544dae4b73f427657491225b9fb21137151062ecb70a8b720c7a146b78c91a41cf2991a66794127526146ed5b9bc5bb14c10d35ba8246cc17c89b2edde4991b24c8d6589986a9c3c972505de6087f2de56ad)
(br 118
(gateNext 7 15 0xbb1765b955546567ca4419e6216f2ba8ada714b45d84daece3410917790b5b9a6a31ff49257112629586741d468114634d2d5b94e29e363fd1b85c84918911c656539153d4ff9087177838c5507217113dd6e9d122408f72888dbe546b9)
(br 149
(gateNext 4 5 0x5b1365b9e4731ee295a63c479446d67f)
(br 76
(gateNext 6 11 0x10f4b4fd25a3c9930d16e4a5fa6062a1e61a7c9728111d5b9c41763f9e52d1ccb928c2dc6e1b11113a7833aec5ba4da6176a31a76b5065a0ed4e26ca78d83faed8b21)
(gateNext 7 14 0x274ad0b7868b990c7c7cbdc3dd6e246b7908c146ddf0b16ec516e5d8b71d91b3ddaa0ec699e4d52f71b1a6f7288ad3187baeca346e8630465a3743236519963b18b111a66791a517c86aaeca19a6c12f31b1365bd6e2ee869d286c5908cb1e30b21b1b183132367ca2469bdcee354519a633cf2511825d8f34108db25774377865c6d0d1a654e3646e264dc8469bbd26a7))))))))))
(br 64
(br 82
(br 136
(gateNext 3 5 0x13341194ad1e30d)
(br 132
(gateNext 5 10 0x41aecc3131aa8ca9b1868f16e891da8ed0ca7ab49eaaa32cef4848fbdc8f22555276830d)
(br 59
(gateNext 5 8 0x2831b44d0b13276c3c89a0e264ed879917ebe42763e2661667c34a088eb0e1af7)
(gateNext 7 14 0x8ec6c50637211972720e4cc54a0c4cf31da3f6830f29e455da46d21a0c2c5191f618ef34c37dbcb1d0cbf1e437ad30b0e68927437bde830d27a34c3b6367bd0452504c3262a0cf4f220c8f3f47a52561484608f2c326286a43411874f3283bd76c5182d714689176ad236bf93be4a591b2ecce21cbf938bb3f8bb4b876c845dc548a9fc5f977277c9eefb))))
(br 78
(gateNext 6 12 0x44467a524863a88a4665a645bd0432e82971078ec249095576921304fa1db4f8a88aaeca37d84bc7612ef0ab3e94156856aec972ac7f7d85d8f4e2f9)
(br 68
(gateNext 5 10 0x9745439c342fde28a8bf555f215cb725e1a2dd92a331419d261a6c33ed0920d46ad22ac1)
(br 85
(gateNext 6 12 0x7328c628a369a64ad17e9b28a8795a609e43e8e2970523c8a256a141e532265ee7d9fcb69a691242a08f7569829c99630d22fd1723e47cd3d323e5868aa122b4fda088f4b87cdb5230d)
(br 75
(gateNext 4 5 0x8326cc1196314bb77982b7)
(br 72
(gateNext 5 9 0xb73b45bb0c51beca984dbbcfb1dad351be42e4f94c8b9768c93e5f63e5876d07d6088f5bbf4c5)
(br 124
(gateNext 6 10 0x2ec6f1262e44310d5fb3c6d4ca8c2ecf233c93518fd7b849b0c5da64fead1da1869b186fd1367f56a1c4d97626546127419c98276a145da36132bb24e9332d46fb)
(gateNext 7 16 0x5d99e2ed5a9b132a30cf569dcb716e19ebb16f0f425362e49951c2c519763b60e5f9fcc53045195a8f19e60a1c2e536931f6848cf3b533151722b4b7242d515b1147428e5a3c95a878cf7bd3d3219eb920f1d84856c54cf61878a6cfd1730b23e830d))))))))
(br 59
(br 54
(gateNext 7 12 0xa30a2931045291b4990ac12e44994a3e5ee8f1f29b0a2971099892e698f1838f725c8dc1e1a2d4b92b5f29913d5a9328d1464f56a5d98a56982890c15b8d35385728df234cb71a6c386886ae4c306a293153691)
(br 123
(gateNext 7 13 0x712645da44649135a8513f91254522a52122ad3252986cf0ce5d8bb2b50a5384f528288c2435a88da9cc318a7d2d52e126ab26c712742ad86a52a89912e2da9cfd2b442a94b512e511364c984de2744da9c49a94871865a89352971768fa6f48848a94bb2b512f9)
(br 75
(gateNext 7 17 0x2943154ac31366f2b45689b38bec569f41763669a9c87982cb0a76099623d86691968d27a65a645299229612305f62b4fa33d4e469322949962bbc3794e23f41619aa1e2ad648f132d330d13232dde41c992370b86ad42d4921e2ad869fe1c51e609aa8916a6199e32d7629cb516b0b7787caed6942e1a2958a91)
(br 63
(gateNext 6 12 0x16b472ecad0e26095488a0e2d62693a8c4c996d713a274ad4d94e2d54683bbc264e2488b5216a783c34428c1468f948944698bb778bb86b3c7f92743cbb245f249c38aec38c261aa5)
(br 134
(gateNext 7 14 0x909e29d05b28d4e28e1227682b91f271053b3d7285192325f2b510f51a645dc9c2750a46c4f51842aec8fa8cb587977938d2a50b65190f2ee0e34df22ed9e891a65191b619322ecd3236a77c8a742d4a91)
(br 124
(gateNext 7 16 0x156852e46f172611f489082991a64657626d56568a7aeccf2661e9d0c14e8bb8798aa5236274bb69912a71f63f4d34990f34d4e2e4a51f596304ad1faa59c8ad93852afcad2ed12a30c928862c853218a99308d32ed1f88876a8ca71928f2ed12b5136518bb37a3e32d862e5825f99e2fcb94e90e30ccf4785db2d4a11a5ac6cff2e49ca754e3b5ae29ca32ed1291)
(gateNext 6 9 0xd319e7da16bb1a68911e2249d5d8ce34c8d99d370717619d3634d4f0f3262dc89988b78390e22526225aaa312127459237275d8ed10b5fc8459518339948ea745723e1ea5)))))))
(br 119
(br 147
(gateNext 7 12 0x6d3e52331449c5460ab423dda7c9293b582304c346c915f9723c55a236631eccf3ccc35da8c3055a32d6a62a5c60906485413c4825055a628c12ec8ea8cb2a51a6658cf90851bed7e32cbf24251aecb29d)
(br 75
(gateNext 7 16 0x5db248d1365dbb452a3b092427898a56a645dbec64976b516a2ed4f28b0b64a5276929629f45694e326866a91a3b56e29cf62ed06315262eca7518ad79856a64b73048d8494143493234d522af3192f95a8cf29ca37d98c529e22656e1e28927a9b5a90b26ca3568a0ab4a20aebb489292458a6d)
(br 63
(gateNext 6 16 0x2429b1367ca2a26e62bb15a16a594dc3c6995a8f176510bb4d9c48d30426507235a62ecf23d9418491e609f6a720e911a69d1e260a9411e63295822ec5f936f12d4834c8e2a3)
(br 135
(gateNext 7 17 0x6311ad341cb72624eda67310a2dcbb448912195a4685ba248d0fad32c89916e91368bb2fa6c26d6e7b0735b95a608c14ea0c6596e8f13b5d9a660aa64c51e11f3d36a9416c9b69a1c5d96e6b8736295a538a726c788c29914e9136a4c44cc641885add1a245262dca73d94a1cc5b99c1b4e66f16f2d14e5bd05322351e2d50ea3)
(br 81
(gateNext 7 14 0x4c448d4e5b8b796883988d5788f61f4de991725b9392e5f25a9c443b04849fe5a94b46e4648e0e41de67d8f1246a5cb46999f3917260d148dd0c7da13318991b30e264cf33d2e3e6309ed55324e52234e8a3c57229529608cf3050b9b8992dcc32d478ae4c1426626d24634cfd7c98246cf616a890d644a64db41)
(br 165
(gateNext 7 13 0x33c7c99261ac683aec699761bdae1cf0e4350742cc344eae46ede591725d93d448d3489b434ce626cd34889b3e8318bb859cd122edf641d1a618732174344cc3378f6a716a19d0969a3c224e654cc34d8f6b7)
(br 54
(gateNext 6 14 0x11b4c91aa70bb4ca4c671ec44a1cc114e43982a508d8debb20ed353a4465835a9cb514ead1ed1569a3c48932b715a1a661176f14c8d35c89933890ad5122e4bb2dd229b)
(gateNext 7 16 0x1ccdf1b19e5dae45d8d33e91b324790e2b54491b46a9c65a3c7b1a68309b3994e7fa262649e136b533a4c95adc5d982ad23614ebb1f6bf2de422e4a711ac1389577884daeccb2dc67488bb84a744282657673355122fc264de2254eb52b48d9a6b94d89934d0620e995b8f643879468b514e60b4d1e46c5f98234ca25a9cc699e471528bf0c941aec5da94b719269b04609c45dc245dbc53a59))))))))
(br 54
(gateNext 7 19 0x538a70de2cc65394758298a2254c833ca9460a3452a6c4788f134c632cbb13a446197e62a241e576518c32688caecb229d129917e4c8932fcc5618bf315f72b18664860bf50da0a2246df644932ad0a7468c20f5320a29b48ae48aa8a137458884d98b459885ca64c2b5)
(br 90
(gateNext 6 14 0x264b914e310ad4c83f91e993247d208422491a104f3110974d8f74788f35943538a73e8a744a442a711a2a5a44e43310c5138ab324fa61)
(br 86
(gateNext 5 8 0xf53247d94e2ec8e25cba49e7291b044c94e5197311)
(br 81
(gateNext 6 11 0x2fc1c5828f1769b28a7d2245d9825fb0c4c955435224985fc64fa46d1246a9c538bf4e8a76085b44d0423e364364eb928e2fe4e49e96456cefb)
(gateNext 7 14 0xa74185b3c89b35ce62acfa4788d976a74b88323c591ee3ca9cfe9918a5ca143155618aab308e21c52e2366290aed3ed828d0ed5c85d9bd4e2ecc94d8ab2e5f626c8da9d86324b922ac33ea445da36890bb2f841aec41c9d7e20c7d97ebb378bb879a63f92e34d1e2ecbf182d30c98d9f54e9d))))))))))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem nextBlock09 : ClosedState 218 (0x2000000000000000000000000180040000800000000000000000000, 0x860000000007f100000000200400000000000000) :=
(br 129
(br 148
(br 138
(gateNext 6 13 0x26235136308bf5dc1c76a54f92c69dcdc30b5c7c8ab26ea71320f111864d913908d74a93a559177ca3498a92a2bbc9b9374c6962be8a544c19d8953be3651d377ca2ea3)
(br 162
(gateNext 5 9 0x1233e4648f6ef21ea391b63e63132f2768ed264bd428915a8859d92b0717a2ed3176a4a6495b43)
(gateNext 7 14 0x161254ad1557692a496ca62ddd3d22e3b51e23713979253b57e4bcbf5e88dc950b465de4961e42d1b43eca2ed432b4d79ecc49b9de5d8929b4bb428ef6294b545ae2f5375a89bc952b231ae778ad26d2a4dd870d28e76a86437169b90f177219e8b1ded373d90f255563b4fd9dc1c2456a256aa4dc954ec9ba14d716ab2d0dfa5557518287b167af9)))
(br 151
(br 139
(gateNext 4 6 0x34c4ac54aaa2a912b4a0cf50f)
(gateNext 7 16 0x20d3d28a769fe869733ee4626463888ed2f45ecf5311de4abb0fd16bb7d0d76176af4195a2de1e499ec9e8e64f61a4f4ed92890bb53d21257c957a2473d274769fd0d43a6c485934b1a63ed7684a1a3be7a3e55b1b0ad88a36648a1aed0e5e91192a1af72425162243d1a2ee4ac50bb17763909ee9e9258495aaaa0e8695589a1f3b26e878792448d284bda964f637a74c8c914a952a4f94dc84c4e7715))
(br 139
(gateNext 7 15 0x17eed13176a44262ed3dd3b55876c949da153646d269f504ab84f4894f9b8fe57c2c57b5cad20e324649aea39b85f9ce62558ab4785d569371578d85d55cc48f26e934fc548a9f21729b11aab4f95a13669a7c3fb5e6234cd7919594c55576cf44ee7a4555d92860cf662919a70f)
(br 145
(gateNext 7 14 0x29ebb1daa7d1485cdc358bf46d76618bb769ef410f68590746e8f3d20e832128d94f42e828a8bb53e7a9ba8cc38b946dda53cef3b485d4486c64f7a0a2a2654f2945cbb487af4839fcf79e9571dea7d053d92a6c282ef35c779af254c8ef53cc35e89eb4e0e504c335d474b11e5d8bb5fbec878b7779675f8ed1ee9e46d1e1ce6e17ebb839f61ac5acf498bb44ed1476c9464c55473b)
(br 155
(gateNext 7 16 0x515921ed3f2115f1b1f683227551f2888ab41b1451662f74250d2ff0b0bba950728e8a7ec649d9ae20eab4f9f615b3b42cd78ca373d1928892a4195343864a8e76558a39daab24d3f152b22fd3b4185ec2d1564931304ff0b655a36d324d3e42daf25)
(br 157
(gateNext 7 12 0x3b4b5077558ff2ad824f5477ca946086f7cb1487a8f451567f8abda54b236abd055560c950d29e6bced8d9eea3852cf61e5658a8991b42e4b31131b88ed90898a6c8da24ad4a953176c94f93146c9d4695251df3152ae8790fb190e45592a7a8f07)
(gateNext 7 13 0x2aea7a8a2661b252631905dcc4909ecada7aacff17a286ab514b998d1c7d8ff60a7a1da6bd5d5142e628a9577ca8f1b2a6a39da8ac1c83855d3e6251d530ab859832528e90cc686305072232522b31a5c3ca085ed05828a855a7c55c9451d3e77d1464af50f4566313)))))))
(br 139
(br 79
(gateNext 6 13 0x72730fd39bb56b0e7111378d9374250d3e67a46d57236ef47e767bb4c27b1b69b2c1dacb1dccf6990f46c9b16b1541ce634def0b0f13dda71315715a5369956839fcaba86658d39b97247a2693)
(br 135
(gateNext 7 14 0x34c8dc84ab2369b4444b9a646d4a7cd0485a9e55acf3924a67ab64f55b3e637434bc56e364f4f735686cb21669a5223685a2497ca469b146ab6a2a1eb1b9e91b55877c2e733114f1a6ab1f2a38e91b42e428a90b3dc37b151598ab6978f7182d328c8f65ceca191b698bd3e498ca59723)
(br 86
(gateNext 7 11 0x525412968dcdc8fa333b19e8f9ef230f97e8d3869ef290a38dcc47c9ab392367ea12988f988cf44a94a3068242d297889351869a945d182934895798c741eef9488c2949924a8798e8a9988a94f62315)
(br 142
(br 72
(gateNext 5 9 0x2951514a7718c6297eef18a60a54649874b1ee8dc348a98aa9)
(br 81
(gateNext 6 10 0x1bc46d923265276a54989832535c4c636255e22551e4ea342751a618c347c542252a46df289915548ee93)
(gateNext 7 14 0x9646d92952368d12a2554a2851b3b15e52c98ceca9295a646df63192189a6c8db2c7b9a67d8f73243993d39112af23e36c310b6991ba0a623f6b630e863de2630df63dd962547da269b29ecb30e429711a478f74a873908f93f877242259652e2eaac2bdde22425c6ca5bdd2a304c93b8732144ab24d70e74b9095531552325152152e93)))
(br 156
(gateNext 6 14 0x84a0ed344c7ec8cfb0c693192c3146bd1fa34e1a8497a7711a648c95e90d3b9f71b3dc2d5da8f8c12462a9e8c97b98af91aa2d4d548986a9)
(br 138
(gateNext 6 9 0x1aa7c8fb64cf45787cb4d922a522236c909e91355473714b9bca48d9ae46c9164963a78c9abcc48d8cb4887cb4dae6a9573b)
(gateNext 7 18 0x28d9e3ee7b1b2367dd2c8690d8dcec478f1699f72344c3be363bc2c8db0c578d34d8af5e9f2618ee30d2b211f22947aa563625642a58ee930af7ea867c8af46e7691a2634e16d70ef55da655c9db4e422a50b3bc949da85a8c4c652979319dd5e3634ca31dde2910f58d9419193d9886acf6421a72f43522971fa48c90ceda63f5ae26d2234caf85921619567f25298869c34bd64a4af71a65798309)))))))
(br 59
(br 63
(gateNext 6 10 0x2427bd0c7ca433b41c838d343c5da96430b146fb1a68694a838f77c88faac55ca465a6e1e32d522650f51c4c4eda658e1628df6ef)
(br 81
(gateNext 6 10 0x77c6c2f636c117a779fe9712e7b2968da250d17a34cde2f5de7f96f071538d9a69da261df1b9c8ef7fbe41debd24e362de1626d3b898c1265970f)
(br 123
(gateNext 6 10 0x1455a43f583492868992e97c348d9539791b3f65269a7a32cab1fb1d4f4d39d91d46c60ca672f918246cb57caa41ce8646e76a98b55c9a65162731)
(br 135
(gateNext 7 17 0x49441ce66acec7ca0e874c68623f3b1f3732a7a326253698730bd3990e2f9fe4bd0cd35593d3d8679cc51e0ed317743132a50e6974d83994c5ed0ec63bd271b2623bd5313190aad732369b398ef27d06548ab499a70b0b65e8a3c6da63b4d31f31f1f3294d9297796e49c4ca1a361f3431a639cee7a3e6523fe1634e26cb)
(br 75
(gateNext 7 16 0x23e97a0e3be523d9aa698c3558d356a3a4a4ef4e4ff1770d48c6c48b2c1871b9787cc6e3e46dfe77bec8f99e34d1b0ab8fce61a2f50d949fe52ddf0b0bd3be3669a1a33c648aad39c8afc6e62848cf4765f13)
(gateNext 7 15 0xcf12655be45fc34bd2f625522c33bc8394a1df4328953509565f92f2f461bbdf665877aa71b9d91b1ce163ed06bb44c8fa8eb590744947609f251e266589f9d89f32cef23e83d2c67a53132268f9973bcfb4c9786192c25a443bd2250d2a2453a44aee363e4ef698529f23be3a568fd48a0f1b3ee764dd1d658ab2445daf48d9a70d2a4cb2fc9dbbc9320e69a0e163bd2120e264f))))))
(br 79
(br 63
(gateNext 7 21 0x21b3b69a864e8f6569362ecf13cc3c9183c646bb4f51d86923909df09176a5a1298c4432e464ec542ee46ff10d8fcdc8321290c1c6986994d0790873779370b0f969aac2dda6f71ea4ecd552d0b1aa63698d63d8d32b55683862b4d3713)
(br 137
(gateNext 6 17 0x91a629b9ee2366390b4cbd0b6ab0ab3c8d33e8dc659ec6b20c5a996559130d1a70b23621b3b2dbbc3c86f2ada61565b7ba6c93)
(br 123
(gateNext 6 13 0x2a6bb15b69c349b891c6e76568b8c8c69cee6235be43e6467b2768323e9190d8c90f98d0ca91238d8f948e860e71b9895285a6c93)
(br 135
(gateNext 7 18 0x14320e91aa6cf9ff1b304609ea870638da2491a17091f277a167914f9189dc6d53779aa14d1b9091f46ccf86a16d327634c5d9cc699f4699be361cc43646bb33cb742cf22f4ef21b21849091121cd3229c6cc69b23e1ccd32872119f0d0e69b8d88785aac39a8e2dd0b91885d0d564d9ec60a1655a0c85a4c86a424d89d176d350cfa2f51a3fcf9448a0a1a611a65ecf4a517a8d444f2246bb14d0b3d926cb)
(br 165
(gateNext 6 12 0x4851d2af4748c5b1de34d1f90c245dbfc77c548dc445dc1c1ed76286779ccd31aeae49c2c9d91b34e46246bb448a18a9fe2ee0f0d)
(br 157
(gateNext 7 14 0x42c6996f918fa77aec7ca165bcab9fa92d0c7fd4c7e9f3315d9313e5a6495419185334d971b1562c6fd5d9a642cd35ac2492a82529258c8d3868bb7f9311a6a555c5dc8d1d848bb236ef3fc8385c848fa4634e424861684a0f15)
(gateNext 7 17 0x4854324a90923989de678ef9ea3f1b0fd46d7650cd332d573e67a1a6fd9291f9cc348d98746e7a98c54908bb46e7a9293da18f98a94355e63110bd5d8bb8d85ba194750c51d772390c244349ca6321286f98daac5247a8f513319225f232e1ad38dcdc246bb1bbfc7c88ed0caba37235dc1c3d943123aba6f1b398ab33da6424d32f4cf1a6871a66f1ac7b1575da6c3e9a634d0e4d8d63daae42419270b)))))))
(br 84
(br 144
(gateNext 7 15 0x34ccb33c44af45ea6c930cb4c884b4d0e424fe33d120ded31fd1314665ced1a34ccb85909164ef3d90b236633bd365c4cf35c9949c3cb58ef2af139d85eb5444cecc5859f6830837a90f35c67c6dda3d4769b5aa314d5a090f34c7ac6df3391aa3f942132834e8369ed2e0fe73132d52de2a0a283499121ec991da894a87fa551b1d12e23ef54350b698a33bc319de54d2ed30d5a990e3628c9e91)
(gateNext 7 13 0x1eabd1defd15e69891b4df31522a7788a9faef6b8f9142a08bf31662ef8e85abb48a96a13d1a4dbe5231b11b69887132d34edde5e8992f53618d45658d332e930f2823e4bd24cd36b87cc7e1e32d424251541891d063a22ad548a230d09e0e6cb10d6593d5342e1e24c5edf2638e8a9c55064544ee2af93ed22f7))
(br 119
(br 165
(gateNext 7 14 0x35532afc8491c7d150d59092351e3eaf90b8dce485845a19239eabf251fa28cbb2f48fc261642cbba3abf311762ee3654eaf2f13d8d9099890f9291b34e3e434ed8993149486a4a9985d0489982147138799e3c66248d0d8a9452ec98c950d11b1585ca46988daed821cd9e31a0e1a6fd4250f21e85cf6623da473b21297a763f5099c90946e6251e2afb)
(br 125
(gateNext 5 9 0x236bb4bc6792f42d7731236b791967a773912f8dc8457c54b19fc8f8bb97a4697)
(br 157
(gateNext 7 19 0x3b486d4c12ce7432a66f23e9291f43e7a08d21e36fd98ac64c4b7c6d1f3563a2370f47e323f6d223d1b91b4c378d346d3635c4c89a1e3f65e3063e5ba468390f43d147c913436367e9823f6462ee0f390e67b09b8d8d3465fa86a46176f94ac8483bfc5e8aca94879b4632368d698ed8989b2ed2b09242236736096398a0e5a50721e834da270b)
(br 133
(gateNext 7 13 0x4848aa462ec823c4da3c57a28d9f3d07b5d8a367ce49191b929234cd048da1e5191a3c8b1c6d15236794c99f31136871538d8bb3c68a9891b55e822aef19c9575f64253e2b2915e2bd328491f43894abd2a93)
(br 61
(gateNext 4 8 0x5ec948af43e36a3212879da6b9f2bb4bcc3)
(br 161
(gateNext 5 12 0x584cf21f0715e879273d2fcad8da8c768bd9e8bd94aec830cf8e8635dd8d6b)
(gateNext 7 14 0x1070c9a2c8d0914530d39454b56990f2b6abce469cc494d042bcbe269b0ad698cf2fe6243cfd1af25474bf2b4c5a095754c64cc443cbcbfa2883925948d3a09ff531a71f2bf631a72f9c864cbc43d04abc740edfb2912948e1e43e3a7f95aa39e843ad4c52fc8c95a2bd4643d366321e56a55271b0c6518c958e624f5294c6a60bda0a53538f8849ff535ac4b57e5ebb)))))))
(br 124
(br 123
(gateNext 6 13 0x13918647d394c6a69bc6d672a69b9299c9539897b4dc4c89a8654e6e5156798a5427a3f8f34c318736196a17ebb4f682b38f64dc8c32ea68e9065ee461045369a6244d373b)
(br 138
(gateNext 7 9 0xb71868725418e7a991a65dca45dbec32e8e2de4f9b97155c6d9c8c11ee5f1323a48897a44c948cc651d2f2bea3ce4fb47ea71b1823690f46cd331831b06ce2a32f4a4fb2a31fa9863274b7aaf670d7532ae433b)
(br 156
(gateNext 5 8 0x11d48ccb2cf31246fd1567f93b211da86a3a1b49e33c87a272919f0da9c6c83a267e889a3676d3)
(br 141
(gateNext 7 9 0x47cf52b48ea8eb1cbc899a634d573b20f2328230e8e12c931f7479b8cb224ad978c39188d44cd323acb21eab9d93c869215265e3b44668b0f2b4bb94883d1464c4cad9891928ab2c847acc483ca67753)
(gateNext 7 12 0xb789560886d9da651c8c91cec65c7c4ee3a256524bc4aca52244ca3c8c89ade18d27292271fa08d388865a276798c3c5ec48b04fb5d8899f4936990f1a6ab3f90f3ed2e2d4d3519370b989ced5e1febb226af34cab4a87d93c5f9f650d133ed8a6307d8987d91a868ea553b21)))))
(br 74
(br 144
(br 142
(gateNext 5 8 0x1090e63d8bb2bec36721e50c9131a6c978c70704f579856090b84a362cf434ea24b1a128d9a693)
(gateNext 7 14 0x48d1b23e8da6c528f553e46426628aaec34dea2bd363c452abd32508ed848f57fc3c7f8634db243b6622168252a2a3d8ff3b5418789d34d93191fa7ab0418cfb978c92ee529bc1ca1839af4a0d0d855d8b7aec1d9fc60a5cd36487ad1d0b454ed4a61e1e2c91932949a243b4c64a5823b4d51aaa514a6adee361a467bb483c453a91))
(gateNext 7 16 0x14143c50982305418dc94425766bcc4609ea6ba4a76ca44da1242464bde460e29b8d90f48d1346e623f49b8e97b54cb53f60f4925e9487ecdcf7858a9c2e8634c325a7374948fd4d438d92f04f44a94974a464c54cf8994543c69d4484a1e4250f4c98643d0e69c7ccf28b0b4a42957648bf452c5497c6e46425531ef151facf1417a9094554bb3c8c5dc1e770d))
(br 123
(gateNext 5 10 0x7dc7d292932321b1b0c665ad239a46858974dc3cb4925a4c7448cc6c9)
(br 141
(gateNext 7 15 0x292a32acc319e65a467d956515866314621ef55d8bb428bb868c97d860aee4a1f66341e8a1cd563ed863d4fb41caf25c7a912838ed36212bb1db0f35c92bfe8619eaf16a97468730875d9568393e1753)
(br 135
(gateNext 6 8 0x262b73f43fe86cb07b32d46bdc4c658bb1c467abcc69b27694976ab0ed356ce48c9b224cf0f55d9435593ea70b)
(gateNext 7 11 0x216af15ebb2deff15e5da3e3064a2be97091095d8bb8f85dc263b4910b2c7235d861c1d4620ebba295318c89a5c34b794aab8638385f13aa8cbcff9195720c64c1cc12af1d518bb304c318d13216a9c1d5f2111f2472f5d8c916f91aec9e578cb3fcc341caf44cc67f027d4e16898c67d8f554d1d10d5dbc464bf64650c279963c6866ac8caf176fb176a5c2c26d766484f419f64297))))))))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem nextBlock10 : ClosedState 218 (0x2000000000000000010000000180040000000000000000000000000, 0x860000000007f100000800200400000000000000) :=
(br 139
(br 85
(br 94
(gateNext 4 7 0x87b047bc74d718290be5311830b)
(br 96
(gateNext 6 12 0x11d44c53d8a772369091b839e28791d8590b7b8cb7ea04bdc0ca48a7d2447cc53940c5411f1d11e5f8850325)
(br 152
(gateNext 5 6 0x1251db034f4aba171d2b695c3c67abe8796355e9e40e6f15)
(br 138
(gateNext 5 9 0x57c953f4c529eb1d447eaa2c72932d1a640a073724a31d221e68150a4234e0f39)
(gateNext 7 12 0x43c95a26554f5858f1ac876cf4f12372d1e33928a047ea167ba5489b1c6b9da1fc3eb1c5cbb5224098a2ff371eb43206a1cf440ce6422d53d434f52c67a8f5caa0682f923632d1f7c862b2eb647c88903495052a46ccb2431fa18813e51e4e47bb3cf156e2623ecb1e31363a5c3cd5e4b5a62b606102acd0c50cf52d8d862a067307)))))
(br 133
(gateNext 7 18 0x4549540ca19de50e2650c79ab698a050d3bd7e3ba4c3d440c1d5b3f47ea4d5e3ce1e7ba2a35e6211b39b3c933cd075ca069b17e254774d9a6b523657a061cc534c502bd16a5fb2c8d95e255a64c9962bd2626d6a9712a568b96992644d373bc934555e324409deaf4d8ee46cbd2ef0349c775f91530596a3)
(br 101
(gateNext 7 14 0x973047ea4287891499ee21e629b3546b8f5488f798a82122f990a226a8793b97a236f91eb2149d5b2430f1ee7cc553210d1b10e95262772f52eb513a498bd769ee3de2aa11266b8ef8ea6288a1a4e925609238a849be6722761ea3)
(br 129
(gateNext 6 10 0x24c98a0e3ce7a41e8689a6c899834b2266b889a6d325b22aa5a264c67aad1078da2693a6252e2aa3)
(br 81
(gateNext 7 15 0x56c839494c5253f4d567c6ca5a367cb4c67963699fcf31a610b1b2553783a223cdf29d0c1a494b9c94b9ba63150d62aeef8da4c254839df552d4d5494f557c5fa4d110d6af8da1b4312da585bad9e6788d30d7273053a2b7274c5264367313)
(br 90
(gateNext 6 12 0x50cc549c9747c1b55e50d2a9b1ee264c94a8957c92618f151267cc6cf19591146b0c7ea0e9891b41df2d30f98d9dc2969b23c4dcac774c8d234cf94692715e90be53149861a6d2f131eebd)
(br 94
(gateNext 2 2 0xc9142c3)
(br 80
(gateNext 6 10 0x2fccf30c9711b69c1c1df2b9c8d3a494b9b8f35fc54c12aa2067a499fa4ddea34c818aab452d364ae7249982ada4f13)
(br 95
(gateNext 4 7 0xfe46abcb93bc4550757a6c3e51b57936c3)
(gateNext 7 19 0xf712a7c92b3beaa6a9ee205fa4c64ad331ced0d34da74d72369587f1ee953243b314ef17b7bc4cf31bd0f4d9ae33cd54c440c5461a142fb15a61ded34b8d346c61be47acc46bbcc971871549ab49593630c6b1e69b46cbe93946d032b7c95144495ce5214de2a2ae7ecac679871b83abc8d98e1f2930d68db0ca5c4d5e5c840abdfa46e4e24e1f5b08db0d5a6b92b44d5ec1))))))))))
(br 90
(br 152
(br 94
(gateNext 5 8 0xfd41c5fc0c81a1e3560e176169909a792ac16576f1)
(gateNext 7 14 0x23e132513c6ba48bf555515650c21e51a648ed4cc548dc44958a1bde223dd498a9159388d879237891f43e26c72c689a0e4dced35c8d1329b91a6bdfd1e2ec699fb2b44c5dc1e1e136d318669c4d372ed4341e5e126b94941b5334928d7f0321e115225d9124694147d071272bd298a46c914addab294314f4992b6291f0f10fc7c4c76a3707a29eaf9))
(br 138
(gateNext 7 15 0x89be4c38991652a1e69963cac4cab44abb4d70dac905f4d8fa44d5a0c2990fe4da5b4917e8d2575f49cc50bfb8c6d8e144452ac4da0eed4aa4431c53d2b655f6562569583ab631d45928c70db039bc44339733d513435361758a2560e3e4c75f85f108b2a54596568195c6512b0d0ce26d5ec7272ed4487c92a5fa1b5140d2222483a5593211da3f43fc458e48476a556d42e061161a49daaa1)
(br 131
(gateNext 7 13 0xbb145909da265422661b03256b28f996a9e53e4248503a29215163e5f59534e1a4b56528f1f314fd3b512951363e4b9628875d8bb4b8ed51890b15562ecab3f9113261a236c3176a344d12770954857646ddabd2422ed7a1e7212f68b0b)
(br 59
(gateNext 6 10 0x434196ff8dcac0ab2b3092b90c3c9086148657134e487a36ad132619a624d362262691176575224de425161e4862703)
(br 124
(gateNext 7 12 0x21eed18a5590f434967926489c9c25512a321ab921a2de1e50e362fb0d6990f93895c3dfa4acff49c86bf6a26122612695a73137a895226b9a2a5a2e5fb211133c92b44cc29b8aacacf34b496d0e43032268690fb8aa24b64e8d8f74688f32c892ec9723e7a9ac17ec68988f2d9ea9b318b71145b9a4874a8cb0ae4cb1c2ba564291)
(gateNext 7 13 0x4acff5c4255eb131fa5e9e70f24e7ec345ea370b21e958f5898fd8690d7f8bd85a22971ae8f8fd95887d3ced1fac5908ff3f487b243f532c510d7ec7ced638ed1fa87a646d1ff1b23f13524f15e8c74ac3b6931134dee494a2c843c5963c536bd8592b2fc35e1e6397a4aade9b14995ab45d89585a8469cdc9ba8e0723))))))
(br 146
(br 152
(gateNext 6 11 0x1132367ba2669a1f030b6778f7859a63dd0b217151df0f4dadc53e1e46d13819033062a8891b43e1669a8c7ba1e2fcf781aacf50fd8d833a6e06185823c8ed2ed56bd)
(br 138
(br 96
(gateNext 4 5 0x14952c17ea340bbc168de95)
(br 85
(gateNext 6 11 0xa2cad3717e4e88d2da8144542206aa8c98ac70a146830a358e4ae062350388a542c90254481c452a992e2508a14c9ab0d)
(br 81
(gateNext 5 10 0x4351b40c89ced3712b0b2069da6e3be16bf067489514eadc85a063b61ebb20711)
(gateNext 7 13 0x40b1cef43419d22951de4a902990f6a88814a895879a69d09b4a9926989513b3912a7926502af19e32c99354a99aa4cadd22bb1fa4ac9d8da97a6e0640e1a1b6163bd86634369023be163be8e69a6c63a1ef323695b0c69a555e19e8113a649eac73b463a5497a77035da84286569b895a6c57a858e18eb7206af5152b11))))
(br 96
(gateNext 6 10 0x578b48788dbf4cf42d4628d5eef1ee5d8f74e842aed5e46cff4f51951af45b9725e8d75088357a962bd865dcbf64c5ec64a5c4d47030f7408cb21447d2d1f2ed7aab)
(br 129
(gateNext 5 11 0x1aebb06d5d92b7ba6ebf132ff3bc698bf3bd36b71ae2fcef4daf44db0c5d93aa3)
(gateNext 7 13 0x3f50f1fa2be363f54616f13879e6c713728b2b42dee4ae727892b888f722695b1e1ecf21e3dd0f5d91e6188cbf47b93b2b639de3bc7eb1c95aec63a8cd31fef75bc8c879ee44c7ec6c8da8c8da26ab639de31d0f21eff3d45fa56f791d244c99e3cc7e9e6893be1e0fe87a85ef0d2a218e368998643d0b3bcfd216b9236a36790f1ee46cf75090b5ba6c7b9fabb1eec31fa46d0f3690d3da8e46bd)))))
(br 160
(br 152
(gateNext 7 14 0x7927b0f0957ea263f4c52567ea2745177271f33d3d532b71e27e8c7a29eaad093879fab28f921efda29eaa30f97b93d27a95d945d474d52ca568ba6a9727d2f61e60aac8c8ef76a2644cef2e68b032568194b3dc7bc0d363f55a5c8bd20699558a2c0d1d3d5470b)
(br 98
(gateNext 7 13 0x4f4ed15aa49de4ca7afd3cc4adf29c9e678a4f1309d7c9125944d9bced5b82de7af94b4fd4c89b2ecfd3045dabe56204c734d5a3f4c13cc7692e798ecf155c3c60c743e4c71151d15d76d44c128c64959df0b)
(br 162
(gateNext 7 15 0x12b10f95ddc43d3652e9e216aa26eda1722052a9930c90a367d21fb12fe56f92561f29d89a068dc8c81b54958f947c77caced878f17f91b305237ed6c7c9daf517a4ac53e56bd1be463b9de3beb681c2c2652a6a877b057a8185da64452ac4c9829d2f5f319)
(br 178
(gateNext 7 13 0x48486a24f11de512046361a2067ab89232889356be481b0487a4223ef914386c8c86a06ad44d6196aba951fa909397cbd437a1a608f5a8a7278d5443d76779037bb547e91b3f69643d1b3c6c63bcfdaea723bc8fbe47cb4d1b3c65a436175b)
(gateNext 7 14 0xf908aad5848da32464de48d1b4da1643d8efd57491a0624ef9be81155af99695d76891cf50b5ea151d143908937c9033e44ae363e6a24bb62aea55da2f4c30c1beaba5d57a853b4f19ea3b55242484bd4647bbf486a570b91bd442e1a4b5a6958bd9e9f242c27a89aec3d39434f5aad6c435122ec78c3cef3b496a7a77c0c81bde46d5)))))
(br 129
(br 152
(gateNext 6 11 0x2dcaa8c50958aa6d6eed1634da6e56b0d6522637913619de1723776d1423dda1db7f61a1eab123768eda2aca44e2aa30ed4d95d568733b556305473d)
(br 97
(gateNext 7 15 0x89a931b0bba29472bf638a889d14bdd25f216f45b2a1b2b12ba396f83cbc97a373d49c9794789913a2ac60ef2b4f5f34b22a76856c548a8d456adc3fd965644ebb370c9959768697a2a3159b90d06b57c4d63256f9a58c59ea2489856a062a1cc894a90a2eeca7bb04839de3fcef95a6f23)
(br 118
(br 68
(gateNext 5 7 0x26c90982af15ea104b8aa44aa8af2fe2a4998ea32aabd)
(gateNext 7 15 0x4ad0f46c90aec40d0c1be8a912fc8792b62b4e4290f9e97e7bb0450a222bd2d222b72233d4d89dc3caac4d562bc991ccc52dc6fa297e544951574528a8551c1c838813255e0da91234aa8ecc95b9462bd5613b2b20f3b5f9134aca32bd1e5252b0c7555b4a319313226ab305424ec5d95f0715f133bc89a574b4a8ab2fc371be6f1505fcac95d15634d8bf51850aee7a9b9a723))
(gateNext 2 2 0x44cc5))))
(br 94
(br 85
(gateNext 4 8 0xa13e450aecf70a176b0476cc4839829d20f0b)
(gateNext 7 14 0x76a6465a9e10295768af3e94f91aec8da0e8690d6591b3dc96c85514c4f12429d89a6c7b8ed6588350c730f576c8d76a11fa7f91332e9e176879fa428bb4ac6ccb4648da1f1376887bb47fa0ebb1767f132f54e4faa3142839de3d5134199646e3a46d139c8fd41c891771b19eaf95b0c5d8f74d8bb518953d55112a9b1473119651d144bb545b90aa29aa7fd75330b))
(br 97
(br 85
(gateNext 6 12 0x1faf51faaf3cc89a2a3f5150f7b990751a44c576be467a8695976798fe9b8f78fb1c315f27b8bb60bfc7c83d1769925a913cd2a508a3c4e2a60c845da5a90a0e2ee2a45445503653fa3b0d)
(br 134
(gateNext 7 12 0x115650fd30ab451a647ece48a88ace55a4cdc493c44146614cd442ed465555e2dcaf2ec5ba6d332112a25d264b5127b92344d2b8aa447e9ea3be4e3f6727b8699215d9ee8126e6568e998aa847ca4eada731d)
(br 144
(gateNext 6 11 0x554a314657bbc0f4bb518ff578ff938bb28c5dabde6950ee57c6c44e2ac70ef8398e918fd41e2a5fa8479a3e838bf51942779a69b)
(br 149
(gateNext 6 12 0x4bbf47ebfd111078a9de7f8bb7c8c77e8fd31e46ad0fa4987aa54ef4dd638aadcbf20e235fa55cc1778cf63913a788130440c6d4f7cabc4560e15b157c913639fe8fa3739)
(gateNext 7 16 0x24f5315e5bbbc5bb1c8397b7c98e3bcc53b6467b1f21fb0715ac791aec6095aa19762b63e2bd7e28c47abcbb63c6c15e56b1c7cbbcc51f277de62631cefa187caa7133fcef9b9155f91b23ac73be3e2b48f88d2c24546cb11f8d913a5ace698f93f42b5fb23638fd48dde246c70beb77b97e576229b22a7e9ea3f54b3cddea1)))))
(br 134
(gateNext 7 12 0x115103230ef8abcc6a9e68a9154dc2c918af85a8c42d263dd214d88aa05471319e3ce2a3198e7c85bc54cf89aac2090216d2a484fd959de16e77c550f798932a290a6c5796ea30d727898aac85371ef511dca1d2c9ec9e16596224b479a171555877bcc93c2cfd1aa7ed6c65be6ba99)
(br 144
(gateNext 7 17 0x78a169e97e3f69e769ea99043d1376972475328d62aca4aa8a43e5a25f2b50c516275daabe48786aa7489a164b58a8890f42d36993b4bfa7c8c859f244cef76aaac10f9898f9a2a926494211af94aa225161e3e4635f28d246a11ea7ea551143c95c2cc91614bdf285d569e79c5428e1634cbb4d9135595e42cfb07)
(br 124
(br 152
(gateNext 5 9 0xa7d8c555db1b1da8cbf4f723b753d4aa887a0f4f3b56e44ced53d5651d149ea8b27)
(br 62
(gateNext 5 9 0x95a1e43cf683d3ccb0f348a6c28ac176a8c6090a25a854892a7a8c1272b0d3e2aab)
(gateNext 7 15 0x34c7796e24da69d1155850f5da46244af89889adee29b16e5db2c328c1315153d4fd4698e3053a3149db88451728131c40935223149b24489a0c89a3d0a0c2811769143caadc52aab2365c8cba189149d0f89912428b916e912245bd0d2a91a8c255ee544918d907a291b7e91393a1e54491091a8aac308f311e4da46a34f8a9195548522a42bb45cd76e299)))
(br 99
(gateNext 7 12 0x9944489c3ca4bf43b6362ed1b7f8f146e1e798993c6275b15651a1e54c95bcc7ba1e44e5a7d3b4ef132fd2a73ba7c544d95a32ca37e87bbb6224ecf31e74f878f71db1b3c4f3196a7c3d5628af789cc487a368890f3f69f23)
(br 119
(gateNext 7 16 0x988a176bf50710f69d3c8dd0ca7c8c87c4c172eda2acaaa9754c876bf52a91857c3e266aa6c093a2bb4f18d907a194f9189d899aaa312af316ea495e28cbb838b741cd32b469b14bf1fa83abc79aec69cc69f15143519262de26ff29643c6ac544ed2c4d88179926af14b8aa669f0b)
(gateNext 6 9 0x5dbb4f52327b8cf43c78d753283d148e8ff41ddb1b0f7ab945a8a1e164f33e8b73dc5baac5dd54a176c5422a98aaca176a8a2bc98aec7d2bb0b20eab4c8993b686fd)))))))))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem nextBlock11 : ClosedState 218 (0x2000000000000000000002000180040000000000000000000000000, 0x861000000007f100000800200400000000000000) :=
(br 129
(br 77
(br 145
(gateNext 5 8 0x2dc5fa0c779cc7b17ea30fe39b5c5b97e21b414485f4e92b3f890dfc6bc951b9eaf4a797e87)
(gateNext 7 13 0x6acf4acaca28abb7698b252b37746c2adda51553222c55464a516323b6365645fbb4a38bcc4246b28d94f35e625fc88c967a4f46bcc4958bc5429f3135d3e7793135e1e494fe5190f579ec7e9da1591a93b4f28b0f2dd4a1e74f28a9928ab54f62a4f455a8b15ab931454b92d37f29eafa3cac35e624c57a6a8c9768d72ee82237314353e2fd462fcef13b0f5b8b53b49dc55319595e89))
(br 81
(gateNext 7 14 0x2762ee87250af35a328dcdca18c19ba2a6be7aef13b4dd7e50a0c3057f272e41393b8ba6e3fa4e2fdde2fd073122a98ab41ad7e2645fc55062955a89176324bd35c8c113095f8a1c96ee05c712e476bbc5fa0e6277)
(br 152
(gateNext 7 16 0x53d412b2a51275fa6e6988387849afd4a172bb16e834653e99192769a63269e878b93f8fda0cec26ebf529a7170bb5f85faed3e8716e35d1b5d972bd0fe43899498e627da63d8f195ad47997ea90b98885fc468a7eab42e48acdc5d93f2526ea7d04a09db175f8bf1ee3fa7d062557a5061eab)
(br 59
(gateNext 6 12 0x13b1567ba6490ad4ed17655d04799573d1e62aea33726e559db0917e55c5c5dc9c425e62b32b55b063ce4e1cd0e50e2f77)
(br 68
(gateNext 6 11 0x2945b8c14553e2fd153f8a543aec92a2a2fd324f5438b8c143a4c5fc8c86a2ad32d28a852c95e61bcbb184c14397a9592b7685f2149bddc9327a9bc55324964683)
(br 145
(gateNext 4 9 0x95a0ca2af46ba1d4f2569f176d31acef)
(br 147
(gateNext 4 5 0xd72fc9526e5fddc4ae4a4966ec1)
(br 65
(gateNext 7 11 0x4dd3b304a19e6a526ea29619d937b48c19ebb44664a769219e892afcadbb8bf26eef2b62a991822769bafc8ca54ad528bf304bd368a576c24959854958279d049ba564561e4f5fe176a5778d34548aaad3e7b)
(gateNext 7 14 0x17ec112552972870ef8a9fc2fe564967a8d8c19b8d6a089517f7726f154c8bf17f15304579ad0e193253b450e4ad78ba4c2854a265262749294abb15e93779ec2d54a4ca76d322a14a81438813f97a3cd26ab)))))))))
(br 139
(br 160
(gateNext 7 13 0x49478a1a8924b5124a9d17e7d9dea326e86cf434ccb2fd3e1731d46d5e24d0e5e862a04bd126a517e7f558bd4742fcfea551b043f64a51a9626cd78da128f877abe6f5b27290862c74953d582ada3e4e53d698d327b6993a5c799ee56e362ad8a5756a24ede46da621f1db18aec6d633d5464964f31)
(br 155
(gateNext 6 10 0x2947e99e9f4c5070d34fc6cbf073838fd46d562951b499f6af0a8bb5a634d26989ab1529621d3b8d833d2e7a2a31b4e8d333e723f5093f91b2a2bf4655e2bc84c7469cc62aa3)
(br 152
(gateNext 7 14 0x43c54b3c87b5cad2d51317a6595a54d527b9729f2b2679aa76a3e46c7b98b1d4f97aab1e6bf21e34d565f9fc39887d0d9643cf3558f74fa261974f69a5c4e48eaa487a55435599223b0f425727890f3be369314a3b57a236cb6090f558d3568d35c8895fa8c54d967d99e5fa262fd5344d4727)
(br 147
(gateNext 5 10 0x60b2caf3ec53d967dcf53b33cadafc54d7e6999ea321b13)
(br 81
(gateNext 7 10 0x2fcab242a53042271d90909aaab24864b3b1927990f46e4a52e3e2431b12140aad0d8e852c746aab55b54cf48d864d667684c5444d5e41d7244d5a2bced778a541cee26ca532c5cbb57a20eb94f8ab32d5339)
(br 73
(gateNext 6 11 0x8f8af9ca7a3b642a510f92890ae4c91b67a23a813c6724ab04aca1a32c86a7cef47673152862fd8252eb71b13d958c54ae3a32e2a8d8af32e4297)
(br 156
(gateNext 7 14 0xb93fa0489a7c4baa46ba1c8d84097acf103151730719e5c97a9f294e61fcd7798cf89a6c8a8ed95a323b6425b63e102b98e85ea94c192869a9626ab0ed578f755bec3ded2628529da976094344d3ecb)
(gateNext 7 12 0x2361fa5f3ed9e46d4a9b1fa8daac8db045664b2b47c43ce641ca7a0e735797e6b8cf3dcc14548ec1c39c6d5643d9632caf69cec67890ae4d7125579215cd4ce61cd1b7990f46d962b2a50acbcd431d236a9b04528b98ec85561728123e972bc90db49f495a73d))))))))
(br 59
(br 131
(gateNext 5 10 0x2d44acceab29e9f2dc76a369b1da699fc95bec4857652d564863677a5c34e42768ed8d9f6a3)
(br 75
(gateNext 7 13 0x152cb1a6c51694c5276597632cbb4184daed46bd0e6698d38990941b3c4f99e8793d84bccb48b90cb98a7c711f74118a9590887d0cd324c7b3ce562559e53cb58692b33e26ab2566794f33e6242696ef)
(br 103
(gateNext 6 14 0x34c19cf75da2669c945d9a67d1a7092570f11f5d9f677a0c5d9254861e50dee959de89a6c4d9767f1ee5d8e6698f74de222549e5fa1ca78a54464a3c4fa849f648552ab)
(br 152
(gateNext 7 13 0xfd34c559e27ec3c649da34e3a0ceed4f953211768d90f23687aee7646c674c90eef11d4fa1e13eed558bb77d2c768a54f95253e3a2dcbb77a8c8d8ef43d1b14a4ac7c2fa1c9f21e795d91b44af4878bb4a952698f12253e5ac7a9e30f51cbf95a6e1e2bb779fca089f2a5322fca9a8c4faed7a5050e88ab3270fe2ad3e5fa3af7)
(gateNext 7 12 0x92afc499572b233534e49f24a958b1c867658cf79c92b485fabb0efb79373fcefa5a8c8e89dbbd767bc248e83bea6acd0e4a4867217b25958a93be7b0f17e4f8a33cc84a56422eca35e851a661b27139495763bc7faf63695850af49527aa987921146bd4364e2ecd743c9b17aa321eab3f8a312abb1bccb3bcd72fd0f77)))))
(br 119
(br 165
(gateNext 6 14 0xb1b25327dc84596430d3cd1517a649db394dc5f9595daa64d91589a4650d824252151c942661a849da5151b484f392d0451e428491b424f1a9876c26833111b4d92146c6b79a267da1b3b)
(br 157
(gateNext 7 13 0x679cc5acc48d9762ed6b09163275764f582286bb6791b98c848d8ed9092167d1433e3657a0ea3a9e486ae5ee13391e6474c14189b43943304f68c92b398c50e679cf6630f0cf515074c44c6df395d93d47d314ae1e7f44cfb)
(br 67
(gateNext 5 11 0x10658d1b49abcd717e9b21ebd3ec8da8c51b3c6b93e19d2256d2ecb)
(br 103
(gateNext 4 6 0x1215da645f97690c944de3709286fb)
(br 141
(gateNext 6 12 0x242b0a3e5857a79ab73d24a5a9e7392b618b234c9e6abd04bba3f4511247d3279cc45784cabd4737)
(gateNext 7 13 0x1fe4e93d799070f683a655f2124a8c9e64852b247412ed32494338f29998c3c6089d3b57b3921e5d90f1774744d235bd0d4ca6f15176878bd9c8ed98a6f091368484dd5d5e21278a95071e7315d9635f8af3cd378a9fc95884c3e3e2872179857a1f2b4c8f111da1c3e623562a898bd91a5c28f212631f456c62648ecdc5ec9513ab9212c33724363578b72129d24af32625b8bb4da6492abe1ea3))))))
(br 134
(br 146
(gateNext 7 13 0xd5222cf1ee959faa522b530ca9594f4acfd52941a9a54295ee909fa1ce2a56592a0a7c7e9eebd2a24e92a7ebfc2f4cf7ec8c3dc8a9d8f35292b8a94633e3622abba988daee469b17a34ca32d430aed2a19f2b46d36565415f8c92f464a6c30c744aa653e89)
(br 160
(gateNext 6 11 0x4d256992d53d099959219eda45a96747e569e8a7bdc9ec851db4a5c8d8789fabb17f1b4c8aba428daec8da8d2b4389b16a9f1e2bda59a72313e48cf7246fd46d3254891a650e47d1d9d95b2ed7a89)
(gateNext 7 18 0x515395644fd2cfd1ab272a478a8abd24315161464aca7a30bc5071e267cde8a2bc41e57575be424863e4f6461ef5d9d92b485fa4849ba7e9654c27e6e6592f5d48e3656464dae2a2555d0bd9585299f2b13eba831971309765aa52326ea7a8cad99e2ee468aa7e4e9908abe8889145fa94aca4d3e54552565216a93b2d290cf483a47455e856ee2bd2a672b5)))
(br 94
(br 142
(gateNext 5 8 0x24efb44c5d93d27a636708928a954ca7c3ecaf909233cdee486ae58c67a4af3938bb26de32b)
(br 140
(gateNext 6 14 0x98d754528f892a73728e4841c636992427d515573dcfb426a73d1213892143d42285ee60c944864a58d0f9ea8b3b13a54e4a46eaa46d21519239e9512768a4ae6341)
(br 152
(gateNext 6 12 0x14b43d452124f2ca789729da7c8f93e1fb1f33c9f23f451255163ea3dbca0c6d7625c519769fa5d4c3f69e2acbb3f4cf2252187cac95aa60ca9f519e620cf3a09f64ad7727)
(br 156
(gateNext 6 11 0xbbd953749c7698220d42545375308946d6a2d525a7895a949eda52527cb4b05db211363b553b18f27b91fa889b44bf4ada4679993909e2246ed544897ed04b2a365c64a4967a48e6f09)
(gateNext 7 14 0xcb54489abc76a7465b068aa396312ba99c45294b5decab4db4b2b2cb1a362ee967dc8c67a12b99e8ed19e2d33d52a264ad947dd14b5356761973d24667d164f210b7d954a51d656092156c3eea2cf137a8971848fb9eb04a89aea2aab69a99273dc93c86564ae47251ea93a6e9e84aecb690edb296b232474528b5590817d370f2d3214ad272b71b12327ea74b246f73ce4b41)))))
(br 149
(br 135
(gateNext 7 12 0x4ca2276a0ccb0cb42cec2bd33411317a9fb1f0d5a291198a824c5458faacb3a3e444ff2959649a7c3b556182ab419593b53248682a932a2e58a43922444ed55943678c93b67620c532bc57a76731daab24d3e29476a65529b)
(br 171
(gateNext 7 16 0x5311d7ba0e7a9e27e91d53e426591d8ca64929f493c44ed1064c93b65907454cf22b111db4f559265655d79873444a3902bb0b776bdd369f0fa264ed7baba3cced909fa35ccb93aa448cf344c9334d3e34d52b5)
(br 84
(gateNext 6 13 0x7695e355ee56531488bf3fc544a9f623eed69c84909f47dce47bbf4699ef4113eb507ba78fb439da1fecb1969f1ecaf4c857a0e765f99f27)
(br 79
(gateNext 7 12 0x13a20d5e568cb558679bb4c568a57983dbb55649867d143daac7f28b474dbdc699da3b63f3928ea78ab65a0e4863e97136658735c8737b9264eda6bb28232e4a7685ca0d32106d3898d65d97e49c9c799762ece6499a6b5)
(gateNext 7 12 0x304a299c8fb4c465fef716e5d87faed4b271eaf116e4391f4c91f4d91f55bf47f94f3dd5634de69724e2ec485a6485964da663e7f09b5bc5420d43495763dd2e514fa29556cf28254417d664a8a915b0915889158c91178893beca7a8ea0a654390921504fa4456aaf)))))
(br 157
(gateNext 6 9 0x167304a9cc427c747eb3c27d14a293b150fd6154a17ea326d9250d138ea628aa7caeace13e7a59ced6091d678fb4f62a3f53e35662a9)
(br 160
(gateNext 6 12 0x11309ebfd33233045ab2441bb4b4aacc2c943b582a50bb5284da33234c9e655a54315825a52327cb94387f93b234c9e6a9)
(gateNext 7 18 0x51c849a634d0f27cc47691f33e625164f531f77b046885b2a6478a46beaa6849ff112d684c767a29ec99888529f314949d455da48c91a0e8ac450e3b525172928ed98dc48ac768e41cb48d346e620f52e8abb4a784f98c755609b32d56ed326723fc48e8aed23f113cc76a8f1d93a7c4c9aa7d89976a6247d3193841bb672a9))))))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem nextBlock12 : ClosedState 218 (0x2000000000000000000040000180040000000000000000000000000, 0x861000200007f100000800200400000000000000) :=
(br 136
(br 144
(br 158
(gateNext 6 11 0x22e318da8d1e61cd5f1866d81a84cb15681932c53249bad4628bf20d1a234814d9961fcf53cd429f0ce578af6189b285262859e234a14e98aa9)
(gateNext 7 13 0x3550754d0f3ccf5206c71566a98eababc7ad1c3f93e2acbf27ea240d076990334d462c303ab8c94ad8e4ad031f6c51867da54d7256bf57cdc4dea23cec26ac9c95a0640d8640d2b4d9075d94b4950f45d5f2f2467d9e6644ca26d92194f39384dcac9bdb44ddf4c5469033ec54a549bb1d171eaa2c95429d))
(br 74
(br 162
(gateNext 4 6 0x46c46e6ef926e7da4a29737529e703)
(br 155
(gateNext 6 11 0xa58f730d8e52df2fb1497c98e4fa631b156a312ba8c8c55855d3e56988ab83887a48abb687f4c8a556c0c9592b1867f093b6a3424d1acba8a62629072b69317)
(br 151
(gateNext 4 8 0x40c40e564ae4a9b20cd717707256cb)
(br 147
(gateNext 5 8 0x3e4546571b0b5a9ef395d848da741ec83798f34ad968fb1d23)
(br 146
(gateNext 5 9 0x95d7c3d65681a3eb7149959fc53e56c52564b5312bd8e40cf355a6ca38c954e569d)
(gateNext 7 16 0x4c443e564ae6284d4cf315153c96cc4c5958a4cad363ed96157a4cac95c5c7da6d1ac70f7afdf4526562a72b0c795c0d360b754cd64fcad1e43d964ad2d83959156546fb2b4ed2c53ceda495f96a63612a2bd863bee631f2a29895e4b53e51d2d549513dc27e563d53110992934685aa3498df4a562c6c818c751cf595c8c7c92d4c495c6d09af92b1c49d5492d4c58b1d))))))
(br 155
(br 99
(gateNext 5 10 0x12b32c2ae068d256fb0ad54b0c95a9e989875309381a8c61997232568198632e46b725727)
(br 169
(gateNext 5 9 0xb557caca30b78197e93a56911f28189334e2e518c555ab4c914b81a0e9f)
(gateNext 7 14 0x1531b099a487dd250230cd353d2748d532b1862fc59a78c328c62aad5a15efb4ad0617eab2e69931a9318687494a34899253daf03206958fb40d8a3ed6e6b92b5f8f765a3e2fe4640cfb47d476720634d6a46d3217e9e15703929259191b5191b65a129f2c63f9a632dae818af10254a4cab5690364854c0d222b47f3254646cc54acd332d3f17)))
(br 162
(gateNext 5 9 0x7da9e1774f81c8c7dcc498892c0d7e3e596b3cbd2715f97c1c3dea71f)
(br 151
(gateNext 5 9 0x10333c549f220d2b8191740d865d9973d153819578dcc45f5f25b6be67a2e4c60645e5a2ee4b4b)
(br 147
(gateNext 6 12 0x618f9699961f25dd2547a99514b43cea2f543d8e31c7caed3abe9aa29ef331f474b6c32b2563cd2b31e92ac8c7b09ef31)
(br 152
(gateNext 6 11 0x3551b23646cd55491b4f9a71723703584526574b1178da3e9589f3dd07628a4caebf5329ea4aa68494f8f9758d99723f6d4947bc3e96c7)
(br 146
(gateNext 6 10 0x1690f3a7b1c48e073d2b26a94f9ea1253d2d4f7334b20663d4d1f0ccbce57471035665640d2b47d479e895e66969f)
(br 158
(gateNext 7 13 0xa5be458d0255ce687cacb519e3e5173fa1e2ee9e3eca4c0c83519535ac8c4e9571d159a9862a744ea34ad40cb4798a334c79adaab8ba9e1f295df4699568d09b1d4ca1216b49819069f2ae2575b17e619e6fa30cd5508919fc50a4c5fa751a1fd1f3156a2b72b35c95a0c56cbe8d16aad96aa47ba1e36a362ed464ad6acb)
(gateNext 7 14 0xaf54483b4c36a34b71f6a92b2409634fa3a8188be36ae57d5754c6caf94b58cfe2c70346d2220f635a98dabd8457c49a3f6353d5915ea7e5df22c69b4fa0e43cfb54d4c8b9034e95e596a257cafd2dea8fa1e3ed51a9903abb1c7c9ea7da968197b1f74947503638f32a303a794f475974720ea7adea984aeb255e36b0d6ca7b2e972d))))))))))
(br 142
(br 132
(gateNext 6 12 0x26e46d4926e79a65de3bc7da2f3752d5948ee28111b77877a066e1e6ef54a7aa118ea49179daca97ab296a54a48efb895731d429f23669a4ec1)
(br 152
(gateNext 6 12 0x1573f53b4f53928c8b8ef488ad4cb547788dbbec76148457cfd1f661aa65646c32deea9276953ee2e58d2153d074faac46ddf370c3a491346f1e4ad923ccc58b8fd9ba42c7)
(br 72
(br 139
(gateNext 5 8 0x30ccb136ad1faab17e5495a2a556932aa63cdc7dcec41e728f94b3be6ea3)
(br 76
(gateNext 5 10 0x830a9b8afc41b1462b1c639f28f0da62a6c968c5b0959b89613cab46292b4d97e9f09a2fd3b21)
(gateNext 7 14 0x3bcc70da7ca9432862a04597da742fcc7338f94e8fb8da8c8d98e1653a898b79b8814dd86ad1da61861d7d8eab1373688d63a8422b044ad6e4b5762ddda564f93dd863ed8e2dcfd55a542adf24adde5ba7c286c6525eeaa86f3b63624c9bb0ced46963292f715995cb46194a1951b1bb0aa451a4e25582879aa638c73e50f41d3b21)))
(br 144
(gateNext 7 15 0x12b256938cf9b91363879c9c79d2d6b41d3944d374e8f326c89a8e762ecc755bec9d8cb9b9076a97e3cd8e4f53732d571714faa883b4ce6648af1f6812fe6e17f076a8af5ec65c5ca11da9f15e9da55563ed13638a92ed4932c28c7a41afcc94ea644a8953e4c1408d309941a066e3cd4b44d567e98ec3)
(br 80
(gateNext 7 13 0x514194fefb1026d3f43ecf3958bb9ca5e35532264fd9bbbc1e6af292a31a73726ec305fa4aad024f52b4ed3754983171565d8cf778454c8ab3ce2e46cf39ca7c49df69d8ef9c8f730e6e11b494ea1e3f5394dc95a6ea98bb1c3f4fb3ce96514ab8f8bb778c3584a96389bd262e31e7695)
(br 99
(gateNext 6 8 0x186fb272a4bccaaa5a99272ab3f47d89961a4737179959499c93a30ca4ce51a1f7499d861abc62bde6f71)
(br 139
(gateNext 6 9 0x21d24ad27695156c5292bf236c30c37dcdc4092617e9332ce23eccb0cb51aacc34791b44869a8cc0bf66e11b492564513a9b8a52ac1)
(br 97
(gateNext 5 8 0x18cc7a56f326495aac41cdcac88d5489918dde7bdc42b6f623c33d2b632bf3732656c1)
(gateNext 7 14 0x20418df28d224b8a54b0a56a91833b18217ec195aacb08ab5148f913af957614089397646ebe2bd1b4dee2817792b2c26092b7ec6c0bd5e5f9972729693a5c55bdd522ce81102a911b2bd02ef518da157490a4d14fd95946c14abec152fb256ef05195d644f4fb516568f8f3978d33ee6e4f4a9a48fb968f92d23fbed6b938fb12af951d850299)))))))))
(br 139
(br 152
(gateNext 7 14 0x4f8ef658d7819f64bad440cf3528cb54afcc515923c7f52b0c9daa68188f3b5822771b49d7e325861dac148a8c648cb40d6a5498662b1c52ab4136c727663a545fc0dda19e812fa7f206ed3554a62aac559a640d926a91b40d8f37)
(br 155
(gateNext 7 13 0x2568da0ed32fc399a646cd376aac8dc8c27da6cb2462a31b197234fa722fd2248d5a52c7c9fa69c6cfb64a8c9c91b34d9284b0c649f69d8d71fd4655971568ab3b53f0309f5583fc0d46d517e17ea36488dd453e3b65617ec9236914ae92849515692b42672c7)
(br 144
(gateNext 5 11 0x4f4c71e67d9394daaa699969d52481b549e98e27595a49a66acec54df229ef99c8fb32e76ab)
(br 156
(gateNext 7 13 0xa316ac70c57c8f9bfa92a9152569de10e4a558ad529864958a81125ac8d5639254f8a510caba48ad7e8af7797154a8476942cb1527c8d732d6a5698a648f961a4423df2928fbbe8c3778a3769533b59632c619f68f284ad41d56c1)
(br 157
(gateNext 7 12 0x5fa0e6392a1c495495a64952b7da6ca8a0e35cbf41e06425a618ec97da8cb19a681a3656e5aab2565f8ed50b2c5a8736595a46d0332d5631cd532546911a6246cf1dacb56c3b64aa547c7f5192547d56c1)
(br 151
(gateNext 4 6 0x5b40c95b2d1b1968db0446eb2869ab3d)
(br 72
(gateNext 5 10 0xab1f2868f95498a83d4435c2757ea32d45d2b5f26a9273dcac96a648f952c6d0f31c67b565749)
(br 96
(gateNext 6 11 0x15b3d27d032542b692f9126a53b47e9da3255743cf553d099e865a8e5b5314b4f5467d91b4ad26658accf54a9d095d654f7c9da87876a053e2b34953ee22064aab)
(gateNext 7 12 0x5646998662dc4f92c7511f2cb1927c96b1b18648ddac71517bb545bd025c5515091b9384e957517c8a15a4a4d44ace05920868115238d45816acf48d8c623dda2ac5ac6cad1f2c3ad8a96590d9286bbb52a35cc9354639f23cd562d5ae6ad2d3d1da6aaa4e32d)))))))))
(br 157
(br 144
(gateNext 7 14 0x123176958bb5fc0cf52ff0f4e46392b819974526e2d56d63aa63b5561ad47a2902234b59c93726f4f9ebe49b88131d363b5422d4ed4a892a93035fb2492a063f6930d0fe256ed4d92b5d9ae5ad4f9e9252d45aa7ca979b546395e40d2237a7217f03519e65463e32539272af3ce964ae4efb)
(br 152
(gateNext 6 12 0xab0f76aad47d1eeed3ecf31f62fdda324d78d85da6d1317ec941ea628d659bc0c41a2644df687946157030995ba0d3912b7da44a9aeca346dda54c4d9f7032072b43d1b147136485ba65e6c7)
(br 99
(br 80
(gateNext 5 9 0x2bc4da4a9919e1b5127bbec4c9ee3090da89497d8cf548895ab5509)
(br 72
(gateNext 6 11 0x16ed524a6adc432df3510e640cc94d993558d5a589d51bec3ddf633d363dcfa62a34b8aa21bc9b93b47205f226d92991ee3ec95c0cf52a337a39714088faacd6ed0cb7c8c989a0628e6f1b)
(gateNext 7 15 0x494cca646f09981b5495bb5371f7272271b0c94d99626ccb5b8cb7998a53d76274af2a57e17eed5589b3b56a40e121da991325adc4c90ca8d6a97f10665bb464dac57d3c76996b727c65ad420ddaab1325fbccad4242a65656d5a64b54c351)))
(br 129
(gateNext 7 15 0x37d3ca4b544cb24acd156b2932b12bacbec4e9f4a2a4aed0b7478bba788f5198a6b909558769b57e264ed548ab28df644c7cd3c6abed0915e5fbb476a54c3512921af5992a32525254c92556495dac929f44ed3d19b88bfa88bf2ac5fa8df62ecb776a444adda3b66e6485db24ed4264a26ea37db04324ed4d87ec95068c94f4ada62d5ae5687695c549fd7e2bcd515e9951857cad5617f2520cd74ad76a1)
(br 169
(gateNext 5 8 0x1b45dad54f494165da2549f5aa4a2bdf72b1565797e46d76192912b4a55a971a79f6f9)
(br 79
(gateNext 6 11 0x48be448b54cb1927c88d6292a44cbb48ad4434c2436e34f1921fb0d489ea30c944ca4a1aab52b32586a84c11e709)
(gateNext 7 12 0x15924a93ace8116a2ecbf2acb5278769f631b06cef913226d0d205370d6b547df20713b6a2992a31f28e9395ab50837bbed532b099b88bb1fa81156b57c8b518c58ee72b0c61aaf74de5771548ed60a447687d264a986a842c8ab26467a44811f6c12568d7c876cac27a57492ce95c6486c951b1f67cd154a3050d09186aec95a859295)))))))
(br 151
(br 144
(gateNext 6 11 0x12b1de5f92b4c536a3c0d0f3d4cb26ea7a8a4deaa1ccc75a9e6f91033cd2a204955098e30cbb5f96d434c716e5aa5536c9206435075a8a2c0d0db28afa6ddad5)
(br 152
(gateNext 6 10 0xed5851b5146aaa4a591b236991fa811facf769e66abbc7b92b2b636899e642552c734e60cc95a96e5695303)
(br 129
(gateNext 7 12 0x8dd14a2a7aa791a618a948d8492a8e24e6e84863a78f99e95f3cc952ee0e3e4ed89d449e9614882caeea2107513d96d4da1c408a24f5e63ccd51df1b1da7b1e69b39854d44f34695f87a84a890e46e12c1)
(br 96
(gateNext 4 6 0x32c65952ed0ed77b0c77c9509)
(br 176
(gateNext 6 11 0x4344cbe45dbb44a9daa12a7511de76a44b599648d77670817c8c3838f95a8f33e68a236f9898a8a642cad5ef2b1ee1e6997ca1a50b1c3dcef25b853d5da86d9432e1a83a2626e124f5764358ed5)
(gateNext 7 13 0xf71db1b434abbcc9cc4c4ca72cb4dc63a1ac32aa3567231d0da2a6e9ea848393776ab220eed5493714730ad54f2ecf311b76947a7d142edda9d19e32cd34cdadf23e448b0c4addabb0997cc4c44df2f32858e2d479b1dab51))))))
(br 152
(gateNext 6 9 0x3542a4e22dd927ab1c6ac85031276384abdca2bf51341e5628cd348483ac32b256c7a589b17147aacb8a569956606ed)
(br 155
(br 106
(gateNext 4 7 0x81d4451657614847d9a69099e5bc8c87)
(gateNext 7 14 0x95b0cc727c32d225693e990c32eaca47d964ad03a784cadc63ab448ad4cb15aa37d8a352d1c49e5624c87a7ad66796ba5a0631caf19f4b32df75313d9592baade48187bcae2640df68faac899967d913226f72bd6341cfb13f1ba3867a3e46156b9d1d23638a89712651e256ab50d1cbf48e06256c331c61ad50eed2567d94f0834cbb493a39034ac2ddf6c71f661be646c9))
(br 158
(gateNext 7 13 0x4ad031827da1aa88fb95a92509ee5457f0f336a86072323e7da9e56c7dd3d3a1875117695df495982a52472140d0fa9840a42993068e24e91bec9191e9921eab46be424aaf408a9204ef48646d5186484c17c93e5aa4ac9)
(br 147
(gateNext 7 14 0x14f2eac32a2b0a4234cbb354fb19ec331dda3e4c779d1c4adf246e4651ea62931b2b276a1353608efb0cb47e8ed9192b23219349b8b05f23b4f94c9232feb8a56f9226a9436a2246f93ee4244ebe1214cbe47cbdcfb1f359528fb1857cd1de628eacbe6c23edab45)
(br 150
(gateNext 7 14 0x11b316ed1e6d5149a3a5676c8c33eb223672a3a323e5da565ab530c75a92a61b251311b33df28391b769493e495bb4a48e5523e6063ed25159a3a369921c63ce495b3e4648d2b11b3edf27b9ab4925691ce4afa8eacd2d0344ea75128e1f676d1e3611b7c9f684b3c5d9475fa988fa96f955b04819de40d0d1e6679035d9a65ba0486985ab61)
(br 156
(gateNext 7 15 0x14f43cc354477d7cb1becb52aa5ac6c3e4f334e3ea9a0e3eca55263633e2646e33471867d8c11465aa1dda1f6f93cd4a4ad9e30c54bb58f2328453e264ad13a9a3e6b887c8d4747ddb211f68790d3e456df31ba3867bec48ad4c391831e8e9b35d0d90b248d8c716aef21f21798b5176cf48646d5)
(br 106
(gateNext 6 8 0x1515647d18efb4848189354d1448ac254cd3a894590bb4928bb678a8d955929f254c8f740df6486fb23)
(br 169
(br 175
(gateNext 2 3 0xfd5fd57)
(br 165
(gateNext 5 10 0xef147b88cfa894949bb451df286b0cb899f7928efb24725113a88ed545f2ab)
(gateNext 7 14 0x4dd448d9f27ba6476ab2a7ac683d24919f255eee3bf1a53ec653dee63d1426df244e930f132564f92b38da2ac2a78992aea7be4a8a8f97a48abbb64a524f990e543dd3258d577c8fb3b4bb90f4dbe68ba70c17c877be4a5a48f7a394990a4a55d4558cc7a8b3ca8a325dc166af4947df2ab232a88d3a4867c6c7dbdc61d5e8ec9)))
(br 163
(gateNext 7 15 0x2a2ed165a8d3cabd64bf84b0615aa6555768f9528ed5587b9f2ed246a5152ab678b5be6d213b037dd14918a8bddf281c345660691991a2b1c516d67d8fb46949ac8b5226cf2265aa7d1f7688d33ca2bed4b1b2aa5eced122b53f63613292d654f5a4545e74915ecf48513639953b47998469b3c79da4929f281bee8ac9)
(gateNext 6 10 0xc30e64e8d44b1ee26576c9294fb0a89b50e184fb4cbb4bfa9ecf157b8957a8b065eeca8f8f73e557b08ed3dd8f49)))))))))))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem nextBlock13 : ClosedState 218 (0x2000000000000000000000000180044000000000000000000000000, 0x861004200007f100000800200400000000000000) :=
(br 142
(br 139
(gateNext 7 14 0x7ed6c979fa32caba1a325267646e6e43e5ac11fab8907609ee2e4a5a49378ca447b87f5bd828f8c148ce456d8e50ccb3be1e89a0e8f889bde7331093408fd1fa7ba05824c8f798861bdd1f5287ebdd2f41139469434e5f6879fb211f6286ab21f6f4dd1b9c93746c8d9a755506433d)
(br 144
(gateNext 7 13 0x48c930c65491b44d5eed11aaa94723636c30cf76cb48d865c6c95c4d0f1fe7e9f29576a0e2a4a5a5441a6c8523586ab11a7dcec2aaaa41e5a3f5076984f0f4679db2d8d8fb17665d1cf94e8f927c5bc1cbf46a648da2688a1e48c60bfe8f412de34cbb3ec65838ab264ed2d677b1283becb8c8dfe3fcfb8d8ab34cc38883eeee91bfe833d)
(br 147
(gateNext 6 14 0x5a4ada4c8d1faa527cd30f940a82062fb4b8918c8f9506363e64669a64cf1a70f3cc7c8ff3ced296c44a0a333b)
(br 141
(gateNext 7 19 0x1029f2229309f95a5c9b224a52229512b27aa53b156638ab4b91a3e5264452afb18e2d8fb3e6227ea6413ddaef1f613f2b5d97e3ed5a3b47d93d5260a442adf24acabab8ef488bb63855d0cf74f4ae8d533310999592b448f74aced98854bf4ef4ed4a5264657d834126e1faa909e98a551109e914de56c312ba08fd9895dac94160c947698739)
(gateNext 7 13 0x257131f24c62644522992932522741226c33ec60923638f94f888da52a4aec24ef22446322268ccae83452e26098e1ef2ba08a3cac95d0eae30d230fb95c1ccfa59193e541576762ee92fd123a1865d8c7bb1cef1df25989459e91348c91bbd3da08c70c798a32991df419dc3c8c907b090718f0f989823bc44d8ef730cd3a0a227dcb4a4837bcdde7c86f3e6267d8d383a3339)))))
(br 146
(br 152
(gateNext 5 8 0x76c0c40ddb1729252c3c469715950f8190f3ce2ea9c4521)
(br 145
(gateNext 6 10 0x3dd0f21f651751718e5b83daed3a43cf7177034fc444ad72ed1faa485cc3d1995863ae62e4ad8f819115b88d4ea6c44686ac90f77840a660630e2ea5)
(gateNext 7 13 0x2543fd8246cd387ad22acf7899218c91334c7bb0469a262e27c932452f81bb4978992ae268f9538d8418c9039d91bac89f236485567bddc95da4484a255c3c3be1f49a08f7504bf566b6545392329f12691122819fb59126619a689d04f18ba943ccfb579a643d568c97e264ed4f4959216795148a5476a7c79bdc79d6c7993e81c5d4b11)))
(br 156
(gateNext 7 13 0x4ac409f341245fa2d66278c3c3e64647d2343d4f98a5a78c1c52c4c2ae7a3e48114a912a323103413c5fa96c5c4adda3b48daad4555455ad5f213ba3be626322f943c2adf33d8b9e2505fa22f3d51e0f211fa2bb71505db19)
(br 140
(br 70
(gateNext 5 12 0x511847943d5520616ef94c8f33d18ef53c44fb0498cb487a5b111da91)
(br 158
(gateNext 5 10 0x1451ee93987231973b3ec21ef965c8443d971717f03111818ed9d89fa092140ee240e2f37)
(br 150
(gateNext 4 7 0x48b3c973fd3141c2652a33d0740d5311)
(br 136
(gateNext 4 8 0x5da1ea394a9916b4cc0c8997da7b1cfb)
(br 129
(gateNext 4 8 0x145095a884aa6e17643512a7312968af9)
(br 139
(gateNext 4 6 0x63957432262adfb4112a3b6aa89ced37)
(br 160
(gateNext 7 15 0x46c2ddf24ad52fd0a9769b42aa993b4957e8da132fd5494426637311fac10a9305faa51372fdfa899ea236f944d8f5705d608939235d956a3be47c8f25105d7ecc5321a54a2b71b0f9a3c9c95c7cad54d149392b30a768f895be43b6ba51ad8ab0f9308b73b8fd54a4e99989823054b0f14515e5b9751f7c8513054a54646229db21)
(gateNext 7 13 0x2a4aebb4515f2c15c43dc7fd54aab1dda913c44ad4a7aa1ea2cc4a2a8e4dc639fe892143fca29176c848d98e2adfa21c5b2ab3b4ddda18eed489ea2aaae8ab76bf491565073d50f1eea3d16622145d114a547ced3f64299))))))))
(br 139
(gateNext 7 17 0x6595629f5988cb43ddda8892d3dca8ad47b9fc8db1d564455a444f993855be6063e61f312a2f11ee1141ef31bec44c196aab411de5b5374f922554ed22291a8a3f2111a7caaaa52b246d0f1ee8d2d48da7d032b32d25b57889113dc9697146c3c87a952717255e2276c0e622ad031da888ef87a36aaa8240d4a9f90cf440ccb47d3efd)
(br 144
(br 160
(gateNext 7 17 0xed43cf125643ddaca88dbb6caaea86b68ed9d91151ca2c6d6d9b8f54ae3e2571343eaa2c72b1a70f9ebe4a2a2644ccb3ecbb2dddac11da4391143d322044fc467a51636236993b677231fe7d8ed5149b879de257454f44cbbd3b27e364ecfb899e2a51779592b14b3d48ec62ee76fd)
(br 157
(gateNext 6 11 0x2cafd234145328fcf4aec4d453ec5d89b2ae622364626f474ad4552d4a40c95d144daacff87a3e43c9b14aaf89889a6caf29636ed)
(br 82
(gateNext 5 11 0x87937819fa3fe36ed11af921e5da564f5fe20d864adf6ab2ba9ea647fd144cd54f1)
(br 145
(gateNext 6 11 0x1452629689f236a287097a6eedb285dc6d47152d3a28b51f7119687cd95fa28b51aaa644f96a13ef929f114b84fa645aae5362353a3b4c354cf4549dacf)
(gateNext 7 17 0x5abe4b4d24265f3451eaa2d54a3d747f8a3cac95c0d1b44e232d10720c81ae54930cfb32cef959078f8d3256ed20688a645dad61e8dcf4a38ff4468a9eaab2713e7aada4ae7a7e92ba2903aa90e51e361f7113f59e40d4f1db536094720669c460f372aa099aad14fd4f42ad714f6067aa3eeda3cc4446563f4ed5d9fe3ed063b606a391140c76cb4a2a744460ed312b7cc6d3241d0319f47aa92b32e1f2f)))))
(br 126
(gateNext 6 13 0x1771b153ae91f83a077d247ad0912ec9f8d8bb2d646ed0c33b636236ed91a94aa91b7691b52cec4f9777128e9197da794b0f0c74c8b50814fbb430a64958eea51df3d8dd042655f8d99b8199f27)
(br 152
(gateNext 7 16 0x26ef911246c95a461332bada4e67927a3d14a0afb3d7c9e30f1ea2d54154c3dd3f2321f2fa2945ba8a2bdc879435d8f755c6cf363897d160634d1b958bb34c9bc0cc7938a3cac799569bc0c256068d968f943c5c92fb58834da9f039ec445162227af9878a3c0e5a445da3e6a6514f58d9de78c1c4fa36938a92d70f2d54357487a8e9ba285ae0683d152b1e72d889e313)
(br 119
(gateNext 0 0 0x0)
(br 150
(gateNext 6 14 0x11b43c7d8a7aacfb28eb512a9928e5da7c76aa41fcbb51e0678a1e7fcae0e4f4b09e32b1db53918f3ad91b3c52743d9f111e2224f13065741)
(gateNext 7 17 0xf520e40e8e40d5a1638192363a368fd157620f4587cbc2d61e46e82abcac8797b43c2e61f0721f5b2c7571e35995a8a43e5e8d903528f167887a8af916a78c0d1b9188dcaca52068dc8d533d0f38d897a64ab5c606b3a3e7892f16a7ac6e923cced3d4f1a0a5655d4b1e32f46cb547c8dc8e7b371477c947a5ab640d7665a3f27)))))))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem nextBlock14 : ClosedState 218 (0x2000000000000004000000000180040000000000000000000000000, 0x861004200007f104000800200400000000000000) :=
(br 129
(br 152
(gateNext 6 11 0x713e48d94aef11b52db44cae44c96d52907110ef8d9565c8b5888b5486562e5070836d4f9552ad06ed15752876ae56a45cfef72da5c92f7d9de4acef1776d246830b538a6488ae5da46def45)
(br 124
(gateNext 6 10 0x1211ee8555440a242ad5576a0c2cb2142ae490cdc8c8ed919f60265f6d10a52838a6c4cae49f5d9237ba32446db4524749)
(br 145
(gateNext 6 14 0x20e5eaecf317f4f28216e9e53cfd2f5da7ba6d171195f92b53d3725092cbd76fb043d3c9f276bf0ff115da6ea30929f69b5da6eb707f21d762655a8bb0c5fbbc7fa9e53e4ad7)
(gateNext 7 13 0x4ecbd0ef52c9c5ecb4a0cac1ab6952c948693b839828954c92a1b2f1de6ba1e21656ff27687887c9447da5828392184860c8507419694951b14b4720f173fd3e2d32141c32c2490a0e8344bb4958bd24a8ca2e2d656a5b4bdc55a565a97e4f98651a2e43d0d16a86cbc4bd374f25a9f4657711))))
(br 139
(br 97
(gateNext 6 10 0x10d46cfb1931f236cf554339ee33e1a558bd3de37391de34cf7a98f755a36aaab48d8f746d7552959aaa4a90c742bd9f37)
(br 145
(gateNext 5 14 0x6b87eb3e36a347c28d9e769075c90e7cb4c83a749d93e7f23653da6973ec8dc9cf31a6f7)
(br 125
(gateNext 5 11 0xaf50c2bd9260e3a9ba4c8fa8c95aaccb2a646cf7578cb5a8f755ce4adab4f3)
(br 157
(gateNext 5 9 0x1494dc92bb4f510767aacf71468fab64fa1ecb1823e4c1218fd3bc7ccaca167a3e32dee3e662d3)
(br 85
(gateNext 6 10 0xaf47c2fe9e8fbcc79a1e43e623de723e6e67ecac8e90f3de56cf153839091fb077692b7b86734cad498d39b92b79c6c8f90f2427eb3e363f9e743)
(gateNext 7 14 0x1af532d5251967ccdc8eb5511434869fa23aef32b3711b49494d5518cb18267bf4f51df311a73719f0776c6cf30d3609f226cbf17f1b529539895e67bdc34dee929ea7e8f78e8f798a4e5790d3e59f2b054daea341e3614f4ac814dbcdee5ed2d4dcd54959f5b1574d8abbdc7bc345cbf52721a6ac3d9620e6ba8cc5bdcbf8d8fd4359f43))))))
(br 124
(br 170
(gateNext 5 11 0x10f3cc87d0c95cdc8ecec8ecbc619daff0b9a790f76c8c9193b42c6490a32ab8fd97a6276d04fb)
(br 125
(gateNext 4 5 0x47d19177074dc8c97f27)
(br 160
(gateNext 6 16 0x9693a76a5e1e72d8fc3c2e59256887a5b656361aa885cc3e22978f77fa14a8a2248d2b87a9491bf42e61f310b996c9c2ed577a8cb528bb5c8ed889fb2121e4bc5ea4f231fa90ced4b19)
(gateNext 7 13 0x1273dc83b4c8d24ef5111879fa83bb497a4e43c8fcad274bc32d765ca1532f329e6989b32e574b0f54c85ca8a99798f56590f4acf5476ca131444f28ca654a43d4643d2b55d0c4b53221e997985dc3d0d6583b68a26ea70f435a73b1195d9a6609727a945838a52e622548889db0f176fd23214abb76c8527a7c8c486567b8f79b9199392d3dc77c9e46c3))))
(br 145
(br 84
(gateNext 5 13 0x46c34e0ecf19f1f21b2d236ff186fd2747f136fb0fe67c9c95bdccb)
(br 123
(gateNext 3 4 0x1250bb87af511)
(br 78
(gateNext 5 10 0x24e5eaecf334cef222869f46b93e5fa222429f3e89f3792d43e3f4112b7aa3288c9446576fb)
(br 103
(gateNext 6 11 0x4b51b0d35dc34ed24286bf48d93f4b29f270c386a723bd0da29073ee43191864fc4490c3c7797b25)
(gateNext 7 14 0x4748ea1eed1da25abb13ed387a3b2b17a8391b34e1f5317a8e90776d248da1e3d4fb3fd2754450e365160e9f5dc848d852bb5de2f48393ebb90c64878f1909e71121e3ccfd1aab3d3c2de8253d364850f49d7b2d94fa2af45096a47e8a32cb64497e3f5729f1fa3d57a61c69b2cbf4fd4ca08f13cd3f1113e3c4fda0cac4d8a15eb0d770d)))))
(br 84
(gateNext 7 13 0x90c6d192572f2564852b76d0495852c24ed276371d11b95c4476bfc4851111f8d96656294959decf47cd58e95a4195b24c98c7e4efb23a86a227e8a37fb2c8d90f14a67c6cd3869f61570d474fb95a62f7182435a63b636424fd67909988a3839214adf73b)
(br 164
(gateNext 7 14 0x23b1b4bc84a1b3b4ac77bec34e5679c3c5eb0a494ed878558eb049d9e63d4cf8691149656305df5b0bd7a8f36a9f650656355ff6928e97a22b50cf7e8bd46e3a24eed47450af55123b211de4f91ba395a46e3b410bba09c6121def333cfd28aed4ae1e46e2246c8d99f0f49c4259f3b274ff86a943cd323d5868485dcad2f157372130f5292f5a9da43e7657df61868ea94f5354fb2d63707)
(br 131
(gateNext 7 15 0x8ec3d375445aa1261a6f211213f5575d9e6a59da87cad532a651d1d4fa1b1b17647de62d65676931a9cecadbec4451f409aa4e96ad31098e986a791b9b92b2428dc74ff28e864ae96a9a5e21e5fe3641aee76ef)
(br 152
(gateNext 6 15 0x2971f77ace3c4ef878457ed042945f6370977a1f2f0ef84bec17741282fb77c65210f34f9fa46cfd2131f7791b1df09a98fd959f73b14187c74f721f11)
(br 119
(gateNext 7 13 0x47ced1f6cf2d4485fe47e6e4e869c7d1ea556c679e6adc341fe9956c7eb068249e7649d5721385678bb33cc197c6c505092131b21b2115f84bb54a78846e429297b094ad9e33e3f1d182294c18d91b3055b3ee77191a65d85ed044f93b3b60941277214252b1a6ed47c76b054b0f21a8da56425da46e3e14b0950d694ac6ac665e2835b5a51f2b6cf53ced4ae3a11b5caedfe46d19484cf23690c75f697)
(br 144
(gateNext 6 11 0x2fc8dbfc5fc2487a6cfd23afb143869097683b5369f8890f8eaa62e509474ed21a84e16767db3c3cc9f8790f679fa7690d7f8ed12b87b3cfd9d9197dda4bb9f646c76c3cc921f1d4653ec1)
(gateNext 7 16 0x495412127fc7c3ee132f4dc7fcec35e870f11dad869aedae46c8da775b5a6862131b5f88db3e6e13f0f2a6f721f69658c3132b94de3e1e6a12a74123a79a3613ccb61a4e8111b3891b659dc54def3723679a229f52c34938d3132799414bc9fada5cb0a825a9a6a57b90d12f86d6e36434f78e8c0c363e3dd271eac3679f660850c9fa089b97aec5ea1a8fb2c7eb4c96cee1e3c44959e3cd4a76a7e232b)))))))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem nextBlock15 : ClosedState 218 (0x2000000000000000000000000180040000000000000000000000000, 0xc61004200007f104000800200400000000000000) :=
(br 68
(br 142
(br 146
(gateNext 7 12 0x1eecb11f65afc3dd96b714a931966787ba857e3dcc75ba6c4263ea321a47e125189b8db0c95a2e30d4a3bdda1759eaf1f650e1a43676434ef8da463fcf146d6595aec7b9f6146fb30e2ec10f7529175191b5d90f45d3f31)
(br 93
(gateNext 7 13 0xf715b8695f8f893d6e46256430911f779f249daa3be367b8a1c9ca3c6e5652e42fb0bd205de10abd958c7368c7232d54f864caccf0f195c7c8cbdd2a7c9412c2a0d6cef1df1b8687bc3c7bc6e6252c3fe5a57991848cb8dd1e42991e63ee4649e361deff95850e3747838c743486cae3ec3)
(br 97
(gateNext 6 11 0x52bdc77a2f0914a679ee8ba1b27142295db211f24664e3fe424de2e3eeea838f7868833b6ca47d2384a545e9da1db27428773dd4a286cf146578d52b1b)
(br 77
(gateNext 6 10 0x19689bb4f321f1f27648e3ea3c245789518e86c4d9e31cbf8fa648d857b1cbf1dea567a3e6a8ef84bec6397a2ddaa45cf9528af2dca93e52a5661af7)
(br 73
(gateNext 6 8 0x84bcc37c4c7698e65c6d2b19e77895909eefb15223ead428cf3b4c718f1f4a8f333ccb2a54b172262fcad7da3e6596e99)
(gateNext 7 10 0x4cb19eeaf17a972127d8f73da2ef31378d88cc9c7c98f1b24313769093e63e29463bb45fa3efb44c5563689a34f38ba8c7ba123dd0a424f73b52a2deaa2dcf7528d53b4c14de2ecb1e6658a128daa1daaf4a85fa8d4a32cf75b85e8c23e546cb24ef316e3e23ea3146837d87bbcd5a99))))))
(br 146
(br 152
(gateNext 6 12 0xb543c77a8c8b97a9921287c842f6127ea06bb18ecf0bb84a2eac9fa81a7c8bbdc779172edf643dfa819177ba9444e3e295ee81d043f5822fd4a45d3e7a9ee44d6eed)
(br 96
(gateNext 6 10 0xcb0c35e8ed908bb49a84649daaf11a768c981a8c76937299e2504ed2f8ed498ed2f4f29f15e679ee65881b257e3ed1e234ed49851bb53e811de9592b3be1e28e0633e1365)
(br 118
(gateNext 6 16 0x5643f57a648bd4fad34117e8143c9131d214b4959414854a4cadc40d7e5056ea315ba094246d3e7790f81abc6197a2055f39)
(br 103
(gateNext 6 10 0x2f4af1765ea6c7d8bdac9ab1713e3f4acc3486cad765658723176176a144d8e3ddf73b063d4576295863255e1e6bd90cbc3b83fa857a8f109919fa2ee5e30e2ebf)
(br 143
(gateNext 7 13 0x31d511765e951a9d0443e8284ab231dea5fd9ca09414d8f14e94695282869a62f5e69f21a7885ec36a27b8a8c3486af53ba59599cc8ca0953a891b3b9412f52a1fb0d4f8ef879779ca947e98669c5c3ee8321)
(gateNext 7 12 0x5dc81d048697a3fe567d8ff81c8caea972f11b43ea6959e65ddf63ed3b7f8f34ac77246bf8690f778f390d1caea1a618a12ed2b5e8aeb1c6ac35025c44d8d5959f7414a879a6cc38b9472270d34d5d3fd174f850dc487d04fb11a3ce2e5065645df6810fb95a2e48a546190d5d9dc8b97a9f5283ed7ac7136b7256bb12a5ea94c32569bafe46f7))))))
(br 134
(br 156
(gateNext 7 11 0xb52825d5f5552fa2ea8e7bbe41bd765aaaa678bb42af420cf70bba0a049117751ad99e33d42d516a4ed173e4b5698532d5462d5e65c4f989a947a8bb3ddf2284b55e8bb33c7b976bd1412a8e6aaa047baa54ac3)
(br 144
(gateNext 5 9 0x30a651f0994a9078f99ec91ae838b5959418d84cb3cb2c7de63ce2654606136bb4dc96a0d86bd)
(br 78
(gateNext 4 8 0xf53dd551a6a512a52c24699ef1717652a647d)
(br 82
(gateNext 6 11 0x1bcbd2d49317a9dbdc8fa1c8fc5c819863523e7728e2a3238fa8c8f87bd04a13c61228d863de2e5453319)
(br 94
(gateNext 6 13 0xb538a27510b4bdd3647d2b1af1b0e3231dd77410e319283030bba0a0c3888fad6828c8b241b0c8f8af5a682810f55d97e3d632a1)
(br 64
(gateNext 5 9 0x8dc7c8d9ee81b54849eef5257550ad5195e2b5ee548c912ad55d8ca47df32d)
(br 76
(gateNext 6 12 0xf12b630a5e25b7da89de16b5b2ddee44cf32570f0c31b14b7892d879df238fd04be942256bb1aa8fc8e82649e31911f55477a097411fb2a54b5a08bb6a9c48f8e216b411c565176a22d732f9)
(gateNext 7 19 0x2b65d896c7deaaad04cf061a0c647885abc682aa99e950f32ec8fced374652b23e7bc6e822ecb5a8884c7e462ec5d9c52e8387167a2e47d420cab54891b3dcbb1b4fad518679919505464b5415d8a0ad5ee67854b0ce2f9))))))))
(br 126
(br 156
(gateNext 5 10 0x2f4f716a84aec87b4ccf282768c784a6d070ed699ef1716a848ed8ba8c8ca2efb)
(br 152
(gateNext 6 10 0x11a991745aa064ae3660bb4f5043be56a679477da123b4f94ca945a92a2d4ed426da236ed19f51aa91f2eeea7aaf4254b57692b7b9eb41)
(gateNext 7 12 0x51d613c4555929b8f952d44a38aebe63e2aac967867d967647c8f9f28511a953d53247cf92ca7cd4495529855949bad52b23665d1c529ae95ceddb212aa56ca53e63217b23849191558cc6c8cbfcf518efb3c6a24648cd7c8ccec27e36bd236fb14b0376a2f412fa2eca51ea9b34c63c2682f7)))
(br 144
(br 82
(gateNext 5 9 0xff2331b34c4fa57032726bc5d0f09b091579d9139b9858d851c6c8d9dcfba093746e62b0a7365)
(br 90
(gateNext 6 15 0x1512472d1924d8d643e8e26d22b089b5046d918ff4b9179cbb47aa5a3b54631e1f1f0bb7cc1c1fd6f81a268492d4de3e5d9094de8e78cc49889b6486548a1e1ff2d21287cc63e1f32d5da4ca892b55)
(br 74
(gateNext 7 12 0x2827c94b7aa7626463274a9ceddab733c106ed1f31b288cf1c982a9165968fb137b2be489a5ddaaf1f241cfb192cf18f0fb2a1230c997aaec33eda988bb10992196b7768cf3b45da7d17282aec7d317aaf4a38cf1fef94257755)
(gateNext 7 14 0xf917a799653e46389351bb4c32a596468cf1825ebb45ed05552dabb5092334c5ec6c5eb2caea85322dc69a0c6d22e20e622f60e89c7ccf25e7cabc57a64275f34111b5eaecf14dbd43265a818af2edde614f5136af7c8ed5557a85))))
(br 152
(br 118
(gateNext 6 10 0x4b4f51962f5af0944c5a9134cadc51d6e9f2367d9092fe2ea30b58d8b58bada4adeea514630e37071865f9465b89b46e1303)
(gateNext 7 13 0x1171ab193c4879e31f20e618fa7daec7cbdc7b9770912a6a88bb5612176f942af484a2e355ee4268e4257b412826a8bb11b174dcfb40d077cad4879aa45cba3dd02465174691fb29533c49f2a4d545d37838f945cb2c1c5ba7d32152c78490945c5a8fb4ae3f5d55484d968243c84a1f1f33d7af5))
(br 156
(gateNext 6 13 0xbd03c6b6c71e31784a32d51e3552c3590e2b515d4b58e14244e327fd75555e92fb2bd42f43be1251a08bd4090f488cb60854c65f64ae0e5762eed0e28b85dc3d173de82214b5c0902f9)
(br 124
(gateNext 7 18 0x46de6184f73b68632e9e479639591b34ea74111b959db171965d8cb50cbf556a2ff22f3722efb12a50d770310a4a8cf2ec5db4d03a8c1c47cc2768ed7a9528117649c8fd042e9da917a8f54b50a5051bb6851cb47ad04aaa4496cdd2a52c6561)
(br 93
(gateNext 5 10 0xfb8f98283943506470925677c648caa3030e2b521e5052b969e64ae4625741938c746676f5)
(gateNext 7 13 0x21f2f5553718e31d17b6acaaabd4354f7a88ff31c8fc5c659a69fa088fd049d88fa275b48e82c70d5a0c5e1225484b545699341789238186ad045923e211ee3d2d57b2d12b678d596aa2b89273dc67cbcaec7e8632450bb51f9d864aaa56a44f130476a64bd4a86ad466e2575b5b57548d5515d87a46eda09412f54b19))))))))))
(br 123
(br 152
(br 129
(gateNext 6 11 0x1133e48da2e89a575d22222688a9f654a8bfd952b5256a44d11bacb4768bf79aa2236bf5d911a7c94c4ada34c5cc4d1b76913309536364e54d13a184cbe6a278a3345)
(br 139
(gateNext 5 8 0x12d354325dab51ea9f2beb68b53d6a260aac95a94c6c94465db1d)
(br 169
(gateNext 6 11 0x4447ca335d071888df452336d1f231e326aa5b512a476a238d1712f8a97c9a7652ca768cf95c4c7699f09)
(gateNext 7 13 0x87c8c88cbcfd4b476c7c87c744cd44496cb1b0c2a8c4ca0aae1f6eda59659d9099ba2644ea221ecb21f1b97d743f5da5969e616821faed4f887d94fd4287ebb54a3b58e46d232cb2d2ad3b545135a88db1c91b1a9f09b8d9dca1c3c3253e1858f1334f67196fd46491d468af925e1faed8ca1e354ab1417ad0eca464b5544a2b3c76d76272b))))
(br 145
(br 77
(gateNext 7 15 0x49456687113d52d14187be4595772b12595c646797b090c2a88c727d7a0e2c79591d7cc4c89a128e9134257a3b5193ee56504ed46df29518e3f656446a24ae5aa905eb3e4a1e751969ea5457e4e58717125638cf88892b1e264745bc952a698c75484e4ae3244e122fcd38ba748ca5703)
(gateNext 7 15 0x1412ec23e2647d767990f47dff2b25a132838f92b69a6e8da27531f22272b69aa647d77670bb8e841aee5aa28d32ed6a21f2b92d248f8b795843b1c4acad76fb24a3e4495fa9f425767dafc4b98e0fec75b8fb43b0c35c5c968bb5f95a4de3234e5703))
(br 75
(br 139
(gateNext 6 13 0x32d3934c4acee4b5394db3ca4a7244dda269fa938b9699ac7e89f3ccc9a8d0423e8f558b94d89b618c37d9fc2a59644d5a5c8cba492b4b56a931566592b878fe69a7449d39a883fc353b43)
(br 150
(gateNext 6 12 0xed12a409691268a48c34409512068abd141a2a7ca912a2554f22343a2ad22abe4152cb3cc9ba09438897b0f1525c947558ed4765632df22ad362455a4ad135e9fca89117c9da545419597ab5)
(gateNext 7 13 0xa8c343ce1b2f0cb899e67e9f72707f9f2992b27cad42693a2e4cb4c96a5144fad2b5a88ab69d044ece61b2b226286a8d045468b272832f1329d868c39cc6c7c850d75da5461a4e9417a8babe4bd4292f1da97a4e4ed052a09d5ed04f92a711a2c647d90d97a8232d1b3ef1e44ece3f54509d939a67e9da2b552992c6fb9592b44d3f1d)))
(br 82
(br 139
(gateNext 6 11 0x15111b1275930d0d92d0c57942544ed3ed564d9135692561ce44d97e9d1271a69d8e96a34e1e2fd3e7ed0432e7247626818d340e4b3b)
(br 156
(gateNext 5 9 0x30c7694261af4ad1e69f21af909d86a6c8ea1a1c536a9)
(br 146
(gateNext 6 11 0xbf0e426af677286979699d88f79c0cacaca40d411dc5daf49a2f503768a8af4869dd6a40df72b1025e90da092b40d369d17e9b909868bd958d35a8a13b5369f)
(gateNext 7 13 0xa0d14a0bb4fb1f2769e23eceda0ab31d119a887733c65aa49a5053b0d0f9506a2b50778e959476322d53e3e63e23b193f4ed2d4fb9595da9864be56921a8ccae83371fa4ae3a4ac26be5855468a2571d4e91181881c34fd4accac66832f04b868f92d68a4ae3a5051d8dcec8e91956488919b59116190d5ad4488bb42d4bb86903889518cadc869fe8a1f665d15094e91922681d147fc7682425fb27))))
(br 61
(br 129
(gateNext 4 8 0x11328288a544da14a2a0c8cab4142ed92b050d)
(gateNext 7 12 0x8ecb489ce443637372f72723689a4e54cec8eaa2558ed476267da1f2b18e959435dcbc8e91b928ab27ca924cf395b0426f1b1972f17f271972b12b86c4c95bf56a1a47928ac1474769c46192fc68de9112260a044decb114a865a545656a5ea6c32d567d13683106af07226ab50af91f244d2b7991355847be4d634d2b418afa18937d8955d92b31c639fc7312af934d362ad969d))
(br 124
(br 66
(gateNext 7 16 0x12d0b8a54bb3b9196392b438773faacaf12a4ac9555a0c305172d5568f1764186147a7c546b2ad10d9d8a8cb68e0e52da092da19454b6328892d25745978af2e4ad30d069b1a65d9565685cd05065152d4da74558769c5362b5063b5964362f39)
(br 90
(gateNext 6 13 0x244c2979a2cac50486d46563268646cf350e3e29e61525454ec26e834343cb486c448689196895a08d33cd1e2fd13a2c9c5061a2a2cba1a572f222a890da4911a292d69ac22a30da0cdc69682fd)
(gateNext 7 16 0x2745d9a6ed16e4797a7d122cb30c4751176a1a6197a274fa8ca6c55d4488a3a184389fc6d43c96a05324dd1d61969604fa4b44eaa3858b9fa4b5758c84acaa47e2e81a3688aaf2d21e9dac64b636c6aae9baa30d464fd1b4c1a089f2dc771945baaca8cac9d1e64b4a62aceec69f4545324acbd3ea268e9869b28e8ea224e9374ac9ba0c668a95)))
(br 96
(gateNext 6 13 0xfd4746595647c9465987531a60ab76a7d59226bd9290f9c8bd8c9522adf72b0ab9293a23d7a2fcd33cd3e5491d3252b1712b2364b03)
(gateNext 7 13 0x44d173cc8ea2e87a872d2268d91b8e9255ad1b55d438bce4a78b0c7509899ea2ee867d8c71a7173c4a1a271b92cec5c9433cd364198e3ed1e8d9a72f21a5fc9c89a3246e223cd3b2d2ab8697b3724e516c2356a245e72494d32f48eaa626475f645d1d24b2f227458c8c97884dc952d44e1f2b))))))))
(br 143
(br 147
(br 93
(gateNext 7 14 0x585111ff512229d186214f51eb1b4c97a4745acb5412752af923a3fc9d5eb047f8fd4b5f22f5828723a505f33b14f60bcc8ea227992ba990d42676cf0bf928ffa2895bfea235cbf3ed3a7ea94a0a2331)
(gateNext 7 14 0x24cfb544ff16e3d4fb2fcb551be432cfb0ef1376aa331146232cb2fdda20c5fa8c51bec934ea947d9413b4d75e90ec10c165865a8cc74ecec769f2cf1f2888cf958f97dbcc679da445e63cd324353a9095fa089d33e76d309147546255525093130430a62991537ca1d261f31b3cd2b6790d698cf284931dc5e926cb1967f11e65ad52ec3))
(br 135
(br 73
(gateNext 6 13 0x9b141a9c6cd30b579ce486c94a19e6a5236c10f33beb6a7cc43e5e6a786f8c93153d32cb27265d2c6794a609f22bf6598c4c3b6223d50d514ed34cfd558505571b4399e21b413b4d3524fd515332b)
(br 149
(gateNext 6 10 0x88bb4fd222a0b4ca496b2f35334e82b998753e4650622bb145574fd305763b59f3b123308f14ea22cb)
(br 63
(gateNext 5 13 0x77b4c30943799a6908d377ace48d77a392db597934e764ee96bb11e798ed4daac77acecb)
(br 157
(gateNext 6 15 0x4e5493b5533bc9cd744ea943c6ca31e3a7a9de4e5fabb272f9464768f567c849ca3ac109d7c8f9768da46e423b6f23d583412433115bae9da8396b45)
(gateNext 7 15 0x15650d1c96c4cf134ccb12192bcc32d432324a969217ca9619f258eaa6594f191aec7ca46474f99c8f990b051125a46d0d7caa636850e1b65919a6272f9246799a66f1237aa65094e8f948dda3ce425947aa74ed928f13e54a236bb34c4b576f313a7caad83411de7ca421de919118daeecb31)))))
(br 93
(br 150
(gateNext 6 14 0x1233e50920ea3a82848394847dc252e2a30d91a6c426824257a4850d979f27f3fc4be0e276467cadc3ee5e7f95a64a5679bbc4364641d0d97b4c3be131d1f24ae3a3565f19)
(br 165
(gateNext 7 12 0x262f924a8dc451d1faff12f90c1c4fc2492bbc849fa92a424ad073e49dd3c34519310e686cbe3621b539592fa184abf44dcac7f6189b3f4f9212ff31af535c84c1c9d91af43f5f267a0e34e72928d398aac929f233e128e94186a62838d33f551213493e6473b)
(br 105
(gateNext 5 8 0x4351d14b41444959fa9f21b0921b232128ea32506424850d8d93b3b)
(gateNext 7 16 0x286a0c6c90d8d491197fd144354528b4121ac38d9457d945a194928b43b7921515e72f28a908bd35490a92992d54550636304f9658a541de73b1fa22345b187ed14a8d4cf9b7c8c3e6a24851b3f5ea59521a2cc4435325e5fa4e95d84c74989827989dbf49dc363646d8e546463f59f25236988f3283512369d869633c44dc6e9246d093053177886ad4fb3fd232a2c39590d3f5f25948cd064339))))
(br 105
(gateNext 7 17 0x33d1b0c1849096a992a0a2279c8498cac7e9831711b5c830ab46f0d04f6191715c4fa3b097696554426c448dbb50949a9423d824d972425db2321aa8a223bdda1fa79c3484bbd263f4baa4e2e44d0d45d1190a5c909fa558a5bf52d22f09499fc48ccf86a2e9094a779829d1365598627886973174ea3707)
(br 165
(br 97
(gateNext 5 7 0x2a23719ec71267695a24ca3146ad1badf1b0fd7688bb2d268ea1297)
(br 145
(gateNext 3 4 0x9d45c51c4c73)
(br 149
(gateNext 5 8 0x4c45356cafa869731ccf126fb0ce1dafd4b98e3f6623b4c6cb)
(gateNext 7 16 0x28d2d4748bce484a273121226cbd8da9489a36c115707113113c9c8582839f214a8d2a4ef32cc18d9132ad8e9d2767c98e889de31d5646e26236c77db3c988f9899fe848ab7e863c6cfd4752d3fd0954a1a8b85599cbe32cfb5283fc5d829325a2ac989ae3647626157134e90915afb4452f67865c4cfd4bca3becd749a5c8d9179ca3a2831b236a525e97ad8ab5bc65a5d8267a0f43))))
(br 141
(br 97
(gateNext 5 9 0x5945a8c749b247c98e444f921c76a859e32cbf49a4467ab43ba56f3)
(br 73
(gateNext 7 13 0x1432f196678673cd39558bf31d32f918e18ef955953519de1faf95a8f34fcc4084cf1f3393ccce33d3e1f6b932ca148aa4678ab51ab413d7e19d5a32d52a513e2824f51b04958ee638711f59633cc75099232d823ed5a97)
(gateNext 7 16 0x18c58dda8f2fc4c58e212ed658cf3e6269b16a3e44e99f43318f90cb254ceb52f45ea94c104f60a746b8ce48b3ce61da63638c789aac5065a31d3a5f876a4b3b425371f3392b5116793b1f2cf9889d3b476ce467d144e99f25528ef3e467996ed608ed33c9dcc60ea328e9595b9c95328eab50513324ae257474bd9e18eab226cb4ea5ca88ef518a32fc88aad3af3)))
(gateNext 6 10 0x3d5f7215ed1321213647beec6cf3c44ad9e4e8cb4997b89a5c4b88cbed11b1cc467a3a28b637e9e323)))))))
(br 78
(br 146
(br 145
(gateNext 6 13 0xcb2ec76d445db4c67bbca399f192567d9e22ee1a3c62e31cbd1770334cbe3d9de9b1035dafc769a684a06c111e5f8c1778bb8c8bb444f14da9465936b7)
(br 96
(gateNext 6 11 0x30c4c769df0f4642dcbb13b5d926bf76c0c819035d99e8cbec5ec24595de4a8fb32d7b2f0bf32cd3769e2a0c5c67a2f1d)
(gateNext 7 12 0x2870f1df274ac84a3644daa3cd1364cec436caa8a272f45cb2864c35e248c7493a1e3ccfa434c74ca2e3ce123cd031121e69bb48b8b2d2e4231cef8490945e72fb09f5f92746cfb4444fc0dda212bf3ed9e32cbf17e7d87181bb446b3d022045e8bd4095664b3c40bb45ec0d36a5)))
(br 82
(gateNext 7 13 0x1debf445195448691ecf21e2edfe83a362360640e222431965bb420d3217f2146555474cb76d044848106590c0dda9b1764ad11197378d85fbb6064451da08ed8ca72ad88ebb64efb11d26c9cb2ddb1713e918fb3ce3a2ee1a18238bb59623ac147886aec78c64769e5110cb210ed40c8d3709)
(br 145
(br 139
(gateNext 4 5 0x28c51d44a8aaa9c9a6ed)
(br 125
(gateNext 6 12 0x8f1195da5cbf2dc8da1c7f1ec978a3b3e36546125ba6c7ca8c6397e31cf95dc9c3e58e4bcbf5d96f03)
(gateNext 7 15 0x20cbf29e4f9f48790f5e85dc3e764764e839078d90f41c5dc84cb4391b41d1d34e7241d218c9453d5078885d9a72b292ef5553781bb493a5a2f50776b3ca190d939458c8bf356a220ebb6791e49d19242cb17e65a8d0334ca9768d72fd0f22286d4682991da678ed33c409aa9b3cccb5e8bd33e1a436a25489b12eed4a89733d8e3b60709)))
(br 131
(gateNext 7 15 0x21ef323aa32ad1123a90a22bb2363e51396a5e09596c0e221231b8c91d9b8f99cbb42ee8e899618d9132ee5e326723ce6e909f446d0f969458ecac67b4c90a323c496c851b7a8bb4868a445213c48142a64aaa1a7a91bad90940d114adda79c5c248cf2ed22b4965909e62ed06848ed3f93b51890be672fb)
(br 75
(gateNext 7 14 0x11b43c9691e56b3c89887cb636659a646e22ed25a5061a43e327f9bc67867cb6228c8cf869f476a37171da889133cd8efb147968f53b6368892d3b6328b8a3cbe3b091478487ac4dda8b8ff958ed33d1728b11475f63d5321f6ed3e9452262edf68ba5476a0c7d071959f63b632888ed8b8813ea6df3210ef32c9598d76222ed6990f44d06256cf7988344ca194779aedf727)
(br 106
(gateNext 5 9 0x1092131321289cbc89c65111f45d91146636fb3bc7d9a717)
(br 61
(gateNext 7 12 0x2565147cbd6262ac8eb05fe1ea48be63228af98182ed2a7abe622ed0857685ebd45ea15111159f0916e558af43895478b76091109b57c84aac24731fd9efb1924351143d09678a29ea46c815590eed7c888afa84b3ca29f2ed349f42b50634cee479de2bdf61dab923c7a9f4ad7c99699)
(br 162
(gateNext 7 12 0x9b2fcef039c6d277da1a4cd44a0a5a5fa720be912f45ea0c8f2728729311328bd2ac8f42bb48687dc450d8d88dbec325f3134364246e724851b8c895a6e1e44cef2a2f393b3c1df0f7c8ed19713908ed8e9413e632c1)
(br 142
(gateNext 6 9 0x3cc425de3c62e85254ed242429214aaea9cbec7692d3b6ca1f711176915843eecb214abe47d9da33d2ac1)
(br 124
(gateNext 7 13 0x2570f3cccf226256ed4dc8490a5a2eccf7dab230683192371143446ddb1711b888b990aca20e82992268d92767a1a7d02fc3dda678f58ba1a46c4b656ed2ca7d25b174352f49e221827acb54143476a46322f4b70c976b3c1ce5a595f6bb0cf76a0c505da9f90a544655e60826dda3b5032d1eb11172995d90f45cfb678f52a2b2a5476a0c7d25a7a8ed40a6e425961a282bb3ed1345e7285)
(gateNext 6 12 0x4cc3486a128bc84869eb1921a1da831da9b2ae763b65e3262e2f52b130d37a895799654251790c442f64295a2e6493b8ca72fb0a97a89f234853d47ac5c958486586f5ebd42fdda852564256632c1)))))))))))
(br 73
(br 75
(gateNext 7 13 0xa10c74cd1c4f84fcae2eed0b9286562eca167bbc699e6134cb5d898c6d0f46495c44ff25717769dca88cb76986831761deed8d8ef8c8ff88a122cabb2864246c90b3e2efb0f57c8a2c9d2d8894a5461a3e4fb8e8cb18c65aac525731776c4c87996156ed899a6135e6d7)
(br 96
(gateNext 7 12 0x25b1b3cd130fb67c648e9f24749f7699e79a2611eed87cac33ced28e9f8d876bf4c9a887cd463279947878ed89c84928368ab52d04f917e854bc9594287296b9769e7031f2256f2528fd3eea2206b9172f5152a52569cc6c5f997371fa7d23a23737bba1246cde9ca3c38a15db17)
(br 82
(br 84
(gateNext 4 7 0x1344452a478e248bb4cb)
(gateNext 7 14 0x2549f12a392a22567f3ed2a4fd1c2549a1de4d9092b88869a7e2ecf1fe33e368789984a822fd0e1c4657c8a9a36bb2bc3e576794a93e1c55623cbf254ab8bbb44bd3617f252683fa549fa3850aec831769524457a7ddb0328e798b2aed0f6789399c4399e55c6c5dc3c46d77032648bafc32e3633d861bd7e557682568ebb28446ce28993eed849510e62ee1227e0640cfe206bb87bb4f277))
(br 61
(gateNext 7 13 0x1331112b8888f2fd32929df1b23661cbc2fe362a697091e70f1095c8778798646d3649cfe2bd4713256fb0ff959a6132bf24aef8d95f818adbbde6bb256899f644d460ce9554897c4c579771b236fb18ea90ee4dc0c51642ff4ca82ed)
(br 152
(gateNext 7 13 0x545650e6fb424969ea7dc443d6a3171724450f3eecb1d2ca2e9097995133c5abf65e09b67d96225968243c8da1f658eaec8885c9569792f5abf447c4467a7e36848fb16a9bc6cd34262e2dcab8994f29e9b28cc1a7d2f0bb7c91e4257e41992991a655c5e06ed)
(br 103
(br 139
(gateNext 5 8 0x778735f8bf9bc6c25b517c9df2b3d47ca123b6431308549636fb)
(gateNext 7 16 0x13f2593acb113bc596563ce1a779fa92c6d3912b88c84a3a23192230910d256ed3c4959fac38d94f49de646e4a3be131d21a3bcc33b636a59ea52e4a4de32a18999590988cbc9282e5daf93c656435aea396579c3c28c2dcae4e24f118d87ac46961db2121b1b4666e3ce722be5a446124861e51d0f4e4ed4b63a3cd0943d2797c4c3e5190b933a44fd8da12237111768da54236bbb2c7642fb))
(br 93
(gateNext 7 12 0xa1d1c659f677c6c3b6361faff46d323fcfb559112af1b3f44cc660640d1b43843a6d4b87cac76ab6a38d73bc4abec832a2ad4c8b5174ed28d0e79c9c2b61e86ce4a2a9243e868c95da88b515f1da3876ad50e43de65455b2f)
(gateNext 7 12 0x2232d12b88c9c81c3c2be2e31d331b2c2fd09bd462e254f525b2b4c85aa668b2150481a1e1af3721f2b17f459091d4b636ab18e8d90a2568234d279bc645a92b21e97a6ccb339ae4dc2bca23521e4f258a92bd062e5228721e4ae3646df62d62f39))))))))
(br 63
(br 129
(br 93
(gateNext 7 12 0x3f486d444dbb477a7ca39db77097d46565457e51df72324256484a2365544b0bb65a212ed1db6b97945485f7072562d7473b52f83907779ec90a5a22290bb47fd1cc343e564bd277d858dda97c44a8c86864adfaf91da4bd231dad3908ed496129397125f4788965879073bd3f31)
(gateNext 7 11 0xf91430f32492a5aa30ab95b4c339562e61e48d25b6a6d091561729b64cc42ae565c96d8394230cd34da4455855cc4639562acfa354d8ab3ba7c989f252907295f691852aad23519a62ad072949f1bd3683))
(br 135
(gateNext 7 11 0x3be0e67876b5e46bb1475db4c50ddaad9073b5a72b0f96996b76c4c2e59e1db2b13e95c8d7619e617985c98420d72ed89877b4d1e3cde29b1da4ac1cddaa12b4ee44d06083a7ddb134d91e79aacbc9822d49926cf2cb)
(br 147
(gateNext 6 10 0x2470912b7f85f98c9f91aec51d9ef308f798bb91996c30f976a4654612fb25676c5c25d863e5466a8f93d4fb30c834addb13)
(br 126
(gateNext 6 10 0x95c1c86d44658c1839a6ed33c41eca26d2b2fea21771d13995c1cd376869c359e33d09242ed51c8ca59dafb1f6698c72addb17)
(br 105
(gateNext 6 10 0x12d11367cacbb176848f976c8c3d6267ccec90a1212af948d393bddb37222849214261b2f24284877d1c84aa32f5dc1c4b5f29284dc25db17)
(br 81
(gateNext 5 11 0x2de4359e769077c9df2320e48ddaff246fb13e6b9218490659cef679e313226a8cdc899db17)
(gateNext 7 12 0x3ec41c24f130c7aab47da26ab2422569b7991361907559138b9517d8fb30ec6af22e4adfe26cc357898b2e12ed10750e562a3217d986485e62fc4dbc4a1aa30920e84a7c41e12ff212a3ade462defb30483bc4a19e6496a27dc2441ea2ff109a3a0eef97aec86a122570d1c9114347dc268e4ac84c8c63c4cfb1f717679133fc8bb1cbb0c791c25da97)))))))
(br 103
(br 125
(br 75
(gateNext 5 9 0x1538dcbd111fa84c8c51e8af928e8ccac639fb1725e9591d516364e62f21)
(br 165
(gateNext 6 13 0x1254c4618e630e8e30e5e3123631dfa550e67944c929fa8f0a1a6e42af23a3b6427ece431d362bcbb90cb45d95f09)
(br 150
(gateNext 5 10 0xc72ac63d1c63a644dab537222870bda889b5491b2ed57212cb0925e3b4309da9b90a12af)
(gateNext 7 16 0xa2c7448907a2945a48e6b7945a8cc4a8c94a1c8c8988cb0cf3958e691d1ca3cbc8e95e92cdc51e3646e5e9ba76b1891c6e62fd18e8d88eb1cfd15aab9bc24afa6e3ce5e9192f45ea61cc8dd2457d154f4ed37b78af3b6f6594ed1db37223454eec645c8ecdd2514388cad3b55c8477a1246c92aacc38b925959f246e4339))))
(br 137
(br 147
(gateNext 6 10 0x12d5e8f957982a334c7c9e62b5871b0d3b5a2e3e586a9cac3b62291923798a34968f4b1de4fa1a4352b2a62234e5e7b)
(br 135
(gateNext 6 8 0x2a43e506d331c419ae8698e56a8cb2a3a41e8eab0af90876c853225aed84890bb64a3b522596629b)
(gateNext 7 14 0x475451da5151d839e73110776cec7c97b769872f14569a0e798c351cdd2520e26ea34963651d2b3d850a8e7612af9558f36b883af72b48c3e6373b28a92cc537211da928c746e5e3b66f091da928f53e476ced4341e428487cabca2a231b4266e242ed24b5131c7cd6e634b0b9698c7568c7559653b51d287115191b4b9654255e444ed2f6a21ab092131131c64bd6972d2ca8d87cc6ea339)))
(br 145
(br 97
(gateNext 6 13 0x20ea32134b21c2f60f1b25c5b20c90aed2b1e28d88dbb5fa2f6124ba6c5ebd45e8bb1768e986ca3f6a258e570d)
(gateNext 7 14 0xfd34cb92fc830ed595769d8eda5965958a388d3c5961a59483908ed5498f0921e839a6594eda78ed1da41c84c784a6c485da3cc6ac261a1370d3b65a213217ed445d8fd34e8e2eede1374f176fd29676bbeca236ed20ea7d948ddbc83d2f1a4250d09f5d9a73ba8e1c7ea1a26da7172363c511424519a64d3b45dbf6ca3052b31f1a2370d445394b45ec24a9bb6a325))
(br 157
(gateNext 7 15 0xa4a5a1db079c907988ed69877bb68641ca8c24ed31e6f1b1093b63683cbca19da213077998e69c3c8da12769a623b09778d77c8ed595faa7c84908a1861b9a6f65464a9bb637251e6869fa87c9c12b07519a626296e0498a6e3f686ab0eed3a8ab7170d387890c3dda4e69e92a2f2b)
(br 139
(gateNext 6 11 0x20e9b2b6a49519887ec950d2628eaae8641d86979090a583d467212aa324a69dcc69ab48f146bf30cc79bc6ca190769b06ad90d3e5872b)
(br 151
(gateNext 6 13 0xc342484a1f5b07384877c35e6515a6618c39bc6c41da641d5e6390d5da728c91d778bb87a4b2b0ed988ef84a0e9297b8e98e34cf37ca5688a1f4b24a9090743e567ea4f43)
(br 147
(gateNext 5 12 0x11b084a1b793b63695c7469a36f91098dc444ae36c30f9bca1ef31f21527cc45e751)
(br 155
(gateNext 6 12 0x28c6b9e647a7c7730cd31e6c7146ef2aea18d3578efa58c376c1d530af86a8e768f35491a8c9df2b)
(gateNext 7 18 0x737e84abb55b8e9e71b2bb0f4248dc443e42f6c3838c35f9a679d1cef8d90f20e88883e3d863b58e77c6e863e6a63b696a7a132d1e623b1b618bb769e230d4320f4b1a650cf34a9ab2d88a3246c90a8a69b0e1a44486a22c320eed23731464fa4469e475de0baed14976a971187cacb38fd8d9a6a791d446563f6a72520e1db078e876c1df24365739)))))))))
(br 93
(br 145
(br 95
(gateNext 7 12 0xf9125436a2505258d876d44872064213f512db039684cdb6121db0341a6c6489b27c2f9ec711f4f91fe834c94129484bb50efd15a0c951d4490bb4876384cd052b2572521b3b4f93b46cad4c60719042b1c8107d31a7d320d44ca931143887419034267727)
(br 151
(gateNext 6 10 0x7cbb43e52e3b57a17d0f0710ea18a58c8ad5bcac4b90efb12e43e564950d8cb2ca887e40d0d3786f2128d98eed21351236fb5e8992f46150c8185aa6572ed43a6cb287cc1ea2f3)
(br 79
(gateNext 7 13 0x25b4f16e6b14f3d5fa5b8fd3e94f3d64e3b476a6476a8632cb28e1e51b0863cd1e1a3c4f3889118e89d9845ec96322e6060a347848b3a9f650853f509a1bb61e184a7d441dbb60e9b2a2768f13f50343d3632d4226d5188843d4476bf5722d465bb4fa1ad7f3fe4b2b)
(gateNext 7 14 0xf917a31a6d03212c720663bec659f610e9b8c9573ce1a3b4e63d8ed54476cb47b1ce0e5f0de1966f1ed072129720e830614a8cba7a7743b2840a6c43972992944da8443a5443caca7b1c4b5326aa0c7ea5d2776c3c839499384ad06326b91918e4eee6b3b2c65cac95c1c5bbecb90c765c9ea2ff))))
(br 152
(gateNext 7 16 0xed1fa466bf4128ea0cacf32570721253cef46606486567a9e64260f3b2832523281854e368cbb682505e72705289921d6b1b7e8fd83aca7983be36ed848ed07776c6e061db1b1fb0993a4b2f2562571b7e9a690876c1e8f1d065be6368392729f2b46c5acbe062072b2072fa3c44a2a3a3d465936f328b0325b3b2b6cb0f)
(br 131
(gateNext 7 16 0x5aced0ab819591aa86d94a2bb61e3b6363cc9b5e9f7472871d2374b3fc50e223fd491ff2d24345a391b0afabb0d4b0ee27cef8da22ed8e9477dcac2cb1b544f9a39da7da5739151256ed2a2b553d09969513b672ad9e61df1b8ecec4b606b0a127797a584819035e9e72123b0f4e4cac468e143a2c0d2b1fea29ab214e6a23be324ae1b2f)
(br 75
(gateNext 7 12 0x4d9af1b13e3f48387caca1a1e2a32b8ccb4434ff1070f95996a1cbc7692b3b6363b5ff270cb7ca1ad32a2545968dbcc699324650651bbc31cff9388da3abd106873ce5e465de4751b1fe88d447fd1e56fb)
(br 61
(gateNext 6 10 0xd33fc4fc6c8dcbc3e6372717ef321a494f9a8c0c8193b40e1e40c6193a96495e62de5e3fd0946457c6c9da65daef17341986186778d8a51dc435072f28e9f8191d40c7fa0747779433061f2b)
(br 124
(br 147
(gateNext 5 9 0x3bc8135c4895a309463fdf6832bc5f9ea86881afdda8717e408953b4ee9f)
(br 151
(gateNext 6 11 0x40885245323790d40cf29b1fe87a068310241bec40dda3ed06771218da2286ad4296868c95e2d52b3ed45a8a1a87)
(gateNext 7 14 0xcba1d1c878afaa661d0cfb4d8ed8c887a6e926991977c6c8ca36889115f8a1c6cff4f9414851b50cd355ea213f1b3ee8e51d4f17f4352451e33450b976a7e06237412434b52545282b987cacb5a8250dda3b50fa396aad876d44a39da5f9df4325a8cd3d6590876c3e3a19c7fc650d2870f476573b1f62db1b2432b3eddaa8a1b39)))
(br 96
(gateNext 6 14 0x1deed2767fa1e27d0fa3943a88ff84c94908a1424b976aa327087a0a1e9d8b91db1b1070f90cac20e06a2a1f2f1de5eaa3391038d8c99090987cb43087fb26a319256909db1d)
(gateNext 7 13 0x81bb476a32869e72f20618703a8c951d3eca1841af65e546775b11d0ca3bd04ff8dddc5e8cb8da5e7dce43b8dead9de3fd513eca1a8f7756d061355e2fced4f95132d0f272b62f55b236ed1da9f1a9033b8ed3bcfd93a1e2a3038890346df72b))))))))
(br 85
(br 135
(gateNext 5 8 0x12b41d4740d21494a1a0e9290c8991b44e5a3064a46e7234e5657)
(br 144
(gateNext 5 9 0x1033fc7fa7c8b89cabcae7fdbc7fa0640d826998e46cae30d1c8d8ae97)
(gateNext 7 15 0x13160e072b35c10c7e9ad3e4c52b09f374e51e83c6c83a569ca131920725236969f240e6e307030d74132f5395c4c89a36424c2ff2068486b35e373b25a9b9a67d9318987fc6cada5e563ed8e41e7284c74a595f8d9094dd59213494c63a2defd9295315ed39691b9c835a7e07171f64252d12e83cacc78d9a64b52b46c96a37093f60747)))
(br 105
(gateNext 7 15 0xef15e7788dbe6be631f2898af7ea6491a569b9aab7a1c4795e5bcec77a1e2849b28e8e7715e44cc37ca568115e5ac244cabe26d5e3be772116e5784ca6c9dade8f0315e4dc5c26c96a3c9524223e5aaa9fb230797c89f7e88f8192b315a8995b84d84f47ad4b73d851a3d8235cb524295579844adde2d4af318f924eaf4c8af8188f30caf3050e4de2e4256e6b)
(br 129
(gateNext 7 15 0x48a84af0ee77a0e479235f85fb26764c5257d8b72e4a123d22a321e958571ac83cbd1324235cec5fcadf215cbf17e6b2565fbbe4648dfa848bf1ae4a544b717e6b2764ca442d58e5b97f2b14735a2e8da7e62306bf28d4a9b16e578fb41cbf5192316e3bcfba395d36514c70b7a395c8683)
(br 65
(gateNext 6 11 0x3fc7f9f74741c2a646958c730e4e57123232fb4acc34464e839ac2e646424ff9390c7d8bd51a57132b69d8af4da570f)
(br 97
(gateNext 6 11 0x11b18e6b1de6392e236f9237312370725cc75f196bd11e638ff23d2f2b1de3587725c2b96e63afa44ad91b9184397a1249e222a52287)
(br 77
(gateNext 6 13 0x7dc5c2e5f22f4ae1faef518ef7da0e3ed5f1b063bee2e46e3246e8e46cfb88c842bccb27e37090f96585eb2c8d95c6b7e8fd45c63c464231e12172cb4bc8ca1c3c879215790f46d2e32e1313)
(br 81
(gateNext 7 16 0x3fc3d8c67ebed111de7c87aa32f9304d79687f9ae722f64a3bcf9476631b07c9ae863ed1b988cb46e73170cb7cab6424f90d6fb46e2e3ee633b12d15ed78dc1c7da1232e8e2f51728e8cc6d07218bf096bd1ae5fa653b17e3d4bf5cc5cd624ecb464a92bc8c63c3c84a0e4856a3e4bd658a3c9cd53fd6e204a11f27d13b31a3d5f13)
(gateNext 5 8 0x1ccc744c5e8b763a269f24e7b13e8709f8da8495a3a49c77a2f2328e7331cd697))))))))))))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem closedNext : ClosedState 218 (0x2000000000000000000000000180040000000000000000000000000, 0x7f100000000000000000000000000) :=
(br 159
(br 133
nextBlock00
nextBlock01)
(br 153
nextBlock02
(br 69
nextBlock03
(br 154
(br 85
nextBlock04
(br 58
nextBlock05
nextBlock06))
(br 58
(br 129
nextBlock07
nextBlock08)
(br 83
nextBlock09
(br 148
nextBlock10
(br 133
nextBlock11
(br 138
nextBlock12
(br 98
nextBlock13
(br 158
nextBlock14
nextBlock15)))))))))))

end OMA.W315FirstRed

namespace OMA.W315FirstRed

private lemma closedToEndpoint (p : Nat) (hp : p < 217) (xr xb : List Nat) (hlt : ∀ q ∈ xr ++ xb, q < 217) {r_init b_init : Nat}
    (hr_bits : ∀ x : Fin 218, Bit r_init x.val → x.val = p ∨ x.val = 217 ∨ x.val ∈ xr)
    (hb_bits : ∀ x : Fin 218, Bit b_init x.val → (108 < x.val ∧ x.val < p) ∨ x.val ∈ xb)
    (hclosed : ClosedState 218 (r_init, b_init))
    (r : Fin 217 → Bool) (hrp : r (Fin.ofNat 217 p) = true)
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
    rcases hr_bits ⟨x, hx⟩ (by simpa [AtBit] using hbx) with hxp | h217 | hxm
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

private theorem nextEndpoint
    (hc : ClosedState 218 (0x2000000000000000000000000180040000000000000000000000000, 0x7f100000000000000000000000000)) :
    OMA.R_Green14_W_3_15_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1.H2 := by
  intro r h108 h115 hmid h102 h104 h116 h3 h15
  apply closedToEndpoint 115 (by decide) [102, 116] [104, 108] (by decide)
    (r_init := 0x2000000000000000000000000180040000000000000000000000000) (b_init := 0x7f100000000000000000000000000)
    (by dsimp only [Bit]; decide +kernel) (by dsimp only [Bit]; decide +kernel)
    hc r h115 hmid _ _ h3 h15
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · exact h102
    · exact h116
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · exact h104
    · exact h108

end OMA.W315FirstRed

theorem OMA.solution : OMA.R_Green14_W_3_15_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1.H2 :=
  OMA.W315FirstRed.nextEndpoint OMA.W315FirstRed.closedNext
