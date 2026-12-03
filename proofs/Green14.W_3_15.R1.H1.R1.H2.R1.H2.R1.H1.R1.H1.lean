import OMAReductions.R_Green14_W_3_15_R1_H1_R1_H2_R1_H2_R1_H1_R1

/-!
# Red extension of the 217-cell board with 101, 108 and 112 red

The counterexample search adjoins red 217 to the prefix, with 109, 110 and 111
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

private lemma gateNext (g h c : Nat) {s : Nat × Nat}
    (ok : rejectCompact 218 g 4 [3, 3, 3, 6] h c s = true := by decide +kernel) :
    ClosedState 218 s := rejectCompact_sound (by decide) ok

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem nextBlock00 : ClosedState 218 (0x2000000000000000004008000011020000000000000000000000000, 0xe000000000000000000000000000) :=
(br 139
(br 164
(gateNext 6 13 0xf325a8ec14649a72f15a8dac44c5c6bf0e37aa548dbec7d8bf41572639e669bf4628fd56ca42fdf70d1fa82b3494a1a3057eef)
(br 156
(gateNext 5 8 0x952bb052b4fb22a679f6918cfa5bf5011427da46cd)
(br 167
(gateNext 6 15 0x12d2b67992bbba366bd0479d2c295e66bcdca0b0d350b9acd0c38e5a30dfa30e0ac10c9a09aa589866b8d753c8c9090b3d6ba56afa8e9415657e808ef66cc42562a8289f60a42d3)
(br 155
(gateNext 6 11 0x3cc3cdd74b0eb79d4475abcd70eb79b4cadb8cc58fb5795b545af430f3a89c68aa87411d660a2a3ee62a09e6c3)
(br 152
(gateNext 6 10 0x1431ea792ba5695996c84435921e54e50a54a0a5ab11413cb345ae4eab94361aceadaee38e8251ddebf)
(br 145
(gateNext 5 12 0x82a96af282c7334bf0bf45d64cf086abcee35d7267ac457b0c6b9ea61adc7e9eaa7)
(gateNext 7 14 0x50d511c679d0450dc7594ac978fdaca827a8fd575724bdc71515752e8238e8e77a1aeb29652d4175a17291e67790d568a5bed4f3528e504fa4bd771477da555a3cd9a5ddfa3ecf349e864443f68759504cd8aa94504d37e9d634ceb569c67790586b041aa73a1841beca14a5863ed43498d585b3c63959aeaa230d9e60a324ac79d6e832d)))))))
(br 119
(br 145
(gateNext 6 10 0x26cc2cd0f63ad6ebf17ea105366a94728c75faac5b9dc5f95a578d54094231d4a4354d504ad55a548ea1a2b556156d52ba9b1e295294eeb1)
(br 88
(gateNext 6 11 0x15715e7728e4863251cfe4ac1c334c286c5422b4d2ad4779c9c55a16c1216fb22a8e8f242d9b310fa848c2355f62859aa5)
(br 74
(gateNext 6 11 0x31ab488a4c5299a27caf56a62f315e5f8814f91e988fb0b15a79a6c8598e6497e78aa45fa2a3d90b52a8498850c2c63a8254a322fd426da695a4561aab)
(gateNext 7 18 0x449d74741d1b15a63c2cb5a17292628a9424e5318e8a151e522de3222b0b106a9526824c5f693b344495a54c854b15a668bf49cd452d3e4dcd58596f1115e84927509273c9f64554d9087933696f32325248c95f0b2dd294d463a33016694742d19908b742d9d27eb26b982a518a5f83cd352d4362a314d5988bf56856afd821b45798f2152aac668f323a79a52cd25288d2e9a3cccd988a5ade0e2ad835f))))
(br 125
(br 69
(gateNext 5 8 0x7f09586b3c2c66a908f69f20ef319e5fa4c4f89372a4215b2f24e1aa7)
(br 164
(gateNext 6 11 0x2f621556e546cf113e1a70713ebf4ac344bc72d1e1a78a33290eb5f89f1475fcc5fa4ce9b35152a514d4ab144be1acd)
(br 151
(gateNext 6 12 0x172909478687f61a7ccf4dd0735c6aa9a50d1334e1a21a953c64220ee55499aa713e759e2869ae27d722a54a4259e5466f350778689f5c91e436521de6eaf)
(gateNext 7 16 0x6da6860d9e169544cbf09f8396fa68e585c840f25f8f356a7cb14869a35c2b53f4729c56cdd9e27cb17e8cf2b4bbaa4f35289ba9658a7c6a95678a9c3b93ecf0f1a3afe6266cd4a6a6e4dd9e8fabe354cd243379ac443ae8e354ca2fc85678cf2c53e2a3552855b0d086a555ab990da397310d4aab54e33ca958a32266958384999f4756ca3ccd0742d7f29))))
(br 128
(gateNext 7 12 0xfd30a63c14568e542afc2fdca17e6d4f8fa7ea042857e31e0a396228b1ea638e54ad7ea91771e4c391c34528e35f90da58eb33d5a6bcd463a1a4360a5290d75a0ecd1ca3361a47af66b9d622d0d5c92b6392b4355238cad4366b2f)
(br 117
(br 79
(gateNext 6 12 0x12b48490cbd350a9619214492d9792750b3497ab44be0aa5394979870915a669425cbcc41e5e678f1868c3304af828ad2e5e695)
(br 83
(gateNext 6 10 0x1270aea3d9c72a1a772ce1e6d316e793b98693212cf21a48479498d54094a21ab7a1a2ca1cac828d51869519e8b868d5549e723)
(gateNext 7 13 0x5fa6c5fab45fa8450b3c5c93217e77568e541d430d2945b9e623e0a528fe678ad7899a20ab723e36a918626d9e5291e79a545b856a6e424a862add4a5085d1f472afc72a3d1d54a6a152b72b46124e1a2a4b92859e8b19e62905918a93965e355e6434f22a54a414c3424ad15af30f1a3c8d2aaf)))
(br 134
(gateNext 6 10 0x1074c450b14524ee1dd164f8b790ab51512f838d741e469525e9193548daea1b3ca399ea58a8cc4c4b4d43918d33366a33d472a2acc8cd34a93efd)
(br 154
(gateNext 7 14 0x186c11476091934e9af519a3dbc44fa4218f096684aa7d5a2554e23cbaf31132ce90a7c4aa2690b1de68d8d54749fa58f16b890bcdea29c9098ee339461b5e87311ea3b8ad5c8e33c4f60cd3c992f335c5cb4d1398856bd54a2b5832f1fa4a8c7668f33d52b17e47256c51647ab5cee34cf335d723cdcb231facf)
(br 114
(gateNext 7 13 0x52498864d352af317e6a9af231fa1ed314547ec8d2a6bd0452e9a96967919ae79157112264a9237e99f2913e678651e4c928441ab6b30b083ab5311e4c915b374b5e7210d39b99e29d1d23aa94b453ab5e72f)
(br 69
(gateNext 7 15 0x95a434d4152d1e2ad474fd1ea7e9239585bab4c931482a952d908c724d2a2b553ab5748e87b7e869a942c5a74fae8f14bcd34a65634c2dcdaf34164231daeb9079528c54c899294f6295051e2a79086f1e67b3f52a3f52f0f35bc85523cc899e651ce6afb1d2b35d26771ea90b3c56a0e255e711)
(br 144
(gateNext 7 11 0x66c1c69a0ef522aa68933d58e454939ab4d4f8d55c8d509fa1d354a31d4d33464c242b6824e54aaf4abcca19434dc4fc1cc3799ab111c6568e39687d3349513ead78a1220ed515ecd3249b98ea579cbc9398e27cab52a3e31e630b)
(br 149
(gateNext 7 14 0xc720ec32ac5798e6b8c3304acabcb92b52a27d6231d377ec2c35e166194259d7278ca4192e33554ba694dae972568d75acaeb25e32f18e94a861ddea6b86bd3483a5463d75e22a2fd5cc8c2a58691c4442deacf)
(gateNext 7 13 0x66c7466aacd305b19c91dd59aa8afaf118258883ac4fa4152fa6bd43ce3a262f35587996e52fd23a2fd057e8fd79905ba89535ece62a5f0b1621a7055298a48d9b2d1e68595f3da2614af3998f5474f11a75f2bea7988a5978fd1e29542e463f4f56b94d04ba88d7adaeef53f485cc451e3315938799ec7ecc42594b2f14b2314a7ac5572336235d))))))))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem nextBlock01 : ClosedState 218 (0x2000000000000000000008000011020000004000000000000000000, 0x400000000e000000000000000000000000000) :=
(br 140
(br 138
(gateNext 7 13 0x2ba5d12f86ccc819eac318e4369a2bcc3609335352e8d0de711e67f9ea4d52f15eff868c746a9c30d034acef46ce443562648a6bcc7b1c47fac4bf1e6c14694741d862c4b917ea12d70d3bc589bd263fd0767a2c81846a9dfe77a66cd)
(br 102
(gateNext 6 10 0x29cc342453a623ed1230dd652855beca52455a3fd5e4eddf350eb4f86f30d2e30d3b3d9262fdff0d)
(br 137
(gateNext 5 9 0x4e4729aa499163ad1e394c34ba74609ea8d13b4bdca51dea3d68651c81bd52ead)
(br 70
(gateNext 7 12 0xc3296e52daf545c79d747aa6653a2eaeb1c94b047d947639fe3fd4e3062f0d129729397a91e3c8613d472df54a5058a2534bae9821f72f194c10cb1786a5c40eea1e76d40dca4e436db5eaae8a72bcb12b47fa0cc3262a4c5e1a8b)
(br 86
(gateNext 7 14 0x116ef12e13a73388b257cd452e6a4d52b45e62f5165aa93b6a888d557ee50a572a925762f2f1eabe8d59a86a14b31ae853cc69b211ca4d4d57d95d53a56396121febf2bd165f47fd762f431fe1ff2f3d8ea29d3e3fd5629a3764822d4e84ced263ec424ef6f4cc4bc6e979a8fb41c4fa5c8ba38cf3fc535f6933075d949494be2f0d206485ca33e1b1f)
(br 151
(gateNext 7 13 0x305073fc7aa1a3d50d4ba747a9fe4d50d4e8f52ed344b8973ad875d18a16c535c9b44f9ec435f63d68643666cf14d86a52435fec90c33cd2e678d5839fe3ecf67586d72a849a9fe8b86d275aa79860c35eab10f53ee9aa5)
(br 134
(gateNext 7 13 0x4cd0926a13e937d99e1270799cec608777dbfc589fe8b2135d276a1957679aa304ff484d54f87b3041eb3d5d1a73158935a393383a9c7a9f6c31aa4994d354c35f95d30c77916933fd63290bf52eae4d68717)
(gateNext 7 12 0x5754d29efb1f7111d6a6c857d1037d8fb84879ac51640ca1a3f210fba6931909122bd9e2bedb354eb5479b943955614ed5578e563aba535722acc539472c2e426088b58d54529315d4fb1f66da68d5162a198c239f6794e9352feda0df4d30ca70da4ea5d1ef5))))))))
(br 138
(br 102
(gateNext 5 10 0x57bbc19eaa30d424192e4a4f2c50f2b1cc48198a7caacac879988ca90aaa30e530d)
(br 134
(gateNext 7 17 0x1fb290fd94929499bc4bcf63f51a4be464c5fe4995d5893534cc13fd3ea720e979ea3d646c3095b0d332668da695997aaef90afaea0e3d5872116230cb1538b94f842cc5427d14ea6942838eb62962639316095d26ae34cd5e9919e4c66a91a767f9337cd0cae8a96b8ff24d8e2533383850b0cc91528d4b858992cf0aeff1fea3a4d4e8b26a779f317)
(br 98
(gateNext 7 13 0x2be9ac30faaea943ea6426ca53e8da9307db6a7c2e53e608a5498a74cd541bd1730d5e4ac592254a38d2b4f89ccad42538c33ce3e2eaa7899110f333a7c81b0c4f94e9383a34286afa6a6230d1a3e4ef4b8732beaaab)
(br 80
(gateNext 6 11 0x256989f28b92b9abf4e517e5360a4c92b2296d528fd209f4172728869a395325546a38889d0495cc5fa8d1374ad29a68db0717e5d)
(br 130
(gateNext 4 6 0x63b8c7ec7cacaba4869aa3a6b6d)
(br 82
(gateNext 6 14 0x1550f465182aaa0c5c95231c8b6b89b678c74793e6094e8d2aa2e47a2a4ca2a48b18ec129d1a971fe7aa9a7188d35c4b9f49f5c9e4c91723958e4caaaab2829c91eaf)
(gateNext 7 15 0x14d0b2a1a42ae9e24caa460a9c4e5528f1fa186fd53cc49c8a94acc798ada8b94d505ea72ae45393926a8bbf4e55c93264a7c7a8b90d77a9be663d4e51fb31234af6193253aac5a5415555d988165fb412628d3e48f3c5217a8cab11867f9e2be8fd23c46aa49708d58a9d397a8b15c8f12e59e182f54994d4c8f52e53e7d)))))))
(br 134
(br 139
(gateNext 7 17 0xf54dc978b5d457e51c934ad5b47cc49a8cf2feda539224d5237fa663f5a63f5ae55dd7490b9a48bf4b91e499514f869afd4e20b49589dcb4adeadabb091fa3d58e3b972645624c57ea3d644c8d52c4ca18d925747fd251aad167a8891cd533a4b8c6992b51dfa51eae4aeb22fe924ce5e3adc624cc9069baa355b29)
(br 148
(br 103
(gateNext 6 14 0x60bac7f1cca8aa481b94609e43ed4e9d12f7d8bf7e93610df297107618ee4d9f47f9f75d0e641c9bb3a263965e5fa57331867d8d599abc2fd523ad5e4e9622c50624cf213c83509928b)
(br 85
(gateNext 5 6 0x2fca7076d7246c717e668fb54be430e06779f697)
(br 73
(gateNext 5 8 0x51c84bac5d60efd14e58b0483b1c609d6ff1079dbbc6987f5891629d1a304f222d4228552f9)
(gateNext 7 16 0xcaaaa56195559a8fb20e653f6b214efb9796740c2becf071728ba3b0c83955aea123e4c33f4bf99c8c20f5591cec538ca8116baabfc7915e3fc7b1e54e4cd361ed2e3fc7b246eb4590314e6a8fb579bc5ca0451dfb2361a3410caf22c95a3cb913a45871919ec6a9d5860af25b0c29cf72358842a9cbf409fe3ecfd3fc54be51aa129a56838a9d8230e0e4b9dec9))))
(br 127
(gateNext 7 18 0x5364e90d552f1e4c91b4a129a90bec75a6a48582991c697921818b2d352621349a1a9d132d64854e7db3ca8be42a98215cc52acb93c89d305923ed4269cc4424ee5347b38d5150cbca92526127753943559515e43bc2453d3537230b11528d25693539214c4fb4d467926a73b947ab8a76b98e1dcd718f234d532526128b)
(br 144
(gateNext 7 15 0x17453aaa4bd641f6b10f699979063ee7689b3c97a764edf62066f53a129f1f6788cf82aac9b8f54165ec309f60909579564bd723d586812ca535f626853bee76828ab729dec90f66794e8496b759096093b3c60a9325e50d2fae91361aa24169aaa9ca77a1323)
(br 145
(gateNext 7 11 0x26caf18e7b33cbf1fa26781a4d74839aec309e8187b30e660c3999ed1613d9eaba5c1be6635d86264ee7c881b0d2eab20a838fd8187b978634d44e9edea4d5491edf2355563ac7e9fc3fa74af16d86a70ee29c977598e69a4e6b8bac1ceba49cb09)
(br 143
(gateNext 6 9 0x11b3b266cf57c83d1c589f2ad38c83c9c638f96196b4f8f94b951608eb40d9e33ca8cac7eab54f35)
(br 141
(gateNext 5 9 0x8f2bc61883b0d16cf28e3b8c3678c382a7630d1e9f19e0cb35a3a0aab98e930c398a8eab)
(gateNext 7 14 0x10330c29df6619e33129a52d5640d86a393125cc34fcd441cf69acec3ee5e61b04a194b9abac7aa669d9039ab3c78c147e9597c9d69d8c3609033ad9e14e9f206cf1a6ab26ac31eac94ce632b26a206a71f2c31a6ab988989ed826390320698b0c98aace34b9d63ac3ee5e37a5c7f26d9f13186ae8fd34ce39a9435347d99ea3cd505292d39388b3accf28f7550e264ad5693))))))))
(br 102
(gateNext 7 16 0x3bc4bbf411cfb1fb1f1666a9c8ca5053a78ab47c8fd213133ec7cbc47dccc7d9871f9ad242378d3c66a1e2ad30c63c6dfa4ecc4a0a2e187313c861c1c789fb1fb19075794d8d93a84ca40f47cc266a329e2156f198a93212d311132214792bc449c4773bdf24e6521e33990955a6a22c5)
(br 98
(gateNext 6 11 0x13511aaf294b693b090ef3edca9aabb212aab90a772c4453bc46198e14eff1d6e3958f94d62638e3e3e60f05105a6909aa9ca31c9d1de77919f230c53b1d1a282ef11af926b130a644bed2eab)
(br 80
(gateNext 7 16 0xaabe417331959177d8ab30cf90655cbee96589c6525319b83548cf95f83e986b9263272628d3ec95ac494d2c7dafe3e28f3118e25cbf98c8c95a4c98a7e0e4ac5fbe4b6a9479a5caac1c7ca572389bf48397e3f5f2e5139ad92329457bac4bcddc63f56d3ae263e5418f9490c3aad060f0517e3e60a3f6aa3e4a525755257059aa5309)
(br 130
(gateNext 7 18 0x2cb492721566d6b86b9b461ce6863e6fa30c618f2d74ebd4a4aaa3d49cd548d2cb8c574a730e5630e368b84ebd52b9aa3c959ea529493d47ab0d7d9c9f40f46d50cc17a87ad3692aa85d429ca25d3ac6852cadfb4126e1af499c96d3d68253539aac1c54523a49ea60a362cb2b0935ca2d3a2754913b2f2baeb3e66ab687ed2683131e2a08fd1874d5cc7ca6abab6c2471a3f11)
(br 136
(gateNext 6 13 0x9d23ee53f47d9fa7112972a2c4de134d156990f107d9598f557eae449cbbd65fa978c7839aa7da2e3ce3e575de1fa3d9a99331)
(br 132
(gateNext 6 11 0x4a4ef226505ca7ebcc72cec2acb2239ae8fc8c505ca918f97ec2c7dbfc5293a49d2b2568dcd51747dfb491e4c9)
(br 148
(gateNext 7 16 0x14718d5041acbd5a2d6ad0df1f20547a6825efb1f34f568fb5590abae5262504a0cc46391eb95295629ea52ac8fb8d072fd2e4c4b9262c714ae51731f4d9755b55e0f48d2634b2fca7abb8523f59195526141de07753555d588a09f657656c2cc4651af4947d5afd2922ea5f4753ccc465283497ea745d55a2369258bc43c8f93c69215b556aadb35)
(br 126
(br 139
(gateNext 4 6 0x5f5592f3411ae7dd249ace575)
(br 145
(gateNext 6 11 0x3c4ff4ace52fc639f295c1caec4c8199e26d8e78c7c20eb9819f22bac75291f55a5c29e624c6828f91f9990361cd456a62235728f91f998b95558739)
(br 141
(gateNext 5 7 0x10b217411f33319e8b3ecc31f64c552999474598f35)
(br 156
(gateNext 6 11 0x539632b2169ac7cc314195b1c95ab2d326a32a9aa0a74a38f195a2c4d6ce40d35d5c9c7a9358fa8eac962af)
(gateNext 7 13 0x5050b2ce296ff6b9865fcad071f27fa8299a5713063282c74ae273b1037f8f979dd4a3861d661620747798a7394fb4ae7625ca92fa7952c7c9595550451e632703555cac49dea4c6268f292678f31f539370bf98c7df640c9f1ea795c96f23f4f13a9b2fce31f69f3d453cad861ff5133d165047c94d3e6ab1f1872b3c66735)))))
(br 78
(gateNext 6 13 0x45c47963411f6539e4f1061b5c9a8a74d6d630cf2408631e526fb0f27d0fa7dc4dea0c3799f640d545d728f3192bebec85bbc64a2e9b21)
(br 62
(gateNext 5 11 0x2bab111aa73c4c91e46ab0c4ad924197ea0962c11caf92e431eda2a4b17aa9b21)
(br 120
(gateNext 4 6 0x5755a2b45ad5b5d4d662f5)
(br 156
(gateNext 5 10 0x5692b15a18cab4d12fb6c851aae85c91a2958321a092b045921b4caf5)
(br 174
(gateNext 5 11 0x294559fe45ab4529b59222d6b24ed315ae5a086d478c93c8a19f62b6ad91d0642f5)
(gateNext 7 14 0xfb1e879a68caf508da688dab5ca588f25056518e2b54d26b5193a2f6b15a12ead27a940dac950575a6ad28f14a469e456a46ba8f28ba0deb311261e556526364098e2823ce6eadaa86d1a42e8990adb43955a38883bed311e6ca8d7a8e505ace6918d2ad7298755262f5175aa1aa8d143b6975468f2f51e62adf63ee374d5280f5237aab66b21)))))))))))))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem nextBlock02 : ClosedState 218 (0x2000000000000000000080000011020000008000000000000000000, 0x800000e000000000000000000000000000) :=
(br 150
(br 126
(gateNext 7 13 0x13eb902db799f3d09f7dbd449caf7da970d24e7dc4c89d7c33e9628f0d85afc52df663aae8f0d3798fb5f8f32ed5a8699e22666638cfa5c7c438b90ad76a396f27d5a9c89f52e4f4f15315ed37d94b799135b97e3cd8f37)
(br 124
(gateNext 7 13 0x32a647791271d5c7299b2f1eaf31467aa344f51279aa4304fa3051ea52929e93e978b752a3a3e8f372a8438d4b391d6799eaa79de294fb3be6e304a4c2d339488fcf5c642497bd61aad037ab45b8ddaa224f55d8f22a5ca55d1e31c77add4a394cd2968b31)
(br 121
(gateNext 6 15 0x4c494a332f1cb21474cd0ed3d46b1aa9fa599a52d2f90a6ea3bed132beb71aa335423e86ac651f094547da624651f11)
(br 156
(gateNext 5 10 0x98c4427ede35706a3a2719226cf26e4f5497d9db051057dc2d15)
(br 125
(gateNext 7 14 0xe514a27a7c52ad654d6b47d5a27cc35ac9372d2cb784fa4d6ba583913e228594b6a94b44e5ebb0f5a5a5f4114b4bd6b42c5fa4e1a39456977618c90d3142d4f622910875d8a7cc57e2949f1d68757b4c698ae10b43d84b22b69f9a95b6194f5fc9a9cabf3bca5c6527271a6678eb34e2347)
(br 133
(gateNext 5 8 0xaba5ecf4cc4ed762ee663363aef29297bb4c7232d3)
(gateNext 7 20 0x294bb1594449da22bb3561aef0ef3942b4cd77aed6b86bac759de8f05d9caef30e1b2926671c7c619d7130eb82c8428ca9a66a58c6aee7647bbe1b1913377cbc82c74ed0728cddea3a6e97a0a76a23151c6d30b7779a676897b146abad0544ced5d90d284c54f8eb3b4d58c9335049f232868bb8f992eb44d5a232d58ec242b61a4593d8293b26675c3491bd5decf)))))))
(br 125
(br 144
(gateNext 7 13 0x98ab54941472c6456bd49e99a46512769ea4f4e527a9518b1918a85a9a0462a3225f6f195ea282ad9aae49c89eb94b6ce4a752497bd69627e061f2e57993569cdc728a55c45a27d399a8b9429398f8f54c5191eb5b7983724d5a33e269d0c55067aa48cf13d79abd077aa6b29)
(br 147
(gateNext 7 14 0x34ca2c14f53b491173193f44bda70d12282a82c126a0e5725495a2e54a305fa9d1ca498934e93e21e8260bbc698c324cdaa489f608d530532bf10e859663cd321ceb65053e1e76969817d6d3561abc80a8e16d1a728732bde639526a7)
(br 129
(gateNext 7 13 0x5fd1f14e56952cf0ea80873a38c1489762b5060e6cf1bd4e83decd327297847568d6871479e86d9a8c12ec8fb4c47408bb06b97dec8b5ca6212d539b86b20c45b4c5991d3a9f04b94a629a89ad3d3e2ed0f43)
(gateNext 7 15 0x1194bca3aa654d7731232a593d8fa6e29e625754b3e467c1482cddd739272445396997685bf454d4775c8cb0821d2a256ded327b4b216a5986a17ea621cb3d758a2bad8a8c867d2dea51d6f5fe1b29222a3a5e2fc67b0ca4a7d4114bb4b4dfa52cfd1d6d34a67335))))
(br 145
(br 119
(gateNext 6 14 0x13d80a1a649e47ca952928ab0dfc67cec86961445221e6832720e3e66693c85390b08eb01172f3485453ca528893352a731521aeb)
(br 103
(gateNext 5 7 0x113434869864351b051d6a5967938eb5b8f5a7c0d43)
(br 95
(gateNext 4 6 0x793d4f92ec9e8f53b666516123964307)
(br 91
(gateNext 6 12 0x27aa090d2be8a61bf4e31158fbcc55d6f1ca5f8f8d557b0e2be8af920e809e68a93d728a29ab077e8d533471ab513349bc83bd43593757bac998fd1e4abc163f03)
(gateNext 7 15 0x1fa9993d57d3328cd32128f8f969abd0d11d0f0728635602838878c8d5508aca66af12aa744e3ef31593e50d4650523e9ccdd5eeb09ea1e3f0326e3f4a722c2bdfaa928d1a44cd3282a326f05528d34355f2be814393723ed515f4115e8d798bb718a7cf4a78188fa1aaf7594b4cd773ac9ec0c2bdaad30ad326f2be28b0720f5f379e6c7)))))
(br 119
(br 147
(gateNext 6 14 0x404f54348756c84d049e9e68494b529264f50e4352a425469090966c649984fcce3242682718ad43afc4661a4668a435da4663a79a8515)
(br 156
(gateNext 4 8 0x1214dc99c1d111caeb19b01454f9)
(br 144
(gateNext 5 12 0x1c6c523b07524ed42c59a171926683afc5fc45153d4f9)
(br 138
(gateNext 3 5 0x27c21e6657a16bf)
(gateNext 7 17 0x171129a5b251942ca5d053b2971f2a60ae877991fa1cdd1d192569459b8f3324c1cf852a6f093e4648ceb72e44655a8b10b8ca7464b050e2e571304be32443a2cc1424ad147292ed7e435072e31910ebf232c121b373e55e233292b6af17ebb8e886b2486a8a7aa6a98c64629eb41176b5c7677332c28e90d33499a1c86c74999ac86a129526761212a38c872c2472d166e18b099794b889f2eb)))))
(br 140
(br 144
(gateNext 6 14 0x79cf4b89e6414f33ca269d2ba79a94818f340c422e57641d4a898a5b6a16aeab4839ca41d054c5d671a34cd10575b0a67a62ed20671a62ad9daf5)
(br 122
(gateNext 5 15 0xde0ea45d0d316786faf96f0338cf320628703829e69f19e9491a988f393a3caf182bf2172f)
(br 121
(gateNext 6 11 0x514ed2bb4347421d5e20ed54dd3e426868ecf5130f28994a578af4aa3c83872c0eaea1a231f27a4f51d84a4e9c8c74deba3b6172f)
(br 118
(gateNext 5 14 0x13747420f0d4dcea2d888c1e7a98a528ecccbaa0a47ce44f612cf0ad84cd527)
(br 134
(gateNext 5 13 0x5da3b33635354c52915b3711da2ceca2a135327b73276a5a8d27)
(br 133
(gateNext 2 2 0x41501)
(br 102
(gateNext 3 5 0x8b15a8e93982a4eeb)
(gateNext 7 17 0x51c745d2948ea9ce323a4f5725ec5d13d72c0d092f72f58467c4d4218b1d428e54f52220b3d529034abac84a8a809223568e272e5369132ae0dd1350922eb4063b0719e4f87930e0638e02206e583883b950e2bd2a4cd079785cb96262dd071ca7929482c7430dd68f1cb1384a744168e4ce02315072e45ca545ca7c53a2caf75a34a289f17c94a2cb7818af0d557c2472c0c52a7c84c7dd6ad))))))))
(br 95
(gateNext 6 14 0xfd4cd274bc4c461bd666405058a95790941939439b90588b8c9e8a3ccdea7c8fd7696131e6e72880cce12908fd48626afc1c2f8735b81bced8b57d263f4a14395e286274b266cf)
(br 133
(gateNext 6 11 0x7eb4c4c5a614ae341e9e9f20a34d054f9771f0f98290769a1a4e4d3768aec0c81ce66e43469c1d432f1e68f23e26705839e67a99221ad397a42af14f9ca2a90a663d66ecf)
(br 122
(gateNext 6 11 0x57d331faa0d14939c68f4350722681881d7e0f2913ea591e57cdccf2069e883cce762669f9b850d3f039a92140e5e4751e579354bd9e27c4eade4f05)
(br 134
(gateNext 6 13 0x20e7189f51ccd2f49c93b3c3793e8f91d7c8ad76976d30eb4ce0f370eb69c541e696c920b01266fd)
(br 155
(gateNext 7 14 0x4f4872e4c530cad18681bac52d5e3e6761ae66818eb474fd22b2927b33509053e53f072960966f2de064bd1f7585bc0d1f1327a7588e93ea115a9583897c1e262c31f13d83a8572ed22aaea6a4568a3b62331192cf0a134e3e5151f9793e44d1ef30eb3793b4fa9ee3)
(br 131
(br 87
(gateNext 5 9 0x13b2048fa0cb315a39a3a7eb4cc92668290597a124164234e3a9d23e998eb3f60ab914329)
(gateNext 7 14 0x111424729e6455932116d82880c147310182b0c8abce3f331055054a7eae64cea689ce43c94a64a27310ad37a0a649fa4fc7427e669c9d63ac4fa046f1cd933b29e8f876d7d9299ca48a8e52e4455cb3d69a02325018291f3255b8ecbc809fa4be2a8e92638d1d23a9eca5921fb1f1459cc74998e59c87951cbe0aa1))
(gateNext 7 15 0x314f340d531e6ad20679ca457d4b81a767593d84b4c52d459e89ebf66a3252a90a6662c146488acf5fa20b5f768b9a0a634f16154c9f9ea4299be453e7a27592478af13ac947d1d79a5e6699e82c042db3d828c333cd35398e53d0e4152f33d6e416be4250516e8f2b4b97584ebf5e71316e34d0537850c146a8f24150e518bb4695a30d9a8ec049ebe53e1519ebe63e16f05479e6e3))))))))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem nextBlock03 : ClosedState 218 (0x2000000000000000080008000011020000000000000000000000000, 0x400000000e000000004000000000000000000) :=
(br 88
(br 140
(gateNext 6 14 0x771ea7d8ea4d8f54ea2c4fa3c7f93e911fe3d4f1aeb1c18d3e354ad0f2a527517210f3638c77aa34b59ff2b07b7f89f7d9e28a99e619d73526a5255d7a96e849e717)
(br 152
(gateNext 6 12 0x214d513aff1e71d15d86845c851a2768254bd4276423d63a94d54aa9374341cb1d1b7abe4a6aba0e5f68d9aaa523a86b343e5420f2f5aaa82b4cd4799fe5548d505eb15)
(br 92
(gateNext 6 15 0x3d6928b1b47dc347f23caea6c63a1a6f1ea79a1a9f206799dc869f631cb781ccc45b0c31d16868fb99987350fb459d717)
(br 125
(gateNext 6 10 0x83955356530d14d7891af52aa21b597aa9b212953913e568c38b99a2fd5234cc390cb44359e758f55284b1ee6735)
(br 155
(gateNext 6 13 0xf533d150c6399a627dc76b21a7a8f54f9fe3e6922930d1c8f9509e6a715b41424575ea1ce6b170fec3)
(br 137
(gateNext 6 12 0x45b1c7cc341c61a3ae6a96ab486a74a4aa4264a73c6925566a31e669da2aa08e396bd423cc77a90d3d5364355b43)
(br 131
(gateNext 5 10 0x2ab0d4a456be4f321b1d14d86b8c82bac2c779103869f54e49e664868243586f521b15)
(gateNext 7 15 0x414568a4c8dfe8a9aa1f3052b6a6c85295647cab5154699f0d2aa184f1a488abc6562dcbf45e86136591f27125a86a2cf222d9e2fd515064e14a40e9b494ac7cd0c29d1723117459c51af51c67f9f21e4bf16f231fef11e21050a4e9ec7fa34730dea57a8f14355a3d59e38e164b5e67712ba190d31d099190d99986698f57f942d7))))))))
(br 102
(br 125
(gateNext 5 7 0x2130d22e81cd4a946c86abc86a2e6190d2b5532d)
(gateNext 7 17 0x283493acc340d094452d20671c34a08a6c04f12b5c63fe1a9d90d9a901a4caca4a5a8697e283019590d56a160e6c514ead21ab720286abdff4328231e5a23e3650606849233ad3b1318ef31fe819d626cc3898c379cdc26ac743686898c74050d719868b8c375c645f85b96ca131d014e9f238d0d3c8f18dcc46194e40ceb4e96b30cf229cc3579e6434a6be6663ce1307))
(br 150
(br 125
(gateNext 6 13 0x45a1a9730cbb05d45abc8690d57987670af7290d56cd430cbb1715e5ca7c50a1a434e52ca122e4baa36ad9a8c38bafc868e589a227a8f55faa4869e6699525d98a33d8721)
(br 155
(gateNext 5 10 0x50d131fe85d74c73ac75c251715af338c719e6c3)
(gateNext 7 16 0x5ac69c35010d37ad05191a70945c5bd0d2a437e2dea43603331d6c31fe294a128eaa9e5218cbcc316b631d353fe32758c78094d405523d61ae31fe5dd23639ca21aff31d691fe9d5499e4d5e675c4c7aa1a15c7fb1c972dccf3ac7ab5c6ba66ba31d49436665443fd1675d7471ccece26b0518e7995d6b8c793bd682484aec34d73e6123ccff899013cce34358743)))
(br 95
(br 86
(gateNext 7 16 0x1eab708b3d8cfae8c9998a75b839bfcee10d4b4cc343d4ff4699225d6e4494b4cc84b29cb2b1f71725252e863ae46f91fe3ee66435c688a7c435ca32c24549f21f28b5b99e3b8f53e53e8bc748699e6a9ca3fceb49d3e435923ee2f35)
(br 142
(gateNext 5 8 0x13743446a0ae33ac75c4c72c64cf26e949aa6393f07)
(gateNext 7 14 0x4053314d80d05094445c9ab214a43fe1a20f0d3e5094a5cb4913e72c644f86d4c8fbb294d9090714efb3e5cb310fb3c61a8a899c36ce3c6562a6425ac46d04fb7c88d60d54719aa849e2729312e5f6414b71aab98990d8cd744342050186a847dae5aa3acd461825a655e434c1538c94888d265012b3155444fc8531548c11233250aa93e8b91728d18e4f9f5360daa91fe7d152913556ef5)))
(br 137
(br 91
(gateNext 7 14 0x11d132d34344c9869d13a9b1498ea2a1c4f57c8d73d61a4c6763e5039bdec389924e8f54749495a2b5ff03308d35ca2c818c63e536104f93d89bc0cff8f206868f9435e2434f5649dc7ca1a8acac3e9aa4e915529e45068e41e66c7)
(br 75
(gateNext 6 17 0x40c13d5a1caad3049b3da470d3cc3255b29192a50b7371033d8f5609e69d314819cac308b819ca529033b8c3798e54366ab915a0c93dab4b91e7394e87b30d16a907aa95e6c7)
(gateNext 7 14 0x15d1764ad527188b3ba3cad2a216d1e18c8d458c73ba9c396ba4e8c75d95a8e88b29cad9abcc5291e2eca5192c1454795388f5ca0e7b17231d0d176314f269d75092af4153c8c1ca5b5391e21b0c5d8f12844ca04329ecd30de549763d8f31ed5a8d0e5619e54e7f0ae3e4a92948b0de8d182775385398d8e9b0609dcb63ad363e4fe16dcacf)))
(br 142
(gateNext 7 21 0x10d3cd171231eb5d2076b4247ab0d1786907639e630d7241e534914d86a6a29303a39ae99d9c82bc45d9073d478adc7ab0cbb311e67896b69881bd53b21a4f4ce0b55212eb0f18685393e628b8f545c8b9d76b2bb0da4b8c2d68d116f11e2c94cc71b0dea434d7989d7430f569931a18f5799d631c9f71cdc3ad3a7897241cf3468eb3c522435424355b19)
(br 86
(gateNext 7 16 0x53adc459194f936d31cafb33cb29aa34dca32a1a62a64a514a79a225be46973246a9ea71ade64cd4434731aa8b274895b445bd46ba455e3ccd51aa86a466f5b43554af54b90d21a7aa5cbb3d87329a6f5b445bd4298c6459dc7aa1a7b53854abc575ca7aa5c54a2c729ea1bdaaa73f8f508b7abc4a91d6e51ea86a5d6e3ec7d98b4146457a8444b566a5d)
(br 134
(br 92
(gateNext 5 8 0xf53fca1c6469a06fb242a3b0c409869b0f29491b828f19aa03331a717)
(br 96
(gateNext 5 9 0x1050ba3c9437294327d8aa71f6af1eb171217a9f47aa0a9d)
(br 97
(gateNext 6 11 0x1caa74d4539bc2853a7b20e972628f1f6af1237a9cb051c6072a5a469d58d09538f15b871578f54153721)
(gateNext 7 15 0xbb18e794145d9ec414c713d4e6b862a9d362a52f230f95dc5c46b3c5d8f29f2323945098b05a48b4b566a356b2396aa314d594abc72932628ff508c51cb31464f13c8853160ab70f1464789956e5655e2dd4254840dcab716f19424f20c7238296912e79174cf9a853c0e529d11a3d4b19a6a953857bd4c91fec54c9ca07b5388b91adc45aa45ba5c5ba6c83b3c29d6e9f20aaf4ea122bdf721))))
(br 174
(br 140
(gateNext 5 8 0x9d174b7a2e45d72294afa1bd49093f152342dede9b8a52dcf2888629751ae5)
(gateNext 7 14 0x22b3115295898a9cba31434d6e7d908f21e58620a6d57905292b731479242c32bc828f3234e8ff3c44852ed515e45c8e86f51ca628a72a5ea3d72e236aafb20a7d92b50d15117553edea27536b920a2e9ca3c95e67943415ae2bdf60f2f52bd8630cfb5ccdc6298631d725054d988d317263bd529a49414c43d4f33517253c86864145493f2b578a92e463abe6ee3))
(br 78
(gateNext 7 12 0xaac843164284888a324657279aab94ac8ba5044fad8aadbd9e549418c95b9c86ad54a5644729868b9e71af52864ae82848aacae728b96338cc329d3349d09a6c1425d8a509ea1cac3112af18b17284f238cf5828a1bd47acdca695f19908a92bca163853bd58212ec309761db46bd348c9eafb29b3333d7335)
(br 166
(gateNext 7 13 0x10514182a6220b4163cac525eb034548291541682456667da1294b942034131d0329295bd60a98aa44ad31262e5a09869ca527da13671c662a3246686355053958646df684c849ca1294a423162a7a8d53142eccd5e4cd523d582f92a2485056194399a124c4f540452b8c63c64bb35)
(gateNext 6 14 0x14182c04729723560264c1cfb1aae30a995856deac590a2a9ca522ea90c16923166214a798c880c15424ac3ca0ac3293333ec8a8db175ca3535))))))))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem nextBlock04 : ClosedState 218 (0x2000000000000000000080000011020800000000000000000000000, 0x800000e000000008000000000000000000) :=
(br 133
(gateNext 7 15 0xd35744f9761773b4991e618bb4395e11f3b13f4f2bcc354c6c98869be66e3d68234d5e505de64a0b1515215f7b6999a28dde7d99f2d23280c243e6363b5f7210c17d9c68090567876b4c8ad04cf98c9c51a4e41e8e3bea6147079d8d3b58a3a1905bb84f678ef3566234e0333)
(br 153
(br 126
(gateNext 5 10 0x2144994b5090d53a2c52e1a8aa55290d6508731f52b4109e57986a910e9f153bfa8ea3)
(gateNext 7 16 0xa128282c5445c8ca0e1c6acc443b1c60a460f33180a0af5127679279888b43a468a893c5442cc52380867a4d2784860c645da37094045dcc5239d9154355eef2463c84650d9d92643a2a8b28c35abdde31c3c9c4c92bc57a1c57cddda1f50d404a3a038127a90a1a989e5ea13c76c6427c148755c298deaf31d3734ed70711522a60a4657bbe1a15af52eaa2d1e0eac8ef95851c35ca2b62269ca44160f13))
(br 131
(br 144
(gateNext 5 10 0x1cafb15a5493e98c6cab8c92b5fea323e7d905548f5c0a2a2659a8eabc7fb1cc5a6313)
(br 141
(gateNext 6 11 0x1864395e2bc8756c94ba9477d8fb508a991cf4398c933cff518794f87949cec568bcb0d734598e1f5a657cac51a76579a65b93e618a3abd0f3721a66cc47d91d42a2a28d5228d5a51d9b29)
(gateNext 7 13 0x12569de4699c48ed44c903890f4b69cf4a3ca455e4a9e9fe94d0424b4b6995e91cdc4f696a30d39e8a5c35aa12b9ed2c4fb352a27ad310f23a2858bf48ea1aa342c24808af958830ed31abe7654eae1fad3499863fc406967fced4715)))
(br 125
(br 144
(gateNext 6 12 0x27aec9532413d769f2e276ac434c9e990bb45aa4a707d60a7661a6230e4629693c3a8c395f291abc98972c5a52919ff27)
(br 150
(gateNext 6 10 0x9344c3992643e1c1b953c39871b07127b4c5d8bb7a8bb389caa30a3a5d1c3d5462d9a651e632710e91986af)
(gateNext 7 14 0x1130dd5b09f60a8c51e7a5052351e4a2bd4b51e6a2be5e246678af54adafd3d6531b15a519768ca461b4a301b51d2451a64b114951a3d821cd230e651b0549538a308943c8c5f3055e3551b3fcb72724a27e4ed315353d7621a4f54a5eaf901668adad851bfcbb504b5a8ed3282699fec114649512918589cd82a793cc486a4a97b0ea38b6ab652f9)))
(br 126
(gateNext 6 14 0x11310d89b051533d5b257533d4af1934321a6492b5c88b569eb2328691a82b88f544e5a47c918cc93544cf9ad5c919eb272471b)
(br 137
(gateNext 5 8 0x28deb271eb2141460cb45199e9885db5642a1bfce5)
(br 128
(gateNext 7 15 0x2a2cf1f2778a0b8d9a34c69a2d1a7a8e342c548e99a5690586845b54ad31c8299e8527a791decd508ef3251228c66b8d1f1b23638d154291b282f5469419d8a166cc48da4e1171b29dfe7791546c54942ef579272bd4663c8c3bd5a2b50a6993591c2495a3649e4645662e5)
(br 114
(gateNext 4 7 0x9ec6ca3246af1768dcec56947092369395ef5)
(br 144
(gateNext 6 13 0x18eff2f31b2af43287371f227cbb7a8f513e7d4a94344cf459deab91fe2aeff918ef678ef60d247cb4c3e5c72528719091bd4a8cd6ae8d99248c96c6c7934df28acc4568d37f9db1f)
(br 141
(gateNext 7 13 0x95454ad2a484a2a5ca4a434cd9ea2227cad4abbc8abfc8e976929234145dbbeb250ea2414ffa4bd47a89f246ff4450d3bd4113ec9132875dcc43d5de335fe88a129e91198982679a62b64b2921a4c4c17a912668bb24dfe8f)
(br 147
(gateNext 7 12 0x434ed21286bbc7fcf460c6477b3d252a6182ffa1bd4455feada86436929286abfe3219f0d4555b7acec176ad19ea37f91128ddf231fe4ad823d65a3fd8e3fe46a89a7310c195a7a21ac1a194144a2b05)
(gateNext 7 13 0x1fe2a64757182a5b1c71a4682a8c8294b7fb4c86a8e69a220c74b77a3a95abc6490522b4b698f934e563e55e3fd8e768368bbadd5dea4dc5d98ef54652b1465d8f5adb8c38d76ef1f2cd1deed9d9253d486a3e3d59247e6220dc75791cb45689dd851f444e31ab23257430a34f8c9578c94898f577f8bb28c51d5ddf09))))))))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem nextBlock05 : ClosedState 218 (0x2000000000000000000000080011020000800000000000000000000, 0x8800000e000000000000000000000000000) :=
(br 147
(br 84
(gateNext 7 12 0x4f45fdac3d5e26719a6485fc3481c7e0a486835115a678bf8384c9ee2a449c6af17e83a228a90d82cdc2bef22beba21a8d8a90182886c153511b152ac8c17e6711aaf3ce3e86a842be1a19caf90a3efb1f60bac98694228ac93ec9f8f87b4698e434869dd0331e469d)
(br 99
(gateNext 7 12 0x464f118303232465e6ada76ab1419d97384a84b996c5d93ebf0f6489114645fc3483c25263c5e61ecb39447d819772b0ab8c8bf4f8a59cd0395a7279915b9acf431435597f011567987b5d9199c8cd43602465019894723)
(br 79
(gateNext 6 13 0x8ca1a799d72b50c4654ab9a2241556988ab60a5f0321a798ab4de0630687090f24687d649f65f8a6c0d56299535dc8440d563c562568c5508a15d9f65fcd4a898293)
(br 129
(gateNext 6 14 0x55c349b9631f1e455c2482b048699b192568cb144161a4353d41632306127724282935242829cceb4e8b7429223f8c59e94697976812ce66942a89672cf3d5ccee4153d4089ec365f23)
(br 74
(gateNext 7 15 0x11f17e7da0a55cec5195ecd182330fb518fec91db5115ae30e65192648dc6324a33ac91a987b2fcab19aad244c6192c12b47b3bc34398bf464cd2c9221cde224d5a798bf466862bdc6414fe21ac11fd92287050f71917f0924d42534891129d24c91295572b)
(gateNext 6 11 0x324648ed8d0c62c92235abc95bac919926a9fc609c618e46bb1426293b01192608cf304c6a31223254658cfe75816beea212273958eb3253a3047b20f2b578bcc8e0277))))))
(br 87
(br 149
(gateNext 6 10 0x515092130d063a5c7c82a124261a54c8c84be484b1c436c6fd232758fd3363f3919a7a839d8e3e535053d6320e75d2a6a6d2d7b3ae1a165c721)
(gateNext 7 17 0x4bc759f2789096394554c8d4721a7c96331ce33ce5e3e4c79d90154a0f15212978809930d21aa98ad0c2ee1a63bf448d8e7ece43e62a3ae333721b110a5c261a435196390d45553290c7a986331d01325392cebb1fa81919f610d8ac8d6b5ecfb5490154e86799d71f1633990d0c9b19cca351c5dc667675818e0e37d8ceb20ec92ee46276bb719192b475cdd3b47ce39c8f5638593ec31c7de721))
(br 99
(br 145
(gateNext 7 15 0x44cc5121469821ed625fc643c6334329f03212236324158a316525fcac2363214e56219123ba06ab0f16290354e32464c555c7c4259a2360a336723e9396a88b8a93a41dfaa11ae18a8d5d9fa51503958b184942244d755c3486a423ce0e3b50d818795c6de12aed9ccc4b199b01)
(br 143
(gateNext 5 12 0x2fc4d60a28531a094f58e33034ed1129695d4c40d562fe124554ba0d0c531e282c4c2fe875f)
(gateNext 7 18 0x5186bd34f390cec8c9158997e2ec35e43193cd139dcbc9da3311078bf50d89919297153f677310ab909e23c65e455428092198ce45fa323e460c5535436263f50940d43291058186bd356b17f07908f1898c19aaa23d4ed98a0220719948a8cc5fa24d03226fd868fd4862244d4d305315448cc467225f194351141e132b12f8c8a5c665654d7e4261a2ac5fbf50d4be2743)))
(br 81
(gateNext 7 12 0x1e30313786c546096f2a62b2f1022b5d65d93112b3781c643c9e27ea12759038ac443f8f922e065d903408c13b8bb7590d40d525bd379aca47e9457590d7c8b3adf0d1af31161b7c647ace60623576206c12fc81be50219d5122c6aa046bac5532326e11a8ba594d5d94d315921e5ae4660620f130bfa9cee221ea338dead35cbb274c13267221d03152bb206c907f56977392065735e5f21)
(br 63
(br 85
(gateNext 4 6 0x892468106333902b7be42891277)
(br 125
(gateNext 4 7 0x9798e424bcf3848a9399d6bb)
(gateNext 7 14 0x10352d37274629767596c5490d1eb2347c954dd1515a8981b2464864b14891929581891c15d63c562790c545471ab4a4a260683983631523c5f24561a324bb3e4a7a3e62aba3161b238185690f234ddd60f345c0c7758a34468f9546064151f3cd3e4155231481a35024148d1f23164684c0cc66f1768a8a9918f28390384903899034261a425f254c8d4a95f458730654ac0d62a1)))
(br 144
(br 84
(gateNext 5 7 0x1aaad12381bd49d1ea891ea8acc471a46326065bd770d)
(br 64
(gateNext 5 8 0x29ac514d629cc6098aeb10362aec2df030fc34469128b18af5)
(gateNext 7 15 0x464fb2fc7d90d41e568b1e69f256e317e33a3e79adf471dc4e4f34acdc33ade61c46bcd2a2b61b2310d6485b156671f4c13ad3a19c558cd0a305c62b59a4dc8c956674bd6f273131bc60c8cee26e6099ceb1473cccf1f27b6f2632f4f856d2c64c8cb127256a343c6971345c0ca58bf469c60bb6f919118992f48df64be0617f533ed1f40d3ebb2de75a0640e4648d56f9)))
(br 154
(gateNext 7 14 0x44c8cc142452a829ae1166750a5eb123e3066e27e0a91b14254cead09fb784fc254223e9f434a9829237daec4ae1a8f91f88886afe124de06eb1518f905758d55d8c588bc4818fd5d93a6095a20a5899d573909576903669037e852aec5db367a0dceb8686aaed5315)
(br 84
(gateNext 5 7 0x263132062ee0b1f1eb290ce5d85dcf60b2325652d51818377e8c94ec34459ea40df222e1b15)
(br 129
(br 145
(gateNext 6 11 0x19c4889130466508c17c99a19d3a9520a32f4f8c8c986a2c3e67a2eea64f67243a964351697a048ca1a77)
(br 155
(gateNext 6 13 0x44c9ea0b19233294bc7ec7c288ce2b63e416323eb04a68b7399562da244e983310c96293219d3f1526219d562154260be46086559d69226b109f8cb34cf4323254f0e3cf3eeb)
(gateNext 7 13 0x1154653d287413c4608b7d2d165dcc54f20a58d9a51c949f45189a1261d05869053c43346f4b88cac8ca564f68e4f44f4cf474a9f25bd0554495d16825bea614533a565219e850f6a5a743e252ab1e2732ed031f1ea28313959da4f4fd8f91982ce43258217ce652d162268696c45d2c6f2f)))
(gateNext 7 12 0x11f52c84ade5bd164fbe47c93b8a8e37ea2622a8b91c3452e5694a5e9ca04339534f8848de1a889f22332b989438f8cfcae7254d1547e6e3350d45652434424cf2b09c7ca1a9c8868b29a48a8680a728121a773ce46eb))))))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem nextBlock06 : ClosedState 218 (0x2000000000000000000000080011020000000000000000000000000, 0x8800000e000000800000000000000000000) :=
(br 149
(br 141
(br 167
(gateNext 4 7 0x678cc3faaca58de31d135fa4ca5d0cd720b03)
(br 85
(gateNext 5 11 0x1051bc24d8e50d3e24cee31d3239bb449a867cc2447e821b5dab735ca39db13)
(br 95
(gateNext 4 8 0x15318e45a42931fb3147d4312709)
(gateNext 7 14 0x1725d98a1bd5e6366cb8adc9091e2658aa1a4c9e95a2ee62534eb5c8ad62bc452d160b6634cabe2e4de22c6f44d2629a6bc15313f5133e65aa128a24d8e5b9ae29b053798b1912ac917241de2297538c84cadc2eab5921e303af8bb41481ac4ad206b7207295095189863a19211e33123c78d0c8ca85262e74b58452cf4cd0e6b144e5aed1533ca862b5053f5922930533481cf54257d2709))))
(br 147
(br 132
(gateNext 6 14 0x505654447ea0b691f52118a76b047ed6c88cd40f6ab52cf45fc3486a7b070fdaa8959ea6a31e5a86a8441e1acf)
(gateNext 7 14 0x105107828c5a69929920aed20a76c345899b0b2624168243498bf4f33bddaab1fa52e1a20eed50e622be02bf20a8692d2ad9a4b5055890d4167a40c96c36be9b8995057f6b29a4f8b1a7ced788ed4159218e995f96b4355e3b50d1daf35cce33d5563c50515678d8c3eb04aaabe732121a8283dc1482b16d7110f34e85fbbce6334a6cc55b4e58e5357719))
(br 87
(gateNext 7 12 0xc5414b39539bd2c20d6e2475d3ba2c82a6e8f9e28590d88a644594584af70716383891d2e1241c84bacee58d1f4c9766f25b6b07f96880cb5324650d3794130a12c71ea6a93b8295220ea3d55164bd07849634261a47d0d2ba715250520a893d53241c99b584fa2c9911686d2d1f4258f21)
(br 99
(br 132
(gateNext 5 9 0x18319232a52326299a4463eab14b0128b0d41c8387e8d6d241ea6a1)
(br 150
(gateNext 6 9 0x1192336913219aed8c9559094f52e3f4d226b39455f95d3b6973123e808a0c050db1c8c8297e22d413b69641672c1)
(gateNext 7 14 0x3f5290f18fa1a58e32ed1038594189a1a6f1235894248c4c61aa0a927aa0e76d2dfa8b22278a6485a3e336322661b450ed828c28c9e229479a9a8d29ab930489d4c7ac1d4f446964651f5548fae50d08b91cbc8fdac82c1d11b18608be52a0f051524fafd413c533212468292947c45c8ec641d1f446a23b4296325c9ea83d8e423b58339)))
(br 132
(gateNext 6 12 0x20a5fadc79cdc4356ea10e347cf95b8ab47961679052ad3e4153d27b3750c0c50a1a5852f8c9619192d7caec32606d717f07)
(br 76
(gateNext 6 10 0xc93c496bbc96afc544fe1fece918bf759dc829e2177054360655b5c5893e1dd562955213dd73718a7a90d50943558e35f89f40c81a2475a2ca582add07)
(br 167
(gateNext 6 12 0x3f489d2cd73c547222909398286ac646bc154b44d2345890d1c45c654b48e825591311333d1dda13e7d48c76aae6f03)
(br 181
(gateNext 5 8 0xd71e257dae648ee20d6e57c90c14f17685bc843b96f1315da3c668303)
(gateNext 7 14 0xbf0ce1bc770eecf1fd9b81a9747192325050ee067597eb720a16ec91768d50e06d71ae4154b48e06839d63c63e26b5d8c8a8c0c8b41e8a19c8b3accd4149d20ac19c91f968b735c75bcca498a7acbc829ea41582c393b3918b0790d044861a19eab18286a3e8f28f8721a9f8193119ceb5dac633c89aeceb26275903a2c351f5b90d6ba0eed)))))))))
(br 154
(br 155
(br 160
(gateNext 6 11 0xb1c55193ecaec4c818eb58cc69190940d5b2f11571923ad9718f8eb76d5cabb5c3064275ace89bcc84aae899570d9f743212fd)
(br 121
(gateNext 4 11 0x1650d398a9a39ab4b91735b48cb2b0454cbceb)
(br 167
(gateNext 5 7 0x91a227ec0ca6ac2d32062fda66bcbc4ca7640da640dc757)
(gateNext 7 14 0x12145448e1a9098a55a06465212428ccf4b1aab2956894ab450b1493bf4d52d3154897721a58d6d15b8c2477a0634d2240eca2be5e2455655519212a147d2944cfd56a42ed12786a42a3a3ebfac6b0a2615b4b33e222e4ad69bec544c52a2ab2fcc12b48ca4f5b21a71cf61252d273e5217d9193ec58e3f032974376a7c698f17d90334c56b0612768ded7))))
(br 160
(br 137
(gateNext 6 11 0x5db4c4caacfb0cd8a8bb7e91b5f915559014551f96b1cc39aeb3979638fd4eaa469a3721162568f645a862ad32a993d264ad2754303156ed)
(br 143
(gateNext 6 9 0x202ad236c541443c544c9c6798c7ad8fb91b34819473eea6918996ba4f3d206909de9192340d8e2e6b627d1ba9bb44662a96a7246d033ad3343)
(br 161
(gateNext 5 11 0x2135713efb2aeef2af3152ca3b1c7dce4adb5c3ce2a56e326bc8c52e2a466c67da072f)
(gateNext 7 16 0x849057d9fa819eb490fb84a0a7c90997cf484a42d71aa6289f48dc715147bb953ad9d65deae60977478ad62862b1e4627c50d5c4568e331429b0d6c7978c53b4b7cbd2324daf192327d90355d0959e467ed542e34b1e2fd8da9e71ace18f155150397919a3a4e4c9f67c9eb3126218b1591a0a48d159793d7c95301))))
(br 147
(br 158
(gateNext 6 17 0x1aa5de9a56b1b0d2c305404f32b6a8cbd1f3c42b61a7aa0aed454a68a6bedde3ed3e8194d82c247dc844f9de8ad743552f415f6a9)
(gateNext 7 18 0x416a25469b0d3f4ef4b4f1157294551b25a29abf2a7731a74b86a0b090b11ab4d86a3621b4d2ab09212a54f9e69c90d54bed5d22a7d8a1849e688c04435da3b6cf311ea8fc84435f6ae8993ee621f70d2a3315f85fc36121f70921b312b496d85055554271891bee032f))
(br 132
(gateNext 7 16 0x55455cc18ca9294a22c72ee6a8c1a1c81a542b6aea310ecd86c8c55cad2ee331b2ae8dd2c52ede43646d72468dbec55d3e4ee1a799de7d90daaa96465ae1de0a81d0c5dd4d2ee327d9199dcf428e47011766ba1a779635f88caec8cac4bf508f335e86284d74b55a21cd7232ad9e88aa852d546032f)
(br 125
(gateNext 7 17 0x6bc6c8ccbd1f59d0105a55a5098b478da02f925a758d335c4f68f4b1a6bb119a3a154310a5da4e3644676b3854e37478fa7c5699a47c7735e5a75a96a924675c343ac4faa7478fa8652d1b979f2868679da47452ce15b1b7c91946cf90b31f4f85d99d5247d5f3925e8f9133b882b4d2346daf21)
(br 118
(gateNext 7 17 0x10d1618a9e27e9eb232ae63c6c86cf4236c78ca927ea0a819e34318e35e3646ecaa38fda190d9ecc447a622ae86415422259a50cebba8f59e9de9f0d79191b40d0e34d033c45daab31b79195f863c668675cbc779ea46d3a6689daa8eba4a0b2d21b2909d8c84e9e66266a7a1773156c8458a2a9898227d5a28503272789233fa54ad10581a75726789f2b55535d31486a6284ad246cd9ec7c51e0713)
(br 167
(gateNext 7 14 0xa9a853d1aacf1dc6b2af6715731ca9b354b8ca224b5ae7e9217acec8c9a651ece3cd23639196ba0288cbca1a3219cc79d9199ec141625da858e7ca4221e071313d4c62a35cc7828f1779ea3b8f14b6221aef518b1f2b6424e44058f2d40c774862699)
(gateNext 6 9 0x5fd5b18f2323281cc48c91552e5e81d0c8aa323d60b3d233011524165a2fe424162a35e063d4d52a47eac4ad2bc4c8aa46909034867a48463cb49ec562699))))))))
(br 144
(br 132
(gateNext 7 15 0xd520a9d13ecd1aa9da466b9f6ad2ae950c79db14a998e3565a81c350728a9dca45d9925154d86967a490d55cd3232b723286cb55a48cd3176a36b91979cbc4aa3256d1997a8258d0d3ce922b6ab2710dab86ac355a64a227690d9795b34c8fc0cf94f90d6b8ed7991f4a65b370eda2875c7caabe52a514cd4eaca23e9db347d528f941ceb2ed8a3b4c918a9f8d85059a4648952d342969b5b33e4f3d)
(br 167
(br 118
(gateNext 7 14 0x9f40c31dae7da3f1916264a54ce8b2c6d76b892fb58a5a68c98194d4acc431e32831ea42e63472166989f8da528993181976ad1a65199e608f55699334e621f69fa98a546d263be073915b8da064c70a89a462b69b3d)
(br 125
(gateNext 5 9 0x10746c5dcf483d1446daf2d18a7720ed320e69ace52e7705082a7e9737)
(br 130
(gateNext 5 10 0x71a064659223e7d6bcbc8dcb446dea57692649c646e8f3b09dd75ea3e9c683aaa66ce47a9c737)
(br 150
(gateNext 5 12 0x3d6471b5ad2f4447ab3d4d47cb2cc498be45966319)
(br 102
(gateNext 5 9 0x51c1d130fabf20f232073722aab18aa2d248aaaa8f98b19)
(br 76
(gateNext 6 13 0x123262569893897689bc54922617703788ad4697e2473d8dbd4c50d6ab444c90d32edea629923254b15)
(gateNext 7 14 0x1553c46a9eabb1ea78ce4a58f569a7c354f5788f5918caad0d5788d3468d55693b7aa0c56a2abf10e4996e34d3e5fcdcc90f5a58bb6b9922ecf527a7aa52ad326461f5312a691bd4c98d9394645dc54bf32523898f529a7a8d71946c8ad4cef2372357d1122ab3c4e768b2068991320e8b4deda276c58a8bb2275752d032b51b9e8a53d47ca0e2e62b3d292aa8d38f94954d3456a75ab41)))))))
(br 79
(br 141
(gateNext 6 9 0x464d7146c541c7aa0efb25e53545989194a91f569f6ed1aa529f67a8eb25aa528f453d5db3d2ae839f693)
(br 155
(gateNext 6 12 0x1151f282cbd393cc8a9a686dac38e2a6995b34e5e3d67234ed62be328390779d04828519260e34d4a989f2fb1156987d61606ed)
(br 118
(gateNext 6 11 0x5ec569f469afceb206b7206774b43d6623e90b568fb8687dcc53246673272628c92f869ea75d1ca6cf434e324c5365fa8a4c55a4c54da9a5a4661a2967b1f)
(gateNext 7 15 0x43469c64bf2334b12d86a224467b3b16334cf523f03232f39791947c7f9da5a1aa11ad53ec7cf59ed043ae0e8f90d9dbec6992fa0c2c4a8958290db5a8241df61f70d3889db567a4351541dea354b5c355a5554b414fb62a64504c58fa928295d8694722e3283b348299a698a334cb13cd0b0929da5e799fdf6435415248acc4fb41441b145ba76f512a7ab053327))))
(br 121
(gateNext 7 16 0x7ac653b44491c4cc915e8f96e9b9314e8ef48d3649856c652a89bb43b51a1e68a448f5428b16a845bd53a22d26548c11829b1a69338c16516af4ad049e95acd0fa505a6889e2648f58a9153ad073887ad0457a348acbd121eb234ecc94be62990f546481c7c81cf48fa55da48d1f4c99a1fd1f464cd9ba2289aac4be0e20ef5a294b49e7a34e6e6bbec8c9eb2d)
(br 156
(br 102
(gateNext 5 9 0x4642548b8c87dc66ab45117054548abb415ead2acbb7d913ae9db3d)
(gateNext 7 13 0xf14648c845ab50e678b6c1d5efb2aa78a6456d5a3e5079b9372bb475e627412621e2ad4c889d56825e632d5246524f57d8f54c91971845a760e4668213a95235199bc142ab1953683151f622ad7b68adbd43bab50b20a7d23295a49152b63e4bcbb2176b2ca952327a919589824ca948cc56623d4ad162ab2ce7d24c77ade6eed1525c92334daa88a3259c8b11a8ca95453d5da64a2b3d))
(br 118
(br 65
(gateNext 4 5 0x32486a65471770b0c986a32ad)
(gateNext 7 16 0x2c48c9ea711927a8858c90d89a3635e3e9b25e77192525ea7d16e64a245583daad9257a542be1a6b9eb371561eab15d9ae1ead74e8c94a8b12ed4b3121a5195b59d76294b16b8d7146bb44ca598d1c988952c636a699b3d29a8d89346cb22af2344c77acf47207373b8a6b5d2359c5bc0c98c4c8dd1d162cecf2773117f232834d13d6bc6d2a435234dceb29b311e2b7236819dcaec665ead))
(br 125
(gateNext 6 17 0x107192b39ae5d962519d7235ad1144d0b0cd83a0b1f1a73b0c9699ae91a3610ed75dcbc5797e43486ab462cf4bba685dc365e2ed532720e3fa2252d63579114998f9395737)
(br 160
(gateNext 7 18 0xf547c62c647aa5b1323e91a268d87dc6cf48fc9c1f27d2967a4dd635fdea4de8a4f6321858a355198f8f93d4c5525323d51f96ab475a163345be0e81a5ef553446c556791891c1ea642d298f91f46493ab4bb22e7a8991540c6aa2697ab66f5523241d0631489a0ef556a5a55d072bb3744c8b18b1b9ed1c4ab2431d8a558f58c8f545a3629b3b828f59687ab4d2d2364ca8e5ed7)
(br 76
(gateNext 7 15 0xbb147868a3c36af3b5543261a829a67a90b6b8f578cbc48e1b2d176568d38a90d648c982c9d3d20a8a886b265f3712f82a7b1109daec9ed1d15abc4ca58c79d9056293ba494b3c53b9890d41d5a47e5a5551f858d389931314ad1f2f54b65e21cd31d657b2469adc9dc9e6f6b)
(gateNext 6 13 0x2af314f45361a325de51e233b19269a5a326922557e788c9829eb2f10d41676d70bb1d78335e5e9ec648c906cd0bf17e8caecd7aba2313))))))))))
(br 129
(br 69
(gateNext 7 14 0x48c2343ecf5438aa3694bd451e722de471920a84a22b39dc8d9de3d62ab3a227ea8f311579888776a1259c21e46c91928d52ca151c5dc165ea1c34455a6e31ea98b5c51da628cad31866a98f62edae15c631ed1e51cd73f8ee2ed6e3b6bf13)
(br 145
(gateNext 7 13 0x12913231c774d884c3546293095baa32f109a492955a9e4368b370b9525db3920a47d0d07f43a6ca376a9e1f5ae4556f3d25231dfa5d8c73d69e266ba2ee1a55d4f6796e2a5af3129aa2c645c9762dcbb9e98e3bd1f948f5989558486f7e8cd2966f8c91f06bb7d2c8aac45bcf4fd23ecd2a556454d7177194254741)
(br 155
(gateNext 7 15 0x17f52486a2aed21b2711584cbc75a4e25f098acf48a98a4546e3bd1f76ca471c448aa531310b949158f9156695582876ca6262af1f9e8bdd1cc92f739425633ce5f4122a2a71551c8ad9477182f55352722b29769152168fbb499a0cc45060a54e7a58e9685957c1843c7ebf19282aba129791f9cac62334114b290cf31558ab28d5a548a3d2c4fcbc8cc15826f21230622426324be634f)
(br 151
(gateNext 7 16 0x4346990da68d398d5446cbe2dcad8fd2c94a84a4da43ebbcf122a989e3131e2a5d0ceb1318a9159ea4e4c6364c61a414d320b5d3c6229922a8288747e7a4a64e51e36778b99a7471a7552b48ace6263b48dc1527274ef4a5422ecf51dc8aadca964d046399223e9f8288dbd662414f1888ef4f0b7828ad8690d779e709)
(br 152
(gateNext 6 13 0x28c2de96d312a94bc4b11e2a9c4c28ed38aa227c98a86a648f9469e96288a974f0b9a962a7c91b7e9c63f5625d5ea9388ac6e7a3b54b1157ed1c76cf54326627411eb19)
(gateNext 7 14 0x8fc142761aa0d142ab1f82a1b1911f3c5da47ccd45682324305db413c6262b4f58cca455d0534c4faee121b571354c5aa4a5aae4ad34f93ae8242505768f144d1b33ceb21276a847d5751994882d048fb4d5d1a682c24a0c664f3d10e82aa65168e414f96b90567d3c5c8ad29f1b44696518ad2e6cea491f9394f82915415119e88aca4fd576264163339))))))
(br 124
(br 137
(gateNext 6 13 0x2829e982628c76bc5469a7b014341f5fb3129ea09ea60ce4fb0998ac6c21b2f4a45496ebf18e5fa3491a84f18a939505fa7d8fd8d8a59a6fd46e628b)
(br 151
(gateNext 7 15 0x86c54aebc42fe83010c58aca55121294a03454c45d8e3579a621f1e226ba34ed66b8d3a79373ee122c31540529a2cf45498e5ad4634d5ef521a85a028f94f5764621b4966aa2203154245ee2aa1a090d29494d555b2d1a68591fa0899202d54a54278a0f3925a34e9e8f94f426a628f493b91f4056e506631b)
(br 152
(gateNext 5 10 0x86a5a75c8c96c7d391aa5055a4058e2fd6e3d4fb3f57615af5588fb9c98a41f071b)
(br 155
(gateNext 6 11 0x10953c315063167a3355e5555a2870d7d862c5682a7ca471ac638dd71f2aab1915758aac55466b8d7698eb9ea8a4567323)
(br 156
(gateNext 5 12 0xa7c6d55525672c46aa847da2b431aa8aa867e9c71f22a952ce66a0ea29fa4b5f63d6bb232473d)
(br 158
(gateNext 5 11 0x141ab90994cec177618a899869d67d89980a5a3ae87230bf84a8650e4648e9e58df63f60f1f)
(gateNext 7 14 0x53c7a8f552c80b4e9f1b1ea7d95d3ec8ad3e761497dc6e8f2922a52d472375353ce396871cb6831f2a253d09a49f62ae8d0fb5519b1f15b2d3ec4062af541cfda090d41cf529f2d22ad79d8cd1f70d2932da2c8c51df68aa12869153d50d3ed4b3ae522fc75ab45bc0431eaa2ae0235a8cd79190d17f095e51b2134f1018ad063f43)))))))
(br 84
(gateNext 7 13 0x13146ccd263370f18acbc2ad4ac0c8c4cc7cfb237110bb7aca47a97e29ef5518f55065e7d8a566cb4296627897223f49828bf34c96bc44fc169e255326a8a0d2441693131fb290d5456824ca03313791b1fcf32dc831a67b7ab1ca69d62fd9e516228a8f52b64641626515054b51345496cded617f5120ed313e9d2bc238ee97cb475a5a919925dd147ab5df648c5bc548ac4d1628dfb0d)
(br 69
(br 137
(gateNext 6 11 0x149292aecbc1594b1735d8a91560cb47e8fd4b4f1a0cc4aeca44e4f3ae915a08a55dc8c50a929915a6a93a48df648d326399a265298a9fa2eddb0d)
(br 134
(gateNext 7 15 0xeb29a83cbc2cf2dab9573b8eb25f095b8b99d909638ad83c8c5764620f3b5348584ca44ccc4609d7112ae848877d992978eb9da8e48d2d63d0c839094a646a3a22fd1c6464cd4053118ea1326761db4d4b45bced454f64631d4720c57b2464ade8625b23297314053315)
(br 99
(gateNext 7 14 0x13922ac2c644267641542a18aec64ef1def34062b2f2a6508afd4e0a50d49287159695397c6c7e866c54218af438c9092b7193f4ef0578cc552a33505809193bd0928d42285195dc8c7995d9d953b89534a8bf9693b3b4ef3c49d5152d8ca46a49492ed838dcc4a5a7622b19918d78da132915d9d8bb8da1311)
(gateNext 6 12 0x4bc96a373b232f33ac978d7c1b26a32c68316360e3679a8e9338c2dc78a13712af4916e938dd0c4ed1b6ac447a94627b1ba09f6ae9da2de5ab38af3ac78ade2b23))))
(br 64
(br 76
(gateNext 6 13 0x1eb2d27acd3c5110c54055d203133065a25b019c9e276b1c424c91ccfb57876abcc550897c9d6e1aaaf1dc67ade5a27d5641cc12aca9a126ac8d468995d2ae230d)
(br 55
(gateNext 6 11 0x66aec732367f2ac41e363b8ed91a8c254a1849074f92d27e6e6b8af4b4ee2ecfa324c17ec3491907465da25b4984a26c7)
(br 134
(gateNext 7 15 0x1828387b578af4e9075094d3053e304af21d57271825796f678a321e472d1d64f9aebb13e52e5a48e8b510ab28c8517657a8460a7c57a764eed0c12bd2a3050a3a96e5d8bb669ab09172608b94f936648bb5093a3556e7d18250992fd)
(gateNext 7 17 0x14a4aabd1b4bc7f172bb25a5ca8caad145c94b3d12b39236848a194a467896ecd0af8c9464e98283bd4668619eb1462b545d99a489ea274b7398ed3d5467d176ae9e2778b9306723d65229b270a9c6636a49fa8fce47aa9329253453c48da328f8ef91cb5da889194147ea8612c7))))
(br 59
(br 99
(gateNext 7 16 0x1530bfaa9e34342d4544486a65051ea808cd8da1b2d236848fb29167768de4451b4ccc4a3a8693ace54e0a88ce4869561a70b2de83294ab518aece60a21aaf2ad194a9015fc8c82a0246d7e3c5014e6462fc51adf23379e72f1fa8d8fd3d4a0a734f3e92d4ca1b13)
(br 134
(br 126
(gateNext 2 2 0x24743)
(br 162
(gateNext 6 12 0x51d434dc51e4e851832f1f6838fb608f654dd6718af3ae229915a58b1a2b4ea51d0a27e0aed1bd091553ee4e28dd649e5b23)
(gateNext 7 13 0x5fa4cb1d1c58a0c7f13d569629f23c608e6ab0f658582838fe8592397abc9889f2b6863065e2b555a690a286c1a3bb42bea288a6210d824153a55531415622fd0a990d55883ac9d5a235564dd275793a66a5e2d67dc9c51aaf231eccf17eeb335134ccb49192360e6e1f7279e8af0bf75c8e8650e5f09)))
(gateNext 7 11 0xa4d0ca193d55cbbb36372d06bdbe3635e16aecc4a1a173915e75cdcb19da29afb1ea991daab8d8c92fc66a8cb154e1288c9c8da4e1e5464251b5f8a32e4ff2f0ed25a99579d6979073f8379ac559fd4723)))
(br 99
(br 55
(gateNext 7 12 0x21b3b22a3bd0d96919436764050d3bd4723086c56764b64731246aece4aea1a849494c43fbbe464368f2914679a7621709576322bb1543509948bb1fc5daba77a8e472f093669ea7692d55882d04fd4c45dbd6931b123969053f6824c91514a589ea8092a3f89555d0496a66ba4b61b13)
(br 132
(gateNext 7 15 0x163535a4a341cfd22a8c9fa8284fa0286891a0f223a9e6cd59c86a86872717e8c8cd558fd50a0a58c911a686a7cbb1a6bf4463e177495751f91cec3348ac9d672fe86798a9c06465161a5550d48e7682cb42fe1b29216699639da1a2868658cd721abb919e72f)
(br 76
(gateNext 7 12 0x526a30d2aa80c542fe1a4060a5c5618a9db2d3c4858bf80a0ea492a48ced86cc48a8890b686a1caaa029b969314990da4c4c4b61a3166234e5e4a9e31112aa486d80ce49c8c59691598aa240549a79db1b)
(br 62
(gateNext 7 13 0x22a47e4f4123e8acb45062a456372f22a7a93b46d764ed061db15a39e7311318a8f37e9ea3ce5a2a72da7c4c8a9de5562683a632311b828cd919054192d4169f011ea609722562a2c5e253d423c4f54688ac4d01575278291f418b991ce45f8a0bf4ed20e92454fdaeca4a5a530d)
(gateNext 7 15 0xaac648cce478d0c50e3223315939159da0b2d1798c8b15f8bfa1cbc5cca435d43a9c6c8385d9c4bf14a9b22a838cc8cb889d3889d295731f14a8a9199691997919919198d9e27e8a566a245295d3c8b95895d52d462e4c111b475f91fa495d3c65f312aa0cc913ce32859fa49d159793b1fb492e63e465159891945652277194148aca4fd1e331172bf918b92ae36951822ec58a45473043fa7e4f0d)))))
(br 134
(br 79
(br 152
(gateNext 5 11 0x991f6a59a68095140687272962a7274ccb428efb93a76eb09334e4e34d0eab96e719d69daecfd)
(gateNext 7 16 0x1db1925e1a6857d858df7513f99a808832a2a4a8d321d7513e96334c69a8cc184c9c233099d830c268a34d193b67a82c7c419da544c12326b51a125785749857c9e5e3ad278f8af5bd0c2976b93c44a6bf415d821ab158485fc9cc12131535d32334eb4456f2d051d8c9329b43849da41df63ec76c55a737))
(br 74
(gateNext 7 14 0x654a4a695b494c4ae9fca6d4456a1424d7e5ec83478ad57becae8f28898299192589195c9331515193857c9eba2cf277dd14578af232870cb2956883ac45fa1d222bcea3c992325421cd562b4c95192f6bc2469a46fd)
(gateNext 7 13 0x1630adb19264f5572717e6691f9e94ba19533ae6e58a5f090559fe4e9d24e438eb2ed7e424ad9e9272ed9a97cb438e123b67a948739b94d3ad0623f0910996e8e862deed919233adf6af2464be12234d71f6872bc21e4e9941cc6a326e49dda2adf62355a4250e668fb978fb5188d37876a8457ab47aa8cc121276a1476a44b1334b345)))
(br 74
(gateNext 7 15 0x48c48d5e454fe49a872709eabcf18aa646f0cd93bed0b0677695741e7a3b62a456523b686325ea4c9392b5271b11b9ec442fe2a7aa223994a7d17e758bf2bcfb9395624eed50c2446dda3c4fa49d1b4c8677d86741e462332746c7aa2b39948fb889116b849afcab28612a3)
(br 132
(gateNext 7 12 0x404c5276979294655a508af36bb4939da23eaf4393749d465765e5f8a33ad5a1f6a514a892859b2d1279d93b4dd2f28e8233447d350b1d72f2fe5a8dd2452e5a4666e97d1456a2a4e9da31515ae8a5316933d)
(br 167
(gateNext 5 7 0x11527ca3a76bb0a61bcfb2929f519072dd2628e871b)
(br 76
(gateNext 6 13 0x1e249d5d2ba9f3c863578eb2baaf28c559186d9c84560c54574c18a90791a173111f15678d762a14b15368f342ca34fcb48092d2026d524c5a09da615eb1b18b11)
(br 55
(gateNext 5 6 0x10b47c6bcbc58d23a0bacaba0e2935749c6c9ba364dd0e4551b8393741e46a3)
(br 62
(gateNext 6 9 0x3c45fa4c8da6c66a84669aafb1298dbb48a927a4aba8888abc443c8d013eccf2ca8c4dcf18aa1642d463c5013eced3d636356229f)
(gateNext 7 18 0x3c43363345216888af3ad276292714d8c9659b2d1454b4a5b15314a64e6bc6c66aba314da3c4c54f8c5a4cf4918318bb2bde62bc674193d49c648cc553154d4322b2393845696a0a925ca7aaf0bf9da7a42e5ebb0af8aa7e5a15f27456725c48722a7aac48ab352f4f455ce5298d821d57154a4fe1154911b8ca7d46ed))))))))))))))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem nextBlock07 : ClosedState 218 (0x2000000000000000000800000011020000000000000000000000000, 0x8808000e000000000000000000000000000) :=
(br 150
(br 125
(br 154
(gateNext 6 14 0x101bba4f0546c72ae459a02c509782b3cef12ea38ef669ca33a4319119579faac9f290ab449e0b3744c72856b94d54b8e593893a7e8e908e55499abf)
(gateNext 7 15 0x174296ce8749c79986cd2962e60a21d1e948b9338979eb9442ec6a594b3ac79aecb3ccc97c252e93bbc2ed66cf1ca858e5979e642653370ce2332777d1c469aa4167a2269e405ca33d0b46d5af9097c14d33c4fd4f52e15f059b8ef93a26a9176728bb84a7a89a164bd0b44d5a8cc84618c62469730dca27e4239552186e527a4ebf))
(br 137
(gateNext 6 17 0x3f4ed0ed82cf5ae67a3686acc85a02e526f6738ceb1cabf1e6869017297eb39c6a91363c4e3438fd559095bb1c3b47ea24ad6b9c679ace63cd450e1721)
(br 132
(gateNext 7 16 0x3e4c718e2b4c77cb8ccf24242c7cc86de8a8979799ec98f99ebbc4cc4be669722b1977b3463921778ef8583dcce5e38e46bb19e97a534b25685c9c7698ed305bcbd4b77c04a59f221e6e30cef3e467ab4bf1c66aa7d0d4b8ce4ae46eb)
(br 117
(gateNext 6 12 0x1431ca86b0c2fe0341186a0acc4be02ef2e226b2f3e60233e1a95ccc57a826192b5fc8c5690143542649a648d7e9b9778da4f2527a80bcced)
(br 128
(gateNext 6 13 0xe518a72d8462a6c77ab54f2671923686b249296e30a32266ef3e5e6cd1f24ae624bec6a2a4f4b2c30534cbf)
(br 140
(gateNext 4 7 0xef097b94b0a72a51734d76c2d4f)
(br 153
(gateNext 6 13 0x25d3e22b634351d57be4abcd45bcac8284faddf24866ea920a7cb1c928b1cbcf986a3aef3b4a0a4af3)
(gateNext 7 17 0x4bbe4a6866a42ef1caf949e168aa7a989a74115a46d636790b21761216396469b50c85a3693ab53d779053e48dab482a9485a7d1549dc669c948598e21af9569cafd1425ac3e55ee3495faa5b0c35cc7166a99df612de9b24b2118f2b2fe16ed092be60a24af98ad3c355424bcb148459c947ca42d724aef1329292577aee16f3))))))))
(br 78
(br 125
(br 144
(gateNext 6 16 0x12714a599276490256986e52ceed276325ca769534510276aaa41e223154a971ca76cdc3ce7acd1de4fcd4629ca3ce2625ee5848f341d2f54e32a7232cf20e938aaa7d8a525194a888a7d7305)
(br 84
(gateNext 6 10 0x83cf49a95e41e0afd20b010e580903255057e93ea73c408a957ea5e89ca49888dbf48a4c99b11222ef)
(br 119
(gateNext 6 11 0x28a93c650b44497a231b24e48e0285a23393c4bba4e3ae233d14b8ca361aa9556a17292769799b09)
(br 154
(gateNext 6 15 0x2669f46c80c9c4fa544bbac2ce373720a41501939a64055e759e28890356a322b6722050399a9c19d3d51606579da356663b6723f5474de3613e6782b3c9ea2729)
(br 64
(gateNext 6 12 0x464c514e8c919449aa52c0c425194e5295798ae51055994a7d23259c045995e524a13955514e71838af2ce326084ba9d12298b7c0d5695)
(gateNext 7 16 0x216e53cc81b0c2cdca25e0a9f09f8293b30c9da473d5ec91accf32330b26675a972f72abc8d8ab27c82a5e06cf28e30d5e8f20a4069230c8ca132f1669ec4c4658705728d340c9e8e593a0f054fa9c41dca247039c8ed0ed678ad4b91e6498a3ac0ce5949033944edcaa71668f31481b363227c27e32e53c55e246af40cb384853b94a3a06d52066730a7d82a2295))))))
(br 132
(gateNext 7 17 0x414ad0b78298a56b94819fa324838cc1c2b5db0b266638a2c344b95a52b960640e17232aa5b836adc81315ca63872a93234643c9b4c52b27ea54c7838fd85859c0e36a120a3f5ae91a171321ae319285858bb676324b733e1a0a5d86a685b26525365e668b13263a534891925ba5c56acc5266e7d50bbc29ae53565e1932f8e8cf326528889f9d92b40e46eb2829794191a268e99b01)
(br 117
(gateNext 6 13 0x61a5c61b3c57a0f0d20eb310367a3c30ced4760e30d9e3c61a69a7c8ebbc8e9a62161a3ce469944c61a47011e2102c3234878ca76395a62353e3cd01206a944e46a7)
(br 119
(gateNext 6 12 0x9aa770d3cd0b2bc4364f11404c721a818a12b456a551d6494b91bb4aa93221e0243642435e24c63b3324e8da6719)
(br 128
(gateNext 5 10 0x41c3952e8ca3664cbc396063f50263a1686a1c69a471320ea094d99c14cd)
(br 137
(gateNext 6 14 0x262ed1564f51d82b3c7e8cf729e2396723c4e58e90d47522394cf56a9c829e267a64c712e8187e9fd6e16d9e54d03206b329c69adcf61e29746cc7558fd3b50ed718ee31db0b222f3)
(br 113
(gateNext 4 6 0x10313e81c847ecd4999870d20ac7)
(br 141
(gateNext 6 11 0x2dc67a1a290af69c2c416a70720e42da642ced828d35054242d0d649f41af0581a0ec313e5b886bb61667cdc31ccf76aacb090386a923c66261a2262a6533)
(br 76
(gateNext 6 9 0x62c0c48e06e52aaed23b310ad8195182bc4909cb111da78a4682c2c5860a41c566c3034cc56c85da1945467b0521482d8432cd5e30d)
(br 153
(gateNext 7 16 0x5552a59e728cc8d4119b1d4bc83a068eb94464ed81cd439a3257cac83a33212564f49eadc9ea9c5ca7c959ca953151981c1453b4c475052330734cd776b1c91853b3e86535233e8fd548c340c415e20ddda889f478aa60f0d)
(br 62
(gateNext 7 16 0x53440e470742c50ac4729a6655e2589073c4f29ba4e1a70750cc43c5da29ed6728fd648fd93891bb47eb2541a5ca478a0f2113d728a958c74485e7111da48c69c1d0b485ca30ced428ed3a881bb476a9c53a6d2b0d12724653955a6c0e7a858fd3c63a76a223b642434a72e5a616703a0c141db0342dfa90a0a40e3a1a70329e1ac7)
(br 121
(gateNext 5 9 0x16f032ceaf4d42de067eb0c78a0e40e322ab3d7ea9c30e067ec7449d4f111ca76a6a8899b21)
(br 133
(gateNext 5 7 0x51431da72718e72ce4c288cd35aeb5c84699562e48b030cf81903938fd4fa42c3)
(br 131
(gateNext 6 12 0x474fd3c491abc25e6357293451ca3948199f36acadf390b7a9c9c818871fa33c0cc7918af4ba9c32606193037ea428cb0c94a0a20af15390361d04394fed3)
(gateNext 7 17 0x8cacc534cf82bf4ab2562e4b716eaa9ca2930d9e25644adca3b3d6633d5aed0e25098a3f5128c8ab3c4ad1cb196789aaac4f5fa76c15410f2e519f1934d2f59861ace6e324e51cacf4bc72ab52ea71daa5292568c9415fac126a6994b1daf11daad948f190a324858a66897a9cfd8ecc44b8f2172b77e89719c869855bc52c7769532347e9da671e261a44ad33c27a1c3cb5d4f23)))))))))))))))
(br 82
(br 125
(br 144
(gateNext 6 13 0x4fc1c34e0e167072e8ef62925464c540d1493ae43155f2919f1b0ad579a679cdc97a6e798c5949534fa9c5c9ca0bae5a28b99a9da66832ab66e2b4c594a5c5393749d5e40d394ba36ab)
(br 154
(gateNext 6 11 0x3f503334b385ca5d9e54d4e29d5e40d57334dc4aa0a29d9a4065f45073579639b8d53f68f1b276798f3579df27)
(br 84
(gateNext 4 8 0x48d0b1ecbb26eab20e9f1df271ca97)
(br 124
(gateNext 5 9 0x24b390eb9cabc81a5c8f2129f27aef15a9eaea415573324b1b)
(br 75
(gateNext 6 9 0x2163b29cf31fa272956792f54d07bda4e69c0c4bdca408ed369194a897c267a88bbc4be06395e6579a69f)
(gateNext 7 14 0x19c23641606875db3c7b176304bb339a69f09127ddf370914fc9c9bdbc72a0669a4e4f841e0667207271ca731ca891cb1940833c0d2734e52a716629cef39aac79a5e678ef21d2f21667d4d023950b9b9272ed534dd3e3be364251b4e443a17279491b55abc2acce33dd625f03398ab27e362cda621cf32ad5e8f))))))
(br 140
(gateNext 7 14 0x812bc4bb1c63acc16e6f13ea79e97d46c0c62903484b32069f83bcc48d4e4ed3340e0eeb38c9aa463ce66ef1e677c442bcd3555db0b19a396663354e29e6a82c04335de719d685877d352a29aed5894d97876d36422b68a276ef20f2f38d0540e7b09)
(br 155
(br 133
(gateNext 5 7 0x40caaa4b5729a92c6c769e7271fa92ce4769de98a4b45)
(gateNext 7 18 0x2849d96e678cf6495355c243b5422866269d72629093b48abf512282b79e8c7212b7918c948c2c4cd37add5a3bc2de5eed16ead4c9156b93126c5b93f3d0d79ec8c39ab4c55387ca6c7ccf4ef272ed306a9a7c76ab667031fa999a6156f91fb5f35ce581c4c84857be55a40e8e40e7263884bf47cc5525489a6648f9829093f4a0a670526ad33253ee304bbe646679a6eb1a629afd4d52981a2675a4af3))
(br 118
(gateNext 7 15 0x53482a7ab720a4a922a72b44a52f485a73116e56a5c4a9122b456d055e24325444fd6b93181c2c6b9cb130c181b3c81bcc84bac2e5ca31d6631d2b071828d92b8492185bbc53898c0d09638c7578c740e7240cef99881ae4ef12ac74b89cc0d3d18f4b296ef206cd28b4944e5240dd723)
(br 132
(gateNext 6 10 0x1b491a06ad33471a0e95992a5bf464c04aabbc669fa69aac3adca2de0a718d395a4238df2395de2b4c934d573d)
(br 130
(gateNext 7 14 0x63c945798f331f27e9cc7ec9c99d04639faa70c77ca5cd30fda487d5c899bf47ea9cc19e897304c74a87d62c0c7ca430b216506064f5f2991f2292cf2ae068599b130fa9291b2074145463cd42dd7681cf5f2e3)
(gateNext 7 15 0x22af34cce344d411e6eb1fa79c450b11194a16809154794b23dfac920281a82505c685aac9e9de44dc64059a85be453483a6b257e8ef3cc77a4a7d8a9151ca8a89ec54fb41819314049aa2aa29c741203254c92b1f3152027ca53035054e10e4f20f5320229cd74dabe678fd5bc0c25df2a90b981b942be0271a8aef22a80b1d119984b94f154451333c67c05d723)))))))
(br 74
(br 99
(gateNext 7 14 0x2fc2fd3b418ed85a863c4ed8187eae4b171a7c8394e38e7634c81bb4e59785fa7c7eaa476ace163b6327b1e2719823c55e72a1c85942ef167768fd3b476cc47e94e16234913b5deab1320ea8d3b45fac4769fb3b3d87b20d5610976c0d0e40d3322aab778873bdc72321642dfa729a713)
(br 119
(gateNext 7 19 0x81c9c15361236ad8699279a1621caf55c94859f272a4f411e29721a81856c0d92ed1daa090d71a56435e24364aa11daa5878d8e4a2bdd72315a42c67769d7191da908e5334c18c8d588879ab493c655e1d53b304c5284f93352e85bec3c56225d66105f67d161868f257843c36467d886a7c9ba6c6aabe333321a758a5cbc4bced664bd0b7d9622cd4242d3b8c8ed21a76d0d5709)
(br 107
(br 137
(gateNext 6 13 0xed40c76a1a971828d0f959a3630e0640eae40e661ee4e1faab6986f54cf459878ded2e2ae3681ab46194e4f5a6819fc56a065586f698fe3f55289)
(gateNext 7 15 0x4ec1bd674b57c834ccc31e29734c57a672319e182b326cb1828b330cb150a52649a6434e54e54d2b647032ac819da7e858bb5a6435213e556212ed3f542484b36490391c2c8a9fa50d5a8891540c78bf4c12b4ed4443c62b3b9e8ed58915978ed90bcc3e5ca6490730e1a558e53f616a9))
(br 121
(br 71
(gateNext 5 9 0x4dceb16697324fb257111cb1934c88a2a759f2af)
(gateNext 7 13 0x3944a5ab031f676acccd1cb150d32786f59907319213f5190c71193878be47ea85191caad22a8cb1490a2a3f81a9c949f248cf18a8f9858b39aa223b63242d25266fb4547db4cab46642af2ae93907998fd0a178b4c81c8c69b5469aac90d7d192771153cac45485c8535578f1818ed3f483c564e455d641d154b90369883a073d42cb1484e38c8794d457bece54662234e6e9f))
(br 133
(gateNext 6 11 0xfd3c4829e23c64284d5c4f8f961878b3d6672c6c7d9864857e3959e2b2fb579213950d4fc9c598fd5797e86b4c7ea0e7c99f2b12b938af9092184872c1e72ed29e61a3303)
(br 137
(gateNext 7 14 0x39430dcaa71d4539d6cf1ca9b13d5399275a3cd30c354982599729714eab09728e97c0cd348ceb538eb40d9e911ca7e9d63ed9f3914e81a364d867c0d563f9a62fcf134e5e25e763ee4659ab4bdaa6e3)
(br 113
(gateNext 7 14 0x1f2a9a1cab15f7e9e23c454eab151e23b2cf397c84f18d5254cad9083799e56af24641d5f4ec9e58c3e667234eea6bd89155a5c1d6f128e675785fbad0a2c4bf488833f83c4aeaf9b843be5563ada64ccc31f3211fa5fc352e9f24e758c33ad5e8f25f03)
(br 145
(gateNext 7 12 0x1625254ed316331966958f12fcc599d3343abc21dfac31da95b3c72a1261a662664f10eb37ca5ca7986768675c8d5568c354858de24f5da911366189b55cac9e9db391563d90ead5386718655a5c61a9d9f0306710e6495aa710e6194e58d9ebba5e065f87ed4cf91073357bec3b54e3c4af206978697e19b038c8af206a721abf8a92b888bf2bc86ac450be4ad25c56c0e12eb)
(br 105
(gateNext 5 10 0x9708953a42579e228eed35632424fb7588f81a7c3b68eab)
(br 85
(gateNext 6 9 0x25d7d2eb33264c346454ccf428cf54515488ad4b95384a9c3999e6696619f034895233d5e19caf2b4f9415092cd2efb)
(br 129
(gateNext 7 14 0x1e32f1aaf925e812e43053e3c56654b3c3c65e7c886cbd02166f19a8fb52ca59f6c91f6ad94a9c6a9e21cafb4554f411d633e531918630e7a4bd1256a333710e2047323285186a94354f0519e545074f8c3324f1598649ec6923467538b97e8d527cf14dd193255a06f67b946754a5c788c93e51953a6c208ca7d8a94b85e2ce3227c62bc44f8fd60c149793efb13e66c654e8f)
(br 125
(gateNext 7 14 0x11b3b505252978c3828eb9d906e50a7618eb4fc842ce36f90cf4397747a5f533361caeb3f51b07739618ed4159e3f67620e6f0e28720ec320d3e4a64eaf09f8c93b30e0ea394e4653b4a55315b0972875c25f26792f4ecad33ced186cd90a5c3260a33dda668a76289f7289f33df33314767859c9e0a33c9f19ea3c6e224452746e66335d62433312f3919f1b51e3335)
(gateNext 7 14 0x1534ec5fd1d2f14b20d3e4394eaf2668d93b27d5eed09f4ad1582a8e4ce1a94bf4829e233d0530e36106af9991b2fe822a6af46878abc4fa0b1b20b4150be47890d3f4f93b66697186252c38393321c4188aa22b3a39254ce7697a7c1561a7b78861a76f941c9dbb478cbcbca672b25f1b4a5423b459a5e90c1e32314e5648b13249dc64a715a972be9d8e58c90d94a8612eb)))))))))))))
(br 86
(br 137
(gateNext 7 15 0x3b4f1166f940c488a0c0df24cced0da9998a4679adc7ca4acf0b7818f1598d731a4e40cd78dd4c7ca062acb325d9e4dcd4819662cd323193646c84bf156a71f65f8cf2fd422fcf6698a740c4d98d1a142d729cfb23532e524a6a87f4899218d1a47525355320feb7429510ce699d52e0cecf48cf39a8cf2fdca2fe3632536a9)
(br 84
(gateNext 7 17 0x27c3193e3999f071f2e310d75c447595f1b21b0b21a17f25a28e55060620f03a794b5154e12f0313e819acbf446661f2e59c941356372f1e240cf93c481d161a476622666a506528d8f93964a4362223446afdfa25ddf3d0e35f942cd1a6112f142d1b2229b928f1174d586a6a66c8427e6a4a52544480cd65e1cb072fc81cbc4fc6e7a4449f9099afb)
(br 102
(gateNext 7 15 0xef2bc3ea4a3be6684c8c57a133710977c641e2af2849118cbb40d0efb12eab2fc7da9c57a064d4da990f11fceb0eb3f956a2849032fcce4955e3bca72fe6e3c6329f17e0de9f508874d89f3bcfd9b9562adf60e6874c877add231b)
(br 144
(br 89
(gateNext 6 10 0xaf10e609c4649f4678870e7070f6fb57956991aa72a6a395f68696b768872d6aa9cc78d0d32265761f65297)
(gateNext 7 16 0x1e3451a6e538c57b5488cd4698c18d9e21655f250fe2fc870d2063f95f471e27db143960e888d539612395f654cb20ddda4666a3acef1caed868e5436529709f819e62fdf61fe4a3b61a94aac799f61567f3553ea713377a0e3bdc67989f1e28788a161b4851db35316069b1e677883bcdca20ee546d350c6ed7d8e5858ef3c61a3c4ed4d6063c662991e240d2551e7a41dca42ce55fa6af9))
(br 151
(br 154
(gateNext 5 11 0x53c0cbf206c94646ace486c6c8ca02629dab394e9b8afa2a4afb2ab11)
(br 89
(gateNext 5 9 0x3ec41df68cb54579d681cdc7dd4c43a7264ca43b50981c342850e5b887489af1b)
(gateNext 7 14 0x9f4e478be472bbc779f31b1428c9f6918fb69993091de7c8d348e136724606f337797669a1634e361df3371c34212e51cb294b878c1d3e325238685b9b8e518c91a6e64a1c9f5b8c14d8733c50d3154f031de394ef8489f3be66ab883b968a3e5c60b2369e29718c4250eb71f2a726c35a7e063ee375315e5389f3957f2b1038e8ef3c61a4268a34e4ab1)))
(br 95
(gateNext 6 9 0x425013f469c2d1b0c6439114f8fb8d89f5bb945d9d67293e54e36f91f67ccd45b9d641df215d3e27e3655a172b)
(br 88
(gateNext 7 13 0x2eb031a66ac34aacc477ca476aaa6ac64868f93beaa6a9f6434ed8c90d9ec244f966555f22161a751492c8aa94349849e298a528c84fbac76d0cf129e1b450f9428b73a885538dafd21a698bb778f93bc7cc2cfb50637250f946606759a67e9c6465f735)
(br 67
(br 44
(gateNext 5 8 0x3ac4a5cb0321a84bbc4a64667be4a9a229f21a7caac3e59efb)
(br 134
(gateNext 6 11 0x973945798c8d0f950a063bcc64693e49e1737153a59fa25e06c928a578f992a16f11da15eed9ea1319)
(gateNext 7 12 0x1231b491be4fb2ac283194247dca5ca494fd157097ccf4496a6424fd31d64395f641cf978a4e3e636505231faf9859d633c4b9aea2cf606b3232538a77ca22accd47d876c0e7a3ceb292925809237ca163b4e50daab42e12ef0b9728b33cd03394fe494d538c92bc55e2ccab40d35768ab608af25c6794f37304c97e89ad650a9f)))
(gateNext 6 10 0x354ed292f33ac25d6e4cb945b9b42660e3f5cb252063f5ca3961a368e592a7c29e0640df7352969991d396062ae123553e35e6a3c61af9)))))))))
(br 84
(br 141
(gateNext 7 14 0x4148908d7ed7c3fe1c5585fa153f2509f669059ed041fdfa30d9a3f4cd9ea02910cd928cf898d5588fd828ab30a6c3e901416828f0c3828fd929419ea26e51253e89a6aa648198e80a42335257c90341dcb4f0fd4f9de30e6e75a2655ccc41dfa41e7a9799a3f55630e4efb)
(br 102
(gateNext 6 12 0x3bd5e2fcb2154fa82c34839e620715469de82a848195e3adf277cf4469153f543310fd5f8672be46a89f2828fd40cef9ea24aa90d2ae462fe8282c04538a12ad5e40ccefb)
(br 130
(gateNext 7 14 0x1d48ea24b934c6d5350d0a0cf43eb3c7ea9e06e50cf729f2718fd83a4a85103789ca29d07359215f8e340c71abce57e9628d173011f2729e240d254ca8280c2c29dca7c8c7aaa1a4d8fd71a1680c4c469355088d3967afb)
(gateNext 7 15 0xc3266e333cfb18e8510d4688f7c8eb3f4f9839f6e52466990d469f67891d434ba1930329e83903a29acbf17f412c33917e64cccfb72cbc8aac447a5248e1a1966e648c9779f62dc7f142469bc779f27891243503122ef2e8c3469f66b2c5aa174539f6284bad52342bd1abf2c5fa36cf463891b94d32feae394d7a594b75850972e540467bf4b19c859bf64e234e59988d43464cf6a31317321))))
(br 88
(br 70
(gateNext 6 11 0x7ebe47ca1a40e63150d2be67aa09da46d1d4f52186973051da819734526221b15214fb76bbc3b5de7d94f19)
(br 119
(gateNext 6 12 0x355190ed8c8b37899e60c348cc2c3b54309232435aaab2063b6c6a59d6434a199c8cf911966a12fb)
(br 126
(gateNext 6 15 0x21442b1d352fcaf20663be476881b1c819fc6a8eb2b15f433e4c1418959b412d42f940c85c3469a0c76d0d0a284e39aa7c3b53e7d8593ea3c8191e3e5e6a706d435354f9f25ca6c2161a91)
(gateNext 7 19 0xc70cd63bc4d30de2ce1a5c90d41ddb031668199e5fbac41dd6751666698e40ceb4c905478cd4893620a78a0f0321aeb4f878c0e427d24613e8522a7d245da92c2481859a0eb72bdda2cdd634d8f1b18e42b5c578af31de25f96ee30ed819af1318eaa8d34299a57a06166ed505e30b1037689f9086ac0e5689bcc669da27e063364227e6afb21af9))))
(br 92
(br 125
(gateNext 6 11 0x3b4fd0fe81a7ccf0a172abc4b93ebf1aa3a98a42a073519e8d1ca234e54f90b2129a13f4d4491990bbc6a9fa7697eab)
(br 146
(gateNext 5 11 0x1fae510305314f134c429aa21dda6198ea12ac4398e7d18f2120a788ed859aa7987d719d69f)
(br 153
(gateNext 7 13 0x1da812acb89025d98a9f0da9b16e578bf4153ee520a72c844092e40ddb351055789f818c37290376cac40d4212f074f897285da40d6e3ae56204eb4da365589b89c345b88d81a26719033e942c710d378799195e309e2ef)
(br 160
(gateNext 6 9 0x5b51d2da80c1479a034d23a4552183a2678903828d577cf4728bf8ea52a2915898a120e3edc54944e0a1d66aed)
(gateNext 7 13 0x10b1ca6aa848f206838bf72a7c72adc82c04f309720ae53cc72cdcab818fd3964e40e3627dd6c3061b94fa1d53631d0320a7f4f8ef1ca3ac0d4218f0310581a7ca1469031fc5fa0b7b17f474644f8e53f8ba3aa864e25ce52cdd61f48d46482a6c82a86363bc7f55bb44394b3a9071df233cd1a42cf39797e435d6af)))))
(br 70
(br 83
(gateNext 7 14 0x4343ae66918ed639a7071863c8c59e8c5908f1668e5438f182c0c4f98e30cc981bf44f8ab0df23819234cd03838d548be44158ad70c57c862c0c69cae5e32642f318e30c812ecc78197e799d7131fa41d8a3160a285aa315f21cb038c99afb)
(br 85
(gateNext 6 11 0x99b8c76c0c4fb144c9dac720ad3142d71ae81c4c4453ef318a21ac176bbc315de13ec5908f99992140e36fb)
(gateNext 7 14 0xcf35c335de9f21c225ca315f24c92b478993188931476a0477a3cf241cfb112f93f477c0497986395da47c350e31478a650d13e71ccc8113eed102fb8284be66619ca394bac51db0d18a64c66421bca11429930c4cbed9aaf021d4307728bb3ad3e232a17d84fb064227daa2ed322ed9a22b41484fd305f2bf14227cbf3c45fc35321769f2fe66609da264f6c7)))
(br 126
(br 96
(gateNext 4 5 0x4c43a992e510d72a44ab)
(br 72
(gateNext 6 10 0xe51074387d3942ea1e7aa10a750b34729f2166a15392567c4c42d3e4a5f627e6abf2061cabf1671350c043c9c61f2d5395131cb252270b5090b649af0d)
(br 125
(gateNext 5 7 0x40c92c154b247132fc2157e57a062fe0e9f14e668af4b9765f89f40e6b3d)
(br 158
(gateNext 6 10 0x4ccc31a64352f2312f3b0da3ea7c3b56e5d9866bc0c3e93ee3296829c69bc6c2de06f31ae5b97f13)
(gateNext 7 19 0x6f1caa71055bccc4ae0ac31ca48d7e7699a40d86949924960a40cc3a383cade762bc97324bf4f8af40d0f0724a4359a5f9a70b20e829335f905a5c9c5b97e69a0655a166185fc1e4e9bc6c42825b353e4261a57e066387cafcfa93b8cf324aa89335466a21441336723e69240cc738c6aace6240ceda99354564f13)))))
(br 72
(br 137
(gateNext 6 15 0x629aa314c629912a71cacf2a6bf216c7206b71ca31e069b10372c749eaac5396e2de062de36cd0c3539566696eed)
(br 102
(gateNext 6 13 0x10349d11186206b736932284b7868d51d53e3ecf140859c0cf39a9154f5f27918e2cd3e40d6e2ddf227d02670e2509f686a165f9c6ab17e4f85fa7d422dcde4c8bf9b9562adf71b)
(br 118
(gateNext 6 11 0x43c64795642cc713ac34a5b0492a6a8181756e59cbc72a1e1a2cd25aaa844356e494a12de5e7d182508c1494553ea8b3d01f6c2c92ae1a99)
(gateNext 7 14 0x23b010bf3e8ef8ea8464a3a1f6bf17e7d26e5fc754260a32e52323eb144051936a1c354c5818c50ca40bae12284c595a223166a4649f355117d8c5425de15e23dca59a84c17ccf4779aa788f1839f2256c926d1938cf93c65e15eef41d010758cb94ab3550e5f8873bc809ded516e5f8bf43a16e5508bf0f25f9dee53e8e546443a84bf212c9266f13e67b0d))))
(br 83
(br 125
(gateNext 5 11 0x194f941d8a4f46a98a7d72a649e8d53ea84264fa9f0fa8509990a723050aed166cd)
(br 137
(gateNext 5 11 0x81314284fa27a7d768a1628c53969e2659a395370319eeb1da628c6f31f2c7)
(gateNext 7 16 0x1e32324e63a473b132769f32b13e80ccc50864a65ca6398a30505484c721c62a64bb428e50fa415da909e262a14769fd3e8093d48d3720ae53c5f22eca11432b18b1d19d0166c0c6697e1caa16784fa84d3a398a34c7b9d8ed91bac82905729a6649e2d71da18af91ab1d46511222ed9e8c1908d53943960699a8490c644bc065ef3)))
(br 85
(gateNext 7 14 0x3cc04809f63ccef13efb36b14929424953e5f98e8cbb4818c727d324b966cd103509a6225e66b8f3898bf7d84bb15de3bd921b582285db3d206669e619b037c876c0c62b1c63cce2677c74719de27aef3c4a5b5d323bd823bddb0d)
(br 96
(gateNext 5 11 0x13746cc531d3e6d1d45798b1d18e629f43aa0a31c9f6290586862a5cc734cd73e97e9918a85)
(br 95
(gateNext 6 17 0x59d4541c4f8c93949f839c70d20ec735486c043ae1a788ed4f98f2b4d475c6c3e9aaf92f7131f276c2c4ed531ab237286d3b66a66bec3e60e2bdc6142eb3ed9a5b869a7cc77699299)
(br 79
(br 118
(gateNext 5 8 0xfe7d20acd1d41355e1f5e21deaf15eb78d86d0fa9734c759fe1a4bd054291ea1)
(br 134
(gateNext 5 11 0x266f90fa77b24f1212394f2ac8af668d53367a6290e40e0a3ad863ac5dbbe4aa1)
(gateNext 7 16 0x5098a315c7051ca6b293211767913331143191766a8a169c9443a14829aab71aa628c75d8d5414c55b882b164225cb7618bb1a63bd6e40a8441566c5a69f440ca142d1178a023acef8c8971e2b7212af38e6ecd0fa58c72c0d07325013c60a20aaf176f1142972133766c74204408fa79508b76a98a1aa972bc62aed0e142628c597a8eb733c3eb8c78c1cc918afb828992859b3d)))
(br 71
(gateNext 7 17 0x21ce334d0b3346299af32a6fb1e206f72a8462a648733606315e612ec589adc5b8de176c94c8c539464c24599bd2e285f6ef062add327d16e39440cdab750bb41b4633cd1334ce31de7cc256e850cd778af79881adcf63be162850e61a6c59866a64d33956e858993d9dac712e5d8e54c986cf)
(br 77
(gateNext 7 13 0x7c9deb733c21ab7629932f0b772862a85f277cf44ca32cd13321066c0cf35bc4c264a113242c356e8724648d335b863addc640616898848e51bcf1508e54cade07051ca1b52e285321caa157bb425d42c3)
(br 118
(gateNext 7 15 0xb759a5c830e55b9cc3956e7f15ecd21225e062ddca870cd40d66814d461cac69859add2e2ccaf438599f4eb3fa170d0671e4af1fcea3e99a95bbc4ae06839033f86343ab279a26851663e8599f67a988af0fa5790f2f12e7b1fc2cd2e98c7457c2d423bd9a639314350a99)
(br 97
(gateNext 6 13 0xc6c57c8f93ae1a4366a20656284cd4cabc759ca3364e6b872abc7c9cb1d26705b387dacea61f250abe6a264b3908b33ae1a31472adcd733e06970b74c9fc7992e85)
(br 76
(gateNext 7 15 0x414679aeb32dd2b3bc7296ef920a50c545d844b54da424fa2ccaf31e4a1b4599f5218a85da1c57c8c6ac2e0a42891a0a3e4fac55bd3448cb74b9e63f85bb94d533c7f16ef907359bbcfa2695e16e57a84db3d1aa3e82cd2e6b1ecf1979032a2c541d01828c72de271d26612ec948d664bc3ca0ac55b8f95ad013acef20b2550882add0a3be6e78c341fc973bd6e246ef31c755787cabdf6cd)
(gateNext 7 13 0x3eceb19240c1c63c2c759de789557dabc7286d5b905958f92e9de25cbb1d6af8699a1cb1d1ca8185d1b5f33d3368231c7cadc829498e8972ee7a20ab343a02e53343556f0d3e8e522a72d351d0e583c347cc4c8d9e3051ca18aaf7ca0b3d10e79b364a2dc8ec144356e790fa8721b130975b8b72ecfb3d16e64a3289a3a40e7ac53361219a8711966bbc202b33950e3aabcbb33df6a1))))))))))))))))))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem nextBlock08 : ClosedState 218 (0x2000000000000000000028000011020000000000000000000000000, 0x8400000000e000000004000000000000000000) :=
(br 69
(br 59
(gateNext 7 14 0x5bce3162a72fc5ad4f0d1fc4bb1c7c9a6949ae415d60f3030d8f9417062d7333d8b5bad26b72623d9471edf24c56e1ec6f35cb752a3653d054a48dd1d26ff2521e66a3ed397e92d4d69ef30de0fd4f4b8f30c13e9ed4e3f97e0d3832ec2ca1aa71e23c9fd6f230c125c8f798c73050d2629aa9dfe28eff7d872d1e324c606324eb2fc795b9af43)
(br 125
(gateNext 5 7 0x3f486bfcbf1ea9a8d54d526869faa7143a385cb95e697)
(br 127
(gateNext 7 16 0xbb2dc6b9e48ca34bf1423787d5bd3d6b06f35d4a31d222dd525097f4119ce31424e915908b754a1a3f4f54d5f293052d750d2758f4729e49936a39fc3d5f286852aa5728f16e6ba64238fa225426b8fd56a1a3f5263f4ad43479309394142bc54f3272934690343486c8d054644ecd686a7)
(br 121
(gateNext 7 13 0x172a1234693049d18ab7324309ca508c13d89d1796215c5f2beb146a9c5288d3f54e4856e839e4234b753a6a7f0c27293a178b67a9922dd525ca3c5698e2a4c372847bd4619ca4f5c86f468fd3d4f297)
(br 145
(gateNext 6 9 0x41c3e4eba389d2a4fe5dadc5096ec7272304bf7595f838f1434485aa615ba9c61aae50ca7758909a60e97)
(br 175
(gateNext 6 10 0x72aa47ea3a2e642968eb2e61ab71419d90d5b9c6931e28d1e24ac61b4992908d53c50d38d26a716e728fd5c91a6ba764ee0e97)
(gateNext 7 13 0x10514e61de26391e3f9844756e2a4c29a9ca414e5bbb0c5b939126613963a2de3624e323964240d351e261186e598d1c3e56e3e4c272ca47e9e24acbea36e5838b49856f3b1c625e8e41d0251c3f6d71d5b9071aefd40486bc4eb4990724272a4e7641e52b90ba5e4a72a49d838a7484eb15a6f31c7fa38bf35d868d)))))))
(br 75
(br 59
(gateNext 6 13 0x10768c6baacc7252294ab638e55051a8e967a185b54bcc7b5ec29c66369434caae50ebe479f637c0c40d569b899c753a3f57294b3c3d68250e12434c7538eb3da9f23)
(br 131
(gateNext 5 11 0xf3378bec72136751cb3c8cb3b0d031ca40a767b23a729268a98ea9)
(br 84
(gateNext 6 11 0x1052727ea74759477d99a2b46195ae519e9d1cb2327d9c7297233d3a3d56e2dd5b0320a8e9037a9e6478ab72a6453b1c7d9e65ad5f48ece4cd8f2d)
(gateNext 7 16 0x55c13dcaad5cd192f651d8ee323a51d339aa62a7a6e2ae826391d5b861b95014deae64c9999f6b0c35f4d47a99e5ba66870315133c8d819036387d30cda31cf53c53a3e47cb06429699b3920667a4684bac19f7d187374366a94a76fb1434dd2926dca14e890a6a14244ea13192e58ef3))))
(br 59
(br 71
(gateNext 5 9 0x2243e5fe7d0a97fbed091565b98244a64eb18ef305b379f664a1240532a5)
(br 107
(gateNext 4 7 0x2ac9d1ca63a4c5ba4455a3455a647fa467f)
(br 125
(gateNext 5 10 0x103143339d6a734cbb09e758cf5f9fe931568d9fc5597efd176f3)
(br 132
(gateNext 4 6 0x91c3494a82ad3cd192d743)
(br 153
(gateNext 5 9 0x294c157c559facf2ec2a5fa86adcbf14ee328e93)
(br 76
(gateNext 6 9 0x1014342755a162f54c4fa48d6b86a9c649623f926cf1fe55afc279ea3d4fe6399a988b5bae1a31e5ab7)
(gateNext 7 18 0x590a53cd267d2463e82caac81a946488955b96621fb31808ad0faf33d97b3ad264d4d5405057f9358c89bbcc9cbfc9c9ec937aa9c3e54e13ad3324793e8fd35662b72d651d57989263fcb7262933eafc4991d207314044c5fb3535505206e523b1953d0c499f2378fe47147aba6a3fe8616f1d4e9270d16b3f507a3a463fe864366ecf)))))))
(br 71
(gateNext 7 14 0x4ac5dcce29cfe29d02c307f0c2af9b5f22071d40852a0652b70eb34d6ea931c729025d896549153e56e18d8e498ab7d97f471564ac7ea4cab465ae7dcec2ed5240cf924c54a074f3e93140d2d4c96b869291f281539f6ff18e72898b1cd229ce58c8fe559fef3)
(br 73
(br 117
(gateNext 4 8 0x285f254adce541c79a9d47)
(gateNext 7 15 0x3fc33c547f90a14d373ea42a50b17f93346b046094a751fad726e7a8e2908ab608a56ba2479a763ce3a8dc1c388c715b37a887131cf24a6121f50d6088ec1e3618f073edea0daf515b350f3310cf1d90be4958a72ad472fd2b63b9455860a9c7cc2462a658e5d8d786a049999e1be364e96e4c8d7618c7538a772aa43cd6e2de0e41ece10c569426d13aa90f2816b85d2fdca7f))
(br 63
(gateNext 7 17 0x4cadc7fd0456856a354e29e127da4233dea5f98616ea12351229cbf41c5f96e8915a5fbd53215ab70b7429322b4faa1234c336be42853255a9e2adf63549d1fb2b18a8d538a129d7e5ca047a95a30cab284fb1327d2e4b14e8b79692b5d8b75ee36a91472f6f359cb3aac7b57d2b53b9430cab53884c1d9e3fe069b)
(br 77
(gateNext 6 14 0x81d1c40c5f539c65faac839a634e062a5766f10795d7ceb2066394e1be668f976b70675b8eb5395671a76699ec3196ef30f618ac74ca6e5b89107955932c72a47b1fa8110abb538de5cbfc29dd6cf)
(br 61
(gateNext 6 10 0xd3253030c12ed022b4f50d22da755240dd6157034ec2dd7cf372a9c369921a67d4e840daa2edfea9449331a6a90ec6347d222850d224f5334b913aa524502b7)
(gateNext 7 12 0x1a633942a911a529a6c71a663a64698b75498e891323190d488a946a04205f3090896198ee50c63f58e3f61a728b679152638fb8d94e848cf29dca2847116279488e529c7cb4c2968229e1299b1c5b98ea944836a142250ae52a53218af924463a6502ab)))))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem nextBlock09 : ClosedState 218 (0x2000000000000000000008000011020000000000000000000000000, 0x8402000000e000000004000000000000000000) :=
(br 88
(br 140
(br 69
(gateNext 7 15 0xa5038a7d0a4dc34911d47ad543c5ea2e4f586a744c4da3a8772ddea1f73b1ff29869354362e1c48553ab498a9a3d61a8d0836a8b920d5a215e24894b3c53a1270d46c74799fe6997e2951a3d4f3569177d90d75a732d1722b5f66791a52a843561a1651b15)
(br 139
(gateNext 6 10 0xa51de609d68f2b48ea1a911ea52a341bd8ea718252a4c509ea7d91d2850a474cd4792215af5498cf3061a9f)
(gateNext 7 13 0x1decd206ad23a56bd440e2a8d28e3bcee818774c4d79a92d3bc5dcd4d721af51cd26fb15586877c54de4a5f6969ea4ed29a491d4546f436ba3d4bbbee6b330758699a27e9a5949f21a774ad0a4b54a27cef3ee6a2b4cd26aa550c247f9ea09a850f30d21b1d19a52a3c86b553e2948521a913b8f546a9cc3)))
(br 69
(br 125
(gateNext 5 7 0x7fbd4ef21a90c1ca39fe499dc869fa4366a21b439d87fbd527170d5948f54362e43666a7)
(br 129
(gateNext 7 14 0x1fb312d233cfab3a0c7abc4b3c1498ae44adea8f2b278d0c1e29b7aa2a6abbc9aa5694a630d20e2e5159889b86a2e3d51e2954e214a53b885389e4253314354e778fe61a345c99e41cfe4790d53a2ea1)
(br 63
(gateNext 6 11 0x1f4ad15a83c34434c28abbc318a0c1d062dd267999e61bd4354c2a716e679e6779dc839077a94233e0a33cff3b94e8d)
(br 119
(gateNext 6 12 0x78bd421521275ea849a4a5304a1246428f5988a19491a3ac344e90d60cd47a83ebd4d2529824694315)
(br 80
(gateNext 5 7 0x149454a720e4688d8693a3fd9e3fd1720ecf29eb627)
(br 86
(gateNext 5 8 0x21ab72467fa9c7ca7c5fc5c5b9f229e1a3790d4f8f58b8441857e2fcee3791ac1)
(gateNext 7 15 0x524f91aae30c72a57e304f25b86129426a141f4c2470fa9d4187d4d84ccfa21662bf1e4a55385f9f45797e473cc3e9e4ee0ba2689d1af51ea38c4e348c741cfa3550798ae430c95bfc34bcc7fbe4799ddea8f085304fa2c87d2159e215722146aa44429d4ee0fa5c89cc14685ca0c5cbc48d4ec348686120dea07c86c14772e50a4c8d53a89f19e60a0d3a184f22649d29d1a71)))))))
(br 59
(br 125
(gateNext 7 11 0x434435ab290fd94a0737253331f27fc6c989fb1715a7aa4e242f5988ff529318bcd442d477a8ff868f53562e4366a286f590cb42ed262b4fe4350a3551e3d48699517354fd4c44c5ea794e856a7e5a4b5312b51a71)
(br 83
(gateNext 6 9 0x828f2f5122788f21fd3e214e23d46549c341a8f53c8b24d87d528d356cc44c5ea2ad0a9c99a828f54161a18cfe8d)
(br 139
(gateNext 6 9 0x4c50d2b44f95e5da0c4b4ca4355a910de4b50d2e55e8d0c67d0f23d51a5ca3c7c8fa468f532837bd54a93)
(br 132
(gateNext 5 7 0x9abf5493bc968f29d0d51d4a5aa87fc34ca5565aad)
(br 153
(gateNext 6 11 0x23b031e7312066f206a94d48198ee329a1f2f58ea7250e6aef18e5793e499035b99f0d10d5b93e499e70721a4c4937a8ad3a90a3e50d96891bd66a2754ad7)
(gateNext 7 16 0x3d47ac8ca51730727d3917e7a82546cc41e5eb2d14b052a45b88f3d8435d8ef4d846bd47abe47cc15274f1410ca3ec85310fa7c9e44ea35ea669493d47ac85315689d1948eab4f13366a0fa6b8f34fbd65a40c8d3e4ad334e227c3c9f47ca360a9926a968ef5c86bcad5a3d60e8d83cbd66215ef54c871bd47aa3c9f1ea9310ab93e8c72bc939b9bc3fe5656ccfa19267184ecc4a1cb491caebb0d))))))
(br 152
(br 138
(gateNext 6 11 0xcd1f48fafc3f5264cc1c6a9d72b21a9b18e868c766a3446a1a63bd43eb0427deb2d07d4d85931dea3360e3d54ea5)
(br 154
(gateNext 6 14 0x52f5434156857a952868f53c8ff508f552a9c2853eb49ae46dea3f69e27cf5aa9693c9de49d7efb10a36b0c8e9423ca5290c5c4f87ea7dea8f8f56b9d6779f65497341)
(br 82
(gateNext 6 12 0x48cc2cac4fd744f98e31c9fa08592a666f515af92067cca47ebec274791524fcb5eb1704563a2ea49f2a70d52b49d7ac8441d8eb9)
(br 58
(gateNext 6 12 0x27cf50ff4f932c70454f8db2b23a6399b170997abbc46906a91ab291064f8cd47be4508c79689f4e88ba3e36594f30d1523c93a274da3d5de9b)
(br 170
(gateNext 6 15 0x63a0ea6a4e918a92b65a31d3a2a6aef509fb5b54fd1ea6a8f59084ebd65a7dd7463b34859fe48cff7e9d67ca532b07b6399a11af51e5322baf599a827d972ef)
(gateNext 7 17 0x7dc1c235f22849f2748d4a61aad3f4243514297623e364d8853f91b548ab4e8fd5747eaba3db4849d343e4fb8d1741c61a14f0d3e93b7d5a4f24347eaa495bbc549de7f059499568bb1c8ba5631dff1b18e9d468c119c8d2b49da0bd423a9f86850c75de436561df5da08f54362e90b547c91b869fa435aacd09d4f846a65521267d1529d6384fd9e4e3d50d2b5ab2d))))))
(br 119
(br 154
(gateNext 5 10 0xf929624e9f4c9277d91549e674721a43612a78ad7d9ea5c8d799cec157274cc8c2861b17)
(gateNext 7 15 0x294d5334a117556c751b16e4f8bf3f9154d8432ed274f15d3e5ea4ed490f52acdd395051b8e8f58aa649da468d8486826746c8d3055a355155083cbd5726f24e24727aec34575ea3c4f98ea72868aac8e925250d2a6521e48e9ae672ec8ec6d273312986bec8aa3a4e91d4553e2930d47972474bb49c5c4e957948ada6a2e0b75693a85142758e94b09))
(br 122
(br 154
(gateNext 5 11 0x49c81b3cc718e4fbe47cc6c59354a92562e92d56a3661d34429f3231174183ca7df6a5)
(br 150
(gateNext 6 13 0x12b3e4a91828a8c120d3e549af170933e8e33cd3e52553331826b98c435ae67a643f552c31ae3e4af1f27f4f952fb256294c1455432e58f412de8ba1a1f4bb4f95321)
(gateNext 7 13 0x79be66f1d19e5955d9ba56acc8493c54859219594742e6e4151d454b93ed3f4113790a2aac91da0aeb171f290879a7d324750d2432b0ced7539f64ac6ac847fd0c93a3a9fa0849b1ca98bceca694f9dc6c5253b46d532324e534869835133e3a57682434ba52a4631e2a2a6b333)))
(br 84
(gateNext 5 9 0x7fb5429daad3534fd1f4478fb1b1ab2d10741865414fa9d)
(br 125
(gateNext 4 7 0x12d3342e6aa7ca42a4a7d03)
(br 131
(gateNext 6 10 0x13b86b1c9b9fa436769c8af3a8fd2670d334ad4694af90f986a9275cac43656286725a484b3e6e436661e30d9390d3e4e2525729f)
(gateNext 7 13 0xb597eff414f135c13afd9194a8a9832b1af1f4dcf31fa3298e18d7e6b89c9fa8d50846c342859e6d5a55a52be48fa3a29c9998e48dae5adfe6d86c0c1f61a35442ab4c2524a11d65f881bad5b0d938f325656a424dc354924e9d388d529572296d250d030ad81c7d9e9f))))))))))
(br 102
(br 140
(gateNext 7 14 0x81a84ad1126d0b236a9262c74aa91742a5251cd524d42187554e9227fc3456a2e6290945cfb30cd5869d44298a4c4eb86d7477a42a51c67fa2e1ddf63be663ee4261cb43fcf643478a7d2e534eb488a6da45a53e931ed122d2bba84a0a443fd3ea0a254a3c48fbee623fceb3ee4261cd457a6a27d4e406664cca74898715)
(br 125
(gateNext 6 13 0x10d45d391e73348456a8e3cd033be3e446668690d8bcd45f95e83c6c25ca512f3730cab2bdf25653b868ef4349dccd1f9aa222ce97909314362f2d)
(br 131
(gateNext 7 16 0x3ba9ca79861e69f1072328e356467994a67b190d3c8c33553a8dcc45ba932b424aa8f38ea2a888c5436521870da49294554240cf32429d46e63372568695ea48f352612538f9918f33be9f3b1868dce4b89554ee92454fd9492b3be7229c869e49d46e6333)
(br 152
(br 141
(gateNext 5 9 0x5dbbc45d3f571df370bb779dcb725aaf89f85a475b1c6ada3cab)
(gateNext 7 14 0x11f45cef15aa51dec518e38cefa78e33ad4e22aef998fd2b456986850e2751faa51dec50fd5498a29d4b1533d8c3ccef8ea74509de30ca918e5514f1f3bec638d114ecd422ee32ad2b4a62a7c8ab29c5da95119a93a790a1778534056e6197e4055a1aaef1e715548f9958f3404fe558f33bcc74863f2d0eb538c51354fa84f23e4ef969013c53b0d))
(br 155
(gateNext 7 18 0x1093e4f1414555de788f9968da2a5216a9fa49d7f14f474466a8b879d54aa94b2d14ad51e7353b8c538e56ad109778ef4fa2e1df1d3c44269b35415123bd4aa10c577c544ea2a7cc0c19d3e4ad5e54bfc49a2e7f8775bbac758ebab9693ae868b9438aa365ae664ad864a5fa30e070d)
(br 134
(gateNext 7 12 0x12384a2b434ac79246618eba39235acc3a1891c262f350eb9a8eb48d2b247211ff032935ba1a7450d232b2ad4c9868b96b9a97195cb478a2a16f4377a0691ccc3ae8695a2a7ea661d76b29317292fd4ceff3b1177596e3acef1b)
(br 129
(gateNext 5 7 0x16f63292a703cd062b010c38f9de40576a123e47535b1a02ad1de82a029d)
(br 143
(gateNext 5 8 0x1df1d414799df3518e6ac0442d3e61956455e63ccef9aa845263a7ea6a2ddf2ad)
(br 121
(gateNext 4 6 0xf912d8490990a2b5523a4b5c694a4349)
(gateNext 7 14 0x3e5153c475935779572b22a22eff1df154268246ca92ba9d1875549e724554d3ad0b554ef9d91731cef3150b998a97e862bbc99a82911869d1dea90a93e9873996c0442d3e213554746f779d63acef549397f8ff3be6a3bcbaabb013f62ea112d7795d3e517808ef629098e9174ae6aad29a315d67898e918e311771ce491a0a959867c8c375aab2d3f60218f234a5de3c5053f66a3163b49))))))))))
(br 82
(br 130
(br 80
(gateNext 5 9 0x8fd25011376ba0e62be48fa027b20238e828aa730b29a3cd542be82559728d)
(br 70
(gateNext 6 10 0x4041e5ea38e023d4c520339999bc5c91e2e4f3171765485cb1cf27d18a35dea71890ae60e2e60660a2c7a8bb7f8f59b9c640556a709fa68bb3e8e533e668b8af539fa89)
(br 126
(gateNext 3 3 0x4b427e5b49)
(gateNext 7 18 0x4cc75b94e33fc729fe8b1fe274ff80aa45ba8f030b497267a2c60c5ca72baa68854e6574128e8ba77337a9ca75a3e1f4a19c7411c73345e02182f547d013ca7c558fa31e068d9d62372d69a0ef91fe808b9178d731d763d54e2e490a56ff49a663aede8f95f3fdc6534f538e0e3fc90bd44ea3eab2032b172e31c707449ec8093347e8284a42958a6bd66e8a901719018d895c0c7abe463b8e730b))))
(br 144
(br 138
(gateNext 5 8 0x3e4ef10bb6a0eb92da46bd4b6a9a3d6ba32c648c88d5594d5c88d9ba2446a2e5753250e9f31)
(br 154
(gateNext 6 10 0x2ba969f6a6d3c7c8f5a39f74318aa69ae556ca5368f190fb7a947a18f96b8f56294159633371f27dc7c72a3246479b29923e58b31)
(br 140
(gateNext 4 9 0xb6cec5cd34c52daa6cb496d1c72c2d171ff5d)
(gateNext 7 13 0x1110c22835517572e50e55cb54a087a144da328b2aab492e53a1f4991e71714379a5e5a184b9194a0a74b6a34992e86bd5d07106a093e42860cb526505365925aa093ab90b24d94e3ea34f2f513b5050718e55d0c3e65b1b28255a65ea2e479728428853caca4cbd51115ae59ba244edea5744fbfd0b3547c8f26ba064b5fe8ba78791aa7ccb56d35d0b8b8f52b5320f291a8e8bbd54e1e5f648e9b31))))
(gateNext 7 15 0x454b689aae5fb014a4b6907a08ff959f25b5853e5ca8a94d62cc43569b1917265554a09418caaa1762aa8863bf662224b91729b3d9f2f525231cb7989154f9317ca122e6227d17216f317e9aa6288984935396322e4af7aa74505ea6a8fd3e92b2636d1f31f22eeb3d62a2ab153f44f9f6228d)))
(br 130
(br 131
(gateNext 7 13 0x172396227aace86d348d987493e45ae1abd94fa4ac71d4843c6561aa8da967ecac3e6d7335b863cae762372ba4a8f41147908c5888b5b15472a4e5a088dc348ed54fd11d86a7692434525fb4145543370993e98a5e52b4e9fa266fd1fa7aa9d4fa48fd3151b39)
(br 155
(gateNext 6 10 0x3e49591f9d9174352645e86d723e85972868f5435828bc0c95853c0d8224d9e45d0da1a2aff22e5f92b49936152c353bac9589f4d5216189740e8e8b896c55fe22503a48ff45dd6e3)
(br 143
(gateNext 6 9 0x21ae51ca67a8450a1a8d1ae536029d1577cb141f69e4353218735538a7d5491d250d2469b998b9a0c0c5257278a1ae3)
(br 80
(gateNext 6 11 0xe511a45d3a5d4e47f9e242e0227c29c5c91b1ca4a9dc638cd531cf91d71ba0cac5fa7656e2e4b5fe235c699a06958f99ac345058a5352d1f496a76023e61a79)
(br 164
(br 70
(gateNext 6 14 0x12317291a434d12d62c6d1d2370d1ea86cec96a1b330bf2c89b6285d4357248e97430ff5c95621a71538a92e4a5a9cba9d3f42a5ea48e06434f52e97e7ca643c6568e92b7c9fb39)
(gateNext 7 14 0x4348694d264fa4baa413e1a8da564b45dc6c2de9b2b44b1446d52e526a86a561f4c52770d23a8fa6886a3c5ba24ab48ccf8da74a6a3a3e8d77296b5353a4b52b4789dceae4789567595b86935819354ad6548dfe1532d2b73318b2b7190330d1718b333947d35d73431234e89d62a9e9d89d8b9235c92b998e329f1b4869a276fa1f49199e9d2e65a13ae38ece4fd))
(br 78
(gateNext 7 13 0x35c44b14aaa0640d176b8d72432346e5640c67a7ca9a18c327ca73c8a92dcfaf51ca1d72ba09ae32f2325e7231e5a1ec54b0c9f5066b0118a1d6a922e9722ea7216027a86d60a3c50e764ed2b0a7a1d757930d1b90ad250e5a30e0250d6b186a79a94d406670d)
(br 70
(gateNext 7 18 0xe33fcaf554a6912f517e3e8e30f2a79f53e2395e22c7ac5d03a1ae457b143d62e2ecb94f98657a3c71a06396029735c5d88b405729b1c64acc561aacc11863e52d998d79d9518bc3438e024761a102af2a257974909e44fa2d8aa721a3d50d148a93949cc5d0d809014490d314e299)
(br 134
(gateNext 5 8 0x15d4acb5a8661cb4aec748ba56aa8ffa18f51d72153cec7ca9ab897296cccbc9723e58b35)
(br 161
(gateNext 6 13 0xf51326b9b42a5ea7d0a97aa1462b041f5eb2d394909ca81a2eb922e549368489f9a8a6bd50ae30a97ad5445a062bd323e893c0d3e54c74fd)
(gateNext 7 12 0x1010f27d156206c50ff62cadea7287d8094e8908f0ff9c9f5ea7eaa43fdea1f5726b8d7608b9aa93b4e63a7ea144058a3d65a368e5328c53d4e25352d3951216ef512b80a9cc32fc90aa4e53e853b56aa46cd58ea64a68959f55218af513f35448f5315321332b1eb1b133354784e4faf542899316aa172c58e9fae3))))))))))
(br 144
(br 78
(br 134
(gateNext 6 13 0x2636b1eaa7143b593ca6aba45909759ae539a65adf73b1f60f36542aaa4248babbfc7ab0c4754e61c8c84a0e395167d98729)
(br 150
(gateNext 6 11 0x7aa64fb30c3bcee7d99e25cbaad1ea18a4fae8aabd52eb713ec109f4babc4d5f6569d67fae456deaa9)
(br 148
(gateNext 3 5 0x10717479b953518ad5)
(br 154
(gateNext 6 15 0xbe9e263955548a5cc45d60a4667bd41e686ef123aab5c7a9e248e82b91557a9d624ef5608935c99e6bcdc8d8b5cc6a2a6bec3adcb1f14e6a8af3c8ba3ed72a08f5608b93958630ce53ed9f19)
(br 60
(gateNext 5 7 0x42462931aab955d22e9da828390391bd47d9757aa22b9)
(gateNext 7 17 0xd5262e529a711ca650a75758a8523ab946438d8b6d0ef31863428ef7997d728ad458a763931babd43beaa2ad8a53c79a64c333c9309b3919e7dcecb2bfc31aab230cb1716e558fb4f8fb5552e91d05ea2b4989eaf115a2b532629035523a7aa6e3d676711eb416a8ab34c77a5cc915a891eb3120ea72aa98bedca2aaf50e34d5763211661bd47d89ae506510a4d724f))))))
(br 134
(gateNext 7 13 0x778d54752e3fd3e3bd36ad276a39033c53bb58d5849fea714e35516215364f8d505d56a2d1b5d1ea2fcf140c6abfc46abd4ea911a3c8d5cdae48e8eb40c24cb777ceccfb58ad3d48ed54f14543cb16ba1e51d18aef38e1255c4f2d69da7c5e5aa8d3125d7fa6472a9683a3621389a1beca1a6e81827d56463ee52c3)
(br 150
(gateNext 7 14 0x4743ccba5fbd455113353144698a9b11a63aac2e5aa3fd8a9f0ab628c56b8f98f9f64c46a9fe5be3655ab444b14c17aa647d9e63ed16679f22b4bf2e4e660b94989559b88d718ad6b8f98f8f38c9175c94322ec57d8d52247d85d44ab4569f456d728d7a839ab4aa8f2ab1eab72ecc74ca5c7a86d56a9a3d5323d5fe2b5f62b4655f8ba2266aa9)
(br 154
(gateNext 7 14 0xf51825cd047a994c906db6af298b147aaa43549f550773ee628f8ca33c7aa4cd52d655a629926ea5a7cff2df43263232d6a3afeaa2acf945c9bbfc7a9747aafcbcc8e8264ab41935d3694122c67b555a55d6f1f6bf175cb19)
(br 174
(gateNext 7 18 0x4dc545f2113412e8f95f8977895556d523e4d34c96f34ca1974a1afe46f52354d07d7a88b78897234992a4ba1e2ad5f8bf1eb1d42c8daacc43e9e48e8f5a0a9a3c91a78a22b9173151e7193244685691aab1e2b7354224ba9327e8611b15a688d4094d2aca6a7d720f2f54647f9deaf22a4f8a781a3a38d1787426ae3bcf50bb094c88ea2e72c5)
(br 122
(gateNext 7 15 0x18ac1182970b942a4cd51564ec6949c5f4f9361e66f1cb234b88dd9434a14d549ab42354e2b44698c45aed26314ad0ad8eaed2e5d27698842ab54e50cc18b986276ad7dafc2c93bb6941629e40fb37a7c69a4c5d9ed5a2b4ba2ca18ce26088d34ab57e3c9f46a8e5558794f95e4756e1cb550aaf146ca09755a086ad3048526d7e990d3568fa3691d788f1555162871d48d6d236a1ced7ea9)
(gateNext 7 16 0x79b943954b79cdccf1aa8ed0cff1ab234e4a3a52858e5919febf0a6d05ca475373ed15aaae45d0394f34d5b51d3ee8249d2b5b4fba194d9d91d4566e474c19c8e5474b69e6cac507797f553250a48d094dd8a46d292535529ac529ab90b9a6bedca78d24b58a7a3aad2e41f49f556a87daad1b2aad52e5ca534f235413e3b4f29a8ea9c7c9e2c323b1762cc444955116d5276c54688b3955b19)))))))
(br 95
(br 70
(br 60
(gateNext 5 13 0xaf21a7a9564d986b92447aa6445573173e486b04e51caa7)
(br 122
(gateNext 6 13 0xff1f2a09f438ddf33266c713b569530d246699c663a9c86b5423ae4569f25cbec54b0c25d5a50e76548c7ac95946e6e38e664b6462a6623554f1702d48eee48cffa593642856a2c8eabe2e99)
(br 138
(gateNext 5 16 0xa0c04ab51d0b24c9f30d3b2167ec5c86be4cf1df070c386bac3f61aff1df19)
(br 66
(gateNext 6 11 0x246759867d8ad8bc351d123869d661c1c5d49bb561aff2467299222dfe8b8fba0a3afd1f6608e53d90d4b8e575a168e8c383a0319)
(br 58
(gateNext 5 10 0x3ec509f280a2efd2e4779f31d18e949aa60b94ba9ab1914256a6e3bd924b53245c6add5ff0d)
(gateNext 7 13 0x4acef45c8d8fd91a2e60992e50f9405ca3bcfb6aaca0efaab56eb2d1fa554e596856c069b110e57e8e57c8d5508f9b6ca4ba82572c748387dbbd176ac64258ba3f4d5918d5949fe18f3126212864a4a522b4fb0cb969a11f56942e5228729ab7930c8ba3c5e2052341cfd24c9da528bbec465aaffa5891b945e64648dcb3113172ca4619f72dac8ef3e5173fe6e174fd30ccf305930d))))))
(br 62
(br 122
(gateNext 7 17 0x590a0b966261176691f2712ea4b85921cb4a688b2c94da59314750a27d1ea920424d5a2a50a9109798b5442c5442a66c70e53e52648b0418f1d9d9f68b986719179994b91a9c6494e609865ba6c3c98269a3696a2a2ec438b83cc350a236a92dd3699)
(br 138
(gateNext 5 11 0x3bc98a1aa121a5cb94989ca435525c926851ca891fa911ca5c9fcc126299)
(br 150
(gateNext 4 8 0x3ecfd1ca24e1a6493e3bcf9218fb8fa12ad)
(br 58
(gateNext 6 15 0x6756a5c4f9ca2a59233cfe8b11d434f95698e409ca9323c5c9521e992892447eb04869aa9926c4892e568f9435ca354fea1)
(gateNext 7 17 0xc172d24d51414291d728fd3fa84849231264fa14d5869fa959498b91d355f22470d72ab43561a7ea16435fe43472a85262a5862470d42cff18e8923cf6394ef3fd6e1faa12bae57c8e52568fbe477c76aa0a186a36d54c983311ca394919ff0d989078e9e23c6823c4cab913172c44779167e9ca4c50d5390d394c92a460a9cf62a586408ad126ef5b8e54d87b3e50d2054329)))))
(br 86
(br 139
(gateNext 6 14 0x11d459de8588b7ca4caf1ca428af22cea5ba5cd50e2a721a434f942cfb49a4449a844298242ce34b88525ca945a7c7a8bb98ab63d65a4d63a99)
(br 76
(gateNext 6 12 0x4347793f3510977884bbe1a34e0e3e53598c743561a153579ac8c9ac445dc6c6ac7caa9f698a025ad0926b432ae1a3fd523ee3f2d0bb7c87fcd61b2b)
(br 69
(gateNext 6 13 0x98a6a24e5a94929888b78dd1c779d63060e406227dcec5398224ceeff0b72995e399d4b58b75ca522de36355e2959fe51cb71269186c649d9fc75875b24f656dfe6094323)
(gateNext 7 14 0x1565b8779ece6911de9707b48a14779ca8910a631de406768599e7fa4c24e1a809dc3950d4291d434d26aa7c858e5948e57ca228da3e3e4e54251f968a3b4c971472b93193a4e6a4352712ef94d51ba1bec319a61dc9f4989338e862de461faff1230d21b3b48e56a70f64f9093d5de0ecef3c49f4761a276e5538e548d0b3b8fb3bc4fb3e6a33e5733))))
(br 76
(gateNext 6 11 0x524413c5014c45060217932ad24047da028550cd61a3ecf5142ef18eab2265a10aa121abb55662194a153898bbe3ad5)
(br 66
(gateNext 7 12 0xc147427c91848ef3f4e57d8e53f44fc1d166389bc348eb944fbf62ea121a394b90e534add163f586324b784a6c719de30433c9c777d98eab10d7a8e527c86a2c4f9ec5bc5d42a70e37e8b727c86bd54e19d1b34df63ec7dbf453bd451e3a94c1c3d9dd1622af534e2ea9)
(gateNext 7 13 0x2ac3c9563ed26434f67e8ab919195b8fd8ba84509822034d3c8c630d1e811266195e5589dd35f68905d5487eaa6666095e6187eaa5f623ab9448fb509d425c8b1763aa053e5588e8eae530c9aa3a81156c73bc4ba7c408f63c5fe618672e93e8b1024791625d3f1753542d5))))))
(br 78
(gateNext 7 16 0xc305b986e51d6625d652fd354c514d2ae63012041d72745e027894f355f7350c572901a093f090b71569f2bd86316122bae553855b958e5046acd62f19172264f64d94d16eebb28ff4653e838a72bc62a6d1b0d1864d572262e5538e591867cd50231d5ef5)
(br 122
(gateNext 6 13 0x14130c9a8ef35e469da36959199b90d9398eab21a3162a5353530632af1824c91a63cc42361a282c172aba11ac54893246502a7)
(br 70
(gateNext 5 8 0x99a6c3bd5715129389123eb5444b9446481c5449a2c91c1d8aa713e5594efd)
(gateNext 7 15 0x98a6a8cb14405caa08f9999f683a22848c58c9b5552567c87ccd6ae3e6864ccf9988b70fb50c648bcadaa14f2927d4345dca3ee362633b83c348a929728989b51235481b9535444a6bbe564ac8aa2486b5486b96e64c69e454e58cd74628a1728e5448a76198222a9f5c9f498a1a21ab7728f341e4e7d88545529444429f7355c9922e582fd))))))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem nextBlock10 : ClosedState 218 (0x2000000000000000040080000011020000000000000000000000000, 0x800000e000800008000000000000000000) :=
(br 140
(br 70
(gateNext 7 14 0x2ece53344c576588f357982ff1171311f4fbac4f9426099a4e8e5488cf3ad161617fa7c7fa2d463fc32b94a99e68b57bec57a161839d518c5758bb186af15ea37da04c28af3adf679aba7691372c445a5ae60913446623ceb6c71de7f961a58eb9e94b7d8cf97867bd5630d)
(br 125
(gateNext 7 13 0xef2cc48926ad176a12c49d30cae843d2d76698eb2ee422ec9158a7c54d7654cd34f85db4cb313e9358a2cc3876a85764ea3cbb95b52e5e4c44fdbd9fa78ce2969f9d8d352e8ea310eb795314ba9cf53e8595353e5e53d538f8b7d2e762ecebad8cd295623ad86af147ae89fa789fad8adcbcb130d5f27)
(br 133
(gateNext 5 11 0x176cf31cd347caf3bcab9a721076dbd33a4cbc76963391dacd)
(gateNext 7 15 0x3ccff0bb52982869223553a619e486a123ad0d6a90961cf4848a9bfe763be668ea8c60e626796633cff7590976ac4a5aae92c8444dfe3fd3e8e8eb849de14aff9e9259098679862c251197b24569da2959a514459d6d54d46d19eb1314c7079a96ee9f7f9ca584ff314e54be1a18a6abfe62a11428f8ed3ad4a242869da89bfe6260a3a3b566929cad3))))
(br 125
(br 147
(gateNext 6 13 0x2a4930b324e1aa0bbc518eb28e82279e627741419423cd769f0a3dbd3ed31414153e919de98d3ca3a7660a4698bfc56d4642d82305763fe466995b6190b30ca0a7cd34e566af)
(br 105
(gateNext 6 14 0xd541454d7660a4a54e1a5bd47568b13fc879b8b7a8c58a75211630b9da7c2b54a60972486634f10e17d774f9d72f0a3b7b3e85acc4960b1f1fa56a222b66e295f28297267e4a3e61a5de3eaf)
(br 87
(gateNext 7 16 0x52c67aecd70979972e778ad1768727cf95048d9bee2b30cf1969610f4b59a0c60cae6ba8c1dd532ef713ad766b9dec3a772306f20e965da467eb942ee0a7e93d728a12b64a62ce4315ca7eb0c2956f1f243aec572524e91eb30aec1a5a46f32a70b)
(br 81
(gateNext 7 12 0x8914a5d9125bd224edd435ede991ae77b1452d0e52c4f4f94b56a5e297834ed93b787a99d1e6f296759763bd1ea10674f8677a89f18a4cbfd1267c4f95d2f3bc7293ec5568ff47a345bd3e53cf5478bb77a1683)
(br 71
(gateNext 6 16 0x54d4c9f3ccb31ae913bc79d6d1f1af2f037679df4b0ca2789f19d22eb0633289f499865987330c67ac5231b1d646dae778eb989727ad04759525c8c619d82899e6ff17659a269d9e68b)
(gateNext 7 16 0x872cc829214e8f24890e669ae670d733d2643893236874faec3150e6798609ebb1aa910ef392b49d4fbac5291b3aca147d3e0672ee361e6229f1d65da1c77ce488b5d2689887798f99192167bfc6796653e461ff53a58b333c4ea7dd68310e4f88733c9e1ae4fa5f5360cf348d13b78cf1dead12677ce4e51ff471fea7a7c678794fb5e3627ccf2cdd68b))))))
(br 133
(gateNext 7 13 0x34d0d18e69b8d5b0772b5a634d45719e65ddbc6b9ea35e6e35cf31fa79caf3eaf0af66871a1d466b93164bbc6ba0a31cbb18ef338ca3b79de57a3c579ae668f3548c79c9de34c8321d7647c7c599ea618ee31d7631d463cd1e24af3578d7292a144cb97695777cbc1654677a363d5123d55a1ea834e60a46cef509059b9613d4af4ac33a7e66cf)
(br 113
(br 71
(gateNext 6 11 0x61b24a11bd1b31c829de414224fd6c2c59a9398654d14284c95d9621bdfe61a347a9397c9e72f14ac1)
(gateNext 7 15 0x56a2cef15a508c9779623b8a51e506b716e7788b58982931d66988b3bd269d0b124d6ea91d6c306f758eb484336495f508eb2ec5bd926fa28a641a6e414eb0a6876990520c425d75f4dcd30fa4695af93ce662ec5295af93d4f397a7c40992569762ee26262ff1ff0d17315424f94f9dea31057c8a57aa3ec7))
(br 146
(gateNext 6 14 0x4ec52b3cadcbc67a5e3963e52d1f56be49c94786a567692f64bbcf544c27ad52b4bb1aed3515f26498a76a267abcca09861cac74dde6fd)
(br 152
(gateNext 6 17 0xc9095c35aa6493a5bd5a4368a28d8a5864676bfc89bcd1f4851d1764f45b91b51bfd92f523a3be1aa299a2edeaf9)
(br 143
(gateNext 7 14 0x1094ac9ebccfd1d6ff54c31612a9a1ac941475c4c578eb3c9e6589ae5860a1497c96186a127eabcbb414d743c8c7c9e627d0d334c375a267e88d285761f2af39a0b3309f758f395a0aa9a4659a26d3082c8c5da1cf944dfec7)
(br 137
(gateNext 6 13 0x1fabb29652c649a6bb182932250eff0a148c91982a7dbc91ca5fe59b1c1ff235da6649adc79cbc5198e8f08b9796649bac3f552234eb4996e2ecff47966cf)
(br 155
(gateNext 5 10 0x3bc50c6c456c246e1aeb15e8d90d75cec84dbc77a37333cc4fb4cc7)
(br 134
(gateNext 7 15 0xb9132af33c27d069d182758eb4f88395bfc2bc9f82875b54cf275fe7792b7c875bfd1b252f95695972a8422961445fe2cd3e61b24329517f87fabd2b20a8f07782a7dd6414c91de9d67882bfd821df598a851b550535df28d15a6aa2a2d69f759cad312759cbc7c92b509927a99e5a4cf3051afd)
(gateNext 6 14 0xd73e461941234af27c51a048a946a97fa5ec929248d1b4259215a97be499c254246d2388bbc7a8ef3d67a5899b2b1765245dc8ccf3052b505eb0516184856be52b5099a72a2a88a465cbacd3)))))))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem nextBlock11 : ClosedState 218 (0x2000000000000000000080000011020000000000000000000000000, 0x4000800000e000800008000000000000000000) :=
(br 125
(br 147
(br 87
(gateNext 7 12 0x10f231df5b27a15dfe489a628d4e8d2465d9666090141533412de56c5dacd0f2f0c179ab654ac456d46419a634cf359a7c5169e27e770b0f27e8e665c91bf61a2cd23604829453a3f636434e59489520a892b7351ad1ec3)
(br 83
(gateNext 6 11 0x9e8be3cceec110d60cc46b0be69a9479acc3b5a620ad36a8b5b4d4386a0630c630b633accf34ea7c98939758f533479a75663d4be528b35889532464a74a560a3c314be4493a5290d50d8230672ff)
(br 127
(gateNext 5 11 0x953bc6aa3646d4a4358279a62ada7c5190f390c151a6291ab74320a5199a27e7a799768f)
(gateNext 7 16 0x1892c4eb498c551982918a34191b59bbc324c9d050b105c9b4cbb0635dddc5199d821a6c1236b12e4a1aec4ed6d4a2ed47819032decaa8e928ee97b4cc313a6ad041de1a91759611268d976a3b4c7ad04a3b56621e451e7b05314913d5210d34ec6433bf4b91a65dc3448a844ea0d669f0a324d8256d4a4d541988a51e475a0c51a34a12a475ac45296c274f20bd22b31d659aed3e24cbb30466acdde8f))))
(br 144
(br 87
(gateNext 7 16 0x54c54d5a46ab6619f34b14b83b4c72a7a769ea3d475a0f4b0f9a5c7ea6810c3398ada1d066b8de13d3e30dd669cdc3167a7688cbb6729d9399abfc3958a4f5ea698f5a4ca42355a4e60ab91ea3d4c59e852aec37a7cc9468bb494f93d47aca55b1b0ae27cb3418d62950e3d505839076986b33e36919d69d1e649576a4a32cd)
(br 83
(gateNext 6 11 0x2df2f15acf4f4699771f1826990334ccf3993f3713d608ed7594613da63b5762ed1a812722721f3cc67b7bfc768f55d8f5569a672a6b290c56484fc0cf24e63e30d1a699e69d)
(br 79
(gateNext 7 11 0x22505314ad1da608c95693d5298a34d1a5716d5295218b6d5d8e569a047a841d055a3ea0a3d51a1cae48c9ea193031e49e294c9a08e53d51a4d50569a74989d64e537829f246d8a7a9053d5763ae6aff)
(gateNext 6 12 0x671536ba2c6ba0c6b90e89045bfc9e991dea910221c5f10f2f6b8bb77a16a310e3fe6234d8253df235e0e2ec21e86ef326369329ec30ceb311a769522ec64a2d6627986414ed274c3295353d526cf))))
(br 141
(br 71
(gateNext 7 14 0x2ecb324ab124b73152589663349d3c8eb378b1469dc809ae7297630c4fac7062944be0a9f334efa0cf482a02988cf2cc98d067b4f141828b3669fa4166a504ed928ed2959e89262608671f24f2353ef50b16782fad89e358cd5d8c32eccd448677aa449ea027c93d94a624c4677abfc359761cdfe326deaf)
(br 73
(gateNext 6 13 0x13d4a4ed262928b92c50eef0f27c895619314e51acf0bb518a5588e5274b33b4c919311176c59c9fa3acb350c17b0cb7bd64a9f0bbd0c5dd6ceb4f941438b177cd430d3e335de27e72439a737)
(br 87
(gateNext 7 15 0x1595249ecbd411ae518b3a9d2c67953b7a967309a2b2cf7ea52a933494a4648f364a752b8a6a34e5e54e86bb0591be46978a3a5c044a905769f24151a4168aa49055ca22416024e882cf58a50e6a2df2341d9b390ae6485766a72c3)
(gateNext 7 18 0x48c73063a9b5cef25e294f97fa1c409471adae77843b5d76a3272a586321503222d30c69533d4a54cd37e9830dea395c1dcaea556ccf0574aab48b0bd8228d5228467c0ca31bd722b67934ccf20a9ad1c92d0469863458f29ea856234c4b0c669a1d7635c872ee4f10e9117733d0451d3c51bfe869f051b053e67b0c48d53073329dcc3678bb2ded327a5693a629357eab74106e33a453eb3))))
(br 129
(br 71
(gateNext 7 13 0xa10c6a9a2c4a9e450a749ea72414ee276327ae0c4d5764a5376b9945d91f2ed3e4f1422ed3f5d2727e8ae99ca7ade6f0cea53f53f4112a7a8c3808cd8ca4444cce306965bea654e3ea19319786199e6ea71666a91a2cd2a1b84f668b35494a5057345)
(br 162
(gateNext 7 12 0x25e9f106d51da9933425e679cd4e4fab427ed6b30c94f89f19d669d09f5d94e2f89f75aa43592f539d6c51165b49d544ad23446d053e69ae46793141cb348d3a2e5ca33c672e49ea6f832cea229d0ec3)
(gateNext 7 15 0x7a87e99e8e4a6865be968293d3f49ece63e2ba731ea828edba8c34e93e5ea712219d4eb309eaed4b679468309e53c4ea9cbb3ad9e6b87ab3e628b1f24e63ea1a966ba9e8727a8889ccf63e3d4b9989113f66e9f0674f9515888b13d33a969f6a8cf296b6942a0a7c1b99f2f5c95d538cf948a8a7e6f35)))
(br 126
(gateNext 6 14 0x51423e96bb34ca594fa899f1f43429e7aa88cf15ea5a2a0f292de57cdc94d0c578bb47a6e2cd0794d04496973b08b679a7351725bd664959e5be3e0deaf83ce41bd063194723)
(br 156
(br 114
(gateNext 7 16 0x28c5d9f227662205829f3bc651d6c313e778ef98a4c5da6277a4652d8213dd68b13e699dc5494b3af0632a3c5be329497660d828096d34df20e4d327529528eb91abcb69014668a466ba9a91982d0452dda14aafa28af9ec1c6993d2b4ed759014654a28ceb608d349662495053e60ea7)
(gateNext 7 13 0x15115acf2a2609dd0730cb334c94a0a92a2234e325693d495821bd9ea72a2608d541497bb67a4dcee8f1a64667a545da6093d82a6a2e4d592a7c24d23a38c627ccfa990531582898cf23d359d8a9dbe5e8b15a12b051c50212aed5c92547853c166e9493d2358aaf))
(gateNext 7 13 0x9511972a7444ac2ed23288a628d24acd1927299b94a6e98ae232646193118fcf452ec24ee7b2f14b34dcb072cea5a6e5fce54a9114949f4c44ac7e7a6689f9799354d1f48d0ead1f22cd0e4f5314d5054f89f19d4e223878f90d4159f47)))))))
(br 140
(br 70
(br 144
(gateNext 7 12 0x324c51cac10f24eae47699ab11ca459dead1dcc30d63fd8e62a4c628e560986354f55c8a33048556a7c3fefaa1a1650e763bd9a42d05b6abc15dfe3960e2b4f5988ff62a8650e063949f4e90540e3e41d5ea7)
(br 129
(gateNext 7 12 0xb10c752a1c6b95a608f558a8c2860a28d825697266a7c51a7460b0c2c59e17d863b8ff33d7615aa341479244cd3fd3e8b09522dfe52d23409c63d58e48c9f13ec34e89f9b9053963ea714228c315466f609865c8955893a28cb12ed4e8f)
(br 99
(gateNext 4 8 0x7aa9479cc5231e72710779ce4c118253afaff)
(br 96
(gateNext 5 10 0x1450ca9510d72c1c3ae1b1144d0b1cb3915d93bfc3a895c349ca3dd6859af0521b1d)
(br 156
(gateNext 6 9 0x2bd7520220f4ba2b9451875bfe7a85b544f5d6c50eb7fa16cd1fe7598a20eaf9e8eba28ffbac1489a0b1d)
(br 69
(gateNext 5 8 0xf354d072473b0877794e10f073ad5e1bd4b186852ed3e41d9e4059b33)
(gateNext 7 12 0x14b19a9321c8f101ae883a1e8a2be0ae515e7293d4164e20aeb2c5311cb07a2c345094e20aaf938a7274c32e44ea4c57a3dd62ed4a811e6768cf939d67283d1cd421c54b4dd0b9dafa66a543c883a1c67c9d5e2ecb9294ad2bcc915e5da1dd63cd0b41cff4a8bb3ac93c459a9f0f2578bb318591df33728bb49c9d30d3e1e4e51fe839d6af1d6c3408939caaf1caad30d2aa3)))))))
(br 144
(br 102
(gateNext 1 1 0x89)
(br 86
(gateNext 5 14 0x3fced20e41e3e27e6241d6660a8683324bad7475c0c7fb1477c943be8b0b2ae2dc9f819def5)
(gateNext 7 15 0x415eaa534cb11121ca79528a5268c5368c54f9633d1065d4f527a654c485ce54aed18a0caed528e569972931ea31444abcc1648e5415431630320a733d457b0c519623b96663a2d0641cf5b690528ef54bcef3acf3ae9073ccabb55a641417512af0e6b376a74419ca414699926b0d479acd6d4e8ffae8ff629057a8c59289cc9441ac489a7479325da95)))
(br 129
(br 102
(gateNext 4 5 0x3ac83957117477fa8501)
(br 158
(gateNext 7 15 0xe550c3aebe5a5fe50d07a091d48a0ca3b4caf9aa1cdfe57d5da295d9494e314d59b969a1a8422c7fce509213451635d418a727da63955d2d34350869bce4e48e034f19e47d06829fea1aba888ff2c6726992380d4c6793e53841a74c125482a951e106e58f872da68616eeb629663ae0e285a628294aa6e5314ff98d5c355fe539053153ee3)
(br 86
(gateNext 5 8 0x23a8b21cd33944f852a7d461d48710eb7a5a0c439463fd164fa843a91695)
(gateNext 7 14 0xc52944fa74c323ab32fa698898e9c6a713e8e89d52a2c8e94a33d3a53a3c3ae3a7fa84415a64754233c87a7829d3aa147c4c3ae0a29dfe7a9062847fa0c61a14f5458c927440a863aa313529c728e553d756d20ac310748dca79a2d3a51d3347d013ce3a20a9d31ca713ab77ad2c2960a30cb914e8b272b34ea542ba451427aa2d3a3d46aa854734e3ab1))))
(br 156
(gateNext 7 14 0x267073cc51a6b6d634ff2271d12a628ef3fd3a8ed7434ca9a3aeb3be0e2c455d5ea12e44794260cdaa582a4e2bd051ab277f8e51cb2333c72a94b3246033d0a2a7a77b94c58393d7fa3aad0ef3fc82bad42cd20e649259b872a0d7220b074e8a55694b54dfe1a70593bb489a0a4154a34d071dec133e670b)
(br 102
(gateNext 6 9 0xa2bad0942d073b5250eb999bc9995e1e48f5898651d014394b4cd2631c2bddf3328aeb4f8af3bcb321275a7e4ea1)
(br 158
(br 153
(gateNext 6 13 0x1073cc5bd4b759af532de838f39ba4f5b44c83a3ec39073cda689d5cb796982a1b5f1ca79d7482a3ae320e52eae5daba3cd0764bbc35dca27de677a3b01)
(gateNext 7 14 0xaf07372905578729cd469d19260a5453860bac9d5785d51b14bb18a60a945bafa2f34b9d8b5c3516435460c5a5a0d134e976574b327d42ad1e65c8cf8690d77a4a285aa9490171869b54c93cced294c512aad0d36aa7dff271ca3cdfe88a1a394c956a3a4de0a3fd05ae8ff4157623b4b2ecf3576122b75750cf34964e0e70749cbb28eff4954214a59c9e0345))
(br 151
(gateNext 6 12 0x2933321a72a3a5deba20b5d93a129895da0b2482a3a4366a2b68220aa53accf41e6620b5d93a845bdd737105a4a4a3ae6a86a62d3)
(br 88
(gateNext 7 13 0xb7c1441ab5073cc82c744ea8a50e6a3b67652cca5288522c679de5b89f45a0d5a354ed2565c5070d4a8ed1750d50c244e851506ef8690d7aa0a3bd765163a2c2ef2851334d0550e6a435354c5da3ad0b17586d85433cebb331aa8e8537a9da5855d8290589a4b27)
(br 74
(gateNext 7 14 0xf320b0d3243aeba9a96d3b479cd696275470920a3ae965d4c2628ef5c875d2d3a7993576860c14a2c44f3aeccc60972851db130ed43467c15133a905575421ff059d945435de718ed92c9c84a6694886a0cf515e8b1d684ced2510692c9e9633e26ad)
(br 147
(gateNext 6 14 0x21b4528a394f54e8da76a1d1321a2bf5b75c153110544ebabed0482c947793e89ab51d1457fa4a899ae8e9c64cddea3)
(gateNext 7 14 0x56d6f1054ed2c4753aa321a3be3a5dabaa110ec520aa514b77ab47fbcc4768a3b66a21ca521a9d2b43ce6b5d47495d0696505358983beb73548d0b3b546434f33951315f57a197d3b51d2b50d176a5a8e770921a9a9e6ae9ea20ee547c86d7cf51aa86bbced1e656dde2be0e9f43a3a14586bad0109f75a7480a94f51cb0b1d71d2bb41828cf1db0738d5f35c5695e2968733d42ef5191d5762733)))))))))))
(br 145
(br 119
(gateNext 7 13 0xa5a1ca9a831b1ff39255214cceb21a418a9a1e363e66621d334a91546d62454f9a28f99c90d15ab77587fabe4ea11fe41cee3cc8d942f927b07439078893d80875a8a36a1c36d248aac61a15ca921a5c907152844ab35168d0ad6789d43941998d63fd1558837378f94050d21a26ab542a3)
(br 80
(br 81
(gateNext 6 10 0x20ecf13931abcf92724f507809079b8ed436622ee26ff21a44bac4e4f9839077f97621e0616707809bc469fe458eb5787fb3cdead)
(br 103
(gateNext 5 11 0x2bc578bb15e5b828bb3c8ae589074aa0c435fe5396240f2ea1a2cb314ec3)
(br 107
(gateNext 4 7 0x15f3d17657a0c2467a8727a9d236ad10eed)
(br 129
(gateNext 4 7 0x2dc63a1c43a9c76cc42f9ac8b176ff)
(gateNext 7 16 0x7cabc37863c54a949d5ef330ce323ebb14f378adc1d5e61a2cd30a7abd1f7991b22e0e8987ec1da68720eed069abc8b7e9da27afd18f1549de671a9c45976848878d92b2ee8a22c879c829abc8938c2555e8715e8b2731b8a9451167e86a43d2d4e15ebb29d3193bfc4350544d0e21a8121c959e69515e8b538af768b729cf38488a895d861aaf418414c676abe4aeb)))))
(br 103
(gateNext 7 18 0x14eb110658a7441ae43d516a5112a90ea0ceb9418de2cd52528ff3ad6295266a792746dfe49e263b9764351649cd7819d6c915e2bc7aa1a3f50d4aa8c7ea068b11657c1441917291ddfe5d50d4c486a0f45ab8652bd8640dd63ae564f481c05223d50d3ac45ae4a91467d15e958a8a98987fa8c61c0c35bac7f96c759dc3ba74a1a2d4e8d)
(br 70
(br 97
(gateNext 3 3 0x17c7aabce3)
(br 81
(gateNext 6 11 0x35d8e56976262c743bfc5698e6f0d7838a75698ca293741cff49e1aa19aeaf14e3e48b57a070114e5d9622ecc63fd5ef5)
(gateNext 7 14 0x15f4349907d2254a3d55a869035c91f22d036388fc0c8344dae3baec7f85f3fc3395f265febb116c5b78bb938af9beae2beeb4cd0349c63588c54358e1bcff21c54bac339a640c0cc78f88b31d3aa713d628999a73d1e6b95263e3f65627b0735d5d568633fe1a3fd3d18a8b3950d808d71ff0d40505287210a77fc55ea4f5453fc7ca1a5165288c7dd6af)))
(br 87
(gateNext 7 14 0x52c3960b3d2b47aa7492bf47e859bf5a68f98a64ce45886164bb43ab34a088735da6f321a4149eb254535907c188722d76a1a569b94b8f869506b6314a510e379630553bfc95906237053cca713982cde4a21e3eeb)
(br 143
(gateNext 5 12 0x1f28721299206a718f5720f3314aa914e9d10e9528a539415db24eb0952787eb550d3798ed3)
(gateNext 7 13 0xd31d68188b355a63ce9e34dae6f10d69852d6f699d66b45906ad858a1cc93544590699106a93e47eab576ff05710db7a1c6f7fa8c809fe5be4a1be623fe1a22c871768340ca7b8e0ac71a630e062b8e35b98e3b4fd2071538c9e9fa928d52c61b5f1d6718d7a7c14de10f53162b7a02819bcb726e2ed03b78a393b25fea7)))))))
(br 155
(br 105
(gateNext 7 17 0x5244e5fa8acf45bab51d0923e4fd838ae889da2c616286cf2535c6b9c659a069f1ca13ef99ea3a39612769ae495e72f206929c642c8ac0ce328e5e75cc43954f1316e43a163e62a6ba5e498774fa270d206799d61795e42cf338caf4fc7c5b9aa7ea1a8f89ec7c8abf50d4f89c9d71f3f50d5789f52c8fc0e6aff)
(br 99
(gateNext 6 11 0xb341c2ce0e8fae44760ec538c8da0e71bd4a2c346ba0e57a1a8323685c94ae9077e9e644e6a35d138e8b9728f98f8f3988e54e4f392a1aa1)
(br 129
(gateNext 7 12 0xa143bfc648e55086f3fd06b730d071432f18a608c19e8c571860d0d1b7a97d242ad30c4315aa92dd9220e8520e7199c5696c48b5c42cc4a8aa5429f0de19d3eb31c63243b5923d55a7993e5e2246b96f509e73d4c4c52b63e32461a04e34f86f1828ab2462a85fea72a2a28f59aa22979ae4f6369c872c54b70e57cc4c44cc5428f)
(br 153
(gateNext 7 13 0x41489b3cd70ad43bbc6789fac850bbeb63bec31b0a14988dc359e61bac719097793ebb8f533884bbc77b8ede2de26799af5f10953c7c394d54e542668b7a85fa7a8c328d8a21a4520e86b25de414b120b5120b5d3361642d0720e8aa7aa121b0533dda19212d070720b0d27264c7dd6af)
(br 141
(gateNext 7 15 0x2bcb330e8f394f527cb735c51d6651d467a9ca6b9e47787799ee63b477a6a6d454fd0ef3b55e3bd22549fb9359857c1d46c90b957885abee6678ef33d264351d15e67bad462b5ca24cad1671d7c8af7ea8427e0e475de33cefb986733c77bad266ba3433e0aa3a5e434eb7c9057a9aec320a42c85a24ad08757b25df43079414a34f842bbca90f29f5b8eee3)
(gateNext 7 15 0x7ec4c649ff073bc7f9de22b07106ef9d986426866babcf315d62a3a9a8c58292b23f411db29475428683bd0e4959ec99083ca1257682a1212c910972a0b618a90d256618e3569098e86f72a847fb24f3a28a12ccc31de82a3d065847289ea14142cd4261d1441d932110650aa4928a0cf54282aba77a1b155790720aa71078aa1aaf20f2f3cd1a414a720b5112582b0477a0e3bd0533cffa9a568fabe72eb))))))
(br 160
(br 105
(br 152
(gateNext 5 10 0x46c83a027cb5483a02e52034549489ab43ca7480a071d)
(br 143
(gateNext 5 10 0x80b95052033330440cf39ea3b1511579ddc8a96ee315a4f97292a26eb22ab3)
(gateNext 7 16 0x2661fb15a795a59c043564246e663fc6ac1e02202d54d43ec15c73d12938e7a9511583882bfcaf3ce7a40e3ab91339e9019d93d94a6b4909363972a98fd5782554a50962fd474ad859c641446e0eaf7587e9f290d2de6484a2a430749c53e0f1b54cafafc946a9c6a58e31c67e9bd0ba78fd7fc4c83ace7584b5990110575d7d3e3ccf9a78cfc1c59c2d5f2b29292a2a4ace535c83bce7b2f)))
(br 100
(gateNext 7 17 0x20292931999ca83bd47ac7438e03354e4eb04abbc52b95019ea8a8e9019ac247a8f5a2a721c6f59ac0c4267aa4c847191e14b019e8e53d63a13ee3aec5429651c1e3647a16899072953afd0ef9ea4a20f257e8fd40c72a55857a91d3f62b29252314f524f152a67a4552a46d4b2627ad0d390f598ced4689a42ff)
(br 127
(gateNext 6 14 0x11340451636a1cac95c9c66ce47592747e9647d2137cecfd11a38e2aad9d68391540e3f3d11a47ca520f2b9e91b49903b688acf5124ae764e9d69c91593a848fa0e95a4e2ed094494341d5e41dd683)
(gateNext 7 13 0x41c9393346e0e3e6061aaf98fcf499a1681a3a5d55d254cd7cd24639aac50fa2de06b911b0de4a885a558f077ea4280c945758a5452b9e8a92ec52a3c9ac5497cccafd153918e8380b8c3160e27c8f1ca4fcbe7a2e4c522683a8483a0e924f4835792f18347474af92bac3273d81a1683883a7e664855e40e8a13a60c0e4ef5))))
(br 70
(br 130
(br 144
(gateNext 4 9 0x4ed1d28e97bd49520eb95c52739539)
(br 136
(gateNext 6 11 0x4cc3fe7b0108341d332be7ab90af3067a9531452e670d20241ceb8690147d148a8a2c55fe899c71f)
(br 156
(gateNext 6 10 0x35c7e839c1e7a72a844f60e4f5da6090775ae4a4c0c1731b83a26ff0879e8a1bfd5e5757261c04839d6c5)
(br 157
(gateNext 6 12 0x37a971d2a2838a8bfd3e41eb25cdc6565d73d2b2939fa83202aca3ed32027cd844067a3ae1a52d3a7aa1631c8371875c35a65a63b451078da666994b49)
(gateNext 7 13 0x83ccc4adf253867cadd641da64bdc67f92b60d145663646dfe38e024052b35caf95ea7202d31eab1938f94065e2569f404c3b8c57b4e673d1fe5c92b41e7b15286999c61c733629074068a20e579bd472a293204c19e95d51481cbe931d28a07cc0ea2bb2bc99c1c7cb04545fad3206ed9ea1b1f)))))
(br 105
(gateNext 7 14 0x126a53947f8859bd26c71e644cb122675d7cde1d74b8fa9c5161aaf18e55cc749d4e41d5f2f27a4c4afafc84589724e95f3b8d54555e791125d8a5538ee908a53ea7c3fe1a8e8ff8a9da859337e8631626f8990780a8c9e89eb5c6395f397e8c14f8b91fe5cd2ce38a87e9bc933b4ff0de53c7c60a7e1a95115988ed5093d578fd5c9ca2e4af80853d7c83abc60a7e1a87)
(gateNext 7 13 0xa2c3490a3610ea1abe4e47d2b5dbfc779ea45602f322a86a8c51c4c9ca2a90a3a46e1b0715222d4e619014fc0c7fac2eb24e3d4fd3fe523d6623f672202fd8887fbb6422bd0786835c1cc1273311af134863b5f)))
(br 105
(br 143
(gateNext 6 13 0x41d4b1e6a982c5fea120e913ae968293a52cb34c8839fe79a16af31d2a830c6256fd838fd81872d2dd6355e6a704edff4b8a966494ad6087fd2dd65f525416422954b192eb296a121b154aa629f)
(br 151
(gateNext 6 15 0x11353c0c2a56e27272c1c86b5c63d5d4e35d46f906f7c84f4360e8727c4390db4a070b0da2ee7a63a3ae31ca4cd164953eeb11d0d6eb5cd2b83a16afabcb491592a6241e7af3)
(br 87
(gateNext 7 15 0x28446e0aeb22b012428d93d2b5051af153f666274ad454fd9ca3a52ee653e53072024950182c2c4f5d69a94b9dabf0d12983a424066a65e76ff0b179879b393e3cd4e41e665d89f858f9414529aa588eea727c86ccc82c2d2b2b)
(br 79
(gateNext 7 14 0x52480a3a406be90cc43fe621ab3171cf4b3254769c67e95a4c501afa848ad2c53dc6a595f415d72b2e2274952ce56167053b95a4144abe5014c4874544acedc615b4b7f9ae7ea170d101af89cc15d67e9ae38e1725)
(gateNext 7 13 0x6bcd492a373920e6b98f2110389a37294c444dd67ea02798f99898f331e67193d758eb41e1a5658e3266244d672b07cadc8b79966518b72c4539c6f9438811fab749a164853513d83b5c949aa718e3bbd9c809e61acd7b3e2c3f60e808b74867a44e569d9f489a06b320e81cc48dc2cdf4f20e35d219e93d86a2641d0d949279d90d21ceb38d019a93d2c5132a68dd7e62ff)))))
(br 130
(br 65
(gateNext 7 16 0x11f1870b4ec47aec3e5c6c71ea273494ae0e27dc631ebf331c63f5218393d8a91e26707439aea3071404c9274873f66633d46929ea90d2c80c9c38e3e394a7a86f538e6a1831f1828ab967a5464e9cc0c178824cd9e1395e5852b4ce8a27cee43ad651d6f17f0fa7e0e257394364a39895ac5c64d495d14196732538d1eeb2761ea86ac66a14b353149dae49dabd3e424f5a193d4364e213279590740672ff)
(br 80
(br 127
(gateNext 5 8 0x4542c6972b4344f54b3520654e56b9a1a56d159aa7c54e032713d8d8b19592b4053f39)
(br 113
(gateNext 5 8 0x2dc3e58f2f16e63a2a3ae060deeb9ea3d1f2a65c8bb7c95f61efe818a51bc332a67a9f)
(gateNext 7 12 0xbb4e52715e9591d4784acf53e2dccf49c53ce6264e52b2bc8da7d2f92bad4f2be11ef99e87ca3c75a1cca5444ecf476cd47ccce3f032e68d8e567a070b1ca7c98a3e47cb5e261ab3d7592f92a0235e16892962c31b9da6697a2a545152a28ad2d5f9e8654ad5712ba4ac28092b4992f51d2d5fa29250e53ae973d18737bf47ed7ca2b347ea767307)))
(br 127
(gateNext 6 12 0x5dc7c7a93e86a362ed0d3ca03351155d8a5a7e6a80cf42e69f9ad0c80a1a13f019e943435932717290993390bb1bceb2a527296af9e9091e5492126f38d3e869874268a3ae732b)
(br 113
(gateNext 7 10 0x286524b79d6bba7c8d9d68f47cdf870a73793e4062a4bcc7ab90d7585b9bc97d5d1547dcc819d6548f91d64f1772b4f8eb1d76f5393513e539bc5b44a0e46d0341d8e2669a8f995a4a4741c52b26af5f)
(br 117
(gateNext 7 10 0x23c6f2bf071615889f4e9354ccdf0d06f83b1457e7a33e2656460a7c9aa7a729e61a952e28e90da3a726291395993492569aa2a436b29090d15f395652137ae464a365792b13ca74fa3a27ccf11b3eb267325)
(gateNext 7 14 0x24e7922ca5ce4ab8ed9c8a4c6c8dd1539958af1271b5ed579da264ed390b38d9258698a6f1478d9e52f13b8dc5521518b727ca324c63d5c5793e15f3d484f2435924f5474b99c1c28d9e1bd1e1bd0e5cc5b4f8d7266b99bc8f21cc357c2c9c897c8463a37355146ba75ea51c89d24c54a8d7394d52c4c2a74c51ea8e8f54f9ae64e366f9e89ec7d114857303))))))
(br 175
(gateNext 7 14 0x794f4839de6ba4c40d074e883a8c83c8636405c640ce31d74548481a0e7580ca19079092f3638cebbba7c7e9ea98a423f4f59e87d92b0c41dfa52dea9890792931899093f47ea132947c889fb339e92539643531013b5091eb1b9a9034068a3e909ae81bd8b0941d014467a4064b2f1fe3fe625995e779ca1df3584a0e25eef8dc3475875bbcd741d0320e3ad07279acaf978eb40d4640e2640e431d)
(br 142
(gateNext 4 11 0x53deb0327b074ac8dc950115afd43467c4d21)
(br 151
(gateNext 4 6 0x40c8ac0479cacf50e70d10307)
(gateNext 7 18 0x57bbc93daca1cd451a8680e2428cc7ad24c7fcac4e90d839fb331253f4f567a42958b3c9d217f8a78992b4790720e3e4acb643525266874e446d5e99cf49577d4c95a7a15aef9a927b58ffa892683a66316724ad430fd31d64a1cd47fdad3324d3e3bc4ae373d52495b5c19ca4769fb3912a8319f33a9ddc3fcb6f328a27e6a7f8ad94c0c7f9de928e5455254f907496eeeb09d57a064f9d63963ec3))))))))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem nextBlock12 : ClosedState 218 (0x2000000000000000080000000011020000000000000000000000000, 0x88808000e000000000000000000000000000) :=
(br 91
(br 137
(br 99
(gateNext 5 11 0xe307f78a4445cac7ac75011a628606849014c8e3439166f2ec69c8c7a9a69720f33)
(br 75
(gateNext 6 14 0x4b5271da4a4f16997210d612ef052149b4eaa63ca121e2ed3d45cc151660c7f9bc0c3c8d34c8ad2ed16a7a122b666f90ed4e8b369986848f145a030d)
(br 147
(gateNext 4 7 0x4343b606d31dd231fcbf)
(br 93
(gateNext 6 11 0x38c3cbc4cf1e269cc50104521cde69942314e20cd5af92063b5a667c343acc937a3269cac3e6af23)
(gateNext 7 17 0x5443aa563cc14529f2568f14ca0ed328e3b5a7310de57cd3a8b254304f9495d9e987372567a9f234d31568ed4899280d04758ed2066bd75a63e4c941d23434d745c5427b0341c92d46563555a3261a6ba03091e25088b649417588ec0c52be47cc55a7391d72d04f8184b2cc50aa475a04bf3f9033acee1a703439366b882c0d1619b417cc6c829928690334c34e3a569af5f7c9036797f33)))))
(br 113
(gateNext 7 14 0x22af11d72355c53e0a3e69251e1b1b11ba0cb4869a63e50d83abe1dd0d202ef5dc77b1ca79197f3320b5d0d38e869c56ba20b1d1eb155391141515999119b8d3a09058dc0c8e8f1568ad266467a899324c54ce062069920f412073310aa74e89f4353140e372107353a8240dde5f957918eb40e42416726395e1eac30fa6a98b418dcac698f14cd5d506067597e3ae4327)
(br 141
(gateNext 7 16 0x292ef3c477bb486cf4142ed77a0b370f18689ebbe83311637790586aa72b2a6bf1da95b4c416565050d21280b24bf44523779e319192f52560be0226e7f81b0c57caf97e7320286c8dde69ccc76a1299b5c919674f)
(br 145
(br 119
(gateNext 6 7 0x41d014344b9930322a4560696d04808f1459074352e3550dae89d22c4ea6e0631480ac6972858f33)
(br 107
(gateNext 3 3 0x13c86952af)
(br 122
(gateNext 5 9 0x1a7212832724397242a514a970c92e8b92750e5889930e0a4b8a7529213c68303)
(gateNext 7 18 0x16752499b9486c047c94d2035599878c354e435863e683071f2eb2c2b9d74355f2434e583c9421af99988b53986496835b0ad7cd3c93a0222ece266f130d41203678196775aba20aeb92cf47ca034320621b03649010fee5414a75097e435a663cac9e8d331c9b30cb1abe0e6790575cdc3ca023c501819d6928f15d8eb8890752cc48688493a9bb95d719))))
(br 153
(gateNext 7 15 0x1050a5bae4a8a9191de45d2c21afdca1cc9708b769f4d512f6f2be1a525151e30d54897618ad2a645b95a6324d34a43169a86bc422de264a52ef0ef569cabf9084893ef1203191e34134d8e534f124b214a569505f3070a98688ba19079eaa22970d243492428eab477d04b3d7c44d0d9282a0303)
(br 147
(gateNext 7 19 0x33cb99dc4b9a656dd6a5c1c75c9434e0e20f0378d2434e0e72a5aad53c3ade241d0364a83310d341e06b1cf478a0b192070923301155414b19a69950606f520a78a82809494850375d0c3960ebf0bfa990141dd663cecd7)
(br 157
(gateNext 5 9 0x31c59859d2d8356dd61cd5e4658e1cb053c472c667307)
(br 161
(gateNext 6 13 0xeb08b8e931768cf394a3bd51582a124345f2d70509d869e433e1a87297314ad92456823d44570f479b9051cb4b4dd4e1760303)
(br 129
(br 128
(gateNext 1 1 0x5d)
(br 136
(gateNext 5 10 0x14b3c4b910d43ab4555e3371e33d314869df3121acd27b05)
(br 155
(gateNext 5 11 0x14b5752b4144a5daa09f241da61db0d6494777a0b153c4569f227da682a2a759de41d9321)
(gateNext 7 15 0x4243950f2920a7886ac14b12a3557a8f5839d71d2967a8f59e9f282c5478a0e5552e4aece26d7641d5a75c84869ea5da3a948a13c521554869e483a1da7312424cbbc7a8aea97293c61a4360a9c90d3146297505908aea96196430d439293c95db091d52c8721b211e6622ab0d253314162ac920e41d2b90a0b41))))
(gateNext 7 16 0x39a1353192414bf46495b2529166275425f98652e930917e61d1476ce4f1186789256489d3c8ad5fa1213ac3a09532cca526e6e54cc38c8b994c85d648475a9478a84910feb7d1490a9c3d5154153db5a223964a994e4116ad9094b8aa7a4dd3a94a33410774f050b952b75a1b096988b22aa08ed8ea22394b3849861cc699674130c8cc264248652eb4b8732bc69cad8f07))))))))))
(br 95
(br 133
(gateNext 7 15 0x31d630f53b5a631d7657c5551524718cf5d95e619da27df6234d53b4ad69cb44394741d3e5789127c4fc1cbb63894a5c8714723778c73bc779ea7dcb4af548cf3bcc7544af3b84bc3486d2603332ce63c2412ea91dca3b3869cec69dad474f869a7e922449f2ed011db4963c9c51df2869871b0c7325da2e4c94a89f669aa51d270ef3148c77bb55a27cef83892ab5f32109f63963579372b)
(br 141
(gateNext 7 13 0xc94d486ab284a267708b678c1728cf7c8cf1f27f9a90141489a85d63acf9718c357d1c7194638ceea995361861bed3f2709f405c6c716f54c86d5d0e938eb28ee33b9de10eef63c8cbc909778a18ca267aa6247a1b37)
(br 149
(gateNext 5 8 0x1011e24558f0734d232af131a6898eb918d353c245798e71a463be62aba1b21)
(br 137
(gateNext 6 13 0x10d26e415d72d082baea610efbbd9a64059f2722af119e43be49393775c247190d3b986bdccc43b1ca4aa6639f307)
(br 145
(gateNext 7 14 0x2eca31f654c8b3d666326130717249ca37d845a860e28cb920ea13552a41d0d56b945ca1a839077aaa45bc4ce1a772df2d7d8a3c360e6ac845160e75aaef920e3aca393843c9ec622ccf1be66ef109759df371478694b80843c36664ccf24ce3288880ccc49dda729ee0e5db1c3e5d6e3)
(br 113
(gateNext 2 3 0x2b50eef)
(br 153
(br 131
(gateNext 7 17 0x2b2e550464c348095527dca555de3261a4343d88693251253d89f456b2435932708b1176f2bd0513ec792dac52e1a5edde63a82a4c2477a1a43692a097919276a8f0d24ee5aa98f1914786c4477829b96a6c18660d8dc7d9de3eced3bc66b1cf7291167787351b3c3c5924f92284b0ca39ca3c4ef6487b5ad113d55a51d9b21)
(gateNext 6 11 0x9f19ea32c76922b0121b090b980bacbb8699ee4e9688733c9da5e5224e7b13e972decf8c8729ec72ca612394ad19ebb07b39b264219f0d88946fb))
(br 161
(gateNext 6 11 0xeb0ebb7c84a58978ccb475a9709296af51c27df61470d778e53bece1ca60c369221afb1f67328c86b0c82c664213efb7a8778498f27)
(br 157
(gateNext 5 8 0x4fe1c69a9cb198e31d3e67c1c28e0e20e7b72a42b18a7638679cddf27)
(gateNext 7 15 0xa3a1abb95e1a70da2bc443843c34a988827da627d86972bc772a76f8ccb4a2d4452d4e4363259e5288c24438d3539531ecc34bc84434b59eda624b452a737758c12a669ab4a333c9f0ad75c44c347451b264258dde3958f0710e1a76b1a70730469cc54d21ae512e5ccd386cd43d93e69c84ef7d883d4c7dcd454e4aa48b98cc8439bbdd61330167ac727))))))))))
(br 131
(br 117
(br 87
(gateNext 6 12 0xf32a7192a6fb1a7252f7371bc4e9727b1e71d13a5b632314b9929454944e9ecc956a3b2116f598e54254590856c864a2cc814de3a94d24ada8e2cd3e1bcf661a6f2b1a6e3)
(gateNext 7 13 0x1373c492a8471d7d2713a7b28276922355324f4ed849212748cc2478c4d5a5250328f211daa516699242b3c25e61ca818e58994aad20272ae4f6970e57da2a2e4978c967a08a38299240cfb6089751c812326f3256615af1325253048128eb31f682ae482b8e429f1464590327a4e2a5211735b28d094b962c32a62e4c316705166c951d3f2b))
(br 128
(gateNext 6 11 0x49d1d1519ed049ea9cc32aa30caf9e98e88ccc8ec24a9c9427b27729ea7192354c72ae457cf4c399939a4a570515a5995ec9099cf5cacc89eb944fb1ea64253330e9319)
(br 84
(br 153
(gateNext 7 16 0x29ccf27c6aa0a416da86a46c710d78b0cc91058690d918957d912af09f7a9de7984fc35f69d20a51cc986a8482a9a6b89f35e1ab91237a8b4c3652a0a72899219294da2921b690d88ab48892334d5e27d723d592e521a50a0a4fb34606468293eaca2a25cd3b58af649054954a34e2640e233d)
(br 147
(gateNext 6 12 0x7f0ad4ca5ca31237999e72a0a13da6a72428aa0b410f63fbec798f53c64a48d4e3ce821ddf63ccfb9c8a767abc2be1a1e29790a065199ec314a6486b618c6325429f)
(gateNext 7 15 0x61bc418e1a516069c9ca7da83234a49cc4c30e1a4f5e29c9ca6394f77c440bf2330c94b26071d0ad868cf51856c3456cf68b251ea2d70d1a73d445e22c6f134e6e4f54a394af64a8282c54535e23be3a354f5335e611af14f8990d391d3ca6d05255ad111330b33c4da7d5a3d44cab49f17d0530df648cfb23a61a5d416b82eab48d295154759321)))
(br 183
(br 99
(gateNext 7 13 0x125243490ed78d143c5e74b1a685dac6b87b3cda682ccd090f179a84b69da818edb5d0490a173710252ebe88c64a6a4258ea69894d9b94da09553cc7cb9553a2c8c48dda464f134ca6c8cb1999335096d3b68339)
(br 124
(gateNext 6 12 0xa724a90d1481dac2b6434128f0d12569c2448e421f72159af63c4c64941ad5e7ba999e81d2d131f669ce45561a15f794869a4359a48d259e96129a9ec9529a299f33)
(br 89
(gateNext 6 11 0x109246b9903b5c9c48e07631e6819039bc548ad4c48e063ed03939e61f727a4d1479881dee2aa99ae3ce934b119505cb391f6aaa0a6b8fb8ca0640d9321)
(br 164
(gateNext 6 14 0x1935b54c93a53331a74551d090ed89c0d3920664c84858c0d56664ce4289b5c45a06f3172578af7d903b5893abcea40ebe3b521a2b943d85da98f5233333eef622de6326074b)
(br 169
(gateNext 6 11 0x6b94b4ce1a81bc44352e7d93334c631cb235787f819ec819f640d46898fb28e66cf20634caf40de29b266819237292140c81dad0ef51168192740dda7a903af9f6c3)
(br 179
(gateNext 6 9 0x1333ecd31e299d5491c247da674524e91a828290d64c84578b9528a0abcea4362215efba2b9430e4703)
(gateNext 7 14 0x94ccc56f1f3d15522e67471f7094dcb18b1abc6998f1f452469992555451b5f334b10d6184ab0d9221d8f5687f3d915798ad728c32aa98e659f031e279a1629b8f9388b998870baf3a58f13ce063959e40c9715ef11e7194168e3c4f31f6e59c951495922ab331474b6bc8499a064cd03a6933a39039b9339c90d40c69b9486cce8a40ea239467c0c72a076b3ec45831abdca81bce977b)))))))
(br 153
(br 105
(gateNext 5 9 0x3d4d510f532f6a48fa54ef34d1ea4a8a772ab458be4928b972cf45895a395ab0d)
(br 165
(gateNext 6 10 0x15324620ac4aa9e2ad246c1273113025290d889cab914592921919e2396223b62a54d9359246a39ca395723e55e52521242b1232af516aad50b1aaa0a4b8819f5923be336b)
(gateNext 7 15 0x1053ec94a9491986a132449646f12aa909f29189748d3648d466793ead24690987869cab914609df61ecf34b886c0cad21aa391a9c788ad2754e60921619237191548573410c94b9de729873c64240d21919257c9034856da0d647d89721afb5696ba094a25cfb8c8a733e46618f340c4bab5723e44ba1b234655e2bdcad51595884f9f60a2e52e434d53b64639632c7)))
(br 165
(br 163
(gateNext 6 13 0x33c7a8f1325dab59aa4568227df648d2127d15519a67f22276a324f8e5919237ca5c49646a093eb59daaf141909218ca4a4942ce42d53b55ef3)
(br 173
(gateNext 6 11 0x3cc79a6e1f5732108b69c3490c8c1bc7b5799e4fcac958acc35e24ae7234e4e1e75990b1c95bbc78a1a436461ad4af901f918f348eb2cd94a4e521639553cd1d415ab49)
(br 138
(gateNext 6 10 0x54d033cc3ea5656592799fc3cd8e564f58690d78a9c434629f54fab25681b3c63a1a829e3831a650a22829e2d5)
(br 205
(gateNext 4 8 0x49531504a0a627d565392474928b09)
(br 103
(gateNext 4 6 0x1033b5214ac59c9c7888ec0ddb23)
(br 213
(gateNext 6 10 0x12b484729374346ead10d76a4eb10f64fb1c21eaa56b04a69da9b95aa509f3fae47293e485e640cbcc852b2471d446a2d5)
(gateNext 7 13 0x1251214b90351d95511165994628cde0dd0e7d1034f8de2069fa8b54af0fa2069f48eaa8e8909f6729590325cf64752579895dcc76944d5579fc3cc9f9b8a340e1a2b5e225d7248c6b639254752b44490a0695d95ab830b2b9642888ed93872bee1a4352178a463949f20ac70c16395362a048193f3707363cac939ea40ddb0d125a8bc4fa3c4f3242728f395d45aaa7)))))))
(br 156
(gateNext 7 14 0x12128276d647a898a3aed566462f2769f462d65921eaf11da78d65863268225d117d8e5455430312e538a714e4f9f756193036089724490a9ec654d23a88a73ed66578fb565ca48683270ed3e9453d5e2172ed9197b8c94f29542c70fb7a9ca4151d26ee524272c9ca7b1cfa486b23ce2a242f545682d3)
(br 162
(gateNext 7 14 0x1251f2d3445032061cda62bd1a3cc8491a0a88a3a97116ef23a81b1c4bc2462c5431de277c9c44606e51a64f622fb14e29cf34b9032390331dda58d0342525918913943961a949611d9ab277d95548d6331cf338ebe3cc9d1e72b24b47206e512ec08a793ab5a6634eda092125690c0d250f3b1b4e6f59)
(br 132
(gateNext 6 12 0x585494f48c886bee7a21afb9d919918fba48d5a0c9c3eeb2af2c6c727aa883961afb48d413bd1993891d655e26ef363a84818d5589823cd5e3954a1f70d9e8fb4a55ad3)
(br 147
(br 105
(gateNext 4 7 0x42cb190ea728c13d5a7b216b30fbac9e6af)
(gateNext 7 16 0xc30f192ced31061d8d5e3b5465995121af11673d53c8c6194e5999929cf5465475f0f148d5a5c94a5783dc8d03a78c94eed61e27b539032cd868ca5c789da3cd03af9154348695ef14652e4755b42c599cb3d5455991a847aa4a57e328a891d3642325cb4113d869539d9215987d72c146b97b40d2e13f0b598869ccf348d034ed4e4850d66d5e42c9f2832140caaa9d46fb))
(br 144
(gateNext 7 14 0xa73eca3bd51d454d529f230e52529bbcd2353b4c565e248e8e38e6e58cf122a78d659b3eda6af08b8195940df640cd33cc854c881bcc7b538a761a5c2177b0eda63c4c981a8c918f581897125a6bc4851ab0319315b1d04a98d5474c98199a3250b5104e3c682554f39b94f9894153549ba891c0ea2c7)
(gateNext 6 11 0x2471d2da98a4648e3a971f6cf27c2567b111498ea22c72061930334d663b5626195951d725786aabc53b4c950de40d0d699032cce564aa75914181a5c9da16a30a7818a14b9469dcdec715))))))))))))
(br 133
(br 155
(gateNext 7 16 0x8a923285ca2654f4e89760c0c86a2a40d152dae5a09231ea8ca1cf3768f11bed6465114f89f92b1c7c8ed0dad38ab5c779ae56869b5d6281c24232ed1db4344cbddace363879c9476a4ad76988cb1e123e5f72d272a492d648e54e58e3bdae5161b1b13292892a12876987327daeaf30c43a4648cb3578ef8d9f6cf)
(br 103
(gateNext 7 15 0x40c7cc142bec68dcb51912e61a36f1166fb1de21a972bdf627d921ded78c96782967bb886becacbe4e53b85da5de23c6073329e3d62a82a42849864263280d5c4b5057a8c3788c959c9c5ce063bdae9387959881a5d331e293a8c9b1f6bbb38d79593320659bd4d74652510d72c06af23)
(br 87
(gateNext 7 19 0x27cf30eda494266b1cc3121a49215c961568e527daefb1ca1f72725ae531d153a92da88a4b9552f526663d0c5ceae2cd2346d45454eab19423d4919d68e66859bb67661a870d10d93876b1c9f435a6434c7508fb35d923ee0a49d5b455ea91c9443692414fb1e5ae79c047a892b1c96a670d6bbe490899495236393ee31a6455096b9872b)
(br 147
(gateNext 6 12 0x1257aa6289b4c769e72d1e6a121af148ca0b8c7988723da64ba7c69863b4d2e2b8639ed3e25e6613e461ca97618d37985ca1a9731cbb9087b27d66d7)
(br 71
(gateNext 7 13 0x8cb1c50a0a132a19c8c74147996d77731e628632828d73bd76619469720a142c75d9470940c436061769977986f11ea0daf5a09e6265ca788f55c94117272cb64a848c12edaed33ec5cdde7aa025161aa79871b)
(br 63
(gateNext 6 15 0xad3c439a06bb13ea30ef2346c589664363696a1c2cdde7992380a0a69895a864a898d325dea12eb32a459c4d12718e340d363c4573bb1cfb)
(br 77
(gateNext 6 10 0x40cf10f20f3335dcb481c8c2e4c13552ea31634ba1c7797671891608ef548b92eee64fb1c5da1a18e972c65a205928290d4eb5cc385ca1d8f1b)
(br 79
(gateNext 7 12 0x2329740c1e52ef15cc79bec8a9f22ccb169b5c5196735d255c90d1af251e32b464769c47ca85621ea6f548e31ae7b1a6a344676c724211cd71ad8e77869b5d0e3bc6c3b92e64a36789f633676639a6bb)
(br 97
(gateNext 1 1 0x97)
(br 75
(br 129
(gateNext 4 10 0x94bd42aab32b41aa94a1919e2295294ea12ef)
(br 121
(gateNext 4 9 0x1192b49d232b918ea118ea91195dacc96c4d15)
(gateNext 7 16 0x11a20264ccd2350c661cd02ef0fcfb18e77896bbd5a31c77a94992ed821dea48ef968fb90a957231c0cdaea5278f517256cb477b95524cc31c66d73ecee3bcc51de30ae4951dec140863a65663bd926f1722e4b36b9f64645c9af33778b3ae53a3bc77acd42246ef568b931d7687226394b910172a627aa1daf510f5638aabbd5a1f877a95763bcd35c8abbbd423bd527b)))
(gateNext 6 14 0x52b1c1bda635c990d737c14ef6390d59c52a365ca1a1a6a5828ed50b5cf3206ef43852b1cee7dacc7c8f9718b39bc80c14f17a889b4d121bcee2fed38c877918a148c773ec1bd8e2b5e27da1ddea3)))))))))))
(br 113
(gateNext 7 15 0x4ad1d13ed3143371eb1b3cd1125b011e222a86a6e468889f4c60613f039bbbc639de3c4c73d94e285e72721a8d88d798efa094f1917646d0e52a3213f0d8890147b247c9350fa99a951522c53c968748c7c98e3705142254f5274c50deb14dd0e22a8b1a69b91c4cc3)
(br 137
(br 117
(gateNext 5 11 0x97414aa9f64167b032062e52e2e4f3350b94b9374714654972811f69512ef94ac7da1337)
(br 121
(gateNext 5 9 0x45612939234652e4551a25ef6315011ea973948d969e2c7)
(br 99
(gateNext 4 6 0xbb06f7c8978083ebd49d4060687)
(br 103
(gateNext 7 15 0x40410547d1cc93b89d27b054545db250e41427bec7dd7482c554e544fb1f72920a7da7482c252f030bb7687ad55054f607270c3828f57dce47dcb453cb61664790343d1cd713df68ca5a3eebe3b66f1b21a7a8a7206fb35e0a9bbe47d8e50fb81aec3ee06972550e0fb4b8e553c0cf64d88720a35e1a54a5c9b1f6bb46cee40df333)
(gateNext 6 12 0x5bd2748d330a5829273da4698891c9d334561aed133b489745a364552798bc446de32b23646d5784986b317b8a9e23c50948d7655d155184b99be4938bb46dca455f23e66701)))))
(br 141
(br 99
(gateNext 4 8 0x3e48690142542871517a9de50a827ca0303)
(br 155
(gateNext 6 11 0x77bec19ea32cd3b77d8c3ed0d779ae57c8c2b61221d661fd9291dcc146d77db0c86b4cb2a2a60d4266a7b03)
(br 97
(gateNext 4 7 0x21a8c8e58092b1aafb3ba4ecf0508bd46d7)
(br 87
(gateNext 4 9 0x9f21c6bb37352a46f13f5313e45c84f91f6eb)
(gateNext 7 14 0xf107f60d460a67f4d8d60ff2359a1c9190d14f8194f7da67774390d40c7d848bed764d9de8e203230a788e7fa3bec31bbd66cf1574fa963799b438879195306334d8228e6267845dbd4a9f1cd2315b518a35da1df6d71ae39a9e21c33ce6d753c9f0636ba8c0dd0f037d8ef599d627da68f146166fb23eb6d5903142fb4f9033b4eb679a61a6fb6b84fbbe82232ef1f68098a33d5aa134e1327)))))
(br 149
(gateNext 6 11 0x2027714e28f73868c9808c3afc0c7584fa2c75a4677a388ac0d111ce6eef35c8090979abc84b4c464728e6a160de62ee06485ea3b61a3ce023d60ac7)
(br 140
(br 128
(gateNext 6 11 0x16124f9912730df6e5142b093d2b52d5c85cbbd3b351de19aef5d8cf569863ed663beae53d4c6a9e63bd27a99273bd3b4909d798d52e5496646abbd5350a0ac7)
(br 136
(gateNext 4 6 0x1aefb0977dbbc998eb779ae69cd4c7)
(br 99
(gateNext 4 8 0x14a4e8a5629da294ed9dbcc43c3505)
(br 132
(gateNext 5 9 0xd52c2d729286a5a1cb6948dae52d9e6abeceb0fb96a6eef)
(gateNext 7 16 0xef3ac50dae3bc579de7367ccc3be666996675ce46194633dd628eef99ade3bd764355e5dcef3ac67aba61db66a5dd0d6989759cb42634b4cdaeadc8428299bed157799e4eceb3364221d735986abbe4a43586435a628c90b4c5daccc357c9c938cf35df649c999d6fb778cf59c8ccd97b52dae67839b3e666aa9c2cd02173216b9de3bd49484f14d65a4cdaaf3)))))
(br 136
(br 99
(gateNext 3 3 0x1d4f124625d0eef)
(br 128
(gateNext 6 11 0xaf1de86a669712d7da34779f6579e449d457795ec929c4b5f626e9f531cad725a828ef2b59240eab35)
(gateNext 7 15 0x1f6192275f76186936a78a7c0c25df686cd5721668190360a72fb10332bb4e556841606fb9e96106586ab481ae47dcf456a9d2791b3c9eade426423166ad70996486ad15352ee4bd2c96badf63c4fb1e34f12e78a1c40d2f4b0fb56b26863c67a5dc78bed159290349e1250d0d21aa312786d84586073d1d72527a9b91bbc28c7da47034eccf779ae69cdc1930d81893b247dd1537779ae3be728a9a731)))
(br 128
(gateNext 7 15 0x988adbed317799e828adacd5f27454778ef454ad86a0a0f727579d63ad0308d77cf4af2b572266ef267053ad3b2322a07b93bee1a24f0d4e8afb7925a285a5618ac8d0d5ccb491bcc4cdde3bd3a579d60baef648ef96a0b1d0d75089ec3459cd4d59387dc9c79c5481648b352535968c9a09494d5033ae470911d455e6424e543452cb51d10e448a535553a7936a191a0ac7)
(br 132
(br 145
(gateNext 4 8 0x394b78b0ccdaefb40c4cdf6cf2e656bb4eb)
(br 147
(gateNext 7 15 0x3ed3b12d77d84778b0c35f63bcfb96a0ac510db0aa66a98e82c942cdde434ef628ef31d5356d0592a844355e435a63ee5b4910d62a92929aa434ef96a06ad072c36b22bed652a6a0f662beced1e75f6484a5cafb69859b165a5860a3ce4a81cf43247298ad77d9da81b0ccf)
(gateNext 6 13 0x142f31a648486a4a94929a9d2c9accc56aedf676b5ca489740c4bccdf63cd039b9033cd62456821f70d494a6c7592ef10e81a2aeb10d16b92ab535295f6cf)))
(br 142
(gateNext 7 19 0x29a3d50d6798ea8c0cf9454f32666393351c7a92ecf31e068aa86266ef35caf9e83be930d455425dc8ca49ea78a9e4cc22d2e37c0c9f7795e8ab2479b4d2d07b7a9211e264bd4f967c1464bad254dc3bcc72ab2312377b24d381a2b31)
(br 145
(br 99
(gateNext 5 12 0x24e0cec24d9ca3b49b819a70d2c3151df4310d81cdc77a1b2517705)
(gateNext 7 13 0x2e66a3ad9e6b9f259cb316793ccc630debb26667cb48b86becf324e99959a28ad3d642484fb9a92260e728a90d9e82eede9e9870d98860c3486ab5153c49153c0c10f4712e51d47272b625ddb4b4961a1474b26e5c943038a876c9c2e4d61fc9759c0ec6758b92b421e1a40e42a3998b309799c35f22b5332a499cb4869af1510d56c8486ae536ef))
(br 99
(gateNext 5 10 0x86c0c7a8a727c911d50d81b4c3964a86cb490a1b3721b05)
(br 134
(br 87
(gateNext 6 13 0x24f61193294854b2c46f133b0962a5986379f23b0f652ca58ecb1939f267d6490a4ea915b93cb41eeb69995992cd443986a594743)
(gateNext 7 18 0x3c592394970f7490cf4ebc46797652566c91e33177898bedae55464986fb1f731608f11f6ad4c4534f54282c9caa9e2988cf24e176cf99d846ba4ead7d9372512e678819ee4e19f4763ca3998872bacf1de3ed83271f6778fb56ccd1530d93290fb779271de7da7ce5455ea2346bbc493a0649eaa98b255a4dc843b4fb81cdc928ad0f7272a661b5ccf4cc6bcd5f72d1275690ebd8ad9989f4d65a2b67ad3))
(gateNext 5 9 0x15b49d372edae53d9efb19a6a9ea2e43c9e2f52b59f031a64a43e932ef819e282a4f15)))))))))))))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem nextBlock13 : ClosedState 218 (0x2000000000000000800000000011020000000000000000000000000, 0x8088808000e000000000000000000000000000) :=
(br 95
(br 133
(gateNext 7 16 0x2468e8eb1c5694628caf10ead10e57d1cc91274377ccc31dde49d463bcc1bd90d31e8a54ea30709777a4e639c69f15186863bbe5aa90c131caaabe668e9073064e1df3396a13491224f92551ef6f918e3be3a09aef568f2435920f29fa391f1b0f9488fd0c76abe4eda384b8e9521db0d38cf5102a94f89f56b4c3f476a7da691a0a34e0e27c41c1e66679de355f32b)
(br 145
(gateNext 7 18 0x12720e283074454f93bbce31f2454acc9c82d161a989dea0957769058c884c353d335513b5194164a4150990bac4b95721b0958521759c6304b195f07779fb332de2df070de43ccd4f445df1b1533ad0ed308758dde334911faa9839a6c712175aa663c4c41936a6a4255c53a868a30c82a1aeb2acef578ab639a72b)
(br 137
(gateNext 5 11 0x296f9186a939476a128da86204f95bbac7ca8e75b8c95b4cc70f94994b46e0e769a73b146ab)
(br 141
(gateNext 6 13 0x51934679de41d8638c7cb0e8299d7c1f5fa609861e4fd83d1c86aac41e8ed3077398dc28d3e1cc84cf486d95de605c669cec5b90ecb9473c86eeb1868f)
(br 126
(gateNext 4 7 0x4cc1cd6f2b2d71d09393d7c86b3cc7)
(br 136
(gateNext 5 8 0x7d1e4d534ca5ab42b61a1fcc795bb449e7633e8651bbce3)
(br 149
(gateNext 6 13 0x76bc4a2a931d0fb214cc90ca4838ad0b7779f6aa494ed2b5430912983929424f93e8ed2c973150c73acaf83c14a5c645b8f151c3f9da7cadc2bce6c3126cf27e0f0d20b6716e8f)
(gateNext 7 15 0x252cf1db3509f9dc248ea76142e521b354ee0aeb16f18f8e9daeb2973b5b8a352d2654d861ccef179a9a8d9e49d636394b24b27454a74253e2bc7293f0512a778ef909523bd9a61ca4c7998f1276eb514a5b4d2728f330ef9998f2998c1ce3))))))))
(br 103
(br 133
(gateNext 7 14 0x835ec91a6cb320a7321291a32619394564aa32467c8f54551109b4195a4f986a3b392524a7eb9450be511ac8af4354945519828f53e4a38983bc16573321a89a0a59ce59988f958ab9290d6192584c9c72a1a56509778ef435e21cb5920482ce5f31b)
(br 149
(gateNext 6 13 0x2b5265b9430744c49aacb330c899f2779871b48cc1ad65aeae93af63d5068d9053d586848f9999053c696af20a789de3be1241586539059295e4144ac95133be461430548632eb)
(br 137
(gateNext 6 10 0x14b1da51bf456be47c89ad1e36fb2127c9518d91b396fe4251b3b8fba18fb9cbac7ca1a415d63e5473320a3e51b51a6707)
(br 145
(gateNext 7 14 0x64bc4ed1eae52c7492a6a9484768b18dbbc24566484b357bec1bd6628dde4b9f68aaa73d222445df670ee4ba362c5de3ed53331fa729db570ca5ceae5395a2a4ad7dac2778ef8a95798877484ef8c886d65054d64a2467aeb)
(br 157
(gateNext 6 13 0x2bca31fb0d237491629ea92f1153789097ca842b592508e623c792127350e36ef1e2eb1de868ed84a427ac64434fe2990d42636ab24ed7121445de9724a4362225caf8490959a0efb)
(br 125
(gateNext 7 13 0xa2c3486d24a3cf456952a59055c9615896360e7b350b320a7f3be3612af957963236af5766a2b4954f4ed75c94c1861acce61671b578af9991b75cb430c738d9d653cc477a5c8889abf53957a96758af3ae132915546ceb4e486b2483cce0a1db4b8891153886abe522bced3d66a50d0d4252f21)
(gateNext 7 18 0x82c34929da3f63a3b51a1f2b350939212afc75de415d61e27cc1d860a38490950a5a4259278bbcfd9aa225ec166f992986435db07a3c6c8d97b54c4360aaf1537ca8c76cc451a52a1839290b18dc74ed51ddf3312782bd4828778d9111471b779fb4320aa99053ae6629707c18eb90953a19eb1911128e36a19f2d721230dd67ea2297)))))))
(br 119
(br 125
(gateNext 7 15 0x21a8daac50c37cf54d6661b2315b91aa6aea5296a9646e4e48e4335156499633ac9f12f4b84cec49d2e49d666089755962f314681a6747212a988dd86465168e51c91a584bd2e76499e7110ad929ca76a1b0b)
(br 145
(br 153
(gateNext 7 11 0x484909e66498a4f061438674b8589bd362c55e912ce85ab6436c641d0bb79e7af0678198e2c6c71427c91a875189d58d2e1855f831ea8192172a7aa68f98da3b4121a1468716f43d842bd0f39468b178857a1d4221739264a94bc5457a42396068e8978a94d4961ab7)
(br 117
(gateNext 3 4 0x4342de2b4122b25)
(gateNext 7 17 0x49d5d2bb152364f4b0c56c6435154e4f9aea6430539a38fe728e54c8faa6921475458395d4e6167c9633e52142c8ace48ed1637411224862a27b214d443c569e1eb0341c81cc68216d6e41c51b1d2e40d1b2073d27b11434a1a9a9cc54fb6f23683a2286abc8a90b4453950c8aac6ce4c50d4464221a492373b24e7d2baa0d9e7a46d0366bb42ae2a4f63646d8e72947b390dac96f42e7325)))
(br 149
(gateNext 7 14 0x1293e535234f11e31146c3b542b12823264a8a9098ea3646e233d1038a863a86668da5b83213192764450346d563acf340d9296a3321125a39159a8f3908f39487954e234b21642caf508ed8c91e24e9f9d9e65496ecd)
(br 153
(gateNext 7 17 0x42484ca485bb4729393960eb19e693c9494bc5210cd85c6466a52ac9e29090742d3d8cd044f9265bc748cd7c8aa524550376a3a42de24350b8cd1c81a421ea979395e4fa3a59e16c928e26cad668c1ac8a3929928ccb48e8ac934ac9e4a5326171b)
(br 160
(gateNext 7 14 0x10742c83c955949d394d459e17294743cd823c60e9d9f32124a7ca068aaef1b11b858a3b3607192aa5652172a6a2263a2ad468a8ed588ed396923cd1d668ed454e523e33090c59d90790a3a929033ce328a88cc1dd62ace58d9f33d)
(br 132
(gateNext 7 13 0x4855915394c0c535e6475c7191538192779a3a57b244fcb4939158e9f254e5240d46a11564754d7996f81d0c8ebac295571b1e62ac66c764e4f6363ac8da4ea124eab588972dead95b4f523270b3b7c6d3f3b206496b24659a40d1b2b345439554744bb954631d03b38ab14757969930b)
(br 136
(gateNext 6 11 0x8691546d2a2370da5aacb2c6460c8476879c9d2a434f253d464356b90a645e5e652e0e85c9449696819da7d15e81a373d)
(gateNext 7 15 0x19b1511b85bc48ea16c94b49d935909278e9f296a1651d1d3e62a42e369918e2fb0b8da7aa5a4293893ced294d51d7888dced0b4f5354759279851aad2796898c6ca2d6485ce446e1b2d2168dabc5bbac8ac9cf350824e76b32852919b0b484f58cc948c9698da6a66a7a46e3a92887157039496714781a84af4652746e2a49d1ba290b466722cc94a6a4d5930390840b365aed))))))))
(br 131
(br 79
(br 140
(gateNext 5 7 0x2bcafb1d4910b86a76f148461c0c5267aa5a42f3)
(br 80
(gateNext 6 10 0x13920a7e99a4ee7b1b2364ad5e63a064bc348d98e72a071511b9d9e7090ce3f899cf5f23e54b728e53ccf96391b0daaf20ac752e1b250a7a4a96848a772863c15f2335e619caf7692f1d)
(br 125
(gateNext 5 10 0x3fc347e9476189f1b2372552c85a968dabc86a5d1114ba99e721)
(br 75
(gateNext 5 11 0x11118f0b57d3b40d4127b093cc789f279c847ec747290b86a0715)
(br 129
(gateNext 3 4 0xf327b111e6630fec9)
(gateNext 7 15 0x67c3364e8ab1c9ca2a2ccff1b21a20e4a8aabc86a1c86a4a8aa8c8d9337ca9249e1a8acf4a7d2c7ca6652ea68dc848da4255d2b6184f4844a90d4acde54506f13d64a31d4e2c72754d393034945521476820f13cd4c556cb0b2da2a55f47999ca272b92aaa98c7c595e59c9492a9c95a2b3d7e863aab2b394b35246395f0d76c147a93a0f2af52e561471da4843abca34251552e1a44642c9))))))
(br 97
(gateNext 6 12 0x6725c1db474bc0c81a8d1b091c0d2e8d96f4f10e4f5533ad223acb3419554a68e3ae3a244cd4e51d7c8aac8d1d42484dac75c6459ca6922c4c94e464c76421d79f2dcaabd656af)
(br 133
(gateNext 6 9 0x1270dec70ae37d3c94a4a23305728ed4ce1a10cb338c28a8cee4351d46458ca692af127598415f26f164a9ac4599630d57a1c4ceff2b)
(br 157
(gateNext 6 15 0x12711d4994278a4653b1d1b23642472c6d8e6f23644d1ba4aa74f18e31d4b46ceb5babc578829bcaf52d8ea9be47598ea99c77b17b5b8de2dd5f2b10524e8352d6e63)
(br 87
(gateNext 7 12 0xc71369ee3c6a98f0d19a9cd2463dc42cdf246d3386aa43b96651b944f5f218deb214ac12afd2b459b35f25153d908b31bc90a75ca54cb386a1c698a9c36664750da4a36718a99cb254751b7c8eb38d331a6f99086b18c829e2c79196b63e56b7)
(br 55
(gateNext 7 19 0x48c798a788ce34d866232f33990651c0cb795f81b0e27a96a792511975d7d4f799f63cd265bd038996fab897918a751a36b31d6246a1246a73eca381926630a779a0a0915b9327f509514694f3cc5b94d2e1434f418b75bce610d4f518a1498f31bb1c75a0625e8e57ed612cc99496b31dec399395398f2b)
(br 49
(gateNext 5 10 0x48c21e46a724ec724631de6b31d621ced81d1cb5dec93b0e573eca3)
(gateNext 7 19 0x2bec726d2b0c75392c57090b4c909f5093b53a195224c89d668990e7093b52e34c97266261ca6b3c84eace0a166b1167050d71350891b1d4b152f34ad03419233951352c72c842658ef929adc2c2b3a7ade2cd4e40ce57981d8e690acc39b945994d6e246b3869530b391c0d4b1e731494a346df254ef6871211e6a9adcc1639131d72128f0d46cfb5992a3ed523cd4718f6f28d1b7c88dade5693))))))))
(br 125
(br 107
(gateNext 7 15 0x434d340c9da4a79c8484a1b2d2431110ebbc6c4f9f289858a7e5a3cd0b21679a5e4e2429f3cd53a592744d1198a461872324731818909f44faa434d3f2d4489f8d9fcbd8a727e063189f8d9bcbd9a6a99534b95351e061a66195686d1e368f10b9390b4364a4365a4d6228d95b2ae4259e46af)
(gateNext 6 12 0x30c58c2c39586506c2a49a6a1c249ac94b39661dcb37ea72b0a8654c8c559354353e91cecb7ab71b2b691a7321))
(br 117
(gateNext 5 8 0x2570520b6f324e33cc8e861b94a982a06929e68f)
(br 141
(gateNext 7 11 0x27c3f86f7194153c495fae3a3b1c7a83cb0d41a3a26d716e3d606bf95f37c8c20a7e91949b1dc73b2067e903439033960a40d6234c49a6cb9c9c64dda84dfd8f0b1427aa4e618fd18f49272f933616af05b9413c5ae55c0e8e5fc466062ada6d785a7653ebe35d5e8f)
(br 87
(gateNext 5 8 0x424991eae321b271da7ea1ad72124c883157236bc14609053e5ae938f53e54ab118ecd)
(br 133
(gateNext 7 15 0x434e301b69a328287d3b50920b19b7a3c34e4e888e38e89b958de8486f8ca7c4d90f3313662c4fd9d332cef3334e3416df252228aa5291a561a76f9292b84a6618e7c9932524f0d5fd111ea7eca523ac86f34e261fcc734c1fda686a067a8d38ca7d621428f12e172c747b4cacc0d330b169a068ca7d0e27d6f2cc639ca435ea398f5b7c9c1be327ca467ec0e0ad7)
(br 145
(gateNext 6 11 0x14f2061f8a7c0d0e31b5c3d6de35de653e26b710d3d606c30b163c945bb8c7aa8c0fe8129af129a8ca1aabd7e06226f3227194cc66c94a7b8d8e6f)
(br 113
(gateNext 4 7 0x40c4853e24cf3126799fe2644e5644e4ec7)
(br 149
(gateNext 6 12 0x7f296938c12cca58489f8c9f20b74f24e63a7cb2aa35f18f3388bcc2827f425570fec749d33186f9af905425111871518e79c653e4548ca2251e42d744e9f03)
(br 153
(gateNext 5 9 0x90c44436229090d35d823d69a7ca2b0308cbcd2924279a2a89b1e066f)
(gateNext 7 12 0x63c248cc4492a1335223213d4aba4e18cc71269d9fc4fb795324e1d9fc6faf896a4e47acf6f0f91f2a14648ebc4c163d3c9390d5f79c4c436be435861fc3fa26a9adc425aec39495f0b77abe41f2f54fb044fc5455deb4f908f9798f31476b8a3c8541c7a7ca0af36f086bc5aec313990a234f988f308f6bb0c4f98e20a9f5ba9c5b9e649d865bd4f4116e79bc63303))))))))))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem nextBlock14 : ClosedState 218 (0x2000000000000000000000800011020000000000000000000000000, 0x88088808000e000000000000000000000000000) :=
(br 149
(br 95
(br 133
(gateNext 5 10 0x16349c31d267795e80ccc4cd8eed48c486c6938ed99d04c3)
(br 145
(gateNext 4 7 0x34d4130c63c25213bced)
(br 152
(gateNext 5 11 0x2831d28aed5acc733d27297331e257dd6639a62a56f291558ac453b)
(br 157
(gateNext 5 11 0x72d7ce61ca935b93e33c9c49cf12851549b1ccf44caf)
(br 160
(gateNext 5 11 0x1aa39542b3adcc31fa2dd43050b750ca4a3986f91aa142fd829f29f18693a8e99d547598eed)
(gateNext 7 14 0x7ed5cabc6c4f4fecf2422c4a98da4e1bd4757b0c93a8e67d9c82aa67ca528d9210a950c6c72c9e920c6eba3adc8d91b678f61270561b0e8494733ed63bcf9415475b90551dda554b733e534529619f3d404a3a4d0d28f21117870e6b782854b0ca5adccf888c1d565333105618789870515c99c455f4748128e837583cb0e3617d2620d8e9f))))))
(br 119
(gateNext 5 12 0x15346c90ca488a2a3ac99ab449b1eaa4a5429898a5c96b5789f42e82f114781a4323)
(br 145
(gateNext 6 10 0x1ea8b67b0c2dcfec728ac79637e9ca4e4b1aa75761abc4d98f57b4c59ec741142afc24494de58d8e6197f578f167a06a7)
(br 160
(gateNext 7 12 0x34d291d6f146c5bb1c8d94b3cec223ab75c892bcde231e5252ea6107279d8d31bc69add4e7f18e3ac7f938c746c8d9c883998a120d5218e75c85030df1b78881a55216489cc6c1e636f119849c143b60b5340c49d1cf3a5a7c698ce4ccb316ed33255220cd3939052de7229d0b51d1b7885d32696af)
(br 87
(gateNext 7 14 0x12542c8599e4355533cc59994e29c4ccdf0b61c14849553262a4164e4f581509e459a1a638f519f79b4cc90f2ebaac84355e622b471eaa53f60ab1186cd19e51ccfb99a6c38a927441a2441a0a9ea84a3c9587618d351ca3b0d3261cd353bc431c6a9e229cc7474747b27de614e99c1478c451d4259f4b)
(br 105
(gateNext 5 6 0x424a3c941f9e2a71e739073a5d4c3cd4e4151d92a122de526f)
(br 100
(gateNext 6 12 0x3ac54cfe9d0a5bb4ff0d1bc758929fca7af8ed67ac6f109f330ed67ca41be0a1fe3a57e531b06f3f8dc20a7f5b94e73)
(gateNext 7 14 0x125186639bc2735f39636cf24e8d851ebf1b1fac728eeb92863a37390f59cd153d525da9f0833f88330cb34fa644989354dda166ed67d2c204c72753e67a9c638c352d9e8d8e7330de15c4f28e6f75947819874588340c4708eebbf86649d1b10699495336792944459c9ca4a8f1b1daebaf92535c8193693b3e960f28311c5464b5f63837a96eb33d3315f75e3c7331c52c3e7f5fd4ef1))))))))
(br 157
(br 124
(gateNext 7 17 0x3ec829e2af31c525e2a30af525e345404e542463a8abf2971d045cf66663612aba3a1ed1d7e8c70a937abcef2fe8b231fa2fca3bc478a0aa142e4a99a1251d3391c6c5f8fd918b1c963646ebf41236928fd788cd919f648d335396d3f54da0ce4678ad8dad6898c73bd1b919f646e3a5fcc44cdfa2bde27d8fb0df33b1957af8f1678f18d925bd866c257f29)
(br 119
(br 160
(gateNext 6 10 0x4754b23aa923b5f1234b96954ccc8ea33451628ca965f9194fc9c8c9633924ea29c69491d62c242c73d92a16526469cae2f1)
(br 132
(gateNext 6 12 0xb713e8eabe8d98ea2afc64852a5ccd8cabf3d153436325fa8a54e374b1252fd3e46526afa54499d652d423b57eb117f29)
(br 156
(gateNext 5 8 0x4648c92aed2ea2a6cd788cd50c954f12578ca4999dac9)
(br 147
(gateNext 5 12 0x419667194b9e8f7254ccaf17f23126ed232970af1fe4aad8af25e669f)
(gateNext 7 17 0x1193c4ed1dac92473d2aebf0bdd5457dac9ed6ce58ca9a2c30d4c6aea3981b39553c6524f50d27acd21b294b90d175b39ca7b0cdb392a67b54798cf4895eb115f4791878c945fc64cd29b1b28eb1c8f5f3310d8c9253d6ce21b19a38a3c94cf789578d9254f51ba792388d2c2fcd539632355e24a68eb391910da3bc55f46c5fa864a76886cce4745)))))
(br 103
(gateNext 7 15 0xa9a36495fa7ab952912b0d1464a90d9ec9c86aa501155a2a3624e4cd2776d561abf146728bf28516475672314e928af2ccbf26693c34a5d2445a35db191168da4e1168dccd2323676cc4af0fd8d95f2586bc44ce1afb)
(br 95
(br 133
(gateNext 4 6 0x2aaf544c99897b3a4e1f6a34fa8f0d)
(gateNext 7 16 0x937297463a454744c63a1220c72a1aa34f96f2522a638c79288ba38e51caabc64a9a1b2524b490aeeb4f91922ae55ba27331da455aa28cb5ccc99d5d51868f563cc47d8f56396f291262de668487a9e5137298f1b2a61eb0d21ac72d767524a9ca6be0f70d0c749a457b29c49d4d3e4cc5092e4f9d699b956f2721a8e8c7888c993a364cd4546c999070d5ba26a92668d9333da4e5b87b2dd277298f23))
(br 134
(gateNext 7 17 0xf6858775907b7daa4d5266eb0fb92849becaca0cb79387dc962229d1a4cd051f675c9d4249662102fb4b9598aa3a20cc7bed092676b29e323c4fba5a7c02c59a7c7dd6ce393a460b34fc9d4e98a5227ca77e8f12cb271e3575164a27d238490548e375f2161d905549332bc57c249ebf4b9c6d4b4f92323a5b89e9fd3f2713e7ed5c5bc6ebec9)
(br 175
(gateNext 6 11 0x14b3aca30ff1b20a42479a3aeb20a7f938fd9889f49e4a41482add138db943b551a992546e92495c62cb2578852d96324655394ab6c724e8d8b71bdcb23)
(gateNext 7 16 0x75abd4f1e347093a7c6d45247090f13ed3f27153aaa7a3789f2be2a89953354c7b263a2974f15efb29ec99284ab546ad3e624f5051094be3c4aa0aaf52e4e464f31059392e4163a476969fa28414de9f8d85bb5646e520a7886f46482c9c21a0f1ea58f341492bc54b5795323a8dd241bde71915199bc69e53ced11ba7d2646c711b23a8da4f057288dd2457bc4f36391b10572abe46246af445f6a9)))))))
(br 137
(br 95
(gateNext 6 11 0xa5be5230d33ea3675c843ea46a949c7291b7c91b5498e76cc43c51b7c8d5476423f5534128e7a98e31d41549d676ca442e4333)
(br 103
(gateNext 5 11 0x11b4f472cc52127b19243231fd0529691a3650ce533236f9)
(br 75
(gateNext 6 11 0x13d4e485923414ff271233fcc51529f191539cc743fa3a0dec578a2a5bdeb211661a7217aa3a7694f8a8b78194fa9ca442df333)
(gateNext 7 16 0xb755c84c8c59a8d1b1ca638d345869a9cc754859a9c91a3ac737a074f0f652d2349d2126463a3693d3d6e85927799263ccaf9a6b7438a331c5893ab73c8d3121698fd63c8c918def35386f48c2de9ec75fce51668122c85a469514f63aa463a7231e3647652f91f2799caa740d4214663c8d0b24d1a7f))))
(br 156
(br 148
(gateNext 6 12 0xadaaa3d666af1eb4f2475f146b39674cd5a90a3a3159a3c4d39ebe503206187237aa3a8a89ea55da92942cf11646dda48ced456666bd724ccc99288d3c4c9a08f150bbc99a4648cd392891c9542c7)
(br 126
(gateNext 6 12 0x3c5f3332cc54d5e3ed2e282af15ea71c7337cc8c82a4648e7aa4c9c3e64731282a991a539239393ea7b1c7d89d324b967c0cc1a0a66a9664c7515)
(br 103
(gateNext 6 12 0xed1f63b6da8ad1d4f297531f29112281872bb6ae4851d539872315791c2c3ee43550e58290339646789de3be1629622415f33320a20e4648ebe4ccf61e367488e550890c8d4f27)
(br 82
(gateNext 7 11 0x11951c7dc844fd0482adc5053e4851a3950376c6c267538292179c9c52dca4164252d8e4650593c44588e51dac72c4629eb2157c8c28f05237537294746d27a48a7bee423eced91c2c569339e93e4ce0a48d054688dc159af9)
(br 167
(gateNext 5 9 0x1e69d2172140cef31c66b8c82a2a3c64254d927d9058cccd4b)
(br 147
(gateNext 7 13 0x18eed24263d04a71da53a5cfb1f6242a749541aad7c759463f8e5a0905638833eca9d7cf14695f274a0c6d6142d9240cb931d1b508f142c79a160b4ba7c3b58e4152320b594f5ca134631e2271e691a1c63e169f1e6b790abca9a46798dcaa9e644519769e29292127e82ef)
(br 133
(gateNext 6 11 0x41547266c93c4fb166d318f23097a38ef99933a9a363bd922b5a67d91b48c41bb4fb4cc90db4a3aa76126e0457aae3ee42334b7c8463d64509bcb69db4524690aa47798e2753eb10f177ab66755)
(br 153
(gateNext 6 11 0xa99873ef1ea59348c8a9c8eaa48d5363925335f221c7299af32a69f13ab72a6c329b4790abc4045bcc492a447aa8a4954278ebe462e36f8c8aac8e822324da391948592ef)
(gateNext 7 12 0x32ef923a788af6196fa096f7dc845bcb92dca9d1d5e504de102afa2b9472a4a668e576b1c3fc0c5c98e0c6f19297d4747ad34eda0bbc21dde3bc3e6deb71de4fd06a624ab71f69f63d97a3876bbc7da4669d4d47ad9412dc9f1f24668276e0471e5d5e1bd86494d323ac93ec37e5ebf1b)))))))))
(br 148
(br 158
(gateNext 7 14 0xa7d8d0d30c81b14cd0fb90949769fa77d14b18871f6af34ca321a81a9e4658caf5b9214358659cef5f8ed4259f272461dacf8189577a3a12ab3649a6504fb476423bd7f1b0f5b1903a29de29cc333c53abe4e35d033bd1d242c9284bf206fb8daa4c58916268af9)
(br 95
(gateNext 7 16 0x3f4b1ab4c92a331147473ac5bd5522a9133421e46ad99a3a8b1452bc5195f7f11657d1c4ab066633eae849d6ef09348b1c56c6c12ac92ea75998f53b5de638a166a3a811477e9ea668a0c6d5a8ebe4a3846986f521aad44445beccd29afd998ef8a9d634cc7938ad58d473ee36a91ea3d55a8aa3a8d9f6648ad1f7495361a1eb2346e8f21)
(br 102
(gateNext 6 11 0x12f3328f1b24a779f25566256a4251e1a53d2528a92acc3ebb4f9436923bd552bf631fced2aa86abd094bc8c42dde8694f3bc75adc41dbe9319)
(br 144
(gateNext 6 13 0x2aaad1f615afb91ada8d869d54bec8e6648c9196e61df56da0bd4c92831d283151ea2b5f6648eb69c34a49557aa1a64a2a8ead747)
(br 163
(gateNext 6 11 0x565f6a09de76c0c7eabca4b4c33e07671039187c92f2332519578b1a7ab224a86a9b2377ccca4abe33df2524f92935953d671b)
(br 141
(gateNext 5 10 0x1db0331c81d05333bcf9143451623c50326359598ef549237cab51d)
(gateNext 7 12 0xfd1de868ed30ecf271e62aaa31df5991a3b450eb8694d59c4195551c0d9ea7923324aaab47aa050d7790d3bc869de7dac44359ea35490d1fa86ac4a6a8cb3a46ad7cccc7d8c72327cabc2bdf6cf12eef9990d1e2cf3bc5d6673151458a1a9d15999933a2a06ad24aaa899bd6624968aa313351bb647491fa55e06a49de59cb3b1d152aab3992ef9990352491bbe4f41)))))))
(br 152
(br 82
(gateNext 7 15 0xc725d0b12eb715b211f285b4c5cbec3552e28d8e7194e1f3233cd0346da67da2a2427ca3671c8ebe6f0a34691b7da22cf20240c7cccd21173454b94292bbc8d916a3a7c3be36c913d91891bcdaa6698a8a91b76933484fb858e53b59f19)
(br 126
(br 142
(gateNext 5 7 0x33c52e9ed32a67cafca5a5c91a8e7ca064fa8440e46cd)
(gateNext 7 13 0xe52a66aafc21dca971ca3569eb70b186a9c5baae40d2e4354e2c53aa919e86acc46962c71f69195363927598d3a7c2c1470d40ccda5cc3116b719586a9c86b06b3aa6a991a174713aa788daddca1bcbf6385bdbca763d662defe49545454f127491acddaa48c785d044955a2831b5f93331d1a29ead2fcc329c834b9a65054b29c5bccc85a672517e4fc6d42f9))
(br 133
(gateNext 6 11 0xa6c9c64a8e791868687934d322670d7d9e7212ab4912599be45c9233c546ef1555f84fafe4e4ce4617f33a493327e8227cdec713e5f9e22cd931b)
(br 136
(gateNext 5 10 0x52ca7119324f652d4f2721a728c9b5ccc3fbed1534c91a963b4e5999f6bf)
(br 142
(gateNext 3 4 0x206a8d54919a71b)
(br 124
(gateNext 6 13 0x63d3c819e4633bcf54950d2a611ad5919f631da61e34f33cf3330e53cc6c8da469ed0472afc27e436b)
(br 160
(gateNext 6 10 0x12718e39481d54ada78f5778f55f9ab231e691860c56664e88a9e636ed206af8ed455de5f88abb58f19)
(gateNext 7 17 0x1df331e32551d011ea54cb11eabf9990d5399a3d4e5354c7334e318e525216a9623aa8b33aa9453183ca5c93afc99a9df61eb55618ef21b3392c8c7892724a7955458b1e46554f326747a2bb4768e53bc7288b3b5de71d546321a6ab3c31eaabf9194b484595db33a3c64434f1769a7151f633cd31864f1cabf1a6b727b832c4f31b))))))))
(br 160
(br 133
(gateNext 7 14 0x34cb090124a9520a87729553ee43271bc4852e63c8c7ea43472361cb210de4e55646a7ad649d4b4928e4fbe43263678bbc7ca42a4ac28d92169a02918a12ab6d20b458cccc3f636232ef99915788c727e4ebf)
(br 142
(gateNext 6 13 0x4f4c0863939218dabc31ce591986bf15b91bbd5f53c318f393986526472517e82a7a40cc73bc77d14e391d549197e48d4992bf4a99e627d5f5392161daca5a0648c7eafe3747)
(br 140
(gateNext 7 14 0x12548c0bad5315e60d572d8d551cb5b1df2591cf4798f3579274fa7499986266e5315e6242d515ee591a343be424f666628b91ca2bd2ad51cac549646ad1de31d53939861df1b91877d4cc764cc399bb490a664f9337693377d1c90850b952515b55919da48d8ebf)
(br 118
(gateNext 5 8 0x16ee511b729f6819872720677a36a4ccc56a9218ef1929eb23)
(br 145
(gateNext 7 13 0x57b9472d24555caa131456d14525ca274aaabd4f7a955448e55c9555358b211aa2e4b7172af728e5548e5598bcbe4f10956aabc72857a75eb6f2aa890af7aae47c9e2c590cf43f55e9e8f97291ba48af63c946a86a8d572cf4bcd54c92a6423254719280c6e4a29f213e68aef2aa2a6fd9287ab554d908e5638e53f612bf)
(gateNext 6 12 0xf29f9098e9ea0228e34d7e82adc56a7c6a9fac37cc947ea427da7a0f1909fc21e42af1f69f297493bde727115798c7a9890d4f1e6486ac8493bed0114d90c1482be4c946d5e779474857f33))))))
(br 133
(br 153
(br 95
(gateNext 6 12 0xa3d4cad1498ca2aa3bbc7ab1d010ed508ef5789558a8e2555b552ce638c793955a4a7c9190d929558aa22a90ef2b692a3aa32122a92a46fd)
(gateNext 7 16 0xd7232bda1a2cb0d48d27a48e52f663c35526197b28b0d7c833a383f396a64355324692be50e15b554351921b4990abc4961a8aa2253e3620cf131c7da5e42525216494553e329f14f5570e5145790f55406465564a46457c8d424652123290a1c8ca7cf34052e2bd92ef10557837abeaa1f3053c4a9518f18c9594f8909cdf6cf))
(gateNext 5 10 0x3c486b0c918adaa9eaa4a9eed34d2529efb2a6769f6bf))
(br 142
(gateNext 6 11 0x29d4f4948cac491a8ced24a7692161afd671d661c146192740c93b0e46a5a363bd1b48cf9928a4c8d1b42467c0dda54c7ac84e320727a78f340ed73d)
(br 136
(gateNext 7 12 0xa59e72516f4f33c53c8c5561ac321a8295591bb481a427d9e61ab0330d53a78f3ac8a714ea79870324281d2c53a8cd3a28a5c36ef3d097818b73cc8cb956b30c3ce42a95790d3ec27642f139490dac4e9e2c921aa5a4b194f9233cc79adca2c64d36394549cb6c9456b94a9a8f211ca51e42a9246c75f8fb4347d9925f8dc90a32485727910d78a326bdac72a959f33)
(br 140
(br 163
(gateNext 6 9 0x1ca91242a724ad35dc4364690a071b5b5150e5b6872c168a5b50d778e59290d4159a5255530ddb33)
(gateNext 7 16 0x8ac85033142a69f938e53ee67052de52c52edeef99abe10d3d966af40d832e2a9bbc59c94d30f34055ea79e854eaa9295556ccd4d1f63968a3eeeeafa4f3d5fc8c998ef1f73d41501919e2cf0a5cce8a1aae518afb334f19e93d92953828b8c8de61f6d54156520b4da4ad74f19e4f94f2ab4991872a4e435165ca93233ccf1246b34267aed))
(br 138
(gateNext 4 6 0x99b4c404e5999339ec143b4ef40caac366747)
(br 144
(gateNext 7 15 0x3ec649f62152e498fb52a9621b5511a86a7c64a74e56796f33082b3cd399be4aa9f63bc52efaf53e4a68d586ae2ad2aaa88a9d5726a4b9467b5e6615af93c47c9ea789a672ccc728cd58beca98f6d71f6a79e9552a73d64c8caa8a993e64c14d799a7a4f4c951646c30d33ee7a554fb3be661f73d116b3ccc4f5eaef91bcc3cc819a6789758dd3cc3918ced547aa1a971eabf15ad321b4b20a91b366747)
(br 163
(gateNext 6 13 0xa5a36a494992903808fbc18e56990d52d4f230ad91967789925357e3f5f6b699a296e5768a9d2ea23f60a2c6a4adaaac9458647450afa8a8aa4949b5bb4a2a5e1b33)
(br 121
(gateNext 5 7 0x57e9213ef9324ef99c94ac8f93be4a938f91336aa4a59c067b23)
(br 153
(br 141
(gateNext 6 12 0xa318e7793d579ae494af35c77afd0f23246c324cbbaa654d7eb7149919f2cf2a2ed159918f9549535f9a745)
(br 118
(gateNext 5 10 0x29227ea70d0fa17f0da49e281a122fe8a21a6f63955295df23)
(br 103
(gateNext 5 11 0x127045d24fd869259e892d4cb1518a4c355228dde39491a2c8c5560a569caf9)
(gateNext 7 16 0x2032524a729012f9674354b52486a5ccd21a3e64a5be8aa4aa486b1c6a84f3261a1adca458e5639ec6993d7290986a1d5e2e4524f628d0f0d10e78c95de0f7552c6325ca639df251de5c8fd86a933d17f5461a565ca8498f455fc8c54df21173d21a434fd92abc7ca1aef0efaa8ef72ae34540e461fa77c8d7eb70cd2a52720a81d3e4615f23928a9c8d7ec3))))
(gateNext 7 20 0x297791f76f3356130c9199e46d534fc15250c3868b1b0cb72366f2b67b60ccf57c3dd2c3c61a46f07051cad33bca88ef789517ec946199f031de81aa6a498692c043f52724e78ab4adb246495b4b0ad78bb61a40e0292a9e4651492bf501187037ca133d)))))))))))))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem nextBlock15 : ClosedState 218 (0x2000000000000000000000000011020000000000000000000000000, 0x88088888000e000000000000000000000000000) :=
(br 133
(br 95
(br 105
(gateNext 6 10 0x1f454bd50138d1310ea696798a5a54e8a9d8fb2676946d014fc34525da3c6626ac8476860bb53f2b)
(gateNext 7 16 0xbb93b50ece177151da5bcc7136a30de835d8c7334af3c849aef2f2d24a50e8295c868e2876784826d1527ccfb08931bd8f670be638c76085731e9a4967610d5f47097a7893a3d0e6628691b1c9198e41947578c749ccd0eef17733d2ea3867a5d025bcee0b281439631dc5195e791f6c14a87b1823dbed3e21a27e4afb33e421e2e3958f516325264a3bc58f2728f1b))
(br 103
(gateNext 7 14 0x206f52468746499ac4f93ec7dc843d5e24ca124265a9593b8c91b9294f919f62b4bb1f6b10c14ba544b976791e22cf2d4ba8cb3c8e664ccf150cfb12948d6b496676743bbc1ca99a294f9ca761e2254e57ad9d5999a124164a48cf198864bd482bc50195a423f47aa9f3920b334c62727)
(br 71
(br 137
(gateNext 3 5 0x9cdbc21d8e7da9f27)
(br 88
(gateNext 5 11 0x1aeab3c4a09ae871ae9f1e2c7156779bc6b9dea1106558c793cb477aeb191defb)
(gateNext 7 14 0x31c3b9561ddf64192eef53c7ca068d84fae492a9437c6cab2be8e35c57aad0312c6b9ed773ec1fb0c95a7e4f0520a9292b21afb28f055787eabcc732415e4f6725657c1457c24a098e1eb41b3a0b1524e82c0dae59cf13ed197784169ed73c4ef466369510d405a6718e33ed0d54c63c155e34c16da634cc75c957472edae2068cd1dde87)))
(br 67
(br 119
(gateNext 7 13 0x286862868278d1c54ec648ca112155a7341464f1272919214b68278d8e8ec70f53b515989239ca3250e5284c0c4965a8c94181876cb55e7ddec968fb5194f81a324a44d947234658220c46943475789759c7dcb43ea841e52e6f5c9470ce31d47233ec8ca9eaf5889d31ca6ab496ae5e333175bba431b)
(gateNext 7 10 0x9748c788f569a069f2baa9a1a4960a3950dbf8fb4169e3ccfb4069229afb90abc90a4a98931496828189cc6d2118f151a688869bd62a4c6428cdbd3e48cf91a69f1fcb7aa72124a9087aa9672526631b077998ff2950e9ed7))
(br 147
(br 79
(gateNext 6 11 0x15f2b39484bec639af0d18f251da4c4af7a8b37d8ed3ec63d9d0592895d64ad86a5431e1a81a8c92b346b9a635d82256c78a9663d54a34e627dac4829564ed2e8194f28d2b5798e3ee6321)
(gateNext 7 12 0x4b9662cc7dc84bb126b1a78ab1afa35ace36384e7f256638d73ec4e54d0d25686d65056692b1097d9e24ee1b591ae61c152a35e8e34ce3518e31e7253ecf51db49588a695cb9c35471e72b0fbb7c9478b8e42af))
(br 119
(br 88
(gateNext 6 10 0x5dbb495a669cd5c20e43470ee6b943250ee4c8c799bc420eae31d5653de231d42484f1a3d0463ace15eabb18a3998ab8dadf23266fb)
(br 81
(gateNext 7 13 0x37b0f334452946d431563b68e525470ce9f998ab8dcb451eae22b47908a527d2f1913e78a3612f43558aba38ab509478cd0453e6651cdebb95e55bec6384ce9e971fca39dc81ce55b46cdf2312e25cde04e973984625d5619e3651d8e27c9693)
(br 74
(gateNext 6 13 0x59c8da663b457c95314ac71d1d574129ea08ad99bc495a525064a496cea1334a395e2bcab2cc9f166932669790c6494beca6a8e4554da0a4aa1a7212f672be664963723)
(br 102
(gateNext 6 12 0xf2bb46caf1434b8de86a4a4c52518f432b4ab9fece0febb2bca0bc68e8dcb44ad334850dab8afa3c644bbec51d5e4cd2f23)
(gateNext 7 13 0x2726f11b9db5c4c9094365a5e6824b4f15ca4a5063219c72a5cc924a8c8ab5c9bc9e2ecf31768332486a32505726f3c90d2e4a6a753f571e250525639f61132d11292d046bab4fb27e8665cad99878aee9e50e47671263f95e495561dd0320c7f2669327c55a7463a06b32bcf347)))))
(gateNext 7 15 0x59d0518f1540d1130c61c6c57263212624b1a67d8570b933b383ccb463c95034ae0a46cc740e42126c71a72140c3fc6c638fe5b58a7c92a464b48acae0a3cc833e5623e642af0639bc57486de331f7131a65c902888b99193a7d85cb4c7ac8c9d3eece2a72b48c55c960a4ac9d2bcfb3e56249472c14b12be3615eab0f9578afb1977532731b2a2b940e425a5553ec8aa67672567cac47dc86534f)))))))
(br 137
(br 121
(gateNext 6 14 0x31c57d6e48c919564ad7b3fd3c23a3c95d2c97638c74a816c8aa869e47b1e6a35c63a745b98e8f548b790891d3c47d2dcb27)
(br 113
(gateNext 5 11 0xfd4b53918e90c8c7a98f290fd6190ebd9569098e75a0735123afa422fd235b85bc8d8e7f)
(br 99
(gateNext 3 4 0xe529f2748cbf)
(br 147
(br 95
(gateNext 4 6 0x48d7b2564366a29e02789f6eb)
(br 125
(gateNext 3 3 0x30c40e8e8f)
(br 167
(gateNext 4 5 0x2575f1da9ab2482c64a9a6a97)
(br 105
(gateNext 2 2 0x1af47)
(br 75
(gateNext 6 15 0x30d6f28e8f26a8696150d394ccf582a5a0ee9629ced8c8e5919053b4fd0a67d1d73314ef54a8f590882c0d52cf16657ccf3b46742606b7)
(gateNext 7 16 0x5b131788c3918f19694260d7c558c395a068f1d6a3881d7e7a51d3daa875cd6a240e864ae7240e6623c819a4409142ae067b0eb9aa8f5f2359214ee53b52542484acd49486322be30e3303948eb918fd4165a4cd35264ed7ab3c416067587710319c1455a971120729afafe3ae46b7))))))
(br 163
(br 107
(gateNext 7 14 0x3ed192063ee52a9d2c8186f4b9315852948c69c94fe25d03c98d340c8192640d86919feae40cf990d7c678bb1b8fd40c81dfeae24ccf3f898c0cd34b9031cacf9c9038aa3c1fde227b4b92862c0e523f67634e6a1e3254a535416724f4d38a8b340e321f276bc51990dbc2628bab956186f94b87ca2ede2af26206fb3e52b67ccc1470530c51c64ab6782eccacf2ac67c54a520689187194ad1e9d96f1b)
(gateNext 7 18 0x8299c8cadf3506754d932923787233310fa7f27a494a99f254cf9c39533e6eb358d8b6a37291fb3561d3b48c1de0731a8860e37352c23b637294ed23207313f8f92ee962ea674654efb12b8d8c93ee6a3ee624565291bac52c76bed5d1f71941606b7894c0e2a971d72111b8296d24a82c6cfd4c5f6918d546dd623653c0e33391564ae0a355438c895c15d614f0325c2ee1a8dbe5f733))
(gateNext 0 0 0x0))))))
(br 141
(br 125
(br 147
(gateNext 5 11 0xab30c4d5564d68e91afc86a46af13eb31870312386ddc46a82589014f4bf55bbcd3)
(gateNext 7 16 0x4f48c48f3248a826994648c54b9521618ef948af55b5c829293f5059e959162371fd3d0cac1a068786886cb5334e5030a532c8cfd24481ca6923550d162ad2734b4a5f227cf90eec18feb12c2a4a3260ed2d2cf48ca7b4b9a88691181a7ccf2ec7319e871054fa2c81a9f490e582881dbe528f21a3949f96a82949fc3fa1aa91624f969536da7a92d3faef356bd1c91a0a1ab2d7c92227c82a1433ab66abf))
(br 129
(gateNext 7 12 0xf1119246d7a3dfd8b21a57cc98c95f93a467cc244ad9e9898e2b30d9393d6989aa7acf78bb448e62959563bdda232cf61931908ef0c36bc54d35b5579e8ef35c8b1aec39cd3c77a1248ccd938ef3c477a850e69a0a0df232468752d111df096b83fbbd8e35d869915f778d73be02246ef5c8ef49d2b9e9c62eeef27abb24fab31d8338e6249cafbbce34063341)
(br 107
(gateNext 5 9 0x10921233e962ac9f406ae4269f531152a602504ed93c8d832aea793da0a673b)
(br 105
(gateNext 3 4 0x10d4244353e4157eeb)
(br 147
(gateNext 7 12 0xbf334af1daef142ac8c338c56a657f0124af524648c92ced4f80cf4325df091235f92b4d542fd25650d2b6192b61e4a2fe822fd0d549664ae6b0527a92923a0a12424532bcc79daac8ca9e9287fa0855d04bf8487f212cf1669f48e774b)
(gateNext 7 16 0xf116e791e2adc9482c049196e1cb253c8c74792354ca9d054b24c5fb3e0254cf147467cd52946454ebe8ca5333504edab92316e54cb7508af468b764aaf01a792515e18f23a7c0465ebf0d246ed558cf0cd5fadc5b9f2872327731caf935a098eab1565056f4b8495f2fccb97e126bf2c66f2a74bab8bfa7a460cfab9cd5678adcafa662ee12c79d90917e64a334f3c622ef))))))
(br 149
(br 95
(gateNext 6 11 0xd34fa5a142e54b469c9460c660a27cad176a7266032708ed5e0231e1215b095b8cf16e98c06664264e49e2278bbcfd)
(br 119
(gateNext 7 16 0xf519b1d2dc4d53e3cd365bccc3c63a992ac8ebb43ce321e55660d042c63a7691d3366a64ab2a5d3c99a9f15119559152771966a7a64c043c62af91e6b08a6b1d5645afe6794158d6e9c8af16ecd809477cc8c57a4e8ca7a22cc912aab3b519818d580c442ab213142ba959250a324a488cb519a593b4659a1433b588afc8460c9e8309)
(br 113
(gateNext 3 6 0x1524a9928cbcceb)
(br 145
(gateNext 5 8 0x5752540486a9c8c855b0cee30d4e55f3e5bc0c34e9e1fc9b15178d3e06d7)
(br 103
(gateNext 7 16 0x254b1106618c35395357e324364a96c150114e1fd6b116e56b87f619563390dbb85867a39622a8a623c53d9ac351d23a82ac5090ab828ab7a9af2193878d1c78b5e9e808a7a96618f558d1c9998727424ccc85013ae3303)
(gateNext 7 13 0x3c4c7c455f4647c8f9789929696984a3288d3c8698658682265414cc4ab0cf91eb2125286d66be187050c3829e478ac461c869f0312a6689f254cd8a911256324067a4063a588f190866b1c2acfeb315ea5306123b4afccc18e8ed72ec2ed3eb730c57d3e4f09fa389f5baeea70b3afa9e539312cd3e7f81834d1f05334b105b829e50310d3c8cdd727))))))
(br 157
(br 125
(br 167
(gateNext 4 8 0xef6ba425f8a3cd62282a1333)
(br 132
(gateNext 5 9 0x474f84fdbd3a3ce524795612e72a429f5f8972aca09cc86d2cada4c4fccddf27)
(br 103
(gateNext 4 7 0xbf44486c64f9a3cccaf)
(gateNext 7 17 0x9f4b85fa5e9a2cebf69825a7c5f947496089f5384ba7d6625c5729d5e24eef918af17e60a7c4b926ef24693d1e664ce622cca3a4ea5955568975fa62ef060a7e4e92b5e5a1265f96b59c9c77ccd253f44babe530d27a0939ea965597eef14b7794d8694d82ad29f21b5f12653ace4e146d734d352ce8f192be15a8cbbc55abcbf57cafaccada664658a539d669a7c2ebce4f2115f11))))
(br 147
(br 130
(gateNext 5 7 0x2829994e9f28227ced86a322fe4a25cbf3b51eb7)
(br 126
(gateNext 2 2 0x42501)
(br 132
(gateNext 6 13 0xb331d012fe9f232648b327b2d3243f4997e21aad2cd2154d9e1dacf2fe96254bf2932154c1cd9f4b558af5894b0914bc64a5a7b2d2fc8f0feab4f84192e932fc1046eb5aac9f1d682ef)
(gateNext 7 14 0x24278c9519474cd0995b9661f5254f92d48ca5dacb195388ad6b9957a38c9a1bb42fd26918f1b095ea5ccc33d7e788c79699a90a97251e2968f12fe4a2935599a329f7794f0d123465de6791957899c8c30c64a72ac6aa4a799e8a94d44b53299a82ef5f8eb21b3329d9a27d4701))))
(gateNext 6 15 0x10121aeb2422c72116e6b98e5569b332674529699cb45798f258688eabc25d7e59e7a4659b334e6024cd472ce972cea3c05417584cd1b0d7cbbc88b4c5fcccc0666e3)))
(br 145
(br 113
(gateNext 7 17 0x4044855e31ecef30f6a797751dd64550d21b3d24f4f4e5324544550e79d9d1916786e1ca6b1caa9e74f21b4729b1d22a86adc80ce66622c5352f3310d99a6c8aadc86a2a993e8d53d466a945fc7519266f9a0886ccd394564aef)
(br 95
(br 105
(gateNext 1 1 0x105)
(br 132
(gateNext 2 2 0x10f67)
(br 171
(gateNext 3 5 0x12510e8c8e580c9cf9)
(br 99
(gateNext 5 9 0xd52670d21a4359b6150c728cd3962a8ca3b2544443a4a9528e8a8b1998eaed)
(br 124
(gateNext 3 5 0x4b4a79d71547521)
(br 126
(gateNext 3 4 0xafc36cf27)
(gateNext 7 15 0x49dde3be623be6a51e8a5bceb51493c5477cb6861832751493cc55f2c7510fb77cb6c2262ef2a7492dc1df479483cbbe6258ea36199c349e8aed0c72becf593c141fdf6129998afa3929af8b1d665a51c35dea7c943ac49e8f338694790aea9a9ca92c64435de54e4e3ad528a877c9e4299872bb69711097a594722a86d8422d6f2599a221deb1d864e49d9e9894749c77c945cbd492ab65a3bd0d4966b01)))))))
(br 119
(br 124
(gateNext 6 12 0x96c9451cf49ea97433d480b342668650e9e9724a6393d4b48da7aac404d722b4728ab7998f1266ad2c48aa6695928eba1c34a1a731d1d696bec52e8721)
(br 142
(gateNext 6 11 0x2acc523499a7437aa486adc88981aea9e436aa7594fa0837136672115a55547378ed40d412074f49556a31033d9334356e4c91a4062acd0c618e7a98a9e50e1ab1)
(br 160
(gateNext 7 12 0x9721c529533d24e57d6457b1ccd2966387f50a2c6a8a3d2dca93a6a54a8c51bac3567a5554fb094fa69429c97527b4d4e64298c0c808c1c0d4b48525a796311581d85254857f4e492abe8e52eb71928e1e6027d86ac0480c66c256e72207155ba9b33)
(br 88
(gateNext 7 14 0x434fb242456c2465e6435db3d25276d1481a1b351278c8d73ce4275cc44343799e6bab233d8546234fb57843bcc21e8f0d4d9151e30d53d6f332aa18ced4a607390aad748abb4aea461b432664cd315161b25)
(br 138
(gateNext 7 12 0x4f54313678a3250d1c445aa94d3c5861aed27a27b01a794376a727d1e654cd580a1a21cc4c055e54d82404af54886b556e35673331ea4467a90a0640e6a11b0127b773d4f1a790d768c735666991421aaaf559612c24da861a31e22789eb25)
(br 140
(gateNext 6 10 0x14f334b79f62ef03a7a2c4f64eed11193a021ee735b29f250de45879c9df6334a380a1b331253edaa24b334e53d32d1c3d5253b6961f7259e93d5861a5d4673ad2a166fb16f0d2359a91)
(br 144
(gateNext 5 11 0x10d222a290a40d4a4352a629ea7b2228690d4cac6a39ca79b543ecf65bd5bb3a8ea7e6c39)
(br 136
(gateNext 7 11 0x1033ec81bcc435da3b712a98ab3c64a1ab4f43486a6cf34b14b96889aea4a2074b6a8f340e8a316723ed2575cf48192740d3d7689b3e9314f5323ac7b206a5a5cc7458f192a541a68e3555667856a1d1aa3)
(gateNext 7 12 0x10f27177a3d147b54c75d7c2969993927a3d74555324f7122bdaa3556f3307699bb40f7336a8a12dea6575332854546a8f4d07b93927aaa8ac08a3c9df628ddb431e299953519774a92d668a9d1eb251e8b25)))))))))
(br 99
(gateNext 5 7 0x4450123b034150d2121fccd80a627e919202869fe0727)
(br 91
(gateNext 6 11 0x434f32bcaea6635ee66a882c3478c8478ac5d6cf09e1dd8653a1221b033cc86a650956ede424a714eeb678e557c9c998e5939174f)
(br 103
(br 144
(gateNext 4 7 0x434a7d5ca39db394444154349d0986bacfb)
(br 84
(gateNext 5 8 0x1e30d20286a2a3f54e82c0c194b30eb86a5491a3bec3acfb86a628aa4ab1)
(br 74
(gateNext 6 10 0x35e7a7dc0ce5494aba6240e663ade2187037e899d9cab94eeb93c34819f71109ed3e0614f0393a6b1921a8c90375a4b15)
(gateNext 7 14 0x5645563256693332b3292333940461a3a3bcc450ea640e022670db387798a9640d0d28ca793bac1668189dc1c1491a3bec59d270d5a3e0c4e98256a9e0614f03758b0c0c75c769253e2b3d10d99893bd67a94a723d66215650cca4894f477d9d6b10b93c60641486bae4f3512e6190375905435f625d5e3d50d588989869cc0caf5991943461a5c86bae2a16303235012bd4e8b))))
(gateNext 7 14 0x10142430ede30e862c277549439690d26b51484c7ac60a3950d8c905105b0d9ca368c4d6c2b3808b3798619dc869669d26a72ca4ab84bed531094041ee4efb579613d54d1477aa5284d7c5d94da7becaf20694bcc633f880be499bec7ac0c69c94435333ee06798f32ee9e578c74737b5ceb)))))))
(br 153
(br 125
(gateNext 7 14 0xef12957a4aa29aa4a5278cbcc1e69aabe4eb3a06ab29c94afc40e3235d212cf2577b3d050bf679f235e4e5a59157d2752e524965a5a43a981a1a4acf4e4bbb5cf319e2952d9aac46797f313363347206869779490d9688b92895548fd3b49ad1daf11)
(br 129
(br 99
(gateNext 4 6 0x544939de4256f191194faac57d3f05)
(br 160
(gateNext 4 7 0x23a3ae32475e22de2aef23a3bd724eb5ca7)
(gateNext 7 14 0x5b20ca3d0cb394f2ae53c84c94a531455ea41543242f1286e58ca962871928721111b394f8ca5486a32a321ab14c5594f64ecf0f167a323d51990a963c72e23a80c648cc84325eacf2426f4569e4351923b3d93b5c33e4257cd727af3183531e667c7479ca47993e8e99b478c92147428e8b9aa7de219ead0f38cac4799e2b928f15252ed438cd0ebafc64c92328723a64c848ebb494c556eef)))
(gateNext 7 11 0x1254853526a98c0448622474c326a72c057eeb17e4d490a97474f879c6479b247d80bbc54c8ea525ae6a9ebbe1acf242808d34053e61c9f1e74b47541464bf77c244f9cafd13e554a9c6486c04b15f8c3cb8bba7cb3b967a27e4a55492afe6b05)))
(br 113
(gateNext 6 13 0x3ccef11d81a2a5561a9916e7597ea71473cccd88a6a3ce3a7aab67e8c7afc9479a6a3ce5a232f39e9a63cc4ad65351e721a097e7ec24809e6c3)
(br 117
(br 121
(gateNext 1 1 0x101)
(br 91
(gateNext 7 16 0x9930c531a6772e7434a52d10d82c0486a0667853c153e3b563190ed78afcafab20c382af3515263a3c68e396c294861c14cf8c96180a2b3d1e33115a5f8bf4153e3b6332128628e8ebc45fc1467cb61aa49cb25)
(gateNext 7 17 0x12d54c3c5327da329f16182861a0705485298c9924160230ca730ef10e582c65013267a46662779514364a414ef187353b65acf0fb2a6619519a8c39690669a7cb3b3e1a0e5619dea58ed30d0f0d3ec33d473c61b21a18769f70d4567a50d53a48ed3ee6250cfb1f721394ef5044153e43586699cb3519f1d4564a3b4c320afb8c8ad394a5a9cfb50486cd602bf)))
(br 125
(gateNext 7 14 0x30425d874713eab20a4b9479a96751e52bf14d30586af0aead853cd6beb30b348bbc395e63bd47526962be0a3cd4714777d2c79d268252d05af8e516679abd4e40cef5899a2acc309fa3c34ef5fc646a8ab3ccd57295f25e1a25cc13cca594894bcd66818a0d842cd8b2977c244153e798f30f38ca6aa8d355b4a50d5785ad92c34c57e395df21)
(br 173
(gateNext 3 4 0x2132d3c54b)
(br 119
(gateNext 7 14 0xc12830352d114b496c64868a1cb62a435425f8ab78827606f1504f33952d2fe3a4854b25b3112abf88a6452e1a8e903789113ce5a4351d509115f9f478ade76a2aa5a02a09ea143151568cc45e7250cd4fa96614a0d2cc925b931928c9d496c945dd9c56b3455855cb5125692d4ea528ca85e66797f09)
(br 129
(gateNext 7 13 0x35c4cd0c82d9ca78996794f286cf60c84bf877ac99a20acf424c7a1921949a629c3b59ec919e59bc45bb4c678eec3a2c34a0c0429dca31d9a909e71914e76861c14ed1af357895f699fa29c678b758c7467c85ea34e0216ec31e684a9cb18ccf42d7353cd297890d53da61e6a78ca8331)
(gateNext 6 10 0x455413f46494f8c9fae5524639cb1d282455ca49519a4c244569652e4a495ae4259a8e9094067a7acd42ae4a50e2321))))))))))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem closedNext : ClosedState 218 (0x2000000000000000000000000011020000000000000000000000000, 0xe000000000000000000000000000) :=
(br 135
(br 146
nextBlock00
(br 74
nextBlock01
(br 151
nextBlock03
(br 137
nextBlock08
nextBlock09))))
(br 139
(br 75
nextBlock02
(br 95
nextBlock04
(br 150
nextBlock10
nextBlock11)))
(br 127
(br 83
nextBlock05
nextBlock06)
(br 143
nextBlock07
(br 151
nextBlock12
(br 155
nextBlock13
(br 131
nextBlock14
nextBlock15)))))))

end OMA.W315FirstRed

namespace OMA.W315FirstRed

theorem nextEndpoint
    (hc : ClosedState 218 (0x2000000000000000000000000011020000000000000000000000000, 0xe000000000000000000000000000)) :
    OMA.R_Green14_W_3_15_R1_H1_R1_H2_R1_H2_R1_H1_R1.H1 := by
  intro r h108 h112 hmid h101 h3 h15
  apply closed_to 112 (by decide) [101] [] (by decide)
    (r_init := 0x2000000000000000000000000011020000000000000000000000000) (b_init := 0xe000000000000000000000000000)
    (by dsimp only [Bit]; decide +kernel) (by dsimp only [Bit]; decide +kernel)
    hc r h108 h112 hmid _ (by simp) h3 h15
  simpa using h101

end OMA.W315FirstRed

theorem OMA.solution : OMA.R_Green14_W_3_15_R1_H1_R1_H2_R1_H2_R1_H1_R1.H1 :=
  OMA.W315FirstRed.nextEndpoint OMA.W315FirstRed.closedNext
