import OMAStatements.S_oeis_a266121

/-!
# A266121: recurrence at the least odd vertex of each component

Two odd vertices are joined when their product is fibbinary. Recurrence of
dyadic shifts propagates along such edges. Recurrence at vertex 3 also
forces recurrence at vertex 1 via the Mersenne argument below. Hence, in
addition to vertex 3, it suffices to check the least vertex of each component
whose minimum exceeds 3. Both recurrence hypotheses are open.

Credit: @jiyongparkphysics.
@nijv identified the common neighborhood of the shifts in desk note 526074.
-- uses note #722836
The walk lemmas in `Walk` are from @diptobiswas, PR #158166, commit
ff7108cff6ae22783bba45b4c81e8fe43ee3ea75. They are included here so this
file builds against the merged statement alone.
-/

namespace OMA.R_oeis_a266121_R3
open OMA.S_oeis_a266121

namespace Walk
lemma appendDigit (n : ℕ) (b : Bool) (hn : Fibbinary n) :
    Fibbinary (4*n+b.toNat) := by
  have h := Nat.land_bit b (Nat.bit false n) false (Nat.bit b (2*n))
  simp only [Nat.land_bit false n b (2*n), Bool.false_and, Bool.and_false] at h
  rw [show n &&& (2*n) = 0 from hn] at h
  cases b <;> simpa [Fibbinary, Nat.bit_false, Nat.bit_true, show n &&& (2*n) = 0 from hn,
    Nat.mul_add, Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using h

lemma scale (i n : ℕ) (hn : Fibbinary n) : Fibbinary (4^i*n) := by
  induction i with
  | zero => simpa using hn
  | succ i ih => simpa [pow_succ', mul_assoc] using appendDigit (4^i*n) false ih

lemma exists_block (x : ℕ) (hx : 0<x) :
    ∃ q : ℕ, 0<q ∧ Fibbinary (q*x) := by
  let f : ℕ → ℕ := Nat.rec 0 (fun _ v => 4*v+1)
  have step (i : ℕ) : f (i+1) = 4*f i+1 := rfl
  have add (i k : ℕ) : f (i+k) = f i+4^i*f k := by
    induction i with
    | zero => simp [f]
    | succ i ih => rw [Nat.succ_add, step, step, ih, pow_succ]; ring
  have valid (i : ℕ) : Fibbinary (f i) := by
    induction i with
    | zero => change (0:ℕ) &&& 0 = 0; decide
    | succ i ih => simpa [step] using appendDigit (f i) true ih
  obtain ⟨i,j,hij,he⟩ := (Set.finite_Iio x).exists_lt_map_eq_of_forall_mem
    (f := fun n : ℕ => f n % x) (fun n => Nat.mod_lt _ hx)
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_lt hij
  have hh : f i ≡ f (i+(k+1)) [MOD x] := by simpa [Nat.ModEq, Nat.add_assoc] using he
  rw [add] at hh
  have dvd := hh.dvd'
  simp only [Nat.add_sub_cancel_left] at dvd
  obtain ⟨q,hq⟩ := dvd
  have pos : 0 < 4^i*f (k+1) := Nat.mul_pos (by positivity) (by rw [step]; omega)
  rw [hq] at pos
  have hqpos : 0<q := by cases q <;> simp_all
  exact ⟨q, hqpos, by rw [Nat.mul_comm q, ← hq]; exact scale i (f (k+1)) (valid (k+1))⟩

lemma many (x : ℕ) (hx : 0<x) (N : ℕ) :
    ∃ k : ℕ, N<k ∧ Fibbinary (1+k*x) := by
  obtain ⟨q,hq,h⟩ := exists_block x hx
  refine ⟨4^(N+1)*q, ?_, ?_⟩
  · have hh : N+1 ≤ 4^(N+1) := by exact Nat.le_of_lt (Nat.lt_pow_self (by decide : 1<4))
    nlinarith [Nat.mul_le_mul_left (4^(N+1)) hq]
  · convert appendDigit (4^N*(q*x)) true (scale _ _ h) using 1; simp [pow_succ']; ring

lemma length (n : ℕ) : (terms n).length = n+1 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [terms, ih]

lemma head_eq (n : ℕ) : a (n+1) = (terms n).headD 0 := by
  unfold a
  rw [List.getD_reverse _ (by rw [length]; omega), length]
  simp only [Nat.add_sub_cancel, Nat.add_sub_cancel_left]
  cases n <;> rfl

lemma head_mem (n : ℕ) : (terms n).headD 0 ∈ terms n := by cases n <;> simp [terms]

lemma extends_terms {i n : ℕ} (h : i ≤ n) {x : ℕ} (hx : x ∈ terms i) : x ∈ terms n := by
  induction n, h using Nat.le_induction with
  | base => exact hx
  | succ n h ih => exact List.mem_cons_of_mem _ ih

lemma mem_head {x n : ℕ} (h : x ∈ terms n) : ∃ i ≤ n, (terms i).headD 0 = x := by
  induction n with
  | zero => exact ⟨0, le_rfl, by simpa [terms, eq_comm] using h⟩
  | succ n ih =>
    rcases List.mem_cons.mp h with e|hm
    · exact ⟨n+1,le_rfl,e.symm⟩
    · obtain ⟨i,hi,he⟩ := ih hm
      exact ⟨i,by omega,he⟩

lemma choices (n : ℕ) : 0 < (terms n).headD 0 ∧
    next (terms n) ∉ terms n ∧ 0 < next (terms n) := by
  induction n with
  | zero =>
    have h : ({k : ℕ | 0<k ∧ k∉terms 0 ∧ Fibbinary (1+k*(terms 0).headD 0)} : Set ℕ).Nonempty := by
      obtain ⟨k,hk,h⟩ := many 1 (by decide) 1
      exact ⟨k,by omega,by simpa [terms] using (by omega : k ≠ 1),h⟩
    exact ⟨by decide,(Nat.sInf_mem h).2.1,(Nat.sInf_mem h).1⟩
  | succ n ih =>
    have hp : 0 < (terms (n+1)).headD 0 := ih.2.2
    obtain ⟨k,hk,hf⟩ := many _ hp (terms (n+1)).sum
    have h : ({j : ℕ | 0<j ∧ j∉terms (n+1) ∧ Fibbinary (1+j*(terms (n+1)).headD 0)} : Set ℕ).Nonempty :=
      ⟨k, by omega, fun hm => (Nat.not_le_of_lt hk) (List.le_sum_of_mem hm), hf⟩
    exact ⟨hp,(Nat.sInf_mem h).2.1,(Nat.sInf_mem h).1⟩

lemma head_inj : Function.Injective (fun i => (terms i).headD 0) := by
  intro i j h
  have rule (b c : ℕ) (hbc : b<c) : (terms b).headD 0 ≠ (terms c).headD 0 := by
    cases c with
    | zero => omega
    | succ c =>
      intro he
      apply (choices c).2.1
      change (terms b).headD 0 = next (terms c) at he
      exact he ▸ extends_terms (by omega : b ≤ c) (head_mem b)
  rcases lt_trichotomy i j with hlt|he|hgt
  · exact (rule _ _ hlt h).elim
  · exact he
  · exact (rule _ _ hgt h.symm).elim

lemma forced (m : ℕ) (hm : 0 < m)
    (recurs : ∀ N : ℕ, ∃ n, N < (terms n).headD 0 ∧ Fibbinary (1+m*(terms n).headD 0)) :
    ∃ i, (terms i).headD 0 = m := by
  by_contra missed
  have hj : Function.Injective (fun i : ℕ => (terms (i+1)).headD 0) :=
    fun _ _ h => Nat.succ.inj (head_inj h)
  obtain ⟨B,hB⟩ := ((Set.finite_Iic m).preimage hj.injOn).bddAbove
  obtain ⟨n,hn,hf⟩ := recurs (terms B).sum
  have hlt : B<n := by
    by_contra! h
    exact (Nat.not_le_of_lt hn) (List.le_sum_of_mem (extends_terms h (head_mem n)))
  have hm' : m ∉ terms n := fun h => missed (let ⟨i,_,hi⟩ := mem_head h; ⟨i,hi⟩)
  have le : next (terms n) ≤ m := Nat.sInf_le (s := {k : ℕ | 0<k ∧ k∉terms n ∧ Fibbinary (1+k*(terms n).headD 0)}) ⟨hm,hm',hf⟩
  exact (Nat.not_le_of_lt hlt) (hB (show n ∈ (fun i : ℕ => (terms (i+1)).headD 0) ⁻¹' Set.Iic m from le))

lemma unshift (n : ℕ) (h : Fibbinary (2*n)) : Fibbinary n := by
  have e := Nat.land_bit false n false (2*n)
  simp only [Bool.false_and,Nat.bit_false] at e
  change 2*n &&& (2*(2*n)) = 0 at h
  rw [e] at h
  change n &&& (2*n) = 0
  omega

lemma odd_block (x : ℕ) (hx : 0 < x) : ∃ q, Odd q ∧ Fibbinary (q*x) := by
  obtain ⟨q,hq,h⟩ := exists_block x hx
  induction q using Nat.strong_induction_on with
  | h q ih =>
    rcases Nat.even_or_odd q with ⟨p,hp⟩|ho
    · have ep : q=2*p := by omega
      have hpx : Fibbinary (2*(p*x)) := by simpa [ep, Nat.mul_assoc] using h
      exact ih p (by omega) (by omega) (unshift _ hpx)
    · exact ⟨q,ho,h⟩
end Walk

private theorem bit_false_eq (x : ℕ) : Nat.bit false x = 2 * x := by
  simp [Nat.bit, two_mul]

private theorem fibbinary_double_iff (x : ℕ) : Fibbinary (2 * x) ↔ Fibbinary x := by
  unfold Fibbinary
  rw [← bit_false_eq x, ← bit_false_eq (Nat.bit false x), Nat.land_bit]
  simp

private theorem fibbinary_one_add_four_mul_iff (x : ℕ) :
    Fibbinary (1 + 4 * x) ↔ Fibbinary x := by
  have h : 1 + 4 * x = Nat.bit true (Nat.bit false x) := by
    simp [Nat.bit]; omega
  unfold Fibbinary
  rw [h, ← bit_false_eq (Nat.bit true (Nat.bit false x)), Nat.land_bit, Nat.land_bit]
  simp

/-- Multiplying by a power of two appends zero bits. -/
theorem fibbinary_two_pow_mul_iff (s x : ℕ) : Fibbinary (2 ^ s * x) ↔ Fibbinary x := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [pow_succ', mul_assoc, fibbinary_double_iff, ih]

/-- The final bit of `1 + 2^(s + 2) * x` is separated from `x` by a zero bit. -/
theorem fibbinary_one_add_two_pow_mul_iff (s x : ℕ) :
    Fibbinary (1 + 2 ^ (s + 2) * x) ↔ Fibbinary x := by
  rw [show 2 ^ (s + 2) * x = 4 * (2 ^ s * x) by rw [pow_add]; ring,
    fibbinary_one_add_four_mul_iff, fibbinary_two_pow_mul_iff]

theorem fibbinary_two_pow (s : ℕ) : Fibbinary (2 ^ s) := by
  simpa using (fibbinary_two_pow_mul_iff s 1).mpr (by unfold Fibbinary; decide)

/-- All shifts of `d` by at least two bits have the same compatible integers. -/
theorem dyadic_neighbors (s d : ℕ) (hs : 2 ≤ s) :
    {x : ℕ | Fibbinary (1 + x * (2 ^ s * d))} = {x : ℕ | Fibbinary (x * d)} := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hs
  ext x
  change Fibbinary (1 + x * (2 ^ (2 + k) * d)) ↔ Fibbinary (x * d)
  rw [add_comm 2 k, mul_left_comm x, fibbinary_one_add_two_pow_mul_iff]

open Walk (forced many choices head_eq mem_head)

theorem visited_of_frequent_neighbors (m : ℕ) (hm : 0 < m)
    (h : ∀ B : ℕ, ∃ x, B < x ∧ (∃ i : ℕ, a (i+1) = x) ∧ Fibbinary (1 + m*x)) :
    (∃ i : ℕ, a (i+1) = m) := by
  obtain ⟨i, hi⟩ := forced m hm (by
    intro B
    obtain ⟨x, hx, ⟨n, hn⟩, hf⟩ := h B
    exact ⟨n, by rwa [← head_eq, hn], by rwa [← head_eq, hn]⟩)
  exact ⟨i, (head_eq i).trans hi⟩

private theorem next_legal (n : ℕ) :
    Fibbinary (1 + next (terms n) * (terms n).headD 0) := by
  obtain ⟨k, hk, hf⟩ := many _ (choices n).1 (terms n).sum
  have h : ({j : ℕ | 0 < j ∧ j ∉ terms n ∧ Fibbinary (1+j*(terms n).headD 0)} :
      Set ℕ).Nonempty :=
    ⟨k, by omega, fun hm => (Nat.not_le_of_lt hk) (List.le_sum_of_mem hm), hf⟩
  exact (Nat.sInf_mem h).2.2

/-- At a visit to a larger member of a dyadic family, each smaller member
with at least two trailing zeros has occurred at a strictly earlier index. -/
theorem smaller_shift_visited_earlier {d i j n : ℕ} (hd : 0 < d) (hij : i < j)
    (h : a (n + 1) = 2^(j+2)*d) :
    ∃ k < n, a (k+1) = 2^(i+2)*d := by
  have hp : 2^(i+2)*d < 2^(j+2)*d :=
    Nat.mul_lt_mul_of_pos_right (Nat.pow_lt_pow_right (by decide) (by omega)) hd
  have hs : 0 < 2^(i+2)*d := by positivity
  rw [head_eq] at h
  cases n with
  | zero =>
    change 1 = 2^(j+2)*d at h
    have h4 : 4 ≤ 2^(j+2) := by
      simpa using (Nat.pow_le_pow_right (by decide : 0 < 2) (show 2 ≤ j+2 by omega))
    have := Nat.mul_le_mul_left (2^(j+2)) hd
    omega
  | succ n =>
    change next (terms n) = 2^(j+2)*d at h
    have hbig := next_legal n
    rw [h, mul_assoc, fibbinary_one_add_two_pow_mul_iff] at hbig
    have hsmall : Fibbinary (1 + (2^(i+2)*d) * (terms n).headD 0) := by
      rwa [mul_assoc, fibbinary_one_add_two_pow_mul_iff]
    have mem : 2^(i+2)*d ∈ terms n := by
      by_contra hn
      have hle : next (terms n) ≤ 2^(i+2)*d :=
        Nat.sInf_le (s := {k : ℕ | 0 < k ∧ k ∉ terms n ∧ Fibbinary (1+k*(terms n).headD 0)})
          ⟨hs, hn, hsmall⟩
      omega
    obtain ⟨k, hk, he⟩ := mem_head mem
    exact ⟨k, by omega, (head_eq k).trans he⟩

theorem powers_of_fibbinary_visits (h : (∀ B : ℕ, ∃ x, B < x ∧ (∃ i : ℕ, a (i+1) = x) ∧ Fibbinary x)) (s : ℕ) :
    (∃ i : ℕ, a (i+1) = 2^(s+2)) := by
  apply visited_of_frequent_neighbors _ (by positivity)
  intro B
  obtain ⟨x, hx, hv, hf⟩ := h B
  exact ⟨x, hx, hv, (fibbinary_one_add_two_pow_mul_iff s x).2 hf⟩

theorem fibbinary_visits_iff_powers :
    (∀ B : ℕ, ∃ x, B < x ∧ (∃ i : ℕ, a (i+1) = x) ∧ Fibbinary x) ↔ ∀ s : ℕ, (∃ i : ℕ, a (i+1) = 2^(s+2)) := by
  refine ⟨powers_of_fibbinary_visits, ?_⟩
  intro h B
  have hb : B+2 < 2^(B+2) := Nat.lt_pow_self (by decide)
  exact ⟨_, by omega, h B, fibbinary_two_pow _⟩

/-- Recurrence already forces coverage of the entire positive fibbinary set. -/
theorem fibbinary_visits_iff_coverage :
    (∀ B : ℕ, ∃ x, B < x ∧ (∃ i : ℕ, a (i+1) = x) ∧ Fibbinary x) ↔ ∀ m : ℕ, 0 < m → Fibbinary m → (∃ i : ℕ, a (i+1) = m) := by
  constructor
  · intro h m hm hf
    apply visited_of_frequent_neighbors m hm
    intro B
    have hb : B+2 < 2^(B+2) := Nat.lt_pow_self (by decide)
    exact ⟨_, by omega, powers_of_fibbinary_visits h B, by
      simpa only [Nat.mul_comm m] using (fibbinary_one_add_two_pow_mul_iff B m).2 hf⟩
  · intro h
    apply fibbinary_visits_iff_powers.2
    exact fun s => h _ (by positivity) (fibbinary_two_pow _)

open Walk

/-- A fixed positive multiplier admits arbitrarily large odd factors giving a fibbinary product. -/
theorem arbitrarily_large_odd_partners (d : ℕ) (hd : 0 < d) (B : ℕ) :
    ∃ m : ℕ, B < m ∧ Odd m ∧ Fibbinary (m*d) := by
  let t := 2*B+1
  have ht : Odd t := ⟨B, rfl⟩
  obtain ⟨q, hq, hf⟩ := odd_block (t*d) (Nat.mul_pos (by dsimp [t]; omega) hd)
  have hpos : 0 < q := by obtain ⟨k, hk⟩ := hq; omega
  refine ⟨q*t, ?_, hq.mul ht, ?_⟩
  · have h := Nat.mul_le_mul_right t hpos
    dsimp [t] at h ⊢
    omega
  · simpa only [Nat.mul_assoc] using hf

/-- If visits to a single odd-part class are unbounded, every positive multiplier
whose product with that odd part is fibbinary is visited. -/
theorem visited_of_unbounded_dyadic_class (d m : ℕ) (hm : 0 < m) (hf : Fibbinary (m*d))
    (hclass : ∀ B : ℕ, ∃ e : ℕ, B < 2^e*d ∧ (∃ i : ℕ, a (i+1) = 2^e*d)) : (∃ i : ℕ, a (i+1) = m) := by
  apply visited_of_frequent_neighbors m hm
  intro B
  obtain ⟨e, he, hv⟩ := hclass (max B (2*d))
  have hbig := (le_max_right B (2*d)).trans_lt he
  have h2 : 2 ≤ e := by
    by_contra! h
    have hle := Nat.mul_le_mul_right d (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : e ≤ 1))
    exact hbig.not_ge (by simpa using hle)
  exact ⟨_, (le_max_left _ _).trans_lt he, hv,
    (Set.ext_iff.mp (dyadic_neighbors e d h2) m).mpr hf⟩

/-- Unbounded visits to a single positive dyadic class force visits to arbitrarily large odd values. -/
theorem unbounded_odd_visits_of_unbounded_dyadic_class (d : ℕ) (hd : 0 < d)
    (hclass : ∀ B : ℕ, ∃ e : ℕ, B < 2^e*d ∧ (∃ i : ℕ, a (i+1) = 2^e*d)) (B : ℕ) :
    ∃ m : ℕ, B < m ∧ Odd m ∧ (∃ i : ℕ, a (i+1) = m) := by
  obtain ⟨m, hm, ho, hf⟩ := arbitrarily_large_odd_partners d hd B
  exact ⟨m, hm, ho, visited_of_unbounded_dyadic_class d m (by omega) hf hclass⟩

private theorem visited_above (B : ℕ) : ∃ x, B < x ∧ (∃ i : ℕ, a (i+1) = x) := by
  by_contra h
  have bounded (n : ℕ) : (terms n).headD 0 ≤ B := by
    by_contra! hb
    exact h ⟨_, hb, n, head_eq n⟩
  obtain ⟨i, j, hij, heq⟩ := (Set.finite_Iic B).exists_lt_map_eq_of_forall_mem
    (f := fun n : ℕ => (terms n).headD 0) bounded
  exact hij.ne (head_inj heq)

/-- Odd parts of terms of the actual greedy walk are unbounded. -/
theorem unbounded_odd_parts (B : ℕ) :
    ∃ d x : ℕ, B < d ∧ Odd d ∧ (∃ i : ℕ, a (i+1) = x) ∧ ∃ e : ℕ, x = 2^e*d := by
  classical
  by_contra missing
  have bounded_class (d : ℕ) : ∃ K : ℕ, ∀ e : ℕ, (∃ i : ℕ, a (i+1) = 2^e*d) → 2^e*d ≤ K := by
    by_cases hz : d = 0
    · exact ⟨0, by simp [hz]⟩
    obtain ⟨m, hm, ho, hf⟩ := arbitrarily_large_odd_partners d (Nat.pos_of_ne_zero hz) B
    by_contra! hclass
    have hv := visited_of_unbounded_dyadic_class d m (by omega) hf
      (fun K => by obtain ⟨e, hv, he⟩ := hclass K; exact ⟨e, he, hv⟩)
    exact missing ⟨m, m, hm, ho, hv, 0, by simp⟩
  choose bound hbound using bounded_class
  let K := (Finset.range (B+1)).sup bound
  obtain ⟨x, hlarge, hv⟩ := visited_above K
  obtain ⟨e, d, hd, rfl⟩ := Nat.exists_eq_two_pow_mul_odd (by omega : x ≠ 0)
  have hdB : d ≤ B := by
    by_contra! h
    exact missing ⟨d, _, h, hd, hv, e, rfl⟩
  have hle : bound d ≤ K := Finset.le_sup (f := bound) (Finset.mem_range.mpr (by omega))
  exact hlarge.not_ge ((hbound d e hv).trans hle)

/-- Given an odd `d`, some arbitrarily large multiples `d*h` are base-`2^r`
repunits. Their products by `2^r - 1` become powers of two after adding one. -/
theorem large_repunit_quotient (d r B : ℕ) (hd : Odd d) (hr : 2 ≤ r) :
    ∃ h : ℕ, B < h ∧ Fibbinary (d*h) ∧ Fibbinary (1 + ((2^r-1)*d)*h) := by
  let b := 2 ^ r
  let M := d * (2*B+1)
  have hM : Odd M := hd.mul (show Odd (2*B+1) from ⟨B, rfl⟩)
  have hMpos : 0 < M := by obtain ⟨v,hv⟩ := hM; omega
  have hb : 0 < b := by dsimp [b]; positivity
  let R : ℕ → ℕ := Nat.rec 0 (fun _ v => b*v+1)
  have step (n : ℕ) : R (n+1) = b * R n + 1 := rfl
  have add (i k : ℕ) : R (i+k) = R i + b^i * R k := by
    induction i with
    | zero => simp [R]
    | succ i ih => rw [Nat.succ_add, step, step, ih, pow_succ]; ring
  have valid (n : ℕ) : Fibbinary (R n) := by
    induction n with
    | zero => change (0 : ℕ) &&& 0 = 0; decide
    | succ n ih =>
      obtain ⟨s,hs⟩ := Nat.exists_eq_add_of_le hr
      rw [step, add_comm]
      simpa only [b, hs, add_comm 2 s] using (fibbinary_one_add_two_pow_mul_iff s (R n)).mpr ih
  have geom (n : ℕ) : 1 + (b-1)*R n = b^n := by
    induction n with
    | zero => simp [R]
    | succ n ih =>
      rw [step, pow_succ, ← ih]
      obtain ⟨w,hw⟩ := Nat.exists_eq_succ_of_ne_zero hb.ne'
      rw [hw, Nat.succ_sub_one, Nat.succ_eq_add_one]
      ring
  obtain ⟨i,j,hij,he⟩ := (Set.finite_Iio M).exists_lt_map_eq_of_forall_mem
    (f := fun n : ℕ => R n % M) (fun n => Nat.mod_lt _ hMpos)
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_lt hij
  have hh : R i ≡ R (i+(k+1)) [MOD M] := by simpa [Nat.ModEq, Nat.add_assoc] using he
  rw [add] at hh
  have dv := hh.dvd'
  simp only [Nat.add_sub_cancel_left] at dv
  have hc : M.Coprime (b^i) := (hM.coprime_two_right.pow_right r).pow_right i
  obtain ⟨q,hq⟩ := hc.dvd_of_dvd_mul_left dv
  have hqpos : 0 < q := by
    by_contra! h
    simp [show q = 0 by omega, step] at hq
  let h := (2*B+1) * q
  have dh : d*h = R (k+1) := by simpa [h, M, mul_assoc] using hq.symm
  refine ⟨h, ?_, ?_, ?_⟩
  · have hle := Nat.mul_le_mul_left (2*B+1) hqpos
    dsimp [h]
    omega
  · rw [dh]
    exact valid (k+1)
  · change Fibbinary (1 + ((b-1)*d)*h)
    rw [mul_assoc, dh, geom (k+1), show b^(k+1) = 2^(r*(k+1)) from (pow_mul 2 r (k+1)).symm]
    exact fibbinary_two_pow _

private theorem mersenne_pos (r : ℕ) (hr : 2 ≤ r) : 0 < 2^r-1 := by
  have h : r < 2^r := Nat.lt_pow_self (by decide)
  omega

/-- A fibbinary product transfers unbounded dyadic visits from one factor to the other. -/
theorem transfer_dyadic_visits (d e : ℕ) (he : 0 < e) (hfit : Fibbinary (e*d))
    (hclass : ∀ B : ℕ, ∃ k : ℕ, B < 2^k*d ∧ (∃ i : ℕ, a (i+1) = 2^k*d)) (B : ℕ) :
    ∃ k : ℕ, B < 2^k*e ∧ (∃ i : ℕ, a (i+1) = 2^k*e) := by
  have hb : B < 2^B := Nat.lt_pow_self (by decide)
  refine ⟨B, hb.trans_le ?_, visited_of_unbounded_dyadic_class d _ (by positivity) ?_ hclass⟩
  · simpa using Nat.mul_le_mul_left (2^B) he
  · rw [Nat.mul_assoc]
    exact (fibbinary_two_pow_mul_iff B (e*d)).mpr hfit

/-- Unbounded visits to shifts of odd `d` force a visit to every `d*(2^r-1)`, for `r ≥ 2`. -/
theorem visited_mersenne_multiple (d r : ℕ) (hd : Odd d) (hr : 2 ≤ r)
    (hclass : ∀ B : ℕ, ∃ k : ℕ, B < 2^k*d ∧ (∃ i : ℕ, a (i+1) = 2^k*d)) :
    (∃ i : ℕ, a (i+1) = (2^r-1)*d) := by
  have hdpos : 0 < d := by obtain ⟨k, hk⟩ := hd; omega
  apply visited_of_frequent_neighbors _ (Nat.mul_pos (mersenne_pos r hr) hdpos)
  intro B
  obtain ⟨h, hh, hf, hm⟩ := large_repunit_quotient d r B hd hr
  exact ⟨h, hh, visited_of_unbounded_dyadic_class d h (by omega)
    (by simpa only [Nat.mul_comm d] using hf) hclass, hm⟩

/-- Unbounded visits to shifts of a single Mersenne number suffice for unbounded
visits to actual fibbinary terms. The dyadic-visit hypothesis is left open. -/
theorem fibbinary_visits_of_recurrent_mersenne (r : ℕ) (hr : 2 ≤ r)
    (hclass : ∀ B : ℕ, ∃ k : ℕ, B < 2^k*(2^r-1) ∧ (∃ i : ℕ, a (i+1) = 2^k*(2^r-1))) :
    (∀ B : ℕ, ∃ x, B < x ∧ (∃ i : ℕ, a (i+1) = x) ∧ Fibbinary x) := by
  intro B
  let M := 2^r-1
  have hM : 0 < M := mersenne_pos r hr
  obtain ⟨e, he, ho, hfit⟩ := arbitrarily_large_odd_partners M hM B
  have htransfer := transfer_dyadic_visits M e (by omega) hfit hclass
  refine ⟨M*e, he.trans_le ?_, visited_mersenne_multiple e r ho hr htransfer, ?_⟩
  · simpa using Nat.mul_le_mul_right e hM
  · simpa only [Nat.mul_comm M] using hfit

/-- There are arbitrarily large odd fibbinary integers whose products by 9
are also fibbinary. The separated binary blocks are copies of 1001. -/
private theorem separated_nines (B : ℕ) :
    ∃ d : ℕ, B < d ∧ Odd d ∧ Fibbinary d ∧ Fibbinary (9*d) := by
  let d := 1 + 2^(B+5)
  have hg : B+5 < 2^(B+5) := Nat.lt_pow_self (by decide)
  have h1 : Fibbinary 1 := by unfold Fibbinary; decide
  have h9 : Fibbinary 9 := by unfold Fibbinary; decide
  refine ⟨d, by dsimp [d]; omega, ?_, ?_, ?_⟩
  · refine ⟨2^(B+4), ?_⟩
    dsimp [d]
    rw [show B+5 = (B+4)+1 by omega, pow_succ]
    omega
  · simpa [d, Nat.add_assoc] using (fibbinary_one_add_two_pow_mul_iff (B+3) 1).2 h1
  · have inner := (fibbinary_one_add_two_pow_mul_iff B 9).2 h9
    have outer := (fibbinary_one_add_two_pow_mul_iff 1 (1 + 2^(B+2)*9)).2 inner
    have he : 9*d = 1 + 2^(1+2)*(1 + 2^(B+2)*9) := by
      dsimp [d]
      rw [show B+5 = (B+2)+3 by omega, pow_add (2 : ℕ) (B+2) 3]
      ring
    rw [he]
    exact outer

/-- Every positive multiple of 3 of the form 3·2^(s+2) is forced by
recurrence of fibbinary terms. -/
theorem threes_of_fibbinary_visits (h : (∀ B : ℕ, ∃ x, B < x ∧ (∃ i : ℕ, a (i+1) = x) ∧ Fibbinary x)) (s : ℕ) :
    (∃ i : ℕ, a (i+1) = 2^(s+2)*3) := by
  apply visited_of_frequent_neighbors _ (by positivity)
  intro B
  obtain ⟨d, hd, ho, hf, hn⟩ := separated_nines B
  have shifts (C : ℕ) : ∃ k : ℕ, C < 2^k*d ∧ (∃ i : ℕ, a (i+1) = 2^k*d) := by
    have hp : C < 2^C := Nat.lt_pow_self (by decide)
    have hle := Nat.mul_le_mul_left (2^C) (by omega : 1 ≤ d)
    refine ⟨C, hp.trans_le (by simpa using hle), ?_⟩
    exact fibbinary_visits_iff_coverage.mp h _ (Nat.mul_pos (by positivity) (by omega))
      ((fibbinary_two_pow_mul_iff C d).2 hf)
  have hv : (∃ i : ℕ, a (i+1) = 3*d) := visited_mersenne_multiple d 2 ho (by decide) shifts
  refine ⟨3*d, by omega, hv, ?_⟩
  rw [mul_assoc, fibbinary_one_add_two_pow_mul_iff]
  simpa only [← Nat.mul_assoc] using hn

/-- Infinitely many visits to numbers with odd part 3, infinitely many
fibbinary visits, and coverage of the powers of two from 4 are equivalent. -/
theorem fibbinary_visits_iff_unbounded_threes :
    (∀ B : ℕ, ∃ x, B < x ∧ (∃ i : ℕ, a (i+1) = x) ∧ Fibbinary x) ↔
      ∀ B : ℕ, ∃ k : ℕ, B < 2^k*3 ∧ (∃ i : ℕ, a (i+1) = 2^k*3) := by
  constructor
  · intro h B
    have hp : B+2 < 2^(B+2) := Nat.lt_pow_self (by decide)
    exact ⟨B+2, by omega, threes_of_fibbinary_visits h B⟩
  · exact fibbinary_visits_of_recurrent_mersenne 2 (by decide)

/-- The power-of-two subproblem stated directly in terms of the odd part 3. -/
theorem powers_iff_unbounded_threes :
    (∀ s : ℕ, (∃ i : ℕ, a (i+1) = 2^(s+2))) ↔
      ∀ B : ℕ, ∃ k : ℕ, B < 2^k*3 ∧ (∃ i : ℕ, a (i+1) = 2^k*3) :=
  fibbinary_visits_iff_powers.symm.trans fibbinary_visits_iff_unbounded_threes

/-- Arbitrarily large numbers with odd part three occur in the walk. -/
def H1 : Prop :=
  ∀ B : ℕ, ∃ k : ℕ, B < 2^k*3 ∧ ∃ i : ℕ, a (i+1) = 2^k*3

/-- Check one odd number per remaining connected component: its least vertex. -/
def H2 : Prop := ∀ d : ℕ, 3 < d → Odd d →
  (∀ e : ℕ, Odd e →
    Relation.ReflTransGen (fun u v : ℕ => Odd u ∧ Odd v ∧ Fibbinary (u*v)) e d → d ≤ e) →
  ∀ B : ℕ, ∃ k : ℕ, B < 2^k*d ∧ ∃ i : ℕ, a (i+1) = 2^k*d

theorem recurrence_along_path {u v : ℕ} (p : Relation.ReflTransGen (fun u v : ℕ => Odd u ∧ Odd v ∧ Fibbinary (u*v)) u v)
    (hu : (∀ B : ℕ, ∃ k : ℕ, B < 2^k*u ∧ (∃ i : ℕ, a (i+1) = 2^k*u))) : (∀ B : ℕ, ∃ k : ℕ, B < 2^k*v ∧ (∃ i : ℕ, a (i+1) = 2^k*v)) := by
  induction p with
  | refl => exact hu
  | tail _ edge ih =>
    obtain ⟨_, hov, hf⟩ := edge
    apply transfer_dyadic_visits _ _ _ _ ih
    · obtain ⟨k, hk⟩ := hov; omega
    · simpa only [Nat.mul_comm] using hf

private theorem all_odd_classes (h1 : H1) (h2 : H2) (v : ℕ) (hv : Odd v) :
    (∀ B : ℕ, ∃ k : ℕ, B < 2^k*v ∧ (∃ i : ℕ, a (i+1) = 2^k*v)) := by
  classical
  let canReach := fun m : ℕ => Odd m ∧ Relation.ReflTransGen (fun u v : ℕ => Odd u ∧ Odd v ∧ Fibbinary (u*v)) m v
  have existsRoot : ∃ m : ℕ, canReach m := ⟨v, hv, .refl⟩
  let root := Nat.find existsRoot
  have hroot : canReach root := Nat.find_spec existsRoot
  have least (e : ℕ) (he : Odd e) (p : Relation.ReflTransGen (fun u v : ℕ => Odd u ∧ Odd v ∧ Fibbinary (u*v)) e root) : root ≤ e :=
    Nat.find_min' existsRoot ⟨he, p.trans hroot.2⟩
  apply recurrence_along_path hroot.2
  by_cases big : 3 < root
  · exact h2 root big hroot.1 least
  · obtain ⟨j, hj⟩ := hroot.1
    rcases (show root = 1 ∨ root = 3 by omega) with h | h
    · rw [h]
      intro B
      have hp : B+2 < 2^(B+2) := Nat.lt_pow_self (by decide)
      have fibVisits := fibbinary_visits_iff_unbounded_threes.mpr h1
      refine ⟨B+2, by simpa using (show B < 2^(B+2) by omega), ?_⟩
      simpa using powers_of_fibbinary_visits fibVisits B
    · exact h ▸ h1

private theorem classes_of_surjective
    (s : Set.SurjOn a {n : ℕ | 1 ≤ n} {m : ℕ | 1 ≤ m}) (d : ℕ) (hd : 0 < d) :
    (∀ B : ℕ, ∃ k : ℕ, B < 2^k*d ∧ (∃ i : ℕ, a (i+1) = 2^k*d)) := by
  intro B
  have hp : B < 2^B := Nat.lt_pow_self (by decide)
  have hle : 2^B ≤ 2^B*d := by simpa using Nat.mul_le_mul_left (2^B) hd
  obtain ⟨i, hi, he⟩ := s (show 2^B*d ∈ {m : ℕ | 1 ≤ m} from Nat.mul_pos (by positivity) hd)
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show i ≠ 0 from by change 1 ≤ i at hi; omega)
  exact ⟨B, hp.trans_le hle, k, he⟩

/-- The conditions are necessary as well as sufficient. -/
theorem conditions_of_surjective
    (s : Set.SurjOn a {n : ℕ | 1 ≤ n} {m : ℕ | 1 ≤ m}) : H1 ∧ H2 := by
  exact ⟨classes_of_surjective s 3 (by decide), fun d hd _ _ => classes_of_surjective s d (by omega)⟩

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a266121.main := by
  intro h1 h2
  refine ⟨?_, ?_, ?_⟩
  · intro i hi
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show i ≠ 0 from by change 1 ≤ i at hi; omega)
    change 1 ≤ a (j+1)
    rw [Walk.head_eq]
    exact (Walk.choices j).1
  · intro i hi j hj hij
    obtain ⟨b, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show i ≠ 0 from by change 1 ≤ i at hi; omega)
    obtain ⟨c, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show j ≠ 0 from by change 1 ≤ j at hj; omega)
    simp only [Walk.head_eq] at hij
    exact congrArg Nat.succ (Walk.head_inj hij)
  · intro m hm
    change 0 < m at hm
    obtain ⟨q, hq, hf⟩ := Walk.odd_block m hm
    obtain ⟨j, hj⟩ := visited_of_unbounded_dyadic_class q m hm
      (by simpa only [Nat.mul_comm m] using hf) (all_odd_classes h1 h2 q hq)
    exact ⟨j+1, Nat.succ_pos _, hj⟩

end OMA.R_oeis_a266121_R3
