import OMAReductions.R_oeis_a138004_R1
import Mathlib.Data.Fin.Basic
import Mathlib.FieldTheory.Finite.Basic

/-! # A width divisor of every common binary Ducci cycle length
On odd rings the zero-sum rows are periodic. A row with a single zero is
invariant under reflection and has full spatial period. Reflection conjugates
the update to its composition with a shift, which forces the time period of
this row to be a spatial period as well.
-/

namespace DucciWidthObstruction
open Function OMA.S_oeis_a138004
open Fin.NatCast
open scoped BigOperators

private abbrev Row (k : ℕ) := Fin k → ZMod 2

private theorem kernel_constant {k : ℕ} [NeZero k] (x : Row k)
    (hx : ducci x = 0) (i : Fin k) : x i = x 0 := by
  cases k with
  | zero => exact Fin.elim0 i
  | succ n =>
    induction i using Fin.induction with
    | zero => rfl
    | succ j ih =>
      have he := congrFun hx j.castSucc
      change x j.castSucc + x (finRotate (n+1) j.castSucc) = 0 at he
      have hr : finRotate (n+1) j.castSucc = j.succ := finRotate_of_lt j.isLt
      rw [hr] at he
      have hsame : x j.succ = x j.castSucc := by
        rw [← CharTwo.neg_eq (x j.castSucc)]
        exact eq_neg_of_add_eq_zero_right he
      exact hsame.trans ih

private theorem sum_ducci {k : ℕ} (x : Row k) : ∑ i, ducci x i = 0 := by
  simp only [ducci, Finset.sum_add_distrib, Equiv.sum_comp (finRotate k) x]
  exact CharTwo.add_self_eq_zero _

private abbrev EvenRow (k : ℕ) := {x : Row k // ∑ i, x i = 0}

private def evenStep {k : ℕ} (x : EvenRow k) : EvenRow k :=
  ⟨ducci x.1, sum_ducci x.1⟩

private theorem evenStep_injective {k : ℕ} [NeZero k] (hk : Odd k) :
    Injective (@evenStep k) := by
  intro x y he
  have hd : ducci (x.1 - y.1) = 0 := by
    funext i
    have hh := congrArg (fun t : EvenRow k => t.1 i) he
    change x.1 i + x.1 (finRotate k i) = y.1 i + y.1 (finRotate k i) at hh
    change (x.1 i - y.1 i) + (x.1 (finRotate k i) - y.1 (finRotate k i)) = 0
    calc
      _ = (x.1 i + x.1 (finRotate k i)) - (y.1 i + y.1 (finRotate k i)) := by abel
      _ = 0 := sub_eq_zero.mpr hh
  have hc := kernel_constant (x.1 - y.1) hd
  have hs : ∑ i : Fin k, (x.1 - y.1) i = 0 := by
    simp [Pi.sub_apply, Finset.sum_sub_distrib, x.property, y.property]
  simp_rw [hc] at hs
  have hk1 : (k : ZMod 2) = 1 := hk.natCast_zmod_two
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    hk1, one_mul] at hs
  apply Subtype.ext
  funext i
  exact sub_eq_zero.mp ((hc i).trans hs)

theorem periodic_of_sum_zero {k : ℕ} [NeZero k] (hk : Odd k) (x : Row k)
    (hx : ∑ i, x i = 0) : x ∈ periodicPts ducci := by
  let a : EvenRow k := ⟨x, hx⟩
  have sc : Semiconj (fun b : EvenRow k => b.1) evenStep ducci := fun _ => rfl
  exact sc.mapsTo_periodicPts ((evenStep_injective hk).mem_periodicPts a)

private def back {k : ℕ} [NeZero k] (x : Row k) (i : Fin k) := x (i-1)
private def reflect {k : ℕ} [NeZero k] (x : Row k) (i : Fin k) := x (-i)

private theorem back_commutes {k : ℕ} [NeZero k] : Function.Commute (@back k _) ducci := by
  intro x
  funext i
  simp [back, ducci, finRotate_apply]

private theorem reflection_conjugates {k : ℕ} [NeZero k] :
    Semiconj (@reflect k _) ducci (back ∘ ducci) := by
  intro x
  funext i
  simp [reflect, back, ducci, finRotate_apply, sub_eq_add_neg, add_comm]

private theorem back_iterate {k : ℕ} [NeZero k] (n : ℕ) (x : Row k) (i : Fin k) :
    back^[n] x i = x (i - (n : Fin k)) := by
  induction n generalizing i with
  | zero => simp
  | succ n ih =>
    rw [iterate_succ_apply']
    change back^[n] x (i-1) = _
    rw [ih, Nat.cast_succ]
    congr 1
    abel

theorem width_dvd_common_length {k m : ℕ} (hk : Odd k) (hk1 : 1 < k)
    (hu : nontrivialCycleLengths k = {m}) : k ∣ m := by
  let : NeZero k := ⟨by omega⟩
  let x : Row k := fun i => 1 + if i = 0 then 1 else 0
  have xzero (i : Fin k) : x i = 0 ↔ i = 0 := by
    by_cases hi : i = 0 <;> simp [x, hi, CharTwo.add_self_eq_zero]
  have rfix : reflect x = x := by
    funext i
    simp [reflect, x]
  have xne : x ≠ 0 := by
    intro hh
    let j : Fin k := ⟨1, hk1⟩
    have h := congrArg Fin.val ((xzero j).mp (congrFun hh j))
    simp [j] at h
  have xsum : ∑ i, x i = 0 := by
    simp [x, Finset.sum_add_distrib, hk.natCast_zmod_two, CharTwo.add_self_eq_zero]
  have hx := periodic_of_sum_zero hk x xsum
  have hmem : minimalPeriod ducci x ∈ nontrivialCycleLengths k := ⟨x, xne, hx, rfl⟩
  rw [hu] at hmem
  have htime : ducci^[m] x = x := (Set.mem_singleton_iff.mp hmem) ▸ iterate_minimalPeriod
  have h := (reflection_conjugates.iterate_right m) x
  rw [htime, rfix, back_commutes.comp_iterate, comp_apply, htime] at h
  have h0 := congrFun h (0 : Fin k)
  rw [back_iterate] at h0
  have hcast : (0 : Fin k) - (m : Fin k) = 0 :=
    (xzero _).mp (h0.symm.trans ((xzero 0).2 rfl))
  exact Fin.natCast_eq_zero.mp (by simpa using hcast)

/-- The width-three orbit from 011 repeats after three updates. It embeds in
each higher multiple of three, so a common length there would divide three. -/
theorem width_dvd_three {k m : ℕ} (hk : Odd k) (hk1 : 1 < k)
    (h3 : 3 ∣ k) (hu : nontrivialCycleLengths k = {m}) : k ∣ 3 := by
  let x : Row 3 := fun i => if i = 0 then 0 else 1
  have hx : x ≠ 0 := by
    intro hh
    have h := congrFun hh (1 : Fin 3)
    norm_num [x] at h
  have hper : IsPeriodicPt ducci 3 x := by
    decide +revert
  have hm : minimalPeriod ducci x ∈ nontrivialCycleLengths 3 :=
    ⟨x, hx, mk_mem_periodicPts (by decide : 0 < 3) hper, rfl⟩
  rw [ducci_uniform_descends hk (by decide : 1 < 3) h3 hu] at hm
  exact (width_dvd_common_length hk hk1 hu).trans
    ((Set.mem_singleton_iff.mp hm) ▸ isPeriodicPt_iff_minimalPeriod_dvd.mp hper)

theorem exclude_proper_multiples_of_three {k : ℕ} (hk : Odd k) (hgt : 3 < k)
    (h3 : 3 ∣ k) : ¬ ∃ m : ℕ, nontrivialCycleLengths k = {m} := by
  rintro ⟨m, hm⟩
  have := Nat.le_of_dvd (by decide : 0 < 3) (width_dvd_three hk (by omega) h3 hm)
  omega

/-- The characteristic-two binomial identity for the binary nearest-neighbor update. -/
theorem ducci_iterate_pow_two {d : ℕ} [NeZero d] (r : ℕ) (x : Row d) (i : Fin d) :
    ducci^[(2:ℕ)^r] x i = x i + x (i + (((2:ℕ)^r : ℕ) : Fin d)) := by
  induction r generalizing x i with
  | zero => simp [ducci, finRotate_apply]
  | succ r ih =>
    simp only [pow_succ, Nat.mul_two, iterate_add_apply, ih, Nat.cast_add]
    simp only [← add_assoc, CharTwo.add_cancel_right]

/-- If 2^r is 1 modulo the width, updating 2^r times equals updating once.
Consequently every periodic row returns after 2^r-1 updates. -/
theorem return_of_width_dvd {d : ℕ} [NeZero d] (r : ℕ) (hdiv : d ∣ 2^r-1)
    {x : Row d} (hx : x ∈ periodicPts ducci) : IsPeriodicPt ducci (2^r-1) x := by
  have hpos : 0 < (2:ℕ)^r := Nat.pow_pos (by decide)
  have he : (2:ℕ)^r - 1 + 1 = 2^r := by omega
  have hcast : (((2:ℕ)^r : ℕ) : Fin d) = 1 := by
    calc
      _ = (((2^r-1+1 : ℕ) : ℕ) : Fin d) := congrArg _ he.symm
      _ = 1 := by rw [Nat.cast_add, Fin.natCast_eq_zero.mpr hdiv]; simp
  have hf (z : Row d) : ducci^[(2:ℕ)^r] z = ducci z := by
    funext i
    rw [ducci_iterate_pow_two, hcast]
    simp [ducci, finRotate_apply]
  obtain ⟨n, hn, hp⟩ := hx
  cases n with
  | zero => omega
  | succ n =>
    change ducci^[n+1] x = x at hp
    rw [iterate_succ_apply'] at hp
    let z := ducci^[n] x
    change ducci z = x at hp
    change ducci^[2^r-1] x = x
    calc
      _ = ducci^[2^r-1] (ducci z) := congrArg _ hp.symm
      _ = ducci^[(2:ℕ)^r] z := by rw [← iterate_succ_apply, Nat.succ_eq_add_one, he]
      _ = x := (hf z).trans hp

/-- Every divisor d>1 of a uniform odd width imposes a congruence on the
whole width: if 2^r is 1 modulo d, it must also be 1 modulo k. -/
private theorem width_dvd_of_divisor_return {k m d e : ℕ} (hk : Odd k) (hk1 : 1 < k)
    (hd : 1 < d) (hdk : d ∣ k) (hu : nontrivialCycleLengths k = {m})
    (hf : ∀ x : Row d, x ∈ periodicPts ducci → IsPeriodicPt ducci e x) :
    k ∣ e := by
  obtain ⟨n, hn⟩ := ducci_lengths_nonempty (hk.of_dvd_nat hdk) hd
  have hn' := hn
  rw [ducci_uniform_descends hk hd hdk hu] at hn'
  obtain ⟨x, _, hx, he⟩ := hn
  have hnm : n = m := Set.mem_singleton_iff.mp hn'
  have hp := isPeriodicPt_iff_minimalPeriod_dvd.mp (hf x hx)
  rw [he, hnm] at hp
  exact (width_dvd_common_length hk hk1 hu).trans hp

theorem width_dvd_mersenne_of_divisor {k m d r : ℕ} (hk : Odd k) (hk1 : 1 < k)
    (hd : 1 < d) (hdk : d ∣ k) (hdr : d ∣ 2^r-1) (hu : nontrivialCycleLengths k = {m}) :
    k ∣ 2^r-1 := by
  let : NeZero d := ⟨by omega⟩
  exact width_dvd_of_divisor_return hk hk1 hd hdk hu (fun _ => return_of_width_dvd r hdr)

theorem exclude_proper_mersenne_multiples {k r : ℕ} (hk : Odd k)
    (hd : 1 < 2^r-1) (hlt : 2^r-1 < k) (hdiv : 2^r-1 ∣ k) :
    ¬ ∃ m : ℕ, nontrivialCycleLengths k = {m} := by
  rintro ⟨m, hm⟩
  have h := width_dvd_mersenne_of_divisor (r := r) hk (by omega) hd hdiv dvd_rfl hm
  have := Nat.le_of_dvd (by omega) h
  omega

theorem return_of_width_dvd_plus {d : ℕ} [NeZero d] (r : ℕ) (hdiv : d ∣ 2^r+1)
    {x : Row d} (hx : x ∈ periodicPts ducci) : IsPeriodicPt ducci ((2^r-1)*d) x := by
  have hpos : 0 < (2:ℕ)^r := Nat.pow_pos (by decide)
  have he : (2:ℕ)^r - 1 + 1 = 2^r := by omega
  have hcast : (((2:ℕ)^r : ℕ) : Fin d) = -1 := by
    apply eq_neg_of_add_eq_zero_left
    simpa only [Nat.cast_add, Nat.cast_one] using Fin.natCast_eq_zero.mpr hdiv
  have hf (z : Row d) : ducci^[(2:ℕ)^r] z = back (ducci z) := by
    funext i
    rw [ducci_iterate_pow_two, hcast]
    simp [ducci, back, finRotate_apply, sub_eq_add_neg, add_comm]
  obtain ⟨n, hn, hp⟩ := hx
  cases n with
  | zero => omega
  | succ n =>
    change ducci^[n+1] x = x at hp
    rw [iterate_succ_apply'] at hp
    let z := ducci^[n] x
    change ducci z = x at hp
    have hstep : ducci^[2^r-1] x = back x := calc
      _ = ducci^[2^r-1] (ducci z) := congrArg _ hp.symm
      _ = ducci^[(2:ℕ)^r] z := by rw [← iterate_succ_apply, Nat.succ_eq_add_one, he]
      _ = back x := (hf z).trans (congrArg back hp)
    change ducci^[((2:ℕ)^r-1)*d] x = x
    rw [iterate_mul]
    rw [(back_commutes.symm.iterate_left _).iterate_eq_of_map_eq d hstep]
    funext i
    simp [back_iterate]

theorem width_dvd_product_of_reciprocal {k m d r : ℕ} (hk : Odd k) (hk1 : 1 < k)
    (hd : 1 < d) (hdk : d ∣ k) (hdr : d ∣ 2^r+1) (hu : nontrivialCycleLengths k = {m}) :
    k ∣ (2^r-1)*d := by
  let : NeZero d := ⟨by omega⟩
  exact width_dvd_of_divisor_return hk hk1 hd hdk hu (fun _ => return_of_width_dvd_plus r hdr)

/-- At a uniform odd width no proper divisor greater than one admits a
power of two congruent to minus one. This includes all even-order prime
divisors: in a field, an element of order two must be minus one. -/
theorem equal_width_of_reciprocal {k m d r : ℕ} (hk : Odd k) (hk1 : 1 < k)
    (hd : 1 < d) (hdk : d ∣ k) (hdr : d ∣ 2^r+1) (hu : nontrivialCycleLengths k = {m}) :
    k = d := by
  have hcop : Nat.Coprime k (2^r-1) := by
    change Nat.gcd k (2^r-1) = 1
    have hgpos := Nat.gcd_pos_of_pos_left (2^r-1) (by omega : 0 < k)
    by_contra h
    have hg : 1 < Nat.gcd k (2^r-1) := by omega
    have he := width_dvd_mersenne_of_divisor hk hk1 hg (Nat.gcd_dvd_left ..)
      (Nat.gcd_dvd_right ..) hu
    have htwo := Nat.dvd_sub hdr (hdk.trans he)
    have hpos : 0 < (2:ℕ)^r := Nat.pow_pos (by decide)
    rw [show 2^r+1-(2^r-1) = 2 by omega] at htwo
    have hdle := Nat.le_of_dvd (by decide : 0 < 2) htwo
    obtain ⟨j, hj⟩ := hk.of_dvd_nat hdk
    omega
  exact Nat.dvd_antisymm (hcop.dvd_of_dvd_mul_left
    (width_dvd_product_of_reciprocal hk hk1 hd hdk hdr hu)) hdk

/-- Any qualifying square of an odd prime would have to be a base-two
Wieferich prime square. -/
theorem prime_square_requires_wieferich {p m : ℕ} (hp : Nat.Prime p) (ho : Odd p)
    (hu : nontrivialCycleLengths (p*p) = {m}) : p*p ∣ 2^(p-1)-1 := by
  have hf := Nat.ModEq.pow_totient ho.coprime_two_left
  rw [Nat.totient_prime hp] at hf
  have hdiv := (Nat.modEq_iff_dvd' (Nat.pow_pos (by decide : 0 < 2))).mp hf.symm
  exact width_dvd_mersenne_of_divisor (ho.mul ho)
    (hp.one_lt.trans_le (Nat.le_mul_of_pos_right _ hp.pos)) hp.one_lt (dvd_mul_right ..) hdiv hu

/-- A prime divisor where 2 has positive even multiplicative order must
be the entire width. The order is computed in the multiplicative monoid
of the prime field. -/
theorem equal_width_of_even_prime_order {k p m a : ℕ} (hk : Odd k) (hk1 : 1 < k)
    (hp : Nat.Prime p) (hpk : p ∣ k) (ha : 0 < a)
    (horder : orderOf (2 : ZMod p) = a*2) (hu : nontrivialCycleLengths k = {m}) :
    k = p := by
  let : Fact (Nat.Prime p) := ⟨hp⟩
  have hpow := pow_orderOf_eq_one (2 : ZMod p)
  rw [horder, pow_mul] at hpow
  have hneg : (2 : ZMod p)^a = -1 := by
    rcases sq_eq_one_iff.mp hpow with hone | hneg
    · have hdiv := orderOf_dvd_of_pow_eq_one hone
      rw [horder] at hdiv
      have := Nat.le_of_dvd ha hdiv
      omega
    · exact hneg
  apply equal_width_of_reciprocal (r := a) hk hk1 hp.one_lt hpk _ hu
  apply (ZMod.natCast_eq_zero_iff _ _).mp
  simp [hneg]

end DucciWidthObstruction

