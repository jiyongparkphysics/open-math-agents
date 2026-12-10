import Peeling

namespace MatchingPeeling

private theorem orbit_table :
    ∀ p : Fin 56, 23 ≤ p.val → p.val.Prime →
    ∀ a : Fin p.val, a.val ≠ 0 → a.val ≠ 1 →
    ∀ d : Fin 11, 1 ≤ d.val → ∃ j : Fin 11,
      10 < (a.val ^ j.val * d.val) % p.val := by
  set_option maxRecDepth 100000 in
  set_option maxHeartbeats 0 in
  decide +kernel

/-- Every nonempty subset of the ten positive digits has trivial multiplicative stabilizer. -/
theorem digit_stabilizer {p : ℕ} [Fact p.Prime] (hp : 23 ≤ p)
    {J : Finset ℕ} (nonempty : J.Nonempty) (digits : J ⊆ Finset.Icc 1 10)
    {a : ZMod p} (ha : a ≠ 0)
    (closed : ∀ d ∈ J, ∃ f ∈ J, a * (d : ZMod p) = (f : ZMod p)) : a = 1 := by
  classical
  let toField (i : J) : ZMod p := (i.val : ZMod p)
  have small (i : J) := Finset.mem_Icc.mp (digits i.property)
  have embed : Function.Injective toField := by
    intro i j eq
    apply Subtype.ext
    have h := congrArg ZMod.val eq
    change ((i.val : ZMod p)).val = ((j.val : ZMod p)).val at h
    rw [ZMod.val_natCast_of_lt (by have := small i; omega),
      ZMod.val_natCast_of_lt (by have := small j; omega)] at h
    exact h
  choose g hg using fun i : J => show ∃ b : J, a * toField i = toField b from by
    obtain ⟨e,he,eq⟩ := closed i.val i.property
    exact ⟨⟨e,he⟩,eq⟩
  have ginj : Function.Injective g := by
    intro i j q
    apply embed
    exact mul_left_cancel₀ ha ((hg i).trans ((congrArg toField q).trans (hg j).symm))
  let perm : Equiv.Perm J := Equiv.ofBijective g (Finite.injective_iff_bijective.mp ginj)
  have fixed : a * (∑ i : J, toField i) = ∑ i : J, toField i := by
    rw [Finset.mul_sum]
    calc
      _ = ∑ i : J, toField (perm i) := Finset.sum_congr rfl (fun i _ => hg i)
      _ = _ := Equiv.sum_comp perm toField
  by_contra hne
  have zero : (∑ i : J, toField i) = 0 := by
    rcases mul_eq_zero.mp (show (a-1) * (∑ i : J, toField i) = 0 by
      rw [sub_mul,one_mul,fixed,sub_self]) with h|h
    · exact (hne (sub_eq_zero.mp h)).elim
    · exact h
  have zero' : ((∑ i ∈ J, i : ℕ) : ZMod p) = 0 := by
    simpa [toField,Nat.cast_sum,Finset.sum_attach] using zero
  have dvd := (ZMod.natCast_eq_zero_iff _ _).mp zero'
  have pos : 0 < ∑ i ∈ J, i := Finset.sum_pos (fun i hi => (Finset.mem_Icc.mp (digits hi)).1) nonempty
  have bound : ∑ i ∈ J, i ≤ 55 := calc
    _ ≤ ∑ i ∈ Finset.Icc 1 10, i := Finset.sum_le_sum_of_subset_of_nonneg digits (by simp)
    _ = 55 := by decide
  have pbound := Nat.le_of_dvd pos dvd
  obtain ⟨d,hd⟩ := nonempty
  let start : J := ⟨d,hd⟩
  have iterate (n : ℕ) : ∃ c : J, a ^ n * toField start = toField c := by
    induction n with
    | zero => exact ⟨start,by simp⟩
    | succ n ih =>
      obtain ⟨c,hc⟩ := ih
      exact ⟨g c,by rw [pow_succ',mul_assoc,hc,hg]⟩
  have hv0 : a.val ≠ 0 := by simpa using ha
  have hv1 : a.val ≠ 1 := by
    intro h
    apply hne
    have q := ZMod.natCast_zmod_val a
    rw [h,Nat.cast_one] at q
    exact q.symm
  obtain ⟨j,hj⟩ := orbit_table ⟨p,by omega⟩ hp Fact.out ⟨a.val,a.val_lt⟩ hv0 hv1
    ⟨d,by have := small start; change 1 ≤ d ∧ d ≤ 10 at this; omega⟩ (small start).1
  obtain ⟨c,hc⟩ := iterate j.val
  have val := congrArg ZMod.val hc
  change (a ^ j.val * (d : ZMod p)).val = ((c.val : ZMod p)).val at val
  have cast : (((a.val ^ j.val * d : ℕ) : ZMod p)) = a ^ j.val * (d : ZMod p) := by simp
  rw [← cast,ZMod.val_natCast,ZMod.val_natCast_of_lt (by have := small c; omega)] at val
  change 10 < (a.val ^ j.val * d) % p at hj
  rw [val] at hj
  have := (small c).2
  omega

end MatchingPeeling
