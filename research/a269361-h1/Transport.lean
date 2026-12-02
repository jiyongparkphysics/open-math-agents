import Family

/-! Odd scaling of paths for the product graph of OEIS A269361. -/
namespace A269361Descent
open OMA.S_oeis_a269361 A269361

abbrev Edge (u v : ℕ) : Prop := 0 < v ∧ IsFibbinary (u*v)
abbrev Path := Relation.ReflTransGen Edge

/-- One spare zero between two legal binary blocks prevents a boundary collision. -/
theorem separated {lo hi s : ℕ} (hlo : IsFibbinary lo) (hhi : IsFibbinary hi)
    (hsize : lo < 2^s) : IsFibbinary (2^(s+1)*hi + lo) := by
  have hlt : lo < 2^(s+1) :=
    hsize.trans_le (Nat.pow_le_pow_right (by decide) (by omega))
  intro i
  simp only [Nat.testBit_two_pow_mul_add _ hlt]
  rcases lt_trichotomy i s with h | h | h
  · simpa only [if_pos (show i < s+1 by omega), if_pos (show i+1 < s+1 by omega)] using hlo i
  · subst i
    simp [Nat.testBit_lt_two_pow hsize]
  · simpa only [if_neg (show ¬ i < s+1 by omega), if_neg (show ¬ i+1 < s+1 by omega),
      show i+1-(s+1) = i-(s+1)+1 by omega] using hhi (i-(s+1))

private theorem copies {x s : ℕ} (hf : IsFibbinary x) (hs : x < 2^s) (n : ℕ) :
    IsFibbinary (repunit (s+1) n * x) := by
  induction n with
  | zero => intro i; simp [repunit]
  | succ n ih =>
    simpa only [repunit, add_mul, one_mul, mul_assoc] using separated hf ih hs

/-- Multiplying both ends of a two-edge path by any odd number still leaves a
two-edge path. The intermediate vertex can change. -/
theorem lift_bridge {u t v d : ℕ} (hd : Odd d) (_hu : 0 < u)
    (hut : Edge u t) (htv : Edge t v) :
    ∃ w, Edge (d*u) w ∧ Edge w (d*v) := by
  let s := max (u*t) (t*v)
  have bound := Nat.lt_pow_self (n := s) (by decide : 1 < 2)
  obtain ⟨n, hn, q, hq⟩ := odd_dvd_repunit (s+1) d hd
  have hqpos : 0 < q := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    have hp : 0 < repunit (s+1) (k+1) := by simp [repunit]
    rw [hq] at hp
    exact Nat.pos_of_mul_pos_left hp
  have left := copies hut.2 ((le_max_left _ _).trans_lt bound) n
  have right := copies htv.2 ((le_max_right _ _).trans_lt bound) n
  rw [hq] at left right
  refine ⟨t*q, ⟨Nat.mul_pos hut.1 hqpos, ?_⟩, ⟨Nat.mul_pos hd.pos htv.1, ?_⟩⟩
  · simpa only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using left
  · simpa only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using right

/-- Every path from 1 lifts to a path from an odd factor d to d times the endpoint. -/
theorem scale_root_path {d y : ℕ} (hd : Odd d) (h : Path 1 y) : Path d (d*y) := by
  have one : Edge 1 1 := ⟨by decide, FibGraph.fibOfMask (by decide)⟩
  suffices result : 0 < y ∧ Path d (d*y) ∧ ∀ z, Edge y z → Path d (d*z) from result.2.1
  induction h with
  | refl =>
    refine ⟨by decide, by simpa only [Nat.mul_one] using (Relation.ReflTransGen.refl : Path d d),
      fun z hz => ?_⟩
    obtain ⟨w,hw,he⟩ := lift_bridge hd (by decide) one hz
    simpa only [Nat.mul_one] using (Relation.ReflTransGen.single hw).tail he
  | tail _ he ih =>
    refine ⟨he.1, ih.2.2 _ he, fun z hz => ?_⟩
    obtain ⟨w,hw,he'⟩ := lift_bridge hd ih.1 he hz
    exact (ih.2.1.tail hw).tail he'

end A269361Descent
