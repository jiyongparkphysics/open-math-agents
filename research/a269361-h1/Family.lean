import OMAReductions.R_oeis_a269361_R1

namespace A269361

open OMA.S_oeis_a269361 FibGraph

/-- A string of `n` ones at binary positions `0,p,...,(n-1)*p`. -/
def repunit (p : ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => 2^p * repunit p n + 1

private theorem repunit_add (p i j : ℕ) :
    repunit p (i+j) = repunit p i + (2^p)^i * repunit p j := by
  induction i with
  | zero => simp [repunit]
  | succ i ih => rw [Nat.succ_add, repunit, repunit, ih, pow_succ]; ring

theorem repunit_geom (p n : ℕ) :
    (2^p-1) * repunit p n + 1 = (2^p)^n := by
  induction n with
  | zero => simp [repunit]
  | succ n ih =>
    rw [repunit, pow_succ, ← ih]
    obtain ⟨w,hw⟩ := Nat.exists_eq_succ_of_ne_zero (by positivity : (2:ℕ)^p ≠ 0)
    rw [hw, Nat.succ_sub_one, Nat.succ_eq_add_one]
    ring

theorem repunit_fib (p n : ℕ) (hp : 2 ≤ p) : IsFibbinary (repunit p n) := by
  induction n with
  | zero => intro i; simp [repunit]
  | succ n ih =>
    obtain ⟨s,hp⟩ := Nat.exists_eq_add_of_le hp
    let x := 2^s * repunit p n
    have hx : IsFibbinary x := (fibShift s _).mpr ih
    have step : repunit p (n+1) = Nat.bit true (Nat.bit false x) := by
      rw [repunit, show 2^p = 4*2^s by rw [hp, pow_add]; norm_num]
      simp [x,Nat.bit]; ring
    apply fibOfMask
    have e (v : ℕ) : 2*v = Nat.bit false v := by simp [Nat.bit,two_mul]
    rw [step, e (Nat.bit true (Nat.bit false x)), Nat.land_bit, Nat.land_bit]
    simpa [Nat.bit_false] using maskOfFib hx

theorem odd_dvd_repunit (p M : ℕ) (hM : Odd M) :
    ∃ n : ℕ, 0 < n ∧ M ∣ repunit p n := by
  obtain ⟨i,j,hij,he⟩ := (Set.finite_Iio M).exists_lt_map_eq_of_forall_mem
    (f := fun k : ℕ => repunit p k % M) (fun _ => Nat.mod_lt _ hM.pos)
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_lt hij
  have hh : repunit p i ≡ repunit p (i+(k+1)) [MOD M] := by
    simpa [Nat.ModEq, Nat.add_assoc] using he
  rw [repunit_add] at hh
  have dv := hh.dvd'
  simp only [Nat.add_sub_cancel_left] at dv
  exact ⟨k+1, by omega, ((hM.coprime_two_right.pow_right p).pow_right i).dvd_of_dvd_mul_left dv⟩

/-- Multiplying any odd cofactor by either of two Mersenne numbers gives vertices
with a common neighbor. The products across the two edges are repunits in bases
`2^p` and `2^q`, respectively. -/
theorem common_mersenne_neighbor (u p q : ℕ) (hu : Odd u) (hp : 2 ≤ p) (hq : 2 ≤ q) :
    ∃ h : ℕ, 0 < h ∧ IsFibbinary (((2^q-1)*u)*h) ∧ IsFibbinary (((2^p-1)*u)*h) := by
  let M := (2^q-1)*u
  have hqodd : Odd ((2:ℕ)^q-1) := by
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : q ≠ 0)
    rw [pow_succ]
    exact Nat.odd_iff.mpr (by have := Nat.two_pow_pos j; omega)
  obtain ⟨n,hn,hd⟩ := odd_dvd_repunit p M (hqodd.mul hu)
  have multiple (k : ℕ) : M ∣ repunit p (n*k) := by
    induction k with
    | zero => simp [repunit]
    | succ k ih => rw [Nat.mul_succ, repunit_add]; exact dvd_add ih (dvd_mul_of_dvd_right hd _)
  obtain ⟨h,hh⟩ := multiple q
  have hN : 0 < n*q := Nat.mul_pos hn (by omega)
  have hpos : 0 < h := by
    by_contra! hzero
    obtain ⟨j,hj⟩ := Nat.exists_eq_succ_of_ne_zero hN.ne'
    simp [hj, repunit, show h=0 by omega] at hh
  have heq : (2^p)^(n*q) = (2^q)^(n*p) := by rw [← pow_mul, ← pow_mul]; congr 1; ring
  have cross := (repunit_geom p (n*q)).trans (heq.trans (repunit_geom q (n*p)).symm)
  have cross' : (2^q-1) * (((2^p-1)*u)*h) = (2^q-1)*repunit q (n*p) := by
    have e := Nat.add_right_cancel cross
    rw [hh] at e
    simpa only [M, mul_assoc, mul_left_comm, mul_comm] using e
  have hbase : 0 < (2:ℕ)^q-1 := by have := Nat.lt_two_pow_self (n := q); omega
  have eq := Nat.eq_of_mul_eq_mul_left hbase cross'
  refine ⟨h, hpos, ?_, ?_⟩
  · change IsFibbinary (M*h)
    rw [← hh]
    exact repunit_fib p (n*q) hp
  · rw [eq]
    exact repunit_fib q (n*p) hq

/-- Every admissible `y` with a factor `2^p-1`, `p ≥ 3`, satisfies the descent
conclusion of R1.H1. Replacing this factor by `3` gives a smaller vertex two edges away. -/
theorem descent_of_mersenne_dvd (y p : ℕ) (hp : 3 ≤ p) (hy : y % 4 = 1)
    (hdiv : 2^p-1 ∣ y) :
    ∃ z : ℕ, 0 < z ∧ z < y ∧ oddPart z % 4 = 1 ∧
      Relation.ReflTransGen (fun u v : ℕ => 0 < v ∧ IsFibbinary (u*v)) z y := by
  obtain ⟨u,rfl⟩ := hdiv
  have hyodd : Odd ((2^p-1)*u) := Nat.odd_iff.mpr (by omega)
  have hu := Nat.odd_mul.mp hyodd |>.2
  obtain ⟨h,hpos,h₁,h₂⟩ := common_mersenne_neighbor u p 2 hu (by omega) (by decide)
  change IsFibbinary ((3*u)*h) at h₁
  have h₃ : 0 < 3*u := Nat.mul_pos (by decide) hu.pos
  have hclass : oddPart ((2^p-1)*u) % 4 = 1 := by
    rw [show oddPart ((2^p-1)*u) = (2^p-1)*u by simpa using oddPartSplit 0 hyodd]
    exact hy
  have hclassH := edgePreserves hyodd.pos hclass (show 0 < h ∧ IsFibbinary (((2^p-1)*u)*h) from ⟨hpos,h₂⟩)
  have hclassZ := edgePreserves hpos hclassH (show 0 < 3*u ∧ IsFibbinary (h*(3*u)) from
    ⟨h₃, by simpa only [Nat.mul_comm h] using h₁⟩)
  have hpow := Nat.pow_le_pow_right (by decide : 0 < 2) hp
  refine ⟨3*u,h₃,Nat.mul_lt_mul_of_pos_right (by omega) hu.pos,hclassZ,?_⟩
  exact (Relation.ReflTransGen.single ⟨hpos,h₁⟩).tail
    ⟨hyodd.pos, by simpa only [Nat.mul_comm h] using h₂⟩

end A269361
