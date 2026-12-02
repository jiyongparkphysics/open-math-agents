import OMAReductions.R_oeis_a015134_R1
import Mathlib

/-! Bartell's twelve orbit-count formulas for A015134 (2023).
Credit: @jiyongparkphysics. The official orbit count is due to @jsnider3;
@NOELOO6 split the two Bartell lists and Nutt's inequality. -/

open Function Finset

namespace FiveCount

noncomputable def cycleSet {α : Type*} [DecidableEq α] (f : α → α) (x : α) : Finset α :=
  (range (minimalPeriod f x)).image fun i => f^[i] x

private theorem cycleSet_eq {α : Type*} [DecidableEq α] (f : α → α) (x : α) :
    cycleSet f x = (periodicOrbit f x).toFinset := by
  ext z
  simp [cycleSet, periodicOrbit, eq_comm]

theorem cycleSet_card {α : Type*} [DecidableEq α] (f : α → α) (x : α) :
    (cycleSet f x).card = minimalPeriod f x := by
  unfold cycleSet
  rw [card_image_of_injOn, card_range]
  simpa using (iterate_injOn_Iio_minimalPeriod (f := f) (x := x))

theorem cycleSet_weight {α : Type*} [Fintype α] [DecidableEq α] (f : α → α)
    (hf : Injective f) :
    (((univ.image (cycleSet f)).card : ℕ) : ℚ) =
      ∑ x : α, (1 : ℚ) / minimalPeriod f x := by
  classical
  have per (x : α) : x ∈ periodicPts f := by
    rw [injective_iff_periodicPts_eq_univ.mp hf]; trivial
  have self (x : α) : x ∈ cycleSet f x :=
    mem_image.mpr ⟨0, mem_range.mpr (minimalPeriod_pos_of_mem_periodicPts (per x)), rfl⟩
  have same {x y : α} (hy : y ∈ cycleSet f x) : cycleSet f y = cycleSet f x := by
    obtain ⟨i,_,rfl⟩ := mem_image.mp hy
    simp only [cycleSet_eq, periodicOrbit_apply_iterate_eq (per x) i]
  let orbit := cycleSet f
  have fiber (x : α) : univ.filter (fun y => orbit y = orbit x) = orbit x := by
    ext y
    simp only [mem_filter, mem_univ, true_and]
    exact ⟨fun h => h ▸ self y, fun h => same h⟩
  calc
    _ = ∑ _c ∈ univ.image orbit, (1 : ℚ) := by simp [orbit]
    _ = ∑ c ∈ univ.image orbit, ∑ y ∈ univ.filter (fun y => orbit y = c),
          (1 : ℚ) / minimalPeriod f y := by
      apply sum_congr rfl
      intro c hc
      obtain ⟨x,_,rfl⟩ := mem_image.mp hc
      rw [fiber]
      have eqterm {y : α} (hy : y ∈ orbit x) : minimalPeriod f y = minimalPeriod f x := by
        simpa only [← cycleSet_card] using congrArg Finset.card (same hy)
      calc
        1 = (orbit x).card * ((1:ℚ) / minimalPeriod f x) := by
          have hp := minimalPeriod_pos_of_mem_periodicPts (per x)
          simp [orbit, cycleSet_card, ne_of_gt hp]
        _ = ∑ y ∈ orbit x, (1:ℚ) / minimalPeriod f y := by
          rw [← nsmul_eq_mul, ← sum_const]
          exact sum_congr rfl (fun y hy => by rw [eqterm hy])
    _ = _ := by
      exact sum_fiberwise_of_maps_to (fun x hx => mem_image_of_mem orbit hx) _
end FiveCount

open Function Finset OMA.S_oeis_a015134
namespace FiveCount

private def zstep (n : ℕ) (z : ZMod n × ZMod n) : ZMod n × ZMod n :=
  (z.2, z.1 + z.2)

private def rep (n : ℕ) [NeZero n] : (ZMod n × ZMod n) ↪ (ℕ × ℕ) :=
  ⟨fun z => (z.1.val, z.2.val), fun _ _ h =>
    Prod.ext (ZMod.val_injective n (congrArg Prod.fst h))
      (ZMod.val_injective n (congrArg Prod.snd h))⟩

private theorem rep_iter (n : ℕ) [NeZero n] (x : ZMod n × ZMod n) (i : ℕ) :
    rep n ((zstep n)^[i] x) = (step n)^[i] (rep n x) := by
  have h : Semiconj (rep n) (zstep n) (step n) := fun y => Prod.ext rfl (ZMod.val_add y.1 y.2)
  exact h.iterate_right i x

private theorem zstep_inj (n : ℕ) : Injective (zstep n) := by
  intro x y h
  have h₂ : x.2 = y.2 := congrArg Prod.fst h
  have hs : x.1+x.2=y.1+y.2 := congrArg Prod.snd h
  exact Prod.ext (add_right_cancel (hs.trans (congrArg (y.1+·) h₂.symm))) h₂

private theorem rep_orbit (n : ℕ) [NeZero n] (x : ZMod n × ZMod n) :
    orbit n (rep n x) = (cycleSet (zstep n) x).map (rep n) := by
  classical
  have hper : x ∈ periodicPts (zstep n) := by
    rw [injective_iff_periodicPts_eq_univ.mp (zstep_inj n)]; trivial
  have hpos := minimalPeriod_pos_of_mem_periodicPts hper
  have hle : minimalPeriod (zstep n) x ≤ n*n := by
    simpa using (minimalPeriod_le_card (f := zstep n) (x := x))
  ext y
  constructor
  · rintro hy
    obtain ⟨i,_,rfl⟩ := mem_image.mp hy
    refine mem_map.mpr ⟨(zstep n)^[i] x, ?_, rep_iter n x i⟩
    exact mem_image.mpr ⟨i % minimalPeriod (zstep n) x, mem_range.mpr (Nat.mod_lt _ hpos),
      iterate_mod_minimalPeriod_eq⟩
  · rintro hy
    obtain ⟨_,hz,rfl⟩ := mem_map.mp hy
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hz
    exact mem_image.mpr ⟨i, mem_range.mpr ((mem_range.mp hi).trans_le hle), (rep_iter n x i).symm⟩

theorem a_eq_sum_inverse_period (n : ℕ) [NeZero n] :
    (a n : ℚ) = ∑ z : ZMod n × ZMod n, (1:ℚ) /
      minimalPeriod (fun v : ZMod n × ZMod n => (v.2,v.1+v.2)) z := by
  classical
  have grid : range n ×ˢ range n = univ.map (rep n) := by
    ext ⟨i,j⟩
    simp only [mem_product, mem_range, mem_map, mem_univ, true_and]
    constructor
    · rintro ⟨hi,hj⟩
      refine ⟨((i:ZMod n),(j:ZMod n)), Prod.ext ?_ ?_⟩
      · exact (ZMod.val_natCast n i).trans (Nat.mod_eq_of_lt hi)
      · exact (ZMod.val_natCast n j).trans (Nat.mod_eq_of_lt hj)
    · rintro ⟨x,h⟩
      have hi : x.1.val = i := congrArg Prod.fst h
      have hj : x.2.val = j := congrArg Prod.snd h
      exact ⟨hi ▸ x.1.val_lt, hj ▸ x.2.val_lt⟩
  have img : ((univ.map (rep n)).image (orbit n)) =
      (univ.image (cycleSet (zstep n))).image (fun c => c.map (rep n)) := by
    rw [map_eq_image, image_image, image_image]
    exact image_congr (fun x _ => rep_orbit n x)
  rw [a, grid, img, card_image_of_injective _ (Finset.map_injective _)]
  exact cycleSet_weight _ (zstep_inj n)

end FiveCount

namespace A015134
open Function
open scoped QuadraticAlgebra

private abbrev PairStep {R : Type*} [Add R] (z : R × R) : R × R :=
  (z.2, z.1 + z.2)

private abbrev QA (R : Type*) [CommRing R] := QuadraticAlgebra R (1 : R) 1

private def encode {R : Type*} [CommRing R] (v : R × R) : QA R := ⟨v.1, v.2⟩

private theorem encode_injective {R : Type*} [CommRing R] : Injective (encode (R := R)) :=
  fun _ _ h => Prod.ext (congrArg QuadraticAlgebra.re h) (congrArg QuadraticAlgebra.im h)

private theorem encode_iterate {R : Type*} [CommRing R] (z : R × R) (n : ℕ) :
    encode (PairStep^[n] z) = (QuadraticAlgebra.omega : QA R)^n * encode z := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [iterate_succ_apply', pow_succ', mul_assoc, ← ih]
    generalize PairStep^[n] z = v
    simp [encode, QuadraticAlgebra.omega_mul_mk]

private def delta {R : Type*} [CommRing R] : QA R := ⟨1, 3⟩

private theorem omega_four {R : Type*} [CommRing R] :
    (QuadraticAlgebra.omega : QA R)^4 = 1 + delta := by
  ext <;> norm_num [delta, pow_succ, QuadraticAlgebra.omega, QuadraticAlgebra.re_mul,
    QuadraticAlgebra.im_mul]

private theorem delta_square {R : Type*} [CommRing R] :
    (delta : QA R)^2 = 5*(1+delta) := by
  ext <;> norm_num [delta, pow_two, QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul]

private theorem fifth_expansion {R : Type*} [CommRing R] (b : R)
    (hb : b^2 = 5*(1+b)) (s : ℕ) :
    ∃ w : R, (1+b)^(5^s : ℕ) = 1 + (5:R)^s*b*(1+b*w) := by
  induction s with
  | zero => exact ⟨0, by simp⟩
  | succ s ih =>
    obtain ⟨w, hw⟩ := ih
    let c : R := 5^s
    let u := 1+b*w
    let v := 2*c*u + 2*c^2*b*u^2 + c^3*b^2*u^3 + c^4*b*(1+b)*u^4
    refine ⟨w+v+b*w*v, ?_⟩
    rw [pow_succ 5 s, pow_mul, hw, pow_succ (5:R) s]
    change (1+c*b*u)^5 = 1+(c*5)*b*(1+b*(w+v+b*w*v))
    calc
      (1+c*b*u)^5 = 1+(c*5)*b*u*(1+b*v) := by
        dsimp only [v]
        linear_combination c^5*b^3*u^5*hb
      _ = _ := by dsimp only [u]; ring

private theorem return_criterion (d s x y : ℕ) :
    IsPeriodicPt (PairStep (R := ZMod (5^d))) (4*5^s) ((x : ZMod (5^d)), y) ↔
      5^d ∣ 5^s*(x+3*y) ∧ 5^d ∣ 5^s*(3*x+4*y) := by
  let R := ZMod (5^d)
  let b : QA R := delta
  let z : R × R := (x, y)
  have hb : b^2 = 5*(1+b) := delta_square
  have hf : (5 : QA R)^d = 0 := by
    have h : (5 : R)^d = 0 := by
      change (5 : ZMod (5^d))^d = 0
      exact_mod_cast (ZMod.natCast_self (5^d))
    rw [← show (algebraMap R (QA R)) (5:R) = 5 by rfl, ← map_pow, h, map_zero]
  have hn : IsNilpotent b := ⟨2*d, by rw [pow_mul, hb, mul_pow, hf, zero_mul]⟩
  obtain ⟨w, hw⟩ := fifth_expansion b hb s
  have hnw : IsNilpotent (b*w) := by
    obtain ⟨i, hi⟩ := hn
    exact ⟨i, by rw [mul_pow, hi, zero_mul]⟩
  have hu : IsUnit (1+b*w) := hnw.isUnit_one_add
  change PairStep^[4*5^s] z = z ↔ _
  rw [← encode_injective.eq_iff, encode_iterate, pow_mul, omega_four]
  change (1+b)^(5^s : ℕ)*encode z = encode z ↔ _
  rw [hw]
  have he : (1+(5:QA R)^s*b*(1+b*w))*encode z = encode z ↔
      (5:QA R)^s*b*encode z = 0 := by
    rw [add_mul, one_mul, add_eq_left, show (5:QA R)^s*b*(1+b*w)*encode z =
      (1+b*w)*((5:QA R)^s*b*encode z) by ring, hu.mul_right_eq_zero]
  rw [he]
  have hcast : (5:QA R)^s = algebraMap R (QA R) (5^s) := by rw [map_pow]; rfl
  have coords : (5:QA R)^s*b*encode z =
      (⟨(5:R)^s*((x:R)+3*y), (5:R)^s*(3*(x:R)+4*y)⟩ : QA R) := by
    rw [hcast, QuadraticAlgebra.algebraMap_eq]
    ext <;> simp [encode, z, b, delta] <;> ring
  rw [coords, QuadraticAlgebra.ext_iff]
  change ((5 : ZMod (5^d))^s*((x : ZMod (5^d))+3*y) = 0 ∧
    (5 : ZMod (5^d))^s*(3*(x : ZMod (5^d))+4*y) = 0) ↔ _
  rw [← ZMod.natCast_eq_zero_iff, ← ZMod.natCast_eq_zero_iff]
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]


private theorem four_dvd_return (k t : ℕ) (z : ZMod (5^(k+1)) × ZMod (5^(k+1)))
    (hz : (z.1.val : ZMod 5) ≠ 0 ∨ (z.2.val : ZMod 5) ≠ 0)
    (h : IsPeriodicPt PairStep t z) : 4 ∣ t := by
  let f := ZMod.castHom (show 5 ∣ 5^(k+1) from dvd_pow_self 5 (by omega)) (ZMod 5)
  let red (v : ZMod (5^(k+1)) × ZMod (5^(k+1))) := (f v.1, f v.2)
  have hs : Semiconj red PairStep PairStep := by
    intro v
    simp [red, PairStep]
  have hred : IsPeriodicPt PairStep t (red z) := (hs.iterate_right t z).symm.trans (congrArg red h)
  have hprim : (red z).1 ≠ 0 ∨ (red z).2 ≠ 0 := by
    simpa only [red, f, ZMod.castHom_apply, ZMod.cast_eq_val] using hz
  have h20 : ∀ z : ZMod 5 × ZMod 5, PairStep^[20] z = z := by decide
  have table : ∀ z : ZMod 5 × ZMod 5, ∀ r : Fin 20, (z.1 ≠ 0 ∨ z.2 ≠ 0) →
      PairStep^[r.val] z = z → 4 ∣ r.val := by decide
  have hr : IsPeriodicPt PairStep (t % 20) (red z) := hred.mod (h20 _)
  have hd := table (red z) ⟨t % 20, Nat.mod_lt _ (by decide)⟩ hprim hr
  change 4 ∣ t % 20 at hd
  omega

private theorem period_from_layer {X : Type*} {f : X → X} {z : X} (j : ℕ)
    (four : 4 ∣ minimalPeriod f z) (top : IsPeriodicPt f (4*5^j) z)
    (lower : ∀ i, j = i+1 → ¬IsPeriodicPt f (4*5^i) z) :
    minimalPeriod f z = 4*5^j := by
  obtain ⟨m, hm⟩ := four
  have hdiv := top.minimalPeriod_dvd
  rw [hm] at hdiv
  obtain ⟨i, hij, hi⟩ := (Nat.dvd_prime_pow (by decide : Nat.Prime 5)).mp
    (Nat.dvd_of_mul_dvd_mul_left (by decide : 0<4) hdiv)
  suffices i=j by simpa [hi, this] using hm
  by_contra hn
  cases j with
  | zero => omega
  | succ j =>
    have hle : i ≤ j := by omega
    apply lower j rfl
    rw [isPeriodicPt_iff_minimalPeriod_dvd, hm, hi]
    exact Nat.mul_dvd_mul_left 4 (pow_dvd_pow 5 hle)

private theorem return_layer (s e : ℕ) (z : ZMod (5^(s+e)) × ZMod (5^(s+e))) :
    IsPeriodicPt PairStep (4*5^s) z ↔
      5^e ∣ z.1.val+3*z.2.val ∧ 5^e ∣ 3*z.1.val+4*z.2.val := by
  have h := return_criterion (s+e) s z.1.val z.2.val
  simpa only [ZMod.natCast_zmod_val, Prod.mk.eta, pow_add,
    Nat.mul_dvd_mul_iff_left (by positivity : 0 < (5:ℕ)^s)] using h

/-- The two primitive period lengths at the ramified prime are distinguished by
the kernel of the fourth iterate minus the identity modulo five. -/
theorem primitive_period_five (k : ℕ) (z : ZMod (5^(k+1)) × ZMod (5^(k+1)))
    (hz : (z.1.val : ZMod 5) ≠ 0 ∨ (z.2.val : ZMod 5) ≠ 0) :
    minimalPeriod (fun v : ZMod (5^(k+1)) × ZMod (5^(k+1)) => (v.2,v.1+v.2)) z =
      if (z.1.val : ZMod 5)+3*(z.2.val : ZMod 5)=0 then 4*5^k else 4*5^(k+1) := by
  have hfour := four_dvd_return k _ z hz (isPeriodicPt_minimalPeriod PairStep z)
  have hline : (z.1.val : ZMod 5)+3*(z.2.val : ZMod 5)=0 ↔ 5 ∣ z.1.val+3*z.2.val := by
    simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] using
      (ZMod.natCast_eq_zero_iff (z.1.val+3*z.2.val) 5)
  simp only [hline]
  split
  next hl =>
    apply period_from_layer k hfour
    · apply (return_layer k 1 z).mpr
      simp only [pow_one]
      omega
    · rintro i rfl h
      have hh := (return_layer i 2 z).mp h
      norm_num at hh
      have nonzero : ¬5 ∣ z.1.val ∨ ¬5 ∣ z.2.val := by
        simpa only [ne_eq, ZMod.natCast_eq_zero_iff] using hz
      omega
  next hl =>
    apply period_from_layer (k+1) hfour
    · exact (return_layer (k+1) 0 z).mpr (by simp)
    · rintro i hi h
      obtain rfl : k=i := by omega
      exact hl (by simpa using ((return_layer k 1 z).mp h).1)

end A015134

namespace A015134
open Function

abbrev Pair5 (k : ℕ) := ZMod (5^k) × ZMod (5^k)
def move5 {k : ℕ} (v : Pair5 k) : Pair5 k := (v.2, v.1+v.2)
noncomputable def invLength {k : ℕ} (v : Pair5 k) : ℚ := 1 / (minimalPeriod move5 v : ℚ)

def joinDigit (k : ℕ) (lo : ZMod 5) (hi : ZMod (5^k)) : ZMod (5^(k+1)) :=
  ((5*hi.val+lo.val : ℕ) : ZMod (5^(k+1)))

theorem val_joinDigit (k : ℕ) (lo : ZMod 5) (hi : ZMod (5^k)) :
    (joinDigit k lo hi).val = 5*hi.val+lo.val := by
  apply ZMod.val_natCast_of_lt
  have := hi.val_lt
  have := lo.val_lt
  rw [pow_succ]
  omega

theorem low_joinDigit (k : ℕ) (lo : ZMod 5) (hi : ZMod (5^k)) :
    ((joinDigit k lo hi).val : ZMod 5) = lo := by
  rw [val_joinDigit]
  simp [show (5 : ZMod 5) = 0 by decide]

def digitEquiv (k : ℕ) : ZMod (5^(k+1)) ≃ ZMod 5 × ZMod (5^k) where
  toFun z := (z.val, (z.val / 5 : ℕ))
  invFun v := joinDigit k v.1 v.2
  left_inv z := by
    apply ZMod.val_injective
    rw [val_joinDigit, ZMod.val_natCast_of_lt, ZMod.val_natCast]
    · omega
    · have h : z.val < 5^k*5 := lt_of_lt_of_eq z.val_lt (pow_succ 5 k)
      omega
  right_inv v := by
    apply Prod.ext
    · exact low_joinDigit _ _ _
    · change (((joinDigit k v.1 v.2).val / 5 : ℕ) : ZMod (5^k)) = v.2
      rw [val_joinDigit]
      have := v.1.val_lt
      rw [show (5*v.2.val+v.1.val)/5 = v.2.val by omega]
      exact ZMod.natCast_zmod_val _

def joinPair (k : ℕ) (lo : ZMod 5 × ZMod 5) (hi : Pair5 k) : Pair5 (k+1) :=
  (joinDigit k lo.1 hi.1, joinDigit k lo.2 hi.2)

def pairDigits (k : ℕ) : Pair5 (k+1) ≃ (ZMod 5 × ZMod 5) × Pair5 k :=
  ((digitEquiv k).prodCongr (digitEquiv k)).trans (Equiv.prodProdProdComm _ _ _ _)

theorem join_zero_add (k : ℕ) (x y : ZMod (5^k)) :
    joinDigit k 0 (x+y) = joinDigit k 0 x + joinDigit k 0 y := by
  apply ZMod.val_injective
  rw [val_joinDigit, ZMod.val_add, ZMod.val_add, val_joinDigit, val_joinDigit, pow_succ]
  simp only [ZMod.val_zero, add_zero]
  rw [← Nat.mul_add, Nat.mul_comm (5^k) 5, Nat.mul_mod_mul_left]

theorem invLength_join_zero (k : ℕ) (v : Pair5 k) :
    invLength (joinPair k 0 v) = invLength v := by
  have inj : Injective (joinPair k 0) := by
    intro x y h
    exact (Prod.mk.inj ((pairDigits k).symm.injective
      (show (pairDigits k).symm (0,x) = (pairDigits k).symm (0,y) from h))).2
  have sc : Semiconj (joinPair k 0) move5 move5 :=
    fun x => Prod.ext rfl (join_zero_add k x.1 x.2)
  have hp : minimalPeriod move5 (joinPair k 0 v) = minimalPeriod move5 v := by
    apply minimalPeriod_eq_minimalPeriod_iff.mpr
    intro n
    change move5^[n] (joinPair k 0 v) = joinPair k 0 v ↔ move5^[n] v = v
    rw [← sc.iterate_right n v, inj.eq_iff]
  simp [invLength, hp]

/-- The contribution of the 24 nonzero low-digit pairs to the orbit count. -/
theorem finiteWeights (u w : ℚ) :
    (∑ v : ZMod 5 × ZMod 5, if v = 0 then 0 else
       if v.1+3*v.2 = 0 then u else w) = 4*u+20*w := by
  classical
  let s : Finset (ZMod 5 × ZMod 5) := Finset.univ.filter (fun v => v ≠ 0 ∧ v.1+3*v.2=0)
  let t : Finset (ZMod 5 × ZMod 5) := Finset.univ.filter (fun v => v ≠ 0 ∧ v.1+3*v.2≠0)
  have p (v : ZMod 5 × ZMod 5) :
      (if v = 0 then 0 else if v.1+3*v.2=0 then u else w) =
      (if v ≠ 0 ∧ v.1+3*v.2=0 then u else 0) + (if v ≠ 0 ∧ v.1+3*v.2≠0 then w else 0) := by
    by_cases h : v=0 <;> by_cases g : v.1+3*v.2=0 <;> simp [h,g]
  simp_rw [p]
  rw [Finset.sum_add_distrib, ← Finset.sum_filter, ← Finset.sum_filter]
  change (∑ _ ∈ s, u) + (∑ _ ∈ t, w) = _
  have hs : s.card = 4 := by decide +kernel
  have ht : t.card = 20 := by decide +kernel
  simp [hs, ht]

end A015134

namespace A015134
open Function

noncomputable def totLength (k : ℕ) : ℚ := ∑ v : Pair5 k, invLength v

theorem totLength_step (k : ℕ) (periods : ∀ z : Pair5 (k+1),
    ((z.1.val : ZMod 5) ≠ 0 ∨ (z.2.val : ZMod 5) ≠ 0) →
    minimalPeriod move5 z = if (z.1.val : ZMod 5)+3*(z.2.val : ZMod 5)=0
      then 4*5^k else 4*5^(k+1)) :
    totLength (k+1) = totLength k + 2*5^k := by
  classical
  let u : ℚ := 1/(4*5^k)
  let w : ℚ := 1/(4*5^(k+1))
  let newWeight (lo : ZMod 5 × ZMod 5) : ℚ :=
    if lo = 0 then 0 else if lo.1+3*lo.2=0 then u else w
  have weight (hi : Pair5 k) (lo : ZMod 5 × ZMod 5) :
      invLength (joinPair k lo hi) = (if lo=0 then invLength hi else 0) + newWeight lo := by
    by_cases hl : lo=0
    · subst lo
      simp [newWeight, invLength_join_zero]
    · have hn : lo.1≠0 ∨ lo.2≠0 := by
        by_contra! eq
        exact hl (Prod.ext eq.1 eq.2)
      have h := periods (joinPair k lo hi) (by simpa only [joinPair,low_joinDigit] using hn)
      simp only [joinPair,low_joinDigit] at h
      change minimalPeriod move5 (joinPair k lo hi) = _ at h
      unfold invLength
      rw [h]
      by_cases hs : lo.1+3*lo.2=0 <;> simp [newWeight,hl,hs,u,w]
  have row (hi : Pair5 k) : (∑ lo, invLength (joinPair k lo hi)) =
      invLength hi + (4*u+20*w) := by
    simp_rw [weight hi]
    rw [Finset.sum_add_distrib]
    simp [newWeight, finiteWeights]
  calc
    totLength (k+1) = ∑ d : (ZMod 5 × ZMod 5) × Pair5 k, invLength (joinPair k d.1 d.2) :=
      ((pairDigits k).symm.sum_comp invLength).symm
    _ = ∑ hi : Pair5 k, (invLength hi + (4*u+20*w)) := by
      rw [Fintype.sum_prod_type, Finset.sum_comm]
      exact Finset.sum_congr rfl (fun hi _ => row hi)
    _ = totLength k + 2*5^k := by
      rw [Finset.sum_add_distrib]
      congr 1
      simp [Pair5, u, w, pow_succ, ZMod.card]
      field_simp
      ring

theorem totLength_zero : totLength 0 = 1 := by
  letI : Subsingleton (Pair5 0) := by
    change Subsingleton (ZMod 1 × ZMod 1)
    infer_instance
  have one (v : Pair5 0) : minimalPeriod move5 v = 1 :=
    Function.minimalPeriod_eq_one_iff_isFixedPt.mpr (Subsingleton.elim _ _)
  simp [totLength, invLength, one, Pair5]

end A015134

namespace A015134

theorem orbitCount_five_pow (k : ℕ) :
    (OMA.S_oeis_a015134.a (5^k) : ℚ) = (5^k+1)/2 := by
  rw [FiveCount.a_eq_sum_inverse_period]
  change totLength k = _
  induction k with
  | zero => norm_num [totLength_zero]
  | succ k ih =>
    rw [totLength_step k (primitive_period_five k), ih, pow_succ]
    ring

end A015134

namespace A015134.GoodPeriods
open Function

abbrev QA (R : Type*) [CommRing R] := QuadraticAlgebra R (1 : R) 1
abbrev w {R : Type*} [CommRing R] : QA R := QuadraticAlgebra.omega

theorem w_coords {R : Type*} [CommRing R] (m : ℕ) : (w : QA R)^(m+1) =
    ⟨Nat.fib m, Nat.fib (m+1)⟩ := by
  induction m with
  | zero => simp [w,QuadraticAlgebra.omega]
  | succ m ih =>
    rw [pow_succ', ih]
    apply QuadraticAlgebra.ext <;>
      simp [w,QuadraticAlgebra.omega_mul_mk,Nat.fib_add_two]
abbrev move {R : Type*} [Add R] (v : R × R) : R × R := (v.2, v.1+v.2)
def encode {R : Type*} [CommRing R] (v : R × R) : QA R := ⟨v.1,v.2⟩

theorem encode_inj {R : Type*} [CommRing R] : Injective (encode (R := R)) :=
  fun _ _ h => Prod.ext (congrArg QuadraticAlgebra.re h) (congrArg QuadraticAlgebra.im h)

theorem encode_iterate {R : Type*} [CommRing R] (z : R × R) (m : ℕ) :
    encode (move^[m] z) = w^m * encode z := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [iterate_succ_apply', pow_succ', mul_assoc, ← ih]
    generalize move^[m] z = v
    simp [encode, QuadraticAlgebra.omega_mul_mk]

def reduceQA (R : Type*) [CommRing R] : QA ℤ →+* QA R where
  toFun z := ⟨z.re,z.im⟩
  map_one' := by
    exact QuadraticAlgebra.ext (show ((1:ℤ):R)=1 by simp) (show ((0:ℤ):R)=0 by simp)
  map_zero' := by ext <;> simp
  map_add' x y := by ext <;> simp
  map_mul' x y := by ext <;> simp [QuadraticAlgebra.re_mul,QuadraticAlgebra.im_mul]

private theorem taylor2 {R : Type*} [CommRing R] (x : R) (n : ℕ) :
    ∃ b : R, (1+x)^n = 1+n*x+x^2*b := by
  induction n with
  | zero => exact ⟨0, by simp⟩
  | succ n ih =>
    obtain ⟨b,hb⟩ := ih
    exact ⟨b+n+b*x, by rw [pow_succ,hb,Nat.cast_succ]; ring⟩

def Cert (p m e : ℕ) : Prop := ∃ u v c : QA ℤ,
  w^m = 1+(p:QA ℤ)^e*u ∧ u*v = 1+(p:QA ℤ)*c

private theorem taylor3 {R : Type*} [CommRing R] (x : R) (n : ℕ) :
    ∃ b : R, (1+x)^n = 1+n*x+(n.choose 2)*x^2+x^3*b := by
  induction n with
  | zero => exact ⟨0,by simp⟩
  | succ n ih =>
    obtain ⟨b,hb⟩ := ih
    refine ⟨b+n.choose 2+b*x, ?_⟩
    rw [pow_succ,hb,Nat.cast_succ,Nat.choose_succ_succ n 1,Nat.choose_one_right,Nat.cast_add]
    ring

theorem cert_next {p d : ℕ} (hp : p.Prime) (h3 : 2<p) (h : Cert p d 1) :
    Cert p (d*p) 2 := by
  obtain ⟨u,v,c,hu,hv⟩ := h
  let P : QA ℤ := p
  obtain ⟨a,ha⟩ := hp.dvd_choose_self (by decide : 2≠0) h3
  obtain ⟨b,hb⟩ := taylor3 (P*u) p
  let j := (a : QA ℤ)*u^2+u^3*b
  refine ⟨u+P*j,v,c+j*v,?_,?_⟩
  · simp only [pow_one] at hu
    rw [pow_mul,hu]
    change (1+P*u)^p = 1+P^2*(u+P*j)
    rw [hb,ha,Nat.cast_mul]
    change 1+P*(P*u)+(P*a)*(P*u)^2+(P*u)^3*b=_
    dsimp only [j]
    ring
  · change (u+P*j)*v=1+P*(c+j*v)
    rw [add_mul,hv]
    change 1+P*c+P*j*v=_
    ring

private theorem cert_lift {p m e : ℕ} (he : 2≤e) (h : Cert p m e) :
    Cert p (m*p) (e+1) := by
  obtain ⟨u,v,c,hu,hv⟩ := h
  obtain ⟨s, rfl⟩ : ∃ s : ℕ, e=s+2 := ⟨e-2,by omega⟩
  let P : QA ℤ := p
  obtain ⟨b,hb⟩ := taylor2 (P^(s+2)*u) p
  let j := P^s*u^2*b
  refine ⟨u+P*j,v,c+j*v,?_,?_⟩
  · rw [pow_mul,hu]
    change (1+P^(s+2)*u)^p=1+P^(s+2+1)*(u+P*j)
    rw [hb]
    change 1+P*(P^(s+2)*u)+(P^(s+2)*u)^2*b=_
    simp only [pow_succ, j]
    ring
  · change (u+P*j)*v = 1+P*(c+j*v)
    rw [add_mul,hv]
    change 1+P*c+P*j*v=_
    ring

theorem cert_power {p d : ℕ} (base : Cert p d 1) (next : Cert p (d*p) 2)
    (k : ℕ) : Cert p (d*p^k) (k+1) := by
  cases k with
  | zero => simpa using base
  | succ k =>
    induction k with
    | zero => simpa using next
    | succ k ih => simpa only [pow_succ p (k+1), ← mul_assoc] using cert_lift (by omega) ih

theorem return_test {p d s m : ℕ} (hp : 0<p) (cert : Cert p d s)
    (z : ZMod (p^m) × ZMod (p^m)) :
    IsPeriodicPt move d z ↔ p^m ∣ p^s*z.1.val ∧ p^m ∣ p^s*z.2.val := by
  let R := ZMod (p^m)
  let : NeZero (p^m) := ⟨pow_ne_zero _ hp.ne'⟩
  let P : QA R := p
  have hN : IsNilpotent P := by
    refine ⟨m, ?_⟩
    have h : (p : R)^m = 0 := by
      change (p : ZMod (p^m))^m=0
      exact_mod_cast ZMod.natCast_self (p^m)
    change (algebraMap R (QA R) (p : R))^m=0
    rw [← map_pow,h,map_zero]
  let f := reduceQA R
  have fw : f w = w := by ext <;> simp [f,reduceQA,w,QuadraticAlgebra.omega]
  obtain ⟨u,v,c,hu,hv⟩ := cert
  have hu' := congrArg f hu
  have hv' := congrArg f hv
  simp only [map_pow,map_add,map_one,map_mul,map_natCast,fw] at hu' hv'
  have nil : IsNilpotent (P * f c) := by
    obtain ⟨i,hi⟩ := hN
    exact ⟨i,by rw [mul_pow,hi,zero_mul]⟩
  have unit : IsUnit (f u) := isUnit_of_mul_isUnit_left
    (show IsUnit (f u*f v) by rw [hv']; exact nil.isUnit_one_add)
  change move^[d] z=z ↔ _
  rw [← encode_inj.eq_iff,encode_iterate,hu',add_mul,one_mul,add_eq_left]
  rw [show (p : QA R)^s*f u*encode z=f u*((p : QA R)^s*encode z) by ring,
    unit.mul_right_eq_zero]
  have coeff : (p:QA R)^s = algebraMap R (QA R) ((p:R)^s) := by rw [map_pow,map_natCast]
  rw [coeff,QuadraticAlgebra.algebraMap_eq,QuadraticAlgebra.ext_iff]
  simp only [QuadraticAlgebra.re_mul,QuadraticAlgebra.im_mul,encode,
    zero_mul,mul_zero,add_zero]
  change ((p:R)^s*z.1=0 ∧ (p:R)^s*z.2=0) ↔ _
  rw [← ZMod.natCast_eq_zero_iff,← ZMod.natCast_eq_zero_iff]
  simp only [Nat.cast_mul,Nat.cast_pow,ZMod.natCast_zmod_val]

def Table (p d : ℕ) : Prop :=
  ∀ z : ZMod p × ZMod p, ∀ r : Fin d, (z.1 ≠ 0 ∨ z.2 ≠ 0) →
    move^[r.val] z=z → d ∣ r.val

private def NormTable (p d : ℕ) : Prop :=
  ∀ j : Fin (d-1), let a : ZMod p := (Nat.fastFib j.val : ZMod p) - 1
                   let b : ZMod p := Nat.fastFib (j.val+1)
                   a*a+a*b-b*b≠0

private theorem table_of_norm {p d : ℕ} (hp : p.Prime) (checks : NormTable p d) :
    Table p d := by
  let : Fact p.Prime := ⟨hp⟩
  intro z r hz he
  rcases r with ⟨r,hr⟩
  cases r with
  | zero => exact dvd_zero _
  | succ j =>
    exfalso
    have hn := checks ⟨j,by omega⟩
    have hu : IsUnit ((w : QA (ZMod p))^(j+1)-1) := by
      rw [QuadraticAlgebra.isUnit_iff_norm_isUnit, isUnit_iff_ne_zero,w_coords]
      simpa [QuadraticAlgebra.norm_def, Nat.fastFib_eq,
        show (1 : QA (ZMod p)).re = 1 from rfl,
        show (1 : QA (ZMod p)).im = 0 from rfl] using hn
    have h := congrArg encode he
    change encode (move^[j+1] z)=encode z at h
    rw [encode_iterate] at h
    have hz0 := hu.mul_right_eq_zero.mp
      (show ((w : QA (ZMod p))^(j+1)-1)*encode z=0 by rw [sub_mul,one_mul,h,sub_self])
    rcases hz with h | h
    · exact h (congrArg QuadraticAlgebra.re hz0)
    · exact h (congrArg QuadraticAlgebra.im hz0)

theorem primitive_period {p d : ℕ} (hp : p.Prime) (hd : 0<d)
    (base : Cert p d 1) (next : Cert p (d*p) 2) (table : Table p d)
    (k : ℕ) (z : ZMod (p^(k+1)) × ZMod (p^(k+1)))
    (hz : (z.1.val : ZMod p) ≠ 0 ∨ (z.2.val : ZMod p) ≠ 0) :
    minimalPeriod move z = d*p^k := by
  let t := minimalPeriod move z
  have top : IsPeriodicPt move (d*p^k) z := by
    rw [return_test hp.pos (cert_power base next k)]
    exact ⟨dvd_mul_right _ _,dvd_mul_right _ _⟩
  have ppos := hp.pos
  let : NeZero p := ⟨hp.ne_zero⟩
  let : NeZero (p^(k+1)) := ⟨pow_ne_zero _ hp.ne_zero⟩
  let f := ZMod.castHom (show p ∣ p^(k+1) from dvd_pow_self p (by omega)) (ZMod p)
  let red (v : ZMod (p^(k+1)) × ZMod (p^(k+1))) := (f v.1, f v.2)
  have hs : Semiconj red move move := fun x => Prod.ext rfl (f.map_add ..)
  have hred : IsPeriodicPt move t (red z) := (hs.iterate_right t z).symm.trans
    (congrArg red (isPeriodicPt_minimalPeriod move z))
  have hdp : IsPeriodicPt move d (red z) := by
    have hh {q : ℕ} (hq : p^1=q) (v : ZMod q × ZMod q) : IsPeriodicPt move d v := by
      subst q
      exact (return_test hp.pos base v).mpr ⟨dvd_mul_right ..,dvd_mul_right ..⟩
    exact hh (pow_one p) _
  have low := table (red z) ⟨t%d, Nat.mod_lt _ hd⟩
      (by simpa only [red,f,ZMod.castHom_apply,ZMod.cast_eq_val] using hz) (hred.mod hdp)
  change d ∣ t%d at low
  have d_t : d ∣ t := (Nat.dvd_mod_iff (dvd_refl d)).mp low
  obtain ⟨b,hb⟩ := d_t
  have ht : t ∣ d*p^k := top.minimalPeriod_dvd
  rw [hb] at ht
  obtain ⟨i,hi,hib⟩ := (Nat.dvd_prime_pow hp).mp (Nat.dvd_of_mul_dvd_mul_left hd ht)
  suffices i=k by simpa only [hib,this] using hb
  by_contra hn
  cases k with
  | zero => omega
  | succ k =>
    have l : i≤k := by omega
    have hper : IsPeriodicPt move (d*p^k) z := by
      rw [isPeriodicPt_iff_minimalPeriod_dvd]
      change t ∣ d*p^k
      rw [hb,hib]
      exact Nat.mul_dvd_mul_left _ (pow_dvd_pow _ l)
    have hh := (return_test (m := k+1+1) hp.pos (cert_power base next k) z).mp hper
    have cancel (x : ℕ) (h : p^(k+1+1) ∣ p^(k+1)*x) : p ∣ x := by
      rwa [pow_succ p (k+1),Nat.mul_dvd_mul_iff_left (pow_pos hp.pos _)] at h
    rcases hz with h | h
    · exact h ((ZMod.natCast_eq_zero_iff ..).mpr (cancel _ hh.1))
    · exact h ((ZMod.natCast_eq_zero_iff ..).mpr (cancel _ hh.2))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2500000 in
theorem primitive_period_two (k : ℕ) (z : ZMod (2^(k+1)) × ZMod (2^(k+1)))
    (hz : (z.1.val : ZMod 2) ≠ 0 ∨ (z.2.val : ZMod 2) ≠ 0) :
    minimalPeriod (fun a : ZMod (2^(k+1)) × ZMod (2^(k+1)) => (a.2,a.1+a.2)) z = 3*2^k := by
  apply primitive_period (by decide : Nat.Prime 2) (by decide : 0<3) _ _ _ k z hz
  · refine ⟨⟨0,1⟩, ⟨1,1⟩, ⟨0,1⟩, ?_, by decide⟩
    change (w : QA ℤ)^(2+1) = _
    rw [w_coords]
    apply QuadraticAlgebra.ext <;> norm_num [QuadraticAlgebra.re_mul,QuadraticAlgebra.im_mul] <;> decide
  · refine ⟨⟨1,2⟩, ⟨1,0⟩, ⟨0,1⟩, ?_, by decide⟩
    change (w : QA ℤ)^(5+1) = _
    rw [w_coords]
    apply QuadraticAlgebra.ext <;> norm_num [QuadraticAlgebra.re_mul,QuadraticAlgebra.im_mul] <;> decide
  · unfold Table
    decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2500000 in
theorem primitive_period_three (k : ℕ) (z : ZMod (3^(k+1)) × ZMod (3^(k+1)))
    (hz : (z.1.val : ZMod 3) ≠ 0 ∨ (z.2.val : ZMod 3) ≠ 0) :
    minimalPeriod (fun a : ZMod (3^(k+1)) × ZMod (3^(k+1)) => (a.2,a.1+a.2)) z = 8*3^k := by
  apply primitive_period (by decide : Nat.Prime 3) (by decide : 0<8) _ _ _ k z hz
  · refine ⟨⟨4,7⟩, ⟨2,2⟩, ⟨7,12⟩, ?_, by decide⟩
    change (w : QA ℤ)^(7+1) = _
    rw [w_coords]
    apply QuadraticAlgebra.ext <;> norm_num [QuadraticAlgebra.re_mul,QuadraticAlgebra.im_mul] <;> decide
  · refine ⟨⟨3184,5152⟩, ⟨2,2⟩, ⟨5557,8992⟩, ?_, by decide⟩
    change (w : QA ℤ)^(23+1) = _
    rw [w_coords]
    apply QuadraticAlgebra.ext <;> norm_num [QuadraticAlgebra.re_mul,QuadraticAlgebra.im_mul] <;> decide
  · unfold Table
    decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2500000 in
theorem primitive_period_seven (k : ℕ) (z : ZMod (7^(k+1)) × ZMod (7^(k+1)))
    (hz : (z.1.val : ZMod 7) ≠ 0 ∨ (z.2.val : ZMod 7) ≠ 0) :
    minimalPeriod (fun a : ZMod (7^(k+1)) × ZMod (7^(k+1)) => (a.2,a.1+a.2)) z = 16*7^k := by
  apply primitive_period (by decide : Nat.Prime 7) (by decide : 0<16) _ _ _ k z hz
  · refine ⟨⟨87,141⟩, ⟨1,5⟩, ⟨113,183⟩, ?_, by decide⟩
    change (w : QA ℤ)^(15+1) = _
    rw [w_coords]
    apply QuadraticAlgebra.ext <;> norm_num [QuadraticAlgebra.re_mul,QuadraticAlgebra.im_mul] <;> decide
  · refine ⟨⟨1438622954430390322737,2327740837264162664331⟩, ⟨1,5⟩, ⟨1868189591535886234913,3022794256533846799953⟩, ?_, by decide⟩
    change (w : QA ℤ)^(111+1) = _
    rw [w_coords]
    apply QuadraticAlgebra.ext <;> norm_num [QuadraticAlgebra.re_mul,QuadraticAlgebra.im_mul] <;> decide
  · unfold Table
    decide

end A015134.GoodPeriods

namespace A015134
namespace GoodCount
open Function

abbrev Pairs (p k : ℕ) := ZMod (p^k) × ZMod (p^k)
abbrev move {R : Type*} [Add R] (v : R × R) : R × R := (v.2,v.1+v.2)

def digit (p k : ℕ) (lo : ZMod p) (hi : ZMod (p^k)) : ZMod (p^(k+1)) :=
  ((p*hi.val+lo.val : ℕ) : ZMod (p^(k+1)))

private theorem val_digit (p k : ℕ) [NeZero p] (lo : ZMod p) (hi : ZMod (p^k)) :
    (digit p k lo hi).val = p*hi.val+lo.val := by
  apply ZMod.val_natCast_of_lt
  calc
    _ < p*hi.val+p := Nat.add_lt_add_left lo.val_lt _
    _ = p*(hi.val+1) := (Nat.mul_succ _ _).symm
    _ ≤ p*p^k := Nat.mul_le_mul_left _ hi.val_lt
    _ = p^(k+1) := (pow_succ' _ _).symm

theorem low_digit (p k : ℕ) [NeZero p] (lo : ZMod p) (hi : ZMod (p^k)) :
    ((digit p k lo hi).val : ZMod p) = lo := by
  rw [val_digit]
  simp

def digits (p k : ℕ) [NeZero p] : ZMod (p^(k+1)) ≃ ZMod p × ZMod (p^k) where
  toFun z := (z.val, (z.val / p : ℕ))
  invFun v := digit p k v.1 v.2
  left_inv z := by
    apply ZMod.val_injective
    rw [val_digit, ZMod.val_natCast_of_lt, ZMod.val_natCast]
    · exact (Nat.div_add_mod _ _)
    · exact (Nat.div_lt_iff_lt_mul (Nat.pos_of_ne_zero (NeZero.ne p))).mpr
        ((pow_succ p k) ▸ z.val_lt)
  right_inv v := by
    apply Prod.ext
    · exact low_digit _ _ _ _
    · change (((digit p k v.1 v.2).val / p : ℕ) : ZMod (p^k)) = v.2
      rw [val_digit, Nat.mul_add_div (Nat.pos_of_ne_zero (NeZero.ne p)),
        Nat.div_eq_of_lt v.1.val_lt, Nat.add_zero, ZMod.natCast_zmod_val]

def join (p k : ℕ) (lo : ZMod p × ZMod p) (hi : Pairs p k) : Pairs p (k+1) :=
  (digit p k lo.1 hi.1,digit p k lo.2 hi.2)

def pairDigits (p k : ℕ) [NeZero p] : Pairs p (k+1) ≃ (ZMod p × ZMod p) × Pairs p k :=
  ((digits p k).prodCongr (digits p k)).trans (Equiv.prodProdProdComm _ _ _ _)

private theorem digit_zero_add (p k : ℕ) [NeZero p] (x y : ZMod (p^k)) :
    digit p k 0 (x+y) = digit p k 0 x + digit p k 0 y := by
  apply ZMod.val_injective
  rw [val_digit,ZMod.val_add,ZMod.val_add,val_digit,val_digit,pow_succ']
  simp only [ZMod.val_zero, Nat.add_zero]
  rw [← Nat.mul_add, Nat.mul_mod_mul_left]

theorem period_join_zero (p k : ℕ) [NeZero p] (v : Pairs p k) :
    minimalPeriod move (join p k 0 v) = minimalPeriod move v := by
  have inj : Injective (join p k 0) := fun x y h =>
    (Prod.mk.inj ((pairDigits p k).symm.injective
      (show (pairDigits p k).symm (0,x) = (pairDigits p k).symm (0,y) from h))).2
  have sc : Semiconj (join p k 0) move move :=
    fun x => Prod.ext rfl (digit_zero_add p k x.1 x.2)
  apply minimalPeriod_eq_minimalPeriod_iff.mpr
  intro n
  change move^[n] (join p k 0 v) = join p k 0 v ↔ move^[n] v = v
  rw [← sc.iterate_right n v, inj.eq_iff]

theorem sum_period_step (p k L : ℕ) [NeZero p] (w : ℕ → ℚ)
    (prim : ∀ z : Pairs p (k+1), ((z.1.val : ZMod p) ≠ 0 ∨ (z.2.val : ZMod p) ≠ 0) →
      minimalPeriod move z = L) :
    (∑ z : Pairs p (k+1), w (minimalPeriod move z)) =
    (∑ z : Pairs p k, w (minimalPeriod move z)) + ((p:ℚ)^2-1)*(p:ℚ)^(2*k)*w L := by
  classical
  have row (hi : Pairs p k) :
      (∑ lo : ZMod p × ZMod p, w (minimalPeriod move (join p k lo hi))) =
      w (minimalPeriod move hi) + ((p:ℚ)^2-1)*w L := by
    have value (lo : ZMod p × ZMod p) :
        w (minimalPeriod move (join p k lo hi)) =
        (if lo=0 then w (minimalPeriod move hi) - w L else 0) + w L := by
      by_cases h : lo=0
      · simp [h,period_join_zero]
      · have hn : lo.1≠0 ∨ lo.2≠0 := by
          by_contra! eq
          exact h (Prod.ext eq.1 eq.2)
        rw [prim _ (by simpa only [join, low_digit] using hn)]
        simp [h]
    simp_rw [value]
    rw [Finset.sum_add_distrib]
    simp [ZMod.card]
    ring
  calc
    _ = ∑ d : (ZMod p × ZMod p) × Pairs p k, w (minimalPeriod move (join p k d.1 d.2)) :=
      ((pairDigits p k).symm.sum_comp (fun z => w (minimalPeriod move z))).symm
    _ = ∑ hi : Pairs p k, (w (minimalPeriod move hi) + ((p:ℚ)^2-1)*w L) := by
      rw [Fintype.sum_prod_type, Finset.sum_comm]
      exact Finset.sum_congr rfl (fun hi _ => row hi)
    _ = _ := by
      rw [Finset.sum_add_distrib]
      congr 1
      simp [Pairs,ZMod.card,pow_mul]
      ring

end GoodCount
end A015134

namespace A015134

def gcdWeight (ts : List ℕ) (L : ℕ) : ℕ := (ts.map fun t => t.gcd L).sum

def bucket (a b c tail : ℕ) : ℕ → ℕ
  | 0 => a
  | 1 => b
  | 2 => c
  | _+3 => tail

theorem weightMod {ts : List ℕ} {u v : ℕ} (h : u ≡ v [MOD 120])
    (cover : ∀ t ∈ ts, t ∣ 120) : gcdWeight ts u = gcdWeight ts v := by
  unfold gcdWeight
  apply congrArg List.sum
  apply List.map_congr_left
  intro t ht
  calc
    t.gcd u = (u%t).gcd t := Nat.gcd_rec t u
    _ = (v%t).gcd t := congrArg (fun n => Nat.gcd n t) (h.of_dvd (cover t ht))
    _ = t.gcd v := (Nat.gcd_rec t v).symm

theorem weightTable (p d : ℕ) (ts : List ℕ) (a b c tail : ℕ)
    (cover : ∀ t ∈ ts, t ∣ 120)
    (cyclic : p^7 ≡ p^3 [MOD 120])
    (small : ∀ i : Fin 7, gcdWeight ts (d*p^i.val) = bucket a b c tail i.val) :
    ∀ k, gcdWeight ts (d*p^k) = bucket a b c tail k := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    by_cases hl : k < 7
    · exact small ⟨k,hl⟩
    · obtain ⟨j,rfl⟩ : ∃ j, k=j+7 := ⟨k-7,by omega⟩
      have h := ((cyclic.mul_left (p^j)).mul_left d)
      simp only [← pow_add] at h
      rw [weightMod h cover, ih (j+3) (by omega)]
      rfl

end A015134

namespace A015134
open Function

abbrev pairMove (n : ℕ) (v : ZMod n × ZMod n) : ZMod n × ZMod n :=
  (v.2, v.1 + v.2)

/-- The Chinese remainder equivalence, applied to both components of a state. -/
def pairCRT {m n : ℕ} (h : m.Coprime n) :
    (ZMod (m*n) × ZMod (m*n)) ≃ ((ZMod m × ZMod m) × (ZMod n × ZMod n)) :=
  let e := (ZMod.chineseRemainder h).toEquiv
  (e.prodCongr e).trans (Equiv.prodProdProdComm _ _ _ _)

theorem pairCRT_semiconj {m n : ℕ} (h : m.Coprime n) :
    Semiconj (pairCRT h) (pairMove (m*n)) (Prod.map (pairMove m) (pairMove n)) := by
  intro v
  let e := ZMod.chineseRemainder h
  change (((e v.2).1, (e (v.1+v.2)).1), ((e v.2).2, (e (v.1+v.2)).2)) =
    (((e v.2).1, (e v.1).1+(e v.2).1), ((e v.2).2, (e v.1).2+(e v.2).2))
  rw [map_add]
  rfl

/-- For relatively prime moduli the state period is the least common multiple
of the two component periods. -/
theorem period_pairCRT {m n : ℕ} (h : m.Coprime n) (z : ZMod (m*n) × ZMod (m*n)) :
    minimalPeriod (pairMove (m*n)) z = Nat.lcm (minimalPeriod (pairMove m) ((pairCRT h z).1))
      (minimalPeriod (pairMove n) ((pairCRT h z).2)) := by
  rw [← minimalPeriod_prodMap, minimalPeriod_eq_minimalPeriod_iff]
  intro t
  change _ = z ↔ _ = pairCRT h z
  rw [← (pairCRT h).injective.eq_iff, (pairCRT_semiconj h).iterate_right t z]

theorem sum_period_pairCRT {m n : ℕ} [NeZero m] [NeZero n] (h : m.Coprime n) :
    (∑ z : ZMod (m*n) × ZMod (m*n), (1:ℚ) / minimalPeriod (pairMove (m*n)) z) =
    ∑ v : ZMod m × ZMod m, ∑ w : ZMod n × ZMod n,
      (1:ℚ)/(Nat.lcm (minimalPeriod (pairMove m) v) (minimalPeriod (pairMove n) w) : ℕ) := by
  simp_rw [period_pairCRT h]
  let weight (vw : (ZMod m × ZMod m) × (ZMod n × ZMod n)) :=
    (1:ℚ)/(Nat.lcm (minimalPeriod (pairMove m) vw.1) (minimalPeriod (pairMove n) vw.2) : ℕ)
  exact ((pairCRT h).sum_comp weight).trans (Fintype.sum_prod_type weight)

/-- The orbit-count formula for a relatively prime product. -/
theorem a_mul_coprime {m n : ℕ} [NeZero m] [NeZero n] (h : m.Coprime n) :
    (OMA.S_oeis_a015134.a (m*n) : ℚ) = ∑ v : ZMod m × ZMod m, ∑ w : ZMod n × ZMod n,
      (1:ℚ)/(Nat.lcm (minimalPeriod (pairMove m) v) (minimalPeriod (pairMove n) w) : ℕ) :=
  (FiveCount.a_eq_sum_inverse_period (m*n)).trans (sum_period_pairCRT h)

end A015134

namespace A015134
open Function

/-- Cycle lengths, with one entry for each cycle of the indicated finite modulus. -/
def smallCycles : ℕ → List ℕ
  | 1 => [1]
  | 2 => [1,3]
  | 3 => [1,8]
  | 4 => [1,3,6,6]
  | 5 => [1,4,20]
  | 6 => [1,3,8,24]
  | 10 => [1,3,4,12,20,60]
  | _ => []

private def candidate (m : ℕ) (z : ZMod m × ZMod m) : ℕ :=
  ((smallCycles m).find? (fun t => decide ((pairMove m)^[t] z=z))).getD 0

private def certificate (m : ℕ) [NeZero m] : Prop :=
  (∀ z : ZMod m × ZMod m, let t := candidate m z
    0<t ∧ (pairMove m)^[t] z=z ∧ ∀ i : Fin t, i.val≠0 → i.val ∣ t → (pairMove m)^[i.val] z≠z) ∧
  Finset.univ.val.map (candidate m) =
    ((smallCycles m).flatMap (fun t => List.replicate t t) : Multiset ℕ)

private instance (m : ℕ) [NeZero m] : Decidable (certificate m) := by
  unfold certificate
  infer_instance

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem valid_certificate (m : ℕ) [NeZero m] (hm : m ∈ ([1,2,3,4,5,6,10] : List ℕ)) :
    certificate m := by
  have h : certificate 1 ∧ certificate 2 ∧ certificate 3 ∧ certificate 4 ∧
      certificate 5 ∧ certificate 6 ∧ certificate 10 := by decide +kernel
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₁₀⟩ := h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption

private theorem weighted_replicates (ts : List ℕ) (f : ℕ → ℚ) :
    ((ts.flatMap (fun t => List.replicate t t)).map f).sum =
      (ts.map (fun t : ℕ => (t:ℚ)*f t)).sum := by
  induction ts with
  | nil => rfl
  | cons t ts ih => simp [ih, nsmul_eq_mul]

/-- For an arbitrary rational weight, sum over states by their exact period. -/
theorem small_profile (m : ℕ) [NeZero m] (hm : m ∈ ([1,2,3,4,5,6,10] : List ℕ)) (f : ℕ → ℚ) :
    (∑ z : ZMod m × ZMod m, f (minimalPeriod (pairMove m) z)) =
      ((smallCycles m).map (fun t : ℕ => (t:ℚ)*f t)).sum := by
  obtain ⟨good, hist⟩ := valid_certificate m hm
  have hc (z : ZMod m × ZMod m) : minimalPeriod (pairMove m) z = candidate m z := by
    obtain ⟨hpos, hper, hshort⟩ := good z
    have h : IsPeriodicPt (pairMove m) (candidate m z) z := hper
    apply (h.minimalPeriod_le hpos).antisymm
    by_contra! hlt
    exact hshort ⟨_,hlt⟩ (Nat.ne_of_gt (h.minimalPeriod_pos hpos)) h.minimalPeriod_dvd
      (isPeriodicPt_minimalPeriod _ _)
  simp_rw [hc]
  change (Finset.univ.val.map (f ∘ candidate m)).sum = _
  rw [← Multiset.map_map, hist]
  simpa using weighted_replicates (smallCycles m) f

private theorem scaled_lcm (a b : ℕ) (ha : 0<a) (hb : 0<b) :
    (a:ℚ)*(1/(a.lcm b:ℕ)) = (a.gcd b:ℚ)/b := by
  rw [mul_one_div, div_eq_div_iff]
  · exact_mod_cast (Nat.gcd_mul_lcm a b).symm
  · exact_mod_cast (Nat.ne_of_gt (Nat.lcm_pos ha hb))
  · exact_mod_cast (Nat.ne_of_gt hb)

theorem a_mul_small {m n : ℕ} [NeZero m] [NeZero n]
    (hm : m ∈ ([1,2,3,4,5,6,10] : List ℕ)) (h : m.Coprime n) :
    (OMA.S_oeis_a015134.a (m*n) : ℚ) = ∑ w : ZMod n × ZMod n,
      ((smallCycles m).map (fun t =>
        (Nat.gcd t (minimalPeriod (pairMove n) w) : ℚ) / minimalPeriod (pairMove n) w)).sum := by
  rw [a_mul_coprime h, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro w _
  let L := minimalPeriod (pairMove n) w
  have inj : Injective (pairMove n) := by
    intro x y e
    have e₂ : x.2 = y.2 := congrArg Prod.fst e
    have e₁ : x.1+x.2 = y.1+y.2 := congrArg Prod.snd e
    exact Prod.ext (add_right_cancel (e₂ ▸ e₁)) e₂
  have hL : 0<L := minimalPeriod_pos_iff_mem_periodicPts.mpr (by
    rw [injective_iff_periodicPts_eq_univ.mp inj]; trivial)
  have pos : ∀ t ∈ smallCycles m, 0<t := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  change (∑ v : ZMod m × ZMod m, (1:ℚ)/(Nat.lcm (minimalPeriod (pairMove m) v) L : ℕ)) = _
  rw [small_profile m hm (fun r => (1:ℚ)/(Nat.lcm r L : ℕ))]
  congr 1
  exact List.map_congr_left (fun t ht => scaled_lcm t L (pos t ht) hL)

private theorem sum_ratios (ts : List ℕ) (L : ℕ) :
    (ts.map (fun t => (Nat.gcd t L : ℚ)/L)).sum = (gcdWeight ts L : ℚ)/L := by
  induction ts with
  | nil => simp [gcdWeight]
  | cons t ts ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    simp [gcdWeight, add_div]

theorem a_mul_small_weight {m n : ℕ} [NeZero m] [NeZero n]
    (hm : m ∈ ([1,2,3,4,5,6,10] : List ℕ)) (h : m.Coprime n) :
    (OMA.S_oeis_a015134.a (m*n) : ℚ) = ∑ w : ZMod n × ZMod n,
      (gcdWeight (smallCycles m) (minimalPeriod (pairMove n) w) : ℚ) /
        minimalPeriod (pairMove n) w := by
  rw [a_mul_small hm h]
  exact Finset.sum_congr rfl (fun w _ => sum_ratios _ _)

end A015134

namespace A015134
open Function

theorem fiveSpectrum (k : ℕ) (f : ℕ → ℚ) :
    (∑ v : Pair5 (k+1), f (minimalPeriod move5 v)) =
    (∑ v : Pair5 k, f (minimalPeriod move5 v)) +
    (5:ℚ)^(2*k)*(4*f (4*5^k)+20*f (20*5^k)) := by
  classical
  let u := f (4*5^k)
  let w := f (20*5^k)
  let addWeight (lo : ZMod 5 × ZMod 5) : ℚ :=
    if lo = 0 then 0 else if lo.1+3*lo.2=0 then u else w
  have wt (hi : Pair5 k) (lo : ZMod 5 × ZMod 5) :
      f (minimalPeriod move5 (joinPair k lo hi)) =
        (if lo=0 then f (minimalPeriod move5 hi) else 0) + addWeight lo := by
    by_cases hl : lo=0
    · subst lo
      have h := invLength_join_zero k hi
      simp only [invLength,one_div,inv_inj,Nat.cast_inj] at h
      simp [addWeight,h]
    · have hn : lo.1≠0 ∨ lo.2≠0 := by by_contra! eq; exact hl (Prod.ext eq.1 eq.2)
      have h := primitive_period_five k (joinPair k lo hi) (by simpa only [joinPair,low_joinDigit] using hn)
      change minimalPeriod move5 (joinPair k lo hi) = _ at h
      simp only [joinPair,low_joinDigit] at h
      change minimalPeriod move5 (joinPair k lo hi) = _ at h
      rw [h]
      have size : 4*5^(k+1) = 20*5^k := by rw [pow_succ]; ring
      by_cases hs : lo.1+3*lo.2=0 <;> simp [addWeight,hl,hs,u,w,size]
  have row (hi : Pair5 k) : (∑ lo, f (minimalPeriod move5 (joinPair k lo hi))) =
      f (minimalPeriod move5 hi)+(4*u+20*w) := by
    simp_rw [wt hi]
    rw [Finset.sum_add_distrib]
    simp [addWeight,finiteWeights]
  calc
    _ = ∑ d : (ZMod 5 × ZMod 5) × Pair5 k, f (minimalPeriod move5 (joinPair k d.1 d.2)) :=
      ((pairDigits k).symm.sum_comp (fun v => f (minimalPeriod move5 v))).symm
    _ = ∑ hi : Pair5 k, (f (minimalPeriod move5 hi)+(4*u+20*w)) := by
      rw [Fintype.sum_prod_type, Finset.sum_comm]
      exact Finset.sum_congr rfl (fun hi _ => row hi)
    _ = _ := by rw [Finset.sum_add_distrib]; simp [Pair5,ZMod.card,u,w,two_mul,pow_add]; ring

end A015134

namespace A015134
open Function OMA.S_oeis_a015134

private noncomputable def mixedWeight (m : ℕ) [NeZero m] (L : ℕ) : ℚ :=
  ∑ v : ZMod m × ZMod m, (1:ℚ) / Nat.lcm (minimalPeriod (pairMove m) v) L

private theorem mixed_sum {m n : ℕ} [NeZero m] [NeZero n] (h : m.Coprime n) :
    (a (m*n) : ℚ) = ∑ v : ZMod n × ZMod n, mixedWeight m (minimalPeriod (pairMove n) v) := by
  rw [a_mul_coprime h, Finset.sum_comm]
  rfl

private theorem mixedWeight_eq {m : ℕ} [NeZero m] (ts : List ℕ) (ts_pos : ∀ t ∈ ts, 0<t)
    (profile : ∀ f : ℕ → ℚ, (∑ v : ZMod m × ZMod m, f (minimalPeriod (pairMove m) v)) =
      (ts.map (fun t : ℕ => (t:ℚ)*f t)).sum) {L : ℕ} (hl : 0<L) :
    mixedWeight m L = (gcdWeight ts L : ℚ) / L := by
  have one (t : ℕ) (ht : 0<t) : (t:ℚ)* (1/(Nat.lcm t L : ℕ)) = (Nat.gcd t L : ℕ) / (L:ℚ) := by
    have hmul : (Nat.gcd t L : ℚ)*(Nat.lcm t L : ℚ) = (t:ℚ)*L := by
      exact_mod_cast Nat.gcd_mul_lcm t L
    have hL : (L:ℚ) ≠ 0 := by exact_mod_cast hl.ne'
    have hc : (Nat.lcm t L : ℚ) ≠ 0 := by exact_mod_cast (Nat.lcm_pos ht hl).ne'
    field_simp
    linarith
  change (∑ v : ZMod m × ZMod m, (fun t => (1:ℚ)/(Nat.lcm t L : ℕ))
    (minimalPeriod (pairMove m) v)) = _
  refine (profile (fun t : ℕ => (1:ℚ)/(Nat.lcm t L : ℕ))).trans ?_
  clear profile
  induction ts with
  | nil => simp [gcdWeight]
  | cons t s ih =>
    have ht := ts_pos t (by simp)
    have hs (i : ℕ) (hi : i ∈ s) : 0 < i := ts_pos i (by simp [hi])
    change (t:ℚ)*(1/(Nat.lcm t L : ℕ)) +
      (s.map (fun i : ℕ => (i:ℚ)*(1/(Nat.lcm i L : ℕ)))).sum =
      ↑(Nat.gcd t L + gcdWeight s L) / L
    rw [one t ht, ih hs, Nat.cast_add, add_div]

theorem mixed_good_step {m p : ℕ} [NeZero m] [NeZero p] (cop : m.Coprime p)
    (k d : ℕ) (ts : List ℕ) (ts_pos : ∀ t ∈ ts, 0<t)
    (profile : ∀ f : ℕ → ℚ, (∑ v : ZMod m × ZMod m, f (minimalPeriod (pairMove m) v)) =
      (ts.map (fun t : ℕ => (t:ℚ)*f t)).sum)
    (prim : ∀ v : GoodCount.Pairs p (k+1),
      ((v.1.val : ZMod p) ≠ 0 ∨ (v.2.val : ZMod p) ≠ 0) →
      minimalPeriod GoodCount.move v = d*p^k) (hd : 0<d) :
    (a (m*p^(k+1)):ℚ) = a (m*p^k) +
      ((p:ℚ)^2-1)*(p:ℚ)^k/d * gcdWeight ts (d*p^k) := by
  rw [mixed_sum (cop.pow_right (k+1)), mixed_sum (cop.pow_right k)]
  have hstep := GoodCount.sum_period_step p k (d*p^k) (mixedWeight m) prim
  rw [hstep]
  congr 1
  have hp := Nat.pos_of_ne_zero (NeZero.ne p)
  rw [mixedWeight_eq ts ts_pos profile (Nat.mul_pos hd (pow_pos hp k))]
  push_cast
  have hP : (p:ℚ) ≠ 0 := by exact_mod_cast hp.ne'
  have hD : (d:ℚ) ≠ 0 := by exact_mod_cast hd.ne'
  rw [two_mul k, pow_add]
  field_simp

theorem mixed_five_step {m : ℕ} [NeZero m] (cop : m.Coprime 5) (k : ℕ) (ts : List ℕ)
    (ts_pos : ∀ t ∈ ts, 0<t)
    (profile : ∀ f : ℕ → ℚ, (∑ v : ZMod m × ZMod m, f (minimalPeriod (pairMove m) v)) =
      (ts.map (fun t : ℕ => (t:ℚ)*f t)).sum) :
    (a (m*5^(k+1)):ℚ) = a (m*5^k) + (5:ℚ)^k *
      ((gcdWeight ts (4*5^k):ℚ) + gcdWeight ts (20*5^k)) := by
  rw [mixed_sum (cop.pow_right (k+1)), mixed_sum (cop.pow_right k)]
  have step := fiveSpectrum k (mixedWeight m)
  change (∑ z : Pair5 (k+1), mixedWeight m (minimalPeriod move5 z)) =
    (∑ z : Pair5 k, mixedWeight m (minimalPeriod move5 z)) + _
  rw [step]
  congr 1
  rw [mixedWeight_eq ts ts_pos profile (show 0<4*5^k by positivity),
      mixedWeight_eq ts ts_pos profile (show 0<20*5^k by positivity)]
  push_cast
  rw [two_mul k,pow_add]
  field_simp

end A015134

namespace A015134
open OMA.S_oeis_a015134 Function

theorem value_small (m : ℕ) [NeZero m] (hm : m ∈ ([1,2,3,4,5,6,10] : List ℕ))
    (pos : ∀ t ∈ smallCycles m, 0<t) : (a m : ℚ) = (smallCycles m).length := by
  rw [FiveCount.a_eq_sum_inverse_period, small_profile m hm (fun n => (1:ℚ)/n)]
  have eqn : ((smallCycles m).map (fun t : ℕ => (t:ℚ)*(1/t))) =
      (smallCycles m).map (fun _ => (1:ℚ)) := by
    apply List.map_congr_left
    intro t ht
    have ht' : (0:ℚ)<t := by exact_mod_cast pos t ht
    field_simp
  rw [eqn]
  simp

theorem goodClosed {m p d : ℕ} [NeZero m] [NeZero p] (cop : m.Coprime p)
    (hm : m ∈ ([1,2,3,4,5,6,10] : List ℕ)) (hp : ∀ t ∈ smallCycles m, 0<t) (hd : 0<d)
    (prim : ∀ k, ∀ z : GoodCount.Pairs p (k+1),
      ((z.1.val : ZMod p) ≠ 0 ∨ (z.2.val : ZMod p) ≠ 0) →
      minimalPeriod GoodCount.move z = d*p^k)
    {u v w q : ℕ}
    (weight : ∀ k, gcdWeight (smallCycles m) (d*p^k) = bucket u v w q k)
    (g : ℕ → ℚ) (g0 : ((smallCycles m).length : ℚ) = g 0)
    (gs : ∀ k, g (k+1) = g k + ((p:ℚ)^2-1)*(p:ℚ)^k/d*(bucket u v w q k : ℕ)) :
    ∀ k, (a (m*p^k) : ℚ) = g k := by
  intro k
  induction k with
  | zero => simpa using (value_small m hm hp).trans g0
  | succ k ih =>
    rw [mixed_good_step cop k d (smallCycles m) hp (small_profile m hm) (prim k) hd,
      ih, weight, gs]

theorem fiveClosed {m : ℕ} [NeZero m] (cop : m.Coprime 5)
    (hm : m ∈ ([1,2,3,4,5,6,10] : List ℕ)) (hp : ∀ t ∈ smallCycles m, 0<t)
    {w : ℕ} (short : ∀ k, gcdWeight (smallCycles m) (4*5^k) = bucket w w w w k)
    (long : ∀ k, gcdWeight (smallCycles m) (20*5^k) = bucket w w w w k)
    (g : ℕ → ℚ) (g0 : ((smallCycles m).length : ℚ) = g 0)
    (gs : ∀ k, g (k+1)=g k+(5:ℚ)^k*((w:ℚ)+w)) :
    ∀ k, (a (m*5^k) : ℚ) = g k := by
  have eqb (k : ℕ) : bucket w w w w k = w := by
    rcases k with _|_|k <;> try rfl
    rcases k with _|k <;> rfl
  intro k
  induction k with
  | zero => simpa using (value_small m hm hp).trans g0
  | succ k ih =>
    rw [mixed_five_step cop k (smallCycles m) hp (small_profile m hm), ih, short, long, eqb, gs]

end A015134

namespace A015134
open OMA.S_oeis_a015134

private def threeTwoValue (k : ℕ) : ℚ :=
  match k with
  | 0 => 2
  | 1 => 4
  | 2 => 10
  | _+3 => 3*(3*(2:ℚ)^k-14)

theorem threeTwo : ∀ k : ℕ, 3 ≤ k → (a (3*2^k) : ℚ) = 3*(3*(2:ℚ)^k-14) := by
  have h : ∀ k, (a (3*2^k) : ℚ) = threeTwoValue k := by
    apply goodClosed (d:=3) (u:=2) (v:=3) (w:=5) (q:=9)
      (by decide) (by decide) (by decide) (by decide) GoodPeriods.primitive_period_two
    · apply weightTable <;> decide +kernel
    · norm_num [smallCycles,threeTwoValue]
    · intro k
      rcases k with _|_|_|k <;>
        norm_num [threeTwoValue,bucket,pow_succ] <;> ring
  intro k hk
  obtain ⟨j,rfl⟩ : ∃ j, k=j+3 := ⟨k-3,by omega⟩
  exact h (j+3)

private def pureThreeValue (k : ℕ) : ℚ := ((3:ℚ)^k+1)/2

theorem pureThree : ∀ k : ℕ, (a (3^k) : ℚ) = ((3:ℚ)^k+1)/2 := by
  have h : ∀ k, (a (1*3^k) : ℚ) = pureThreeValue k := by
    apply goodClosed (d:=8) (u:=1) (v:=1) (w:=1) (q:=1)
      (by decide) (by decide) (by decide) (by decide) GoodPeriods.primitive_period_three
    · apply weightTable <;> decide +kernel
    · norm_num [smallCycles,pureThreeValue]
    · intro k
      rcases k with _|_|_|k <;>
        norm_num [pureThreeValue,bucket,pow_succ] <;> ring
  simpa only [one_mul,pureThreeValue] using h

private def twoThreeValue (k : ℕ) : ℚ :=
  match k with
  | 0 => 2
  | _+1 => 2*((3:ℚ)^k-1)

theorem twoThree : ∀ k : ℕ, 1 ≤ k → (a (2*3^k) : ℚ) = 2*((3:ℚ)^k-1) := by
  have h : ∀ k, (a (2*3^k) : ℚ) = twoThreeValue k := by
    apply goodClosed (d:=8) (u:=2) (v:=4) (w:=4) (q:=4)
      (by decide) (by decide) (by decide) (by decide) GoodPeriods.primitive_period_three
    · apply weightTable <;> decide +kernel
    · norm_num [smallCycles,twoThreeValue]
    · intro k
      rcases k with _|_|_|k <;>
        norm_num [twoThreeValue,bucket,pow_succ] <;> ring
  intro k hk
  obtain ⟨j,rfl⟩ : ∃ j, k=j+1 := ⟨k-1,by omega⟩
  exact h (j+1)

private def fiveThreeValue (k : ℕ) : ℚ := ((3:ℚ)^(k+2)-3)/2

theorem fiveThree : ∀ k : ℕ, (a (5*3^k) : ℚ) = ((3:ℚ)^(k+2)-3)/2 := by
  have h : ∀ k, (a (5*3^k) : ℚ) = fiveThreeValue k := by
    apply goodClosed (d:=8) (u:=9) (v:=9) (w:=9) (q:=9)
      (by decide) (by decide) (by decide) (by decide) GoodPeriods.primitive_period_three
    · apply weightTable <;> decide +kernel
    · norm_num [smallCycles,fiveThreeValue]
    · intro k
      rcases k with _|_|_|k <;>
        norm_num [fiveThreeValue,bucket,pow_succ] <;> ring
  exact h

private def tenThreeValue (k : ℕ) : ℚ :=
  match k with
  | 0 => 6
  | _+1 => 6*((3:ℚ)^(k+1)-5)

theorem tenThree : ∀ k : ℕ, 1 ≤ k → (a (10*3^k) : ℚ) = 6*((3:ℚ)^(k+1)-5) := by
  have h : ∀ k, (a (10*3^k) : ℚ) = tenThreeValue k := by
    apply goodClosed (d:=8) (u:=18) (v:=36) (w:=36) (q:=36)
      (by decide) (by decide) (by decide) (by decide) GoodPeriods.primitive_period_three
    · apply weightTable <;> decide +kernel
    · norm_num [smallCycles,tenThreeValue]
    · intro k
      rcases k with _|_|_|k <;>
        norm_num [tenThreeValue,bucket,pow_succ] <;> ring
  intro k hk
  obtain ⟨j,rfl⟩ : ∃ j, k=j+1 := ⟨k-1,by omega⟩
  exact h (j+1)

private def twoFiveValue (k : ℕ) : ℚ := (5:ℚ)^k+1

theorem twoFive : ∀ k : ℕ, (a (2*5^k) : ℚ) = (5:ℚ)^k+1 := by
  have h : ∀ k, (a (2*5^k) : ℚ) = twoFiveValue k := by
    apply fiveClosed (w:=2) (by decide) (by decide) (by decide)
    · apply weightTable <;> decide +kernel
    · apply weightTable <;> decide +kernel
    · norm_num [smallCycles,twoFiveValue]
    · intro k
      rcases k with _|_|_|k <;>
        norm_num [twoFiveValue,bucket,pow_succ] <;> ring
  exact h

private def threeFiveValue (k : ℕ) : ℚ := ((5:ℚ)^(k+1)-1)/2

theorem threeFive : ∀ k : ℕ, (a (3*5^k) : ℚ) = ((5:ℚ)^(k+1)-1)/2 := by
  have h : ∀ k, (a (3*5^k) : ℚ) = threeFiveValue k := by
    apply fiveClosed (w:=5) (by decide) (by decide) (by decide)
    · apply weightTable <;> decide +kernel
    · apply weightTable <;> decide +kernel
    · norm_num [smallCycles,threeFiveValue]
    · intro k
      rcases k with _|_|_|k <;>
        norm_num [threeFiveValue,bucket,pow_succ] <;> ring
  exact h

private def fourFiveValue (k : ℕ) : ℚ := 3*(5:ℚ)^k+1

theorem fourFive : ∀ k : ℕ, (a (4*5^k) : ℚ) = 3*(5:ℚ)^k+1 := by
  have h : ∀ k, (a (4*5^k) : ℚ) = fourFiveValue k := by
    apply fiveClosed (w:=6) (by decide) (by decide) (by decide)
    · apply weightTable <;> decide +kernel
    · apply weightTable <;> decide +kernel
    · norm_num [smallCycles,fourFiveValue]
    · intro k
      rcases k with _|_|_|k <;>
        norm_num [fourFiveValue,bucket,pow_succ] <;> ring
  exact h

private def sixFiveValue (k : ℕ) : ℚ := (5:ℚ)^(k+1)-1

theorem sixFive : ∀ k : ℕ, (a (6*5^k) : ℚ) = (5:ℚ)^(k+1)-1 := by
  have h : ∀ k, (a (6*5^k) : ℚ) = sixFiveValue k := by
    apply fiveClosed (w:=10) (by decide) (by decide) (by decide)
    · apply weightTable <;> decide +kernel
    · apply weightTable <;> decide +kernel
    · norm_num [smallCycles,sixFiveValue]
    · intro k
      rcases k with _|_|_|k <;>
        norm_num [sixFiveValue,bucket,pow_succ] <;> ring
  exact h

private def pureSevenValue (k : ℕ) : ℚ := ((7:ℚ)^k+1)/2

theorem pureSeven : ∀ k : ℕ, (a (7^k) : ℚ) = ((7:ℚ)^k+1)/2 := by
  have h : ∀ k, (a (1*7^k) : ℚ) = pureSevenValue k := by
    apply goodClosed (d:=16) (u:=1) (v:=1) (w:=1) (q:=1)
      (by decide) (by decide) (by decide) (by decide) GoodPeriods.primitive_period_seven
    · apply weightTable <;> decide +kernel
    · norm_num [smallCycles,pureSevenValue]
    · intro k
      rcases k with _|_|_|k <;>
        norm_num [pureSevenValue,bucket,pow_succ] <;> ring
  simpa only [one_mul,pureSevenValue] using h

private def twoSevenValue (k : ℕ) : ℚ := (7:ℚ)^k+1

theorem twoSeven : ∀ k : ℕ, (a (2*7^k) : ℚ) = (7:ℚ)^k+1 := by
  have h : ∀ k, (a (2*7^k) : ℚ) = twoSevenValue k := by
    apply goodClosed (d:=16) (u:=2) (v:=2) (w:=2) (q:=2)
      (by decide) (by decide) (by decide) (by decide) GoodPeriods.primitive_period_seven
    · apply weightTable <;> decide +kernel
    · norm_num [smallCycles,twoSevenValue]
    · intro k
      rcases k with _|_|_|k <;>
        norm_num [twoSevenValue,bucket,pow_succ] <;> ring
  exact h

theorem bartell2023_all : Bartell2023 :=
  ⟨threeTwo,pureThree,twoThree,fiveThree,tenThree,orbitCount_five_pow,
    twoFive,threeFive,fourFive,sixFive,pureSeven,twoSeven⟩

end A015134

theorem OMA.solution : OMA.R_oeis_a015134_R1.H1 := A015134.bartell2023_all
