import OMAReductions.R_oeis_a015134_R1
import Mathlib

/-! A proof of Elliot Nutt's lower bound for the Fibonacci orbit count A015134.
Credit: @jiyongparkphysics. The official orbit-count formalization is due to
@jsnider3 and the reduction isolating this inequality is due to @NOELOO6. -/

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

end A015134

namespace A015134.FivePeriods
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

end A015134.FivePeriods

namespace A015134
export FivePeriods (primitive_period_five)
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

end GoodCount
end A015134

namespace A015134.GoodPeriods
open Function

abbrev QA (R : Type*) [CommRing R] := QuadraticAlgebra R (1 : R) 1
abbrev w {R : Type*} [CommRing R] : QA R := QuadraticAlgebra.omega

abbrev move {R : Type*} [Add R] (v : R × R) : R × R := (v.2, v.1+v.2)
def encode {R : Type*} [CommRing R] (v : R × R) : QA R := ⟨v.1,v.2⟩

theorem encode_iterate {R : Type*} [CommRing R] (z : R × R) (m : ℕ) :
    encode (move^[m] z) = w^m * encode z := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [iterate_succ_apply', pow_succ', mul_assoc, ← ih]
    generalize move^[m] z = v
    simp [encode, QuadraticAlgebra.omega_mul_mk]

end A015134.GoodPeriods

namespace A015134

open Function

/-- The number of cycles of the square of the Fibonacci move, expressed as the
sum of the inverse period over all residue pairs. -/
noncomputable def secondCount (n : ℕ) [NeZero n] : ℚ :=
  ∑ z : ZMod n × ZMod n, (1:ℚ) / minimalPeriod ((pairMove n)^[2]) z

theorem pairMove_injective (n : ℕ) : Injective (pairMove n) := by
  intro x y e
  have e₂ : x.2 = y.2 := congrArg Prod.fst e
  have e₁ : x.1+x.2 = y.1+y.2 := congrArg Prod.snd e
  exact Prod.ext (add_right_cancel (e₂ ▸ e₁)) e₂

theorem pair_period_pos (n : ℕ) [NeZero n] (z : ZMod n × ZMod n) :
    0 < minimalPeriod (pairMove n) z :=
  minimalPeriod_pos_of_mem_periodicPts ((pairMove_injective n).mem_periodicPts z)

theorem second_period_pos (n : ℕ) [NeZero n] (z : ZMod n × ZMod n) :
    0 < minimalPeriod ((pairMove n)^[2]) z :=
  minimalPeriod_pos_of_mem_periodicPts (((pairMove_injective n).iterate 2).mem_periodicPts z)

theorem inverse_second_period (n : ℕ) (z : ZMod n × ZMod n) :
    (1:ℚ) / minimalPeriod ((pairMove n)^[2]) z =
      (Nat.gcd (minimalPeriod (pairMove n) z) 2 : ℚ) / minimalPeriod (pairMove n) z := by
  rw [minimalPeriod_iterate_eq_div_gcd (by decide : 2 ≠ 0), Nat.cast_div (Nat.gcd_dvd_left _ _)]
  · simp [div_eq_mul_inv, mul_comm]
  · exact_mod_cast (Nat.gcd_pos_of_pos_right (minimalPeriod (pairMove n) z) (by decide : 0<2)).ne'

theorem secondCount_eq (n : ℕ) [NeZero n] : secondCount n =
    ∑ z : ZMod n × ZMod n, (Nat.gcd (minimalPeriod (pairMove n) z) 2 : ℚ) /
      minimalPeriod (pairMove n) z :=
  Finset.sum_congr rfl (fun z _ => inverse_second_period n z)

end A015134

namespace A015134.NuttPrime
open Function
open scoped QuadraticAlgebra
open GoodPeriods

private theorem encode_inj {R : Type*} [CommRing R] : Injective (encode (R := R)) :=
  fun _ _ h => Prod.ext (congrArg QuadraticAlgebra.re h) (congrArg QuadraticAlgebra.im h)
private def reduceQA (R : Type*) [CommRing R] : QA ℤ →+* QA R where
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


private theorem order_mod_prime {p : ℕ} (hp : Nat.Prime p) (h5 : p ≠ 5) :
    ∃ l : ℕ, 0 < l ∧ l ≤ p+1 ∧ (w : QA (ZMod p))^(2*l) = 1 := by
  let : Fact p.Prime := ⟨hp⟩
  by_cases h2 : p=2
  · subst p
    exact ⟨3,by decide,by decide,by decide⟩
  let R := QA (ZMod p)
  let : CharP R p := charP_of_injective_algebraMap
    (QuadraticAlgebra.algebraMap_injective (a:=1) (b:=1) (R:=ZMod p)) p
  let u : R := w
  let B : R := 2*u-1
  let σ := frobenius R p
  have hu : u*u=1+u := by simp [u,R,w,QuadraticAlgebra.omega_mul_omega_eq_algebraMap]
  have hB : B^2=5 := by dsimp [B]; linear_combination 4*hu
  have uunit : IsUnit u := ⟨⟨u,u-1,by linear_combination hu, by linear_combination hu⟩,rfl⟩
  have twoUnit : IsUnit (2:R) := by
    have ht : (2:ZMod p) ≠ 0 := by
      change ((2:ℕ):ZMod p) ≠ 0
      rw [Ne,ZMod.natCast_eq_zero_iff]
      exact fun h => h2 ((Nat.dvd_prime (by decide : Nat.Prime 2)).mp h |>.resolve_left hp.ne_one)
    simpa only [map_ofNat] using (isUnit_iff_ne_zero.mpr ht).map (algebraMap (ZMod p) R)
  have hfive : (5:ZMod p) ≠ 0 := by
    change ((5:ℕ):ZMod p) ≠ 0
    rw [Ne,ZMod.natCast_eq_zero_iff]
    exact fun h => h5 ((Nat.dvd_prime (by decide : Nat.Prime 5)).mp h |>.resolve_left hp.ne_one)
  obtain ⟨k,hk⟩ := hp.odd_of_ne_two h2
  have hs : ((5:ZMod p)^k)^2 = 1 := by
    rw [← pow_mul,show k*2=p-1 by omega]
    exact ZMod.pow_card_sub_one_eq_one hfive
  have hfb : σ B = B * (5:R)^k := by
    change B^p = _
    calc B^p = B^(2*k+1) := congrArg (B^·) hk
         _ = _ := by rw [pow_succ,pow_mul,hB,mul_comm]
  have hwF : 2 * σ u - 1 = σ B := by simp only [B,map_sub,map_mul,map_ofNat,map_one]
  rcases sq_eq_one_iff.mp hs with hs | hs
  · have hsq : (5:R)^k=1 := by simpa only [map_pow,map_ofNat,map_neg,map_one] using congrArg (algebraMap (ZMod p) R) hs
    have hsU : σ u=u := twoUnit.mul_left_cancel (by rw [hsq,mul_one] at hfb; dsimp [B] at hfb; linear_combination hwF+hfb)
    have hpow : u^(p-1)=1 := by
      apply uunit.mul_right_cancel
      rw [one_mul,← pow_succ,show p-1+1=p by omega]
      exact hsU
    refine ⟨p-1,by have := hp.two_le; omega, by omega, ?_⟩
    change u^(2*(p-1))=1
    rw [mul_comm,pow_mul,hpow,one_pow]
  · have hsq : (5:R)^k= -1 := by simpa only [map_pow,map_ofNat,map_neg,map_one] using congrArg (algebraMap (ZMod p) R) hs
    have hsU : σ u=1-u := twoUnit.mul_left_cancel (by rw [hsq,mul_neg_one] at hfb; dsimp [B] at hfb; linear_combination hwF+hfb)
    have hpow : u^(p+1)= -1 := by
      rw [pow_succ, show u^p=1-u from hsU]
      linear_combination -hu
    refine ⟨p+1,by omega,le_rfl,?_⟩
    change u^(2*(p+1))=1
    rw [mul_comm,pow_mul,hpow]; norm_num

private theorem lift_base {p t : ℕ} (h : (w : QA (ZMod p))^t=1) :
    ∃ u : QA ℤ, (w : QA ℤ)^t=1+p*u := by
  let z := (w : QA ℤ)^t-1
  have hz : reduceQA (ZMod p) z=0 := by
    simp only [z,map_sub,map_pow,map_one]
    rw [show reduceQA (ZMod p) (w : QA ℤ) = w by ext <;> simp [reduceQA,w], h, sub_self]
  have hr : (z.re : ZMod p)=0 := congrArg QuadraticAlgebra.re hz
  have hi : (z.im : ZMod p)=0 := congrArg QuadraticAlgebra.im hz
  obtain ⟨x,hx⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp hr
  obtain ⟨y,hy⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp hi
  refine ⟨⟨x,y⟩,?_⟩
  have he : z=(p : QA ℤ)*⟨x,y⟩ := by
    ext <;> simp [hx,hy]
  dsimp only [z] at he
  linear_combination he

private theorem lift_power {p t : ℕ} (h : (w : QA (ZMod p))^t=1) (k : ℕ) :
    (w : QA (ZMod (p^(k+1))))^(t*p^k)=1 := by
  have cert (i : ℕ) : ∃ u : QA ℤ, (w : QA ℤ)^(t*p^i)=1+(p : QA ℤ)^(i+1)*u := by
    induction i with
    | zero => simpa using lift_base h
    | succ i ih =>
      obtain ⟨u,hu⟩ := ih
      obtain ⟨v,hv⟩ := taylor2 ((p : QA ℤ)^(i+1)*u) p
      refine ⟨u+(p : QA ℤ)^i*u^2*v,?_⟩
      rw [show t*p^(i+1)=t*p^i*p by rw [pow_succ]; ring, pow_mul,hu,hv]
      simp only [pow_succ]
      ring
  obtain ⟨u,hu⟩ := cert k
  let R := ZMod (p^(k+1))
  have hp0 : (p : QA R)^(k+1)=0 := by
    have hb : (p : R)^(k+1)=0 := by exact_mod_cast (ZMod.natCast_self (p^(k+1)))
    calc (p : QA R)^(k+1) = (algebraMap R (QA R)) ((p:R)^(k+1)) := by
           rw [map_pow]
           exact congrArg (·^(k+1)) (map_natCast (algebraMap R (QA R)) p).symm
         _ = 0 := by rw [hb,map_zero]
  have hh := congrArg (reduceQA R) hu
  simpa only [map_pow,map_one,map_natCast,map_add,map_mul,
    show reduceQA R (w : QA ℤ)=w by ext <;> simp [reduceQA,w], hp0, zero_mul,add_zero] using hh

theorem squared_period_bound {p : ℕ} (hp : Nat.Prime p) (h5 : p≠5) (k : ℕ)
    (z : ZMod (p^(k+1)) × ZMod (p^(k+1))) :
    minimalPeriod ((pairMove _)^[2]) z ≤ (p+1)*p^k := by
  obtain ⟨l,hl,hle,hh⟩ := order_mod_prime hp h5
  have hreturn : IsPeriodicPt ((pairMove _)^[2]) (l*p^k) z := by
    change ((move^[2])^[l*p^k]) z=z
    rw [← iterate_mul,← encode_inj.eq_iff, encode_iterate, ← Nat.mul_assoc,
      lift_power hh k, one_mul]
  exact (hreturn.minimalPeriod_le (Nat.mul_pos hl (pow_pos hp.pos _))).trans
    (Nat.mul_le_mul_right _ hle)

end A015134.NuttPrime

namespace A015134.NuttPrime
open Function
open GoodCount

theorem weight_shell_lower (p k : ℕ) [NeZero p] (w : ℕ → ℚ) (c : ℚ)
    (hbound : ∀ z : Pairs p (k+1), c ≤ w (minimalPeriod GoodCount.move z)) :
    (∑ z : Pairs p k, w (minimalPeriod GoodCount.move z)) + ((p:ℚ)^2-1)*(p:ℚ)^(2*k)*c
    ≤ ∑ z : Pairs p (k+1), w (minimalPeriod GoodCount.move z) := by
  classical
  have row (hi : Pairs p k) :
      w (minimalPeriod GoodCount.move hi) + ((p:ℚ)^2-1)*c ≤
      ∑ lo : ZMod p × ZMod p, w (minimalPeriod GoodCount.move (join p k lo hi)) := by
    calc
      _ = ∑ lo : ZMod p × ZMod p, ((if lo=0 then w (minimalPeriod GoodCount.move hi)-c else 0)+c) := by
        rw [Finset.sum_add_distrib]
        simp [ZMod.card]
        ring
      _ ≤ _ := by
        apply Finset.sum_le_sum
        intro lo _
        by_cases h : lo=0
        · simp [h,period_join_zero]
        · simpa [h] using hbound (join p k lo hi)
  calc
    _ = ∑ hi : Pairs p k, (w (minimalPeriod GoodCount.move hi) + ((p:ℚ)^2-1)*c) := by
      rw [Finset.sum_add_distrib]
      congr 1
      simp [Pairs,ZMod.card,pow_mul]
      ring
    _ ≤ ∑ hi : Pairs p k, ∑ lo : ZMod p × ZMod p, w (minimalPeriod GoodCount.move (join p k lo hi)) :=
      Finset.sum_le_sum (fun hi _ => row hi)
    _ = ∑ d : (ZMod p × ZMod p) × Pairs p k, w (minimalPeriod GoodCount.move (join p k d.1 d.2)) := by
      symm
      rw [Fintype.sum_prod_type, Finset.sum_comm]
    _ = _ := (GoodCount.pairDigits p k).symm.sum_comp (fun z => w (minimalPeriod GoodCount.move z))

theorem secondCount_one : secondCount 1 = 1 := by
  have per (z : ZMod 1 × ZMod 1) : minimalPeriod ((pairMove 1)^[2]) z = 1 :=
    minimalPeriod_eq_one_iff_isFixedPt.mpr (Subsingleton.elim _ _)
  unfold secondCount
  simp_rw [per]
  simp

theorem five_step (k : ℕ) :
    secondCount (5^(k+1)) = secondCount (5^k) + 4*(5:ℚ)^k := by
  let w (t:ℕ) := (Nat.gcd t 2 : ℚ)/t
  have hs := fiveSpectrum k w
  have g4 : Nat.gcd (4*5^k) 2 = 2 := Nat.gcd_eq_right (dvd_mul_of_dvd_left (by decide : 2 ∣ 4) _)
  have g20 : Nat.gcd (20*5^k) 2 = 2 := Nat.gcd_eq_right (dvd_mul_of_dvd_left (by decide : 2 ∣ 20) _)
  rw [secondCount_eq,secondCount_eq]
  change (∑ z : Pair5 (k+1), w (minimalPeriod move5 z)) = (∑ z : Pair5 k, w (minimalPeriod move5 z)) + _
  rw [hs]
  congr 1
  simp only [w,g4,g20,Nat.cast_ofNat,Nat.cast_mul,Nat.cast_pow,two_mul k,pow_add]
  field_simp
  ring
end A015134.NuttPrime

namespace A015134
open Function

/-- For every prime power the square of the Fibonacci move has at least as
many cycles as the modulus. -/
theorem b_power_ge (p : ℕ) [Fact p.Prime] (k : ℕ) :
    ((p^k : ℕ) : ℚ) ≤ secondCount (p^k) := by
  have hp : p.Prime := Fact.out
  induction k with
  | zero => simp [NuttPrime.secondCount_one]
  | succ k ih =>
    by_cases hf : p=5
    · subst p
      rw [NuttPrime.five_step]
      push_cast at ih ⊢
      rw [pow_succ]
      linarith
    · let L := (p+1)*p^k
      let w (t : ℕ) := (Nat.gcd t 2 : ℚ)/t
      have hw (z : GoodCount.Pairs p (k+1)) : (1:ℚ)/L ≤ w (minimalPeriod GoodCount.move z) := by
        change _ ≤ (Nat.gcd (minimalPeriod (pairMove _) z) 2 : ℚ) / minimalPeriod (pairMove _) z
        rw [← inverse_second_period]
        exact one_div_le_one_div_of_le (by exact_mod_cast second_period_pos _ z)
          (by exact_mod_cast NuttPrime.squared_period_bound hp hf k z)
      have hs := NuttPrime.weight_shell_lower p k w (1 / (L:ℚ)) hw
      change (∑ z : GoodCount.Pairs p k, (Nat.gcd (minimalPeriod (pairMove _) z) 2 : ℚ) /
          minimalPeriod (pairMove _) z) + _ ≤ ∑ z : GoodCount.Pairs p (k+1),
          (Nat.gcd (minimalPeriod (pairMove _) z) 2 : ℚ) / minimalPeriod (pairMove _) z at hs
      rw [← secondCount_eq,← secondCount_eq] at hs
      have hpos : (0:ℚ) < p := by exact_mod_cast hp.pos
      have hcalc : ((p:ℚ)^2-1)*(p:ℚ)^(2*k)*(1/(L:ℚ)) = ((p:ℚ)-1)*(p:ℚ)^k := by
        dsimp only [L]
        push_cast
        rw [two_mul k,pow_add]
        field_simp
        ring
      rw [hcalc] at hs
      push_cast at ih ⊢
      rw [pow_succ]
      linarith

end A015134

namespace A015134
open Function OMA.S_oeis_a015134

/-- The zero cycle remains fixed under squaring. Every other cycle splits into
at most two cycles. -/
theorem secondCount_add_one_le (n : ℕ) [NeZero n] : secondCount n + 1 ≤ 2*(a n : ℚ) := by
  classical
  let L (z : ZMod n × ZMod n) := minimalPeriod (pairMove n) z
  have h0 : L 0=1 := minimalPeriod_eq_one_iff_isFixedPt.mpr (by simp [IsFixedPt,pairMove])
  calc
    _ = ∑ z : ZMod n × ZMod n, ((Nat.gcd (L z) 2 : ℚ)/(L z) + if z=0 then 1 else 0) := by
      rw [Finset.sum_add_distrib, secondCount_eq]
      simp [L]
    _ ≤ ∑ z : ZMod n × ZMod n, 2*((1:ℚ)/(L z)) := by
      apply Finset.sum_le_sum
      intro z _
      by_cases hz : z=0
      · subst z
        norm_num [h0]
      · simp only [if_neg hz, add_zero, mul_one_div]
        exact div_le_div_of_nonneg_right (by exact_mod_cast Nat.gcd_le_right (L z) (by decide : 0<2))
          (by positivity)
    _ = _ := by rw [FiveCount.a_eq_sum_inverse_period, Finset.mul_sum]

private theorem secondPeriod_pairCRT {m n : ℕ} (h : m.Coprime n) (z : ZMod (m*n) × ZMod (m*n)) :
    minimalPeriod ((pairMove (m*n))^[2]) z =
      Nat.lcm (minimalPeriod ((pairMove m)^[2]) (pairCRT h z).1)
        (minimalPeriod ((pairMove n)^[2]) (pairCRT h z).2) := by
  rw [← minimalPeriod_prodMap, minimalPeriod_eq_minimalPeriod_iff]
  have sem := (pairCRT_semiconj h).iterate_right 2
  rw [Prod.map_iterate] at sem
  intro t
  change _ = z ↔ _ = pairCRT h z
  rw [← (pairCRT h).injective.eq_iff, sem.iterate_right t z]

/-- Product cycles of lengths A and B split into gcd(A,B) cycles. In particular
the cycle count of the square is supermultiplicative on coprime moduli. -/
theorem secondCount_mul_ge {m n : ℕ} [NeZero m] [NeZero n] (h : m.Coprime n) :
    secondCount m * secondCount n ≤ secondCount (m*n) := by
  let lm (v : ZMod m × ZMod m) := minimalPeriod ((pairMove m)^[2]) v
  let ln (w : ZMod n × ZMod n) := minimalPeriod ((pairMove n)^[2]) w
  let weight (vw : (ZMod m × ZMod m) × (ZMod n × ZMod n)) :=
    (1:ℚ)/(Nat.lcm (lm vw.1) (ln vw.2) : ℕ)
  calc
    secondCount m * secondCount n =
        ∑ v : ZMod m × ZMod m, ∑ w : ZMod n × ZMod n, ((1:ℚ)/(lm v))*((1:ℚ)/(ln w)) := by
        unfold secondCount
        rw [Finset.sum_mul]
        simp_rw [Finset.mul_sum]
        rfl
    _ ≤ ∑ v : ZMod m × ZMod m, ∑ w : ZMod n × ZMod n, weight (v,w) := by
      apply Finset.sum_le_sum
      intro v _
      apply Finset.sum_le_sum
      intro w _
      have hp := second_period_pos m v
      have hq := second_period_pos n w
      have hpos : 0 < Nat.lcm (lm v) (ln w) := Nat.lcm_pos hp hq
      rw [div_mul_div_comm, one_mul]
      apply one_div_le_one_div_of_le (by exact_mod_cast hpos)
      exact_mod_cast (Nat.le_of_dvd (Nat.mul_pos hp hq)
        (Nat.lcm_dvd (Nat.dvd_mul_right _ _) (Nat.dvd_mul_left _ _)))
    _ = secondCount (m*n) := by
      unfold secondCount
      simp_rw [secondPeriod_pairCRT h]
      exact (((pairCRT h).sum_comp weight).trans (Fintype.sum_prod_type weight)).symm

/-- Nutt's bound follows from the prime-power lower bound for the square. -/
theorem nutt_of_prime_powers
    (primePower : ∀ (p : ℕ) [Fact p.Prime] (k : ℕ), ((p^k : ℕ) : ℚ) ≤ secondCount (p^k)) :
    Nutt := by
  have all_moduli : ∀ n : ℕ, ∀ [NeZero n], (n:ℚ) ≤ secondCount n := by
    apply Nat.recOnPrimeCoprime
    · intro h
      exact (h.out rfl).elim
    · intro p k hp _
      have : Fact p.Prime := ⟨hp⟩
      exact primePower p k
    · intro m n hm hn h ih₁ ih₂ _
      have : NeZero m := ⟨by omega⟩
      have : NeZero n := ⟨by omega⟩
      rw [Nat.cast_mul]
      exact (mul_le_mul ih₁ ih₂ (by positivity) ((by positivity : (0:ℚ) ≤ (m:ℚ)).trans ih₁)).trans
        (secondCount_mul_ge h)
  intro n hn
  have : NeZero n := ⟨by omega⟩
  have h := all_moduli n
  have hs := secondCount_add_one_le n
  linarith

end A015134

namespace A015134

/-- For every positive modulus the Fibonacci move has at least
`(n+1)/2` cycles, as conjectured by Nutt. -/
theorem nutt : OMA.S_oeis_a015134.Nutt :=
  nutt_of_prime_powers b_power_ge

end A015134

theorem OMA.solution : OMA.R_oeis_a015134_R1.H3 := A015134.nutt
