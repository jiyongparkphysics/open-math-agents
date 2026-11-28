import OMAStatements.S_oeis_a228222
import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Int.Interval
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Positivity
import Mathlib.RingTheory.PowerSeries.Basic

/-!
# Counting distinct second differences for OEIS A228222

Credit: @jiyongparkphysics
Source: https://oeis.org/A228222 (R. H. Hardin; conjectures by Colin Barker).

Two words of length seven have equal second differences exactly when they
differ by an integer affine function of the position. Subtracting the smallest
entry removes the constant part. Inside each fiber the feasible integer
slopes form an interval. Its number of vertices minus its number of adjacent
pairs is one. Counting those adjacent pairs in seven coordinate boxes gives
the quintic; taking sixth finite differences gives both claimed formulas.
-/



namespace OMA.S_oeis_a228222

abbrev IntWord := Fin 7 → ℤ

def diff2 (w : IntWord) (i : Fin 5) : ℤ :=
  w ⟨i.val, by omega⟩ - 2*w ⟨i.val+1, by omega⟩ + w ⟨i.val+2, by omega⟩

/-- Equal second differences mean that the coordinatewise difference is affine. -/
theorem diff2_eq_iff_affine (x y : IntWord) :
    diff2 x = diff2 y ↔ ∃ b s : ℤ, ∀ i : Fin 7, y i = x i + b + s*i.val := by
  constructor
  · intro h
    refine ⟨y 0 - x 0, (y 1 - x 1) - (y 0 - x 0), ?_⟩
    have h0 := congrFun h 0
    have h1 := congrFun h 1
    have h2 := congrFun h 2
    have h3 := congrFun h 3
    have h4 := congrFun h 4
    change x 0 - 2*x 1 + x 2 = y 0 - 2*y 1 + y 2 at h0
    change x 1 - 2*x 2 + x 3 = y 1 - 2*y 2 + y 3 at h1
    change x 2 - 2*x 3 + x 4 = y 2 - 2*y 3 + y 4 at h2
    change x 3 - 2*x 4 + x 5 = y 3 - 2*y 4 + y 5 at h3
    change x 4 - 2*x 5 + x 6 = y 4 - 2*y 5 + y 6 at h4
    intro i
    fin_cases i
    · change y 0 = x 0 + (y 0 - x 0) + ((y 1 - x 1) - (y 0 - x 0)) * 0 
      omega
    · change y 1 = x 1 + (y 0 - x 0) + ((y 1 - x 1) - (y 0 - x 0)) * 1 
      omega
    · change y 2 = x 2 + (y 0 - x 0) + ((y 1 - x 1) - (y 0 - x 0)) * 2 
      omega
    · change y 3 = x 3 + (y 0 - x 0) + ((y 1 - x 1) - (y 0 - x 0)) * 3 
      omega
    · change y 4 = x 4 + (y 0 - x 0) + ((y 1 - x 1) - (y 0 - x 0)) * 4 
      omega
    · change y 5 = x 5 + (y 0 - x 0) + ((y 1 - x 1) - (y 0 - x 0)) * 5 
      omega
    · change y 6 = x 6 + (y 0 - x 0) + ((y 1 - x 1) - (y 0 - x 0)) * 6 
      omega
  · rintro ⟨b,s,h⟩
    funext i
    simp only [diff2, h, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat]
    ring

/-- An integer slope is feasible exactly when every pair of coordinates of
the tilted word is at distance at most n, permitting translation into [0,n]. -/
def feasible (n : ℕ) (w : IntWord) (s : ℤ) : Prop :=
  ∀ i j : Fin 7, w i + s*i.val - (w j + s*j.val) ≤ n

/-- Feasible slopes have no missing integer between two feasible slopes. -/
theorem feasible_between (n : ℕ) (w : IntWord) {r s t : ℤ}
    (hr : feasible n w r) (ht : feasible n w t) (hrs : r ≤ s) (hst : s ≤ t) :
    feasible n w s := by
  intro i j
  by_cases hij : (i.val : ℤ) ≤ j.val
  · have hmul := mul_le_mul_of_nonpos_right hrs (sub_nonpos.mpr hij)
    linarith [hr i j]
  · have hmul := mul_le_mul_of_nonneg_right hst (sub_nonneg.mpr (le_of_not_ge hij))
    linarith [ht i j]

end OMA.S_oeis_a228222

namespace OMA.S_oeis_a228222

private theorem has_minimizer (w : Fin 7 → ℤ) :
    ∃ j : Fin 7, ∀ i : Fin 7, w j ≤ w i := by
  obtain ⟨j,_,h⟩ := Finset.exists_min_image Finset.univ w Finset.univ_nonempty
  exact ⟨j, fun i => h i (Finset.mem_univ i)⟩

noncomputable def bottom (w : Fin 7 → ℤ) := w (Classical.choose (has_minimizer w))

theorem bottom_le (w : Fin 7 → ℤ) (i : Fin 7) : bottom w ≤ w i :=
  Classical.choose_spec (has_minimizer w) i

theorem bottom_attained (w : Fin 7 → ℤ) : ∃ i, w i = bottom w :=
  ⟨_, rfl⟩

def isNormal (n : ℕ) (w : Fin 7 → ℤ) : Prop :=
  (∀ i, 0 ≤ w i ∧ w i ≤ n) ∧ ∃ i, w i = 0

/-- Tilt each coordinate by s times its index, then translate the minimum
to zero so there is exactly one representative for the chosen slope. -/
noncomputable def tilt (w : Fin 7 → ℤ) (s : ℤ) (i : Fin 7) : ℤ :=
  w i + s * i.val - bottom (fun j => w j + s * j.val)

theorem normal_tilt_iff (n : ℕ) (w : Fin 7 → ℤ) (s : ℤ) :
    isNormal n (tilt w s) ↔
    ∀ i j : Fin 7, w i + s*i.val - (w j + s*j.val) ≤ n := by
  let f (i : Fin 7) := w i + s*i.val
  obtain ⟨k,hk⟩ := bottom_attained f
  change f k = bottom f at hk
  constructor
  · rintro ⟨h,_⟩ i j
    have hi := (h i).2
    have hj := bottom_le f j
    change f i - bottom f ≤ n at hi
    change f i - f j ≤ n
    omega
  · intro h
    constructor
    · intro i
      change 0 ≤ f i - bottom f ∧ f i - bottom f ≤ n
      have hi := bottom_le f i
      have hij := h i k
      change f i - f k ≤ n at hij
      omega
    · exact ⟨k, sub_eq_zero.mpr hk⟩

theorem unique_translation {n : ℕ} {x y : Fin 7 → ℤ}
    (hx : isNormal n x) (hy : isNormal n y)
    (b : ℤ) (h : ∀ i, y i = x i + b) : x = y := by
  obtain ⟨i,hi⟩ := hx.2
  obtain ⟨j,hj⟩ := hy.2
  have h1 := (hx.1 j).1
  have h2 := (hy.1 i).1
  have h3 := h i
  have h4 := h j
  have : b = 0 := by omega
  funext k
  simpa [this] using (h k).symm

end OMA.S_oeis_a228222

namespace OMA.S_oeis_a228222

/-- The first difference labels the consecutive representatives of one fiber. -/
def slope (w : IntWord) : ℤ := w 1 - w 0

theorem tilt_slope (w : IntWord) (k : ℤ) : slope (tilt w k) = slope w + k := by
  simp only [slope, tilt]
  change w 1 + k*1 - _ - (w 0 + k*0 - _) = _
  ring

theorem tilt_preserves_differences (w : IntWord) (k : ℤ) :
    diff2 w = diff2 (tilt w k) := by
  apply (diff2_eq_iff_affine _ _).2
  refine ⟨-bottom (fun i : Fin 7 => w i + k*i.val), k, ?_⟩
  intro i
  unfold tilt
  ring

theorem normal_injective {n : ℕ} {x y : IntWord} (hx : isNormal n x)
    (hy : isNormal n y) (hd : diff2 x = diff2 y) (hs : slope x = slope y) : x = y := by
  obtain ⟨b,s,h⟩ := (diff2_eq_iff_affine x y).1 hd
  have h0 := h 0
  have h1 := h 1
  change y 0 = x 0 + b + s*0 at h0
  change y 1 = x 1 + b + s*1 at h1
  unfold slope at hs
  have hs0 : s = 0 := by linarith
  apply unique_translation hx hy b
  intro i
  simpa [hs0] using h i

theorem attained_slopes_convex {n : ℕ} {x z : IntWord} (hx : isNormal n x)
    (hz : isNormal n z) (hd : diff2 x = diff2 z) {m : ℤ}
    (hxm : slope x ≤ m) (hmz : m ≤ slope z) :
    ∃ y : IntWord, isNormal n y ∧ diff2 x = diff2 y ∧ slope y = m := by
  obtain ⟨b,t,h⟩ := (diff2_eq_iff_affine _ _).1 hd
  have h0 := h 0
  have h1 := h 1
  change z 0 = x 0 + b + t*0 at h0
  change z 1 = x 1 + b + t*1 at h1
  have hs : slope z = slope x + t := by unfold slope; linarith
  have f0 : feasible n x 0 := by
    intro i j
    simp only [zero_mul, add_zero]
    linarith [(hx.1 i).2, (hx.1 j).1]
  have ft : feasible n x t := by
    intro i j
    linarith [(hz.1 i).2, (hz.1 j).1, h i, h j]
  let y := tilt x (m-slope x)
  refine ⟨y, (normal_tilt_iff _ _ _).2 ?_, tilt_preserves_differences _ _, ?_⟩
  · exact feasible_between _ _ f0 ft (by omega) (by omega)
  · change slope (tilt x (m-slope x)) = m
    rw [tilt_slope]
    ring

end OMA.S_oeis_a228222

namespace OMA.S_oeis_a228222

/-- For a finite union of integer intervals, labelled by β to keep different
components disjoint, the component count is the number of vertices minus the
number of consecutive pairs. -/
theorem components_of_intervals {β : Type*} [DecidableEq β] (A : Finset (β × ℤ))
    (h : ∀ b x y z, (b,x) ∈ A → (b,z) ∈ A → x ≤ y → y ≤ z → (b,y) ∈ A) :
    (A.image Prod.fst).card + (A.filter (fun p => (p.1,p.2+1) ∈ A)).card = A.card := by
  let ends := A.filter (fun p => (p.1,p.2+1) ∉ A)
  have cover : ends.image Prod.fst = A.image Prod.fst := by
    apply Finset.Subset.antisymm
    · exact Finset.image_subset_image (Finset.filter_subset _ _)
    · intro b hb
      obtain ⟨⟨u,s⟩, hs, hu⟩ := Finset.mem_image.mp hb
      change u = b at hu
      subst u
      let fiber := A.filter (fun p => p.1 = b)
      have hne : fiber.Nonempty := ⟨(b,s), Finset.mem_filter.mpr ⟨hs,rfl⟩⟩
      obtain ⟨⟨u,t⟩, hut, ht⟩ := Finset.exists_max_image fiber Prod.snd hne
      obtain ⟨hAt, hub⟩ := Finset.mem_filter.mp hut
      change u = b at hub
      subst u
      refine Finset.mem_image.mpr ⟨(b,t), Finset.mem_filter.mpr ⟨hAt, ?_⟩, rfl⟩
      intro he
      have hbad := ht (b,t+1) (Finset.mem_filter.mpr ⟨he,rfl⟩)
      change t+1 ≤ t at hbad
      omega
  have unique : Set.InjOn (Prod.fst : β × ℤ → β) (↑ends : Set (β × ℤ)) := by
    rintro ⟨b,x⟩ hx ⟨d,z⟩ hz eq
    change b = d at eq
    subst d
    obtain ⟨hx, hx'⟩ := Finset.mem_filter.mp hx
    obtain ⟨hz, hz'⟩ := Finset.mem_filter.mp hz
    change (b,x+1) ∉ A at hx'
    change (b,z+1) ∉ A at hz'
    congr 1
    rcases lt_trichotomy x z with hlt | heq | hgt
    · exact False.elim (hx' (h b x (x+1) z hx hz (by omega) (by omega)))
    · exact heq
    · exact False.elim (hz' (h b z (z+1) x hz hx (by omega) (by omega)))
  rw [← cover, Finset.card_image_of_injOn unique, Nat.add_comm]
  exact Finset.card_filter_add_card_filter_not _

end OMA.S_oeis_a228222

namespace OMA.S_oeis_a228222

/-- The words obeying both sets of coordinate bounds for an affine step
y i = x i + i - c. The thresholds a and b are 0 or 1 in the application. -/
def stepBox (n c a b : ℤ) : Finset (Fin 7 → ℤ) :=
  Fintype.piFinset fun i =>
    Finset.Icc (max a (b + c - i.val)) (n + min 0 (c - i.val))

theorem mem_stepBox_iff (n c a b : ℤ) (w : Fin 7 → ℤ) :
    w ∈ stepBox n c a b ↔
      ∀ i : Fin 7, a ≤ w i ∧ w i ≤ n ∧ b ≤ w i + i.val - c ∧ w i + i.val - c ≤ n := by
  simp only [stepBox, Fintype.mem_piFinset, Finset.mem_Icc, max_le_iff]
  constructor <;> intro h i <;> specialize h i <;> simp only [min_def] at *
  all_goals split_ifs at * <;> omega

theorem card_stepBox (n c a b : ℤ) :
    ((stepBox n c a b).card : ℤ) =
      ∏ i : Fin 7, max 0 (n + 1 + min 0 (c-i.val) - max a (b+c-i.val)) := by
  rw [stepBox, Fintype.card_piFinset, Nat.cast_prod]
  apply Finset.prod_congr rfl
  intro i _
  rw [Int.card_Icc]
  simp only [max_def]
  split_ifs <;> omega

end OMA.S_oeis_a228222

namespace OMA.S_oeis_a228222

def wordBox (n : ℕ) : Finset IntWord :=
  Fintype.piFinset fun _ => Finset.Icc 0 (n : ℤ)

def normalSet (n : ℕ) : Finset IntWord :=
  (wordBox n).filter fun x => ∃ i, x i = 0

theorem mem_normalSet (n : ℕ) (x : IntWord) : x ∈ normalSet n ↔ isNormal n x := by
  simp only [normalSet, wordBox, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_Icc, isNormal]

def key (x : IntWord) := (diff2 x, slope x)

def keys (n : ℕ) := (normalSet n).image key

theorem key_injective (n : ℕ) : Set.InjOn key (↑(normalSet n) : Set IntWord) := by
  intro x hx y hy h
  exact normal_injective ((mem_normalSet _ _).1 hx) ((mem_normalSet _ _).1 hy)
    (congrArg Prod.fst h) (congrArg Prod.snd h)

theorem keys_intervals (n : ℕ) :
    ∀ b p q r, (b,p) ∈ keys n → (b,r) ∈ keys n →
    p ≤ q → q ≤ r → (b,q) ∈ keys n := by
  intro b p q r hp hr hpq hqr
  obtain ⟨x,hx,hxp⟩ := Finset.mem_image.mp hp
  obtain ⟨z,hz,hzr⟩ := Finset.mem_image.mp hr
  have hxD : diff2 x = b := congrArg Prod.fst hxp
  have hzD : diff2 z = b := congrArg Prod.fst hzr
  have hxs : slope x = p := congrArg Prod.snd hxp
  have hzs : slope z = r := congrArg Prod.snd hzr
  obtain ⟨y,hy,hd,hs⟩ := attained_slopes_convex (m := q) ((mem_normalSet _ _).1 hx)
    ((mem_normalSet _ _).1 hz) (hxD.trans hzD.symm) (by simpa [hxs] using hpq)
    (by simpa [hzs] using hqr)
  exact Finset.mem_image.mpr ⟨y,(mem_normalSet _ _).2 hy,Prod.ext (hd.symm.trans hxD) hs⟩

theorem image_count_add_neighbors (n : ℕ) :
    ((normalSet n).image diff2).card +
    ((keys n).filter (fun p => (p.1,p.2+1) ∈ keys n)).card = (normalSet n).card := by
  have hc := components_of_intervals (keys n) (keys_intervals n)
  have hk : (keys n).card = (normalSet n).card := Finset.card_image_of_injOn (key_injective n)
  rw [hk] at hc
  simpa only [keys, Finset.image_image, Function.comp_def, key] using hc

theorem tilt_next_iff (n : ℕ) (x : IntWord) (hx : x ∈ normalSet n) :
    (diff2 x, slope x + 1) ∈ keys n ↔ isNormal n (tilt x 1) := by
  constructor
  · intro h
    obtain ⟨y,hy,he⟩ := Finset.mem_image.mp h
    have hd : diff2 y = diff2 x := congrArg Prod.fst he
    have hs : slope y = slope x+1 := congrArg Prod.snd he
    obtain ⟨b,t,ha⟩ := (diff2_eq_iff_affine x y).1 hd.symm
    have h0 := ha 0
    have h1 := ha 1
    change y 0 = x 0 + b + t*0 at h0
    change y 1 = x 1 + b + t*1 at h1
    unfold slope at hs
    have ht : t = 1 := by linarith
    subst t
    have hn := (mem_normalSet n y).1 hy
    apply (normal_tilt_iff _ _ _).2
    intro i j
    linarith [(hn.1 i).2, (hn.1 j).1, ha i, ha j]
  · intro hy
    exact Finset.mem_image.mpr ⟨tilt x 1, (mem_normalSet _ _).2 hy,
      Prod.ext (tilt_preserves_differences x 1).symm (tilt_slope x 1)⟩

end OMA.S_oeis_a228222

namespace OMA.S_oeis_a228222

/-- Exact minima for the pair x_i and x_i+i-c, obtained by excluding either
word whose coordinates are all positive. -/
def exactStep (n c : ℤ) : Finset (Fin 7 → ℤ) :=
  stepBox n c 0 0 \ (stepBox n c 1 0 ∪ stepBox n c 0 1)

theorem exactStep_card (n c : ℤ) :
    ((exactStep n c).card : ℤ) =
      (stepBox n c 0 0).card - ((stepBox n c 1 0).card : ℤ)
      - ((stepBox n c 0 1).card : ℤ) + ((stepBox n c 1 1).card : ℤ) := by
  have sub : stepBox n c 1 0 ∪ stepBox n c 0 1 ⊆ stepBox n c 0 0 := by
    intro x hx
    rcases Finset.mem_union.mp hx with hx | hx
    all_goals
      apply (mem_stepBox_iff _ _ _ _ _).2
      intro i
      have hi := (mem_stepBox_iff _ _ _ _ _).1 hx i
      omega
  have inter : stepBox n c 1 0 ∩ stepBox n c 0 1 = stepBox n c 1 1 := by
    ext x
    simp only [Finset.mem_inter, mem_stepBox_iff]
    constructor
    · rintro ⟨h,g⟩ i
      have := h i
      have := g i
      omega
    · intro h
      constructor <;> intro i <;> specialize h i <;> omega
  have h₁ := Finset.card_sdiff_add_card_eq_card sub
  have h₂ := Finset.card_union_add_card_inter (stepBox n c 1 0) (stepBox n c 0 1)
  rw [inter] at h₂
  unfold exactStep
  omega

end OMA.S_oeis_a228222

namespace OMA.S_oeis_a228222

noncomputable def intercept (w : IntWord) : ℤ := bottom (fun i => w i + i.val)

theorem intercept_range {n : ℕ} {w : IntWord} (hw : isNormal n w) :
    0 ≤ intercept w ∧ intercept w ≤ 6 := by
  obtain ⟨i,hi⟩ := hw.2
  obtain ⟨j,hj⟩ := bottom_attained (fun k : Fin 7 => w k + (k.val : ℤ))
  have hb := bottom_le (fun k : Fin 7 => w k + (k.val : ℤ)) i
  change w j + j.val = intercept w at hj
  change intercept w ≤ w i + i.val at hb
  have := (hw.1 j).1
  have := i.isLt
  omega

theorem shifted_one (w : IntWord) (i : Fin 7) :
    tilt w 1 i = w i + i.val - intercept w := by simp [tilt,intercept]

theorem mem_exactStep (n : ℕ) (c : ℤ) (w : IntWord) :
    w ∈ exactStep n c ↔ isNormal n w ∧ isNormal n (tilt w 1) ∧ intercept w = c := by
  classical
  rw [exactStep, Finset.mem_sdiff, Finset.mem_union]
  simp only [mem_stepBox_iff]
  constructor
  · rintro ⟨h,hbad⟩
    have ex : ∃ i, w i = 0 := by
      by_contra! hn
      apply hbad
      left
      intro i
      have := h i
      have := hn i
      omega
    have ey : ∃ i : Fin 7, w i + i.val - c = 0 := by
      by_contra! hn
      apply hbad
      right
      intro i
      have := h i
      have := hn i
      omega
    have hc : intercept w = c := by
      obtain ⟨i,hi⟩ := ey
      obtain ⟨j,hj⟩ := bottom_attained (fun k : Fin 7 => w k + (k.val : ℤ))
      have hb := bottom_le (fun k : Fin 7 => w k + (k.val : ℤ)) i
      change w j + j.val = intercept w at hj
      change intercept w ≤ w i + i.val at hb
      have := (h j).2.2.1
      omega
    refine ⟨⟨fun i => ⟨(h i).1,(h i).2.1⟩,ex⟩, ?_, hc⟩
    simpa only [isNormal, shifted_one, hc] using
      And.intro (fun i : Fin 7 => (h i).2.2) ey
  · rintro ⟨hx,hy,rfl⟩
    simp only [isNormal, shifted_one] at hx hy
    refine ⟨fun i => ⟨(hx.1 i).1,(hx.1 i).2,hy.1 i⟩, ?_⟩
    rintro (bad | bad)
    · obtain ⟨i,hi⟩ := hx.2
      have := (bad i).1
      omega
    · obtain ⟨i,hi⟩ := hy.2
      have := (bad i).2.2.1
      omega

end OMA.S_oeis_a228222

namespace OMA.S_oeis_a228222

theorem image_wordBox_eq_normal (n : ℕ) :
    (wordBox n).image diff2 = (normalSet n).image diff2 := by
  apply Finset.Subset.antisymm
  · intro p hp
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hp
    have bound := Fintype.mem_piFinset.mp hx
    refine Finset.mem_image.mpr ⟨tilt x 0, (mem_normalSet _ _).2 ?_,
      (tilt_preserves_differences x 0).symm⟩
    apply (normal_tilt_iff _ _ _).2
    intro i j
    have hi := (Finset.mem_Icc.mp (bound i)).2
    have hj := (Finset.mem_Icc.mp (bound j)).1
    simp only [zero_mul,add_zero]
    linarith
  · exact Finset.image_subset_image (Finset.filter_subset _ _)

theorem normal_card (n : ℕ) :
    ((normalSet n).card : ℤ) = ((n:ℤ)+1)^7 - (n:ℤ)^7 := by
  classical
  let positive : Finset IntWord := Fintype.piFinset (fun _ : Fin 7 => Finset.Icc (1:ℤ) n)
  have hsub : positive ⊆ wordBox n := by
    intro x h
    apply Fintype.mem_piFinset.mpr
    intro i
    have := Finset.mem_Icc.mp (Fintype.mem_piFinset.mp h i)
    exact Finset.mem_Icc.mpr ⟨by omega, this.2⟩
  have he : normalSet n = wordBox n \ positive := by
    ext x
    simp only [normalSet, Finset.mem_filter, Finset.mem_sdiff, positive, Fintype.mem_piFinset,
      Finset.mem_Icc]
    constructor
    · rintro ⟨hx,⟨i,hi⟩⟩
      exact ⟨hx,fun h => by have := (h i).1; omega⟩
    · rintro ⟨hx,hp⟩
      refine ⟨hx, ?_⟩
      by_contra! hn
      apply hp
      intro i
      have hi := Finset.mem_Icc.mp (Fintype.mem_piFinset.mp hx i)
      have := hn i
      exact ⟨by omega, hi.2⟩
  have h₁ : (wordBox n).card = (n+1)^7 := by
    simp [wordBox, Fintype.card_piFinset, Int.card_Icc]
  have h₂ : positive.card = n^7 := by
    simp [positive, Fintype.card_piFinset, Int.card_Icc]
  have hcards := Finset.card_sdiff_add_card_eq_card hsub
  rw [← he,h₁,h₂] at hcards
  have hc : ((normalSet n).card : ℤ) + (n:ℤ)^7 = ((n:ℤ)+1)^7 := by
    exact_mod_cast hcards
  omega

end OMA.S_oeis_a228222

namespace OMA.S_oeis_a228222

/-- Size of the coordinate interval before clipping at zero. -/
def width (n : ℤ) (c i : Fin 7) (a b : Fin 2) : ℤ :=
  n + 1 + min 0 ((c.val : ℤ) - i.val) - max (a.val : ℤ) ((b.val : ℤ)+c.val-i.val)

def productCount (n : ℤ) (c : Fin 7) (a b : Fin 2) : ℤ :=
  ∏ i : Fin 7, max 0 (width n c i a b)

def slopeCount (n : ℤ) : ℤ :=
  (n+1)^7 - n^7 - ∑ c : Fin 7,
    (productCount n c 0 0 - productCount n c 1 0 -
      productCount n c 0 1 + productCount n c 1 1)

def quintic (n : ℤ) := 56*n^5 + 14*n^4 - 108*n^3 + 289*n^2 - 125*n + 1

private theorem nonneg_width (n : ℤ) (hn : 6 ≤ n) (c i : Fin 7) (a b : Fin 2) :
    0 ≤ width n c i a b := by
  have := c.isLt
  have := i.isLt
  have := a.isLt
  have := b.isLt
  simp only [width, min_def, max_def]
  split_ifs <;> omega

set_option maxRecDepth 8000 in
set_option maxHeartbeats 5000000 in
theorem slopeCount_quintic (n : ℕ) : slopeCount n = quintic n := by
  by_cases hn : 6 ≤ n
  · have expand (c : Fin 7) (a b : Fin 2) :
        productCount n c a b = ∏ i : Fin 7, width n c i a b := by
      unfold productCount
      apply Finset.prod_congr rfl
      intro i hi
      exact max_eq_right (nonneg_width n (by exact_mod_cast hn) c i a b)
    simp only [slopeCount, expand, Fin.sum_univ_succ, Fin.prod_univ_succ,
      Fin.sum_univ_zero, Fin.prod_univ_zero, zero_add, add_zero, mul_one, quintic, width]
    norm_num
    ring
  · interval_cases n <;> decide

end OMA.S_oeis_a228222

namespace OMA.S_oeis_a228222

theorem count_normal_images (n : ℕ) :
    (((normalSet n).image diff2).card : ℤ) = slopeCount n := by
  classical
  let edges := (normalSet n).filter (fun w => (diff2 w, slope w + 1) ∈ keys n)
  have edge_mem (w : IntWord) : w ∈ edges ↔ isNormal n w ∧ isNormal n (tilt w 1) := by
    constructor
    · intro h
      obtain ⟨hw, ht⟩ := Finset.mem_filter.mp h
      exact ⟨(mem_normalSet _ _).1 hw, (tilt_next_iff n w hw).1 ht⟩
    · rintro ⟨hw,ht⟩
      have hm := (mem_normalSet n w).2 hw
      exact Finset.mem_filter.mpr ⟨hm, (tilt_next_iff n w hm).2 ht⟩
  have edge_keys : ((keys n).filter (fun p => (p.1,p.2+1) ∈ keys n)).card = edges.card := by
    rw [keys, Finset.filter_image]
    apply Finset.card_image_of_injOn
    exact (key_injective n).mono (fun _ h => (Finset.mem_filter.mp h).1)
  let ix (w : IntWord) : Fin 7 :=
    if h : (intercept w).toNat < 7 then ⟨(intercept w).toNat,h⟩ else 0
  have index_of (w : IntWord) (hw : w ∈ edges) :
      ((ix w).val : ℤ) = intercept w := by
    have h := intercept_range ((edge_mem w).1 hw).1
    have hlt : (intercept w).toNat < 7 := by omega
    simpa only [ix, dif_pos hlt] using Int.toNat_of_nonneg h.1
  have fibre (c : Fin 7) :
      edges.filter (fun w => ix w = c) = exactStep n c.val := by
    ext w
    rw [Finset.mem_filter, mem_exactStep]
    constructor
    · rintro ⟨hw, hc⟩
      exact ⟨((edge_mem w).1 hw).1, ((edge_mem w).1 hw).2, hc ▸ (index_of w hw).symm⟩
    · rintro ⟨hw, ht, hi⟩
      have he := (edge_mem w).2 ⟨hw,ht⟩
      refine ⟨he, Fin.ext ?_⟩
      exact_mod_cast (index_of w he).trans hi
  have splitEdges : edges.card = ∑ c : Fin 7, (exactStep n c.val).card := by
    calc
      _ = ∑ c : Fin 7, (edges.filter (fun w => ix w = c)).card :=
        Finset.card_eq_sum_card_fiberwise (fun _ _ => Finset.mem_univ _)
      _ = _ := by simp_rw [fibre]
  have by_box (c : Fin 7) :
      ((exactStep n c.val).card : ℤ) = productCount n c 0 0 - productCount n c 1 0 -
      productCount n c 0 1 + productCount n c 1 1 := by
    simp only [exactStep_card, card_stepBox, productCount, width]
    all_goals rfl
  have total := image_count_add_neighbors n
  rw [edge_keys, splitEdges] at total
  have h := congrArg (fun m : ℕ => (m : ℤ)) total
  simp only [Nat.cast_add, Nat.cast_sum, by_box, normal_card] at h
  unfold slopeCount
  linarith only [h]

end OMA.S_oeis_a228222

namespace OMA.S_oeis_a228222

theorem original_card (n : ℕ) : a n = ((normalSet n).image diff2).card := by
  classical
  rw [← image_wordBox_eq_normal]
  unfold a
  apply congrArg Finset.card
  ext z
  constructor
  · intro hz
    obtain ⟨w,_,rfl⟩ := Finset.mem_image.mp hz
    let x : IntWord := fun i => ((w i).val : ℤ)
    have hx : x ∈ wordBox n := by
      apply Fintype.mem_piFinset.mpr
      intro i
      apply Finset.mem_Icc.mpr
      have hi := (w i).isLt
      dsimp [x]
      omega
    exact Finset.mem_image.mpr ⟨x,hx,rfl⟩
  · intro hz
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hz
    have bounds (i : Fin 7) : 0 ≤ x i ∧ x i ≤ (n:ℤ) :=
      Finset.mem_Icc.mp ((Fintype.mem_piFinset.mp hx) i)
    let w : Word n := fun i => ⟨(x i).toNat, by have := bounds i; omega⟩
    have castw (i : Fin 7) : ((w i).val : ℤ) = x i := Int.toNat_of_nonneg (bounds i).1
    exact Finset.mem_image.mpr ⟨w,Finset.mem_univ _,by funext i; simp only [differences,diff2,castw]⟩

end OMA.S_oeis_a228222

namespace OMA.S_oeis_a228222

open PowerSeries

/-- The counting polynomial implies both conjectures, with the OEIS offset one. -/
theorem finish228222 (a : ℕ → ℕ) (value : ∀ n : ℕ, (a n : ℚ) =
    56*(n:ℚ)^5 + 14*(n:ℚ)^4 - 108*(n:ℚ)^3 + 289*(n:ℚ)^2 - 125*(n:ℚ) + 1) :
    (PowerSeries.mk (fun n => if n = 0 then (0:ℚ) else (a n : ℚ))) * (1-X)^6
      = X*(127+1297*X+3604*X^2+2168*X^3-475*X^4-X^5) ∧
    (∀ n : ℕ, 6 < n → (a n : ℚ) =
      6*(a (n-1):ℚ) - 15*(a (n-2):ℚ) + 20*(a (n-3):ℚ)
      - 15*(a (n-4):ℚ) + 6*(a (n-5):ℚ) - (a (n-6):ℚ)) := by
  have recurrence (n : ℕ) (hn : 6 < n) : ((a n : ℚ) =
      6*(a (n-1):ℚ) - 15*(a (n-2):ℚ) + 20*(a (n-3):ℚ)
      - 15*(a (n-4):ℚ) + 6*(a (n-5):ℚ) - (a (n-6):ℚ)) := by
    simp (disch := omega) only [value, Nat.cast_sub, Nat.cast_ofNat, Nat.cast_one]
    ring
  refine ⟨?_, recurrence⟩
  let F : PowerSeries ℚ := mk (fun n => if n = 0 then 0 else (a n : ℚ))
  change F * (1-X)^6 = _
  calc
    F * (1-X)^6 = F - 6 • (F * X^1) + 15 • (F * X^2) - 20 • (F * X^3)
        + 15 • (F * X^4) - 6 • (F * X^5) + F * X^6 := by simp only [nsmul_eq_mul]; ring
    _ = 127 • (X:PowerSeries ℚ)^1 + 1297 • X^2 + 3604 • X^3
        + 2168 • X^4 - 475 • X^5 - X^6 := by
      ext n
      simp only [map_add, map_sub, map_nsmul, coeff_mul_X_pow', coeff_X_pow, F, coeff_mk]
      simp only [nsmul_eq_mul, Nat.cast_ofNat]
      by_cases hn : 6 < n
      · simp (disch := omega) only [if_pos, if_neg, mul_zero, add_zero, sub_zero]
        linarith [recurrence n hn]
      · interval_cases n <;> norm_num [value]
    _ = X*(127+1297*X+3604*X^2+2168*X^3-475*X^4-X^5) := by simp only [nsmul_eq_mul]; ring

end OMA.S_oeis_a228222
namespace OMA.S_oeis_a228222

theorem completeFormula (n : ℕ) : (a n : ℚ) =
    56*(n:ℚ)^5 + 14*(n:ℚ)^4 - 108*(n:ℚ)^3 + 289*(n:ℚ)^2 - 125*(n:ℚ) + 1 := by
  have h := (count_normal_images n).trans (slopeCount_quintic n)
  rw [← original_card, quintic] at h
  exact_mod_cast h

end OMA.S_oeis_a228222

open OMA.S_oeis_a228222 in
theorem OMA.solution : type_of% @OMA.S_oeis_a228222.main :=
  finish228222 a completeFormula
