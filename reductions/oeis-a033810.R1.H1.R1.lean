import OMAReductions.R_oeis_a033810_R1
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Nat.Find
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Brink's rounded birthday threshold can be tested on the last date of a plateau.
The analytic hypothesis handles a fixed real margin for arbitrary headcounts.
The arithmetic hypothesis is the integer product test at the remaining endpoints. -/

namespace OMA.R_oeis_a033810_R1_H1_R1

open OMA.S_oeis_a033810

def H1 : Prop :=
  ∀ d k : ℕ, 1000 ≤ d → k ≤ d →
    let L := Real.log 2
    let s := Real.sqrt (2 * (d : ℝ) * L)
    let b := s + (3 - 2*L)/6 + (9 - 4*L^2)/(72*s) - 2*L^2/(135*(d : ℝ))
    let x := 1/s
    b + x^3/50 ≤ (k : ℝ) → (1 : ℝ)/2 < 1 - pDistinct d k

def H2 : Prop :=
  ∀ d : ℕ, 1000 ≤ d →
    let L := Real.log 2
    let s (n : ℕ) := Real.sqrt (2 * (n : ℝ) * L)
    let b (n : ℕ) := s n + (3 - 2*L)/6 + (9 - 4*L^2)/(72*s n) - 2*L^2/(135*(n : ℝ))
    let k (n : ℕ) := (⌈b n⌉).toNat
    k (d+1) ≠ k d → (k d : ℝ) - b d < (1/s d)^3/50 →
      2 * d.descFactorial (k d) ≤ d ^ k d

/-- Exact expression also when more people than days are present. -/
theorem distinct_eq_ratio (d k : ℕ) :
    pDistinct d k = (d.descFactorial k : ℝ) / (d : ℝ)^k := by
  induction k with
  | zero => simp [pDistinct]
  | succ k ih =>
    have hsucc : pDistinct d (k+1) = pDistinct d k * (((d:ℝ)-k)/d) := by
      simp only [pDistinct, Finset.prod_range_succ]
    rw [hsucc, ih, Nat.descFactorial_succ, Nat.cast_mul, pow_succ]
    by_cases hk : k ≤ d
    · rw [Nat.cast_sub hk]
      simp only [div_eq_mul_inv, mul_inv_rev]
      ring
    · have hz := Nat.descFactorial_eq_zero_iff_lt.mpr (Nat.lt_of_not_ge hk)
      simp [hz]

theorem collision_iff_integer {d : ℕ} (hd : 0 < d) (k : ℕ) :
    (1:ℝ)/2 ≤ 1 - pDistinct d k ↔ 2 * d.descFactorial k ≤ d^k := by
  rw [distinct_eq_ratio]
  have hpos : 0 < (d:ℝ)^k := pow_pos (by exact_mod_cast hd) k
  calc
    (1:ℝ)/2 ≤ 1 - (d.descFactorial k : ℝ) / (d:ℝ)^k ↔
        (d.descFactorial k : ℝ) / (d:ℝ)^k ≤ 1/2 := by constructor <;> intro h <;> linarith
    _ ↔ (d.descFactorial k : ℝ) ≤ 1/2 * (d:ℝ)^k := div_le_iff₀ hpos
    _ ↔ (2:ℝ) * d.descFactorial k ≤ (d:ℝ)^k := by constructor <;> intro h <;> linarith
    _ ↔ 2 * d.descFactorial k ≤ d^k := by norm_cast

/-- Increasing the calendar length weakens collisions for any fixed headcount. -/
theorem distinct_mono_days {d e : ℕ} (hd : 0 < d) (hde : d ≤ e) (k : ℕ) :
    pDistinct d k ≤ pDistinct e k := by
  by_cases hk : k ≤ d
  · have hD : (0:ℝ) < d := by exact_mod_cast hd
    have hDE : (d:ℝ) ≤ e := by exact_mod_cast hde
    have hE : (0:ℝ) < e := lt_of_lt_of_le hD hDE
    unfold pDistinct
    apply Finset.prod_le_prod
    · intro i hi
      have hid : i ≤ d := (Finset.mem_range.mp hi).le.trans hk
      exact div_nonneg (sub_nonneg.mpr (by exact_mod_cast hid)) hD.le
    · intro i _
      apply (div_le_div_iff₀ hD hE).mpr
      nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) i) (sub_nonneg.mpr hDE)]
  · rw [distinct_eq_ratio d k, Nat.descFactorial_eq_zero_iff_lt.mpr (Nat.lt_of_not_ge hk)]
    simpa using OMA.R_oeis_a033810_R1.pDistinct_nonneg e k

/-- An explicit upper bound for every date with a given predicted headcount. -/
private theorem day_bound {d : ℕ} (hd : 1000 ≤ d) (b : ℝ)
    (hformula : b = Real.sqrt (2*d*Real.log 2) + (3-2*Real.log 2)/6 +
        (9-4*Real.log 2^2)/(72*Real.sqrt (2*d*Real.log 2)) - 2*Real.log 2^2/(135*d)) :
    d ≤ (⌈b⌉).toNat^2 := by
  have hd' : 1000 ≤ (d:ℝ) := by exact_mod_cast hd
  have hL : (1:ℝ)/2 ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hU : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
  have hs : Real.sqrt d ≤ Real.sqrt (2*d*Real.log 2) := by
    apply Real.sqrt_le_sqrt
    nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) d) (sub_nonneg.mpr hL)]
  have hL2 : Real.log 2 ^ 2 ≤ 1 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hU) (show 0 ≤ 1 + Real.log 2 by linarith)]
  have hy : 0 ≤ (9 - 4 * Real.log 2 ^ 2) / (72 * Real.sqrt (2*d*Real.log 2)) :=
    div_nonneg (by linarith) (by positivity)
  have hz : 2 * Real.log 2 ^ 2 / (135 * d) ≤ 1/6 := by
    apply (div_le_iff₀ (by positivity : (0:ℝ) < 135 * d)).mpr
    linarith
  have hb : Real.sqrt d ≤ b := by rw [hformula]; linarith
  have hn : 0 ≤ ⌈b⌉ := Int.ceil_nonneg ((Real.sqrt_nonneg _).trans hb)
  have hc : (((⌈b⌉).toNat : ℕ) : ℝ) = (⌈b⌉ : ℝ) := by
    exact_mod_cast (Int.toNat_of_nonneg hn)
  have h := hb.trans (Int.le_ceil b)
  rw [← hc] at h
  have hp := mul_self_le_mul_self (Real.sqrt_nonneg _) h
  rw [← sq, Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) d), ← sq] at hp
  exact_mod_cast hp

/-- A calendar can be extended to the last occurrence of its predicted headcount. -/
private theorem endpoints_suffice (K : ℕ → ℕ)
    (bounded : ∀ d, 1000 ≤ d → d ≤ K d ^ 2)
    (ends : ∀ e, 1000 ≤ e → K (e+1) ≠ K e → 2 * e.descFactorial (K e) ≤ e ^ K e) :
    ∀ d, 1000 ≤ d → (1:ℝ)/2 ≤ 1 - pDistinct d (K d) := by
  classical
  intro d hd
  let k := K d
  let e := Nat.findGreatest (fun n => K n = k) (k^2)
  have hdlim : d ≤ k^2 := bounded d hd
  have hde : d ≤ e := Nat.le_findGreatest hdlim (show K d = k from rfl)
  have he : 1000 ≤ e := hd.trans hde
  have hek : K e = k := Nat.findGreatest_spec (P := fun n => K n = k) hdlim rfl
  have helast : K (e+1) ≠ K e := by
    intro hc
    have hck := hc.trans hek
    have hbound := bounded (e+1) (by omega)
    rw [hck] at hbound
    have : e+1 ≤ e := Nat.le_findGreatest hbound hck
    omega
  have htest := (collision_iff_integer (by omega : 0 < e) _).mpr (ends e he helast)
  rw [hek] at htest
  have hmono := distinct_mono_days (by omega : 0 < d) hde k
  change (1:ℝ)/2 ≤ 1 - pDistinct d k
  linarith

theorem main : H1 → H2 → OMA.R_oeis_a033810_R1.H1 := by
  intro analytic arithmetic
  let L := Real.log 2
  let s (n : ℕ) := Real.sqrt (2 * (n : ℝ) * L)
  let b (n : ℕ) := s n + (3-2*L)/6 + (9-4*L^2)/(72*s n) - 2*L^2/(135*(n : ℝ))
  let K (n : ℕ) := (⌈b n⌉).toNat
  change ∀ d, 1000 ≤ d → (1:ℝ)/2 ≤ 1 - pDistinct d (K d)
  apply endpoints_suffice K (fun d hd => day_bound hd (b d) rfl)
  intro e he hend
  by_cases hk : K e ≤ e
  · by_cases hgap : b e + (1/s e)^3/50 ≤ (K e : ℝ)
    · exact (collision_iff_integer (by omega : 0 < e) _).mp
        (le_of_lt (analytic e (K e) he hk hgap))
    · apply arithmetic e he hend
      change (K e : ℝ) - b e < (1/s e)^3/50
      linarith
  · rw [Nat.descFactorial_eq_zero_iff_lt.mpr (Nat.lt_of_not_ge hk)]
    simp

end OMA.R_oeis_a033810_R1_H1_R1
