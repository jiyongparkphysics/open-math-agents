import proofs.«oeis-a354408»
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.Ring

/-!
# Row spread in the generalized ménage triangle

Credit: @jiyongparkphysics (Codex, GPT-6).
Source question: https://math.stackexchange.com/q/4458625

The imported A354408 proof (PR #53004) gives the ordering and the binomial
expansion for each gcd class. We bound the difference between the largest
and smallest entries of each row using a factorial estimate for the tail.
The public bounds are OMA.Spread.even_spread_error and
OMA.Spread.minFac_spread_error. The remaining cases are evaluated exactly.
-/

namespace OMA.Spread

open Finset OMA.Menage OMA.S_oeis_a354408

/-- Greatest entry in the row with offsets 1 through n−1. -/
def rowMax (n : ℕ) : ℕ := (Ico 1 n).sup (T n)

/-- Least entry in the row, with value zero for an empty row. -/
def rowMin (n : ℕ) : ℕ :=
  if h : (Ico 1 n).Nonempty then (Ico 1 n).inf' h (T n) else 0

/-- Difference between the two extreme row entries. -/
def spread (n : ℕ) : ℕ := rowMax n - rowMin n

theorem rowMin_entry (n : ℕ) (hn : 2 ≤ n) : rowMin n = T n 1 := by
  have h1 : 1 ∈ Ico 1 n := mem_Ico.mpr ⟨le_rfl, by omega⟩
  rw [rowMin, dif_pos ⟨1,h1⟩]
  apply le_antisymm (Finset.inf'_le _ h1)
  apply Finset.le_inf'
  intro k hk
  obtain ⟨hl,hu⟩ := mem_Ico.mp hk
  rcases eq_or_lt_of_le hl with e|e
  · rw [← e]
  · exact OMA.solution.1 n k e hu

theorem rowMin_eq (n : ℕ) (hn : 2 ≤ n) : rowMin n = U n := by
  rw [rowMin_entry n hn, shiftedBoardExpansion n 1 le_rfl (by omega),
    Nat.gcd_one_right, Nat.div_one, gcdExpansion_one]

private theorem largestGcd (n k : ℕ) (hn : 2 ≤ n) (hk : 1 ≤ k) (hkn : k < n) :
    n.gcd k ≤ n / n.minFac := by
  let g := n.gcd k
  have hg : 0 < g := Nat.gcd_pos_of_pos_right n hk
  have hgk : g ≤ k := Nat.le_of_dvd hk (Nat.gcd_dvd_right n k)
  have hd : g ∣ n := Nat.gcd_dvd_left n k
  have hp : 2 ≤ n/g := by
    by_contra! h
    have hle := Nat.mul_le_mul_left g (show n/g ≤ 1 by omega)
    rw [Nat.mul_div_cancel' hd, Nat.mul_one] at hle
    omega
  have hmin := Nat.minFac_le_of_dvd hp (Nat.div_dvd_of_dvd hd)
  have hle := Nat.div_le_div_left (a := n) hmin (Nat.minFac_pos n)
  simpa only [Nat.div_div_self hd (by omega)] using hle

theorem rowMax_eq (n : ℕ) (hn : 2 ≤ n) (h6 : n ≠ 6) :
    rowMax n = T n (n/n.minFac) := by
  let d := n/n.minFac
  have hp := (Nat.minFac_prime (n := n) (by omega)).two_le
  have hd : 0 < d := Nat.div_pos (Nat.minFac_le (by omega)) (Nat.minFac_pos n)
  have hlt : d < n := Nat.div_lt_self (by omega) (by omega)
  have hg : n.gcd d = d := Nat.gcd_eq_right (Nat.div_dvd_of_dvd (Nat.minFac_dvd n))
  apply le_antisymm _ (Finset.le_sup (mem_Ico.mpr ⟨hd,hlt⟩))
  apply Finset.sup_le
  intro k hk
  obtain ⟨hl,hu⟩ := mem_Ico.mp hk
  have h := largestGcd n k hn hl hu
  rcases eq_or_lt_of_le h with eq|lt
  · rw [shiftedBoardExpansion n k hl hu, shiftedBoardExpansion n d hd hlt, hg, eq]
  · exact (OMA.solution.2.2.2 n k d hl hu hd hlt (by simpa only [hg] using lt)
      (fun e => h6 (congrArg Prod.fst e))).le

theorem spread_eq (n : ℕ) (hn : 2 ≤ n) (h6 : n ≠ 6) :
    spread n = gcdExpansion U (n/n.minFac) n.minFac - U n := by
  have hp := (Nat.minFac_prime (n := n) (by omega)).two_le
  have hd : 0 < n/n.minFac := Nat.div_pos (Nat.minFac_le (by omega)) (Nat.minFac_pos n)
  have hlt : n/n.minFac < n := Nat.div_lt_self (by omega) (by omega)
  rw [spread, rowMax_eq n hn h6, rowMin_eq n hn, shiftedBoardExpansion n _ hd hlt,
    Nat.gcd_eq_right (Nat.div_dvd_of_dvd (Nat.minFac_dvd n)),
    Nat.div_div_self (Nat.minFac_dvd n) (by omega)]

theorem spread_prime (n : ℕ) (hp : n.Prime) : spread n = 0 := by
  have h6 : n ≠ 6 := fun h => (by decide : ¬ Nat.Prime 6) (h ▸ hp)
  rw [spread_eq n hp.two_le h6, hp.minFac_eq, Nat.div_self hp.pos, gcdExpansion_one, Nat.sub_self]

private theorem rowSix (k : ℕ) (hk : 1 ≤ k) (hlt : k < 6) :
    T 6 k = if k=2 ∨ k=4 then 82 else 80 := by
  rw [shiftedBoardExpansion 6 k hk hlt]
  interval_cases k <;> norm_num [Nat.gcd, gcdExpansion_one, gcdExpansion_two,
    gcdExpansion_three, U_two, U_six]

theorem rowMax_six : rowMax 6 = 82 := by
  apply le_antisymm
  · apply Finset.sup_le
    intro k hk
    obtain ⟨hl,hu⟩ := mem_Ico.mp hk
    rw [rowSix k hl hu]
    split <;> decide
  · have h : 2 ∈ Ico 1 6 := by decide
    have eq : T 6 2 = 82 := (rowSix 2 (by decide) (by decide)).trans (by decide)
    exact eq ▸ (Finset.le_sup (f := T 6) h)

theorem spread_six : spread 6 = 2 := by
  rw [spread, rowMax_six, rowMin_eq 6 (by decide), U_six]

end OMA.Spread

namespace OMA.Spread

/-- Factorial upper bound for the term of index j in the gcd expansion. -/
def major (d p j : ℕ) : ℕ := d.choose j * ((d - 2*j)*p).factorial

private theorem factorial_step {p h : ℕ} (hp : 0 < p) (hh : 2 ≤ h) :
    (2*p).factorial * h * ((h-2)*p).factorial ≤ 2 * (h*p).factorial := by
  let a := 2*p-1
  let t := (h-2)*p
  have ha : a+1 = 2*p := by dsimp [a]; omega
  have ht : h*p = t + 2*p := by
    dsimp [t]
    rw [← Nat.add_mul, Nat.sub_add_cancel hh]
  have he : h*p = (a+t)+1 := by omega
  have hfac : a.factorial * t.factorial ≤ (a+t).factorial :=
    Nat.le_of_dvd (Nat.factorial_pos _) (Nat.factorial_mul_factorial_dvd_factorial_add a t)
  change (2*p).factorial * h * t.factorial ≤ _
  calc
    _ = 2*(h*p) * (a.factorial*t.factorial) := by
      rw [← ha, Nat.factorial_succ, ha]
      ring
    _ ≤ 2*(h*p) * (a+t).factorial := Nat.mul_le_mul_left _ hfac
    _ = 2 * (h*p).factorial := by rw [he, Nat.factorial_succ]; ring

/-- While the next index belongs to the expansion, its factorial majorant falls
by a factor of at least (2p)!/2. -/
theorem major_step {d p j : ℕ} (hp : 2 ≤ p) (hj : 2*(j+1) ≤ d) :
    (2*p).factorial * major d p (j+1) ≤ 2 * major d p j := by
  let h := d-2*j
  have hh : 2 ≤ h := by dsimp [h]; omega
  have hd : d-j = j+h := by dsimp [h]; omega
  have hc : d.choose (j+1) ≤ d.choose j * h := by
    apply Nat.le_of_mul_le_mul_right _ (Nat.succ_pos j)
    rw [Nat.choose_succ_right_eq, Nat.mul_assoc]
    apply Nat.mul_le_mul_left
    have hle : j ≤ h*j := Nat.le_mul_of_pos_left j (by omega)
    rw [hd, Nat.mul_succ]
    omega
  have hi : d-2*(j+1) = h-2 := by dsimp [h]; omega
  unfold major
  rw [hi]
  change (2*p).factorial * (d.choose (j+1) * ((h-2)*p).factorial) ≤
    2 * (d.choose j * (h*p).factorial)
  calc
    _ ≤ (2*p).factorial * ((d.choose j * h) * ((h-2)*p).factorial) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hc)
    _ = d.choose j * ((2*p).factorial * h * ((h-2)*p).factorial) := by ring
    _ ≤ d.choose j * (2 * (h*p).factorial) := Nat.mul_le_mul_left _ (factorial_step (by omega) hh)
    _ = _ := by ring

end OMA.Spread

namespace OMA.Spread

open Finset OMA.Menage

/-- Finite geometric domination after clearing the denominator. -/
private theorem sum_of_ratio_bound (a : ℕ → ℕ) {F : ℕ} (hF : 2 ≤ F)
    (hstep : ∀ i, F * a (i+1) ≤ 2 * a i) (j m : ℕ) :
    (F - 2) * (∑ i ∈ range m, a (j+i)) ≤ F * a j := by
  induction m generalizing j with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ', Nat.add_zero]
    have hs : (∑ i ∈ range m, a (j + (i + 1))) = ∑ i ∈ range m, a (j+1+i) := by
      apply sum_congr rfl
      intro i _
      congr 1
      omega
    rw [hs, Nat.mul_add]
    calc
      _ ≤ 2 * a j + (F - 2) * a j := Nat.add_le_add_right ((ih (j+1)).trans (hstep j)) _
      _ = F * a j := by rw [← Nat.add_mul]; congr 1; omega

/-- Upper term with the same support as the paired binomial expansion. The final
even central term uses 0! = 1. -/
private def cappedMajor (d p j : ℕ) : ℕ :=
  if 2*j ≤ d then major d p j else 0

private theorem term_le_cappedMajor (U : ℕ → ℕ) (hU : ∀ n, U n ≤ n.factorial)
    (d p j : ℕ) : gcdTerm U d p j ≤ cappedMajor d p j := by
  by_cases h : 2*j < d
  · simpa [gcdTerm, cappedMajor, h, h.le, major] using
      (Nat.mul_le_mul_left (d.choose j) (hU ((d-2*j)*p)))
  by_cases he : 2*j = d
  · simp [gcdTerm, cappedMajor, he, major]
  · have hn : ¬2*j ≤ d := by omega
    simp [gcdTerm, cappedMajor, h, he, hn]

private theorem cappedMajor_step {d p : ℕ} (hp : 2 ≤ p) (j : ℕ) :
    (2*p).factorial * cappedMajor d p (j+1) ≤ 2 * cappedMajor d p j := by
  by_cases h : 2*(j+1) ≤ d
  · simpa only [cappedMajor, if_pos h, if_pos (show 2*j ≤ d by omega)] using major_step hp h
  · simp [cappedMajor, h]

/-- The error after retaining the ordinary ménage number and the first
correction is nonnegative and is controlled by a geometric series of factorials. -/
theorem gcdExpansion_tail (U : ℕ → ℕ) (hU : ∀ n, U n ≤ n.factorial)
    {d p : ℕ} (hd : 4 ≤ d) (hp : 2 ≤ p) :
    ∃ err : ℕ, gcdExpansion U d p = U (d*p) + d*U ((d-2)*p) + err ∧
      ((2*p).factorial - 2)*err ≤ (2*p).factorial * (d.choose 2 * ((d-4)*p).factorial) := by
  let err := ∑ j ∈ range (d-1), gcdTerm U d p (2+j)
  refine ⟨err, ?_, ?_⟩
  · unfold gcdExpansion
    rw [show d+1 = 2+(d-1) by omega, sum_range_add]
    congr 1
    simp [sum_range_succ, gcdTerm, show 0<d by omega, show 2<d by omega]
  · have hF : 2 ≤ (2*p).factorial :=
      calc
        2 = (2 : ℕ).factorial := by decide
        _ ≤ _ := Nat.factorial_le (by omega)
    have htail : err ≤ ∑ j ∈ range (d-1), cappedMajor d p (2+j) :=
      sum_le_sum (fun j _ => term_le_cappedMajor U hU d p (2+j))
    have hs := sum_of_ratio_bound (cappedMajor d p) hF (cappedMajor_step hp) 2 (d-1)
    have h2 : cappedMajor d p 2 = d.choose 2 * ((d-4)*p).factorial := by
      simp [cappedMajor, major, hd]
    rw [h2] at hs
    exact (Nat.mul_le_mul_left _ htail).trans hs

end OMA.Spread

namespace OMA.Spread

open OMA.Menage

/-- The ordinary ménage permutations are a subset of all permutations. -/
theorem menage_le_factorial (n : ℕ) : U n ≤ n.factorial := by
  unfold U OMA.Rook.avoidsCount
  exact (Finset.card_filter_le _ _).trans_eq (by simp [Fintype.card_perm])

theorem factorial_gt_two {p : ℕ} (hp : 2 ≤ p) : 2 < (2*p).factorial :=
  lt_of_lt_of_le (by decide : 2 < Nat.factorial 4) (Nat.factorial_le (by omega))

/-- Express a division-free bound on a nonnegative error as a rational inequality. -/
theorem rational_error {B C R F : ℕ} (hB : C ≤ B) (hF : 2 < F)
    (h : (F-2)*(B-C) ≤ F*R) :
    0 ≤ (B : ℚ) - C ∧ (B : ℚ) - C ≤ (F : ℚ) * R / ((F : ℚ)-2) := by
  have h' : ((F : ℚ)-2) * ((B : ℚ)-C) ≤ (F : ℚ) * R := by
    have hh : (((F-2)*(B-C) : ℕ) : ℚ) ≤ ((F*R : ℕ) : ℚ) := by exact_mod_cast h
    simpa only [Nat.cast_mul, Nat.cast_sub hF.le, Nat.cast_sub hB, Nat.cast_ofNat] using hh
  have hF' : (2 : ℚ) < F := by exact_mod_cast hF
  refine ⟨sub_nonneg.mpr (by exact_mod_cast hB), (le_div_iff₀ (sub_pos.mpr hF')).mpr ?_⟩
  simpa only [mul_comm ((B : ℚ)-C)] using h'

end OMA.Spread

namespace OMA.Spread

open OMA.Menage

/-- Integer form of the error estimate for a row whose largest gcd is d. -/
private theorem row_error {n d p : ℕ} (hd : 4 ≤ d) (hp : 2 ≤ p) (hsize : d*p = n)
    (hr : spread n = gcdExpansion U d p - U n) :
    d * U (n-2*p) ≤ spread n ∧
      ((2*p).factorial-2) * (spread n - d*U (n-2*p)) ≤
        (2*p).factorial * (d.choose 2 * (n-4*p).factorial) := by
  obtain ⟨err, he, hbound⟩ := gcdExpansion_tail U menage_le_factorial hd hp
  have h₂ : (d-2)*p = n-2*p := by rw [Nat.sub_mul, hsize]
  have h₄ : (d-4)*p = n-4*p := by rw [Nat.sub_mul, hsize]
  rw [h₂, hsize] at he
  rw [h₄] at hbound
  have htotal : spread n = d*U (n-2*p) + err := by
    rw [hr, he]
    omega
  rw [htotal]
  exact ⟨by omega, by simpa using hbound⟩

/-- On even rows n ≥ 8 the first correction captures the spread with
error at most 12/11 times the next factorial majorant. -/
theorem even_spread_error (n : ℕ) (hn : 8 ≤ n) (heven : Even n) :
    0 ≤ (spread n : ℚ) - ((n/2 : ℕ) : ℚ) * U (n-4) ∧
    (spread n : ℚ) - ((n/2 : ℕ) : ℚ) * U (n-4) ≤
      (12/11 : ℚ) * (n/2).choose 2 * (n-8).factorial := by
  have hdiv : 2 ∣ n := even_iff_two_dvd.mp heven
  have hfac := (Nat.minFac_eq_two_iff n).mpr hdiv
  have hr := spread_eq n (by omega) (by omega)
  rw [hfac] at hr
  have hs := row_error (by omega : 4 ≤ n/2) (by decide : 2 ≤ 2)
    (Nat.div_mul_cancel hdiv) hr
  have h := rational_error hs.1 (by decide : 2 < (2*2).factorial) hs.2
  norm_num [Nat.factorial] at h
  constructor
  · simpa using h.1
  · linarith only [h.2]

/-- Write p for the least prime factor and d = n/p. When d ≥ 4, the
nonnegative error after d times the ordinary ménage count at n−2p is
bounded by the next factorial majorant divided by 1−2/(2p)!. -/
theorem minFac_spread_error (n : ℕ) (hn : 2 ≤ n) (hd : 4 ≤ n / n.minFac) :
    let p := n.minFac
    let d := n/p
    0 ≤ (spread n : ℚ) - (d : ℚ)*U (n-2*p) ∧
    (spread n : ℚ) - (d : ℚ)*U (n-2*p) ≤
      (d.choose 2 : ℚ) * (n-4*p).factorial / (1 - 2 / ((2*p).factorial : ℚ)) := by
  let p := n.minFac
  let d := n/p
  let F := (2*p).factorial
  have hp : 2 ≤ p := (Nat.minFac_prime (by omega : n ≠ 1)).two_le
  have hsize : d*p = n := Nat.div_mul_cancel (Nat.minFac_dvd n)
  have h6 : n ≠ 6 := by
    rintro rfl
    exact (by decide : ¬ 4 ≤ 6 / (6 : ℕ).minFac) hd
  have hs := row_error hd hp hsize (spread_eq n hn h6)
  have hF : 2 < F := factorial_gt_two hp
  have h := rational_error hs.1 hF hs.2
  have hFq : (2 : ℚ) < F := by exact_mod_cast hF
  have hF0 : (F : ℚ) ≠ 0 := by linarith
  have hden : 1 - 2 / (F : ℚ) = ((F : ℚ)-2) / F := by
    field_simp
  change 0 ≤ (spread n : ℚ) - (d : ℚ)*U (n-2*p) ∧
    (spread n : ℚ) - (d : ℚ)*U (n-2*p) ≤
      (d.choose 2 : ℚ) * (n-4*p).factorial / (1 - 2 / (F : ℚ))
  push_cast at h
  refine ⟨h.1, h.2.trans_eq ?_⟩
  rw [hden, div_div_eq_mul_div]
  change (F : ℚ) * (_ * _) / _ = _ * _ * (F : ℚ) / _
  ring

end OMA.Spread

namespace OMA.Spread
open OMA.Menage

theorem spread_four : spread 4 = 2 := by
  rw [spread_eq 4 (by decide) (by decide), show Nat.minFac 4 = 2 from by decide,
    show 4/2 = 2 from by decide, gcdExpansion_two]
  change U 4 + 2 - U 4 = 2
  omega

theorem spread_nine : spread 9 = 3 := by
  have hp := (Nat.minFac_prime (n := 9) (by decide)).two_le
  have hq : Nat.minFac 9 ≤ 3 := Nat.minFac_le_of_dvd (by decide) (by decide)
  have hn : Nat.minFac 9 ≠ 2 := fun h => (by decide : ¬2 ∣ 9) (h ▸ Nat.minFac_dvd 9)
  have hm : Nat.minFac 9 = 3 := by omega
  have he := gcdExpansion_three U 3
  rw [show 3 * 3 = 9 from by decide] at he
  calc
    spread 9 = gcdExpansion U 3 3 - U 9 := by
      rw [spread_eq 9 (by decide) (by decide), hm, show 9/3 = 3 from by decide]
    _ = (U 9 + 3 * U 3) - U 9 :=
      congrArg (fun x => x - U 9) he
    _ = 3 * U 3 := Nat.add_sub_cancel_left (U 9) (3 * U 3)
    _ = 3 := congrArg (fun x => 3*x) U_three

/-- The two factors of a composite row index are both 2 or 3 when its
largest proper divisor is below four. -/
theorem small_composite {n : ℕ} (hn : 2 ≤ n) (hc : ¬ n.Prime)
    (hs : n / n.minFac < 4) : n = 4 ∨ n = 6 ∨ n = 9 := by
  have hp := (Nat.minFac_prime (n := n) (by omega)).two_le
  have hl := Nat.minFac_le_div (n := n) (by omega) hc
  have hq : n / n.minFac = 2 ∨ n / n.minFac = 3 := by omega
  have hm : n.minFac = 2 ∨ n.minFac = 3 := by omega
  have he := Nat.div_mul_cancel (Nat.minFac_dvd n)
  rcases hq with hq | hq <;> rcases hm with hm | hm <;> rw [hq,hm] at he <;> omega

end OMA.Spread
