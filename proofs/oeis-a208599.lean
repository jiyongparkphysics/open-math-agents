import OMAStatements.S_oeis_a208599
import Mathlib.RingTheory.PowerSeries.WellKnown
import Mathlib.Algebra.Ring.GeomSum
import Mathlib

/-!
The counting argument uses Burnside's lemma and bounded compositions.
The divisor-sum algorithm recorded by Andrew Howroyd in OEIS A208597
(2017) already uses this approach for arbitrary lengths. Here we specialize
to five beads and verify Barker's two formulas as stated in A208599.
-/

open scoped BigOperators
namespace OMA.S_oeis_a208599
open PowerSeries

private def constantWord (n : ℕ) : BalancedWord n :=
  ⟨fun _ => ⟨n, by omega⟩, by simp⟩

private theorem fixed_count_nonzero (n : ℕ) (g : Fin 5) (hg : g ≠ 0) :
    Nat.card (AddAction.fixedBy (BalancedWord n) g) = 1 := by
  apply Nat.card_eq_one_iff_exists.mpr
  refine ⟨⟨constantWord n, rfl⟩, ?_⟩
  intro x
  let w := x.val
  have invariant : ∀ i : Fin 5, w.val (i+g) = w.val i := fun i =>
    congrFun (congrArg Subtype.val x.property) i
  have reach : ∀ (a b : Fin 5), a ≠ 0 → ∃ k : Fin 5, k.val • a = b := by decide
  have iter (k : ℕ) : w.val (k • g) = w.val 0 := by
    induction k with
    | zero => simp
    | succ k ih => rwa [succ_nsmul, invariant]
  have same (i : Fin 5) : w.val i = w.val 0 := by
    obtain ⟨k, rfl⟩ := reach g i hg
    exact iter k.val
  have allVals : ∀ i, (w.val i).val = (w.val 0).val := fun i => congrArg Fin.val (same i)
  have total := w.property
  change (∑ i, (w.val i).val) = 5 * n at total
  simp_rw [allVals] at total
  simp at total
  apply Subtype.ext
  apply Subtype.ext
  funext i
  apply Fin.ext
  change (w.val i).val = n
  rw [allVals]
  omega

theorem orbit_count (n : ℕ) : 5 * necklaceCount n = Nat.card (BalancedWord n) + 4 := by
  classical
  let (g : Fin 5) : Fintype (AddAction.fixedBy (BalancedWord n) g) := Fintype.ofFinite _
  let : Fintype (Quotient (AddAction.orbitRel (Fin 5) (BalancedWord n))) := Fintype.ofFinite _
  have burnside := AddAction.sum_card_fixedBy_eq_card_orbits_mul_card_addGroup (Fin 5) (BalancedWord n)
  have fixCount (g : Fin 5) : Fintype.card (AddAction.fixedBy (BalancedWord n) g) =
      if g = 0 then Nat.card (BalancedWord n) else 1 := by
    rw [← Nat.card_eq_fintype_card]
    by_cases h : g = 0
    · subst g
      simp [AddAction.fixedBy_zero_eq_univ]
    · simpa [h] using fixed_count_nonzero n g h
  simp_rw [fixCount] at burnside
  simp [Fin.sum_univ_succ] at burnside
  simpa only [necklaceCount, Nat.card_eq_fintype_card, Nat.mul_comm 5] using burnside.symm

lemma word_coeff (n : ℕ) :
    (Nat.card (BalancedWord n) : ℚ) =
      PowerSeries.coeff (5*n) ((∑ j ∈ Finset.range (2*n+1),
        (PowerSeries.X : PowerSeries ℚ)^j)^5) := by
  classical
  rw [← Fin.sum_univ_eq_sum_range, Fintype.sum_pow, map_sum]
  simp_rw [Finset.prod_pow_eq_pow_sum, PowerSeries.coeff_X_pow, show ∀ k : ℕ, (5*n = k) = (k = 5*n) from fun _ => propext eq_comm]
  rw [Finset.sum_boole, Nat.card_eq_fintype_card]
  exact congrArg Nat.cast (Fintype.card_subtype _)

lemma choose_four_eval (d : ℕ) :
    24 * (((4 + d).choose 4 : ℕ) : ℚ) =
      ((d : ℚ)+1)*(d+2)*(d+3)*(d+4) := by
  have h := Nat.ascFactorial_eq_factorial_mul_choose d 4
  rw [Nat.add_comm d 4] at h
  norm_num [Nat.ascFactorial_succ, Nat.factorial] at h
  exact_mod_cast (by nlinarith only [h] :
    24 * (4+d).choose 4 = (d+1)*(d+2)*(d+3)*(d+4))

noncomputable def starsFive : PowerSeries ℚ :=
  PowerSeries.mk (fun d => (((4+d).choose 4 : ℕ) : ℚ))

lemma stars_shift (d k : ℕ) :
    24 * coeff d (starsFive * X^k) =
      if k ≤ d then (((d-k : ℕ) : ℚ)+1)*(((d-k : ℕ) : ℚ)+2)*
        (((d-k : ℕ) : ℚ)+3)*(((d-k : ℕ) : ℚ)+4) else 0 := by
  rw [coeff_mul_X_pow']
  split_ifs <;> simp [starsFive, choose_four_eval]

lemma box_power (b : ℕ) :
    (∑ j ∈ Finset.range b, (X : PowerSeries ℚ)^j)^5 =
      starsFive - 5 • (starsFive * X^b) + 10 • (starsFive * X^(2*b)) -
      10 • (starsFive * X^(3*b)) + 5 • (starsFive * X^(4*b)) - starsFive * X^(5*b) := by
  have hinv : starsFive * (1-X)^5 = 1 :=
    PowerSeries.mk_add_choose_mul_one_sub_pow_eq_one ℚ 4
  calc
    _ = starsFive * (((∑ j ∈ Finset.range b, (X : PowerSeries ℚ)^j) * (1-X))^5) := by
      rw [mul_pow]
      linear_combination -((∑ j ∈ Finset.range b, (X : PowerSeries ℚ)^j)^5) * hinv
    _ = _ := by
      rw [geom_sum_mul_neg]
      simp only [nsmul_eq_mul, mul_comm 2 b, mul_comm 3 b, mul_comm 4 b, mul_comm 5 b, pow_mul]
      ring

lemma central_coeff (n : ℕ) :
    12 * (coeff (5*n) ((∑ j ∈ Finset.range (2*n+1), (X : PowerSeries ℚ)^j)^5) + 4) =
      5 * (23*(n:ℚ)^4 + 46*(n:ℚ)^3 + 37*(n:ℚ)^2 + 14*(n:ℚ) + 12) := by
  rw [box_power]
  simp only [map_add, map_sub, map_nsmul]
  simp only [nsmul_eq_mul]
  have h0 : 24 * coeff (5*n) starsFive =
      (((5*n : ℕ) : ℚ)+1)*(((5*n : ℕ) : ℚ)+2)*
      (((5*n : ℕ) : ℚ)+3)*(((5*n : ℕ) : ℚ)+4) := by
    simpa only [starsFive, coeff_mk] using choose_four_eval (5*n)
  have h1 := stars_shift (5*n) (2*n+1)
  have h2 := stars_shift (5*n) (2*(2*n+1))
  have h3 := stars_shift (5*n) (3*(2*n+1))
  have h4 := stars_shift (5*n) (4*(2*n+1))
  have h5 := stars_shift (5*n) (5*(2*n+1))
  rw [if_neg (by omega)] at h3 h4 h5
  rcases n with _ | _ | m
  · norm_num at h0 h1 h2 h3 h4 h5 ⊢
    linarith
  · norm_num at h0 h1 h2 h3 h4 h5 ⊢
    linarith
  · rw [if_pos (by omega)] at h1 h2
    have e1 : 5*(m+2) - (2*(m+2)+1) = 3*m+5 := by omega
    have e2 : 5*(m+2) - 2*(2*(m+2)+1) = m := by omega
    rw [e1] at h1
    rw [e2] at h2
    push_cast at h0 h1 h2 ⊢
    linear_combination (h0 - 5*h1 + 10*h2 - 10*h3 + 5*h4 - h5)/2

/-- The quartic counting identity gives both formulas in the OEIS conjecture. -/
theorem finish208599 (a : ℕ → ℕ) (ha : ∀ n : ℕ, 12 * (a n : ℚ) =
    23*(n:ℚ)^4 + 46*(n:ℚ)^3 + 37*(n:ℚ)^2 + 14*(n:ℚ) + 12) :
    (PowerSeries.mk (fun n => if n = 0 then (0:ℚ) else (a n : ℚ))) * (1-X)^5
      = X*(11+22*X+16*X^2-4*X^3+X^4) ∧
    (∀ n : ℕ, 5 < n → (a n : ℚ) =
      5*(a (n-1):ℚ)-10*(a (n-2):ℚ)+10*(a (n-3):ℚ)-5*(a (n-4):ℚ)+(a (n-5):ℚ)) := by
  have value (m : ℕ) : (a m : ℚ) =
      (23*(m:ℚ)^4 + 46*(m:ℚ)^3 + 37*(m:ℚ)^2 + 14*(m:ℚ) + 12) / 12 := by
    linarith [ha m]
  have recurrence (n : ℕ) (hn : 5 < n) : ((a n : ℚ) =
      5*(a (n-1):ℚ)-10*(a (n-2):ℚ)+10*(a (n-3):ℚ)-5*(a (n-4):ℚ)+(a (n-5):ℚ)) := by
    simp (disch := omega) only [value, Nat.cast_sub, Nat.cast_ofNat, Nat.cast_one]
    ring
  refine ⟨?_, recurrence⟩
  let F : PowerSeries ℚ := PowerSeries.mk (fun n => if n = 0 then 0 else (a n : ℚ))
  change F * (1-X)^5 = _
  calc
    F * (1-X)^5 = F - 5 • (F * X^1) + 10 • (F * X^2) - 10 • (F * X^3)
        + 5 • (F * X^4) - F * X^5 := by simp only [nsmul_eq_mul]; ring
    _ = 11 • (X:PowerSeries ℚ)^1 + 22 • X^2 + 16 • X^3 - 4 • X^4 + X^5 := by
      ext n
      simp only [map_add, map_sub, map_nsmul, coeff_mul_X_pow', coeff_X_pow, F, coeff_mk]
      simp only [nsmul_eq_mul, Nat.cast_ofNat]
      by_cases hn : 5 < n
      · simp (disch := omega) only [if_pos, if_neg, mul_zero, add_zero, sub_zero]
        linarith [recurrence n hn]
      · interval_cases n <;> norm_num [value]
    _ = X*(11+22*X+16*X^2-4*X^3+X^4) := by simp only [nsmul_eq_mul]; ring

theorem necklace_quartic (n : ℕ) :
    12 * (necklaceCount n : ℚ) =
      23*(n:ℚ)^4 + 46*(n:ℚ)^3 + 37*(n:ℚ)^2 + 14*(n:ℚ) + 12 := by
  have hc : 5 * (necklaceCount n : ℚ) = (Nat.card (BalancedWord n) : ℚ) + 4 := by
    exact_mod_cast orbit_count n
  rw [word_coeff] at hc
  linarith only [hc, central_coeff n]

end OMA.S_oeis_a208599

open OMA.S_oeis_a208599 in
theorem OMA.solution : type_of% @OMA.S_oeis_a208599.main := by
  exact finish208599 necklaceCount necklace_quartic
