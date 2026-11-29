import OMAStatements.S_oeis_a138004
import Mathlib.Dynamics.PeriodicPts.Lemmas
import Mathlib.Algebra.CharP.Two
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases

namespace OMA.S_oeis_a138004

open Function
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

theorem ducci_lengths_nonempty {k : ℕ} (hk : Odd k) (hlt : 1 < k) :
    (nontrivialCycleLengths k).Nonempty := by
  let : NeZero k := ⟨by omega⟩
  let bit : Row k := fun i => if i = 0 then 1 else 0
  have hbit : ducci bit ≠ 0 := by
    intro h
    let i : Fin k := ⟨1, hlt⟩
    have hi : i ≠ 0 := by intro hh; have := congrArg Fin.val hh; simp [i] at this
    have := kernel_constant bit h i
    simp [bit, hi] at this
  let x : EvenRow k := ⟨ducci bit, sum_ducci bit⟩
  have hx := (evenStep_injective hk).mem_periodicPts x
  have sc : Semiconj (fun a : EvenRow k => a.1) evenStep ducci := fun _ => rfl
  exact ⟨minimalPeriod ducci x.1, x.1, hbit, sc.mapsTo_periodicPts hx, rfl⟩

private def repeatRow {d k : ℕ} [NeZero d] (x : Row d) : Row k :=
  fun i => x (Fin.ofNat d i.val)

private theorem repeatRow_injective {d k : ℕ} [NeZero d] (hle : d ≤ k) :
    Injective (@repeatRow d k _) := by
  intro x y h
  funext i
  have he := congrFun h (i.castLE hle)
  have hi : Fin.ofNat d (i.castLE hle).val = i := Fin.ext (Nat.mod_eq_of_lt i.isLt)
  simpa only [repeatRow, hi] using he

private theorem repeatRow_semiconj {d k : ℕ} [NeZero d] [NeZero k] (hd : d ∣ k) :
    Semiconj (@repeatRow d k _) ducci ducci := by
  intro x
  funext i
  simp only [repeatRow, ducci]
  congr 2
  apply Fin.ext
  simp [finRotate_apply, Fin.val_add, Nat.mod_mod_of_dvd _ hd]

theorem ducci_lengths_subset {d k : ℕ} (hk : 0 < k) (hd : 0 < d) (hdiv : d ∣ k) :
    nontrivialCycleLengths d ⊆ nontrivialCycleLengths k := by
  let : NeZero d := ⟨hd.ne'⟩
  let : NeZero k := ⟨hk.ne'⟩
  have inj := repeatRow_injective (Nat.le_of_dvd hk hdiv)
  have sc := repeatRow_semiconj hdiv
  rintro _ ⟨x, hx, hper, rfl⟩
  let y : Row k := repeatRow x
  have hperiod (n : ℕ) : IsPeriodicPt ducci n y ↔ IsPeriodicPt ducci n x := by
    constructor
    · intro hy
      exact inj (((sc.iterate_right n) x).trans hy)
    · exact fun h => h.map sc
  refine ⟨y, fun hy => hx (inj (show repeatRow x = repeatRow (0 : Row d) from hy)),
    sc.mapsTo_periodicPts hper, Nat.dvd_antisymm ?_ ?_⟩
  · exact isPeriodicPt_iff_minimalPeriod_dvd.mp ((hperiod _).2 (isPeriodicPt_minimalPeriod _ _))
  · exact isPeriodicPt_iff_minimalPeriod_dvd.mp ((hperiod _).1 (isPeriodicPt_minimalPeriod _ _))

theorem ducci_uniform_descends {d k m : ℕ} (hk : Odd k) (hd : 1 < d) (hdiv : d ∣ k)
    (hu : nontrivialCycleLengths k = {m}) : nontrivialCycleLengths d = {m} := by
  have hs := ducci_lengths_subset (k := k) (by obtain ⟨a, ha⟩ := hk; omega)
    (lt_trans Nat.zero_lt_one hd) hdiv
  rw [hu] at hs
  obtain ⟨v, hv⟩ := ducci_lengths_nonempty (hk.of_dvd_nat hdiv) hd
  have hm : v = m := hs hv
  subst v
  exact Set.Subset.antisymm hs (Set.singleton_subset_iff.mpr hv)

private theorem width_one_has_no_nonzero_cycle :
    nontrivialCycleLengths 1 = ∅ := by
  apply Set.eq_empty_iff_forall_notMem.mpr
  rintro m ⟨x, hx, ⟨p, hp, he⟩, _⟩
  cases p with
  | zero => omega
  | succ t =>
    change ducci^[t+1] x = x at he
    rw [iterate_succ_apply'] at he
    apply hx
    rw [← he]
    funext i
    change _ + _ = (0 : ZMod 2)
    simp only [finRotate_one, Equiv.refl_apply, CharTwo.add_self_eq_zero]

/-- The full OEIS conjecture is equivalent to ruling out all products of
two odd primes. The two primes may coincide. -/
theorem ducci_semiprime_reduction :
    (∀ k : ℕ, Odd k → (∃ m : ℕ, nontrivialCycleLengths k = {m}) → Nat.Prime k) ↔
    ∀ p q : ℕ, Nat.Prime p → Nat.Prime q → Odd p → Odd q →
      ¬ ∃ m : ℕ, nontrivialCycleLengths (p*q) = {m} := by
  constructor
  · intro h p q hp hq hop hoq hu
    exact (Nat.not_prime_mul hp.ne_one hq.ne_one) (h _ (hop.mul hoq) hu)
  · rintro h k hk ⟨m, hm⟩
    have hne : k ≠ 1 := by
      rintro rfl
      rw [width_one_has_no_nonzero_cycle] at hm
      simp at hm
    by_contra hnp
    obtain ⟨p, hp, a, hpa⟩ := Nat.exists_prime_and_dvd hne
    have ha : a ≠ 1 := by rintro rfl; apply hnp; simpa [hpa] using hp
    obtain ⟨q, hq, b, hqb⟩ := Nat.exists_prime_and_dvd ha
    have hpdiv : p ∣ k := ⟨a, hpa⟩
    have hpqdiv : p*q ∣ k := ⟨b, by rw [hpa, hqb, Nat.mul_assoc]⟩
    have hqdiv : q ∣ k := dvd_trans (dvd_mul_left _ _) hpqdiv
    exact h p q hp hq (hk.of_dvd_nat hpdiv) (hk.of_dvd_nat hqdiv)
      ⟨m, ducci_uniform_descends hk (hp.one_lt.trans_le (Nat.le_mul_of_pos_right _ hq.pos))
        hpqdiv hm⟩

end OMA.S_oeis_a138004

namespace OMA.R_oeis_a138004_R1

open OMA.S_oeis_a138004

/-- Exclude odd prime-square widths. -/
def H1 : Prop := ∀ p : ℕ, Nat.Prime p → Odd p →
  ¬ ∃ m : ℕ, nontrivialCycleLengths (p*p) = {m}

/-- Exclude products of distinct odd primes, with the smaller prime listed first. -/
def H2 : Prop := ∀ p q : ℕ, Nat.Prime p → Nat.Prime q → Odd p → Odd q → p < q →
  ¬ ∃ m : ℕ, nontrivialCycleLengths (p*q) = {m}

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a138004.main := by
  intro hs hd
  apply ducci_semiprime_reduction.mpr
  intro p q hp hq hop hoq
  rcases lt_trichotomy p q with hlt | heq | hgt
  · exact hd p q hp hq hop hoq hlt
  · subst q
    exact hs p hp hop
  · simpa only [Nat.mul_comm q p] using hd q p hq hp hoq hop hgt

end OMA.R_oeis_a138004_R1
