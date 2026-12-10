import OMAReductions.R_Erdos425_erdos_425_parts_i_R1_H1_R1
import Mathlib.Data.Nat.Find
import Mathlib.Order.Filter.AtTopBot.Tendsto
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Tactic

open Filter
namespace EC425

def root (n : ℕ) : ℕ := Nat.findGreatest (fun k : ℕ => k^3 ≤ n) n

theorem root_pow_le (n : ℕ) : (root n)^3 ≤ n :=
  Nat.findGreatest_spec (P := fun k : ℕ => k^3 ≤ n) (Nat.zero_le n) (by simp)

theorem lt_root_succ_pow (n : ℕ) : n < (root n + 1)^3 := by
  apply lt_of_not_ge
  intro h
  have hle := Nat.le_findGreatest (P := fun k : ℕ => k^3 ≤ n)
    ((Nat.le_pow (by decide : 0 < 3)).trans h) h
  exact (Nat.not_succ_le_self _) hle

theorem tendsto_root : Tendsto root atTop atTop := by
  refine tendsto_atTop.2 fun k => ?_
  exact (eventually_ge_atTop (k^3)).mono fun n hn =>
    Nat.le_findGreatest (P := fun j : ℕ => j^3 ≤ n) ((Nat.le_pow (by decide : 0 < 3)).trans hn) hn

end EC425

open Filter
open scoped Topology

namespace EC425

noncomputable def weight (n : ℕ) : ℝ :=
  (n : ℝ) ^ ((3 : ℝ) / 4) * (Real.log n) ^ (-(3 : ℝ) / 2)

private theorem mesh_bound (n k : ℕ) (hk : 1 ≤ k) (lo : k^3 ≤ n)
    (hi : n < (k+1)^3) :
    ((n-k^3 : ℕ) : ℝ) ≤ 7 * (n : ℝ)^((2:ℝ)/3) := by
  have h1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have h2 : (k : ℝ)^3 ≤ n := by exact_mod_cast lo
  have h3 : (n : ℝ) < ((k : ℝ)+1)^3 := by exact_mod_cast hi
  have h4 := Real.rpow_le_rpow (by positivity : 0 ≤ (k : ℝ)^3) h2 (by norm_num : (0:ℝ) ≤ 2/3)
  rw [← Real.rpow_natCast_mul (by positivity) 3] at h4
  norm_num at h4
  rw [Nat.cast_sub lo, Nat.cast_pow]
  have h5 : (k : ℝ) ≤ (k : ℝ)^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr h1) (show (0:ℝ) ≤ k by positivity)]
  nlinarith

private theorem mesh_fraction (r : ℕ → ℕ) (lo : ∀ n, r n^3 ≤ n)
    (hi : ∀ n, n < (r n+1)^3) (rt : Tendsto r atTop atTop) :
    Tendsto (fun n => ((n-r n^3 : ℕ):ℝ) / (n : ℝ)) atTop (𝓝 0) := by
  have ds : Tendsto (fun n : ℕ => 7 * (n : ℝ)^(-(1/3:ℝ))) atTop (𝓝 0) := by
    simpa using (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ) < 1/3)).comp
      (tendsto_natCast_atTop_atTop (R:=ℝ)) |>.const_mul (7:ℝ)
  apply squeeze_zero' (Eventually.of_forall fun n => by positivity) _ ds
  filter_upwards [eventually_ge_atTop 1, rt.eventually_ge_atTop 1] with n hn hk
  have hp : (0:ℝ) < n := by exact_mod_cast (show 0<n by omega)
  rw [div_le_iff₀ hp]
  have e : (n:ℝ)^(-(1/3:ℝ)) * n = (n:ℝ)^((2:ℝ)/3) := by
    rw [← Real.rpow_add_one hp.ne']; norm_num
  rw [mul_assoc, e]
  exact mesh_bound n (r n) hk (lo n) (hi n)

theorem gap_limit (r : ℕ → ℕ) (lo : ∀ n, r n^3 ≤ n)
    (hi : ∀ n, n < (r n+1)^3) (rt : Tendsto r atTop atTop) :
    Tendsto (fun n => ((n-r n^3 : ℕ):ℝ) / weight n) atTop (𝓝 0) := by
  have ds : Tendsto (fun n : ℕ => 7 * (Real.log (n : ℝ))^((3:ℝ)/2) / (n:ℝ)^((1:ℝ)/12))
      atTop (𝓝 0) := by
    have h := (isLittleO_log_rpow_rpow_atTop ((3:ℝ)/2)
      (by norm_num : (0:ℝ) < 1/12)).tendsto_div_nhds_zero.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
    simpa [Function.comp_def, mul_div_assoc] using h.const_mul (7:ℝ)
  apply squeeze_zero' _ _ ds
  · filter_upwards [eventually_ge_atTop 2] with n hn
    have hn' : (1 : ℝ) < n := by exact_mod_cast (show 1<n by omega)
    have hl := Real.log_pos hn'
    unfold weight
    positivity
  · filter_upwards [eventually_ge_atTop 2, rt.eventually_ge_atTop 1] with n hn hk
    have hn' : (1 : ℝ) < n := by exact_mod_cast (show 1<n by omega)
    have hp : (0:ℝ) < n := by linarith
    have hl := Real.log_pos hn'
    have hw : 0 < weight n := by unfold weight; positivity
    rw [div_le_iff₀ hw]
    calc
      _ ≤ 7 * (n : ℝ)^((2:ℝ)/3) := mesh_bound n (r n) hk (lo n) (hi n)
      _ = _ := by
        unfold weight
        rw [show -(3:ℝ)/2 = -(3/2:ℝ) by ring, Real.rpow_neg hl.le,
          show (3:ℝ)/4 = 2/3+1/12 by norm_num, Real.rpow_add hp]
        field_simp

theorem scale_limit (r : ℕ → ℕ) (lo : ∀ n, r n^3 ≤ n)
    (hi : ∀ n, n < (r n+1)^3) (rt : Tendsto r atTop atTop) :
    Tendsto (fun n => weight (r n^3) / weight n) atTop (𝓝 1) := by
  have rat : Tendsto (fun n : ℕ => ((r n^3 : ℕ):ℝ) / n) atTop (𝓝 1) := by
    have h := (tendsto_const_nhds (x:= (1 : ℝ))).sub (mesh_fraction r lo hi rt)
    rw [sub_zero] at h
    apply h.congr'
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hp : (0:ℝ) < n := by exact_mod_cast (show 0<n by omega)
    simp only [Nat.cast_sub (lo n)]
    field_simp
    ring
  have lr : Tendsto (fun n : ℕ => Real.log (((r n^3 : ℕ):ℝ) / n)) atTop (𝓝 0) := by
    simpa only [Real.log_one, Function.comp_def] using (Real.continuousAt_log (by norm_num : (1:ℝ)≠0)).tendsto.comp rat
  have lg : Tendsto (fun n : ℕ => Real.log (n:ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have ratlog : Tendsto (fun n : ℕ => Real.log ((r n^3 : ℕ):ℝ) / Real.log n) atTop (𝓝 1) := by
    have h := (lr.div_atTop lg).add (tendsto_const_nhds (x:= (1:ℝ)))
    rw [zero_add] at h
    apply h.congr'
    filter_upwards [eventually_ge_atTop 2, rt.eventually_ge_atTop 1] with n hn hk
    have hn' : (1:ℝ) < n := by exact_mod_cast (show 1<n by omega)
    have hp : (0:ℝ) < n := by linarith
    have hk' : (0:ℝ) < r n := by exact_mod_cast (show 0<r n by omega)
    have hl := Real.log_pos hn'
    rw [Real.log_div (by positivity) hp.ne']
    field_simp
    ring
  have a := (Real.continuousAt_rpow_const (1 : ℝ) ((3:ℝ)/4) (Or.inl one_ne_zero)).tendsto.comp rat
  have b := (Real.continuousAt_rpow_const (1 : ℝ) (-(3:ℝ)/2) (Or.inl one_ne_zero)).tendsto.comp ratlog
  have ab := a.mul b
  simp only [Real.one_rpow, mul_one] at ab
  apply ab.congr'
  filter_upwards [eventually_ge_atTop 2, rt.eventually_ge_atTop 2] with n hn hk
  have hn' : (1:ℝ) < n := by exact_mod_cast (show 1<n by omega)
  have hk' : (1:ℝ) < r n := by exact_mod_cast (show 1<r n by omega)
  have hl := Real.log_pos hn'
  have hlk : 0 ≤ Real.log ((r n^3:ℕ):ℝ) := Real.log_nonneg (by push_cast; exact one_le_pow₀ hk'.le)
  change (_ / _) ^ ((3:ℝ)/4) * (_ / _) ^ (-(3:ℝ)/2) = _
  rw [Real.div_rpow (by positivity) (by positivity), Real.div_rpow hlk hl.le]
  unfold weight
  ring

end EC425

namespace EC425

open Erdos425 Finset

private theorem maximizing (n : ℕ) : ∃ A : Finset ℕ,
    A ⊆ Icc 1 n ∧ PairProductDistinct A ∧ A.card = pairProductExtremal n := by
  classical
  let P (k : ℕ) := ∃ A : Finset ℕ, A ⊆ Icc 1 n ∧ PairProductDistinct A ∧ A.card = k
  have zero : P 0 := ⟨∅, empty_subset _, by simp [PairProductDistinct], card_empty⟩
  exact Nat.findGreatest_spec (Nat.zero_le n) zero

private theorem card_le_extremal {n : ℕ} {A : Finset ℕ}
    (hs : A ⊆ Icc 1 n) (hd : PairProductDistinct A) : A.card ≤ pairProductExtremal n := by
  classical
  apply Nat.le_findGreatest
  · simpa using Finset.card_le_card hs
  · exact ⟨A, hs, hd, rfl⟩

private theorem extremal_bounds {m n : ℕ} (hmn : m ≤ n) :
    pairProductExtremal m ≤ pairProductExtremal n ∧
    pairProductExtremal n ≤ pairProductExtremal m + (n-m) := by
  classical
  constructor
  · obtain ⟨A, hA, hD, hC⟩ := maximizing m
    rw [← hC]
    exact card_le_extremal (hA.trans (Icc_subset_Icc_right hmn)) hD
  · obtain ⟨A, hA, hD, hC⟩ := maximizing n
    let B := Icc 1 m
    have kept : (A ∩ B).card ≤ pairProductExtremal m := by
      apply card_le_extremal inter_subset_right
      intro a b c d ha hb hc hd
      exact hD (mem_inter.mp ha).1 (mem_inter.mp hb).1 (mem_inter.mp hc).1 (mem_inter.mp hd).1
    have dropped : A \ B ⊆ Ioc m n := by
      intro x hx
      obtain ⟨ha, hb⟩ := mem_sdiff.mp hx
      obtain ⟨lo, hi⟩ := mem_Icc.mp (hA ha)
      exact mem_Ioc.mpr ⟨lt_of_not_ge (fun h => hb (mem_Icc.mpr ⟨lo, h⟩)), hi⟩
    have count : (A \ B).card ≤ n-m := by simpa using Finset.card_le_card dropped
    have part := card_inter_add_card_sdiff A B
    omega

private theorem prime_bounds {m n : ℕ} (hmn : m ≤ n) :
    Nat.primeCounting m ≤ Nat.primeCounting n ∧
    Nat.primeCounting n ≤ Nat.primeCounting m + (n-m) := by
  refine ⟨Nat.monotone_primeCounting hmn, ?_⟩
  change Nat.count Nat.Prime (n+1) ≤ Nat.count Nat.Prime (m+1) + (n-m)
  rw [show n+1 = (m+1)+(n-m) by omega, Nat.count_add]
  exact Nat.add_le_add_left (Nat.count_le _) _

theorem excess_step (m n : ℕ) (h : m ≤ n) :
    |((Erdos425.pairProductExtremal n : ℝ) - (Nat.primeCounting n : ℝ)) -
      ((Erdos425.pairProductExtremal m : ℝ) - (Nat.primeCounting m : ℝ))| ≤ ((n-m : ℕ) : ℝ) := by
  obtain ⟨fmono, fstep⟩ := extremal_bounds h
  obtain ⟨pmono, pstep⟩ := prime_bounds h
  have f₁ : (pairProductExtremal m : ℝ) ≤ pairProductExtremal n := by exact_mod_cast fmono
  have f₂ : (pairProductExtremal n : ℝ) ≤ (pairProductExtremal m : ℝ) + ((n-m : ℕ) : ℝ) := by exact_mod_cast fstep
  have p₁ : (Nat.primeCounting m : ℝ) ≤ Nat.primeCounting n := by exact_mod_cast pmono
  have p₂ : (Nat.primeCounting n : ℝ) ≤ (Nat.primeCounting m : ℝ) + ((n-m : ℕ) : ℝ) := by exact_mod_cast pstep
  exact abs_le.mpr ⟨by linarith, by linarith⟩

end EC425

open Filter Erdos425
open scoped Topology

theorem OMA.solution : OMA.R_Erdos425_erdos_425_parts_i_R1_H1_R1.H2 := by
  let e : ℕ → ℝ := fun n => (pairProductExtremal n : ℝ) - Nat.primeCounting n
  refine ⟨EC425.root, EC425.tendsto_root, EC425.scale_limit _ EC425.root_pow_le
    EC425.lt_root_succ_pow EC425.tendsto_root, ?_⟩
  change Tendsto (fun n => (e n - e (EC425.root n ^ 3)) / EC425.weight n) atTop (𝓝 0)
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) _
    (EC425.gap_limit _ EC425.root_pow_le EC425.lt_root_succ_pow EC425.tendsto_root)
  filter_upwards [eventually_ge_atTop 2] with n hn
  have nlarge : (1 : ℝ) < n := by exact_mod_cast (show 1 < n by omega)
  have wpos : 0 < EC425.weight n :=
    mul_pos (Real.rpow_pos_of_pos (by linarith) _) (Real.rpow_pos_of_pos (Real.log_pos nlarge) _)
  rw [Real.norm_eq_abs, abs_div, abs_of_pos wpos]
  exact div_le_div_of_nonneg_right (EC425.excess_step _ n (EC425.root_pow_le n)) wpos.le
