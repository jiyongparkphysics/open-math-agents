import GoodCount
import FiveCount
import SplitPrimes

namespace A015134.SplitCount

open Function GoodCount SplitPrimes OMA.S_oeis_a015134

private theorem baseline_sum (p k : ℕ) [NeZero p] (F : Pairs p (k+1) → ℚ)
    (G : Pairs p k → ℚ) (w : ℚ) (value : ∀ lo hi,
      F (join p k lo hi) = (if lo=0 then G hi else w)) :
    ∑ z, F z = (∑ z, G z) + ((p:ℚ)^2-1)*(p:ℚ)^(2*k)*w := by
  classical
  have row (hi : Pairs p k) :
      (∑ lo : ZMod p × ZMod p, F (join p k lo hi)) = G hi + ((p:ℚ)^2-1)*w := by
    have h (lo : ZMod p × ZMod p) : F (join p k lo hi) =
        (if lo=0 then G hi-w else 0)+w := by rw [value]; split <;> simp_all
    simp_rw [h]
    rw [Finset.sum_add_distrib]
    simp [ZMod.card]
    ring
  calc
    _ = ∑ d : (ZMod p × ZMod p) × Pairs p k, F (join p k d.1 d.2) := ((pairDigits p k).symm.sum_comp F).symm
    _ = ∑ hi : Pairs p k, (G hi + ((p:ℚ)^2-1)*w) := by
      rw [Fintype.sum_prod_type,Finset.sum_comm]
      exact Finset.sum_congr rfl (fun hi _ => row hi)
    _ = _ := by
      rw [Finset.sum_add_distrib]
      congr 1
      simp [Pairs,ZMod.card,pow_mul]
      ring

private def bonus (p k : ℕ) (c : ZMod (p^(k+1))) (w : ℚ) (z : Pairs p (k+1)) : ℚ :=
  if (z.1.val : ZMod p)=0 then 0 else if z.2=c*z.1 then w else 0

private theorem bonus_sum (p k : ℕ) [NeZero p] (c : ZMod (p^(k+1))) (w : ℚ) :
    ∑ z, bonus p k c w z = ((p:ℚ)-1)*(p:ℚ)^k*w := by
  classical
  have row (x : ZMod (p^(k+1))) : (∑ y : ZMod (p^(k+1)), bonus p k c w (x,y)) =
      if (x.val : ZMod p)=0 then 0 else w := by
    by_cases hx : (x.val : ZMod p)=0 <;> simp [bonus,hx]
  calc
    _ = ∑ x : ZMod (p^(k+1)), (if (x.val : ZMod p)=0 then 0 else w) := by
      rw [Fintype.sum_prod_type]
      exact Finset.sum_congr rfl (fun x _ => row x)
    _ = ∑ d : ZMod p × ZMod (p^k), (if ((digit p k d.1 d.2).val : ZMod p)=0 then 0 else w) :=
      ((digits p k).symm.sum_comp (fun x => if (x.val : ZMod p)=0 then (0:ℚ) else w)).symm
    _ = _ := by
      simp_rw [low_digit]
      rw [Fintype.sum_prod_type,Finset.sum_comm]
      have h (lo : ZMod p) : (if lo=0 then 0 else w) = w - (if lo=0 then w else 0) := by
        by_cases e : lo=0 <;> simp [e]
      simp_rw [h,Finset.sum_sub_distrib]
      simp [ZMod.card]
      ring

theorem split_step {p d : ℕ} [NeZero p] (hspec : SplitSpectrum p d) (k : ℕ) :
    (a (p^(k+1)) : ℚ) = a (p^k) + (((p:ℚ)^2-1)*(p:ℚ)^k+((p:ℚ)-1))/(2*d) := by
  classical
  obtain ⟨c,hc⟩ := hspec k
  let L := d*p^k
  let w : ℚ := 1/((2*L : ℕ):ℚ)
  let f {i : ℕ} (z : Pairs p i) : ℚ := 1 / minimalPeriod GoodCount.move z
  let b := bonus p k c w
  let F (z : Pairs p (k+1)) := f z-b z
  have value (lo : ZMod p × ZMod p) (hi : Pairs p k) :
      F (join p k lo hi) = if lo=0 then f hi else w := by
    by_cases h : lo=0
    · subst lo
      have hx : ((join p k 0 hi).1.val : ZMod p)=0 := low_digit p k 0 hi.1
      simp only [F,f,b,bonus,hx,period_join_zero,if_true,sub_zero]
    · have hn : lo.1≠0 ∨ lo.2≠0 := by by_contra! e; exact h (Prod.ext e.1 e.2)
      let z := join p k lo hi
      have hz : (z.1.val : ZMod p)≠0 ∨ (z.2.val : ZMod p)≠0 := by
        simpa only [z,join,low_digit] using hn
      have per := hc z hz
      change minimalPeriod GoodCount.move z = if z.2=c*z.1 then L else 2*L at per
      by_cases line : z.2=c*z.1
      · let red := ZMod.castHom (show p ∣ p^(k+1) from dvd_pow_self p (by omega)) (ZMod p)
        have hr := congrArg red line
        rw [map_mul] at hr
        simp only [red,ZMod.castHom_apply,ZMod.cast_eq_val] at hr
        have hx : (z.1.val : ZMod p)≠0 := by
          intro eq
          exact hz.elim (fun a => a eq) (fun a => a (by rw [hr,eq,mul_zero]))
        simp only [if_pos line] at per
        rw [if_neg h]
        change (1:ℚ)/minimalPeriod GoodCount.move z - bonus p k c w z = w
        rw [per]
        simp only [bonus,if_neg hx,if_pos line,w,Nat.cast_mul,Nat.cast_ofNat]
        ring
      · rw [if_neg h]
        change (1:ℚ)/minimalPeriod GoodCount.move z - bonus p k c w z = w
        simp only [if_neg line] at per
        rw [per]
        simp [bonus,line,w]
  have base := baseline_sum p k F (fun z => f z) w value
  have extra := bonus_sum p k c w
  change ∑ z, b z = _ at extra
  rw [FiveCount.a_eq_sum_inverse_period,FiveCount.a_eq_sum_inverse_period]
  change ∑ z : Pairs p (k+1), f z = (∑ z : Pairs p k, f z)+_
  calc
    _ = (∑ z, F z)+(∑ z, b z) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl (fun z _ => by simp [F])
    _ = _ := by
      rw [base,extra,add_assoc]
      congr 1
      dsimp only [w,L]
      push_cast
      rw [two_mul k,pow_add]
      have hp : (p:ℚ) ≠ 0 := by exact_mod_cast NeZero.ne p
      by_cases hd : d=0
      · simp [hd]
      · have hd' : (d:ℚ) ≠ 0 := by exact_mod_cast hd
        field_simp
        <;> ring

theorem a_eleven (n : ℕ) : (a (11^n) : ℚ) = (6*11^n-1)/5+n := by
  induction n with
  | zero => norm_num [a,orbit]
  | succ n ih =>
    rw [split_step spectrum_eleven,ih,pow_succ]
    push_cast
    ring

theorem a_nineteen (n : ℕ) : (a (19^n) : ℚ) = (10*19^n-1)/9+n := by
  induction n with
  | zero => norm_num [a,orbit]
  | succ n ih =>
    rw [split_step spectrum_nineteen,ih,pow_succ]
    push_cast
    ring

theorem a_twentyNine (n : ℕ) : (a (29^n) : ℚ) = (15*29^n-8)/7+2*n := by
  induction n with
  | zero => norm_num [a,orbit]
  | succ n ih =>
    rw [split_step spectrum_twentyNine,ih,pow_succ]
    push_cast
    ring

end A015134.SplitCount


