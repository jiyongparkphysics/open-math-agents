import ScalarZeros
import UnramifiedCertificate

namespace A015134.Unramified

open GoodPeriods ScalarZeros OMA.S_oeis_a015134

/-- The only Fibonacci zero in one Pisano period is the initial zero precisely
when the half-period is odd. -/
theorem one_zero_iff_odd_half' {p e : ℕ} (hp : p.Prime) (h3 : 2<p)
    (hd : pisano p = 2*e) : InA053032 p ↔ Odd e := by
  let S := (Finset.range (pisano p)).filter (fun k => p ∣ Nat.fib k)
  have hdpos := (Wss.pisano_bounds hp.pos).1
  have hep : 0<e := by omega
  have zmem : 0∈S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hdpos,by simp⟩
  have hpow : (w : QA (ZMod p))^(2*e)=1 := (omega_period hp.pos _).mpr (hd ▸ dvd_refl _)
  constructor
  · intro h
    by_contra no
    have ev : Even e := (Nat.even_or_odd e).resolve_right no
    have mem : e∈S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),
      omega_half_fib_of_even hp h3 ev hpow⟩
    have hc : S.card=1 := h.2.2
    obtain ⟨r,hr⟩ := Finset.card_eq_one.mp hc
    rw [hr] at zmem mem
    exact (Nat.ne_of_gt hep) ((Finset.eq_of_mem_singleton mem).trans
      (Finset.eq_of_mem_singleton zmem).symm)
  · intro ho
    refine ⟨hp,hp.odd_of_ne_two (by omega),?_⟩
    change S.card=1
    apply Finset.card_eq_one.mpr
    refine ⟨0,Finset.ext (fun k => ?_)⟩
    constructor
    · intro hk
      obtain ⟨kr,kfib⟩ := Finset.mem_filter.mp hk
      have klt := Finset.mem_range.mp kr
      have d4 := (omega_period hp.pos _).mp (omega_four_mul_of_fib k kfib)
      rw [hd,show 4*k=2*(2*k) by omega,Nat.mul_dvd_mul_iff_left (by decide : 0<2)] at d4
      have hcop := Nat.coprime_two_right.mpr ho
      have de : e ∣ k := hcop.dvd_of_dvd_mul_left d4
      obtain ⟨q,hq⟩ := de
      have qlt : q<2 := by
        apply Nat.lt_of_mul_lt_mul_left (a:=e)
        calc e*q = k := hq.symm
             _ < e*2 := by omega
      have kzero : k=0 := by
        have qq : q=0 ∨ q=1 := by omega
        rcases qq with he|he
        · simpa [he] using hq
        · exfalso
          exact omega_half_not_fib_of_odd hp h3 ho hpow (by simpa [hq,he] using kfib)
      simpa [kzero]
    · intro hk
      exact (Finset.eq_of_mem_singleton hk).symm ▸ zmem

theorem one_zero_iff_odd_half {p e : ℕ} (hp : p.Prime) (h3 : 2<p)
    (_h5 : p≠5) (hd : pisano p=2*e) : InA053032 p ↔ Odd e :=
  one_zero_iff_odd_half' hp h3 hd

end A015134.Unramified
