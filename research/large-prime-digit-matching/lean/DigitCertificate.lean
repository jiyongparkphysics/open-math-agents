import PrimePowerProjection
import DigitArithmetic

namespace MatchingPeeling

theorem DigitCertificate.matching (w : DigitCertificate) (hw : w.Valid)
    {R : Type*} (I : Finset R) (J : Finset ℕ) (size : I.card = J.card) (small : J.card ≤ 8)
    (digits : J ⊆ Finset.Icc 1 10) (a : R → ZMod w.p) (ha : ∀ i ∈ I, IsUnit (a i)) :
    ∃ f : I → J, Function.Injective f ∧ Function.Injective
      (fun i => a i.val * ((f i).val : ZMod w.p)) := by
  obtain ⟨hp,hq⟩ := DigitCertificate.primes hw
  obtain ⟨_,lower,_,_,hk,hh,order,dist⟩ := hw
  let _ : Fact w.p.Prime := ⟨hp⟩
  apply prime_power_digit_matching hq (e:=w.e) hh order I J size (small.trans_lt hk) a ha
  · intro d hd dvd
    obtain ⟨lo,hi⟩ := Finset.mem_Icc.mp (digits hd)
    have := Nat.le_of_dvd lo dvd
    omega
  · intro d hd f hf eq
    obtain ⟨ld,ud⟩ := Finset.mem_Icc.mp (digits hd)
    obtain ⟨lf,uf⟩ := Finset.mem_Icc.mp (digits hf)
    let i : Fin 10 := ⟨d-1,by omega⟩
    let j : Fin 10 := ⟨f-1,by omega⟩
    have di : i.val+1=d := by dsimp [i]; omega
    have fj : j.val+1=f := by dsimp [j]; omega
    have same : i=j := List.nodup_ofFn.mp dist (by simpa only [di,fj] using eq)
    simpa only [di,fj] using congrArg (fun t : Fin 10 => t.val+1) same

end MatchingPeeling
