import LatinThree
import TwoValues

namespace MatchingPeeling

/-- All three-row decimal product matchings exist at every prime at least 23. -/
theorem three_digit_matching {p : ℕ} [Fact p.Prime] (hp : 23 ≤ p)
    (a : Fin 3 → ZMod p) (units : ∀ i, IsUnit (a i)) (D : Finset ℕ)
    (digits : D ⊆ Finset.Icc 1 10) (count : D.card = 3) :
    ∃ f : Fin 3 → D, Function.Injective f ∧ Function.Injective (fun i => a i * ((f i).val : ZMod p)) := by
  classical
  have two (u v : ZMod p) (hu : u ≠ 0) (hv : v ≠ 0) (cover : ∀ i, a i=u ∨ a i=v) :
      ∃ f : Fin 3 → D, Function.Injective f ∧ Function.Injective (fun i => a i * ((f i).val : ZMod p)) := by
    obtain ⟨f,hf,hm⟩ := two_values_match hp Finset.univ D digits (by simp [count]) a hu hv
      (fun i _ => cover i)
    let inc (i : Fin 3) : (Finset.univ : Finset (Fin 3)) := ⟨i,Finset.mem_univ _⟩
    have hi : Function.Injective inc := fun _ _ h => congrArg Subtype.val h
    exact ⟨f ∘ inc,hf.comp hi,hm.comp hi⟩
  by_cases h01 : a 0=a 1
  · apply two (a 1) (a 2) (units 1).ne_zero (units 2).ne_zero
    intro i
    fin_cases i <;> simp_all
  by_cases h02 : a 0=a 2
  · apply two (a 1) (a 2) (units 1).ne_zero (units 2).ne_zero
    intro i
    fin_cases i <;> simp_all
  by_cases h12 : a 1=a 2
  · apply two (a 0) (a 2) (units 0).ne_zero (units 2).ne_zero
    intro i
    fin_cases i <;> simp_all
  have rowInj : Function.Injective a := by
    intro i j he
    fin_cases i <;> fin_cases j <;> simp_all
  let b := (Fintype.equivFinOfCardEq (α := D) (by simpa using count)).symm
  let d (j : Fin 3) : ZMod p := (b j).val
  have bounds (i : Fin 3) := Finset.mem_Icc.mp (digits (b i).property)
  have values (i : Fin 3) : (d i).val = (b i).val :=
    ZMod.val_natCast_of_lt (by have := bounds i; omega)
  have dinj : Function.Injective d := by
    intro i j e
    apply b.injective
    apply Subtype.ext
    simpa only [values] using congrArg ZMod.val e
  have dnz (j) : d j ≠ 0 := by
    intro hz
    have h := congrArg ZMod.val hz
    rw [values,ZMod.val_zero] at h
    have := (bounds j).1
    omega
  obtain ⟨f,hf,hm⟩ := latin_three (fun i j => a i * d j)
    (fun i _ _ h => dinj (mul_left_cancel₀ (units i).ne_zero h))
    (fun j _ _ h => rowInj (mul_right_cancel₀ (dnz j) h))
  exact ⟨b ∘ f,b.injective.comp hf,hm⟩

end MatchingPeeling
