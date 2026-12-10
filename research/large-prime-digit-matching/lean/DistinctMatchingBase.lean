import DistinctRanges
import DistinctFactorsVerify
import ThreeDigits

namespace DigitPermanent
open Finset

theorem matching_of_checks (checks : ∀ b : Fin 32, batchTest b.val = true)
    (small_values : ∀ S ∈ (Icc 1 10).powerset, S.card ≤ 2 →
      0 < T 1 (code S) ∧ T 1 (code S) < 23)
    {p k : ℕ} [hp : Fact p.Prime] (lower : 23 ≤ p) (upto : k ≤ 8)
    (a : Fin k → ZMod p) (units : ∀ i, IsUnit (a i)) (apart : Function.Injective a)
    (D : Finset ℕ) (digits_subset : D ⊆ Icc 1 10) (count : D.card = k) :
    ∃ f : Fin k → D, Function.Injective f ∧ Function.Injective (fun i => a i * ((f i).val : ZMod p)) := by
  classical
  by_cases triple : k = 3
  · have count3 := count.trans triple
    clear count
    subst k
    exact MatchingPeeling.three_digit_matching lower a units D digits_subset count3
  let b := (Fintype.equivFinOfCardEq (α := D) (by simpa using count)).symm
  let d (i : Fin k) := (b i).val
  have hd : Function.Injective d := Subtype.val_injective.comp b.injective
  have ed : entries d = D := by
    ext x
    constructor
    · intro mem
      obtain ⟨i,_,rfl⟩ := mem_image.mp mem
      exact (b i).property
    · intro mem
      obtain ⟨i,hi⟩ := b.surjective ⟨x,mem⟩
      exact mem_image.mpr ⟨i,mem_univ _,congrArg Subtype.val hi⟩
  have sub : entries d ⊆ Icc 1 10 := ed ▸ digits_subset
  have eg := encode D (mem_powerset.mpr digits_subset)
  have witness : ∃ h ∈ exponents, (p-1).Coprime h ∧ ¬ p ∣ T h (code D) := by
    by_cases small : k ≤ 2
    · obtain ⟨pos,ub⟩ := small_values D (mem_powerset.mpr digits_subset) (by omega)
      exact ⟨1,by decide,by simp,fun dvd => (by have := Nat.le_of_dvd pos dvd; omega)⟩
    · apply DigitPermanentFactors.covered eg.1 _ _ hp.out lower
      · rw [eg.2]; omega
      · rw [eg.2]; omega
  obtain ⟨h,mem,cop,nz⟩ := witness
  have v := eval_of_batches checks mem d hd sub upto
  rw [ed] at v
  let au (i : Fin k) := (units i).unit
  have hu : Function.Injective au := by
    intro i j he
    exact apart (by simpa [au] using congrArg (fun u : (ZMod p)ˣ => (u : ZMod p)) he)
  obtain ⟨σ,hs⟩ := matching d au hu cop (v ▸ nz)
  exact ⟨b ∘ σ,b.injective.comp σ.injective,by simpa [au,d,Function.comp_def] using hs⟩

end DigitPermanent
