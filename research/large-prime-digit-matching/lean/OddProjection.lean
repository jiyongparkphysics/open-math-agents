import SnevilyKnown
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.FieldTheory.Finite.Basic

namespace MatchingPeeling

private noncomputable def toImage {T : Type} [DecidableEq T] {k : ℕ} (f : Fin k → T)
    (hf : Function.Injective f) : Fin k ≃ (Finset.univ.image f) :=
  Equiv.ofBijective (fun i => ⟨f i, Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩⟩)
    ⟨fun i j h => hf (congrArg Subtype.val h),by
      intro x
      obtain ⟨i,_,hi⟩ := Finset.mem_image.mp x.property
      exact ⟨i,Subtype.ext hi⟩⟩

/-- Snevily's theorem for two injectively indexed lists in a group of odd order. -/
theorem odd_order_matching {T : Type} [CommGroup T] [Fintype T] {k : ℕ}
    (odd : Odd (Fintype.card T)) (a b : Fin k → T)
    (ha : Function.Injective a) (hb : Function.Injective b) :
    ∃ σ : Equiv.Perm (Fin k), Function.Injective (fun i => a i * b (σ i)) := by
  classical
  let A := Additive.ofMul ∘ a
  let B := Additive.ofMul ∘ b
  let l := toImage A (Additive.ofMul.injective.comp ha)
  let r := toImage B (Additive.ofMul.injective.comp hb)
  obtain ⟨e,he⟩ := snevily_conjecture (Additive T) (by simpa using odd)
    (Finset.univ.image A) (Finset.univ.image B) (by
      simpa only [Fintype.card_coe] using Fintype.card_congr (l.symm.trans r))
  let σ := (l.trans e).trans r.symm
  refine ⟨σ,?_⟩
  intro i j eq
  apply l.injective
  apply he
  have valA (i) : (l i).val=A i := rfl
  have valB (i) : (e (l i)).val=B (σ i) := by
    change (e (l i)).val=(r (r.symm (e (l i)))).val
    rw [r.apply_symm_apply]
  change (l i).val + (e (l i)).val = (l j).val + (e (l j)).val
  rw [valA,valA,valB,valB]
  exact congrArg Additive.ofMul eq

/-- Both lists may be projected to the odd-order power subgroup, provided
their images remain individually injective. -/
theorem odd_power_projection {G : Type} [CommGroup G] [IsCyclic G] [Fintype G]
    {k h : ℕ} (odd : Odd (Nat.card G / (Nat.card G).gcd h))
    (a b : Fin k → G) (ha : Function.Injective (fun i => a i ^ h))
    (hb : Function.Injective (fun i => b i ^ h)) :
    ∃ σ : Equiv.Perm (Fin k), Function.Injective (fun i => a i * b (σ i)) := by
  classical
  let φ : G →* G := powMonoidHom h
  let ψ := φ.rangeRestrict
  have odd' : Odd (Fintype.card φ.range) := by
    rwa [← Nat.card_eq_fintype_card, IsCyclic.card_powMonoidHom_range]
  obtain ⟨σ,hs⟩ := odd_order_matching odd' (ψ ∘ a) (ψ ∘ b)
    (fun _ _ h => ha (congrArg Subtype.val h)) (fun _ _ h => hb (congrArg Subtype.val h))
  exact ⟨σ, fun _ _ he => hs (by simpa only [Function.comp_apply,← map_mul] using congrArg ψ he)⟩

/-- At primes congruent to three mod four, squaring places the products in an
odd-order group. Distinct coefficients up to sign and distinct decimal digits suffice. -/
theorem odd_square_digits {p k : ℕ} [Fact p.Prime] (hp : 23 ≤ p) (mod4 : p%4=3)
    (a : Fin k → ZMod p) (ha : ∀ i, IsUnit (a i))
    (apart : Function.Injective (fun i => a i ^ 2))
    (D : Finset ℕ) (count : D.card = k) (digits : D ⊆ Finset.Icc 1 10) :
    ∃ f : Fin k → D, Function.Injective f ∧ Function.Injective
      (fun i => a i * ((f i).val : ZMod p)) := by
  classical
  let b := (Fintype.equivFinOfCardEq (α := D) (by simpa using count)).symm
  have bounds (i : Fin k) := Finset.mem_Icc.mp (digits (b i).property)
  let d (i : Fin k) : (ZMod p)ˣ := Units.mk0 ((b i).val : ZMod p) (by
    intro z
    have dvd := (ZMod.natCast_eq_zero_iff _ _).mp z
    have le := Nat.le_of_dvd (bounds i).1 dvd
    have := (bounds i).2
    omega)
  have separate : Function.Injective (fun i => d i ^ 2) := by
    intro i j eq
    have pows := congrArg (fun u : (ZMod p)ˣ => (u : ZMod p)) eq
    change (((b i).val : ZMod p)^2) = ((b j).val : ZMod p)^2 at pows
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp pows with same | opp
    · apply b.injective
      apply Subtype.ext
      have e := congrArg ZMod.val same
      rwa [ZMod.val_natCast_of_lt (by have := bounds i; omega),
        ZMod.val_natCast_of_lt (by have := bounds j; omega)] at e
    · have z : (((b i).val + (b j).val : ℕ) : ZMod p) = 0 := by push_cast; rw [opp,neg_add_cancel]
      have dvd := (ZMod.natCast_eq_zero_iff _ _).mp z
      have bi := bounds i
      have bj := bounds j
      have le := Nat.le_of_dvd (show 0 < (b i).val + (b j).val by omega) dvd
      omega
  have repr : 2 ∣ p-1 := by use (p-1)/2; omega
  have odd : Odd (Nat.card (ZMod p)ˣ / (Nat.card (ZMod p)ˣ).gcd 2) := by
    rw [Nat.card_eq_fintype_card,ZMod.card_units,Nat.gcd_eq_right repr]
    exact ⟨(p-3)/4,by omega⟩
  obtain ⟨σ,hs⟩ := odd_power_projection (h:=2) odd (fun i => (ha i).unit) d
    (fun _ _ h => apart (by simpa using congrArg (fun u : (ZMod p)ˣ => (u : ZMod p)) h)) separate
  refine ⟨b ∘ σ,b.injective.comp σ.injective,?_⟩
  intro i j he
  apply hs
  apply Units.ext
  simpa [d,Function.comp_def] using he

end MatchingPeeling
