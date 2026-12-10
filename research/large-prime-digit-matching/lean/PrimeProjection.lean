import AdditiveMatching
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.Data.Nat.Prime.Factorial

namespace MatchingPeeling

/-- An injective digit projection to a cyclic group of prime order suffices, even for repeated rows. -/
theorem cyclic_projection {G : Type*} [Group G] [IsCyclic G] {q h k : ℕ}
    [Fact q.Prime] (hh : 0 < h) (size : Nat.card G = q*h) (hk : k < q)
    (a b : Fin k → G) (inj : Function.Injective (fun i => b i ^ h)) :
    ∃ σ : Equiv.Perm (Fin k), Function.Injective (fun i => a i * b (σ i)) := by
  classical
  let _ : NeZero (q*h) := ⟨Nat.mul_ne_zero (Fact.out : q.Prime).ne_zero hh.ne'⟩
  let e : Multiplicative (ZMod (q*h)) ≃* G := size ▸ (zmodCyclicMulEquiv (G := G) inferInstance)
  let L (x : G) := (e.symm x).toAdd
  let π := ZMod.castHom (dvd_mul_right q h) (ZMod q)
  let c (x : G) := π (L x)
  have cprod (x y : G) : c (x*y) = c x + c y := by simp [c,L]
  have binj : Function.Injective (fun i => c (b i)) := by
    intro i j hij
    change π (L (b i)) = π (L (b j)) at hij
    simp only [π,ZMod.castHom_apply,ZMod.cast_eq_val] at hij
    have hmod := (ZMod.natCast_eq_natCast_iff _ _ _).mp hij
    have lifted := (ZMod.natCast_eq_natCast_iff _ _ _).mpr (hmod.mul_right' h)
    apply inj
    apply e.symm.injective
    apply Multiplicative.toAdd.injective
    simp only [map_pow,toAdd_pow,nsmul_eq_mul]
    simpa [L,Nat.cast_mul,mul_comm] using lifted
  have hn : (k.factorial : ZMod q) ≠ 0 := by
    intro zero
    exact hk.not_ge ((Fact.out : q.Prime).dvd_factorial.mp ((ZMod.natCast_eq_zero_iff _ _).mp zero))
  obtain ⟨σ,hσ⟩ := additive_transversal (fun i => c (a i)) (fun i => c (b i)) binj hn
  exact ⟨σ, fun i j he => hσ (by simpa only [cprod] using congrArg c he)⟩

/-- At safe primes the projection kills only signs. Positive digits up to ten retain distinct images. -/
theorem safe_prime_digits {p q k : ℕ} [Fact p.Prime] [Fact q.Prime]
    (hp : 23 ≤ p) (safe : p = 2*q+1) (hk : k < q) (a : Fin k → ZMod p)
    (ha : ∀ i, IsUnit (a i)) (E : Finset ℕ) (hE : E.card = k) (digits : E ⊆ Finset.Icc 1 10) :
    ∃ f : Fin k → E, Function.Injective f ∧ Function.Injective (fun i => a i * ((f i).val : ZMod p)) := by
  classical
  let b := (Fintype.equivFinOfCardEq (α := E) (by simpa using hE)).symm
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
      have h := congrArg ZMod.val same
      rwa [ZMod.val_natCast_of_lt (by have := bounds i; omega),
        ZMod.val_natCast_of_lt (by have := bounds j; omega)] at h
    · have z : (((b i).val + (b j).val : ℕ) : ZMod p) = 0 := by push_cast; rw [opp,neg_add_cancel]
      have dvd := (ZMod.natCast_eq_zero_iff _ _).mp z
      have bi := bounds i
      have bj := bounds j
      have le := Nat.le_of_dvd (show 0 < (b i).val + (b j).val by omega) dvd
      omega
  have sz : Nat.card (ZMod p)ˣ = q*2 := by rw [Nat.card_eq_fintype_card,ZMod.card_units]; omega
  obtain ⟨σ,hs⟩ := cyclic_projection (G := (ZMod p)ˣ) (q := q) (h := 2) (by decide)
    sz hk (fun i => (ha i).unit) d separate
  refine ⟨b ∘ σ,b.injective.comp σ.injective,?_⟩
  intro i j eq
  apply hs
  apply Units.ext
  simpa [d,Function.comp_def] using eq

end MatchingPeeling
