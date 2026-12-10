import MultiplicativeMatching
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.GroupTheory.SpecificGroups.Cyclic

namespace MatchingPeeling
open Finset

/-- Lift any matching theorem for sequences in the cyclic quotient of order Q. -/
theorem cyclic_projection_of_quotient {G : Type*} [Group G] [IsCyclic G] {Q h k : ℕ}
    [NeZero Q] (hh : 0 < h) (size : Nat.card G = Q*h)
    (matcher : ∀ x y : Fin k → ZMod Q, Function.Injective y →
      ∃ σ : Equiv.Perm (Fin k), Function.Injective (fun i => x i + y (σ i)))
    (a b : Fin k → G) (inj : Function.Injective (fun i => b i ^ h)) :
    ∃ σ : Equiv.Perm (Fin k), Function.Injective (fun i => a i * b (σ i)) := by
  let _ : NeZero (Q*h) := ⟨Nat.mul_ne_zero (NeZero.ne Q) hh.ne'⟩
  let e : Multiplicative (ZMod (Q*h)) ≃* G := size ▸ (zmodCyclicMulEquiv (G := G) inferInstance)
  let L (x : G) := (e.symm x).toAdd
  let π := ZMod.castHom (dvd_mul_right Q h) (ZMod Q)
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
  obtain ⟨σ,hσ⟩ := matcher (fun i => c (a i)) (fun i => c (b i)) binj
  exact ⟨σ, fun i j he => hσ (by simpa only [cprod] using congrArg c he)⟩

/-- The character criterion specializes the permanent to a sum of k! roots of unity. -/
theorem character_matching {Q k : ℕ} [NeZero Q] {K : Type*} [Field K]
    (ζ : K) (hζ : IsPrimitiveRoot ζ Q)
    (hn : ∀ t : Equiv.Perm (Fin k) → ℕ, (∑ σ, ζ ^ t σ) ≠ 0)
    (x y : Fin k → ZMod Q) (hy : Function.Injective y) :
    ∃ σ : Equiv.Perm (Fin k), Function.Injective (fun i => x i + y (σ i)) := by
  classical
  let χ (v : ZMod Q) := ζ ^ v.val
  have inject : Function.Injective χ := by
    intro v w h
    exact ZMod.val_injective Q (hζ.pow_inj v.val_lt w.val_lt h)
  have add (v w : ZMod Q) : χ (v+w) = χ v * χ w := by
    change ζ ^ (v+w).val = ζ ^ v.val * ζ ^ w.val
    rw [ZMod.val_add,← pow_add]
    exact hζ.eq_orderOf ▸ pow_mod_orderOf ζ (v.val+w.val)
  have nonzero : (∑ τ : Equiv.Perm (Fin k), ∏ i, (χ (x i)) ^ (τ i).val) ≠ 0 := by
    unfold χ
    simp_rw [← pow_mul,Finset.prod_pow_eq_pow_sum]
    apply hn
  obtain ⟨σ,hσ⟩ := multiplicative_transversal (χ ∘ x) (χ ∘ y) (inject.comp hy) nonzero
  refine ⟨σ, fun i j eq => hσ ?_⟩
  simpa only [Function.comp_apply,← add] using congrArg χ eq

end MatchingPeeling
