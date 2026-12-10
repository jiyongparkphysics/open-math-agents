import MultiplicativeMatching
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.FieldTheory.Finite.Basic

namespace DigitPermanent

open Finset Equiv

/-- The integer permanent of the digit powers, indexed by their assigned positions. -/
def value {n : ℕ} (d : Fin n → ℕ) (h : ℕ) : ℕ :=
  ∑ σ : Equiv.Perm (Fin n), ∏ i, d (σ i) ^ (h * i.val)

def tail {n : ℕ} (d : Fin (n+1) → ℕ) (r : Fin (n+1)) (j : Fin n) : ℕ :=
  d (Equiv.swap 0 r j.succ)

/-- Splitting permutations at position zero gives the deletion recurrence. -/
theorem value_succ {n : ℕ} (d : Fin (n+1) → ℕ) (h : ℕ) :
    value d h = ∑ r, (∏ j, tail d r j ^ h) * value (tail d r) h := by
  classical
  let W (σ : Equiv.Perm (Fin (n+1))) := ∏ i, d (σ i) ^ (h*i.val)
  have split (r : Fin (n+1)) (e : Equiv.Perm (Fin n)) :
      W (Equiv.Perm.decomposeFin.symm (r,e)) =
        (∏ j, tail d r j ^ h) * ∏ i, tail d r (e i) ^ (h*i.val) := by
    unfold W
    rw [Fin.prod_univ_succ]
    simp only [Fin.val_zero,Nat.mul_zero,pow_zero,one_mul,Equiv.Perm.decomposeFin_symm_apply_succ,
      Fin.val_succ,Nat.mul_succ,pow_add,Finset.prod_mul_distrib]
    change (∏ i, tail d r (e i)^(h*i.val)) * (∏ i, tail d r (e i)^h) = _
    rw [show (∏ i, tail d r (e i)^h) = ∏ i, tail d r i^h from
      Equiv.prod_comp e (fun i => tail d r i ^ h)]
    exact Nat.mul_comm _ _
  change ∑ σ, W σ = _
  rw [← Equiv.Perm.decomposeFin.symm.sum_comp W,Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro r _
  simp_rw [split]
  rw [← Finset.mul_sum]
  rfl

theorem value_zero (d : Fin 0 → ℕ) (h : ℕ) : value d h = 1 := by simp [value]

/-- A twisted integer permanent tests every injective list of unit coefficients. -/
theorem matching {p k h : ℕ} [hp : Fact p.Prime] (d : Fin k → ℕ)
    (a : Fin k → (ZMod p)ˣ) (ha : Function.Injective a)
    (cop : (p-1).Coprime h) (nonzero : ¬ p ∣ value d h) :
    ∃ σ : Equiv.Perm (Fin k), Function.Injective (fun i => (a i : ZMod p) * (d (σ i) : ZMod p)) := by
  classical
  have card : (Nat.card (ZMod p)ˣ).Coprime h := by rwa [Nat.card_eq_fintype_card,ZMod.card_units]
  let b (i : Fin k) : ZMod p := (a i : ZMod p)^h
  have hb : Function.Injective b := by
    intro i j eq
    apply ha
    apply card.pow_left_bijective.injective
    apply Units.ext
    simpa only [Units.val_pow_eq_pow_val] using eq
  let g (σ : Equiv.Perm (Fin k)) := ∏ i, d (σ i) ^ (h*i.val)
  have flip (σ : Equiv.Perm (Fin k)) : (∏ i, d i ^ (h*(σ i).val)) = g σ.symm := by
    simpa only [g,Equiv.symm_apply_apply] using
      (Equiv.prod_comp σ (fun i => d (σ.symm i) ^ (h*i.val)))
  have eq : (∑ σ : Equiv.Perm (Fin k), ∏ i, d i ^ (h*(σ i).val)) = value d h := by
    simp_rw [flip]
    exact Equiv.sum_comp (Equiv.inv (Equiv.Perm (Fin k))) g
  have nz : (∑ σ : Equiv.Perm (Fin k), ∏ i, ((d i : ZMod p)^h) ^ (σ i).val) ≠ 0 := by
    rw [← ZMod.natCast_eq_zero_iff] at nonzero
    rw [← eq] at nonzero
    simpa only [Nat.cast_sum,Nat.cast_prod,Nat.cast_pow,pow_mul] using nonzero
  obtain ⟨σ,hs⟩ := MatchingPeeling.multiplicative_transversal (fun i => (d i : ZMod p)^h) b hb nz
  refine ⟨σ.symm,fun {i j} eq => σ.symm.injective ?_⟩
  apply hs
  simpa only [b,Equiv.apply_symm_apply,← mul_pow,mul_comm] using congrArg (fun z : ZMod p => z^h) eq

end DigitPermanent
