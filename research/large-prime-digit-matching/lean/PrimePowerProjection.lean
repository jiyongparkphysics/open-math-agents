import CharacterProjection
import PrimePowerSum
import Mathlib.FieldTheory.Finite.Basic

namespace MatchingPeeling

/-- Dasgupta–Károlyi–Serra–Szegedy's cyclic prime-power matching theorem.
Only the second of the two lists must have distinct elements. -/
theorem prime_power_transversal {q e k : ℕ} (hq : q.Prime) (hk : k < q)
    (a b : Fin k → ZMod (q^e)) (hb : Function.Injective b) :
    ∃ σ : Equiv.Perm (Fin k), Function.Injective (fun i => a i + b (σ i)) := by
  classical
  let _ : NeZero (q^e) := ⟨pow_ne_zero _ hq.ne_zero⟩
  have hz := Complex.isPrimitiveRoot_exp (q^e) (NeZero.ne _)
  apply character_matching _ hz _ a b hb
  intro t
  apply MatchingCharacter.sum_pow_ne_zero Finset.univ t hq _ hz
  simpa only [Finset.card_univ,Fintype.card_perm,Fintype.card_fin] using
    (fun h => hk.not_ge (hq.dvd_factorial.mp h) : ¬ q ∣ k.factorial)

theorem prime_power_projection {G : Type*} [Group G] [IsCyclic G] {q e h k : ℕ}
    (hq : q.Prime) (hk : k < q) (hh : 0 < h) (size : Nat.card G = q^e*h)
    (a b : Fin k → G) (inj : Function.Injective (fun i => b i ^ h)) :
    ∃ σ : Equiv.Perm (Fin k), Function.Injective (fun i => a i * b (σ i)) := by
  let _ : NeZero (q^e) := ⟨pow_ne_zero _ hq.ne_zero⟩
  exact cyclic_projection_of_quotient hh size (prime_power_transversal hq hk) a b inj

/-- Directly usable on any remaining row and digit sets in the decimal reduction.
The finite test for the digit residues uses ordinary natural-number powers modulo p. -/
theorem prime_power_digit_matching {p q e h : ℕ} [Fact p.Prime] {R : Type*}
    (hq : q.Prime) (hh : 0 < h) (size : p-1 = q^e*h)
    (I : Finset R) (J : Finset ℕ) (count : I.card = J.card) (small : J.card < q)
    (a : R → ZMod p) (ha : ∀ i ∈ I, IsUnit (a i))
    (units : ∀ d ∈ J, ¬ p ∣ d)
    (separate : Set.InjOn (fun d : ℕ => d^h % p) (J : Set ℕ)) :
    ∃ f : I → J, Function.Injective f ∧ Function.Injective
      (fun i => a i.val * ((f i).val : ZMod p)) := by
  classical
  let rows := Fintype.equivFinOfCardEq (α := I) (by simpa using count : Fintype.card I = J.card)
  let digits := (Fintype.equivFinOfCardEq (α := J) (by simp : Fintype.card J = J.card)).symm
  let au (i : Fin J.card) := (ha (rows.symm i).val (rows.symm i).property).unit
  let bu (i : Fin J.card) : (ZMod p)ˣ := Units.mk0 ((digits i).val : ZMod p) (by
    intro hz
    exact units _ (digits i).property ((ZMod.natCast_eq_zero_iff _ _).mp hz))
  have distinct : Function.Injective (fun i => bu i ^ h) := by
    intro i j heq
    have he := congrArg (fun u : (ZMod p)ˣ => (u : ZMod p)) heq
    change ((digits i).val : ZMod p)^h = ((digits j).val : ZMod p)^h at he
    rw [← Nat.cast_pow,← Nat.cast_pow] at he
    apply digits.injective
    exact Subtype.ext (separate (digits i).property (digits j).property
      ((ZMod.natCast_eq_natCast_iff _ _ _).mp he))
  have order : Nat.card (ZMod p)ˣ = q^e*h := by rw [Nat.card_eq_fintype_card,ZMod.card_units,size]
  obtain ⟨σ,hσ⟩ := prime_power_projection hq small hh order au bu distinct
  refine ⟨digits ∘ σ ∘ rows,digits.injective.comp (σ.injective.comp rows.injective),?_⟩
  intro i j he
  apply rows.injective
  apply hσ
  apply Units.ext
  simpa [au,bu,Function.comp_def] using he

end MatchingPeeling
