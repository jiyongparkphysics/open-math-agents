import A183244.RowFormula
import Mathlib.Data.Fintype.Lattice
import Mathlib.Combinatorics.Enumerative.InclusionExclusion
import Mathlib.Data.Fintype.BigOperators

namespace OMA.Displacement.AllRows
open Finset

private abbrev BoardChoice {N : ℕ} (r : Fin N → Fin N → Bool) :=
  (i : Fin N) → {j : Fin N // r i j = true}

private def missed {N : ℕ} (r : Fin N → Fin N → Bool) (j : Fin N) :
    Finset (BoardChoice r) := univ.filter fun f => ∀ i, (f i).val ≠ j

private theorem all_used {N : ℕ} (r : Fin N → Fin N → Bool) (f : BoardChoice r) :
    f ∈ (univ : Finset (Fin N)).inf (fun j => (missed r j)ᶜ) ↔ Function.Surjective (fun i => (f i).val) := by
  classical
  rw [Finset.mem_inf]
  simp [missed,Function.Surjective]

private noncomputable def hitPerm {N : ℕ} (r : Fin N → Fin N → Bool) :
    ↥((univ : Finset (Fin N)).inf fun j => (missed r j)ᶜ) ≃
      ↥((univ : Finset (Equiv.Perm (Fin N))).filter fun p => ∀ i, r i (p i) = true) where
  toFun f := ⟨Equiv.ofBijective (fun i => (f.val i).val)
    (((all_used r f.val).mp f.property).bijective_of_finite),
    mem_filter.mpr ⟨mem_univ _, fun i => (f.val i).property⟩⟩
  invFun p := ⟨fun i => ⟨p.val i,(mem_filter.mp p.property).2 i⟩,
    (all_used r _).mpr p.val.surjective⟩
  left_inv _ := rfl
  right_inv _ := Subtype.ext (Equiv.ext fun _ => rfl)

private theorem avoids {N : ℕ} (r : Fin N → Fin N → Bool) (S : Finset (Fin N)) (f : BoardChoice r) :
    f ∈ S.inf (missed r) ↔ ∀ i, (f i).val ∉ S := by
  classical
  simp only [mem_inf, missed,mem_filter,mem_univ,true_and]
  constructor
  · intro h i hi
    exact h _ hi i rfl
  · intro h j hj i hij
    exact h i (hij ▸ hj)

private def independentRows {N : ℕ} (r : Fin N → Fin N → Bool) (S : Finset (Fin N)) :
    ↥(S.inf (missed r)) ≃ ((i : Fin N) → ↥(univ.filter fun j => j ∉ S ∧ r i j = true)) where
  toFun f i := ⟨(f.val i).val, mem_filter.mpr ⟨mem_univ _, (avoids r S _).mp f.property i,(f.val i).property⟩⟩
  invFun f := ⟨fun i => ⟨(f i).val,(mem_filter.mp (f i).property).2.2⟩,
    (avoids r S _).mpr (fun i => (mem_filter.mp (f i).property).2.1)⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Ryser's inclusion-exclusion formula for an arbitrary Boolean board. -/
theorem board_ryser (N : ℕ) (r : Fin N → Fin N → Bool) :
    (OMA.PermBase.count N r : ℤ) =
      ∑ S : Finset (Fin N), (-1 : ℤ)^S.card *
        ∏ i, ((univ.filter fun j => j ∉ S ∧ r i j = true).card : ℤ) := by
  classical
  have h1 : ((univ : Finset (Fin N)).inf fun j => (missed r j)ᶜ).card = OMA.PermBase.count N r := by
    simpa only [OMA.PermBase.count, Fintype.card_coe] using Fintype.card_congr (hitPerm r)
  rw [← h1, inclusion_exclusion_card_inf_compl, powerset_univ]
  apply sum_congr rfl
  intro S _
  congr 1
  have h2 := Fintype.card_congr (independentRows r S)
  simp only [Fintype.card_coe,Fintype.card_pi] at h2
  rw [h2,Nat.cast_prod]

/-- One finite sum for every entry, including the entire finite prefix of each row. -/
theorem entry_ryser (s n : ℕ) :
    (entry (s+1) n : ℤ) = ∑ S : Finset (Fin (2*n+s)), (-1 : ℤ)^S.card *
      ∏ i : Fin (2*n+s), ((univ.filter fun j : Fin (2*n+s) => j ∉ S ∧ (n:ℤ) ≤ |(j.val : ℤ) - i.val|).card : ℤ) := by
  rw [entry_eq_expand, ← OMA.PermBase.count_expand,board_ryser]
  simp only [OMA.PermBase.gap,decide_eq_true_eq]

end OMA.Displacement.AllRows
