import Mathlib.Data.Fin.Tuple.Embedding
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Perm
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

namespace OMA.Displacement

open Finset
variable {α : Type*} [Fintype α] [DecidableEq α]

abbrev Match (m : ℕ) (s : ℕ → Finset α) :=
  {f : Fin m ↪ α // ∀ i, f i ∈ s i.val}

private def removeLast {m : ℕ} {s : ℕ → Finset α} (p : Match (m+1) s) : Match m s :=
  ⟨Fin.Embedding.init p.val, fun i => p.property i.castSucc⟩

private def options {m : ℕ} {s : ℕ → Finset α} (p : Match m s) : Finset α :=
  s m \ univ.image (fun i => p.val i)

omit [Fintype α] in
private theorem mem_options {m : ℕ} {s : ℕ → Finset α} (p : Match m s) (a : α) :
    a ∈ options p ↔ a ∈ s m ∧ a ∉ Set.range p.val := by
  simp [options, Set.mem_range]

private def extend {m : ℕ} {s : ℕ → Finset α} (p : Match m s) (a : ↥(options p)) :
    Match (m+1) s := by
  have ha := (mem_options p a.val).mp a.property
  refine ⟨Fin.Embedding.snoc p.val ha.2, ?_⟩
  intro i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simpa only [Fin.Embedding.snoc_last, Fin.val_last] using ha.1
  · simpa only [Fin.Embedding.snoc_castSucc, Fin.val_castSucc] using p.property j

omit [Fintype α] in
private theorem last_mem {m : ℕ} {s : ℕ → Finset α} (p : Match (m+1) s) :
    p.val (Fin.last m) ∈ options (removeLast p) := by
  refine (mem_options _ _).mpr ⟨p.property _, ?_⟩
  rintro ⟨i, hi⟩
  change p.val i.castSucc = p.val (Fin.last m) at hi
  exact Fin.castSucc_ne_last i (p.val.injective hi)

private def eraseEquiv (m : ℕ) (s : ℕ → Finset α) :
    Match (m+1) s ≃ (Σ p : Match m s, ↥(options p)) where
  toFun p := ⟨removeLast p, ⟨p.val (Fin.last m), last_mem p⟩⟩
  invFun p := extend p.1 p.2
  left_inv p := by
    apply Subtype.ext
    apply Function.Embedding.ext
    intro i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp [extend, Fin.Embedding.snoc_last]
    · simpa only [extend, Fin.Embedding.snoc_castSucc] using (show (removeLast p).val j = p.val j.castSucc from rfl)
  right_inv := by
    rintro ⟨p, a⟩
    have h : removeLast (extend p a) = p := by
      apply Subtype.ext
      exact Fin.Embedding.init_snoc p.val ((mem_options p _).mp a.property).2
    apply Sigma.ext h
    apply (Subtype.heq_iff_coe_eq (fun x => by change x ∈ options (removeLast (extend p a)) ↔ _; rw [h])).mpr
    change (extend p a).val (Fin.last m) = a.val
    simp [extend, Fin.Embedding.snoc_last]

theorem ferrers_product (m : ℕ) (s : ℕ → Finset α)
    (hs : ∀ i j, i ≤ j → j < m → s i ⊆ s j) :
    Nat.card (Match m s) = ∏ i ∈ range m, ((s i).card - i) := by
  classical
  induction m with
  | zero =>
    let z : Match 0 s := ⟨⟨Fin.elim0, fun i => i.elim0⟩, fun i => i.elim0⟩
    have hu : Subsingleton (Match 0 s) := ⟨fun a b =>
      Subtype.ext (Function.Embedding.ext fun i => i.elim0)⟩
    have hn : Nonempty (Match 0 s) := ⟨z⟩
    simp only [range_zero, prod_empty]
    exact Nat.card_eq_one_iff_unique.mpr ⟨hu, hn⟩
  | succ m ih =>
    let : Fintype (Match m s) := Fintype.ofFinite _
    have ho (p : Match m s) : (options p).card = (s m).card - m := by
      have hh : univ.image (fun i => p.val i) ⊆ s m := by
        intro a ha
        obtain ⟨i, _, rfl⟩ := mem_image.mp ha
        exact hs i m i.isLt.le (by omega) (p.property i)
      rw [options, card_sdiff_of_subset hh, card_image_of_injective _ p.val.injective]
      simp
    rw [Nat.card_congr (eraseEquiv m s), Nat.card_sigma, prod_range_succ]
    simp only [Nat.card_eq_fintype_card, Fintype.card_coe, ho, sum_const, card_univ, nsmul_eq_mul]
    exact congrArg (fun k : ℕ => k * ((s m).card - m)) ((Nat.card_eq_fintype_card (α := Match m s)).symm.trans (ih (fun i j hij hj => hs i j hij (by omega))))

end OMA.Displacement
