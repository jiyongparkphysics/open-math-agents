import A183244.Completion

namespace OMA.Displacement.AllRows

open Equiv Function
variable {s : ℕ} {f g : Fin s ↪ Outer s} {p : Equiv.Perm (Blocks s)}

private theorem inverse_mid (hg : ∀ i, p (.inr (g i)) = .inl i) (i : Fin s) :
    p.symm (.inl i) = .inr (g i) := by
  apply p.injective
  rw [p.apply_symm_apply, hg]

private theorem inverse_arm (hf : ∀ i, p (.inl i) = .inr (f i)) (i : Fin s) :
    p.symm (.inr (f i)) = .inl i := by
  apply p.injective
  rw [p.apply_symm_apply, hf]

private theorem residual_exists (hp : blocksLegal p) (hf : ∀ i, p (.inl i) = .inr (f i))
    (hg : ∀ i, p (.inr (g i)) = .inl i) (b c : Bool) (hbc : b ≠ c)
    (j : EmptySlot g b) :
    ∃ t : EmptySlot f c, p (.inr (outerSide b j.val)) = .inr (outerSide c t.val) := by
  cases heq : p (.inr (outerSide b j.val)) with
  | inl i =>
    have he := p.injective (heq.trans (hg i).symm)
    exact False.elim (j.property ⟨i,(Sum.inr.inj he).symm⟩)
  | inr o =>
    have hn : o ∉ Set.range f := by
      rintro ⟨i,hi⟩
      have he : p (.inl i) = p (.inr (outerSide b j.val)) := by rw [hf, heq, hi]
      cases p.injective he
    have he := hp (.inr (outerSide b j.val))
    rw [heq] at he
    obtain ⟨t,ht⟩ : ∃ t : Fin s, o = outerSide c t := by
      cases b <;> cases c <;> cases o <;> simp_all [blockEdge,outerSide]
    exact ⟨⟨t,ht ▸ hn⟩, congrArg Sum.inr ht⟩

private noncomputable def step (hp : blocksLegal p) (hf : ∀ i, p (.inl i) = .inr (f i))
    (hg : ∀ i, p (.inr (g i)) = .inl i) (b c : Bool) (hbc : b ≠ c)
    (j : EmptySlot g b) : EmptySlot f c :=
  (residual_exists hp hf hg b c hbc j).choose

private theorem step_spec (hp : blocksLegal p) (hf : ∀ i, p (.inl i) = .inr (f i))
    (hg : ∀ i, p (.inr (g i)) = .inl i) (b c : Bool) (hbc : b ≠ c)
    (j : EmptySlot g b) :
    p (.inr (outerSide b j.val)) = .inr (outerSide c (step hp hf hg b c hbc j).val) :=
  (residual_exists hp hf hg b c hbc j).choose_spec

private theorem side_inj (b : Bool) : Function.Injective (@outerSide s b) := by
  cases b <;> intro a t h <;> simpa [outerSide] using h

noncomputable def recover (hp : blocksLegal p) (hf : ∀ i, p (.inl i) = .inr (f i))
    (hg : ∀ i, p (.inr (g i)) = .inl i) (b c : Bool) (hbc : b ≠ c) :
    EmptySlot g b ≃ EmptySlot f c where
  toFun := step hp hf hg b c hbc
  invFun := step (legal_inverse hp) (inverse_mid hg) (inverse_arm hf) c b (Ne.symm hbc)
  left_inv j := by
    apply Subtype.ext
    apply side_inj b
    apply Sum.inr.inj (α := Fin s)
    rw [← step_spec, ← step_spec, p.symm_apply_apply]
  right_inv t := by
    apply Subtype.ext
    apply side_inj c
    apply Sum.inr.inj (α := Fin s)
    rw [← step_spec, ← step_spec, p.apply_symm_apply]

private theorem recover_spec (hp : blocksLegal p) (hf : ∀ i, p (.inl i) = .inr (f i))
    (hg : ∀ i, p (.inr (g i)) = .inl i) (b c : Bool) (hbc : b ≠ c)
    (j : EmptySlot g b) :
    p (.inr (outerSide b j.val)) = .inr (outerSide c (recover hp hf hg b c hbc j).val) :=
  step_spec hp hf hg b c hbc j

theorem recover_build (hp : blocksLegal p) (hf : ∀ i, p (.inl i) = .inr (f i))
    (hg : ∀ i, p (.inr (g i)) = .inl i) :
    ∃ q : RemMaps f g, build f g q = p := by
  let q : RemMaps f g := ⟨recover hp hf hg true false (by decide),
    recover hp hf hg false true (by decide)⟩
  refine ⟨q, Equiv.ext (fun x => ?_)⟩
  obtain ⟨(i|i|j|j),rfl⟩ := ((Equiv.refl (Fin s)).sumCongr (slotEquiv g)).surjective x
  · exact (build_mid q i).trans (hf i).symm
  · exact (build_arm q i).trans (hg i).symm
  · exact (build_left q j).trans (recover_spec hp hf hg true false (by decide) j).symm
  · exact (build_right q j).trans (recover_spec hp hf hg false true (by decide) j).symm

end OMA.Displacement.AllRows
