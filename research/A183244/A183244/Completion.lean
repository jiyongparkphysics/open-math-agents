import A183244.Residual

namespace OMA.Displacement.AllRows
open Equiv Function

variable {s : ℕ}

abbrev RemMaps (f g : Fin s ↪ Outer s) :=
  (EmptySlot g true ≃ EmptySlot f false) × (EmptySlot g false ≃ EmptySlot f true)

private def toggle {f g : Fin s ↪ Outer s} (q : RemMaps f g) :
    Fin s ⊕ ArmSlots g ≃ Fin s ⊕ ArmSlots f where
  toFun
    | .inl i => .inr (.inl i)
    | .inr (.inl i) => .inl i
    | .inr (.inr (.inl j)) => .inr (.inr (.inr (q.1 j)))
    | .inr (.inr (.inr j)) => .inr (.inr (.inl (q.2 j)))
  invFun
    | .inl i => .inr (.inl i)
    | .inr (.inl i) => .inl i
    | .inr (.inr (.inl j)) => .inr (.inr (.inr (q.2.symm j)))
    | .inr (.inr (.inr j)) => .inr (.inr (.inl (q.1.symm j)))
  left_inv := by rintro (i|i|j|j) <;> simp
  right_inv := by rintro (i|i|j|j) <;> simp

noncomputable def build (f g : Fin s ↪ Outer s) (q : RemMaps f g) : Equiv.Perm (Blocks s) :=
  let part := fun h : Fin s ↪ Outer s => (Equiv.refl (Fin s)).sumCongr (slotEquiv h)
  (part g).symm.trans ((toggle q).trans (part f))

private theorem build_part {f g : Fin s ↪ Outer s} (q : RemMaps f g) (v : Fin s ⊕ ArmSlots g) :
    build f g q (((Equiv.refl (Fin s)).sumCongr (slotEquiv g)) v) =
    ((Equiv.refl (Fin s)).sumCongr (slotEquiv f)) (toggle q v) := by
  simp [build]

@[simp] theorem build_mid {f g : Fin s ↪ Outer s} (q : RemMaps f g) (i : Fin s) :
    build f g q (.inl i) = .inr (f i) := build_part q (.inl i)

@[simp] theorem build_arm {f g : Fin s ↪ Outer s} (q : RemMaps f g) (i : Fin s) :
    build f g q (.inr (g i)) = .inl i := build_part q (.inr (.inl i))

theorem build_left {f g : Fin s ↪ Outer s} (q : RemMaps f g) (j : EmptySlot g true) :
    build f g q (.inr (.inl j.val)) = .inr (.inr (q.1 j).val) :=
  build_part q (.inr (.inr (.inl j)))

theorem build_right {f g : Fin s ↪ Outer s} (q : RemMaps f g) (j : EmptySlot g false) :
    build f g q (.inr (.inr j.val)) = .inr (.inl (q.2 j).val) :=
  build_part q (.inr (.inr (.inr j)))

theorem build_legal {k l : ℕ} (f : Arm s k) (g : Arm s l) (q : RemMaps f.val g.val) :
    blocksLegal (build f.val g.val q) := by
  intro x
  obtain ⟨(i|i|j|j),rfl⟩ :=
    ((Equiv.refl (Fin s)).sumCongr (slotEquiv g.val)).surjective x
  · change blockEdge (.inl i) (build _ _ _ (.inl i))
    rw [build_mid]; exact f.property.1 i
  · change blockEdge (.inr (g.val i)) (build _ _ _ (.inr (g.val i)))
    rw [build_arm]; exact g.property.1 i
  · change blockEdge (.inr (.inl j.val)) (build _ _ _ (.inr (.inl j.val)))
    rw [build_left q j]; simp [blockEdge]
  · change blockEdge (.inr (.inr j.val)) (build _ _ _ (.inr (.inr j.val)))
    rw [build_right q j]; simp [blockEdge]

theorem build_cross {f g : Fin s ↪ Outer s} (q : RemMaps f g) (b : Bool) :
    crossCount (build f g q) b = Nat.card (EmptySlot g b) := by
  classical
  have test (j : Fin s) :
      onSide (!b) (build f g q (.inr (outerSide b j))) ↔ outerSide b j ∉ Set.range g := by
    by_cases h : outerSide b j ∈ Set.range g
    · obtain ⟨i,hi⟩ := h
      rw [← hi, build_arm]
      simp [onSide, Set.mem_range]
    · let z : EmptySlot g b := ⟨j,h⟩
      cases b
      · change onSide true (build f g q (.inr (.inr z.val))) ↔ _
        rw [build_right q z]
        simp [onSide,h]
      · change onSide false (build f g q (.inr (.inl z.val))) ↔ _
        rw [build_left q z]
        simp [onSide,h]
  simp [crossCount, test, Nat.card_eq_fintype_card, Fintype.card_subtype]

theorem legal_inverse {p : Equiv.Perm (Blocks s)} (h : blocksLegal p) : blocksLegal p.symm := by
  intro y
  have aux := h (p.symm y)
  rw [p.apply_symm_apply] at aux
  generalize p.symm y = x at *
  rcases x with i|i <;> rcases y with j|j <;> simp_all [blockEdge,ne_comm]

noncomputable def extract (p : Equiv.Perm (Blocks s)) (h : blocksLegal p) : Fin s ↪ Outer s := by
  have hr (i : Fin s) : (p (.inl i)).isRight := by
    have hx := h (.inl i)
    cases hpi : p (.inl i) with
    | inr j => rfl
    | inl j => rw [hpi] at hx; exact False.elim hx
  refine ⟨fun i => (p (.inl i)).getRight (hr i), ?_⟩
  intro i j hij
  have he := congrArg (Sum.inr (α := Fin s)) hij
  simp only [Sum.inr_getRight] at he
  exact Sum.inl.inj (p.injective he)

theorem extract_spec {p : Equiv.Perm (Blocks s)} (h : blocksLegal p) (i : Fin s) :
    .inr (extract p h i) = p (.inl i) := Sum.inr_getRight _ _

theorem extract_allowed {p : Equiv.Perm (Blocks s)} (h : blocksLegal p) (i : Fin s) :
    Allowed i (extract p h i) := by
  have hh := h (.inl i)
  rw [← extract_spec h i] at hh
  exact hh

end OMA.Displacement.AllRows
