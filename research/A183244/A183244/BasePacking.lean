import A183244.Recovery
import Mathlib.Data.Fintype.Sigma

namespace OMA.Displacement.AllRows
open Equiv Function Finset

abbrev Packed (s k l : ℕ) := (f : Arm s k) × (g : Arm s l) × RemMaps f.val g.val

abbrev Class (s k l : ℕ) := {p : Equiv.Perm (Blocks s) //
  blocksLegal p ∧ crossCount p true = k ∧ crossCount p false = l}

noncomputable def assemble {s k l : ℕ} (h : k+l=s) (d : Packed s k l) : Class s k l := by
  obtain ⟨f,g,q⟩ := d
  refine ⟨build f.val g.val q, build_legal f g q, ?_, ?_⟩
  · rw [build_cross]
    have hg := g.property.2
    have hc := (card_slots g.val).1
    omega
  · rw [build_cross, (card_slots g.val).2, g.property.2]

private theorem assemble_injective {s k l : ℕ} (h : k+l=s) : Injective (assemble h) := by
  rintro ⟨⟨f,hf⟩,⟨g,hg⟩,q⟩ ⟨⟨f',hf'⟩,⟨g',hg'⟩,q'⟩ hd
  have e : build f g q = build f' g' q' := congrArg Subtype.val hd
  have ef : f = f' := by
    ext i
    exact Sum.inr.inj (((build_mid q i).symm.trans
      (Equiv.congr_fun e (.inl i))).trans (build_mid q' i))
  subst f'
  have eg : g = g' := by
    ext i
    apply Sum.inr.inj (α := Fin s)
    apply (build f g' q').injective
    exact ((Equiv.congr_fun e _).symm.trans (build_arm q i)).trans (build_arm q' i).symm
  subst g'
  have eq : q = q' := by
    apply Prod.ext
    · apply Equiv.ext
      intro j
      apply Subtype.ext
      exact Sum.inr.inj (Sum.inr.inj (((build_left q j).symm.trans
        (Equiv.congr_fun e _)).trans (build_left q' j)))
    · apply Equiv.ext
      intro j
      apply Subtype.ext
      exact Sum.inl.inj (Sum.inr.inj (((build_right q j).symm.trans
        (Equiv.congr_fun e _)).trans (build_right q' j)))
  subst q'
  rfl

private theorem assemble_surjective {s k l : ℕ} (h : k+l=s) : Surjective (assemble h) := by
  rintro ⟨p, hp, hk, hl⟩
  let f := extract p hp
  let g := extract p.symm (legal_inverse hp)
  have hf (i : Fin s) : p (.inl i) = .inr (f i) := (extract_spec hp i).symm
  have hg (i : Fin s) : p (.inr (g i)) = .inl i := by
    change p (.inr (extract p.symm (legal_inverse hp) i)) = .inl i
    rw [extract_spec, p.apply_symm_apply]
  obtain ⟨q,he⟩ := recover_build hp hf hg
  rw [← he, build_cross] at hk hl
  have fk : leftCount f = k :=
    (card_slots f).2.symm.trans ((Nat.card_congr q.1).symm.trans hk)
  have gl : leftCount g = l := (card_slots g).2.symm.trans hl
  let fa : Arm s k := ⟨f,extract_allowed hp,fk⟩
  let ga : Arm s l := ⟨g,extract_allowed (legal_inverse hp),gl⟩
  exact ⟨⟨fa,ga,q⟩,Subtype.ext he⟩

noncomputable def packedEquiv (s k l : ℕ) (h : k+l=s) : Packed s k l ≃ Class s k l :=
  Equiv.ofBijective (assemble h) ⟨assemble_injective h, assemble_surjective h⟩

private theorem card_bijections {A B : Type*} [Finite A] [Finite B] (u : Nat.card A = Nat.card B) :
    Nat.card (A ≃ B) = (Nat.card A).factorial := by
  classical
  let _ := Fintype.ofFinite A
  let _ := Fintype.ofFinite B
  simp only [Nat.card_eq_fintype_card] at u ⊢
  exact Fintype.card_equiv (Fintype.card_eq.mp u).some

theorem pack_card (s k l : ℕ) (h : k+l=s) : Nat.card (Class s k l) =
    k.factorial * l.factorial * W s k * W s l := by
  classical
  have weights (f : Arm s k) (g : Arm s l) :
      Nat.card (RemMaps f.val g.val) = k.factorial * l.factorial := by
    obtain ⟨fL,fR⟩ := card_slots f.val
    obtain ⟨gL,gR⟩ := card_slots g.val
    rw [f.property.2] at fL fR
    rw [g.property.2] at gL gR
    have fL' : Nat.card (EmptySlot f.val true) = l := by omega
    have gL' : Nat.card (EmptySlot g.val true) = k := by omega
    rw [Nat.card_prod, card_bijections (gL'.trans fR.symm),
        card_bijections (gR.trans fL'.symm), gL', gR]
  rw [← Nat.card_congr (packedEquiv s k l h)]
  change Nat.card ((f : Arm s k) × (g : Arm s l) × RemMaps f.val g.val) = _
  simp only [Nat.card_sigma, weights, sum_const, card_univ, nsmul_eq_mul, ← Nat.card_eq_fintype_card]
  unfold W
  simp only [Nat.cast_id]
  ac_rfl

end OMA.Displacement.AllRows
