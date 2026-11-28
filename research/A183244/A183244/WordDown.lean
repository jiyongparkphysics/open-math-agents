import A183244.Board.Ferrers
import Mathlib.Data.Fintype.Sort
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic

namespace OMA.Displacement.AllRows

open Finset

abbrev Down {α : Type*} [LE α] (p : α → Prop) :=
  {f : {x // p x} ↪ α // ∀ i, f i ≤ i.val}

private theorem previousCount {α : Type*} [Fintype α] [LinearOrder α]
    (p : α → Prop) [DecidablePred p] {m : ℕ} (e : Fin m ≃o Subtype p) (i : Fin m) :
    ((univ.filter (fun x : α => x < (e i).val)).filter p).card = i.val := by
  classical
  rw [← card_range i.val]
  apply card_bij (fun x hx => ((e.symm ⟨x,(mem_filter.mp hx).2⟩).val))
  · intro x hx
    rw [mem_range]
    have hlt := (mem_filter.mp (mem_filter.mp hx).1).2
    have hh : e.symm ⟨x,(mem_filter.mp hx).2⟩ < e.symm (e i) := e.symm.strictMono hlt
    rw [e.symm_apply_apply] at hh
    exact hh
  · intro x hx y hy hxy
    exact congrArg Subtype.val (e.symm.injective (Fin.ext hxy))
  · intro j hj
    let t : Fin m := ⟨j, lt_trans (mem_range.mp hj) i.isLt⟩
    have hti : t < i := mem_range.mp hj
    refine ⟨(e t).val, mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,e.strictMono hti⟩,(e t).property⟩, ?_⟩
    change ((e.symm (e t)).val) = j
    simp [t]

theorem down_count {α : Type*} [Fintype α] [LinearOrder α] (p : α → Prop) [DecidablePred p] :
    Nat.card (Down p) = ∏ x : Subtype p,
      (1 + (univ.filter (fun y : α => y < x.val ∧ ¬ p y)).card) := by
  classical
  let m := Fintype.card (Subtype p)
  let e : Fin m ≃o Subtype p := monoEquivOfFin _ rfl
  let slots (r : ℕ) : Finset α := if h : r<m then univ.filter (fun j => j ≤ (e ⟨r,h⟩).val) else ∅
  have hs (r : Fin m) : slots r.val = univ.filter (fun j : α => j ≤ (e r).val) := dif_pos r.isLt
  let iso : Down p ≃ Match m slots := {
    toFun f := ⟨e.toEquiv.toEmbedding.trans f.val, fun i => by
      rw [hs i]; exact mem_filter.mpr ⟨mem_univ _,f.property (e i)⟩⟩
    invFun g := ⟨e.symm.toEquiv.toEmbedding.trans g.val, fun x => by
      have h := g.property (e.symm x)
      rw [hs (e.symm x)] at h
      simpa using (mem_filter.mp h).2⟩
    left_inv f := by ext x; simp
    right_inv g := by ext i; simp }
  have nest (r t : ℕ) (hrt : r≤t) (ht : t<m) : slots r ⊆ slots t := by
    have hr := lt_of_le_of_lt hrt ht
    rw [hs ⟨r,hr⟩,hs ⟨t,ht⟩]
    intro j hj
    exact mem_filter.mpr ⟨mem_univ _,le_trans (mem_filter.mp hj).2
      (show (e ⟨r,hr⟩).val ≤ (e ⟨t,ht⟩).val from e.monotone (show (⟨r,hr⟩ : Fin m) ≤ ⟨t,ht⟩ from hrt))⟩
  calc
    _ = Nat.card (Match m slots) := Nat.card_congr iso
    _ = ∏ r ∈ range m, ((slots r).card-r) := ferrers_product m slots nest
    _ = ∏ i : Fin m, ((slots i.val).card-i.val) := (Fin.prod_univ_eq_prod_range (fun i => (slots i).card - i) m).symm
    _ = ∏ i : Fin m, (1+(univ.filter (fun y : α => y < (e i).val ∧ ¬p y)).card) := by
      apply prod_congr rfl
      intro i _
      let A := univ.filter (fun y : α => y < (e i).val)
      have h0 : (e i).val ∉ A := by simp [A]
      have hc : slots i.val = insert (e i).val A := by
        rw [hs]
        ext y
        simp [A,le_iff_lt_or_eq,or_comm]
      have h1 := previousCount p e i
      have h2 := card_filter_add_card_filter_not (s := A) p
      have h3 : A.filter (fun y => ¬ p y) = univ.filter (fun y : α => y < (e i).val ∧ ¬p y) := by
        ext y; simp [A]
      change (A.filter p).card = i.val at h1
      rw [hc,card_insert_of_notMem h0,← h3]
      omega
    _ = _ := e.toEquiv.prod_comp (fun x : Subtype p => 1 + (univ.filter (fun y : α => y < x.val ∧ ¬p y)).card)

end OMA.Displacement.AllRows
