import A183244.Board.Extend
namespace OMA.Displacement
open Finset Equiv
variable {α : Type*} [Fintype α] [DecidableEq α]

private theorem indicators {P Q : Prop} [d : Decidable P] [e : Decidable Q] (h : P ↔ Q) :
    (@ite ℕ P d 1 0) = (@ite ℕ Q e 1 0) := by
  cases d <;> cases e <;> simp_all

def selected (R : α → α → Prop) (A B C D : α → Prop) (k l : ℕ) (p : Perm α) : Prop :=
  valid R p ∧ rect A B p = k ∧ rect C D p = l

noncomputable def countBoard (R : α → α → Prop) (A B C D : α → Prop) (k l : ℕ) : ℕ := by
  classical
  exact ∑ p : Perm α, if selected R A B C D k l p then 1 else 0

theorem exchange (R : α → α → Prop) (A B C D : α → Prop) (k l : ℕ) :
    countBoard R A B C D k l = countBoard R C D A B l k := by
  classical
  unfold countBoard
  apply sum_congr rfl
  intro p _
  simp [selected, and_comm, and_assoc]

theorem grow_count (R : α → α → Prop) (A B C D : α → Prop) (k l : ℕ) (b : Bool)
    (hR : ∀ x y, A x → B y → R x y) (hd : ∀ x, A x → ¬C x) :
    countBoard (insertBoard R A B) (tag (b = true) A) (tag (b = false) B)
      (tag False C) (tag False D) k l = (k+1) * countBoard R A B C D k l := by
  classical
  let Q := selected (insertBoard R A B) (tag (b = true) A) (tag (b = false) B)
      (tag False C) (tag False D) k l
  let g (p : Perm α) (o : Option α) := tag True (fun x => A x ∧ B (p x)) o
  have feel (p : Perm α) (o : Option α) :
      Q (grow p o) ↔ selected R A B C D k l p ∧ g p o := by
    by_cases hy : g p o
    · have h1 : rect (tag (b = true) A) (tag (b = false) B) (grow p o) = rect A B p := by
        cases b
        · simpa using rect_target A B p o hy
        · simpa using rect_source A B p o hy
      have h2 := rect_untouched (D := D) hd p o hy
      change (_ ∧ _ ∧ _) ↔ _
      rw [insert_valid hR, h1, h2]
      change ((valid R p ∧ g p o) ∧ _ ∧ _) ↔ _
      simp [hy, selected]
    · have hnot : ¬valid (insertBoard R A B) (grow p o) := fun h => hy ((insert_valid hR p o).mp h).2
      simp [Q, selected, hnot, hy]
  let W (p : Perm (Option α)) : ℕ := if Q p then 1 else 0
  change (∑ p, W p) = _
  rw [← Equiv.sum_comp (grow_bij (α := α)) W, Fintype.sum_prod_type]
  unfold countBoard
  rw [mul_sum]
  apply sum_congr rfl
  intro p _
  change (∑ o : Option α, W (grow p o)) = _
  simp only [W, feel]
  by_cases hp : selected R A B C D k l p
  · simp only [hp, true_and, if_true, mul_one]
    rw [Fintype.sum_option]
    refine (congrArg₂ Nat.add ?_ ?_).trans (Nat.add_comm 1 k)
    · split
      · rfl
      · rename_i h; exact (h (show g p none from trivial)).elim
    · refine Eq.trans ?_ hp.2.1
      unfold rect
      apply sum_congr rfl
      intro x _
      exact indicators Iff.rfl
  · simp [hp]

omit [DecidableEq α] in
theorem rect_transport {β : Type*} [Fintype β] [DecidableEq β]
    (r c : α ≃ β) (A B : α → Prop) (A' B' : β → Prop)
    (ha : ∀ x, A' (r x) ↔ A x) (hb : ∀ x, B' (c x) ↔ B x) (p : Perm α) :
    rect A' B' (r.equivCongr c p) = rect A B p := by
  classical
  unfold rect
  rw [← Equiv.sum_comp r (fun x => if A' x ∧ B' (r.equivCongr c p x) then (1:ℕ) else 0)]
  simp [ha,hb]

theorem transport_count {β : Type*} [Fintype β] [DecidableEq β]
    (r c : α ≃ β) (R : α → α → Prop) (R' : β → β → Prop)
    (A B C D : α → Prop) (A' B' C' D' : β → Prop)
    (hr : ∀ x y, R' (r x) (c y) ↔ R x y)
    (ha : ∀ x, A' (r x) ↔ A x) (hb : ∀ x, B' (c x) ↔ B x)
    (hc : ∀ x, C' (r x) ↔ C x) (hd : ∀ x, D' (c x) ↔ D x) (k l : ℕ) :
    countBoard R' A' B' C' D' k l = countBoard R A B C D k l := by
  classical
  unfold countBoard
  rw [← Equiv.sum_comp (r.equivCongr c) (fun p => if selected R' A' B' C' D' k l p then (1:ℕ) else 0)]
  apply sum_congr rfl
  intro p _
  have hv : valid R' (r.equivCongr c p) ↔ valid R p := by
    constructor
    · intro h x; exact (hr x (p x)).mp (by simpa using h (r x))
    · intro h y; obtain ⟨x,rfl⟩ := r.surjective y
      simpa using (hr x (p x)).mpr (h x)
  apply indicators
  simp only [selected,hv, rect_transport r c A B A' B' ha hb p,
      rect_transport r c C D C' D' hc hd p]

end OMA.Displacement
