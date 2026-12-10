import Mathlib

namespace MatchingPeeling

variable {R C S : Type*} [DecidableEq R] [DecidableEq C]

/-- A distinct-column assignment with pairwise distinct colors. -/
def Rainbow (P : R → C → S) (I : Finset R) (J : Finset C) : Prop :=
  ∃ f : I → J, Function.Injective f ∧ Function.Injective (fun i : I => P i.val (f i).val)

/-- Each cell shares its color with a cell in the complementary submatrix. -/
def FullyBlocked (P : R → C → S) (I : Finset R) (J : Finset C) : Prop :=
  ∀ r ∈ I, ∀ d ∈ J, ∃ i : I.erase r, ∃ j : J.erase d, P i.val j.val = P r d

private theorem injective_with_point {α β : Type*} (a : α) (f : α → β)
    (apart : ∀ i, i ≠ a → f i ≠ f a)
    (away : ∀ i j, i ≠ a → j ≠ a → f i = f j → i = j) : Function.Injective f := by
  intro i j hij
  by_cases hi : i = a
  · subst i
    by_contra h
    exact apart j (Ne.symm h) hij.symm
  · by_cases hj : j = a
    · subst j
      exact (apart i hi hij).elim
    · exact away i j hi hj hij

/-- A cell absent in color from the complementary submatrix extends any matching on it. -/
theorem extend {P : R → C → S} {I : Finset R} {J : Finset C} {r : R} {d : C}
    (hr : r ∈ I) (hd : d ∈ J)
    (safe : ∀ i : I.erase r, ∀ j : J.erase d, P i.val j.val ≠ P r d)
    (smaller : Rainbow P (I.erase r) (J.erase d)) : Rainbow P I J := by
  classical
  obtain ⟨f,hf,hcol⟩ := smaller
  let root : I := ⟨r,hr⟩
  let deleted (i : I) (hi : i ≠ root) : I.erase r :=
    ⟨i.val,Finset.mem_erase.mpr ⟨fun he => hi (Subtype.ext he),i.property⟩⟩
  let g (i : I) : J := if hi : i = root then ⟨d,hd⟩ else
    ⟨(f (deleted i hi)).val,Finset.mem_of_mem_erase (f (deleted i hi)).property⟩
  have atRoot : (g root).val = d := by simp [g]
  have atOther (i : I) (hi : i ≠ root) : (g i).val = (f (deleted i hi)).val := by simp [g,hi]
  refine ⟨g,injective_with_point root g ?_ ?_,injective_with_point root _ ?_ ?_⟩
  · intro i hi he
    have hh := congrArg Subtype.val he
    rw [atOther i hi,atRoot] at hh
    exact Finset.ne_of_mem_erase (f (deleted i hi)).property hh
  · intro i j hi hj he
    have hh := congrArg Subtype.val he
    rw [atOther i hi,atOther j hj] at hh
    exact Subtype.ext (congrArg (fun k : I.erase r => k.val) (hf (Subtype.ext hh)))
  · intro i hi
    rw [atOther i hi,atRoot]
    exact safe (deleted i hi) (f (deleted i hi))
  · intro i j hi hj he
    change P i.val (g i).val = P j.val (g j).val at he
    rw [atOther i hi,atOther j hj] at he
    exact Subtype.ext (congrArg (fun k : I.erase r => k.val)
      (hcol (a₁ := deleted i hi) (a₂ := deleted j hj) he))

omit [DecidableEq R] [DecidableEq C] in
private theorem empty (P : R → C → S) (J : Finset C) : Rainbow P ∅ J := by
  let f (x : (∅ : Finset R)) : J := False.elim (Finset.notMem_empty x.val x.property)
  exact ⟨f,fun i => False.elim (Finset.notMem_empty i.val i.property),
    fun i => False.elim (Finset.notMem_empty i.val i.property)⟩

/-- A failed square assignment contains a failed, fully blocked square of order at least two. -/
theorem blocked_core {P : R → C → S} {I : Finset R} {J : Finset C}
    (size : I.card = J.card) (bad : ¬ Rainbow P I J) :
    ∃ A ⊆ I, ∃ B ⊆ J, 2 ≤ A.card ∧ A.card = B.card ∧
      FullyBlocked P A B ∧ ¬ Rainbow P A B := by
  classical
  suffices go : ∀ n (I : Finset R) (J : Finset C), I.card = n → I.card = J.card →
      ¬ Rainbow P I J → ∃ A ⊆ I, ∃ B ⊆ J, 2 ≤ A.card ∧ A.card = B.card ∧
        FullyBlocked P A B ∧ ¬ Rainbow P A B from go I.card I J rfl size bad
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro I J hn hcard hbad
    by_cases blocked : FullyBlocked P I J
    · have hI : I.Nonempty := by
        by_contra he
        exact hbad ((Finset.not_nonempty_iff_eq_empty.mp he).symm ▸ empty P J)
      have hJ : J.Nonempty := Finset.card_pos.mp (hcard ▸ Finset.card_pos.mpr hI)
      obtain ⟨r,hr⟩ := hI
      obtain ⟨d,hd⟩ := hJ
      obtain ⟨i,_,_⟩ := blocked r hr d hd
      have hpos := Finset.card_pos.mpr (show (I.erase r).Nonempty from ⟨i.val,i.property⟩)
      rw [Finset.card_erase_of_mem hr] at hpos
      exact ⟨I,Finset.Subset.rfl,J,Finset.Subset.rfl,by omega,hcard,blocked,hbad⟩
    · unfold FullyBlocked at blocked
      push Not at blocked
      obtain ⟨r,hr,d,hd,safe⟩ := blocked
      have hchild : ¬ Rainbow P (I.erase r) (J.erase d) := fun h => hbad (extend hr hd safe h)
      have hsize : (I.erase r).card = (J.erase d).card := by
        rw [Finset.card_erase_of_mem hr,Finset.card_erase_of_mem hd,hcard]
      obtain ⟨A,hA,B,hB,hrest⟩ := ih _ (hn ▸ Finset.card_erase_lt_of_mem hr)
        (I.erase r) (J.erase d) rfl hsize hchild
      exact ⟨A,hA.trans (Finset.erase_subset _ _),B,hB.trans (Finset.erase_subset _ _),hrest⟩

omit [DecidableEq R] [DecidableEq C] in
theorem univ_rows [Fintype R] {P : R → C → S} {E : Finset C} :
    Rainbow P Finset.univ E ↔
    ∃ f : R → E, Function.Injective f ∧ Function.Injective (fun i => P i (f i).val) := by
  constructor
  · rintro ⟨f,hf,hp⟩
    let row (i : R) : (Finset.univ : Finset R) := ⟨i,Finset.mem_univ i⟩
    have hi : Function.Injective row := fun _ _ he => congrArg Subtype.val he
    exact ⟨f ∘ row,hf.comp hi,hp.comp hi⟩
  · rintro ⟨f,hf,hp⟩
    exact ⟨f ∘ Subtype.val,hf.comp Subtype.val_injective,hp.comp Subtype.val_injective⟩

/-- Literal specialization to the eight row coefficients and natural digits in the large-prime leaf. -/
theorem eight_core {p : ℕ} (a : Fin 8 → ZMod p) (E : Finset ℕ) (hE : E.card = 8)
    (hbad : ¬ ∃ f : Fin 8 → E, Function.Injective f ∧
      Function.Injective (fun i => a i * ((f i).val : ZMod p))) :
    ∃ I : Finset (Fin 8), ∃ J ⊆ E, 2 ≤ I.card ∧ I.card = J.card ∧
      (∀ r ∈ I, ∀ d ∈ J, ∃ i : I.erase r, ∃ j : J.erase d,
        a i.val * (j.val : ZMod p) = a r * (d : ZMod p)) ∧
      ¬ ∃ f : I → J, Function.Injective f ∧
        Function.Injective (fun i => a i.val * ((f i).val : ZMod p)) := by
  let P (i : Fin 8) (d : ℕ) := a i * (d : ZMod p)
  obtain ⟨I,_,J,hJ,hrest⟩ := blocked_core (P := P) (I := Finset.univ) (J := E)
    (by simp [hE]) (fun h => hbad (univ_rows.mp h))
  exact ⟨I,J,hJ,hrest⟩

end MatchingPeeling
