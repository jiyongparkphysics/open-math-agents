import Peeling

namespace MatchingPeeling

variable {R C S : Type*} [DecidableEq R] [DecidableEq C]

/-- Matchings on disjoint blocks combine when their sets of colors are disjoint. -/
theorem combine_components {P : R → C → S} {L M : Finset R} {A B : Finset C}
    (rowDisjoint : Disjoint L M) (colDisjoint : Disjoint A B)
    (separate : ∀ x : L, ∀ y : M, ∀ a : A, ∀ b : B, P x.val a.val ≠ P y.val b.val)
    (left : Rainbow P L A) (right : Rainbow P M B) : Rainbow P (L ∪ M) (A ∪ B) := by
  classical
  obtain ⟨f, hf, cf⟩ := left
  obtain ⟨g, hg, cg⟩ := right
  let rows := Equiv.Finset.union L M rowDisjoint
  let cols := Equiv.Finset.union A B colDisjoint
  let z (i : ↥(L ∪ M)) := cols (Sum.map f g (rows.symm i))
  have rowLeft (x : L) : (rows (Sum.inl x)).val = x.val := rfl
  have rowRight (x : M) : (rows (Sum.inr x)).val = x.val := rfl
  have onLeft (x : L) : (z (rows (Sum.inl x))).val = (f x).val := by
    change (cols (Sum.map f g (rows.symm (rows (Sum.inl x))))).val = _
    rw [rows.symm_apply_apply]
    rfl
  have onRight (x : M) : (z (rows (Sum.inr x))).val = (g x).val := by
    change (cols (Sum.map f g (rows.symm (rows (Sum.inr x))))).val = _
    rw [rows.symm_apply_apply]
    rfl
  refine ⟨z, cols.injective.comp ((hf.sumMap hg).comp rows.symm.injective), ?_⟩
  intro x y he
  obtain ⟨x, rfl⟩ := rows.surjective x
  obtain ⟨y, rfl⟩ := rows.surjective y
  apply congrArg rows
  cases x with
  | inl x =>
    cases y with
    | inl y =>
      apply congrArg Sum.inl
      apply cf
      simpa only [rowLeft, onLeft] using he
    | inr y =>
      apply False.elim
      apply separate x y (f x) (g y)
      simpa only [rowLeft, rowRight, onLeft, onRight] using he
  | inr x =>
    cases y with
    | inl y =>
      apply False.elim
      apply separate y x (f y) (g x)
      simpa only [rowLeft, rowRight, onLeft, onRight] using he.symm
    | inr y =>
      apply congrArg Sum.inr
      apply cg
      simpa only [rowRight, onRight] using he

/-- Every cut of the rows of a size-minimal failing square has a shared color across it. -/
theorem crossing_of_minimal_failure {P : R → C → S} {I : Finset R} {J : Finset C}
    (size : I.card = J.card) (bad : ¬ Rainbow P I J)
    (smaller : ∀ (K : Finset R) (D : Finset C), K ⊆ I → D ⊆ J →
      K.card = D.card → K.card < I.card → Rainbow P K D)
    {L : Finset R} (hLI : L ⊆ I) (hL : L.Nonempty) (hM : (I \ L).Nonempty) :
    ∃ x ∈ L, ∃ y ∈ I \ L, ∃ a ∈ J, ∃ b ∈ J, P x a = P y b := by
  classical
  by_contra no
  have lc := Finset.card_le_card hLI
  obtain ⟨A, hA, ha⟩ := Finset.exists_subset_card_eq (lc.trans_eq size)
  have hr := Finset.card_sdiff_of_subset hLI
  have hc := Finset.card_sdiff_of_subset hA
  have hp := Finset.card_pos.mpr hL
  have hq := Finset.card_pos.mpr hM
  have left := smaller L A hLI hA ha.symm (by omega)
  have right := smaller (I \ L) (J \ A) (fun _ h => (Finset.mem_sdiff.mp h).1)
    (fun _ h => (Finset.mem_sdiff.mp h).1) (by omega) (by omega)
  have apartL : Disjoint L (I \ L) := Finset.disjoint_left.mpr
    (fun _ hx h => (Finset.mem_sdiff.mp h).2 hx)
  have apartA : Disjoint A (J \ A) := Finset.disjoint_left.mpr
    (fun _ hx h => (Finset.mem_sdiff.mp h).2 hx)
  have all := combine_components apartL apartA (fun x y a b h => no
    ⟨x.val, x.property, y.val, y.property, a.val, hA a.property,
      b.val, (Finset.mem_sdiff.mp b.property).1, h⟩) left right
  rw [Finset.union_comm L, Finset.sdiff_union_of_subset hLI, Finset.union_comm A,
    Finset.sdiff_union_of_subset hA] at all
  exact bad all

/-- A failed square contains a failed square which is simultaneously blocked and connected. -/
theorem blocked_connected_core {P : R → C → S} {I : Finset R} {J : Finset C}
    (size : I.card = J.card) (bad : ¬ Rainbow P I J) :
    ∃ K ⊆ I, ∃ D ⊆ J, 2 ≤ K.card ∧ K.card = D.card ∧ ¬ Rainbow P K D ∧
      FullyBlocked P K D ∧ ∀ L ⊆ K, L.Nonempty → (K \ L).Nonempty →
        ∃ x ∈ L, ∃ y ∈ K \ L, ∃ a ∈ D, ∃ b ∈ D, P x a = P y b := by
  classical
  induction hn : I.card using Nat.strong_induction_on generalizing I J with
  | h n ih =>
    by_cases smaller : ∀ (K : Finset R) (D : Finset C), K ⊆ I → D ⊆ J →
        K.card = D.card → K.card < I.card → Rainbow P K D
    · obtain ⟨K, hKI, D, hDJ, atLeastTwo, eqCard, allBlocked, fails⟩ := blocked_core size bad
      have lower : I.card ≤ K.card := Nat.le_of_not_gt
        (fun h => fails (smaller K D hKI hDJ eqCard h))
      have eqK := Finset.eq_of_subset_of_card_le hKI lower
      have eqD := Finset.eq_of_subset_of_card_le hDJ (show J.card ≤ D.card by omega)
      subst K
      subst D
      exact ⟨I, Finset.Subset.rfl, J, Finset.Subset.rfl, atLeastTwo, size, bad, allBlocked,
        fun _ hLI hL hM => crossing_of_minimal_failure size bad smaller hLI hL hM⟩
    · push Not at smaller
      obtain ⟨K, D, hKI, hDJ, eqCard, ltCard, fails⟩ := smaller
      obtain ⟨U, hUK, V, hVD, rest⟩ := ih _ (hn ▸ ltCard) eqCard fails rfl
      exact ⟨U, hUK.trans hKI, V, hVD.trans hDJ, rest⟩

end MatchingPeeling

#print axioms MatchingPeeling.combine_components
#print axioms MatchingPeeling.crossing_of_minimal_failure
#print axioms MatchingPeeling.blocked_connected_core
