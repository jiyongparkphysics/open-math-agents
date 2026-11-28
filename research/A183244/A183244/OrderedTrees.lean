import A183244.TreeLabels
import Mathlib.SetTheory.Cardinal.Finite

namespace OMA.Displacement.AllRows
open Finset

/-- The ordinary ordered graph with every edge running from a lower minimum to a higher maximum. -/
def allowedGraph {s : ℕ} (w : Fin s → Bool) : SimpleGraph (Fin (s+2)) where
  Adj x y := (treeColor w x = false ∧ treeColor w y = true ∧ x < y) ∨
    (treeColor w y = false ∧ treeColor w x = true ∧ y < x)
  symm := ⟨by intro x y h; exact h.symm⟩
  loopless := ⟨by intro x; simp⟩

def localMax {s : ℕ} (T : SimpleGraph (Fin (s+2))) (x : Fin (s+2)) : Prop :=
  ∀ y, T.Adj x y → y < x

def localMin {s : ℕ} (T : SimpleGraph (Fin (s+2))) (x : Fin (s+2)) : Prop :=
  ∀ y, T.Adj x y → x < y

def alternating {s : ℕ} (T : SimpleGraph (Fin (s+2))) : Prop :=
  ∀ x, localMin T x ∨ localMax T x

/-- The number of vertices that are greater than every one of their neighbors. -/
noncomputable def maxima {s : ℕ} (T : SimpleGraph (Fin (s+2))) : ℕ := by
  classical
  exact (univ.filter (localMax T)).card

def AlternatingTree (s k : ℕ) := {T : SimpleGraph (Fin (s+2)) //
  T.IsTree ∧ alternating T ∧ maxima T = k+1}

noncomputable def gesselStanley (s k : ℕ) : ℕ := Nat.card (AlternatingTree s k)

abbrev OrderedSpanning {s : ℕ} (w : Fin s → Bool) := {T : SimpleGraph (Fin (s+2)) //
  T ≤ allowedGraph w ∧ T.IsTree}

private theorem neighbor_exists {s : ℕ} {T : SimpleGraph (Fin (s+2))} (ht : T.IsTree) (x : Fin (s+2)) :
    ∃ y, T.Adj x y := by
  obtain ⟨z,hz⟩ := exists_ne x
  exact (ht.connected.preconnected x z).nonempty_neighborSet_left hz.symm

private theorem min_not_max {s : ℕ} {T : SimpleGraph (Fin (s+2))} (ht : T.IsTree) (x : Fin (s+2)) :
    localMin T x → ¬localMax T x := by
  obtain ⟨y,hy⟩ := neighbor_exists ht x
  exact fun h h' => (h y hy).not_gt (h' y hy)

private theorem side_behavior {s : ℕ} {w : Fin s → Bool} {T : SimpleGraph (Fin (s+2))}
    (hle : T ≤ allowedGraph w) (x : Fin (s+2)) :
    (treeColor w x = false → localMin T x) ∧ (treeColor w x = true → localMax T x) := by
  constructor
  · intro hx y h
    rcases hle h with ⟨_,_,hd⟩ | ⟨_,hh,_⟩
    · exact hd
    · simp [hx] at hh
  · intro hx y h
    rcases hle h with ⟨hh,_,_⟩ | ⟨_,_,hd⟩
    · simp [hx] at hh
    · exact hd

private theorem max_iff_color {s : ℕ} {w : Fin s → Bool} (T : OrderedSpanning w) (x : Fin (s+2)) :
    localMax T.val x ↔ treeColor w x = true := by
  obtain ⟨h1,h2⟩ := side_behavior T.property.1 x
  refine ⟨fun hm => ?_,h2⟩
  cases hh : treeColor w x
  · exact (min_not_max T.property.2 x (h1 hh) hm).elim
  · rfl

private theorem alt_of_le {s : ℕ} {w : Fin s → Bool} (T : OrderedSpanning w) : alternating T.val := by
  intro x
  obtain ⟨h1,h2⟩ := side_behavior T.property.1 x
  cases hh : treeColor w x
  · exact Or.inl (h1 hh)
  · exact Or.inr (h2 hh)

private theorem num_max {s : ℕ} {w : Fin s → Bool} (T : OrderedSpanning w) :
    maxima T.val = (side w true).card+1 := by
  classical
  unfold maxima
  rw [card_filter]
  rw [← (vertexEquiv w).sum_comp (fun x => if localMax T.val x then (1:ℕ) else 0)]
  simp_rw [max_iff_color T]
  rw [Fintype.sum_sum_type]
  simp [color_label]

def interior {s : ℕ} (i : Fin s) : Fin (s+2) := ⟨i.val+1, by omega⟩

@[simp] theorem treeColor_interior {s : ℕ} (w : Fin s → Bool) (i : Fin s) :
    treeColor w (interior i) = w i := by simp [interior,treeColor]

noncomputable def orientation {s : ℕ} (T : SimpleGraph (Fin (s+2))) (i : Fin s) : Bool := by
  classical
  exact decide (localMax T (interior i))

private theorem orientation_of_le {s : ℕ} {w : Fin s → Bool} (T : OrderedSpanning w) : orientation T.val = w := by
  classical
  funext i
  apply Bool.eq_iff_iff.mpr
  simpa [orientation] using (max_iff_color T (interior i))

private theorem orientation_point {s : ℕ} {T : SimpleGraph (Fin (s+2))} (ht : T.IsTree) (x : Fin (s+2)) :
    treeColor (orientation T) x = true ↔ localMax T x := by
  classical
  by_cases h0 : x.val=0
  · have hn : ¬localMax T x := by
      obtain ⟨y,hy⟩ := neighbor_exists ht x
      intro hm
      have := hm y hy
      omega
    simp [treeColor,h0,hn]
  by_cases hi : x.val-1 < s
  · let a : Fin s := ⟨x.val-1,hi⟩
    have he : interior a = x := Fin.ext (by dsimp [a,interior]; omega)
    rw [← he, treeColor_interior]
    simp [orientation]
  · have hm : localMax T x := by
      intro y hy
      have hx := x.isLt
      have hy' := y.isLt
      have hn := hy.ne
      apply Fin.lt_def.mpr
      have hv : x.val ≠ y.val := fun h => hn (Fin.ext h)
      omega
    simp [treeColor,h0,hi,hm]

private theorem le_orientation {s : ℕ} {T : SimpleGraph (Fin (s+2))} (ht : T.IsTree)
    (ha : alternating T) : T ≤ allowedGraph (orientation T) := by
  intro x y h
  have hp (a b : Fin (s+2)) (hab : T.Adj a b) (hlt : a < b) :
      treeColor (orientation T) a = false ∧ treeColor (orientation T) b = true ∧ a < b := by
    have hm : ¬localMax T a := fun H => hlt.not_gt (H b hab)
    have hm' : localMax T b := (ha b).resolve_left (fun H => hlt.not_gt (H a hab.symm))
    obtain ⟨ha1,ha2⟩ := (orientation_point ht a)
    exact ⟨Bool.eq_false_of_not_eq_true (fun h => hm (ha1 h)), (orientation_point ht b).mpr hm',hlt⟩
  rcases lt_or_gt_of_ne h.ne with h' | h'
  · exact Or.inl (hp x y h h')
  · exact Or.inr (hp y x h.symm h')

abbrev WithWeight (s k : ℕ) := {w : Fin s → Bool // (side w true).card = k}

private theorem spanning_heq {s : ℕ} {a b : Fin s → Bool} (e : a=b)
    (x : OrderedSpanning a) (y : OrderedSpanning b) (h : x.val = y.val) : HEq x y := by
  subst b
  exact heq_of_eq (Subtype.ext h)

noncomputable def altDecompose (s k : ℕ) :
    (Σ w : WithWeight s k, OrderedSpanning w.val) ≃ AlternatingTree s k where
  toFun z := ⟨z.2.val,z.2.property.2,alt_of_le z.2,(num_max z.2).trans (congrArg (·+1) z.1.property)⟩
  invFun T := by
    let w := orientation T.val
    let S : OrderedSpanning w := ⟨T.val,le_orientation T.property.1 T.property.2.1,T.property.1⟩
    have hk := (num_max S).symm.trans T.property.2.2
    exact ⟨⟨w,Nat.add_right_cancel hk⟩,S⟩
  left_inv z := by
    rcases z with ⟨⟨w,hw⟩, T⟩
    have he := orientation_of_le T
    apply Sigma.ext
    · exact Subtype.ext he
    · exact spanning_heq he _ _ rfl
  right_inv T := rfl

end OMA.Displacement.AllRows
