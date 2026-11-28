import OMAStatements.S_oeis_a264273
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Group.End
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fin.Basic
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Sum.Basic
import Mathlib.Logic.Equiv.Set
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.SplitIfs

/-!
Split the board by column parity. Within each part, read a legal permutation
at its middle-row vertices. At each such vertex the finite cut decides which
side to read; a four-position local permutation reconstructs the board.
Counting the independent choices gives the two boundary factors and the
power of five. The final coefficient calculation gives the generating series.
-/

namespace OMA.PermBlocks

variable {V W α β : Type*}

def Legal (R : V → V → Prop) := {σ : Equiv.Perm V // ∀ x, R x (σ x)}

def sumRel (R : α → α → Prop) (S : β → β → Prop) : α ⊕ β → α ⊕ β → Prop
  | .inl a, .inl b => R a b
  | .inr a, .inr b => S a b
  | _, _ => False

def transport (e : V ≃ W) (R : V → V → Prop) (S : W → W → Prop)
    (h : ∀ x y, R x y ↔ S (e x) (e y)) : Legal R ≃ Legal S :=
  e.permCongr.subtypeEquiv (fun σ => by
    constructor
    · intro hσ w
      simpa using (h (e.symm w) (σ (e.symm w))).mp (hσ (e.symm w))
    · intro hσ x
      apply (h x (σ x)).mpr
      simpa using hσ (e x))

theorem card_transport (e : V ≃ W) (R : V → V → Prop) (S : W → W → Prop)
    (h : ∀ x y, R x y ↔ S (e x) (e y)) : Nat.card (Legal R) = Nat.card (Legal S) :=
  Nat.card_congr (transport e R S h)

noncomputable def split (R : α → α → Prop) (S : β → β → Prop) :
    Legal (sumRel R S) ≃ (Legal R × Legal S) := by
  let join : Legal R × Legal S → Legal (sumRel R S) := fun p =>
    ⟨Equiv.sumCongr p.1.val p.2.val, fun x => by cases x with
      | inl x => exact p.1.property x
      | inr x => exact p.2.property x⟩
  have hinj : Function.Injective join := by
    intro p q h
    have hval := congrArg Subtype.val h
    apply Prod.ext
    · apply Subtype.ext
      apply Equiv.ext
      intro a
      exact Sum.inl_injective (β := β) (congrArg (fun σ : Equiv.Perm (α ⊕ β) => σ (.inl a)) hval)
    · apply Subtype.ext
      apply Equiv.ext
      intro b
      exact Sum.inr_injective (α := α) (congrArg (fun σ : Equiv.Perm (α ⊕ β) => σ (.inr b)) hval)
  have hsurj : Function.Surjective join := by
    intro p
    have hl (x : α) : ∃ y : α, p.val (.inl x) = .inl y ∧ R x y := by
      have hr := p.property (.inl x)
      cases hh : p.val (.inl x) with
      | inl y => exact ⟨y, rfl, by simpa [hh, sumRel] using hr⟩
      | inr y => simp [hh, sumRel] at hr
    have hr (x : β) : ∃ y : β, p.val (.inr x) = .inr y ∧ S x y := by
      have ht := p.property (.inr x)
      cases hh : p.val (.inr x) with
      | inr y => exact ⟨y, rfl, by simpa [hh, sumRel] using ht⟩
      | inl y => simp [hh, sumRel] at ht
    let f := fun a => (hl a).choose
    let g := fun b => (hr b).choose
    have hm : Sum.map f g = (p.val : α ⊕ β → α ⊕ β) := by
      funext x
      cases x with
      | inl a => exact (hl a).choose_spec.1.symm
      | inr b => exact (hr b).choose_spec.1.symm
    have hfg := Sum.map_bijective.mp (hm.symm ▸ p.val.bijective)
    refine ⟨(⟨Equiv.ofBijective f hfg.1, fun a => (hl a).choose_spec.2⟩,
      ⟨Equiv.ofBijective g hfg.2, fun b => (hr b).choose_spec.2⟩), ?_⟩
    apply Subtype.ext
    apply Equiv.ext
    exact congrFun hm
  exact (Equiv.ofBijective join ⟨hinj, hsurj⟩).symm

theorem card_split (R : α → α → Prop) (S : β → β → Prop) :
    Nat.card (Legal (sumRel R S)) = Nat.card (Legal R) * Nat.card (Legal S) :=
  (Nat.card_congr (split R S)).trans (Nat.card_prod _ _)

theorem card_transport_split (e : V ≃ α ⊕ β) (T : V → V → Prop)
    (R : α → α → Prop) (S : β → β → Prop)
    (h : ∀ x y, T x y ↔ sumRel R S (e x) (e y)) :
    Nat.card (Legal T) = Nat.card (Legal R) * Nat.card (Legal S) :=
  (card_transport e T (sumRel R S) h).trans (card_split R S)

end OMA.PermBlocks

namespace OMA.ChainPerms

abbrev Vertex (m : ℕ) := Fin 3 × Fin m

def allowed {m : ℕ} (u v : Vertex m) : Prop := u = v ∨
  (v.1.val = u.1.val+1 ∧ (v.2.val = u.2.val ∨ v.2.val = u.2.val+1)) ∨
  (u.1.val = v.1.val+1 ∧ (u.2.val = v.2.val ∨ u.2.val = v.2.val+1))

instance {m : ℕ} (u v : Vertex m) : Decidable (allowed u v) := by
  unfold allowed
  infer_instance

abbrev Legal (m : ℕ) := {p : Equiv.Perm (Vertex m) // ∀ v, allowed v (p v)}

def center {m : ℕ} (i : Fin m) : Vertex m := (1,i)

def before {m : ℕ} (i : Fin m) (v : Vertex m) : Prop :=
  v.2.val < i.val ∨ (v.2.val = i.val ∧ v.1.val = 2)

instance {m : ℕ} (i : Fin m) (v : Vertex m) : Decidable (before i v) := by
  unfold before
  infer_instance

abbrev Code (m : ℕ) := (i : Fin m) → {v : Vertex m // allowed (center i) v}

theorem allowed_symm {m : ℕ} {u v : Vertex m} (h : allowed u v) : allowed v u := by
  rcases h with rfl | h | h
  · exact Or.inl rfl
  · exact Or.inr (Or.inr h)
  · exact Or.inr (Or.inl h)

def inverse {m : ℕ} (p : Legal m) : Legal m :=
  ⟨p.val.symm, fun v => by simpa using allowed_symm (p.property (p.val.symm v))⟩

/-- The part strictly to the left of a middle vertex attaches to the remaining graph
only through that middle vertex. -/
theorem before_exit {m : ℕ} {i : Fin m} {u v : Vertex m}
    (hu : before i u) (h : allowed u v) : before i v ∨ v = center i := by
  rcases u with ⟨ur,uc⟩
  rcases v with ⟨vr,vc⟩
  simp only [before, allowed, center, Prod.mk.injEq, Fin.ext_iff] at hu h ⊢
  change _ ∨ vr.val = 1 ∧ vc.val = i.val
  have := ur.isLt
  have := vr.isLt
  omega

private theorem cut_forward {m : ℕ} (p : Legal m) (i : Fin m)
    (hin : before i (p.val (center i))) : before i (p.val.symm (center i)) := by
  classical
  let s : Set (Vertex m) := {v | before i v}
  by_contra hout
  have hmap : Set.MapsTo p.val s s := by
    intro v hv
    rcases before_exit hv (p.property v) with h | h
    · exact h
    · exact False.elim (hout <| (p.val.symm_apply_eq.mpr h.symm) ▸ hv)
  have hsurj := ((s.toFinite.injOn_iff_bijOn_of_mapsTo hmap).mp p.val.injective.injOn).surjOn
  obtain ⟨v,hv,heq⟩ := hsurj hin
  have he : v = center i := p.val.injective heq
  simp [s, he, before, center] at hv

theorem before_iff {m : ℕ} (p : Legal m) (i : Fin m) :
    before i (p.val (center i)) ↔ before i (p.val.symm (center i)) :=
  ⟨cut_forward p i, cut_forward (inverse p) i⟩

def read {m : ℕ} (p : Legal m) : Code m := fun i =>
  if before i (p.val (center i)) then
    ⟨p.val.symm (center i), (inverse p).property _⟩ else
    ⟨p.val (center i), p.property _⟩


theorem center_injective {m : ℕ} : Function.Injective (@center m) :=
  fun _ _ h => congrArg Prod.snd h

theorem read_cases {m : ℕ} (p : Legal m) (i : Fin m) :
    (read p i).val = p.val (center i) ∨ (read p i).val = p.val.symm (center i) := by
  unfold read
  split <;> simp

theorem read_side {m : ℕ} (p : Legal m) (i : Fin m) :
    before i (read p i).val ↔ before i (p.val (center i)) := by
  rcases read_cases p i with h | h
  · rw [h]
  · rw [h, before_iff p i]

private theorem row_other {m : ℕ} {i : Fin m} {s d : Vertex m}
    (hcs : allowed (center i) s) (hsc : s ≠ center i)
    (hsd : allowed s d) (hds : d ≠ s) : d = center d.2 := by
  rcases s with ⟨rs,cs⟩
  rcases d with ⟨rd,cd⟩
  have hsr := rs.isLt
  have hdr := rd.isLt
  simp only [ne_eq, and_true, allowed, center, Prod.mk.injEq, Fin.ext_iff, Fin.val_one] at *
  omega

private theorem across {m : ℕ} {i j : Fin m} {s : Vertex m}
    (hne : j ≠ i) (hi : allowed (center i) s) (hj : allowed (center j) s) :
    before i s ↔ ¬ before j s := by
  rcases s with ⟨r,c⟩
  have hr := r.isLt
  simp only [allowed, center, before, Prod.mk.injEq, Fin.ext_iff, Fin.val_one] at *
  omega

private theorem follow {m : ℕ} (p : Legal m) (i : Fin m)
    (hne : p.val (center i) ≠ p.val.symm (center i)) :
    ∃ j : Fin m, j ≠ i ∧ p.val (p.val (center i)) = center j ∧
      (before i (p.val (center i)) ↔ ¬ before j (p.val (center i))) := by
  let c := center i
  let s := p.val c
  have hsc : s ≠ c := by
    intro h
    apply hne
    change s = p.val.symm c
    exact h.trans (p.val.symm_apply_eq.mpr h.symm).symm
  let d := p.val s
  have hds : d ≠ s := fun e => hsc (p.val.injective e)
  have hds₂ : d ≠ c := by
    intro e
    apply hne
    exact p.val.eq_symm_apply.mpr e
  have hd : d = center d.2 := row_other (p.property c) hsc (p.property s) hds
  have hji : d.2 ≠ i := fun e => hds₂ (hd.trans (congrArg center e))
  refine ⟨d.2, hji, hd, across hji (p.property c) ?_⟩
  rw [← hd]
  exact allowed_symm (p.property s)

private theorem duplicate_iff {m : ℕ} (p : Legal m) (i : Fin m) :
    (∃ j : Fin m, j ≠ i ∧ (read p j).val = (read p i).val) ↔
      p.val (center i) ≠ p.val.symm (center i) := by
  constructor
  · rintro ⟨j,hji,hread⟩ he
    have hi : (read p i).val = p.val (center i) := by
      rcases read_cases p i with h|h
      · exact h
      · exact h.trans he.symm
    rw [hi] at hread
    rcases read_cases p j with h|h
    · exact hji (center_injective (p.val.injective (h.symm.trans hread)))
    · exact hji (center_injective (p.val.symm.injective (h.symm.trans (hread.trans he))))
  · intro hne
    by_cases hb : before i (p.val (center i))
    · have hb' := (before_iff p i).mp hb
      obtain ⟨j,hji,hs,hbside⟩ := follow (inverse p) i (Ne.symm hne)
      change p.val.symm (p.val.symm (center i)) = center j at hs
      have hs' : p.val (center j) = p.val.symm (center i) := by rw [← hs]; simp
      have hj : ¬ before j (p.val (center j)) := hs' ▸ (hbside.mp hb')
      exact ⟨j,hji,by simpa only [read, if_neg hj, if_pos hb] using hs'⟩
    · obtain ⟨j,hji,hs,hbside⟩ := follow p i hne
      have hs' : p.val.symm (center j) = p.val (center i) := by rw [← hs]; simp
      have hj : before j (p.val (center j)) := by
        apply (before_iff p j).mpr
        rw [hs']
        by_contra he
        exact hb (hbside.mpr he)
      exact ⟨j,hji,by simpa only [read, if_pos hj, if_neg hb] using hs'⟩


private theorem fixed_impossible {α : Type*} (e : Equiv.Perm α) (c : α)
    (hne : e c ≠ e.symm c) : e c ≠ c :=
  fun h => hne (h.trans (e.symm_apply_eq.mpr h.symm).symm)

/-- On either side of a center there are at most two satellites. -/
private theorem other_unique {m : ℕ} (i : Fin m) (s x y : Vertex m)
    (sa : allowed (center i) s) (xa : allowed (center i) x) (ya : allowed (center i) y)
    (sn : s ≠ center i) (xn : x ≠ center i) (yn : y ≠ center i)
    (xs : x ≠ s) (ys : y ≠ s)
    (bx : before i x ↔ before i s) (byy : before i y ↔ before i s) : x = y := by
  rcases s with ⟨sr,sc⟩
  rcases x with ⟨xr,xc⟩
  rcases y with ⟨yr,yc⟩
  simp only [ne_eq, allowed, center, before, Prod.mk.injEq, Fin.ext_iff, Fin.val_one] at *
  omega

private theorem recover_out {m : ℕ} (p q : Legal m) (i : Fin m)
    (hin : p.val.symm (center i) = q.val.symm (center i))
    (hswap : (p.val (center i) = p.val.symm (center i)) ↔
      (q.val (center i) = q.val.symm (center i))) :
    p.val (center i) = q.val (center i) := by
  by_cases h : p.val (center i) = p.val.symm (center i)
  · exact h.trans (hin.trans (hswap.mp h).symm)
  have hq := mt hswap.mpr h
  apply other_unique i (p.val.symm (center i)) _ _ ((inverse p).property _)
    (p.property _) (q.property _) (fixed_impossible p.val.symm _ (Ne.symm h))
    (fixed_impossible p.val _ h) (fixed_impossible q.val _ hq) h
  · rwa [hin]
  · exact before_iff p i
  · rw [hin]
    exact before_iff q i

private theorem sat_moves {m : ℕ} {u v : Vertex m} (hu : u.1.val ≠ 1)
    (h : allowed u v) (hne : u ≠ v) : v = center v.2 := by
  rcases u with ⟨ur,uc⟩
  rcases v with ⟨vr,vc⟩
  have := ur.isLt
  have := vr.isLt
  simp only [ne_eq, and_true, allowed, center, Prod.mk.injEq, Fin.ext_iff, Fin.val_one] at *
  omega

theorem read_injective {m : ℕ} : Function.Injective (@read m) := by
  intro p q he
  have at_center (i : Fin m) :
      p.val (center i) = q.val (center i) ∧ p.val.symm (center i) = q.val.symm (center i) := by
    have hre : (read p i).val = (read q i).val := congrArg Subtype.val (congrFun he i)
    have hswap : (p.val (center i) = p.val.symm (center i)) ↔
        (q.val (center i) = q.val.symm (center i)) := by
      have hneg : (p.val (center i) ≠ p.val.symm (center i)) ↔
          (q.val (center i) ≠ q.val.symm (center i)) := by
        rw [← duplicate_iff p i, ← duplicate_iff q i, he]
      simpa only [not_not] using not_congr hneg
    have hb : before i (p.val (center i)) ↔ before i (q.val (center i)) := by
      rw [← read_side p i, ← read_side q i, hre]
    by_cases h : before i (p.val (center i))
    · have hq := hb.mp h
      simp only [read, if_pos h, if_pos hq] at hre
      exact ⟨recover_out p q i hre hswap, hre⟩
    · have hq := mt hb.mpr h
      simp only [read, if_neg h, if_neg hq] at hre
      refine ⟨hre,recover_out (inverse p) (inverse q) i hre ?_⟩
      exact ⟨fun e => (hswap.mp e.symm).symm, fun e => (hswap.mpr e.symm).symm⟩
  apply Subtype.ext
  apply Equiv.ext
  intro v
  by_cases hrow : v.1.val = 1
  · have hv : v = center v.2 := Prod.ext (Fin.ext hrow) rfl
    exact (congrArg p.val hv).trans ((at_center v.2).1.trans (congrArg q.val hv).symm)
  · have moved (p' q' : Legal m)
        (hin : ∀ i, p'.val.symm (center i) = q'.val.symm (center i))
        (h : p'.val v ≠ v) : p'.val v = q'.val v := by
      have hc := sat_moves hrow (p'.property v) (Ne.symm h)
      have hsrc : p'.val.symm (center (p'.val v).2) = v := by rw [← hc]; simp
      have hsrc' : q'.val.symm (center (p'.val v).2) = v :=
        (hin _).symm.trans hsrc
      exact hc.trans (q'.val.symm_apply_eq.mp hsrc')
    by_cases hp : p.val v = v
    · by_cases hq : q.val v = v
      · exact hp.trans hq.symm
      · exact (moved q p (fun i => (at_center i).2.symm) hq).symm
    · exact moved p q (fun i => (at_center i).2) hp

inductive Position | left | right | top | bot
  deriving DecidableEq

instance : Fintype Position := ⟨{.left,.right,.top,.bot}, by intro x; cases x <;> decide⟩

inductive Arrow | stay | lt | lb | rt | rb
  deriving DecidableEq

instance : Fintype Arrow := ⟨{.stay,.lt,.lb,.rt,.rb}, by intro x; cases x <;> decide⟩

namespace Arrow
def prev : Arrow → Bool
  | .lt | .lb => true
  | _ => false

def leftPick : Arrow → Option Bool
  | .rt => some false
  | .rb => some true
  | _ => none

def rightPick : Arrow → Option Bool
  | .lt => some false
  | .lb => some true
  | _ => none
end Arrow

def positionOf : Bool → Position
  | false => .top
  | true => .bot

def diamond (l r : Arrow) : Equiv.Perm Position :=
  match l.leftPick, r.rightPick with
  | none, none => Equiv.refl _
  | some a, none => Equiv.swap .left (positionOf a)
  | none, some b => Equiv.swap .right (positionOf b)
  | some a, some b =>
    if a = b then
      (Equiv.swap (positionOf a) (positionOf (!a))).trans
        ((Equiv.swap .left (positionOf a)).trans (Equiv.swap .right (positionOf (!a))))
    else (Equiv.swap .left (positionOf a)).trans (Equiv.swap .right (positionOf b))

def validPosition (hl hr : Bool) (l r : Arrow) : Position → Bool
  | .left => hl && !l.prev
  | .right => hr && r.prev
  | .top => hl
  | .bot => hr

def compatibleBlock (hl hr : Bool) (l r : Arrow) : Prop :=
  (hl = false → l = .stay ∧ r ≠ .lt) ∧ (hr = false → r = .stay ∧ l ≠ .rb)

instance (hl hr : Bool) (l r : Arrow) : Decidable (compatibleBlock hl hr l r) := by
  unfold compatibleBlock
  infer_instance

theorem diamond_valid : ∀ (hl hr : Bool) (l r : Arrow) (s : Position),
    compatibleBlock hl hr l r →
    validPosition hl hr l r ((diamond l r) s) = validPosition hl hr l r s := by decide

theorem diamond_read_left : ∀ (l r : Arrow), !l.prev = true →
    diamond l r .left = (l.leftPick.map positionOf).getD .left := by decide

theorem diamond_stays_right : ∀ (l r : Arrow), r.prev = true →
    diamond l r .right = .top ∨ diamond l r .right = .bot := by decide

theorem diamond_read_right : ∀ (l r : Arrow), r.prev = true →
    (diamond l r).symm .right = (r.rightPick.map positionOf).getD .right := by decide

def rowOf : Position → ℕ
  | .left | .right => 1
  | .top => 0
  | .bot => 2

def rightCol : Position → Bool
  | .right | .bot => true
  | _ => false

def allowablePos (s t : Position) : Prop :=
  s = t ∨ (rowOf t = rowOf s + 1 ∧ (rightCol s = rightCol t ∨ rightCol s = false)) ∨
    (rowOf s = rowOf t + 1 ∧ (rightCol s = rightCol t ∨ rightCol t = false))

instance (s t : Position) : Decidable (allowablePos s t) := by
  unfold allowablePos
  infer_instance

theorem diamond_legal : ∀ l r s, allowablePos s (diamond l r s) := by decide

def arrowOf {m : ℕ} (c : Code m) (i : Fin m) : Arrow :=
  let v := (c i).val
  if v.1.val = 1 then .stay
  else if v.1.val = 0 then
    if v.2.val = i.val then .rt else .lt
  else if v.2.val = i.val then .lb else .rb

def leftArrow {m : ℕ} (c : Code m) (b : ℕ) : Arrow :=
  if h : 0 < b ∧ b ≤ m then arrowOf c ⟨b-1, by omega⟩ else .stay

def rightArrow {m : ℕ} (c : Code m) (b : ℕ) : Arrow :=
  if h : b < m then arrowOf c ⟨b,h⟩ else .stay

private theorem arrow_lt_pos {m} (c : Code m) (i : Fin m) (h : arrowOf c i = .lt) :
    0 < i.val := by
  have hi := (c i).property
  simp only [allowed, center, Prod.ext_iff, Fin.ext_iff, Fin.val_one] at hi
  dsimp only [arrowOf] at h
  split_ifs at h
  simp_all
  omega

private theorem arrow_rb_lt {m} (c : Code m) (i : Fin m) (h : arrowOf c i = .rb) :
    i.val + 1 < m := by
  have hi := (c i).property
  have hv := (c i).val.2.isLt
  simp only [allowed, center, Prod.ext_iff, Fin.ext_iff, Fin.val_one] at hi
  dsimp only [arrowOf] at h
  split_ifs at h
  simp_all
  omega

theorem compatible_at {m} (c : Code m) (b : ℕ) :
    compatibleBlock (decide (0 < b ∧ b ≤ m)) (decide (b < m))
      (leftArrow c b) (rightArrow c b) := by
  unfold compatibleBlock leftArrow rightArrow
  split_ifs <;> simp_all
  all_goals intro had
  · have ht := arrow_rb_lt c _ had
    change b - 1 + 1 < m at ht
    omega
  · have ht := arrow_lt_pos c _ had
    change 0 < b at ht
    omega

def locate {m : ℕ} (c : Code m) (v : Vertex m) : ℕ × Position :=
  if v.1.val = 0 then (v.2.val + 1, .top) else
  if v.1.val = 2 then (v.2.val, .bot) else
  if (arrowOf c v.2).prev then (v.2.val, .right) else (v.2.val + 1, .left)

def colOf (b : ℕ) (s : Position) : ℕ := if rightCol s then b else b-1

theorem recover_locate {m} (c : Code m) (v : Vertex m) :
    rowOf (locate c v).2 = v.1.val ∧ colOf (locate c v).1 (locate c v).2 = v.2.val := by
  have := v.1.isLt
  unfold locate
  split_ifs <;> simp [rowOf, colOf, rightCol] <;> omega

theorem locate_injective {m} (c : Code m) : Function.Injective (locate c) := by
  intro u v huv
  have hu := recover_locate c u
  rw [huv] at hu
  have hv := recover_locate c v
  exact Prod.ext (Fin.ext (hu.1.symm.trans hv.1)) (Fin.ext (hu.2.symm.trans hv.2))

def ValidAt {m : ℕ} (c : Code m) (b : ℕ) (s : Position) : Prop :=
  validPosition (decide (0 < b ∧ b ≤ m)) (decide (b < m)) (leftArrow c b) (rightArrow c b) s

@[simp] theorem leftArrow_succ {m : ℕ} (c : Code m) (i : Fin m) :
    leftArrow c (i.val+1) = arrowOf c i := by simp [leftArrow, Nat.succ_le_of_lt i.isLt]

@[simp] theorem rightArrow_val {m : ℕ} (c : Code m) (i : Fin m) :
    rightArrow c i.val = arrowOf c i := by simp [rightArrow, i.isLt]

theorem valid_locate {m} (c : Code m) (v : Vertex m) :
    ValidAt c (locate c v).1 (locate c v).2 := by
  unfold locate
  split_ifs <;> simp_all [ValidAt, validPosition, v.2.isLt, Nat.succ_le_of_lt v.2.isLt]

theorem realize_position {m} (c : Code m) (b : ℕ) (s : Position) (h : ValidAt c b s) :
    ∃ v, locate c v = (b,s) := by
  cases s with
  | top =>
    simp [ValidAt, validPosition] at h
    refine ⟨(0,⟨b-1,by omega⟩), ?_⟩
    simp [locate, show b-1+1=b by omega]
  | bot =>
    simp [ValidAt, validPosition] at h
    refine ⟨(2,⟨b,h⟩), ?_⟩
    simp [locate]
  | left =>
    simp [ValidAt, validPosition] at h
    obtain ⟨⟨h0,h1⟩,hpr⟩ := h
    let i : Fin m := ⟨b-1,by omega⟩
    have he : i.val + 1 = b := by dsimp [i]; omega
    rw [← he, leftArrow_succ] at hpr
    refine ⟨(1,i), ?_⟩
    simp [locate, hpr, he]
  | right =>
    simp [ValidAt, validPosition] at h
    obtain ⟨h0,hpr⟩ := h
    let i : Fin m := ⟨b,h0⟩
    have he : i.val = b := rfl
    rw [← he, rightArrow_val] at hpr
    refine ⟨(1,i), ?_⟩
    simp [locate, hpr, he]

def blockPerm {m} (c : Code m) : Equiv.Perm (ℕ × Position) where
  toFun z := (z.1, diamond (leftArrow c z.1) (rightArrow c z.1) z.2)
  invFun z := (z.1, (diamond (leftArrow c z.1) (rightArrow c z.1)).symm z.2)
  left_inv := by intro z; simp
  right_inv := by intro z; simp

theorem block_range {m} (c : Code m) (z : ℕ × Position) :
    blockPerm c z ∈ Set.range (locate c) ↔ z ∈ Set.range (locate c) := by
  rcases z with ⟨b,s⟩
  have valid_iff (t : Position) : (b,t) ∈ Set.range (locate c) ↔ ValidAt c b t := by
    constructor
    · rintro ⟨v,h⟩
      simpa only [h] using valid_locate c v
    · exact realize_position c b t
  change (_,_) ∈ _ ↔ _
  rw [valid_iff, valid_iff]
  unfold ValidAt
  rw [diamond_valid _ _ _ _ _ (compatible_at c b)]

noncomputable def buildPerm {m} (c : Code m) : Equiv.Perm (Vertex m) :=
  let e := Equiv.ofInjective (locate c) (locate_injective c)
  (e.trans ((blockPerm c).subtypePerm (block_range c))).trans e.symm

theorem locate_buildPerm {m} (c : Code m) (v : Vertex m) :
    locate c (buildPerm c v) = blockPerm c (locate c v) := by
  classical
  let e := Equiv.ofInjective (locate c) (locate_injective c)
  exact congrArg Subtype.val (e.apply_symm_apply _)

theorem locate_buildPerm_symm {m} (c : Code m) (v : Vertex m) :
    locate c ((buildPerm c).symm v) = (blockPerm c).symm (locate c v) := by
  apply (blockPerm c).injective
  rw [Equiv.apply_symm_apply, ← locate_buildPerm, Equiv.apply_symm_apply]

theorem allowed_of_position {m} {u v : Vertex m} {b : ℕ} {s t : Position}
    (hu : rowOf s = u.1.val ∧ colOf b s = u.2.val)
    (hv : rowOf t = v.1.val ∧ colOf b t = v.2.val)
    (hst : allowablePos s t) : allowed u v := by
  rcases hst with rfl | h | h
  · exact Or.inl (Prod.ext (Fin.ext (hu.1.symm.trans hv.1)) (Fin.ext (hu.2.symm.trans hv.2)))
  · apply Or.inr (Or.inl ?_)
    cases s <;> cases t <;> simp [rowOf, colOf, rightCol] at h hu hv <;> omega
  · apply Or.inr (Or.inr ?_)
    cases s <;> cases t <;> simp [rowOf, colOf, rightCol] at h hu hv <;> omega

theorem buildPerm_allowed {m} (c : Code m) (v : Vertex m) :
    allowed v (buildPerm c v) := by
  obtain ⟨b,s,heq⟩ : ∃ (b : ℕ) (s : Position), locate c v = (b,s) := ⟨_,_,rfl⟩
  let t := diamond (leftArrow c b) (rightArrow c b) s
  have hq : locate c (buildPerm c v) = (b,t) := by
    rw [locate_buildPerm, heq]; rfl
  exact allowed_of_position (b := b) (s := s) (t := t) (by simpa only [heq] using recover_locate c v)
    (by simpa only [hq] using recover_locate c (buildPerm c v))
    (diamond_legal (leftArrow c b) (rightArrow c b) s)

noncomputable def build {m} (c : Code m) : Legal m :=
  ⟨buildPerm c, buildPerm_allowed c⟩

def arrowTarget : Arrow → Position
  | .stay => .left
  | .lt | .rt => .top
  | .lb | .rb => .bot

def describes {m : ℕ} (i : Fin m) (v : Vertex m) : Arrow → Prop
  | .stay => v = center i
  | .lt => v.1.val = 0 ∧ v.2.val + 1 = i.val
  | .lb => v.1.val = 2 ∧ v.2.val = i.val
  | .rt => v.1.val = 0 ∧ v.2.val = i.val
  | .rb => v.1.val = 2 ∧ v.2.val = i.val + 1

theorem arrow_spec {m} (c : Code m) (i : Fin m) : describes i (c i).val (arrowOf c i) := by
  have hp := (c i).property
  have hb := (c i).val.1.isLt
  simp only [allowed, center, Prod.ext_iff, Fin.ext_iff, Fin.val_one] at hp
  dsimp only [arrowOf]
  split_ifs <;> simp only [describes, center, Prod.ext_iff, Fin.ext_iff, Fin.val_one] <;> omega

theorem locate_center {m} (c : Code m) (i : Fin m) :
    locate c (center i) =
      if (arrowOf c i).prev then (i.val,.right) else (i.val+1,.left) := by
  cases h : (arrowOf c i).prev <;> simp [locate, center, h]

theorem locate_code {m} (c : Code m) (i : Fin m) :
    locate c (c i).val =
      (if (arrowOf c i).prev then i.val else i.val+1, arrowTarget (arrowOf c i)) := by
  have hp := arrow_spec c i
  cases ha : arrowOf c i <;> rw [ha] at hp
  · change (c i).val = center i at hp
    rw [hp, locate_center]
    simp [ha, Arrow.prev, arrowTarget]
  all_goals
    simp only [describes] at hp
    simp [locate, hp.1, hp.2, arrowTarget, Arrow.prev]

theorem before_code {m} (c : Code m) (i : Fin m) :
    before i (c i).val ↔ (arrowOf c i).prev = true := by
  have hp := arrow_spec c i
  cases ha : arrowOf c i <;> rw [ha] at hp
  · change (c i).val = center i at hp
    simp [hp, before, center, Arrow.prev]
  all_goals
    simp only [describes] at hp
    simp [before, hp.1, Arrow.prev]
    omega

theorem left_target : ∀ (a : Arrow), a.prev = false →
    (a.leftPick.map positionOf).getD .left = arrowTarget a := by decide

theorem right_target : ∀ (a : Arrow), a.prev = true →
    (a.rightPick.map positionOf).getD .right = arrowTarget a := by decide

theorem read_build {m} (c : Code m) : read (build c) = c := by
  funext i
  apply Subtype.ext
  cases ha : (arrowOf c i).prev with
  | false =>
    have he : buildPerm c (center i) = (c i).val := by
      apply locate_injective c
      rw [locate_buildPerm, locate_center, locate_code]
      simp only [ha, Bool.false_eq_true, ↓reduceIte]
      change (_, diamond _ _ .left) = _
      rw [leftArrow_succ, diamond_read_left _ _ (by simp [ha]), left_target _ ha]
    have hb : ¬ before i (c i).val := by simp [before_code, ha]
    have hbb : ¬ before i ((build c).val (center i)) := by
      change ¬ before i (buildPerm c (center i))
      rwa [he]
    simp only [read, if_neg hbb]
    change buildPerm c (center i) = _
    exact he
  | true =>
    have he : (buildPerm c).symm (center i) = (c i).val := by
      apply locate_injective c
      rw [locate_buildPerm_symm, locate_center, locate_code]
      simp only [ha, ↓reduceIte]
      change (_, (diamond _ _).symm .right) = _
      rw [rightArrow_val, diamond_read_right _ _ ha, right_target _ ha]
    have hb : before i ((build c).val (center i)) := by
      apply (before_iff (build c) i).mpr
      change before i ((buildPerm c).symm (center i))
      rw [he, before_code, ha]
    simp only [read, if_pos hb]
    change (buildPerm c).symm (center i) = _
    exact he

private theorem card_left (t : ℕ) :
    Fintype.card {v : Vertex (t+2) // allowed (center 0) v} = 4 := by
  let i : Fin (t+2) := ⟨1, by omega⟩
  have h : Finset.univ.filter (fun v : Vertex (t+2) => allowed (center 0) v) =
      {(1,0), (0,0), (2,0), (2,i)} := by
    ext ⟨r,c⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton, allowed, center, i, Prod.mk.injEq, Fin.ext_iff, Fin.val_zero, show (1 : Fin 3).val = 1 by rfl, show (2 : Fin 3).val = 2 by rfl]
    omega
  rw [Fintype.card_subtype, h]
  simp [i, Fin.ext_iff]

private theorem card_right (t : ℕ) :
    Fintype.card {v : Vertex (t+2) // allowed (center (Fin.last t).succ) v} = 4 := by
  let i := (Fin.last t).succ
  let l := (Fin.last t).castSucc
  have h : Finset.univ.filter (fun v : Vertex (t+2) => allowed (center i) v) =
      {(1,i), (0,i), (2,i), (0,l)} := by
    ext ⟨r,c⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton, allowed, center, i, l, Prod.mk.injEq, Fin.ext_iff, Fin.val_succ, Fin.val_castSucc, Fin.val_last, Fin.val_zero, show (1 : Fin 3).val = 1 by rfl, show (2 : Fin 3).val = 2 by rfl]
    omega
  rw [Fintype.card_subtype, h]
  simp [i,l,Fin.ext_iff]

private theorem card_inner {t : ℕ} (j : Fin t) :
    Fintype.card {v : Vertex (t+2) // allowed (center j.castSucc.succ) v} = 5 := by
  let i := j.castSucc.succ
  let l := j.castSucc.castSucc
  let r := j.succ.succ
  have h : Finset.univ.filter (fun v : Vertex (t+2) => allowed (center i) v) =
      {(1,i), (0,i), (2,i), (0,l), (2,r)} := by
    ext ⟨q,c⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton, allowed, center, i, l, r, Prod.mk.injEq, Fin.ext_iff, Fin.val_succ, Fin.val_castSucc, Fin.val_zero, show (1 : Fin 3).val = 1 by rfl, show (2 : Fin 3).val = 2 by rfl]
    omega
  rw [Fintype.card_subtype, h]
  simp [i,l,r,Fin.ext_iff]

theorem code_card {m : ℕ} (hm : 2 ≤ m) : Nat.card (Code m) = 16 * 5^(m-2) := by
  obtain ⟨t, rfl⟩ : ∃ t, m = t+2 := ⟨m-2, by omega⟩
  rw [Nat.card_eq_fintype_card, Fintype.card_pi, Fin.prod_univ_succ, Fin.prod_univ_castSucc]
  simp_rw [card_inner]
  rw [card_left,card_right]
  simp
  ring

theorem chain_one : Nat.card (Legal 1) = 3 := by
  rw [Nat.card_eq_fintype_card]
  decide

theorem chain_card (m : ℕ) (hm : 2 ≤ m) : Nat.card (Legal m) = 16 * 5^(m-2) := by
  let e : Legal m ≃ Code m := Equiv.ofBijective (@read m)
    ⟨read_injective, fun c => ⟨build c, read_build c⟩⟩
  exact (Nat.card_congr e).trans (code_card hm)

end OMA.ChainPerms

namespace OMA.S_oeis_a264273

def splitColumns (n : ℕ) : Cell n ≃
    OMA.ChainPerms.Vertex ((n+2)/2) ⊕ OMA.ChainPerms.Vertex ((n+1)/2) where
  toFun x := if hp : x.2.val % 2 = 0 then
    .inl (x.1, ⟨x.2.val / 2, by have := x.2.isLt; omega⟩)
    else .inr (x.1, ⟨x.2.val / 2, by have := x.2.isLt; omega⟩)
  invFun
    | .inl x => (x.1, ⟨2*x.2.val, by have := x.2.isLt; omega⟩)
    | .inr x => (x.1, ⟨2*x.2.val+1, by have := x.2.isLt; omega⟩)
  left_inv x := by
    rcases x with ⟨r,c⟩
    dsimp only
    by_cases hc : c.val % 2 = 0 <;> simp [hc, Prod.mk.injEq, Fin.ext_iff] <;> omega
  right_inv x := by
    rcases x with ⟨r,c⟩ | ⟨r,c⟩
    · dsimp only
      rw [dif_pos (by omega)]
      congr 2
      apply Fin.ext
      dsimp
      omega
    · dsimp only
      rw [dif_neg (by omega)]
      congr 2
      apply Fin.ext
      dsimp
      omega

theorem splitColumns_rel (n : ℕ) (u v : Cell n) :
    allowed u v ↔ OMA.PermBlocks.sumRel OMA.ChainPerms.allowed OMA.ChainPerms.allowed
      (splitColumns n u) (splitColumns n v) := by
  rcases u with ⟨r,c⟩
  rcases v with ⟨s,d⟩
  by_cases hc : c.val % 2 = 0 <;> by_cases hd : d.val % 2 = 0 <;>
    simp [splitColumns, hc, hd, allowed, OMA.PermBlocks.sumRel, OMA.ChainPerms.allowed,
      Prod.mk.injEq, Fin.ext_iff] <;> omega

open PowerSeries

theorem formulas_of_chain_counts (a h : ℕ → ℕ)
    (hs : ∀ n, a n = h ((n+2)/2) * h ((n+1)/2)) (h₁ : h 1 = 3)
    (hc : ∀ m, 2 ≤ m → h m = 16 * 5^(m-2)) :
    (PowerSeries.mk (fun n => if n = 0 then (0 : ℤ) else (a n : ℤ)) *
      (1 - 5 * X) = X * (9 + 3 * X + 16 * X ^ 2)) ∧
    (∀ n : ℕ, 2 < n → a n = 256 * 5 ^ (n - 3)) := by
  have base1 : a 1 = 9 := by simpa [h₁] using hs 1
  have h₂ : h 2 = 16 := by simpa using hc 2 (by decide)
  have base2 : a 2 = 48 := by simpa [h₁, h₂] using hs 2
  have form (n : ℕ) (hn : 2 < n) : a n = 256 * 5 ^ (n - 3) := by
    rw [hs, hc _ (by omega), hc _ (by omega)]
    have he : ((n+2)/2-2) + ((n+1)/2-2) = n-3 := by omega
    rw [← he, pow_add]
    ring
  refine ⟨?_, form⟩
  let F := PowerSeries.mk (fun n => if n = 0 then (0 : ℤ) else (a n : ℤ))
  change F * (1 - 5 * X) = _
  have hl : F * (1 - 5*X) = F - 5 • (F*X^1) := by simp only [nsmul_eq_mul]; ring
  have hr : (X*(9+3*X+16*X^2) : PowerSeries ℤ) = 9 • X^1 + 3 • X^2 + 16 • (X^3 : PowerSeries ℤ) := by
    simp only [nsmul_eq_mul]; ring
  rw [hl, hr]
  ext n
  simp only [map_add, map_sub, map_nsmul, coeff_mul_X_pow', coeff_X_pow, F, coeff_mk]
  by_cases hn : n ≤ 3
  · interval_cases n <;> norm_num [base1, base2, form 3 (by decide)]
  · have hcn : 2 < n := by omega
    have hcp : 2 < n-1 := by omega
    have hp : n-3 = (n-1-3)+1 := by omega
    simp [show 1 ≤ n by omega, show n ≠ 0 by omega, show n-1 ≠ 0 by omega,
      show n ≠ 1 by omega, show n ≠ 2 by omega, show n ≠ 3 by omega,
      form n hcn, form (n-1) hcp, hp, pow_succ]
    ring

theorem formulas_of_chain_card
    (one : Nat.card (OMA.ChainPerms.Legal 1) = 3)
    (more : ∀ m, 2 ≤ m → Nat.card (OMA.ChainPerms.Legal m) = 16 * 5^(m-2)) :
    type_of% @_root_.OMA.S_oeis_a264273.main := by
  apply formulas_of_chain_counts a (fun m => Nat.card (OMA.ChainPerms.Legal m)) _ one more
  intro n
  exact OMA.PermBlocks.card_transport_split (splitColumns n) (@allowed n)
    OMA.ChainPerms.allowed OMA.ChainPerms.allowed (splitColumns_rel n)

end OMA.S_oeis_a264273

theorem OMA.solution : type_of% @OMA.S_oeis_a264273.main := by
  exact OMA.S_oeis_a264273.formulas_of_chain_card OMA.ChainPerms.chain_one OMA.ChainPerms.chain_card
