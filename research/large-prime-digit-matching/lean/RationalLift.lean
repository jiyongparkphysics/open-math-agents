import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Finset.Disjoint
import Mathlib.Data.Finset.Card
import Mathlib.Data.Nat.Dist
import Mathlib.Tactic.NormNum.Prime

namespace RationalSparse

abbrev Row := ℕ × ℕ

def val (p : ℕ) [Fact p.Prime] (x : Row) : ZMod p := (x.1 : ZMod p) / (x.2 : ZMod p)

def diff (x y : Row) := Nat.dist (x.1*y.2) (y.1*x.2)

def separated (q : ℕ) (xs ys : List Row) : Bool :=
  xs.all fun x => ys.all fun y => (diff x y).gcd q == 1

def apart (q : ℕ) : List (List Row) → Bool
  | [] => true
  | x::xs => (xs.all (separated q x)) && apart q xs

private theorem dist_dvd {p a b : ℕ} (eq : a ≡ b [MOD p]) : p ∣ Nat.dist a b := by
  rcases le_total a b with h|h
  · simpa [Nat.dist,Nat.sub_eq_zero_of_le h] using (Nat.modEq_iff_dvd' h).mp eq
  · simpa [Nat.dist,Nat.sub_eq_zero_of_le h] using (Nat.modEq_iff_dvd' h).mp eq.symm

theorem val_ne {p q : ℕ} [hp : Fact p.Prime] (hdiv : p ∣ q) {x y : Row}
    (hx : (x.2 : ZMod p) ≠ 0) (hy : (y.2 : ZMod p) ≠ 0) (hcop : (diff x y).gcd q = 1) :
    val p x ≠ val p y := by
  intro eq
  have cross := (div_eq_div_iff hx hy).mp eq
  have modEq : x.1*y.2 ≡ y.1*x.2 [MOD p] :=
    (ZMod.natCast_eq_natCast_iff ..).mp (by simpa [Nat.cast_mul,mul_comm] using cross)
  have bad : p ∣ (diff x y).gcd q := Nat.dvd_gcd (dist_dvd modEq) hdiv
  exact hp.out.not_dvd_one (hcop ▸ bad)

def denominatorOK (p : ℕ) (xs : List Row) : Prop := ∀ x ∈ xs, (x.2 : ZMod p) ≠ 0

def images (p : ℕ) [Fact p.Prime] (xs : List Row) := (xs.map (val p)).toFinset

private theorem map_apart {p q : ℕ} [Fact p.Prime] (hdiv : p ∣ q) (groups : List (List Row))
    (hden : ∀ xs ∈ groups, denominatorOK p xs) (h : apart q groups = true) :
    (groups.map (images p)).Pairwise Disjoint := by
  induction groups with
  | nil => simp
  | cons xs ss ih =>
    obtain ⟨hx,hs⟩ := Bool.and_eq_true_iff.mp h
    refine List.pairwise_cons.mpr ⟨?_, ih (fun ys hy => hden ys (List.mem_cons_of_mem _ hy)) hs⟩
    intro S hS
    obtain ⟨ys,hy,rfl⟩ := List.mem_map.mp hS
    intro T hTx hTy v hv
    obtain ⟨x,hxmem,hvx⟩ := List.mem_map.mp (List.mem_toFinset.mp (hTx hv))
    obtain ⟨y,hymem,hvy⟩ := List.mem_map.mp (List.mem_toFinset.mp (hTy hv))
    have hxy := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp hx ys hy) x hxmem) y hymem
    exact False.elim (val_ne hdiv (hden xs (by simp) x hxmem) (hden ys (List.mem_cons_of_mem _ hy) y hymem)
      (beq_iff_eq.mp hxy) (hvx.trans hvy.symm))

private theorem count_groups {K : Type*} [DecidableEq K] (groups : List (Finset K)) (R : Finset K)
    (dis : groups.Pairwise Disjoint) (hs : ∀ S ∈ groups, ∃ x ∈ S, x ∈ R) : groups.length ≤ R.card := by
  induction groups generalizing R with
  | nil => simp
  | cons S ss ih =>
    obtain ⟨x,hx,hR⟩ := hs S (by simp)
    have hh (T) (hT : T ∈ ss) : ∃ y ∈ T, y ∈ R.erase x := by
      obtain ⟨y,hy,hr⟩ := hs T (List.mem_cons_of_mem _ hT)
      exact ⟨y,hy,Finset.mem_erase.mpr ⟨fun h => Finset.disjoint_left.mp
        (List.pairwise_cons.mp dis |>.1 T hT) hx (h ▸ hy),hr⟩⟩
    have bound := ih (R.erase x) (List.pairwise_cons.mp dis).2 hh
    have hpos := Finset.card_pos.mpr (show R.Nonempty from ⟨x,hR⟩)
    rw [Finset.card_erase_of_mem hR] at bound
    simp only [List.length_cons]
    omega

theorem finite_cut {p q : ℕ} [Fact p.Prime] (hdiv : p ∣ q) (groups : List (List Row))
    (R : Finset (ZMod p)) (hden : ∀ xs ∈ groups, denominatorOK p xs)
    (hit : ∀ xs ∈ groups, ∃ x ∈ xs, val p x ∈ R) (h : apart q groups = true) : groups.length ≤ R.card := by
  have hh (S) (hS : S ∈ groups.map (images p)) : ∃ x ∈ S, x ∈ R := by
    obtain ⟨xs,hxs,rfl⟩ := List.mem_map.mp hS
    obtain ⟨x,hx,hr⟩ := hit xs hxs
    exact ⟨val p x,List.mem_toFinset.mpr (List.mem_map.mpr ⟨x,hx,rfl⟩),hr⟩
  simpa using count_groups _ R (map_apart hdiv groups hden h) hh

end RationalSparse
