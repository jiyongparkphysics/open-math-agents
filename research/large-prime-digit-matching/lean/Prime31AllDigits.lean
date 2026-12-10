import Mathlib.Data.Fin.SuccPred
import Mathlib.Data.Nat.Bitwise
import Mathlib.Order.Fin.Basic
import Mathlib.Tactic.Push
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic
import Mathlib.Data.Finset.Powerset
import Mathlib.Order.Interval.Finset.Nat

namespace Prime31Certificate

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 100000


namespace RankBridge

/-- Pascal recursion in the alphabet size and word length, with repetition allowed. -/
def grid {α : Type} (base : Nat → α) (empty : Nat → α) (join : Nat → Nat → α → α → α) :
    Nat → Nat → α
  | 0, k => base k
  | m+1, k => Nat.rec (empty (m+1))
    (fun j yes => join m j (grid base empty join m (j+1)) yes) k

def width := grid (fun k => if k = 0 then 1 else 0) (fun _ => 1) (fun _ _ a b => a + b)

def bit (i d : Nat) := grid (fun _ => 0) (fun _ => 0) (fun m k no yes =>
  let upper := if i = k then (if d = m then 2^(width (m+1) k) - 1 else 0) else yes
  no ||| (upper <<< width m (k+1)))

theorem width_empty (m : Nat) : width m 0 = 1 := by cases m <;> rfl

theorem width_step (m k : Nat) : width (m+1) (k+1) = width m (k+1) + width (m+1) k := rfl

theorem bit_step (i d m k : Nat) : bit i d (m+1) (k+1) =
    bit i d m (k+1) ||| ((if i = k then (if d = m then 2^(width (m+1) k) - 1 else 0)
      else bit i d (m+1) k) <<< width m (k+1)) := rfl

/-- Every weakly increasing tuple has a common index at which its rank-value bits are set.
The same index works at every rank, including for repeated values. -/
theorem contains : ∀ (m k : Nat) (a : Fin k → Nat), Monotone a → (∀ i, a i < m) →
    ∃ t < width m k, ∀ i, (bit i.val (a i) m k).testBit t = true := by
  intro m
  induction m with
  | zero =>
    rintro (_ | k) a ha hb
    · exact ⟨0, by decide, fun i => Fin.elim0 i⟩
    · exact ((Nat.not_lt_zero _) (hb 0)).elim
  | succ m im =>
    intro k
    induction k with
    | zero =>
      intro a ha hb
      exact ⟨0, by rw [width_empty]; decide, fun i => Fin.elim0 i⟩
    | succ k ik =>
      intro a ha hb
      by_cases hl : a (Fin.last k) < m
      · obtain ⟨t, ht, bits⟩ := im (k+1) a ha (fun i => lt_of_le_of_lt (ha (Fin.le_last i)) hl)
        refine ⟨t, by rw [width_step]; omega, ?_⟩
        intro i
        simp only [bit_step, Nat.testBit_or, bits i, Bool.true_or]
      · have last : a (Fin.last k) = m := by have := hb (Fin.last k); omega
        let b (i : Fin k) := a i.castSucc
        obtain ⟨t, ht, bits⟩ := ik b (fun _ _ hij => ha (Fin.castSucc_le_castSucc_iff.mpr hij))
          (fun i => hb i.castSucc)
        refine ⟨width m (k+1) + t, by rw [width_step]; omega, ?_⟩
        intro i
        rw [bit_step, Nat.testBit_or]
        apply Bool.or_eq_true_iff.mpr (Or.inr ?_)
        rw [Nat.testBit_shiftLeft]
        simp only [Nat.le_add_right, decide_true, Bool.true_and, Nat.add_sub_cancel_left]
        by_cases hi : i.val = k
        · have he : i = Fin.last k := Fin.ext hi
          simp [he, last, Nat.testBit_two_pow_sub_one, ht]
        · let j : Fin k := ⟨i.val, by have := i.isLt; omega⟩
          have hji : j.castSucc = i := Fin.ext rfl
          simpa only [hi, if_false, b, hji] using bits j


def unionBits {α} (xs : List α) (f : α → Nat) : Nat := xs.foldr (fun x rest => f x ||| rest) 0

theorem union_bit {α} {t : Nat} {f : α → Nat} {x : α} {xs : List α}
    (hx : x ∈ xs) (h : (f x).testBit t = true) : (unionBits xs f).testBit t = true := by
  induction xs with
  | nil => simp at hx
  | cons a xs ih =>
    rw [show unionBits (a :: xs) f = f a ||| unionBits xs f by rfl, Nat.testBit_or]
    rcases List.mem_cons.mp hx with rfl | hx
    · simp [h]
    · simp [ih hx]

def intersectBits {α} (xs : List α) (f : α → Nat) (initial : Nat) : Nat :=
  xs.foldr (fun x rest => f x &&& rest) initial

theorem intersection_bit {α} {t initial : Nat} {f : α → Nat} {xs : List α}
    (start : initial.testBit t = true) (hits : ∀ x ∈ xs, (f x).testBit t = true) :
    (intersectBits xs f initial).testBit t = true := by
  induction xs with
  | nil => exact start
  | cons a xs ih =>
    rw [show intersectBits (a :: xs) f initial = f a &&& intersectBits xs f initial by rfl,
      Nat.testBit_and, hits a (by simp), ih (fun x h => hits x (by simp [h]))]
    rfl
end RankBridge


namespace RankBridge

def scanRev {α : Type} (first : α) (step : Nat → α → α) : Nat → List α
  | 0 => [first]
  | n+1 => let previous := scanRev first step n
           step n (previous.getD 0 first) :: previous

theorem get_scan {α : Type} (first fallback : α) (step : Nat → α → α) (k i : Nat) (hi : i ≤ k) :
    (scanRev first step k).getD (k-i) fallback = Nat.rec first step i := by
  induction k generalizing i with
  | zero =>
    have eq : i = 0 := by omega
    subst i
    rfl
  | succ k ih =>
    by_cases eq : i = k+1
    · subst i
      rw [Nat.sub_self, scanRev, List.getD_cons_zero]
      have pred := ih k (Nat.le_refl k)
      rw [Nat.sub_self] at pred
      have head (x y : α) : (scanRev first step k).getD 0 x = (scanRev first step k).getD 0 y := by
        cases k <;> rfl
      rw [head first fallback, pred]
    · have hj : i ≤ k := by omega
      rw [show k+1-i=(k-i)+1 by omega, scanRev, List.getD_cons_succ, ih i hj]

def memo {α : Type} (base empty : Nat → α) (join : Nat → Nat → α → α → α) (K : Nat) :
    Nat → List α
  | 0 => scanRev (base 0) (fun j _ => base (j+1)) K
  | m+1 => let prev := memo base empty join K m
           scanRev (empty (m+1)) (fun j y => join m j (prev.getD (K-(j+1)) (base 0)) y) K

theorem read_memo {α : Type} (base empty : Nat → α) (join : Nat → Nat → α → α → α)
    (K m k : Nat) (hk : k ≤ K) :
    (memo base empty join K m).getD (K-k) (base 0) = grid base empty join m k := by
  induction m generalizing k with
  | zero =>
    rw [memo, get_scan _ _ _ _ _ hk]
    cases k <;> rfl
  | succ m ih =>
    rw [memo, get_scan _ _ _ _ _ hk]
    induction k with
    | zero => rfl
    | succ k ik =>
      change join m k _ _ = join m k _ _
      rw [ih _ hk, ik (by omega)]
      rfl

def fastWidth (m k : Nat) :=
  (memo (fun j => if j = 0 then 1 else 0) (fun _ => 1) (fun _ _ a b => a+b) k m).getD 0 1

theorem fastWidth_eq (m k : Nat) : fastWidth m k = width m k := by
  simpa [fastWidth, width] using read_memo (fun j => if j = 0 then 1 else 0) (fun _ => 1)
    (fun _ _ a b => a+b) k m k (le_refl k)

def fastBit (i d m k : Nat) : Nat :=
  (memo (fun _ => 0) (fun _ => 0) (fun mm j no yes =>
    let upper := if i=j then (if d=mm then 2^(fastWidth (mm+1) j)-1 else 0) else yes
    no ||| (upper <<< fastWidth mm (j+1))) k m).getD 0 0

theorem fastBit_eq (i d m k : Nat) : fastBit i d m k = bit i d m k := by
  simp only [fastBit, fastWidth_eq, bit]
  simpa only [Nat.sub_self] using read_memo (fun _ => 0) (fun _ => 0) (fun mm j no yes =>
    no ||| ((if i=j then (if d=mm then 2^(width (mm+1) j)-1 else 0) else yes) <<< width mm (j+1)))
    k m k (le_refl k)

end RankBridge


namespace Tiles
open RankBridge

structure Tile where
  w : Nat
  cols : List Nat

def base (n k : Nat) : Tile := ⟨if k=0 then 1 else 0, List.replicate n 0⟩
def empty (n _ : Nat) : Tile := ⟨1, List.replicate n 0⟩

def join (n rank m k : Nat) (no yes : Tile) : Tile :=
  let upper := if rank=k then (List.range n).map (fun d => if d=m then 2^yes.w-1 else 0)
    else yes.cols
  ⟨no.w+yes.w, no.cols.zipWith (fun a b => a ||| (b <<< no.w)) upper⟩

def make (n rank m k : Nat) : Tile :=
  (memo (base n) (empty n) (join n rank) k m).getD 0 (base n 0)

theorem spec (n rank m k : Nat) : (make n rank m k).w = width m k ∧
    ∀ d<n, (make n rank m k).cols[d]? = some (bit rank d m k) := by
  have tab := read_memo (base n) (empty n) (join n rank) k m k (le_refl k)
  change (make n rank m k).w = _ ∧ _
  simp only [make, Nat.sub_self] at tab ⊢
  rw [tab]
  clear tab
  induction m generalizing k with
  | zero =>
    constructor
    · rfl
    · intro d hd
      change (List.replicate n 0)[d]? = some 0
      simp [hd]
  | succ m ih =>
    induction k with
    | zero =>
      constructor
      · rfl
      · intro d hd
        change (List.replicate n 0)[d]? = some 0
        simp [hd]
    | succ k ik =>
      obtain ⟨lw, lv⟩ := ih (k+1)
      obtain ⟨rw', rv⟩ := ik
      let left := grid (base n) (empty n) (join n rank) m (k+1)
      let right := grid (base n) (empty n) (join n rank) (m+1) k
      change left.w = _ at lw
      change right.w = _ at rw'
      change ∀ d<n, left.cols[d]? = _ at lv
      change ∀ d<n, right.cols[d]? = _ at rv
      change (join n rank m k left right).w = _ ∧ ∀ d<n, (join n rank m k left right).cols[d]? = _
      constructor
      · simp only [join, lw, rw', width_step]
      · intro d hd
        simp only [join, List.getElem?_zipWith, lv d hd, lw, rw', bit_step]
        by_cases eq : rank=k
        · simp [eq, hd]
        · simp [eq, rv d hd]

end Tiles


namespace ArrayCover
open RankBridge

def readA {α : Type} [Inhabited α] (a : Array α) (i : Nat) := (a[i]?).getD default

def values {α : Type} (n : Nat) (f : Nat → α) := ((List.range n).map f).toArray

theorem read_values {α : Type} [Inhabited α] (n i : Nat) (f : Nat → α) (hi : i<n) :
    readA (values n f) i = f i := by simp [readA, values, hi]

def pairs (h : Nat) := (List.range h).flatMap (fun j => (List.range j).map (fun i => (i,j)))

def pairTable (n m : Nat) (a b : Array Nat) : Array Nat := values n (fun d =>
  unionBits (List.range m) (fun r => readA a r &&& readA b ((r+d)%n)))

def tables (n m h : Nat) (p : Nat → Nat → Nat) :=
  let bank := values h (fun i => values m (p i))
  (pairs h).map (fun ⟨i,j⟩ => ((i,j),pairTable n m (readA bank i) (readA bank j)))

def collision (n : Nat) (cache : List ((Nat×Nat)×Array Nat)) (raw : List Nat) :=
  let ord := raw.toArray
  unionBits cache (fun ⟨⟨i,j⟩, hits⟩ => readA hits ((readA ord i + n - readA ord j)%n))

def check (n m h width : Nat) (p : Nat → Nat → Nat) (ws : List (List Nat)) :=
  let cache := tables n m h p
  intersectBits ws (collision n cache) (2^width-1)

private theorem shift {n x y a b : Nat} (hy : y < n) (hb : b < n)
    (he : (x+a)%n = (y+b)%n) : (x+(a+n-b)%n)%n = y := by
  have hh := congrArg (fun z => (z+(n-b))%n) he
  simp only [Nat.mod_add_mod] at hh
  rw [show x+a+(n-b) = x+(a+n-b) by omega, show y+b+(n-b) = y+n by omega,
    Nat.add_mod_right, Nat.mod_eq_of_lt hy] at hh
  simpa only [Nat.add_mod_mod] using hh

def asFn {h : Nat} (w : List Nat) (i : Fin h) := readA w.toArray i.val

/-- The table of pairwise collisions rejects a permutation only when its sums coincide.
The same normalization index covers all coordinates of the tuple. -/
theorem sound {h n m width t : Nat} {p : Nat → Nat → Nat} {ws : List (List Nat)}
    {a : Fin h → Nat} (ht : t < width) (hm : m ≤ n) (ha : ∀ i, a i < m)
    (packed : ∀ i, (p i.val (a i)).testBit t = true)
    (digits : ∀ w ∈ ws, ∀ i : Fin h, asFn w i < n) (ok : check n m h width p ws = 0) :
    ∃ w ∈ ws, Function.Injective (fun i => (a i + asFn w i)%n) := by
  classical
  by_contra no
  have hits (w) (hw : w ∈ ws) : (collision n (tables n m h p) w).testBit t = true := by
    have fail : ¬ Function.Injective (fun i => (a i + asFn w i)%n) := fun hi => no ⟨w,hw,hi⟩
    unfold Function.Injective at fail
    push Not at fail
    obtain ⟨i,j,he,hne⟩ := fail
    have found (i j : Fin h) (ij : i<j) (eq : (a i+asFn w i)%n=(a j+asFn w j)%n) :
        (collision n (tables n m h p) w).testBit t = true := by
      have mem : (i.val,j.val) ∈ pairs h := List.mem_flatMap.mpr ⟨j.val, List.mem_range.mpr j.isLt,
        List.mem_map.mpr ⟨i.val, List.mem_range.mpr ij, rfl⟩⟩
      apply union_bit (List.mem_map_of_mem (f := fun (u : Nat×Nat) =>
        (u, pairTable n m (readA (values h (fun r => values m (p r))) u.1)
          (readA (values h (fun r => values m (p r))) u.2))) mem)
      dsimp only
      rw [read_values _ _ _ i.isLt, read_values _ _ _ j.isLt]
      let d := (asFn w i+n-asFn w j)%n
      change (readA (pairTable n m (values m (p i.val)) (values m (p j.val))) d).testBit t = true
      have dn : d<n := Nat.mod_lt _ (lt_of_le_of_lt (Nat.zero_le _) (digits w hw i))
      rw [pairTable, read_values _ _ _ dn]
      apply union_bit (List.mem_range.mpr (ha i))
      rw [shift ((ha j).trans_le hm) (digits w hw j) eq, read_values _ _ _ (ha i),
        read_values _ _ _ (ha j), Nat.testBit_and, packed i, packed j]
      rfl
    rcases lt_or_gt_of_ne hne with ij | ji
    · exact found i j ij he
    · exact found j i ji he.symm
  have all := intersection_bit (f := collision n (tables n m h p)) (xs := ws)
    (show (2^width-1).testBit t = true by simp [ht]) hits
  change (check n m h width p ws).testBit t = true at all
  simp [ok] at all

end ArrayCover


namespace QuotientGeneral
open RankBridge ArrayCover

def code (i d : Nat) := if i=0 then (if d=0 then 2^fastWidth 15 7-1 else 0) else
  (Tiles.make 15 (i-1) 15 7).cols.getD d 0

def clear (raw : List (List Nat)) := check 15 15 8 (fastWidth 15 7) code raw

def valid (digits : List Nat) (raw : List (List Nat)) := raw.all (fun w =>
  decide ((List.ofFn (asFn (h:=8) w)).Perm digits) &&
    (List.finRange 8).all fun i => decide (asFn w i < 15))

theorem normalized {digits : List Nat} {raw : List (List Nat)} (proper : valid digits raw = true)
    (checked : clear raw = 0) (a : Fin 8 → Nat) (hs : Monotone a) (first : a 0=0) (bounds : ∀ i, a i<15) :
    ∃ w : Fin 8 → Nat, (List.ofFn w).Perm digits ∧ Function.Injective (fun i => (a i+w i)%15) := by
  obtain ⟨t, ht, hf⟩ := contains 15 7 (fun i => a i.succ)
    (fun _ _ hij => hs (Fin.succ_le_succ_iff.mpr hij)) (fun i => bounds i.succ)
  have ht' : t < fastWidth 15 7 := by simpa [fastWidth_eq] using ht
  have packed (i : Fin 8) : (code i.val (a i)).testBit t = true := by
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [code, first, ht']
    · simp only [code, Fin.val_succ, Nat.succ_ne_zero, if_false, Nat.add_sub_cancel, List.getD]
      rw [(Tiles.spec 15 j.val 15 7).2 _ (bounds j.succ)]
      exact hf j
  have val (w) (hw : w ∈ raw) := Bool.and_eq_true_iff.mp (List.all_eq_true.mp proper w hw)
  have br (w) (hw : w ∈ raw) (i : Fin 8) : asFn w i < 15 :=
    of_decide_eq_true (List.all_eq_true.mp (val w hw).2 i (List.mem_finRange i))
  obtain ⟨w,hw,hits⟩ := sound ht' (le_refl 15) bounds packed br checked
  exact ⟨asFn w,of_decide_eq_true (val w hw).1,hits⟩

/-- Reducing exponents modulo 15 suffices for distinct products in the cyclic group of order 30. -/
theorem lift15 {low high : List Nat} (restore : Nat → Nat) (highDigits : (low.map restore).Perm high)
    (residue : ∀ d ∈ low, restore d % 15 = d)
    (sub : ∀ a : Fin 8 → Nat, Monotone a → a 0=0 → (∀ i,a i<15) →
      ∃ w : Fin 8 → Nat, (List.ofFn w).Perm low ∧ Function.Injective (fun i => (a i+w i)%15))
    (a : Fin 8 → Nat) (hz : a 0=0) :
    ∃ w : Fin 8 → Nat, (List.ofFn w).Perm high ∧ Function.Injective (fun i => (a i+w i)%30) := by
  classical
  let b (i : Fin 8) := a i % 15
  let σ := Tuple.sort b
  have hs : Monotone (b ∘ σ) := Tuple.monotone_sort b
  have z : (b ∘ σ) 0 = 0 := by
    have h := hs (Fin.zero_le (σ.symm 0))
    simpa [b, hz, Function.comp_def] using h
  obtain ⟨w, hw, good⟩ := sub _ hs z (fun i => Nat.mod_lt _ (by decide))
  have mem (i) : w i ∈ low := hw.mem_iff.mp (List.mem_ofFn.mpr ⟨i,rfl⟩)
  let lifted := restore ∘ w
  have mapped : (List.ofFn lifted).Perm high := by
    simpa [lifted] using (hw.map restore).trans highDigits
  refine ⟨lifted ∘ σ.symm, (Equiv.Perm.ofFn_comp_perm σ.symm lifted).trans mapped, ?_⟩
  intro i j eq
  apply σ.symm.injective
  apply good
  have h := congrArg (fun r => r%15) eq
  change ((a i + restore (w (σ.symm i))) % 30) % 15 = ((a j + restore (w (σ.symm j))) % 30) % 15 at h
  rw [Nat.mod_mod_of_dvd _ (show 15 ∣ 30 by decide), Nat.mod_mod_of_dvd _ (show 15 ∣ 30 by decide)] at h
  change ((a (σ (σ.symm i))%15 + w (σ.symm i)) % 15) = ((a (σ (σ.symm j))%15 + w (σ.symm j)) % 15)
  rw [σ.apply_symm_apply, σ.apply_symm_apply, Nat.mod_add_mod, Nat.mod_add_mod,
    ← residue _ (mem (σ.symm i)), ← residue _ (mem (σ.symm j)), Nat.add_mod_mod, Nat.add_mod_mod]
  exact h

end QuotientGeneral


namespace FieldAll31

private theorem represent : ∀ x : ZMod 31, x ≠ 0 → ∃ i : Fin 30, (3 : ZMod 31)^i.val = x := by
  decide +kernel

private theorem powers_injective : ∀ i j : Fin 30,
    (3 : ZMod 31)^i.val = (3 : ZMod 31)^j.val → i=j := by decide +kernel

private theorem add_mod : ∀ i j : Fin 30, (3 : ZMod 31)^((i.val+j.val)%30) =
    (3 : ZMod 31)^i.val * (3 : ZMod 31)^j.val := by decide +kernel

/-- A normalized matching for the eight logarithms implies an actual digit ordering
for every list of eight nonzero residues in the field, allowing repeated rows. -/
theorem lift {logs : List Nat} {digits : List (ZMod 31)} (bounded : ∀ x ∈ logs, x<30)
    (decode : (logs.map (fun d => (3 : ZMod 31)^d)).Perm digits) (solved : ∀ ex : Fin 8 → Nat, Monotone ex → ex 0=0 → (∀ i, ex i < 30) →
    ∃ w : Fin 8 → Nat, (List.ofFn w).Perm logs ∧ Function.Injective (fun i => (ex i+w i)%30))
    (a : Fin 8 → ZMod 31) (ha : ∀ i, a i ≠ 0) :
    ∃ f : Fin 8 → ZMod 31, (List.ofFn f).Perm digits ∧ Function.Injective (fun i => a i * f i) := by
  classical
  let _ : Fact (Nat.Prime 31) := ⟨by decide⟩
  let nz (i : Fin 8) : (a 0)⁻¹ * a i ≠ 0 := mul_ne_zero (inv_ne_zero (ha 0)) (ha i)
  let l (i : Fin 8) : Fin 30 := if i=0 then 0 else (represent _ (nz i)).choose
  have hl (i) : a i = a 0 * (3 : ZMod 31)^(l i).val := by
    by_cases eq : i=0
    · simp [eq, l]
    · simp only [l, if_neg eq, (represent _ (nz i)).choose_spec]
      simp [ha 0]
  let σ := Tuple.sort l
  let ex (i : Fin 8) := (l (σ i)).val
  have monotone : Monotone ex := Tuple.monotone_sort l
  have first : ex 0 = 0 := by
    have h := monotone (Fin.zero_le (σ.symm 0))
    simpa [ex, l] using h
  obtain ⟨w, hw, hi⟩ := solved ex monotone first (fun i => (l (σ i)).isLt)
  have wrange (i) : w i < 30 := by
    have member := hw.mem_iff.mp (List.mem_ofFn.mpr ⟨i, rfl⟩)
    exact bounded _ member
  let dig (i : Fin 8) := (3 : ZMod 31)^(w i)
  have hd : (List.ofFn dig).Perm digits := by
    simpa [dig, Function.comp_def] using (hw.map (fun d => (3 : ZMod 31)^d)).trans decode
  refine ⟨dig ∘ σ.symm, (Equiv.Perm.ofFn_comp_perm σ.symm dig).trans hd, ?_⟩
  have value (x) : a x * dig (σ.symm x) = a 0 * (3 : ZMod 31)^((ex (σ.symm x)+w (σ.symm x))%30) := by
    obtain ⟨r,rfl⟩ := σ.surjective x
    rw [Equiv.symm_apply_apply, hl (σ r), mul_assoc]
    exact congrArg (a 0 * ·) (add_mod (l (σ r)) ⟨w r, wrange r⟩).symm
  intro i j eq
  change a i * dig (σ.symm i) = a j * dig (σ.symm j) at eq
  rw [value, value] at eq
  have power := mul_left_cancel₀ (ha 0) eq
  apply σ.symm.injective
  apply hi
  exact congrArg Fin.val (powers_injective ⟨_, Nat.mod_lt _ (by decide)⟩
    ⟨_, Nat.mod_lt _ (by decide)⟩ power)

end FieldAll31


namespace Cases31
open QuotientGeneral

structure Case where
  digits : List Nat
  low : List Nat
  raw : List (List Nat)

/-- A digit-order witness uses eight base-16 digits, low position first. -/
def unpack : Nat → Nat → List Nat
  | 0, _ => []
  | k+1, x => x % 16 :: unpack k (x / 16)

def restore (d : Nat) := if d=3 then 18 else if d=5 then 20 else if d=9 then 24 else if d=10 then 25 else if d=13 then 28 else d

def consistent (c : Case) : Prop :=
  valid c.low c.raw = true ∧ c.low.all (fun d => decide (restore d % 15 = d)) = true ∧
  (c.low.map restore).all (fun x => decide (x<30)) = true ∧
  ((c.low.map restore).map (fun d => (3 : ZMod 31)^d)).Perm (c.digits.map (fun d => (d : ZMod 31))) ∧
  c.digits.Nodup ∧ c.digits.all (fun d => decide (d<31)) = true

instance (c : Case) : Decidable (consistent c) := by unfold consistent; infer_instance

private theorem back (l : List Nat) (hr : ∀ d∈l,d<31) :
    (l.map (fun d => (d : ZMod 31))).map ZMod.val = l := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    have hx := hr x (by simp)
    exact congrArg₂ List.cons ((ZMod.val_natCast 31 x).trans (Nat.mod_eq_of_lt hx))
      (ih (fun d hd => hr d (List.mem_cons_of_mem _ hd)))

theorem match_case (c : Case) (metadata : consistent c) (checked : clear c.raw = 0)
    (a : Fin 8 → ZMod 31) (ha : ∀ i, a i ≠ 0) :
    ∃ g : Fin 8 → c.digits.toFinset, Function.Injective g ∧
      Function.Injective (fun i => a i * ((g i).val : ZMod 31)) := by
  obtain ⟨proper,res,bounded,decode,nd,range⟩ := metadata
  have restore_ok d (hd : d ∈ c.low) := of_decide_eq_true (List.all_eq_true.mp res d hd)
  have high_ok d (hd : d ∈ c.low.map restore) := of_decide_eq_true (List.all_eq_true.mp bounded d hd)
  obtain ⟨f,pf,hf⟩ := FieldAll31.lift high_ok decode
    (fun x _ hz _ => lift15 restore (List.Perm.refl _) restore_ok (normalized proper checked) x hz) a ha
  have perm : (List.ofFn (fun i => (f i).val)).Perm c.digits := by
    have h := pf.map ZMod.val
    rw [back c.digits (fun d hd => of_decide_eq_true (List.all_eq_true.mp range d hd))] at h
    simpa [Function.comp_def] using h
  let g (i : Fin 8) : c.digits.toFinset := ⟨(f i).val,
    List.mem_toFinset.mpr (perm.mem_iff.mp (List.mem_ofFn.mpr ⟨i,rfl⟩))⟩
  have inj := List.nodup_ofFn.mp (perm.nodup_iff.mpr nd)
  refine ⟨g,fun _ _ he => inj (congrArg Subtype.val he), ?_⟩
  simpa [g] using hf

end Cases31




namespace DigitGroup0
open Cases31
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def items : List Case := [ ⟨[1,2,3,4,5,6,7,8],[0,1,3,5,9,10,12,13],([173882513,2443206083,1496386988,3373638413,3398767373,365994908,2503741658,1008536213,28166483,229414193,2840608028,974183573,2840796173,958224908,2421412298,2701941203,3552684368,165005873,2467153313,1007016473,224170778,319659098,272485013,3702084353,1371593363,420305978,282707363,2838564293,836407388,2698599473,3377517473,3519651923,361774508,3392524433,2908500368,891095753,2777797388,164829788,3389201813,1522736393] : List Nat).map (unpack 8)⟩,
⟨[1,2,3,4,5,6,7,9],[0,1,2,3,5,9,10,13],([705714643,3517515058,420305458,181572913,2740113808,2840797453,902959273,2637498913,2771520913,47847763,2905166608,2706430258,93573658,975770893,840798298,1345495513,973414873,3667210498,3584237968,2422024753,354463033,2719832323,1356411298,3532760368,3660681253,1394201098,975183253,2466583258,756716293,2446697218,3640894033,2467975888,3541697113,567881818,489329923,1028790688,3495564073,634497328,86678833,355478173,2634261013,621615673,2466914773] : List Nat).map (unpack 8)⟩]
theorem metadata : items.all (fun c => decide (consistent c)) = true := by decide +kernel
theorem checked : items.all (fun c => decide (QuotientGeneral.clear c.raw = 0)) = true := by decide +kernel
theorem verified (c : Case) (hc : c ∈ items) : consistent c ∧ QuotientGeneral.clear c.raw = 0 :=
  ⟨of_decide_eq_true (List.all_eq_true.mp metadata c hc), of_decide_eq_true (List.all_eq_true.mp checked c hc)⟩
end DigitGroup0



namespace DigitGroup1
open Cases31
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def items : List Case := [ ⟨[1,2,3,4,5,6,7,10],[0,1,3,5,9,10,13,14],([1570967710,274394425,815616430,836308645,1513220560,2437955290,1510183405,2500059610,961613530,3982099345,224017945,238735705,1357724305,1496444320,517640275,2735334685,2838830350,228500785,1511198425,2446696510,3929657680,514002325,3575186410,3500383825,974167525,2656084765,3926758705,3912343765,3541085845,492015850,2426786590,1352744605,245603665,2777682925,978379165,94248355,2835570205,3846017050,3785183395,32091475,238719445,988348885] : List Nat).map (unpack 8)⟩,
⟨[1,2,3,4,5,6,8,9],[0,1,2,3,5,9,10,12],([623971497,3308921097,328254762,2503131552,1388329617,479220642,207167907,839523477,549822777,1496449482,1553146017,2438185482,3315766032,171023442,975786252,2501971107,2450302257,705254172,281688402,3227161137,157036962,1362151977,1513106577,3390648912,835035657,1545709872,957688332,2840796192,29971242,891028137,2621067792,180697377,957484197,546648522,1368433602,839565657,479539722,202611282,1494420522,27499557] : List Nat).map (unpack 8)⟩]
theorem metadata : items.all (fun c => decide (consistent c)) = true := by decide +kernel
theorem checked : items.all (fun c => decide (QuotientGeneral.clear c.raw = 0)) = true := by decide +kernel
theorem verified (c : Case) (hc : c ∈ items) : consistent c ∧ QuotientGeneral.clear c.raw = 0 :=
  ⟨of_decide_eq_true (List.all_eq_true.mp metadata c hc), of_decide_eq_true (List.all_eq_true.mp checked c hc)⟩
end DigitGroup1



namespace DigitGroup2
open Cases31
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def items : List Case := [ ⟨[1,2,3,4,5,6,8,10],[0,1,3,5,9,10,12,14],([3273264789,2735283909,3969946929,1403063964,3281326314,245125914,3377662689,2421280314,1363067049,3398775054,451218579,1580863689,975068304,2838827244,1359909834,441491004,822914649,958290444,2690566449,516577539,2694132204,1494270894,2467359834,1053139209,281254629,3785998419,2783522844,2430968124,3375389214,820649109,3854674224,94256289,1008395664,833358174,283945299,2704329054,1405099689,2770209849,432344739,2735786469,1543707114] : List Nat).map (unpack 8)⟩,
⟨[1,2,3,4,5,6,9,10],[0,1,2,3,5,9,10,14],([302950739,2689853729,2471628974,3817951754,245977394,238688594,832702949,824839769,1393468049,3929117984,547967294,156446234,3909767969,2699399729,2468458064,1586575904,568938554,2501970659,238623269,2450414129,547446329,319482194,2447745794,513094154,568985939,3792343829,165847379,244658594,245584409,1045471769,3929612624,1376655779,3928330544,2770221344,1359556259,974774864,1495473674,445973294,2426748434,353035154] : List Nat).map (unpack 8)⟩]
theorem metadata : items.all (fun c => decide (consistent c)) = true := by decide +kernel
theorem checked : items.all (fun c => decide (QuotientGeneral.clear c.raw = 0)) = true := by decide +kernel
theorem verified (c : Case) (hc : c ∈ items) : consistent c ∧ QuotientGeneral.clear c.raw = 0 :=
  ⟨of_decide_eq_true (List.all_eq_true.mp metadata c hc), of_decide_eq_true (List.all_eq_true.mp checked c hc)⟩
end DigitGroup2



namespace DigitGroup3
open Cases31
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def items : List Case := [ ⟨[1,2,3,4,5,7,8,9],[0,1,2,3,5,9,12,13],([840698325,499733250,2501971260,64787745,1389564105,499487235,3247768530,538822995,3519632160,756847920,891358665,230889810,554292165,3523592505,281893170,1008832605,1405227165,554474835,3238892850,1563561105,472452435,835849365,3519255045,563873085,282314130,220811715,559746195,3442643205,1026300240,3542097045,2446668300,38919225,739627065,87203100,688673565,3696429330,3224490645,3308360205,3264271635,2637301020,567870300] : List Nat).map (unpack 8)⟩,
⟨[1,2,3,4,5,7,8,10],[0,1,3,5,9,12,13,14],([516133077,1394413212,2639462892,248059347,516999507,65853777,249321747,2430983217,3923055552,837406812,508615737,3281063637,2656293312,1547574672,364962717,3810266517,3960036657,3377476077,823056732,3986445057,2480214222,837666057,282680892,3553169502,1561073982,823052757,3502461417,3922920897,957681132,3372555837,223472787,94180332,831579612,3696332862,3273256197,1580801472,1591481232,2513693712,3459292437,507271437,3696434697,3734058432] : List Nat).map (unpack 8)⟩]
theorem metadata : items.all (fun c => decide (consistent c)) = true := by decide +kernel
theorem checked : items.all (fun c => decide (QuotientGeneral.clear c.raw = 0)) = true := by decide +kernel
theorem verified (c : Case) (hc : c ∈ items) : consistent c ∧ QuotientGeneral.clear c.raw = 0 :=
  ⟨of_decide_eq_true (List.all_eq_true.mp metadata c hc), of_decide_eq_true (List.all_eq_true.mp checked c hc)⟩
end DigitGroup3



namespace DigitGroup4
open Cases31
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def items : List Case := [ ⟨[1,2,3,4,5,7,9,10],[0,1,2,3,5,9,13,14],([319630997,3981546272,2503089677,238670357,1042403477,283352357,567889982,2651872562,3809532242,3922940432,421588307,1561563662,1580802512,1508057357,820597277,3643936997,891358877,1376841017,957373742,554603837,3541634642,282432482,233387297,3805877507,3985658657,3583062062,512774867,552195377,890299097,3814527497,1025107232,2469318992,221156177,3516010037,701563877,1346215457,221897237,353276882,97722857,3976536857,1368523757,1579274297,3576861152] : List Nat).map (unpack 8)⟩,
⟨[1,2,3,4,5,8,9,10],[0,1,2,3,5,9,12,14],([3243893536,3465761296,205070821,1392647881,2620543246,32070706,3792475411,839962201,2469139726,283363621,63052261,2503024846,3821179141,479535331,3922010416,891347401,3273196846,839653726,3845925136,1377373756,2451460291,204379411,424689196,470410546,302958931,98812441,96640561,154060081,1393737886,3241796896,2632265761,165811651,3223920211,739286611,1040994961,3264545086,957399646,319736146,2467058401,3224739346,3965268496,3911566096] : List Nat).map (unpack 8)⟩]
theorem metadata : items.all (fun c => decide (consistent c)) = true := by decide +kernel
theorem checked : items.all (fun c => decide (QuotientGeneral.clear c.raw = 0)) = true := by decide +kernel
theorem verified (c : Case) (hc : c ∈ items) : consistent c ∧ QuotientGeneral.clear c.raw = 0 :=
  ⟨of_decide_eq_true (List.all_eq_true.mp metadata c hc), of_decide_eq_true (List.all_eq_true.mp checked c hc)⟩
end DigitGroup4



namespace DigitGroup5
open Cases31
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def items : List Case := [ ⟨[1,2,3,4,6,7,8,9],[0,1,2,3,9,10,12,13],([438361235,840813065,1009389725,831574730,3375499805,2480062880,499779890,3272452385,2466372650,487244585,3392245805,2838503900,2737572305,2736905225,215626385,836509865,3502483745,3232312625,221030675,2727415100,282891050,281727635,164830370,210902435,2467078685,2435886380,3225080345,689781770,3493446170,430059740,497039810,3550658705,3231915410,210967970,3533451530,2735775170,29612585,2837566220,204579485,480432905,316449545,959191565] : List Nat).map (unpack 8)⟩,
⟨[1,2,3,4,6,7,8,10],[0,1,3,9,10,12,13,14],([3470430992,2735655197,1033965257,2637237482,2467221962,231356702,238922777,283957907,2836458947,249205532,3988826417,165797027,485337392,436855772,958204652,3666885662,1007726297,282782012,249340697,2889420062,517640387,3252236522,3553169582,2928923072,3986436362,2663451347,216612257,3810371852,2429170157,822987497,331410857,3282145517,3231521342,969543902,3253350617,249313697,2481721562,2904295742,3822852752,437181587,1025106092,3691657697,2688342302] : List Nat).map (unpack 8)⟩]
theorem metadata : items.all (fun c => decide (consistent c)) = true := by decide +kernel
theorem checked : items.all (fun c => decide (QuotientGeneral.clear c.raw = 0)) = true := by decide +kernel
theorem verified (c : Case) (hc : c ∈ items) : consistent c ∧ QuotientGeneral.clear c.raw = 0 :=
  ⟨of_decide_eq_true (List.all_eq_true.mp metadata c hc), of_decide_eq_true (List.all_eq_true.mp checked c hc)⟩
end DigitGroup5



namespace DigitGroup6
open Cases31
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def items : List Case := [ ⟨[1,2,3,4,6,7,9,10],[0,1,2,3,9,10,13,14],([2835554797,489729577,1026101422,154267042,506072377,568384057,688975267,2468408602,2476871917,3978990352,3550613737,2687310307,1053991177,279569197,552444307,60956377,2735775442,689844442,837419737,958521562,2702021602,983441677,2467355182,3929051857,3801206947,554609977,332532382,2736885997,3819803152,3523928857,65870377,2435901997,706646077,1053829537,2698588702,246256417,3666886177,3735625987,2693868862,3987280642,3912244522] : List Nat).map (unpack 8)⟩,
⟨[1,2,3,4,6,8,9,10],[0,1,2,3,9,10,12,14],([2430839841,2435902506,212767521,2747437326,773628051,283943571,3804277011,2686042926,2468417196,834677481,740200611,563145276,2719548396,3232314081,2654609676,63087081,3912371361,3458896176,3264286371,516490146,2620563726,547438281,2838376716,782840076,163832481,784996611,3281133216,3775703346,244522146,278717346,975243756,834838686,816636306,2929472016,1021419561,210954801,3264286266,2836141026,848305386,2931962256,782353161] : List Nat).map (unpack 8)⟩]
theorem metadata : items.all (fun c => decide (consistent c)) = true := by decide +kernel
theorem checked : items.all (fun c => decide (QuotientGeneral.clear c.raw = 0)) = true := by decide +kernel
theorem verified (c : Case) (hc : c ∈ items) : consistent c ∧ QuotientGeneral.clear c.raw = 0 :=
  ⟨of_decide_eq_true (List.all_eq_true.mp metadata c hc), of_decide_eq_true (List.all_eq_true.mp checked c hc)⟩
end DigitGroup6



namespace DigitGroup7
open Cases31
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def items : List Case := [ ⟨[1,2,3,4,7,8,9,10],[0,1,2,3,9,12,13,14],([3694723614,278805954,554617149,538893369,281908194,2450722524,552344979,3373466349,3225328929,247714449,334242009,3549565164,3640912929,691080924,3553503504,3375501549,839827869,840830409,3977888544,216873249,2634269409,2467179969,3788345394,3771975969,1008799389,3962737104,3465687309,554298684,2646810894,853417104,319678764,49124289,228473889,773655699,3805877004,2450375139,836948124,3989017089,3700625934,32319939,3439498209,3760046994,328262364,3521905449] : List Nat).map (unpack 8)⟩,
⟨[1,2,3,5,6,7,8,9],[0,1,2,5,9,10,12,13],([302893657,567918682,228338257,3502909717,747720877,756812437,3248870032,281712082,2620018957,228928537,2639929792,1512114652,766071052,3502856737,1344396457,2433600082,1553078797,211983637,2500988122,2437995682,3536460037,739286437,3391983952,207166762,279824722,365764777,1389478057,1355989417,3576302617,1545645457,3701101072,3495731737,221030737,1506941632,1495388362,282238117,432344362,3692407042,3235226257,1562159362,3305298202,153469402,3583101442,547183132] : List Nat).map (unpack 8)⟩]
theorem metadata : items.all (fun c => decide (consistent c)) = true := by decide +kernel
theorem checked : items.all (fun c => decide (QuotientGeneral.clear c.raw = 0)) = true := by decide +kernel
theorem verified (c : Case) (hc : c ∈ items) : consistent c ∧ QuotientGeneral.clear c.raw = 0 :=
  ⟨of_decide_eq_true (List.all_eq_true.mp metadata c hc), of_decide_eq_true (List.all_eq_true.mp checked c hc)⟩
end DigitGroup7



namespace DigitGroup8
open Cases31
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def items : List Case := [ ⟨[1,2,3,5,6,7,8,10],[0,1,5,9,10,12,13,14],([3784367194,3987063184,3402963214,1589747869,2769340909,248892049,3987296704,3986429344,2698634689,1357685209,3988888069,3244207369,1588402624,420402634,3394365709,3499908634,1373691049,2500914604,2770263184,2840646124,2886770269,1352539594,3667201054,3706360144,1503727324,499779934,2850118924,2891813134,1372637929,2431502869,3931180489,1352789449,2619188494,3701365264,3659305054,512806234,3926744209,2701745884,3454687489,3970243849,479222494,441511369,2618139934] : List Nat).map (unpack 8)⟩,
⟨[1,2,3,5,6,7,9,10],[0,1,2,5,9,10,13,14],([246239889,436596114,1561372974,438898269,3789198624,3855751824,1386225309,548280789,2905166094,1512114669,157209249,2500469229,2450445729,2929004754,1351753434,2501971434,487500114,99459609,274651689,772395429,2464488714,3515899554,552446229,86842089,3927806469,3784691754,705751389,249205329,2500907694,3529114089,756354729,636295434,2664800769,3987285264,245734674,517318944,3666937314,3529417104,245174949,2432851674,228922089] : List Nat).map (unpack 8)⟩]
theorem metadata : items.all (fun c => decide (consistent c)) = true := by decide +kernel
theorem checked : items.all (fun c => decide (QuotientGeneral.clear c.raw = 0)) = true := by decide +kernel
theorem verified (c : Case) (hc : c ∈ items) : consistent c ∧ QuotientGeneral.clear c.raw = 0 :=
  ⟨of_decide_eq_true (List.all_eq_true.mp metadata c hc), of_decide_eq_true (List.all_eq_true.mp checked c hc)⟩
end DigitGroup8



namespace DigitGroup9
open Cases31
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def items : List Case := [ ⟨[1,2,3,5,6,8,9,10],[0,1,2,5,9,10,12,14],([2501971118,247572773,2429178398,3969946913,470134418,3316525328,3935444048,1351753418,2769349058,3390657038,569020508,281732498,2929009088,248074913,1374464288,278840738,2697877793,621866153,1512098078,3787499858,207236753,784996688,2437991978,3265601033,3969011978,709893788,3970246928,2723742158,1524797888,29961818,1545670313,424731338,554363993,714166508,432940448,2699674913,739633418,2837561573,472820048,1361112233] : List Nat).map (unpack 8)⟩,
⟨[1,2,3,5,7,8,9,10],[0,1,2,5,9,12,13,14],([3528527081,302963861,284005676,2437999916,2463437036,3982238096,1495395776,2448251906,283942181,1357720721,1389432521,3502631201,3260125421,3978348821,3519619166,3576434846,3653571086,245114141,1376841161,504219986,2514619676,3243257561,3375255821,216650321,1376379356,227926721,1354931741,3805322321,552426521,622595801,3989393921,3504954401,2428837421,2636177861,3462207746,633458921,3373600466,98484881,166056386,22867346,3968926421,94167341,3910475981] : List Nat).map (unpack 8)⟩]
theorem metadata : items.all (fun c => decide (consistent c)) = true := by decide +kernel
theorem checked : items.all (fun c => decide (QuotientGeneral.clear c.raw = 0)) = true := by decide +kernel
theorem verified (c : Case) (hc : c ∈ items) : consistent c ∧ QuotientGeneral.clear c.raw = 0 :=
  ⟨of_decide_eq_true (List.all_eq_true.mp metadata c hc), of_decide_eq_true (List.all_eq_true.mp checked c hc)⟩
end DigitGroup9



namespace DigitGroup10
open Cases31
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def items : List Case := [ ⟨[1,2,3,6,7,8,9,10],[0,1,2,9,10,12,13,14],([2719018396,2445339346,283943641,3467190541,2837568526,564190921,3987478786,517640716,3236598226,3391688941,3700597006,2433670306,2718882961,3536759056,3962413456,487500946,3538012681,2451312346,2699926561,3373279981,706611676,3788100106,3387763216,3801141706,2627863021,765529756,2687344156,2849115361,246227356,548004316,563146156,747756046,2904145966,2646647326,48943561,2451423406,282773986,3265073386,3989375521,3667004446,3659120866,32352706,283286236,2899321321] : List Nat).map (unpack 8)⟩,
⟨[1,2,4,5,6,7,8,9],[0,2,3,5,9,10,12,13],([839764314,543015849,3394375059,64792914,1569923274,3660354819,3586173234,551327034,231286179,2690464044,2622685914,3265630269,224174739,1009386909,2502102444,3285866784,221030739,1523815104,765800649,2639503404,2838506949,2462079699,1405225434,3584167059,2467145154,163818834,3577397769,2744257749,2690394429,3701815584,2587213869,1493359674,207278739,211145274,1512246729,3533480709,3527000154,2637212754,3386089509,1494037164,853301769,2644708434] : List Nat).map (unpack 8)⟩]
theorem metadata : items.all (fun c => decide (consistent c)) = true := by decide +kernel
theorem checked : items.all (fun c => decide (QuotientGeneral.clear c.raw = 0)) = true := by decide +kernel
theorem verified (c : Case) (hc : c ∈ items) : consistent c ∧ QuotientGeneral.clear c.raw = 0 :=
  ⟨of_decide_eq_true (List.all_eq_true.mp metadata c hc), of_decide_eq_true (List.all_eq_true.mp checked c hc)⟩
end DigitGroup10



namespace DigitGroup11
open Cases31
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def items : List Case := [ ⟨[1,2,4,5,6,7,8,10],[0,3,5,9,10,12,13,14],([3980175621,1054643616,1591382796,815715786,1514016156,2735334876,2841525696,3700753326,1408044201,2769209661,249219411,3923532336,2699418771,2928872901,3502936926,3394300221,3502923321,2744911341,2623156446,3989154096,3691665726,2698223301,3375426141,3377662701,3660639381,3553251561,902875806,1357658841,3467236176,3852484041,2422055916,2637979296,988547541,2891181456,2500510701,3450426126,903928476,1406180046,65907141,180612501,156949731] : List Nat).map (unpack 8)⟩,
⟨[1,2,4,5,6,7,9,10],[0,2,3,5,9,10,13,14],([3980039456,1376598761,2912236046,3819249881,1587778061,2426748626,238737746,3533739491,1043139221,224306066,2771519981,816747821,3931755296,2737376981,552260501,3549564506,2771570846,958454366,2768843501,2503011026,2744182061,48878906,3979944101,543010361,550870586,3982111241,2513644046,1496329706,3915198506,2421353891,1495327706,3844934291,3803009171,2503876781,691983776,970301966,1587163661,3979976786,2586858206,3769195826,2737397006,2471669456] : List Nat).map (unpack 8)⟩]
theorem metadata : items.all (fun c => decide (consistent c)) = true := by decide +kernel
theorem checked : items.all (fun c => decide (QuotientGeneral.clear c.raw = 0)) = true := by decide +kernel
theorem verified (c : Case) (hc : c ∈ items) : consistent c ∧ QuotientGeneral.clear c.raw = 0 :=
  ⟨of_decide_eq_true (List.all_eq_true.mp metadata c hc), of_decide_eq_true (List.all_eq_true.mp checked c hc)⟩
end DigitGroup11



namespace DigitGroup12
open Cases31
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def items : List Case := [ ⟨[1,2,4,5,6,8,9,10],[0,2,3,5,9,10,12,14],([3970246960,3804926035,818565790,1043112085,99390250,2450283235,2699648050,2924712460,3383046190,1496451820,2656289290,1008773605,3232076590,978456220,211107490,782577865,2840789740,2735643685,3392757280,2732953660,248095570,2450441635,2502102250,2512579120,693309100,2888143075,2771574985,851503765,2419732165,3281017390,971358880,552380725,247834930,182623315,2895318610,3391708720,1510183660,1519399630,597558700,1017010720,782276035,1009389205] : List Nat).map (unpack 8)⟩,
⟨[1,2,4,5,7,8,9,10],[0,2,3,5,9,12,13,14],([3979985488,249313618,3308318098,1008785758,543085513,1385184988,2663726368,755943733,3696832048,785974723,206761273,3231006418,65903653,3235468003,552393043,3792554323,839707093,3981611203,3646098478,3523865683,1009323613,961679068,221011513,1357501378,1346121433,2636448748,3696430738,3258898768,3305759533,818816413,849219013,1407069193,2464531213,1395527113,3576704713,3458847493,630254803,1586639068,2418984403,3968914258,3922855363,2468679118,1036144798] : List Nat).map (unpack 8)⟩]
theorem metadata : items.all (fun c => decide (consistent c)) = true := by decide +kernel
theorem checked : items.all (fun c => decide (QuotientGeneral.clear c.raw = 0)) = true := by decide +kernel
theorem verified (c : Case) (hc : c ∈ items) : consistent c ∧ QuotientGeneral.clear c.raw = 0 :=
  ⟨of_decide_eq_true (List.all_eq_true.mp metadata c hc), of_decide_eq_true (List.all_eq_true.mp checked c hc)⟩
end DigitGroup12



namespace DigitGroup13
open Cases31
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def items : List Case := [ ⟨[1,2,4,6,7,8,9,10],[0,2,3,9,10,12,13,14],([2699286978,1036583598,688123308,552262803,2637340908,2933506848,3265325373,249205548,248359203,969018093,820849833,2905149123,975236253,547279818,705616323,718326078,3987288768,1054616208,2718866493,2921925948,3701641443,3459895968,2718821523,956493258,3493653033,227732538,717459693,781988013,3399299808,2453540298,3980004393,2732822748,819765993,2732142798,2750228748,3772551738,2469309708,2732187708,2429218098,853085868,3936170028,3235528233,3735235593] : List Nat).map (unpack 8)⟩,
⟨[1,2,5,6,7,8,9,10],[0,2,5,9,10,12,13,14],([3265306205,3372897005,3923100320,1355361965,3693128165,3667002830,1376705705,2636948750,2501962925,2699679170,3978936410,248892050,705617045,2769037805,2900971730,3700756130,755805845,3662856425,1579814345,3402967310,548328860,1543679705,3989152400,2619731360,3701841440,97701545,552446300,245125850,3656012480,2733228125,2687420885,248159570,1493969645,786192905,1510599980,1506815690,2731592030,212462930,1386278045,95235785,3374701070,163950290,2731105760,2905148645] : List Nat).map (unpack 8)⟩]
theorem metadata : items.all (fun c => decide (consistent c)) = true := by decide +kernel
theorem checked : items.all (fun c => decide (QuotientGeneral.clear c.raw = 0)) = true := by decide +kernel
theorem verified (c : Case) (hc : c ∈ items) : consistent c ∧ QuotientGeneral.clear c.raw = 0 :=
  ⟨of_decide_eq_true (List.all_eq_true.mp metadata c hc), of_decide_eq_true (List.all_eq_true.mp checked c hc)⟩
end DigitGroup13



namespace DigitGroup14
open Cases31
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def items : List Case := [ ⟨[1,3,4,5,6,7,8,9],[0,1,2,3,5,10,12,13],([3659907856,2706625036,741412261,899813596,3394441936,818554141,550619731,739288531,3701625616,204647701,3308921101,3693191251,490512901,3274547461,53330341,974261701,1362960586,3517131781,365968546,1356046876,2690464801,64756306,3265385776,2721123676,224174611,3542882821,3306412576,3260690701,3391438081,2736839701,1512124621,470131501,229385521,3661373776,204593701,3235094821,568068691,221628961,318950746,86233516,3441629701,64072741,2890936861,744149776] : List Nat).map (unpack 8)⟩,
⟨[1,3,4,5,6,7,8,10],[0,1,3,5,10,12,13,14],([87891658,2699416513,3701675278,3282109933,367895308,2735654173,2907902188,3989151793,2701942483,283944253,1371552493,3780172963,827387338,3979463173,3462009808,283991203,3248549203,1356057118,246242323,249341203,3694809118,97633258,3962675413,367201738,3659288638,517653763,3929067973,3553251598,3552682078,3584963008,2769173788,1590893248,3404059408,1589879053,3308383498,171303388,899731918,504220243,517623868,1560527338,475065043,2903265598] : List Nat).map (unpack 8)⟩]
theorem metadata : items.all (fun c => decide (consistent c)) = true := by decide +kernel
theorem checked : items.all (fun c => decide (QuotientGeneral.clear c.raw = 0)) = true := by decide +kernel
theorem verified (c : Case) (hc : c ∈ items) : consistent c ∧ QuotientGeneral.clear c.raw = 0 :=
  ⟨of_decide_eq_true (List.all_eq_true.mp metadata c hc), of_decide_eq_true (List.all_eq_true.mp checked c hc)⟩
end DigitGroup14



namespace DigitGroup15
open Cases31
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def items : List Case := [ ⟨[1,3,4,5,6,7,9,10],[0,1,2,3,5,10,13,14],([552227613,3576761058,2907909648,87170778,3811184853,758188773,551660853,3980005893,182833953,497176638,786051333,556854693,283794738,222209313,2922533328,1580049168,2735021778,183317793,1345449378,248846898,170807763,3523894833,3575309088,839783898,3517862403,3976876833,283982418,975298653,853648653,224017953,507355653,1386295533,822994218,2771398173,283825458,2705196498,1054482768,3511739178,756047523,2737118928,785752368,319738533,3500335443] : List Nat).map (unpack 8)⟩,
⟨[1,3,4,5,6,8,9,10],[0,1,2,3,5,10,12,14],([281404322,3404018192,2924683457,1514021312,818027237,204364337,240925217,2771521772,3258032357,367247882,849470732,2723275532,182787122,1043077637,851464622,321831077,3845923232,2702099762,773627987,211967537,1393609262,2770350542,2719018067,785011472,2768495297,1392689642,820793762,2770538177,568378682,3963232517,61746257,1376980682,2771455682,3819708437,204597797,3392229422,3459294497,2732929292,44426177,624562412,3389142497,448812002,1394612972] : List Nat).map (unpack 8)⟩]
theorem metadata : items.all (fun c => decide (consistent c)) = true := by decide +kernel
theorem checked : items.all (fun c => decide (QuotientGeneral.clear c.raw = 0)) = true := by decide +kernel
theorem verified (c : Case) (hc : c ∈ items) : consistent c ∧ QuotientGeneral.clear c.raw = 0 :=
  ⟨of_decide_eq_true (List.all_eq_true.mp metadata c hc), of_decide_eq_true (List.all_eq_true.mp checked c hc)⟩
end DigitGroup15



namespace DigitGroup16
open Cases31
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def items : List Case := [ ⟨[1,3,4,5,7,8,9,10],[0,1,2,3,5,12,13,14],([550592195,840880325,1580342720,3989123585,248758610,3575694110,367866380,840764510,3273986285,3962622545,3844932545,85906370,3982237745,623972060,1546723565,3978056450,202763570,3272418590,248337185,3241209170,889331420,3694268645,3535884515,283497410,636301760,569195525,902959340,516235475,1359211730,837626960,3543012800,1395396845,3691373105,475020590,3586335200,837144620,1028767790,588312005,3810378245,785388380,1053830225,1363018460,559680995,3792946640] : List Nat).map (unpack 8)⟩,
⟨[1,3,4,6,7,8,9,10],[0,1,2,3,10,12,13,14],([765661420,3392278765,517749250,3550604320,3256787155,2737708300,3282054685,3224036125,283824835,552418330,556854730,839834140,3973292560,3979090435,705752515,1043140810,3466673440,3810581665,3961336480,3535876270,183319585,839770570,2737574125,3272666530,2701389100,3389252125,480263890,517652530,248132050,839970250,3792755875,2886929965,1017237550,3507269170,3519259150,3449828065,1053957280,215671585,319696300,3492924130,758238880,3979477450,3510382090,3819032770,281689645,3978965440,2917933315] : List Nat).map (unpack 8)⟩]
theorem metadata : items.all (fun c => decide (consistent c)) = true := by decide +kernel
theorem checked : items.all (fun c => decide (QuotientGeneral.clear c.raw = 0)) = true := by decide +kernel
theorem verified (c : Case) (hc : c ∈ items) : consistent c ∧ QuotientGeneral.clear c.raw = 0 :=
  ⟨of_decide_eq_true (List.all_eq_true.mp metadata c hc), of_decide_eq_true (List.all_eq_true.mp checked c hc)⟩
end DigitGroup16



namespace DigitGroup17
open Cases31
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def items : List Case := [ ⟨[1,3,5,6,7,8,9,10],[0,1,2,5,10,12,13,14],([3976579617,3266203917,231363297,2719018332,249340497,1377635562,3533769957,3576434862,554617557,1352786652,472518237,3394364112,1359925962,515941842,1579946202,3989152272,567303882,3970247952,216682962,248173857,2690392557,3512394432,212753697,1543695777,3988955472,2921709837,2723159502,3986837772,3575564832,739905117,283821357,2702104002,3989447937,3224038677,3843739692,1391204877,3960855072,3939308037,233593377,622726362,504147282,2932157697] : List Nat).map (unpack 8)⟩,
⟨[1,4,5,6,7,8,9,10],[0,2,3,5,10,12,13,14],([3701801774,3528518714,3980174624,1395527084,1391279264,65887274,1590936224,2771521244,2689848044,3965528579,3272497874,3586368014,3227139629,3260679149,1564090574,839830874,2718295004,1563561194,2723212739,3394494989,3394490414,3662865344,2922235184,765791804,3939840704,3536138474,1512096749,3962952224,3986840624,785010749,2769214514,818783534,1034834444,3804564794,1577299244,3392275949,3305825234,47109539,1042340549,766393349,3809224154,1356514274,205151789,3928015709,49128389] : List Nat).map (unpack 8)⟩]
theorem metadata : items.all (fun c => decide (consistent c)) = true := by decide +kernel
theorem checked : items.all (fun c => decide (QuotientGeneral.clear c.raw = 0)) = true := by decide +kernel
theorem verified (c : Case) (hc : c ∈ items) : consistent c ∧ QuotientGeneral.clear c.raw = 0 :=
  ⟨of_decide_eq_true (List.all_eq_true.mp metadata c hc), of_decide_eq_true (List.all_eq_true.mp checked c hc)⟩
end DigitGroup17

namespace AllDigits31
open Cases31
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def items := (DigitGroup0.items ++ (DigitGroup1.items ++ (DigitGroup2.items ++ (DigitGroup3.items ++ (DigitGroup4.items ++ (DigitGroup5.items ++ (DigitGroup6.items ++ (DigitGroup7.items ++ (DigitGroup8.items ++ (DigitGroup9.items ++ (DigitGroup10.items ++ (DigitGroup11.items ++ (DigitGroup12.items ++ (DigitGroup13.items ++ (DigitGroup14.items ++ (DigitGroup15.items ++ (DigitGroup16.items ++ DigitGroup17.items)))))))))))))))))
def family : Finset (Finset Nat) := ((Finset.Icc 1 10).powersetCard 8).filter (fun s => 1∈s)
theorem represented : family ⊆ (items.map (fun c => c.digits.toFinset)).toFinset := by decide +kernel
private theorem joinChecked {l r : List Case}
    (left : ∀ c∈l, consistent c ∧ QuotientGeneral.clear c.raw = 0)
    (right : ∀ c∈r, consistent c ∧ QuotientGeneral.clear c.raw = 0) :
    ∀ c∈l++r, consistent c ∧ QuotientGeneral.clear c.raw = 0 :=
  fun c h => (List.mem_append.mp h).elim (left c) (right c)
theorem verified : ∀ c∈items, consistent c ∧ QuotientGeneral.clear c.raw = 0 :=
  (joinChecked DigitGroup0.verified (joinChecked DigitGroup1.verified (joinChecked DigitGroup2.verified (joinChecked DigitGroup3.verified (joinChecked DigitGroup4.verified (joinChecked DigitGroup5.verified (joinChecked DigitGroup6.verified (joinChecked DigitGroup7.verified (joinChecked DigitGroup8.verified (joinChecked DigitGroup9.verified (joinChecked DigitGroup10.verified (joinChecked DigitGroup11.verified (joinChecked DigitGroup12.verified (joinChecked DigitGroup13.verified (joinChecked DigitGroup14.verified (joinChecked DigitGroup15.verified (joinChecked DigitGroup16.verified DigitGroup17.verified)))))))))))))))))
theorem p31 (E : Finset Nat) (hE : E ⊆ Finset.Icc 1 10) (one : 1 ∈ E) (size : E.card = 8)
    (a : Fin 8 → ZMod 31) (ha : ∀ i, a i ≠ 0) :
    ∃ g : Fin 8 → E, Function.Injective g ∧ Function.Injective (fun i => a i * ((g i).val : ZMod 31)) := by
  have elig : E ∈ family := Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨hE, size⟩,one⟩
  obtain ⟨c, hc, eq⟩ := List.mem_map.mp (List.mem_toFinset.mp (represented elig))
  rw [← eq]
  exact match_case c (verified c hc).1 (verified c hc).2 a ha

#print axioms p31
end AllDigits31


end Prime31Certificate
