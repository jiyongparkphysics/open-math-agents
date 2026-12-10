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

namespace Prime37Certificate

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

def code (i d : Nat) := if i=0 then (if d=0 then 2^fastWidth 18 7-1 else 0) else
  (Tiles.make 18 (i-1) 18 7).cols.getD d 0

def clear (raw : List (List Nat)) := check 18 18 8 (fastWidth 18 7) code raw

def valid (digits : List Nat) (raw : List (List Nat)) := raw.all (fun w =>
  decide ((List.ofFn (asFn (h:=8) w)).Perm digits) &&
    (List.finRange 8).all fun i => decide (asFn w i < 18))

theorem normalized {digits : List Nat} {raw : List (List Nat)} (proper : valid digits raw = true)
    (checked : clear raw = 0) (a : Fin 8 → Nat) (hs : Monotone a) (first : a 0=0) (bounds : ∀ i, a i<18) :
    ∃ w : Fin 8 → Nat, (List.ofFn w).Perm digits ∧ Function.Injective (fun i => (a i+w i)%18) := by
  obtain ⟨t, ht, hf⟩ := contains 18 7 (fun i => a i.succ)
    (fun _ _ hij => hs (Fin.succ_le_succ_iff.mpr hij)) (fun i => bounds i.succ)
  have ht' : t < fastWidth 18 7 := by simpa [fastWidth_eq] using ht
  have packed (i : Fin 8) : (code i.val (a i)).testBit t = true := by
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [code, first, ht']
    · simp only [code, Fin.val_succ, Nat.succ_ne_zero, if_false, Nat.add_sub_cancel, List.getD]
      rw [(Tiles.spec 18 j.val 18 7).2 _ (bounds j.succ)]
      exact hf j
  have val (w) (hw : w ∈ raw) := Bool.and_eq_true_iff.mp (List.all_eq_true.mp proper w hw)
  have br (w) (hw : w ∈ raw) (i : Fin 8) : asFn w i < 18 :=
    of_decide_eq_true (List.all_eq_true.mp (val w hw).2 i (List.mem_finRange i))
  obtain ⟨w,hw,hits⟩ := sound ht' (le_refl 18) bounds packed br checked
  exact ⟨asFn w,of_decide_eq_true (val w hw).1,hits⟩

/-- Reducing exponents modulo 18 suffices for distinct products in the cyclic group of order 36. -/
theorem lift18 {low high : List Nat} (restore : Nat → Nat) (highDigits : (low.map restore).Perm high)
    (residue : ∀ d ∈ low, restore d % 18 = d)
    (sub : ∀ a : Fin 8 → Nat, Monotone a → a 0=0 → (∀ i,a i<18) →
      ∃ w : Fin 8 → Nat, (List.ofFn w).Perm low ∧ Function.Injective (fun i => (a i+w i)%18))
    (a : Fin 8 → Nat) (hz : a 0=0) :
    ∃ w : Fin 8 → Nat, (List.ofFn w).Perm high ∧ Function.Injective (fun i => (a i+w i)%36) := by
  classical
  let b (i : Fin 8) := a i % 18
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
  have h := congrArg (fun r => r%18) eq
  change ((a i + restore (w (σ.symm i))) % 36) % 18 = ((a j + restore (w (σ.symm j))) % 36) % 18 at h
  rw [Nat.mod_mod_of_dvd _ (show 18 ∣ 36 by decide), Nat.mod_mod_of_dvd _ (show 18 ∣ 36 by decide)] at h
  change ((a (σ (σ.symm i))%18 + w (σ.symm i)) % 18) = ((a (σ (σ.symm j))%18 + w (σ.symm j)) % 18)
  rw [σ.apply_symm_apply, σ.apply_symm_apply, Nat.mod_add_mod, Nat.mod_add_mod,
    ← residue _ (mem (σ.symm i)), ← residue _ (mem (σ.symm j)), Nat.add_mod_mod, Nat.add_mod_mod]
  exact h

end QuotientGeneral


namespace FieldAll37

private theorem represent : ∀ x : ZMod 37, x ≠ 0 → ∃ i : Fin 36, (2 : ZMod 37)^i.val = x := by
  decide +kernel

private theorem powers_injective : ∀ i j : Fin 36,
    (2 : ZMod 37)^i.val = (2 : ZMod 37)^j.val → i=j := by decide +kernel

private theorem add_mod : ∀ i j : Fin 36, (2 : ZMod 37)^((i.val+j.val)%36) =
    (2 : ZMod 37)^i.val * (2 : ZMod 37)^j.val := by decide +kernel

/-- A normalized matching for the eight logarithms implies an actual digit ordering
for every list of eight nonzero residues in the field, allowing repeated rows. -/
theorem lift {logs : List Nat} {digits : List (ZMod 37)} (bounded : ∀ x ∈ logs, x<36)
    (decode : (logs.map (fun d => (2 : ZMod 37)^d)).Perm digits) (solved : ∀ ex : Fin 8 → Nat, Monotone ex → ex 0=0 → (∀ i, ex i < 36) →
    ∃ w : Fin 8 → Nat, (List.ofFn w).Perm logs ∧ Function.Injective (fun i => (ex i+w i)%36))
    (a : Fin 8 → ZMod 37) (ha : ∀ i, a i ≠ 0) :
    ∃ f : Fin 8 → ZMod 37, (List.ofFn f).Perm digits ∧ Function.Injective (fun i => a i * f i) := by
  classical
  let _ : Fact (Nat.Prime 37) := ⟨by decide⟩
  let nz (i : Fin 8) : (a 0)⁻¹ * a i ≠ 0 := mul_ne_zero (inv_ne_zero (ha 0)) (ha i)
  let l (i : Fin 8) : Fin 36 := if i=0 then 0 else (represent _ (nz i)).choose
  have hl (i) : a i = a 0 * (2 : ZMod 37)^(l i).val := by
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
  have wrange (i) : w i < 36 := by
    have member := hw.mem_iff.mp (List.mem_ofFn.mpr ⟨i, rfl⟩)
    exact bounded _ member
  let dig (i : Fin 8) := (2 : ZMod 37)^(w i)
  have hd : (List.ofFn dig).Perm digits := by
    simpa [dig, Function.comp_def] using (hw.map (fun d => (2 : ZMod 37)^d)).trans decode
  refine ⟨dig ∘ σ.symm, (Equiv.Perm.ofFn_comp_perm σ.symm dig).trans hd, ?_⟩
  have value (x) : a x * dig (σ.symm x) = a 0 * (2 : ZMod 37)^((ex (σ.symm x)+w (σ.symm x))%36) := by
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

end FieldAll37


namespace Cases37
open QuotientGeneral

structure Case where
  digits : List Nat
  low : List Nat
  raw : List (List Nat)

/-- A digit-order witness uses eight base-32 digits, low position first. -/
def unpack : Nat → Nat → List Nat
  | 0, _ => []
  | k+1, x => x % 32 :: unpack k (x / 32)

def restore (d : Nat) := if d=5 then 23 else if d=6 then 24 else if d=8 then 26 else if d=9 then 27 else if d=14 then 32 else d

def consistent (c : Case) : Prop :=
  valid c.low c.raw = true ∧ c.low.all (fun d => decide (restore d % 18 = d)) = true ∧
  (c.low.map restore).all (fun x => decide (x<36)) = true ∧
  ((c.low.map restore).map (fun d => (2 : ZMod 37)^d)).Perm (c.digits.map (fun d => (d : ZMod 37))) ∧
  c.digits.Nodup ∧ c.digits.all (fun d => decide (d<37)) = true

instance (c : Case) : Decidable (consistent c) := by unfold consistent; infer_instance

private theorem back (l : List Nat) (hr : ∀ d∈l,d<37) :
    (l.map (fun d => (d : ZMod 37))).map ZMod.val = l := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    have hx := hr x (by simp)
    exact congrArg₂ List.cons ((ZMod.val_natCast 37 x).trans (Nat.mod_eq_of_lt hx))
      (ih (fun d hd => hr d (List.mem_cons_of_mem _ hd)))

theorem match_case (c : Case) (metadata : consistent c) (checked : clear c.raw = 0)
    (a : Fin 8 → ZMod 37) (ha : ∀ i, a i ≠ 0) :
    ∃ g : Fin 8 → c.digits.toFinset, Function.Injective g ∧
      Function.Injective (fun i => a i * ((g i).val : ZMod 37)) := by
  obtain ⟨proper,res,bounded,decode,nd,range⟩ := metadata
  have restore_ok d (hd : d ∈ c.low) := of_decide_eq_true (List.all_eq_true.mp res d hd)
  have high_ok d (hd : d ∈ c.low.map restore) := of_decide_eq_true (List.all_eq_true.mp bounded d hd)
  obtain ⟨f,pf,hf⟩ := FieldAll37.lift high_ok decode
    (fun x _ hz _ => lift18 restore (List.Perm.refl _) restore_ok (normalized proper checked) x hz) a ha
  have perm : (List.ofFn (fun i => (f i).val)).Perm c.digits := by
    have h := pf.map ZMod.val
    rw [back c.digits (fun d hd => of_decide_eq_true (List.all_eq_true.mp range d hd))] at h
    simpa [Function.comp_def] using h
  let g (i : Fin 8) : c.digits.toFinset := ⟨(f i).val,
    List.mem_toFinset.mpr (perm.mem_iff.mp (List.mem_ofFn.mpr ⟨i,rfl⟩))⟩
  have inj := List.nodup_ofFn.mp (perm.nodup_iff.mpr nd)
  refine ⟨g,fun _ _ he => inj (congrArg Subtype.val he), ?_⟩
  simpa [g] using hf

end Cases37




namespace DigitGroup0
open Cases37
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def items : List Case := [ ⟨[1,2,3,4,5,6,7,8],[0,1,2,3,5,8,9,14],([175061926345,317866477582,486508102664,278171517385,104167901353,310479621378,181565169678,70263283875,490809231392,77343433891,118418899201,175087494401,173955712270,173351733504,34837992521,277194310089,309347158177,83860947237,280349423625,15202297091,104623019080,317998563777,69964595496,71983104293,2626723941,2457900483,484531250210,43253923950,78651753923,309715962945,118385353760] : List Nat).map (unpack 8)⟩,
⟨[1,2,3,4,5,6,7,9],[0,1,2,5,8,9,14,16],([482420474018,74122279208,481214072872,486709166352,311419216325,552172796073,34906510594,8759853358,52018978818,17659331746,292533078048,555167529032,326691240000,86201599150,15336751265,43488650693,173988135369,324338450608,490775676416,34911553829,280297244686,558820786466,189450716416,39737297417,42964533538,274950570030,189282695176,564864750849,9712178256,551132006568,558647903310,498489951520] : List Nat).map (unpack 8)⟩]
theorem metadata : items.all (fun c => decide (consistent c)) = true := by decide +kernel
theorem checked : items.all (fun c => decide (QuotientGeneral.clear c.raw = 0)) = true := by decide +kernel
theorem verified (c : Case) (hc : c ∈ items) : consistent c ∧ QuotientGeneral.clear c.raw = 0 :=
  ⟨of_decide_eq_true (List.all_eq_true.mp metadata c hc), of_decide_eq_true (List.all_eq_true.mp checked c hc)⟩
end DigitGroup0



namespace DigitGroup1
open Cases37
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def items : List Case := [ ⟨[1,2,3,4,5,6,7,10],[0,1,2,5,6,8,9,14],([281325680929,78585533710,74559291654,173989175750,489832908064,483453605893,324446230592,186898489537,69002794025,490742120642,221368091656,317834037697,483494205477,5679154630,208320893992,173956072710,208474743241,43153111209,276431049792,311659893774,314688406720,6484857929,173954611494,315714117794,178275006722,211595591950,309440192962,489829860361,310487619598,15307277602,74097042470,172109142062] : List Nat).map (unpack 8)⟩,
⟨[1,2,3,4,5,6,8,9],[0,1,2,3,5,8,9,16],([44040364130,3491807401,39745489993,275048906793,104460255752,280551818256,120302343232,558516708416,311393682947,174492582920,317899967504,312492957858,172982599952,280348854560,78921244675,105277333509,5471512072,312494785029,77343495273,326688211041,39745521923,180455843329,3525361925,104698282277,558448551072,111736308005,34477450309,173412747272,34630800489,171869217840,5909028898,175557091362,280793024544] : List Nat).map (unpack 8)⟩]
theorem metadata : items.all (fun c => decide (consistent c)) = true := by decide +kernel
theorem checked : items.all (fun c => decide (QuotientGeneral.clear c.raw = 0)) = true := by decide +kernel
theorem verified (c : Case) (hc : c ∈ items) : consistent c ∧ QuotientGeneral.clear c.raw = 0 :=
  ⟨of_decide_eq_true (List.all_eq_true.mp metadata c hc), of_decide_eq_true (List.all_eq_true.mp checked c hc)⟩
end DigitGroup1



namespace DigitGroup2
open Cases37
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def items : List Case := [ ⟨[1,2,3,4,5,6,8,10],[0,1,2,3,5,6,8,9],([9934410849,8761149478,180491429056,69029894307,312662335493,40033591490,40807730248,173989170438,277333838880,105236404261,69027923048,44227892482,175093350696,209681817665,34668285090,5471765766,75171403011,275958240354,276155081829,281323669793,312534533126,281325700386,311587676163,274950458409,181537898691,111839020326,175324010536,317996600322,175026504962,109690552585,209413481634,39999185923,1244733734,215052551328,5471765704] : List Nat).map (unpack 8)⟩,
⟨[1,2,3,4,5,6,9,10],[0,1,2,5,6,8,9,16],([317900985392,8640567365,5412233286,69265982632,277226897697,70112248005,223514526729,17490446373,70339723525,314675044544,173947535622,173419010112,318031169024,277227782437,34544362758,75203876361,558548287561,309512454181,70338487493,9870327848,34905299106,75331272969,558547141925,276494975266,559623177376,281322620425,44308829248,206201700514,207536267440,70111994053,9938929701,284580579840,17256620069] : List Nat).map (unpack 8)⟩]
theorem metadata : items.all (fun c => decide (consistent c)) = true := by decide +kernel
theorem checked : items.all (fun c => decide (QuotientGeneral.clear c.raw = 0)) = true := by decide +kernel
theorem verified (c : Case) (hc : c ∈ items) : consistent c ∧ QuotientGeneral.clear c.raw = 0 :=
  ⟨of_decide_eq_true (List.all_eq_true.mp metadata c hc), of_decide_eq_true (List.all_eq_true.mp checked c hc)⟩
end DigitGroup2



namespace DigitGroup3
open Cases37
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def items : List Case := [ ⟨[1,2,3,4,5,7,8,9],[0,1,2,3,5,8,14,16],([486507840008,175290483214,482118995106,189060615200,292159951936,68904125896,172887220304,104704772256,277194227822,280313824782,15306145889,565061913664,104421918894,180928709057,5906741506,34902314056,77348307470,175088533776,550234035235,275968604258,290013090832,111837986894,189079488961,564863698083,171907791362,70271467696,15306163714,489676770368,186934101504,171916199182,77411661984,17356491841] : List Nat).map (unpack 8)⟩,
⟨[1,2,3,4,5,7,8,10],[0,1,2,3,5,6,8,14],([281423151557,105495335982,49562001603,105274939653,34838055107,69798928486,43156245582,49662853283,5471516934,74136617064,206197504098,70263248997,484333224966,281423283214,221464594464,40973173006,275353111617,69197726917,77316162723,206430049730,75203876291,77511950446,103255836710,34475350178,49467725829,173074222338,484325988357,289912591395,289983859713,489666217989,186870931554,280316885185] : List Nat).map (unpack 8)⟩]
theorem metadata : items.all (fun c => decide (consistent c)) = true := by decide +kernel
theorem checked : items.all (fun c => decide (QuotientGeneral.clear c.raw = 0)) = true := by decide +kernel
theorem verified (c : Case) (hc : c ∈ items) : consistent c ∧ QuotientGeneral.clear c.raw = 0 :=
  ⟨of_decide_eq_true (List.all_eq_true.mp metadata c hc), of_decide_eq_true (List.all_eq_true.mp checked c hc)⟩
end DigitGroup3



namespace DigitGroup4
open Cases37
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def items : List Case := [ ⟨[1,2,3,4,5,7,9,10],[0,1,2,5,6,8,14,16],([550039131201,5437405446,69810272453,276494989376,208356423688,173961053704,275354126849,6985025576,34569980078,208473735624,558821872672,555596645568,40972075278,551299586210,214816686606,74357676558,173955089614,187033985088,292231906318,173415675912,75195957509,212066567424,483457500678,558414116869,498258351106,482118680738,17463182405,69961269702,275958118914,556368410625,6478635182,221263691816] : List Nat).map (unpack 8)⟩,
⟨[1,2,3,4,5,8,9,10],[0,1,2,3,5,6,8,16],([111872606384,51746242819,105268658342,173963221089,105277298848,175290456112,211628859906,17384605857,109691568400,556270881824,207403106376,275420125249,175087558694,34564743330,17454763073,70330357923,189081584832,104438235333,69796896965,43117527235,277065416800,208476833288,72143093928,281392808976,6611386626,175103844358,171907825702,171839064323,3760391429,68924474629,214919284784,51749426178,550836019267] : List Nat).map (unpack 8)⟩]
theorem metadata : items.all (fun c => decide (consistent c)) = true := by decide +kernel
theorem checked : items.all (fun c => decide (QuotientGeneral.clear c.raw = 0)) = true := by decide +kernel
theorem verified (c : Case) (hc : c ∈ items) : consistent c ∧ QuotientGeneral.clear c.raw = 0 :=
  ⟨of_decide_eq_true (List.all_eq_true.mp metadata c hc), of_decide_eq_true (List.all_eq_true.mp checked c hc)⟩
end DigitGroup4



namespace DigitGroup5
open Cases37
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def items : List Case := [ ⟨[1,2,3,4,6,7,8,9],[0,1,2,3,8,9,14,16],([3525362120,484333076521,565093599233,489736438800,105697771824,312930993168,317895753838,69810305128,277565421857,312729436686,113281272064,278149539264,49502748744,277042275777,34837989680,105275466760,551308763234,84062276624,69038509102,481307993601,489729081353,52012812296,120569529358,118188179728,8658207022,558817905696,278101768481,292160831937,482415479296,550235112520,113214799880] : List Nat).map (unpack 8)⟩,
⟨[1,2,3,4,6,7,8,10],[0,1,2,3,6,8,9,14],([109589838120,490775710752,104162855174,317930537409,489837135904,75195949161,278166706217,37648540872,310580033634,309453758529,276156581897,221496018176,111872606510,207333303368,8691955906,221293839369,70266427400,281422144960,44227952910,105705047328,209461486848,77510837550,1384582338,483458589699,41118957826,315781816770,70103603310,8663797025,34469912782,489694628873,15109199907,77520273454,482414434400] : List Nat).map (unpack 8)⟩]
theorem metadata : items.all (fun c => decide (consistent c)) = true := by decide +kernel
theorem checked : items.all (fun c => decide (QuotientGeneral.clear c.raw = 0)) = true := by decide +kernel
theorem verified (c : Case) (hc : c ∈ items) : consistent c ∧ QuotientGeneral.clear c.raw = 0 :=
  ⟨of_decide_eq_true (List.all_eq_true.mp metadata c hc), of_decide_eq_true (List.all_eq_true.mp checked c hc)⟩
end DigitGroup5



namespace DigitGroup6
open Cases37
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def items : List Case := [ ⟨[1,2,3,4,6,7,9,10],[0,1,2,6,8,9,14,16],([44293963982,289977702913,51743490344,206703769641,565062992905,552105084200,77315752393,490768439312,34906323014,552214135814,490974775312,40819433762,275958415433,552186455232,488025137216,9934739502,324473716784,70338487750,208320897072,326619898306,551146233926,274959908905,69038708993,481321755713,69022990536,75212273960,483226288329,206201948430,17463059494,1392773326,289919942721,284609951760,565066073282,564991665160] : List Nat).map (unpack 8)⟩,
⟨[1,2,3,4,6,8,9,10],[0,1,2,3,6,8,9,16],([559624029192,104354810152,40819074120,214851421200,310328432738,77316228387,553280342208,326459657280,17389685025,9133171809,111745728720,71974790406,552213708995,315781024257,208577528112,277227782249,278139273730,105545505024,8794473993,550066296897,34664038504,113012377808,552206604291,317844556865,109605594368,34477482178,78423526408,105511950624,6510912003,37589883170,112208413702] : List Nat).map (unpack 8)⟩]
theorem metadata : items.all (fun c => decide (consistent c)) = true := by decide +kernel
theorem checked : items.all (fun c => decide (QuotientGeneral.clear c.raw = 0)) = true := by decide +kernel
theorem verified (c : Case) (hc : c ∈ items) : consistent c ∧ QuotientGeneral.clear c.raw = 0 :=
  ⟨of_decide_eq_true (List.all_eq_true.mp metadata c hc), of_decide_eq_true (List.all_eq_true.mp checked c hc)⟩
end DigitGroup6



namespace DigitGroup7
open Cases37
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def items : List Case := [ ⟨[1,2,3,4,7,8,9,10],[0,1,2,3,6,8,14,16],([278167486990,277032209454,565059979296,550031002689,75212267630,550838409314,17658219554,104423506126,8808138798,482219657408,105235547344,483234414787,17253729539,564997980257,36524466278,41347549198,77849461190,498487854086,553448939526,289977601537,70009228560,489729229840,75178752259,70011784200,484333076673,6559958472,34905198018,223374216640,482118582342,483453517827,207718975584,17382313416,109992478992,77782358032] : List Nat).map (unpack 8)⟩,
⟨[1,2,3,5,6,7,8,9],[0,1,3,5,8,9,14,16],([175070717184,10206066785,108482017576,555226702856,104455479470,490868843011,312500830382,559897807904,553260187941,326426068419,17463092385,564965674016,550839456872,486677153056,172344413473,120738448392,278116082734,314609763854,103550337192,280364098574,314875937294,482420984992,317995466798,309523023299,34839117928,17223039235,489727993349,172345041347,565061977097,278637230089,278147667456,120532809737] : List Nat).map (unpack 8)⟩]
theorem metadata : items.all (fun c => decide (consistent c)) = true := by decide +kernel
theorem checked : items.all (fun c => decide (QuotientGeneral.clear c.raw = 0)) = true := by decide +kernel
theorem verified (c : Case) (hc : c ∈ items) : consistent c ∧ QuotientGeneral.clear c.raw = 0 :=
  ⟨of_decide_eq_true (List.all_eq_true.mp metadata c hc), of_decide_eq_true (List.all_eq_true.mp checked c hc)⟩
end DigitGroup7



namespace DigitGroup8
open Cases37
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def items : List Case := [ ⟨[1,2,3,5,6,7,8,10],[0,1,3,5,6,8,9,14],([118154859526,44032005571,171914338497,315953810446,9779288225,6917563432,172973565190,280717727840,215993071872,317928444974,281354079689,40984651011,6619071593,40030705774,8792771877,175028770857,280286560558,324446296096,103362372805,484565876997,5846967489,487512645795,490974839813,8759223491,15342963873,37883230405,276156580009,206268997793,180858496193,215870505219,109824882944] : List Nat).map (unpack 8)⟩,
⟨[1,2,3,5,6,7,9,10],[0,1,5,6,8,9,14,16],([559702807584,490741963269,309781084321,481347246241,292264360225,51808352453,317866383886,556668326952,6746022062,206343026984,314613178414,482384822441,1392976069,187141494800,555441234112,489827771440,324476609025,558821844128,481247630593,211528721864,486708347088,186874601664,171841173798,310527923456,44239429808,276162951328,498524652552,318298554576,490968662177,498393424065,559629238446,280294857008,6913529353,281862931465] : List Nat).map (unpack 8)⟩]
theorem metadata : items.all (fun c => decide (consistent c)) = true := by decide +kernel
theorem checked : items.all (fun c => decide (QuotientGeneral.clear c.raw = 0)) = true := by decide +kernel
theorem verified (c : Case) (hc : c ∈ items) : consistent c ∧ QuotientGeneral.clear c.raw = 0 :=
  ⟨of_decide_eq_true (List.all_eq_true.mp metadata c hc), of_decide_eq_true (List.all_eq_true.mp checked c hc)⟩
end DigitGroup8



namespace DigitGroup9
open Cases37
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def items : List Case := [ ⟨[1,2,3,5,6,8,9,10],[0,1,3,5,6,8,9,16],([281325708336,315851055120,51850185733,555396137254,104162672837,209421615273,175054005448,189088924678,310596801539,555434940512,211560972393,175036990726,315719426144,556469883913,104699429126,314707550246,209917878432,209686921736,559623995653,292264444937,5671947784,17487365315,215827464449,8774588705,309414019169,8697414825,278105953569,310418350597,211535627568,1345623558,189183296800,558654129157,38123283464] : List Nat).map (unpack 8)⟩,
⟨[1,2,3,5,7,8,9,10],[0,1,3,5,6,8,14,16],([40970076616,17453594819,180490354894,484532327440,209548493256,221361766920,175037154566,173345350150,209925080078,481306034339,484464165384,206703857089,17650884771,215221437456,51755622563,276503369824,8792773744,482311938211,120475256064,112212350400,280249974830,172339175617,171916395974,51655147781,1552007365,564998078561,38051004613,498222763169,558447925408,189018873859,180391819472,482328286216,172887326824,17454695877,555172861960,180932250656,6915888168] : List Nat).map (unpack 8)⟩]
theorem metadata : items.all (fun c => decide (consistent c)) = true := by decide +kernel
theorem checked : items.all (fun c => decide (QuotientGeneral.clear c.raw = 0)) = true := by decide +kernel
theorem verified (c : Case) (hc : c ∈ items) : consistent c ∧ QuotientGeneral.clear c.raw = 0 :=
  ⟨of_decide_eq_true (List.all_eq_true.mp metadata c hc), of_decide_eq_true (List.all_eq_true.mp checked c hc)⟩
end DigitGroup9



namespace DigitGroup10
open Cases37
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def items : List Case := [ ⟨[1,2,3,6,7,8,9,10],[0,1,3,6,8,9,14,16],([113212921904,565098677440,9133144355,324539714576,17449821379,310326336003,103297778984,43167875374,209396901121,490800955585,104170043592,206430060846,214849077705,9069333552,564831453379,278116120865,113213915392,17659331779,112782746126,315728858368,118145688838,275429663841,565096580352,309783009729,316153020673,104623022598,317929504782,489931605008,292530984992,207241094595,43428878448,17384801576,209698455822,276067293696,290115059760,489632859651] : List Nat).map (unpack 8)⟩,
⟨[1,2,4,5,6,7,8,9],[0,1,2,3,5,9,14,16],([104704582661,555172858144,311860233232,564797803585,36524463209,175022553129,51549505699,311553966531,37598209093,553054045344,1625592930,15203352866,118154758160,84057035792,34906213454,105773039790,104457049614,173960955184,17487563810,552072577129,83785728163,173963262049,105697682448,565095531584,174419116553,70344936736,559423096869,324439999504,486507848720,104627964208,104236857513,311860661280,17357158497,49696309765] : List Nat).map (unpack 8)⟩]
theorem metadata : items.all (fun c => decide (consistent c)) = true := by decide +kernel
theorem checked : items.all (fun c => decide (QuotientGeneral.clear c.raw = 0)) = true := by decide +kernel
theorem verified (c : Case) (hc : c ∈ items) : consistent c ∧ QuotientGeneral.clear c.raw = 0 :=
  ⟨of_decide_eq_true (List.all_eq_true.mp metadata c hc), of_decide_eq_true (List.all_eq_true.mp checked c hc)⟩
end DigitGroup10



namespace DigitGroup11
open Cases37
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def items : List Case := [ ⟨[1,2,4,5,6,7,8,10],[0,1,2,3,5,6,9,14],([15243252801,311424980419,41104346190,209549572105,315685451841,112749253678,490773513221,3528525006,481343670465,486438901858,9833593027,209381168418,75195660393,15142684833,74125345062,211530745897,484324971558,44038296674,481344785473,72411807941,49465819299,84060242949,484460101705,487648757024,211603688494,211832341518,2454914499,174249678851,105705936901,181498026435,84060148771,186934035744,172942894528] : List Nat).map (unpack 8)⟩,
⟨[1,2,4,5,6,7,9,10],[0,1,2,5,6,9,14,16],([482418526224,75195793582,5437405478,17396040994,6984644649,207771449504,181665825294,173980263878,206328825289,481345147969,186874134736,490903602688,316217133505,86375432485,74105423049,69808199856,311586915504,483352651270,223508211136,310328375458,15235858725,78925464590,314621073488,556669375552,311587520965,51549255842,549967041601,74138728457,487646627337,207246927365,309277952176,15574796481,221360701729] : List Nat).map (unpack 8)⟩]
theorem metadata : items.all (fun c => decide (consistent c)) = true := by decide +kernel
theorem checked : items.all (fun c => decide (QuotientGeneral.clear c.raw = 0)) = true := by decide +kernel
theorem verified (c : Case) (hc : c ∈ items) : consistent c ∧ QuotientGeneral.clear c.raw = 0 :=
  ⟨of_decide_eq_true (List.all_eq_true.mp metadata c hc), of_decide_eq_true (List.all_eq_true.mp checked c hc)⟩
end DigitGroup11



namespace DigitGroup12
open Cases37
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def items : List Case := [ ⟨[1,2,4,5,6,8,9,10],[0,1,2,3,5,6,9,16],([3540191393,310317846018,181565135361,105530267808,105764627653,209549558064,309444315649,311425138800,326624183360,171908859398,40973173257,559459503168,105260786854,556369217545,69265984549,34564737317,44191386704,6548883497,211629916449,314646298704,78587658416,173090638112,550999624713,174047904038,44193290755,315780830721,9834629328,75465146464,120299227296,326489905155,104696189961,69910960133,171901658160] : List Nat).map (unpack 8)⟩,
⟨[1,2,4,5,7,8,9,10],[0,1,2,3,5,6,14,16],([553193112581,5486610625,70011327598,484325201957,211594360880,175053932752,187035616768,483290808837,105697515696,39732120006,564958107744,52015726755,484427464912,69262751781,550930684066,481207336998,552072580102,209463707072,552106136672,555600676865,34578306146,487649771568,109993563152,484460992001,551304760384,175036761542,75634873360,484795680773,105243941025,68935519749,83785946307,6492886094,484442178752,484325916848] : List Nat).map (unpack 8)⟩]
theorem metadata : items.all (fun c => decide (consistent c)) = true := by decide +kernel
theorem checked : items.all (fun c => decide (QuotientGeneral.clear c.raw = 0)) = true := by decide +kernel
theorem verified (c : Case) (hc : c ∈ items) : consistent c ∧ QuotientGeneral.clear c.raw = 0 :=
  ⟨of_decide_eq_true (List.all_eq_true.mp metadata c hc), of_decide_eq_true (List.all_eq_true.mp checked c hc)⟩
end DigitGroup12



namespace DigitGroup13
open Cases37
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def items : List Case := [ ⟨[1,2,4,6,7,8,9,10],[0,1,2,3,6,9,14,16],([51654960322,52012812294,105428550958,206261240265,105269705222,34903210082,78856099856,78485062158,310863137794,51847954883,17382706249,9881880622,315748270531,15337719856,51755714569,551146297440,6559971617,490902487554,68770276547,103555335689,490807034896,78398032944,207246966857,553045655753,483385196649,69195644969,552382596288,112810530862,112946840590,44224821360,326889472193] : List Nat).map (unpack 8)⟩,
⟨[1,2,5,6,7,8,9,10],[0,1,3,5,6,9,14,16],([486515185680,553456440352,10201807011,175053939920,15351354403,175054010662,555239899337,44029886915,209422663854,207707186691,315685801008,6559933893,206343092513,549962845225,34906508485,52015825001,310529669216,9848330286,10206951461,215872605632,15337570470,486438902275,211563854345,17656222755,51646576933,15210125409,51846854758,38060168400,3763635406,487584695817,104639797253,6625201665,555125782819] : List Nat).map (unpack 8)⟩]
theorem metadata : items.all (fun c => decide (consistent c)) = true := by decide +kernel
theorem checked : items.all (fun c => decide (QuotientGeneral.clear c.raw = 0)) = true := by decide +kernel
theorem verified (c : Case) (hc : c ∈ items) : consistent c ∧ QuotientGeneral.clear c.raw = 0 :=
  ⟨of_decide_eq_true (List.all_eq_true.mp metadata c hc), of_decide_eq_true (List.all_eq_true.mp checked c hc)⟩
end DigitGroup13



namespace DigitGroup14
open Cases37
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def items : List Case := [ ⟨[1,3,4,5,6,7,8,9],[0,2,3,5,8,9,14,16],([277042477219,175336653072,172338985033,564865012739,15339700483,10209103298,289987005456,558516746249,85909250211,120326661381,565098681408,484333584553,174217773358,280250288430,77326489027,312933949952,290013348357,112759846984,8774584777,275424393314,490166363141,309715963394,564965674048,175559353352,324542141504,324441022480,484267532450,10203773096,555225266472,486675876880,326892593248,74575023112,15338050632] : List Nat).map (unpack 8)⟩,
⟨[1,3,4,5,6,7,8,10],[0,2,3,5,6,8,9,14],([318034217998,490876278848,484561916934,105537082574,180491583945,490775712864,173955889254,105235552425,9946993762,312660465090,211628100040,8793536617,77477394537,208589196297,487656095816,112751478958,483394683141,75637198112,112810465541,309347162274,84026692617,15342835875,2625935461,69198875909,275084556393,281490325961,211608937576,178343912718,3700623528,75631957283,78386575557,211529704707,72118378502,215897782275] : List Nat).map (unpack 8)⟩]
theorem metadata : items.all (fun c => decide (consistent c)) = true := by decide +kernel
theorem checked : items.all (fun c => decide (QuotientGeneral.clear c.raw = 0)) = true := by decide +kernel
theorem verified (c : Case) (hc : c ∈ items) : consistent c ∧ QuotientGeneral.clear c.raw = 0 :=
  ⟨of_decide_eq_true (List.all_eq_true.mp metadata c hc), of_decide_eq_true (List.all_eq_true.mp checked c hc)⟩
end DigitGroup14



namespace DigitGroup15
open Cases37
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def items : List Case := [ ⟨[1,3,4,5,6,7,9,10],[0,2,5,6,8,9,14,16],([556368593192,17386899752,490903445680,277243658697,490876373008,214932994336,173956151558,281325681161,552172201157,555432884232,86216278213,317901444112,281392726473,9133560905,173963420872,15307194537,550066656326,309523323042,78652119493,215839151554,172069758406,281862768654,78589739278,317997973710,206242784424,558513988802,489699983520,326692321285,558419158469,223508183305,178720358658,5920459048] : List Nat).map (unpack 8)⟩,
⟨[1,3,4,5,6,8,9,10],[0,2,3,5,6,8,9,16],([559624226976,555234689286,180491396614,103383834821,315849974275,3767797957,181571491856,105545734149,78585012387,17488415906,86209926147,326692408322,281423123760,175087337734,209916829858,556505596162,212067230728,211629909512,214919291984,277568848035,318370908256,75165376688,3439404200,552208441541,206443809865,275082908962,77510911088,180472813664,281490760707,556369192008,2456292520] : List Nat).map (unpack 8)⟩]
theorem metadata : items.all (fun c => decide (consistent c)) = true := by decide +kernel
theorem checked : items.all (fun c => decide (QuotientGeneral.clear c.raw = 0)) = true := by decide +kernel
theorem verified (c : Case) (hc : c ∈ items) : consistent c ∧ QuotientGeneral.clear c.raw = 0 :=
  ⟨of_decide_eq_true (List.all_eq_true.mp metadata c hc), of_decide_eq_true (List.all_eq_true.mp checked c hc)⟩
end DigitGroup15



namespace DigitGroup16
open Cases37
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def items : List Case := [ ⟨[1,3,4,5,7,8,9,10],[0,2,3,5,6,8,14,16],([175491973640,489797255686,221361997840,564998081600,483452458499,553145276488,212067236096,175028388046,86182663171,180931889166,555139403010,120331450630,564992745477,3763615814,71955914949,486507823366,481243021384,565063024802,208490561806,206329430472,208322967715,9133263950,483402096643,15141519557,105445266440,120334596293,108515565774,83760781475,108515312070,75698977027,274959799814,275421533282,549862187078] : List Nat).map (unpack 8)⟩,
⟨[1,3,4,6,7,8,9,10],[0,2,3,6,8,9,14,16],([318367795214,105241690374,281793340432,216362197440,209650205129,553178833992,105529219342,556469925897,318299639296,112818405582,77319379054,69028285896,277042379043,565063224384,206443750478,9141783746,6921757186,15317804130,105233529128,278302570800,553281140998,484561912016,83760464163,215923302850,112818847952,284648604174,103630965032,312662303246,17496804422,208775974160,489699688739,75631968361,84037373120] : List Nat).map (unpack 8)⟩]
theorem metadata : items.all (fun c => decide (consistent c)) = true := by decide +kernel
theorem checked : items.all (fun c => decide (QuotientGeneral.clear c.raw = 0)) = true := by decide +kernel
theorem verified (c : Case) (hc : c ∈ items) : consistent c ∧ QuotientGeneral.clear c.raw = 0 :=
  ⟨of_decide_eq_true (List.all_eq_true.mp metadata c hc), of_decide_eq_true (List.all_eq_true.mp checked c hc)⟩
end DigitGroup16



namespace DigitGroup17
open Cases37
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def items : List Case := [ ⟨[1,3,5,6,7,8,9,10],[0,3,5,6,8,9,14,16],([317999028672,209931474208,281505014798,17390811240,484532453897,181737193998,211644589326,564965673990,559626521856,559428090019,317834051694,175288883502,211537038608,553293717701,113028306368,6625430824,175571477766,211530596808,280263604515,564797905059,178792801536,103631069350,280551758350,326624550915,3764697256,487783929352,211645038888,17463190629,120737530053,324544761349,275088774670,206432221488] : List Nat).map (unpack 8)⟩,
⟨[1,4,5,6,7,8,9,10],[0,2,3,5,6,9,14,16],([212067231168,173963262054,105241909541,559894599744,315851030606,6761385038,78934905952,175096987854,10207006146,113282070533,172003702857,555239941126,484576401413,86374645862,315850064398,209394635856,326600166464,483390489097,86104277285,2366051619,487584760112,486515212806,487646661129,181532629518,486475834374,15202788547,483492107376,216297177200,483187278021,552986937541,564992971840,549837710502] : List Nat).map (unpack 8)⟩]
theorem metadata : items.all (fun c => decide (consistent c)) = true := by decide +kernel
theorem checked : items.all (fun c => decide (QuotientGeneral.clear c.raw = 0)) = true := by decide +kernel
theorem verified (c : Case) (hc : c ∈ items) : consistent c ∧ QuotientGeneral.clear c.raw = 0 :=
  ⟨of_decide_eq_true (List.all_eq_true.mp metadata c hc), of_decide_eq_true (List.all_eq_true.mp checked c hc)⟩
end DigitGroup17

namespace AllDigits37
open Cases37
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
theorem p37 (E : Finset Nat) (hE : E ⊆ Finset.Icc 1 10) (one : 1 ∈ E) (size : E.card = 8)
    (a : Fin 8 → ZMod 37) (ha : ∀ i, a i ≠ 0) :
    ∃ g : Fin 8 → E, Function.Injective g ∧ Function.Injective (fun i => a i * ((g i).val : ZMod 37)) := by
  have elig : E ∈ family := Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨hE, size⟩,one⟩
  obtain ⟨c, hc, eq⟩ := List.mem_map.mp (List.mem_toFinset.mp (represented elig))
  rw [← eq]
  exact match_case c (verified c hc).1 (verified c hc).2 a ha

#print axioms p37
end AllDigits37


end Prime37Certificate
