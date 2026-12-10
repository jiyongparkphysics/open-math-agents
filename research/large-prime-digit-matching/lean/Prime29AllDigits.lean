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

def code (i d : Nat) := if i=0 then (if d=0 then 2^fastWidth 14 7-1 else 0) else
  (Tiles.make 14 (i-1) 14 7).cols.getD d 0

def clear (raw : List (List Nat)) := check 14 14 8 (fastWidth 14 7) code raw

def valid (digits : List Nat) (raw : List (List Nat)) := raw.all (fun w =>
  decide ((List.ofFn (asFn (h:=8) w)).Perm digits) &&
    (List.finRange 8).all fun i => decide (asFn w i < 14))

theorem normalized {digits : List Nat} {raw : List (List Nat)} (proper : valid digits raw = true)
    (checked : clear raw = 0) (a : Fin 8 → Nat) (hs : Monotone a) (first : a 0=0) (bounds : ∀ i, a i<14) :
    ∃ w : Fin 8 → Nat, (List.ofFn w).Perm digits ∧ Function.Injective (fun i => (a i+w i)%14) := by
  obtain ⟨t, ht, hf⟩ := contains 14 7 (fun i => a i.succ)
    (fun _ _ hij => hs (Fin.succ_le_succ_iff.mpr hij)) (fun i => bounds i.succ)
  have ht' : t < fastWidth 14 7 := by simpa [fastWidth_eq] using ht
  have packed (i : Fin 8) : (code i.val (a i)).testBit t = true := by
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [code, first, ht']
    · simp only [code, Fin.val_succ, Nat.succ_ne_zero, if_false, Nat.add_sub_cancel, List.getD]
      rw [(Tiles.spec 14 j.val 14 7).2 _ (bounds j.succ)]
      exact hf j
  have val (w) (hw : w ∈ raw) := Bool.and_eq_true_iff.mp (List.all_eq_true.mp proper w hw)
  have br (w) (hw : w ∈ raw) (i : Fin 8) : asFn w i < 14 :=
    of_decide_eq_true (List.all_eq_true.mp (val w hw).2 i (List.mem_finRange i))
  obtain ⟨w,hw,hits⟩ := sound ht' (le_refl 14) bounds packed br checked
  exact ⟨asFn w,of_decide_eq_true (val w hw).1,hits⟩

/-- Reducing exponents modulo 14 suffices for distinct products in the cyclic group of order 28. -/
theorem lift14 {low high : List Nat} (restore : Nat → Nat) (highDigits : (low.map restore).Perm high)
    (residue : ∀ d ∈ low, restore d % 14 = d)
    (sub : ∀ a : Fin 8 → Nat, Monotone a → a 0=0 → (∀ i,a i<14) →
      ∃ w : Fin 8 → Nat, (List.ofFn w).Perm low ∧ Function.Injective (fun i => (a i+w i)%14))
    (a : Fin 8 → Nat) (hz : a 0=0) :
    ∃ w : Fin 8 → Nat, (List.ofFn w).Perm high ∧ Function.Injective (fun i => (a i+w i)%28) := by
  classical
  let b (i : Fin 8) := a i % 14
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
  have h := congrArg (fun r => r%14) eq
  change ((a i + restore (w (σ.symm i))) % 28) % 14 = ((a j + restore (w (σ.symm j))) % 28) % 14 at h
  rw [Nat.mod_mod_of_dvd _ (show 14 ∣ 28 by decide), Nat.mod_mod_of_dvd _ (show 14 ∣ 28 by decide)] at h
  change ((a (σ (σ.symm i))%14 + w (σ.symm i)) % 14) = ((a (σ (σ.symm j))%14 + w (σ.symm j)) % 14)
  rw [σ.apply_symm_apply, σ.apply_symm_apply, Nat.mod_add_mod, Nat.mod_add_mod,
    ← residue _ (mem (σ.symm i)), ← residue _ (mem (σ.symm j)), Nat.add_mod_mod, Nat.add_mod_mod]
  exact h

end QuotientGeneral


namespace FieldAll29

private theorem represent : ∀ x : ZMod 29, x ≠ 0 → ∃ i : Fin 28, (2 : ZMod 29)^i.val = x := by
  decide +kernel

private theorem powers_injective : ∀ i j : Fin 28,
    (2 : ZMod 29)^i.val = (2 : ZMod 29)^j.val → i=j := by decide +kernel

private theorem add_mod : ∀ i j : Fin 28, (2 : ZMod 29)^((i.val+j.val)%28) =
    (2 : ZMod 29)^i.val * (2 : ZMod 29)^j.val := by decide +kernel

/-- A normalized matching for the eight logarithms implies an actual digit ordering
for every list of eight nonzero residues in the field, allowing repeated rows. -/
theorem lift {logs : List Nat} {digits : List (ZMod 29)} (bounded : ∀ x ∈ logs, x<28)
    (decode : (logs.map (fun d => (2 : ZMod 29)^d)).Perm digits) (solved : ∀ ex : Fin 8 → Nat, Monotone ex → ex 0=0 → (∀ i, ex i < 28) →
    ∃ w : Fin 8 → Nat, (List.ofFn w).Perm logs ∧ Function.Injective (fun i => (ex i+w i)%28))
    (a : Fin 8 → ZMod 29) (ha : ∀ i, a i ≠ 0) :
    ∃ f : Fin 8 → ZMod 29, (List.ofFn f).Perm digits ∧ Function.Injective (fun i => a i * f i) := by
  classical
  let _ : Fact (Nat.Prime 29) := ⟨by decide⟩
  let nz (i : Fin 8) : (a 0)⁻¹ * a i ≠ 0 := mul_ne_zero (inv_ne_zero (ha 0)) (ha i)
  let l (i : Fin 8) : Fin 28 := if i=0 then 0 else (represent _ (nz i)).choose
  have hl (i) : a i = a 0 * (2 : ZMod 29)^(l i).val := by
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
  have wrange (i) : w i < 28 := by
    have member := hw.mem_iff.mp (List.mem_ofFn.mpr ⟨i, rfl⟩)
    exact bounded _ member
  let dig (i : Fin 8) := (2 : ZMod 29)^(w i)
  have hd : (List.ofFn dig).Perm digits := by
    simpa [dig, Function.comp_def] using (hw.map (fun d => (2 : ZMod 29)^d)).trans decode
  refine ⟨dig ∘ σ.symm, (Equiv.Perm.ofFn_comp_perm σ.symm dig).trans hd, ?_⟩
  have value (x) : a x * dig (σ.symm x) = a 0 * (2 : ZMod 29)^((ex (σ.symm x)+w (σ.symm x))%28) := by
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

end FieldAll29


namespace Cases29
open QuotientGeneral

structure Case where
  digits : List Nat
  low : List Nat
  raw : List (List Nat)

/-- A digit-order witness uses eight base-16 digits, low position first. -/
def unpack : Nat → Nat → List Nat
  | 0, _ => []
  | k+1, x => x % 16 :: unpack k (x / 16)

def restore (d : Nat) := if d=8 then 22 else if d=9 then 23 else d

def consistent (c : Case) : Prop :=
  valid c.low c.raw = true ∧ c.low.all (fun d => decide (restore d % 14 = d)) = true ∧
  (c.low.map restore).all (fun x => decide (x<28)) = true ∧
  ((c.low.map restore).map (fun d => (2 : ZMod 29)^d)).Perm (c.digits.map (fun d => (d : ZMod 29))) ∧
  c.digits.Nodup ∧ c.digits.all (fun d => decide (d<29)) = true

instance (c : Case) : Decidable (consistent c) := by unfold consistent; infer_instance

private theorem back (l : List Nat) (hr : ∀ d∈l,d<29) :
    (l.map (fun d => (d : ZMod 29))).map ZMod.val = l := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    have hx := hr x (by simp)
    exact congrArg₂ List.cons ((ZMod.val_natCast 29 x).trans (Nat.mod_eq_of_lt hx))
      (ih (fun d hd => hr d (List.mem_cons_of_mem _ hd)))

theorem match_case (c : Case) (metadata : consistent c) (checked : clear c.raw = 0)
    (a : Fin 8 → ZMod 29) (ha : ∀ i, a i ≠ 0) :
    ∃ g : Fin 8 → c.digits.toFinset, Function.Injective g ∧
      Function.Injective (fun i => a i * ((g i).val : ZMod 29)) := by
  obtain ⟨proper,res,bounded,decode,nd,range⟩ := metadata
  have restore_ok d (hd : d ∈ c.low) := of_decide_eq_true (List.all_eq_true.mp res d hd)
  have high_ok d (hd : d ∈ c.low.map restore) := of_decide_eq_true (List.all_eq_true.mp bounded d hd)
  obtain ⟨f,pf,hf⟩ := FieldAll29.lift high_ok decode
    (fun x _ hz _ => lift14 restore (List.Perm.refl _) restore_ok (normalized proper checked) x hz) a ha
  have perm : (List.ofFn (fun i => (f i).val)).Perm c.digits := by
    have h := pf.map ZMod.val
    rw [back c.digits (fun d hd => of_decide_eq_true (List.all_eq_true.mp range d hd))] at h
    simpa [Function.comp_def] using h
  let g (i : Fin 8) : c.digits.toFinset := ⟨(f i).val,
    List.mem_toFinset.mpr (perm.mem_iff.mp (List.mem_ofFn.mpr ⟨i,rfl⟩))⟩
  have inj := List.nodup_ofFn.mp (perm.nodup_iff.mpr nd)
  refine ⟨g,fun _ _ he => inj (congrArg Subtype.val he), ?_⟩
  simpa [g] using hf

end Cases29


namespace DigitGroup0
open Cases29
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def items : List Case := [⟨[1,2,3,4,5,6,7,8],[0,1,2,3,5,6,8,12],([3360891232,3358744837,1395134662,2251429132,2164704562,542914582,3362067202,2355254032,1393959112,2186349667,677446972,1697776012,3243770722,918888832,2234648257,2249538592,3273721957,1623556897,207103537,549880147,1400964652,554457187,409149637,1382138752,3279971617,822880357,204898837,141316897,274498342,302803027,3308389912,907814992,210122017,2234605612,2248487362,1394612422,1750216732,1748111452,476250757,103925032,1489199617,1377305542,3244501072] : List Nat).map (unpack 8)⟩,
⟨[1,2,3,4,5,6,7,9],[0,1,2,5,6,8,10,12],([3307870214,2697364769,2187398309,3249037394,1376823494,3355878689,275554949,1478609504,1696713224,279496274,1616519624,2181851729,2191549889,85764134,546070949,1355309594,364947554,369927554,1632813224,140848154,739614854,1638409484,3248522789,681973004,637869224,3357974864,676400234,277201514,369919394,1646036234,1377607814,1822578704,3366331664,2154109484,3247071749,2770436294,2781372704,650140184,3391644929,405561434,212173154,1355159594,139576874,1368139424,709893254,564184709,2238324764,478302314] : List Nat).map (unpack 8)⟩,
⟨[1,2,3,4,5,6,7,10],[0,1,2,5,6,8,9,12],([211178113,647039068,3374866768,2154152593,1359397528,2556564748,210118993,140845513,2250333193,3379057168,3255404053,2149357138,1623560728,425856133,1377307753,1545705568,479233618,2250004768,378871948,638633368,3377995873,2437990498,2157323713,106703128,409124953,744055048,2152864198,146904658,562087513,677448853,1623742753,1649445913,2451333253,2253525193,3327269128,3238619173,696321733,3380764753,2438333128,672728668,3231211858,622398568,2244028048,545636713,2170573468,378570178,271341958] : List Nat).map (unpack 8)⟩,
⟨[1,2,3,4,5,6,8,9],[0,1,2,3,5,6,8,10],([369788210,141185825,847317605,444618290,547905875,58828325,1662035330,840566885,2824950530,554326070,621848630,908135045,176575265,1616058920,92680730,363343970,1394712680,2824036385,2740461830,1512446000,408100970,2204244485,1346011670,671312405,1645258115,1697720840,547456595,637903640,2709934640,2825204240,2170892810,2208457040,899834120,1395134630,279263330,2724737285,2170565930,2719384400,1748111450,1779456050,1392674465,824860760,2690875925] : List Nat).map (unpack 8)⟩]
theorem metadata : items.all (fun c => decide (consistent c)) = true := by decide +kernel
theorem checked : items.all (fun c => decide (QuotientGeneral.clear c.raw = 0)) = true := by decide +kernel
theorem verified (c : Case) (hc : c ∈ items) : consistent c ∧ QuotientGeneral.clear c.raw = 0 :=
  ⟨of_decide_eq_true (List.all_eq_true.mp metadata c hc), of_decide_eq_true (List.all_eq_true.mp checked c hc)⟩
end DigitGroup0


namespace DigitGroup1
open Cases29
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def items : List Case := [⟨[1,2,3,4,5,6,8,10],[0,1,2,3,5,6,8,9],([1394708614,92496409,106140184,2253533584,43091539,2552647984,378734674,2468892934,677466259,1377372259,2522030209,1493402209,1495369264,2424722194,103977304,408966034,140841769,157440049,831922309,2450022739,426050434,140849689,2435343619,311952949,1345923094,831543334,587536774,1345855849,59860354,2154140449,638912824,1478694409,1696796824,278299219,328230994,620990854,2556579889,2300928784,57233944,2304791329,1616056984,546669409,831530374] : List Nat).map (unpack 8)⟩,
⟨[1,2,3,4,5,6,9,10],[0,1,2,5,6,8,9,10],([2258784656,159786401,547952261,638144936,174428696,1518474896,409274921,2170724441,2777770016,279471401,713121941,2727380501,2769328166,279483986,403331426,1652641961,2521959041,419981906,1495369226,2841774161,177374801,2457950726,2182520981,106015016,2555385506,2841806096,543824261,1696664201,2719484261,1359648296,446040146,621449606,2550507041,1780057376,362940806,422092901,2501542496,1368941066,1482821801,145117721,677011721,714478976,109386386] : List Nat).map (unpack 8)⟩,
⟨[1,2,3,4,5,7,8,9],[0,1,2,3,5,8,10,12],([566599736,3389543201,96707096,1359774626,2824020161,2736280076,550143251,2234653196,363012236,211966001,3358696736,2693078066,2152972826,554223011,2234524106,211911986,2735231516,833094236,3265811216,1384321226,1545838856,2351237681,2891023136,3394443296,2350228226,818061701,1478504906,2165070386,2821850396,2737592336,2736309536,2689845281,46682426,211976531,2709720146,2709541571,1476598316,2187067811,844153226,3307897616,3308792321,975274076,44128451,139575866,3265599491,352992296,890292866] : List Nat).map (unpack 8)⟩,
⟨[1,2,3,4,5,7,8,10],[0,1,2,3,5,8,9,12],([1496453320,140259865,840698200,554473555,1394354440,1378946200,2169750025,2455253260,2623025680,2234649745,2199671440,472481875,964841740,3380815120,2502019075,554261560,672175045,1008828565,696275740,164123185,53068120,958404805,1495368460,3264251155,1362632905,2468879365,562075075,479535160,830606425,554273845,689702275,2467335250,1361840440,2433271090,475042435,3280013605,137124145,2472026560,154477000,1496451100,688686355,2303926720,281555545,2450852035] : List Nat).map (unpack 8)⟩]
theorem metadata : items.all (fun c => decide (consistent c)) = true := by decide +kernel
theorem checked : items.all (fun c => decide (QuotientGeneral.clear c.raw = 0)) = true := by decide +kernel
theorem verified (c : Case) (hc : c ∈ items) : consistent c ∧ QuotientGeneral.clear c.raw = 0 :=
  ⟨of_decide_eq_true (List.all_eq_true.mp metadata c hc), of_decide_eq_true (List.all_eq_true.mp checked c hc)⟩
end DigitGroup1


namespace DigitGroup2
open Cases29
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def items : List Case := [⟨[1,2,3,4,5,7,9,10],[0,1,2,5,8,9,10,12],([279746642,1512163712,2457930917,2836761632,2244086417,1386315977,1376555402,2625972752,2711094722,1495337672,3315734792,2552565962,2718550097,2776766732,746918057,212435537,2153431697,2560774412,2690220572,563129477,3305742872,1361103512,2160437537,2359634192,43798952,436783442,2421735962,2777810972,3306687017,2232590492,2429068577,281707922,3389597717,361800332,415574537,2169678857,2894092577,700809482,2894172752,2777422112,2441219162,2158058537,207192482] : List Nat).map (unpack 8)⟩,
⟨[1,2,3,4,5,8,9,10],[0,1,2,3,5,8,9,10],([941723738,2553436688,2823952643,2687075633,2242060688,2694337313,2233573433,2719484243,1377307193,564172853,59384153,87693353,176526113,61413458,2458079498,94517528,1359194408,959074688,436753298,177439253,688097813,2182743443,407933738,2234558753,177551393,2838831488,2711105618,1393201688,546511013,2200573328,2555584538,1385236643,159622433,671758613,2502433328,2419753553,693176378,1351844258,2711114528,2687013203,56172968,402891353,630391208,1344805283,27824933] : List Nat).map (unpack 8)⟩,
⟨[1,2,3,4,6,7,8,9],[0,1,2,3,5,6,10,12],([975265884,621857334,549859749,705719379,844172394,1666322604,2730906384,845159514,2787447744,631309884,3392546064,205153569,3308395014,2788300044,1372206624,1008772629,822764844,908135514,1779773964,97137249,1696646049,1633432074,1353069084,807520869,1388720394,2690986689,1393691334,1394352294,3256262709,374475834,2737118214,281257554,554354259,29729634,3271926054,828386394,2770538694,207234579,3228193569,331743834,2714129154,1510171329,840738144,637751754,832946694] : List Nat).map (unpack 8)⟩,
⟨[1,2,3,4,6,7,8,10],[0,1,2,3,5,6,9,12],([828509273,278684978,1697782028,1394657558,281629478,3378717968,2433113123,898764908,839261333,157627073,1496393408,834835973,824220773,822896933,2450927813,559989653,3281392208,851529878,2468438213,1376807993,2519863388,302814803,3276935318,1697778713,3378663683,2438138918,1821594128,3244332338,563414588,3331405088,908181593,622604438,157491548,1393690313,1649610953,2620727318,1637155628,1354928993,2439205388,2450965763,2466667553,1405229408] : List Nat).map (unpack 8)⟩]
theorem metadata : items.all (fun c => decide (consistent c)) = true := by decide +kernel
theorem checked : items.all (fun c => decide (QuotientGeneral.clear c.raw = 0)) = true := by decide +kernel
theorem verified (c : Case) (hc : c ∈ items) : consistent c ∧ QuotientGeneral.clear c.raw = 0 :=
  ⟨of_decide_eq_true (List.all_eq_true.mp metadata c hc), of_decide_eq_true (List.all_eq_true.mp checked c hc)⟩
end DigitGroup2


namespace DigitGroup3
open Cases29
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def items : List Case := [⟨[1,2,3,4,6,7,9,10],[0,1,2,5,6,9,10,12],([173197590,2519010465,543824985,1633430025,97149465,281389350,1385259210,2450549925,739939845,480577890,2794541760,163947105,1780816905,688234950,1493574090,1817780640,3314686560,446046300,279520965,3389429025,2777745090,3332543760,566887830,1656838800,706022550,211198290,2521960620,622594710,3332478240,3227099670,2840730720,639174090,2837863440,2787924240,2519056650,2502019680,2841977100,3378850320,689590470,2787712005,302683845,2512519590,1516251585,2623558050,372005385,174179730] : List Nat).map (unpack 8)⟩,
⟨[1,2,3,4,6,8,9,10],[0,1,2,3,5,6,9,10],([110440986,2701563186,1628068146,849438981,156345906,52073061,982668816,622043286,815079846,1663636746,828416601,157489746,705718611,2724288771,1496455776,639250521,1633301001,2838909456,1696676496,891330966,103982361,2787725616,908135061,2777882721,2841981441,2840748291,588908181,352991586,1778725266,642977961,2701746981,173421081,2521903626,1765091856,325722201,546706266,94573206,442716681,111485841,564368901,2419500321,848404581,2744214096] : List Nat).map (unpack 8)⟩,
⟨[1,2,3,4,7,8,9,10],[0,1,2,3,5,9,10,12],([693309642,2891158032,212150547,2701510962,3260129337,563127612,3389608737,2836734147,2735774757,3398775297,3282211077,3249079602,958730442,1546269072,2468399637,3392477442,564157497,832737372,3265876227,621556137,419769507,420239922,2771984652,3264285267,274502442,3392247072,739939587,832619817,1546756752,59907162,441647772,1493380122,439944492,1513232652,2421961377,205150497,2706508947,2694132162,717445392,1493279532,2734840092,975982857,1402084362,328254117,2688098757,2686654917,2445617712] : List Nat).map (unpack 8)⟩,
⟨[1,2,3,5,6,7,8,9],[0,1,3,5,6,8,10,12],([2234582730,274506630,2154603825,822913125,1698437640,2820034755,2894484240,911281320,2208392460,3273263205,2706911430,360760170,2825196300,1354983960,379784280,169249875,212043345,2253467850,1393337880,973627740,212361555,818567190,914425260,1628218755,436586595,1513129500,2743469340,61348965,102513240,2151443025,1554539280,3394646280,2743473420,2781052950,2690745795,1707096225,918660480,916541640,1008363525,1623565185,3366327555,2254191120,275433525,25414245,1405191690,2820064515,3241182810,3229705635] : List Nat).map (unpack 8)⟩]
theorem metadata : items.all (fun c => decide (consistent c)) = true := by decide +kernel
theorem checked : items.all (fun c => decide (QuotientGeneral.clear c.raw = 0)) = true := by decide +kernel
theorem verified (c : Case) (hc : c ∈ items) : consistent c ∧ QuotientGeneral.clear c.raw = 0 :=
  ⟨of_decide_eq_true (List.all_eq_true.mp metadata c hc), of_decide_eq_true (List.all_eq_true.mp checked c hc)⟩
end DigitGroup3


namespace DigitGroup4
open Cases29
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def items : List Case := [⟨[1,2,3,5,6,7,8,10],[0,1,3,5,6,8,9,12],([1666302104,479749379,3314751584,2553681164,319592549,409275449,1359528854,835280984,59885669,211309334,831851654,3362074889,907041944,2522026124,1662817544,419980739,3281028689,2355712784,1695747224,90976664,1697712329,211293779,2160432689,157490309,277648979,2153331734,3360885089,1355364374,419873669,1661539724,152595539,1766928584,3331425584,3272181014,1476642449,1477494419,822462824,140849609,2445705989,1544960009,478480019,1351818374,964740449,1750277264,479613704] : List Nat).map (unpack 8)⟩,
⟨[1,2,3,5,6,7,9,10],[0,1,5,6,8,9,10,12],([2171359401,109843881,2556451866,2706967686,1623566721,95197206,1695598761,436848741,361810536,2525060256,2254049436,3232335441,1505855136,147482961,427845066,1494255306,408996441,3372767766,1368154281,1359784296,2500897926,1762155681,3398001936,3361843461,113870106,2844152076,1787844801,2258964681,97091946,212243841,2154603921,3249098886,2711117916,2626003206,2424642726,145058961,1511428236,281454741,2768802156,2298879141,2690128326,1489045926,2148899946] : List Nat).map (unpack 8)⟩,
⟨[1,2,3,5,6,8,9,10],[0,1,3,5,6,8,9,10],([1638217992,2744223237,2824018272,2235109482,2204174937,1704136872,1401295017,1694736792,833160837,1369639302,2248489617,171541782,1697753352,2419754517,1770338832,827984232,2841974787,379622787,2253592842,2794657872,2556645642,1353286497,2589165072,2844144912,408563817,2771490822,829031832,1476618777,1787115792,2500344417,2556495267,169437237,1750274217,363036777,2299962192,812194392,830902362,412504842,973444632,1352050737,2706401592,2788786437,2740525152,1516777497] : List Nat).map (unpack 8)⟩,
⟨[1,2,3,5,7,8,9,10],[0,1,3,5,8,9,10,12],([480851973,2735774853,2819951763,2177521968,319596888,2895460368,2553614538,94473273,2512617738,2474708133,97139073,212177208,2160677793,2443719948,2235308553,901843608,3232334163,2824018188,2711113788,156777498,2844078108,2625967008,2160302613,3398665488,2198903973,3392508168,1355000193,2508206538,171558933,413479113,2697304113,2709570963,2768837688,2744653068,3243913368,2563062288,2693550993,3314786568,1510553628,3313703568,3392166273,2174963913,407911593,3315699843,2298848193,1008313608,63576453] : List Nat).map (unpack 8)⟩]
theorem metadata : items.all (fun c => decide (consistent c)) = true := by decide +kernel
theorem checked : items.all (fun c => decide (QuotientGeneral.clear c.raw = 0)) = true := by decide +kernel
theorem verified (c : Case) (hc : c ∈ items) : consistent c ∧ QuotientGeneral.clear c.raw = 0 :=
  ⟨of_decide_eq_true (List.all_eq_true.mp metadata c hc), of_decide_eq_true (List.all_eq_true.mp checked c hc)⟩
end DigitGroup4


namespace DigitGroup5
open Cases29
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def items : List Case := [⟨[1,2,3,6,7,8,9,10],[0,1,3,5,6,9,10,12],([1393338721,379924681,818583061,822912406,479595091,281711971,352961386,2707474771,3392758096,822913381,212427601,2467695706,212428081,1405200736,3316003216,974737516,2590315276,1522755856,3308915041,208294201,2790460561,2623877386,2521903306,1781568796,1511406601,60560986,3375766096,2587649296,1662816346,2502975946,2840794636,1355391841,1362152041,1817223961,818254246,152479171,2741770501,436651411,1815740761,442698841,1778719171,379336096,432427066,3243836266] : List Nat).map (unpack 8)⟩,
⟨[1,2,4,5,6,7,8,9],[0,1,2,3,6,8,10,12],([2182137507,1645251642,677446602,470313522,319596072,2821808652,52209702,3280609632,3265795632,2199964257,849414342,2181483057,442698882,975274092,2737311942,637738152,1645267587,2820022467,3391644432,1663110312,830483622,1640146992,671494602,2204287242,1630546632,675026442,974570112,2788960272,808232472,3356729952,2249996802,548176662,437020722,650223747,3397588512,281683587,140713002,1613868072,2709545772,51825192,111378972,907813032,681775212,3397542672,2821112592,742023432,1661737602,2160726882] : List Nat).map (unpack 8)⟩,
⟨[1,2,4,5,6,7,8,10],[0,1,2,3,6,8,9,12],([3375915536,839684486,208155161,739868771,1662033026,2553438236,1015159046,650185091,822619286,432418946,2552325056,672164156,211296611,211190321,1663109576,2556633356,210118961,2422458401,277635731,907815296,275551016,2519826476,2457889841,103980056,545665481,1653682316,3324581891,409144361,1663140041,1761837761,1763934476,428016236,2194026896,2556574736,3373303346,2352555521,2182483001,146904626,419660486,3264284726,1821541136,3256430726,1628215331,1631359616,1645463816,2417191106] : List Nat).map (unpack 8)⟩,
⟨[1,2,4,5,6,7,9,10],[0,1,2,6,8,9,10,12],([275556648,1644988953,1763756673,2888401158,2556559818,480839778,2250350793,2435320998,1654720968,688395978,281708073,705085848,706283718,554477958,2458654218,2895667728,3361745553,1814143128,212361873,2844139788,1780518033,3390670368,689441898,449406978,2439784458,2260902288,2843870913,281584278,2516681418,562087578,174658188,2154568338,1787986188,1630145688,2585289228,550115718,1812627858,2785200273,2422327938,478546338,3391657473,711049368,748717593,412533408,428212938,422233608,3397789968,1814104233] : List Nat).map (unpack 8)⟩]
theorem metadata : items.all (fun c => decide (consistent c)) = true := by decide +kernel
theorem checked : items.all (fun c => decide (QuotientGeneral.clear c.raw = 0)) = true := by decide +kernel
theorem verified (c : Case) (hc : c ∈ items) : consistent c ∧ QuotientGeneral.clear c.raw = 0 :=
  ⟨of_decide_eq_true (List.all_eq_true.mp metadata c hc), of_decide_eq_true (List.all_eq_true.mp checked c hc)⟩
end DigitGroup5


namespace DigitGroup6
open Cases29
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def items : List Case := [⟨[1,2,4,5,6,8,9,10],[0,1,2,3,6,8,9,10],([822776424,2458259514,941648409,1662034584,2838659424,1781664129,560597304,136976739,815960454,171513954,2153982489,2251427994,2164697394,2424463779,564659769,438919224,2708023299,177747489,2433246114,2519796354,554341254,329778729,278409894,696321699,277493394,848339334,2451211779,279536424,958038624,2692847154,1638109314,710947224,847910409,2418583059,2316735264,403252899,1671567744,2187997209,2168004774,2707458354,378740874,2436245514,2516814369,446193714,2200021254,422618754,554337129,371757984,1661637249] : List Nat).map (unpack 8)⟩,
⟨[1,2,4,5,7,8,9,10],[0,1,2,3,8,9,10,12],([2744656140,2458065930,3273697560,2210535945,2821886400,808231320,835332360,3238695480,2197986330,2694021825,2450565315,847318185,204116760,205160985,277652265,203068200,3282145800,445659330,554288040,479363235,2837971905,2710768770,163817505,419678370,3398514720,2165089170,2552302140,3374846880,212412465,2718550065,2173906080,2441100450,852105480,2727413955,2726375580,2317105410,3375538440,3263759130,2419630620,2692912065,2157128220,432676920,3282634785,2429039010] : List Nat).map (unpack 8)⟩,
⟨[1,2,4,6,7,8,9,10],[0,1,2,3,6,9,10,12],([3249103618,211981843,2450918458,2520523168,2426811073,706088083,3282211168,281711203,210856498,1662044818,212218258,822723178,3265861168,2736885958,2519863498,822266518,839953558,2718733873,1764925708,845221033,480286258,3398840833,958491658,2623775248,2787129628,1623429793,174271513,550146913,3332579593,3231070753,177368083,2694197788,3395457283,1781607568,739903843,211970353,543961513,2433509938,2718511468,839688598,169632313,966854338,2721148048] : List Nat).map (unpack 8)⟩,
⟨[1,2,5,6,7,8,9,10],[0,1,3,6,8,9,10,12],([141310489,2688125974,419875384,212416534,1662820504,2516812234,818551174,2556627484,164266849,2553682954,480286339,277653139,1669401769,831556774,816415084,2445968899,2701772899,3247049014,2248384969,279544774,378551464,2841720844,2170602409,1016178784,1628219704,3397792144,2743112044,2355169939,212436529,2735261974,113841064,2476837984,822913414,2417543779,2798125969,2473070794,2714240659,329288854,3398633089,2620787329,831572074,2433125434,1621635529,2477527144] : List Nat).map (unpack 8)⟩]
theorem metadata : items.all (fun c => decide (consistent c)) = true := by decide +kernel
theorem checked : items.all (fun c => decide (QuotientGeneral.clear c.raw = 0)) = true := by decide +kernel
theorem verified (c : Case) (hc : c ∈ items) : consistent c ∧ QuotientGeneral.clear c.raw = 0 :=
  ⟨of_decide_eq_true (List.all_eq_true.mp metadata c hc), of_decide_eq_true (List.all_eq_true.mp checked c hc)⟩
end DigitGroup6


namespace DigitGroup7
open Cases29
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def items : List Case := [⟨[1,3,4,5,6,7,8,9],[0,2,3,5,6,8,10,12],([3397543171,140886826,941648986,650457256,1012009606,2735235781,1405493416,2355321346,2242077196,2737310821,3265815856,93074026,2718353491,2894484256,2788330501,549693541,1482883786,2771550406,1661753896,638354746,207235126,1353201346,3395650336,2697487666,2771920396,1657295626,97149826,63580261,1009418341,1697686216,847300261,549890131,1405134946,2251316386,850155616,1386754246,3324654856,1621436476,1698308236,743966266,3330450736,945949861,1623861331,212350306,1405249696,2235179206,1745506876,2191742656,2771790976,621577126] : List Nat).map (unpack 8)⟩,
⟨[1,3,4,5,6,7,8,10],[0,2,3,5,6,8,9,12],([1496481990,2261072160,1696647555,3260614710,818320005,2181481875,1479674220,3378718725,1666355400,964846860,208229160,908118360,3361888515,647311500,2466679845,3327365640,2475053100,1653363600,2525311680,211313955,3281528070,2555536320,3375911430,3231023910,1479095820,2160432690,3374867280,2474771910,3381022770,96639075,2455788675,2235115020,86623080,3264558600,1550397480,688293180,1480351785,2424750675,700985445,638108985,696268380,1345727640,908888325,1814583555,97083960,808224405,963389445] : List Nat).map (unpack 8)⟩,
⟨[1,3,4,5,6,7,9,10],[0,2,5,6,8,9,10,12],([749307472,1495305322,164125282,3398849152,671902297,1355196712,3265888357,2253572617,1512872032,1479321097,2818989202,546089317,2257920172,705255622,1553475232,696649162,2770865302,173654662,2321883292,2454760582,2727895237,1697188042,1707681802,3261763672,2421991522,688555717,1747258537,1697415337,3232335202,2842001932,2844152332,2555407522,749233417,1780520392,1761986722,3377998342,748182022,2731115782,1621721692,693897862,1822591312,1349108392,2502429292,2349165202,2462738437,1613538712,3265632262,2359726117,2248780882,1546290697,2895471112,94119592,2552630362] : List Nat).map (unpack 8)⟩,
⟨[1,3,4,5,6,8,9,10],[0,2,3,5,6,8,9,10],([2694219058,975605893,543855448,848823898,2251315858,174674818,1496492128,110646058,2744288773,714494728,1395263878,157460563,1750311433,906144133,2186308153,547906873,2234917033,1669466458,849961048,1395298408,2841983008,2234689033,2785253458,714114643,2253992608,2823842098,2550507043,945949333,941951593,1350805033,93992998,891882118,2837996848,1652886163,1697687848,1621702018,630236728,2744484448,2154377818,1764271408,597726598,945969673,2257735738] : List Nat).map (unpack 8)⟩]
theorem metadata : items.all (fun c => decide (consistent c)) = true := by decide +kernel
theorem checked : items.all (fun c => decide (QuotientGeneral.clear c.raw = 0)) = true := by decide +kernel
theorem verified (c : Case) (hc : c ∈ items) : consistent c ∧ QuotientGeneral.clear c.raw = 0 :=
  ⟨of_decide_eq_true (List.all_eq_true.mp metadata c hc), of_decide_eq_true (List.all_eq_true.mp checked c hc)⟩
end DigitGroup7


namespace DigitGroup8
open Cases29
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def items : List Case := [⟨[1,3,4,5,7,8,9,10],[0,2,3,5,8,9,10,12],([46830904,981803164,2234649769,3397726729,676383289,2841129484,1009257109,2820999619,848825434,848348584,2424650794,160183714,2354291209,2743125394,1376561539,550147459,3389621554,1009422469,3265878064,97158034,1400908969,2822329024,818582149,1512650764,3255405139,2462745904,3227099944,3394279474,1346151064,1496328904,2244186784,2731096069,849382489,2301796444,3282371224,2553659914,747676984,1385211964,964871584,3282381064,1476631234,2232001084,2309170444,2778210499] : List Nat).map (unpack 8)⟩,
⟨[1,3,4,6,7,8,9,10],[0,2,3,5,6,9,10,12],([106705577,839674457,2503131242,2691257282,1554147632,1385194442,205166162,908090537,2891539232,2477139212,550070837,1546692962,156420707,738891347,542943587,714106307,546685862,1516445897,3282212357,694180922,1697655452,1395263852,3232142162,2619777797,3377668262,208294547,173815442,2419747877,1707279017,2503085222,851487077,815961797,170693987,3282438482,975214277,1812179282,2790494252,648821072,1493580842,2529503792,3331525202,587844197,966938732] : List Nat).map (unpack 8)⟩,
⟨[1,3,5,6,7,8,9,10],[0,3,5,6,8,9,10,12],([2355444233,3398984453,814519898,1518536393,2626048163,981861788,2154584723,3398796803,1403586668,2519764058,1812310403,96708998,2234554058,113939843,3362411408,1616683928,211313978,2794684508,180971603,3279988373,816617093,1476635798,815318438,2208328853,1493722058,2252081753,956991068,3332986883,97092458,2844151868,2839044293,1817381288,2519779973,2204437673,3395523848,87727208,2359712048,2822160533,2778073148,3378133088,154715738,1354992038,1355188538,915167498,2354710883] : List Nat).map (unpack 8)⟩,
⟨[1,4,5,6,7,8,9,10],[0,2,3,6,8,9,10,12],([2822148620,839690600,2251464905,2895668000,1781713280,2425119650,3265869830,749113400,2200308905,1774398080,3380832800,1663869080,2838529580,2466824810,3282643040,543833240,1620851330,906767000,180786050,3391718960,548170115,113850410,2520391820,2466940460,684077225,941665385,1671594140,2552284835,2479523360,3324576680,714301640,2158373945,140691770,744530840,171543650,3322581890,2453407910,2456584250,696454250,1781075075,2300603075,543990680,1613415320,1663084745,2248322105,2793552320,2429068835,547014200,2462725760,3356125490,2422450220] : List Nat).map (unpack 8)⟩]
theorem metadata : items.all (fun c => decide (consistent c)) = true := by decide +kernel
theorem checked : items.all (fun c => decide (QuotientGeneral.clear c.raw = 0)) = true := by decide +kernel
theorem verified (c : Case) (hc : c ∈ items) : consistent c ∧ QuotientGeneral.clear c.raw = 0 :=
  ⟨of_decide_eq_true (List.all_eq_true.mp metadata c hc), of_decide_eq_true (List.all_eq_true.mp checked c hc)⟩
end DigitGroup8


namespace AllDigits29
open Cases29
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def items := (DigitGroup0.items ++ (DigitGroup1.items ++ (DigitGroup2.items ++ (DigitGroup3.items ++ (DigitGroup4.items ++ (DigitGroup5.items ++ (DigitGroup6.items ++ (DigitGroup7.items ++ DigitGroup8.items))))))))
def family : Finset (Finset Nat) := ((Finset.Icc 1 10).powersetCard 8).filter (fun s => 1∈s)
theorem represented : family ⊆ (items.map (fun c => c.digits.toFinset)).toFinset := by decide +kernel
private theorem joinChecked {l r : List Case}
    (left : ∀ c∈l, consistent c ∧ QuotientGeneral.clear c.raw = 0)
    (right : ∀ c∈r, consistent c ∧ QuotientGeneral.clear c.raw = 0) :
    ∀ c∈l++r, consistent c ∧ QuotientGeneral.clear c.raw = 0 :=
  fun c h => (List.mem_append.mp h).elim (left c) (right c)
theorem verified : ∀ c∈items, consistent c ∧ QuotientGeneral.clear c.raw = 0 :=
  (joinChecked DigitGroup0.verified (joinChecked DigitGroup1.verified (joinChecked DigitGroup2.verified (joinChecked DigitGroup3.verified (joinChecked DigitGroup4.verified (joinChecked DigitGroup5.verified (joinChecked DigitGroup6.verified (joinChecked DigitGroup7.verified DigitGroup8.verified))))))))
theorem p29 (E : Finset Nat) (hE : E ⊆ Finset.Icc 1 10) (one : 1 ∈ E) (size : E.card = 8)
    (a : Fin 8 → ZMod 29) (ha : ∀ i, a i ≠ 0) :
    ∃ g : Fin 8 → E, Function.Injective g ∧ Function.Injective (fun i => a i * ((g i).val : ZMod 29)) := by
  have elig : E ∈ family := Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨hE, size⟩,one⟩
  obtain ⟨c, hc, eq⟩ := List.mem_map.mp (List.mem_toFinset.mp (represented elig))
  rw [← eq]
  exact match_case c (verified c hc).1 (verified c hc).2 a ha

#print axioms p29
end AllDigits29

