import OMAStatements.S_oeis_a207258
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Module.LinearMap.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Order.Fin.Basic
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic.NormNum
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.Ring
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.RingTheory.Polynomial.Pochhammer
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.LinearCombination

/-!
Proof of the generating function and recurrence in A207258. Transposition turns
the seven-bit columns into rows. After the first row the rows form a weakly
descending chain. The finite chain calculation below gives the eight
coefficients of the binomial expansion.

The general BinaryChains lemmas are reused from the A209649 proof, with the
new row language and chain counts supplied here.
-/

/-!
The transposed seven-bit columns are the states of a descending chain. The
chain equivalences and the finite encoding adapt our A209649 proof (commit
9509c73d79ae7f615b090582066dde49ebbdce71), itself based on A208140
(commit 43e1d4751fb3b80ac147446edb92affa0c2f38a7).
-/

namespace OMA.BinaryChains

variable {A B : Type*} [Preorder B] (f : A → B)

abbrev Chain (n : ℕ) := {g : Fin n → A // Antitone (f ∘ g)}
abbrev Tail (p : A) (n : ℕ) :=
  {g : Fin n → A // Antitone (f ∘ g) ∧ ∀ k, f (g k) ≤ f p}

def extend {n : ℕ} (p : A) (u : Tail f p n) : Chain f (n+1) :=
  ⟨Fin.cons p u.val, by
    intro i j hij
    cases i using Fin.cases <;> cases j using Fin.cases
    · exact le_rfl
    · exact u.property.2 _
    · exact False.elim (by simp at hij)
    · exact u.property.1 (Fin.succ_le_succ_iff.mp hij)⟩

def drop {n : ℕ} (u : Chain f (n+1)) : Tail f (u.val 0) n :=
  ⟨fun i => u.val i.succ, (fun _ _ h => u.property (Fin.succ_le_succ_iff.mpr h)),
    fun i => u.property (Fin.zero_le i.succ)⟩

def splitChain (n : ℕ) : Chain f (n+1) ≃ (p : A) × Tail f p n where
  toFun u := ⟨u.val 0, drop f u⟩
  invFun z := extend f z.1 z.2
  left_inv u := by
    apply Subtype.ext
    funext i
    cases i using Fin.cases <;> rfl
  right_inv z := by rcases z with ⟨p, ⟨u,h⟩⟩; rfl

def splitTail (p : A) (n : ℕ) : Tail f p (n+1) ≃
    (q : {q : A // f q ≤ f p}) × Tail f q.val n where
  toFun u := ⟨⟨u.val 0, u.property.2 0⟩, drop f ⟨u.val, u.property.1⟩⟩
  invFun z :=
    ⟨(extend f z.1.val z.2).val, (extend f z.1.val z.2).property, by
      intro i
      cases i using Fin.cases with
      | zero => exact z.1.property
      | succ k => exact (z.2.property.2 k).trans z.1.property⟩
  left_inv u := by
    apply Subtype.ext
    funext i
    cases i using Fin.cases <;> rfl
  right_inv z := by rcases z with ⟨⟨q,hq⟩,⟨u,hu⟩⟩; rfl

theorem tail_zero (p : A) : Nat.card (Tail f p 0) = 1 := by
  let e : Tail f p 0 ≃ Unit :=
    { toFun := fun _ => ()
      invFun := fun _ => ⟨Fin.elim0, (fun i => i.elim0), fun i => i.elim0⟩
      left_inv := fun _ => Subtype.ext (funext fun i => i.elim0)
      right_inv := fun _ => rfl }
  simpa using Nat.card_congr e

theorem chain_zero : Nat.card (Chain f 0) = 1 := by
  let e : Chain f 0 ≃ Unit :=
    { toFun := fun _ => ()
      invFun := fun _ => ⟨Fin.elim0, fun i => i.elim0⟩
      left_inv := fun _ => Subtype.ext (funext fun i => i.elim0)
      right_inv := fun _ => rfl }
  simpa using Nat.card_congr e

variable [Fintype A] [DecidableLE B]

def step : (A → ℕ) →ₗ[ℕ] (A → ℕ) where
  toFun g p := ∑ q : {q : A // f q ≤ f p}, g q.val
  map_add' g h := by funext p; exact Finset.sum_add_distrib
  map_smul' c g := by funext p; exact (Finset.mul_sum _ _ _).symm

theorem tail_succ (n : ℕ) :
    (fun p => Nat.card (Tail f p (n+1))) = step f (fun p => Nat.card (Tail f p n)) := by
  funext p
  exact (Nat.card_congr (splitTail f p n)).trans Nat.card_sigma

omit [DecidableLE B] in
theorem chain_card_succ (n : ℕ) : Nat.card (Chain f (n+1)) = ∑ p, Nat.card (Tail f p n) :=
  (Nat.card_congr (splitChain f n)).trans Nat.card_sigma

end OMA.BinaryChains

namespace OMA.S_oeis_a207258

open OMA.BinaryChains

abbrev Row := Fin 7 → Fin 2
abbrev Code := Fin 42

local instance : DecidableLE Row := fun a b => inferInstanceAs (Decidable (∀ j, a j ≤ b j))

private def readRow (r : Row) (j : ℕ) : ℕ := if hj : j < 7 then r ⟨j,hj⟩ else 0

private def horizontal (r : Row) : Bool := decide (∀ k : Fin 5, let j := k.val;
  (readRow r j, readRow r (j+1), readRow r (j+2)) ≠ (0,1,0) ∧
  (readRow r j, readRow r (j+1), readRow r (j+2)) ≠ (1,0,1))

/-- Binary masks for the admissible rows in increasing order. -/
def masks : Array ℕ := #[0, 1, 3, 6, 7, 12, 14, 15, 24, 25, 28, 30, 31, 48, 49, 51, 56, 57, 60, 62, 63, 64, 65, 67, 70, 71, 76, 78, 79, 96, 97, 99, 102, 103, 112, 113, 115, 120, 121, 124, 126, 127]
def bits (c : Code) (j : Fin 7) : Fin 2 :=
  if (masks[c.val]!).testBit j.val then 1 else 0

private def encode (r : Row) : Code :=
  let word := ∑ j : Fin 7, (r j).val * 2^j.val
  Fin.ofNat 42 ((#[0, 1, 0, 2, 0, 0, 3, 4, 0, 0, 0, 0, 5, 0, 6, 7, 0, 0, 0, 0, 0, 0, 0, 0, 8, 9, 0, 0, 10, 0, 11, 12, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 13, 14, 0, 15, 0, 0, 0, 0, 16, 17, 0, 0, 18, 0, 19, 20, 21, 22, 0, 23, 0, 0, 24, 25, 0, 0, 0, 0, 26, 0, 27, 28, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 29, 30, 0, 31, 0, 0, 32, 33, 0, 0, 0, 0, 0, 0, 0, 0, 34, 35, 0, 36, 0, 0, 0, 0, 37, 38, 0, 0, 39, 0, 40, 41] : Array ℕ)[word]!)

set_option maxRecDepth 10000 in
private theorem encode_bits : ∀ c, encode (bits c) = c := by decide +kernel
set_option maxRecDepth 10000 in
private theorem horiz_bits : ∀ c, horizontal (bits c) = true := by decide +kernel
set_option maxRecDepth 10000 in
private theorem bits_encode : ∀ r : Row, horizontal r = true → ∀ j, bits (encode r) j = r j := by
  decide +kernel
private theorem vertical_iff : ∀ p q r : Fin 2,
    (((p : ℕ), (q : ℕ), (r : ℕ)) ≠ (0,0,1) ∧
     ((p : ℕ), (q : ℕ), (r : ℕ)) ≠ (1,0,1)) ↔ r ≤ q := by decide

/-- Transpose a board so that its seven-bit columns become the row states
    of the antitone chain. -/
def transposeBoard (n : ℕ) : (Fin 7 → Fin n → Fin 2) ≃ (Fin n → Row) where
  toFun x i j := x j i
  invFun x j i := x i j
  left_inv _ := rfl
  right_inv _ := rfl

private def transposedAvoids {n : ℕ} (x : Fin n → Row) : Bool :=
  avoids ((transposeBoard n).symm x)

private def transposeValid (n : ℕ) : {x : Fin 7 → Fin n → Fin 2 // avoids x = true} ≃
    {x : Fin n → Row // transposedAvoids x = true} where
  toFun x := ⟨transposeBoard n x.val,x.property⟩
  invFun x := ⟨(transposeBoard n).symm x.val,x.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

private theorem get_read {n : ℕ} (x : Fin n → Row) {i : ℕ} (hi : i < n) (j : ℕ) :
    get ((transposeBoard n).symm x) j i = readRow (x ⟨i,hi⟩) j := by
  by_cases hj : j < 7 <;> simp [get, readRow, hi, hj, transposeBoard]

private theorem avoids_iff {n : ℕ} (x : Fin (n+1) → Row) :
    transposedAvoids x = true ↔ (∀ i, horizontal (x i) = true) ∧
      ∀ j : Fin 7, Antitone (fun i : Fin n => x i.succ j) := by
  simp only [transposedAvoids, avoids, decide_eq_true_eq]
  constructor
  · rintro ⟨hv,hh⟩
    constructor
    · intro i
      unfold horizontal
      apply decide_eq_true
      intro j
      simpa only [get_read x i.isLt] using hh j.val j.isLt i.val i.isLt
    · intro j
      cases n with
      | zero => exact fun i => Fin.elim0 i
      | succ n =>
        apply Fin.antitone_iff_succ_le.mpr
        intro i
        have h := hv j.val j.isLt i.val (by omega)
        have h0 : i.val < n+1+1 := by omega
        have h1 : i.val+1 < n+1+1 := by omega
        have h2 : i.val+2 < n+1+1 := by omega
        simp only [get, dif_pos (And.intro j.isLt h0), dif_pos (And.intro j.isLt h1),
          dif_pos (And.intro j.isLt h2), vertical_iff] at h
        convert h using 2 <;> congr 1
  · rintro ⟨hh,hv⟩
    constructor
    · intro j hj i hi
      have h0 : i < n+1 := by omega
      have h1 : i+1 < n+1 := by omega
      have h2 : i+2 < n+1 := by omega
      simp only [get, dif_pos (And.intro hj h0), dif_pos (And.intro hj h1),
        dif_pos (And.intro hj h2), vertical_iff]
      exact hv ⟨j,hj⟩ (show (⟨i,by omega⟩ : Fin n) ≤ ⟨i+1,by omega⟩ from by simp)
    · intro j hj i hi
      have h := hh ⟨i,hi⟩
      simp only [horizontal, decide_eq_true_eq] at h
      simpa only [get_read x hi] using h ⟨j,hj⟩

private def pack {n : ℕ} (x : {x : Fin (n+1) → Row // transposedAvoids x = true}) :
    Code × Chain bits n := by
  have hh := ((avoids_iff x.val).mp x.property).1
  have hv := ((avoids_iff x.val).mp x.property).2
  refine ⟨encode (x.val 0), ⟨fun k => encode (x.val k.succ), ?_⟩⟩
  intro i k hik j
  change bits (encode _) j ≤ bits (encode _) j
  rw [bits_encode _ (hh _) j, bits_encode _ (hh _) j]
  exact hv j hik

private def unpack {n : ℕ} (p : Code × Chain bits n) :
    {x : Fin (n+1) → Row // transposedAvoids x = true} := by
  refine ⟨Fin.cons (bits p.1) (fun k => bits (p.2.val k)), (avoids_iff _).mpr ⟨?_, ?_⟩⟩
  · intro i
    refine Fin.cases ?_ (fun k => ?_) i <;> simpa using horiz_bits _
  · intro j i k hik
    exact p.2.property hik j

private def arrayEquiv (n : ℕ) : {x : Fin (n+1) → Row // transposedAvoids x = true} ≃
    Code × Chain bits n where
  toFun := pack
  invFun := unpack
  left_inv x := by
    apply Subtype.ext
    funext i j
    have hh := ((avoids_iff _).mp x.property).1
    refine Fin.cases ?_ (fun k => ?_) i
    · simpa [unpack, pack] using bits_encode _ (hh 0) j
    · simpa [unpack, pack] using bits_encode _ (hh k.succ) j
  right_inv p := by
    rcases p with ⟨c,g⟩
    apply Prod.ext
    · exact encode_bits c
    · apply Subtype.ext
      funext i
      exact encode_bits (g.val i)

theorem count_by_chains (n : ℕ) : a (n+1) = ((42 * Nat.card (Chain bits n) : ℕ) : ℤ) := by
  classical
  unfold a
  congr 1
  rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card, Nat.card_congr ((transposeValid (n+1)).trans (arrayEquiv n))]
  simp [Code]

theorem count_one : a 1 = 42 := by
  rw [count_by_chains 0, chain_zero]
  norm_num


end OMA.S_oeis_a207258

namespace OMA.S_oeis_a207258

open OMA.BinaryChains

local instance countsDecidableLE : DecidableLE Row := fun x y =>
  inferInstanceAs (Decidable (∀ j, x j ≤ y j))

private theorem scaled (n : ℕ) (v : Code → ℕ) (p : Code) : (n • v) p = n * v p :=
  nsmul_eq_mul n (v p)

/- For each admissible row, b_r is the number of strict chains of r+1 rows
starting at that row. The transfer identities below certify all entries. -/
private def b0 (_ : Code) : ℕ := 1

private def b1 (c : Code) : ℕ :=
  (#[0, 1, 2, 1, 4, 1, 3, 7, 1, 3, 3, 6, 12, 1,
     3, 5, 3, 7, 6, 10, 20, 1, 3, 5, 3, 9, 3, 7,
     15, 2, 5, 8, 5, 14, 4, 9, 14, 7, 15, 12, 20, 41] : Array ℕ)[c.val]!

private def b2 (c : Code) : ℕ :=
  (#[0, 0, 1, 0, 4, 0, 2, 12, 0, 2, 2, 9, 32, 0,
     2, 7, 2, 12, 9, 25, 79, 0, 2, 7, 2, 20, 2, 12,
     50, 1, 7, 19, 7, 49, 4, 20, 49, 12, 50, 32, 79, 260] : Array ℕ)[c.val]!

private def b3 (c : Code) : ℕ :=
  (#[0, 0, 0, 0, 1, 0, 0, 7, 0, 0, 0, 4, 32, 0,
     0, 3, 0, 6, 4, 24, 121, 0, 0, 3, 0, 16, 0, 6,
     64, 0, 3, 18, 3, 70, 1, 16, 70, 7, 64, 32, 121, 624] : Array ℕ)[c.val]!

private def b4 (c : Code) : ℕ :=
  (#[0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 12, 0,
     0, 0, 0, 0, 0, 8, 81, 0, 0, 0, 0, 4, 0, 0,
     33, 0, 0, 6, 0, 44, 0, 4, 44, 1, 33, 12, 81, 696] : Array ℕ)[c.val]!

private def b5 (c : Code) : ℕ :=
  (#[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0,
     0, 0, 0, 0, 0, 0, 21, 0, 0, 0, 0, 0, 0, 0,
     5, 0, 0, 0, 0, 10, 0, 0, 10, 0, 5, 1, 21, 364] : Array ℕ)[c.val]!

private def b6 (c : Code) : ℕ :=
  (#[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
     0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0,
     0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 74] : Array ℕ)[c.val]!

private def b7 (c : Code) : ℕ :=
  (#[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
     0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
     0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2] : Array ℕ)[c.val]!

set_option maxRecDepth 15000 in
private theorem step_b0 : step bits b0 = b0 + b1 := by
  funext p
  exact (by decide +kernel : ∀ p, step bits b0 p = (b0 + b1) p) p

set_option maxRecDepth 15000 in
private theorem step_b1 : step bits b1 = b1 + b2 := by
  funext p
  exact (by decide +kernel : ∀ p, step bits b1 p = (b1 + b2) p) p

set_option maxRecDepth 15000 in
private theorem step_b2 : step bits b2 = b2 + b3 := by
  funext p
  exact (by decide +kernel : ∀ p, step bits b2 p = (b2 + b3) p) p

set_option maxRecDepth 15000 in
private theorem step_b3 : step bits b3 = b3 + b4 := by
  funext p
  exact (by decide +kernel : ∀ p, step bits b3 p = (b3 + b4) p) p

set_option maxRecDepth 15000 in
private theorem step_b4 : step bits b4 = b4 + b5 := by
  funext p
  exact (by decide +kernel : ∀ p, step bits b4 p = (b4 + b5) p) p

set_option maxRecDepth 15000 in
private theorem step_b5 : step bits b5 = b5 + b6 := by
  funext p
  exact (by decide +kernel : ∀ p, step bits b5 p = (b5 + b6) p) p

set_option maxRecDepth 15000 in
private theorem step_b6 : step bits b6 = b6 + b7 := by
  funext p
  exact (by decide +kernel : ∀ p, step bits b6 p = (b6 + b7) p) p

set_option maxRecDepth 15000 in
private theorem step_b7 : step bits b7 = b7 := by
  funext p
  exact (by decide +kernel : ∀ p, step bits b7 p = (b7) p) p

private theorem tails (n : ℕ) : (fun p => Nat.card (Tail bits p n)) =
    n.choose 0 • b0 + n.choose 1 • b1 + n.choose 2 • b2 + n.choose 3 • b3 + n.choose 4 • b4 + n.choose 5 • b5 + n.choose 6 • b6 + n.choose 7 • b7 := by
  induction n with
  | zero =>
    simpa only [Nat.choose_zero_right, Nat.choose_zero_succ, zero_smul, one_smul, add_zero,
      tail_zero] using (show (fun _ : Code => (1 : ℕ)) = b0 from rfl)
  | succ n ih =>
    rw [tail_succ, ih]
    simp only [map_add, map_smul, step_b0, step_b1, step_b2, step_b3, step_b4, step_b5, step_b6, step_b7]
    funext p
    simp only [Pi.add_apply, scaled, Nat.choose_succ_succ, Nat.choose_zero_right]
    ring

private theorem total_b0 : ∑ p, b0 p = 42 := by decide +kernel

private theorem total_b1 : ∑ p, b1 p = 301 := by decide +kernel

private theorem total_b2 : ∑ p, b2 p = 884 := by decide +kernel

private theorem total_b3 : ∑ p, b3 p = 1320 := by decide +kernel

private theorem total_b4 : ∑ p, b4 p = 1060 := by decide +kernel

private theorem total_b5 : ∑ p, b5 p = 438 := by decide +kernel

private theorem total_b6 : ∑ p, b6 p = 76 := by decide +kernel

private theorem total_b7 : ∑ p, b7 p = 2 := by decide +kernel

/-- The coefficient of the j-th binomial counts strict chains of j+1 admissible rows. -/
theorem count_tail (n : ℕ) : a (n+2) =
    (42 * (42 * n.choose 0 + 301 * n.choose 1 + 884 * n.choose 2 + 1320 * n.choose 3 + 1060 * n.choose 4 + 438 * n.choose 5 + 76 * n.choose 6 + 2 * n.choose 7) : ℕ) := by
  have h := congrArg (fun v : Code → ℕ => ∑ p, v p) (tails n)
  simp only [Pi.add_apply, scaled, Finset.sum_add_distrib, ← Finset.mul_sum,
    total_b0, total_b1, total_b2, total_b3, total_b4, total_b5, total_b6, total_b7] at h
  rw [count_by_chains (n+1), chain_card_succ, h]
  push_cast
  ring

end OMA.S_oeis_a207258

namespace OMA.S_oeis_a207258

open PowerSeries

/-- Falling factorial basis for the binomial expansion of the count. -/
private def falling (x : ℚ) : ℕ → ℚ
  | 0 => 1
  | k + 1 => falling x k * (x - k)

private theorem cast_choose_falling (n k : ℕ) :
    (n.choose k : ℚ) = falling n k / k.factorial := by
  rw [Nat.cast_choose_eq_descPochhammer_div ℚ]
  congr 1
  induction k with
  | zero => simp [falling]
  | succ k ih => rw [descPochhammer_succ_eval, ih, falling]

private def countPoly (x : ℚ) : ℚ := (4/5)*x + (42/5)*x^2 - (644/15)*x^3 + (119/4)*x^4 + (2527/60)*x^5 + (77/20)*x^6 + (1/60)*x^7

private theorem poly_recurrence (n : ℕ) (hn : 9 ≤ n) :
    countPoly n = 8 * countPoly (n - 1 : ℕ) - 28 * countPoly (n - 2 : ℕ) + 56 * countPoly (n - 3 : ℕ) - 70 * countPoly (n - 4 : ℕ) + 56 * countPoly (n - 5 : ℕ) - 28 * countPoly (n - 6 : ℕ) + 8 * countPoly (n - 7 : ℕ) - countPoly (n - 8 : ℕ) := by
  simp only [countPoly, Nat.cast_sub (show 1 ≤ n by omega), Nat.cast_sub (show 2 ≤ n by omega), Nat.cast_sub (show 3 ≤ n by omega), Nat.cast_sub (show 4 ≤ n by omega), Nat.cast_sub (show 5 ≤ n by omega), Nat.cast_sub (show 6 ≤ n by omega), Nat.cast_sub (show 7 ≤ n by omega), Nat.cast_sub (show 8 ≤ n by omega), Nat.cast_ofNat]
  ring

theorem formulas_from_counts (a : ℕ → ℤ)
    (h₁ : a 1 = 42)
    (h₂ : ∀ n : ℕ, a (n + 2) = (42 * (42 * n.choose 0 + 301 * n.choose 1 + 884 * n.choose 2 + 1320 * n.choose 3 + 1060 * n.choose 4 + 438 * n.choose 5 + 76 * n.choose 6 + 2 * n.choose 7) : ℕ)) :
    (PowerSeries.mk (fun n => if n < 1 then 0 else (a n : ℚ)) * ((1 - X) ^ 8 : PowerSeries ℚ) = 42 * X * (1 + 34 * X + 35 * X ^ 2 - 96 * X ^ 3 + 15 * X ^ 4 + 14 * X ^ 5 - X ^ 6)) ∧
    (∀ n : ℕ, 9 ≤ n → (a n : ℚ) = 8 * a (n - 1) - 28 * a (n - 2) + 56 * a (n - 3) - 70 * a (n - 4) + 56 * a (n - 5) - 28 * a (n - 6) + 8 * a (n - 7) - a (n - 8)) := by
  have ha (n : ℕ) (hn : 0 < n) : (a n : ℚ) = countPoly n := by
    cases n with
    | zero => omega
    | succ n =>
      cases n with
      | zero => rw [h₁]; norm_num [countPoly]
      | succ n =>
        rw [h₂ n]
        push_cast
        simp only [cast_choose_falling]
        norm_num [countPoly, falling, Nat.factorial]
        ring
  constructor
  · let F : PowerSeries ℚ := PowerSeries.mk fun n => if n < 1 then 0 else (a n : ℚ)
    change F * _ = _
    have lhs : F * (1-X)^8 = F - 8 • (F * X^1) + 28 • (F * X^2) - 56 • (F * X^3) + 70 • (F * X^4) - 56 • (F * X^5) + 28 • (F * X^6) - 8 • (F * X^7) + (F * X^8) := by
      simp only [nsmul_eq_mul]; ring
    have rhs : (42 * X * (1 + 34 * X + 35 * X ^ 2 - 96 * X ^ 3 + 15 * X ^ 4 + 14 * X ^ 5 - X ^ 6) : PowerSeries ℚ) = 42 • X^1 + 1428 • X^2 + 1470 • X^3 - 4032 • X^4 + 630 • X^5 + 588 • X^6 - 42 • X^7 := by
      simp only [nsmul_eq_mul]; ring
    have hv (n : ℕ) : (if n < 1 then 0 else (a n : ℚ)) =
        if n < 1 then 0 else countPoly n := by
      split <;> rename_i h
      · rfl
      · simpa [h] using ha n (by omega)
    rw [lhs, rhs]
    ext n
    simp only [map_add, map_sub, map_nsmul, coeff_mul_X_pow', coeff_X_pow,
      F, coeff_mk, hv]
    by_cases hn : 9 ≤ n
    · simp only [if_pos (show 1 ≤ n by omega), if_pos (show 2 ≤ n by omega), if_pos (show 3 ≤ n by omega), if_pos (show 4 ≤ n by omega), if_pos (show 5 ≤ n by omega), if_pos (show 6 ≤ n by omega), if_pos (show 7 ≤ n by omega), if_pos (show 8 ≤ n by omega),
        if_neg (show ¬ n < 1 by omega), if_neg (show ¬ n - 1 < 1 by omega), if_neg (show ¬ n - 2 < 1 by omega), if_neg (show ¬ n - 3 < 1 by omega), if_neg (show ¬ n - 4 < 1 by omega), if_neg (show ¬ n - 5 < 1 by omega), if_neg (show ¬ n - 6 < 1 by omega), if_neg (show ¬ n - 7 < 1 by omega), if_neg (show ¬ n - 8 < 1 by omega),
        if_neg (show n ≠ 1 by omega), if_neg (show n ≠ 2 by omega), if_neg (show n ≠ 3 by omega), if_neg (show n ≠ 4 by omega), if_neg (show n ≠ 5 by omega), if_neg (show n ≠ 6 by omega), if_neg (show n ≠ 7 by omega), nsmul_eq_mul]
      norm_num only [Nat.cast_ofNat, mul_zero, add_zero, sub_zero]
      linear_combination poly_recurrence n hn
    · interval_cases n <;> norm_num [countPoly]
  · intro n hn
    rw [ha n (by omega), ha (n - 1) (by omega), ha (n - 2) (by omega), ha (n - 3) (by omega), ha (n - 4) (by omega), ha (n - 5) (by omega), ha (n - 6) (by omega), ha (n - 7) (by omega), ha (n - 8) (by omega)]
    exact poly_recurrence n hn

end OMA.S_oeis_a207258

theorem OMA.solution : type_of% @OMA.S_oeis_a207258.main := by
  exact OMA.S_oeis_a207258.formulas_from_counts OMA.S_oeis_a207258.a
    OMA.S_oeis_a207258.count_one OMA.S_oeis_a207258.count_tail
