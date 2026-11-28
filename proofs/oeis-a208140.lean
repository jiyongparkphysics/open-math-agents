import OMAStatements.S_oeis_a208140
import Mathlib

/-! Split each row into its odd and even columns. Each triple is an initial run of ones. Below the first row the two runs can only shorten. -/

namespace OMA.ArrayCurves

theorem curve_card (n : ℕ) : Nat.card {f : Fin n → Fin 4 // Antitone f} = (n + 3).choose 3 := by
  let pack (f : {f : Fin n → Fin 4 // Antitone f}) : Sym (Fin 4) n :=
    ⟨(List.ofFn f.val : Multiset (Fin 4)), by simp⟩
  have hinj : Function.Injective pack := by
    intro f g h
    have hp : (List.ofFn f.val).Perm (List.ofFn g.val) := Multiset.coe_eq_coe.mp
      (congrArg (fun s : Sym (Fin 4) n => (s : Multiset (Fin 4))) h)
    exact Subtype.ext (List.ofFn_injective (hp.eq_of_pairwise'
      f.property.sortedGE_ofFn.pairwise g.property.sortedGE_ofFn.pairwise))
  have hsurj : Function.Surjective pack := by
    rintro ⟨s, hs⟩
    let l := s.sort (· ≥ ·)
    have hl : l.length = n := by simpa [l] using hs
    let f : Fin n → Fin 4 := fun i => l.get (i.cast hl.symm)
    have hsorted : l.SortedGE := (Multiset.pairwise_sort _ _).sortedGE
    have hf : Antitone f := fun i j hij => hsorted.antitone_get (show i.cast hl.symm ≤ j.cast hl.symm from hij)
    have hlist : List.ofFn f = l := by
      apply List.ext_getElem
      · simpa using hl.symm
      · intro i h₁ h₂
        simp [f]
    refine ⟨⟨f, hf⟩, Sym.coe_injective ?_⟩
    change (↑(List.ofFn f) : Multiset (Fin 4)) = s
    rw [hlist]
    exact Multiset.sort_eq _ _
  rw [Nat.card_congr (Equiv.ofBijective pack ⟨hinj, hsurj⟩), Sym.natCard_sym_eq_choose, Nat.card_fin]
  rw [show 4 + n - 1 = n + 3 by omega, Nat.choose_symm_add]

end OMA.ArrayCurves

namespace OMA.S_oeis_a208140

abbrev Row := Fin 6 → Fin 2
abbrev Code := Fin 4 × Fin 4

def readRow (r : Row) (j : ℕ) : ℕ := if hj : j < 6 then r ⟨j,hj⟩ else 0

def horizontal (r : Row) : Bool := decide (∀ k : Fin 4, let j := k.val;
  (readRow r j, readRow r (j+1), readRow r (j+2)) ≠ (0,0,1) ∧
  (readRow r j, readRow r (j+1), readRow r (j+2)) ≠ (0,1,1))

def bits (c : Code) (j : Fin 6) : Fin 2 :=
  if j.val / 2 < (if j.val % 2 = 0 then c.1.val else c.2.val) then 1 else 0

def encode (r : Row) : Code :=
  (Fin.ofNat 4 (r 0 + (r 2 : ℕ) + r 4), Fin.ofNat 4 (r 1 + (r 3 : ℕ) + r 5))

private theorem encode_bits : ∀ c, encode (bits c) = c := by decide +kernel
private theorem horiz_bits : ∀ c, horizontal (bits c) = true := by decide +kernel
private theorem bits_encode : ∀ r : Row, horizontal r = true → ∀ j, bits (encode r) j = r j := by
  decide +kernel
private theorem bits_le : ∀ u v : Code, (∀ j, bits u j ≤ bits v j) ↔ u ≤ v := by
  decide +kernel

private theorem vertical_iff : ∀ p q r : Fin 2,
    (((p : ℕ), (q : ℕ), (r : ℕ)) ≠ (0,0,1) ∧
     ((p : ℕ), (q : ℕ), (r : ℕ)) ≠ (1,0,1)) ↔ r ≤ q := by decide

private theorem get_read {n : ℕ} (x : Fin n → Row) {i : ℕ} (hi : i < n) (j : ℕ) :
    get x i j = readRow (x ⟨i,hi⟩) j := by
  by_cases hj : j < 6 <;> simp [get, readRow, hi, hj]

private theorem avoids_iff {n : ℕ} (x : Fin (n+1) → Row) :
    avoids x = true ↔ (∀ i, horizontal (x i) = true) ∧
      ∀ j : Fin 6, Antitone (fun i : Fin n => x i.succ j) := by
  simp only [avoids, decide_eq_true_eq]
  constructor
  · rintro ⟨hh,hv⟩
    constructor
    · intro i
      unfold horizontal
      apply decide_eq_true
      intro j
      simpa only [get_read x i.isLt] using hh i.val i.isLt j.val j.isLt
    · intro j
      cases n with
      | zero => exact fun i => Fin.elim0 i
      | succ n =>
        apply Fin.antitone_iff_succ_le.mpr
        intro i
        have h := hv i.val (by omega) j.val j.isLt
        have h0 : i.val < n+1+1 := by omega
        have h1 : i.val+1 < n+1+1 := by omega
        have h2 : i.val+2 < n+1+1 := by omega
        simp only [get, dif_pos (And.intro h0 j.isLt), dif_pos (And.intro h1 j.isLt),
          dif_pos (And.intro h2 j.isLt), vertical_iff] at h
        convert h using 2 <;> congr 1
  · rintro ⟨hh,hv⟩
    constructor
    · intro i hi j hj
      have h := hh ⟨i,hi⟩
      simp only [horizontal, decide_eq_true_eq] at h
      simpa only [get_read x hi] using h ⟨j,hj⟩
    · intro i hi j hj
      have h0 : i < n+1 := by omega
      have h1 : i+1 < n+1 := by omega
      have h2 : i+2 < n+1 := by omega
      simp only [get, dif_pos (And.intro h0 hj), dif_pos (And.intro h1 hj),
        dif_pos (And.intro h2 hj), vertical_iff]
      exact hv ⟨j,hj⟩ (show (⟨i,by omega⟩ : Fin n) ≤ ⟨i+1,by omega⟩ from by simp)

abbrev Curve (n : ℕ) := {f : Fin n → Fin 4 // Antitone f}

private def pack {n : ℕ} (x : {x : Fin (n+1) → Row // avoids x = true}) :
    Code × Curve n × Curve n := by
  have hh := ((avoids_iff x.val).mp x.property).1
  have hv := ((avoids_iff x.val).mp x.property).2
  have hm : Antitone (fun i : Fin n => encode (x.val i.succ)) := by
    intro i k hik
    apply (bits_le _ _).mp
    intro j
    rw [bits_encode _ (hh k.succ), bits_encode _ (hh i.succ)]
    exact hv j hik
  exact ⟨encode (x.val 0),
    ⟨fun i => (encode (x.val i.succ)).1, fun i j hij => (hm hij).1⟩,
    ⟨fun i => (encode (x.val i.succ)).2, fun i j hij => (hm hij).2⟩⟩

private def unpack {n : ℕ} (p : Code × Curve n × Curve n) :
    {x : Fin (n+1) → Row // avoids x = true} := by
  let f : Fin n → Code := fun i => (p.2.1.val i, p.2.2.val i)
  refine ⟨Fin.cons (bits p.1) (fun i => bits (f i)), (avoids_iff _).mpr ⟨?_, ?_⟩⟩
  · intro i
    refine Fin.cases ?_ (fun k => ?_) i <;> simpa using horiz_bits _
  · intro j i k hik
    simpa using (bits_le (f k) (f i)).mpr ⟨p.2.1.property hik, p.2.2.property hik⟩ j

private def arrayEquiv (n : ℕ) : {x : Fin (n+1) → Row // avoids x = true} ≃
    (Code × Curve n × Curve n) where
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
    rcases p with ⟨c, u, v⟩
    apply Prod.ext
    · simpa [unpack, pack] using encode_bits c
    apply Prod.ext <;> apply Subtype.ext <;> funext i
    · simpa [unpack, pack] using congrArg Prod.fst (encode_bits (u.val i, v.val i))
    · simpa [unpack, pack] using congrArg Prod.snd (encode_bits (u.val i, v.val i))

theorem count_by_curves (n : ℕ) :
    a (n+1) = ((16 * (Nat.card (Curve n))^2 : ℕ) : ℤ) := by
  classical
  unfold a
  congr 1
  rw [← Fintype.card_subtype]
  rw [← Nat.card_eq_fintype_card, Nat.card_congr (arrayEquiv n)]
  simp [sq, Code]

theorem closed_form (n : ℕ) (hn : 0 < n) :
    a n = (16 * ((n+2).choose 3)^2 : ℕ) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
  rw [count_by_curves, show Nat.card (Curve k) = (k+3).choose 3 from OMA.ArrayCurves.curve_card k]

end OMA.S_oeis_a208140

namespace OMA.S_oeis_a208140

open PowerSeries

private def countPoly (x : ℚ) := (4/9 : ℚ) * (x * (x+1) * (x+2))^2

private theorem cast_count_formula (n : ℕ) :
    ((16 * ((n+2).choose 3)^2 : ℕ) : ℚ) = countPoly n := by
  have h := Nat.descFactorial_eq_factorial_mul_choose (n+2) 3
  norm_num [Nat.descFactorial_succ, Nat.factorial] at h
  have h' : (n : ℚ) * (n+1) * (n+2) = 6 * ((n+2).choose 3 : ℕ) := by
    exact_mod_cast (by nlinarith only [h] : n * (n+1) * (n+2) = 6 * (n+2).choose 3)
  push_cast
  unfold countPoly
  rw [h']
  ring

private theorem countPoly_recurrence (n : ℕ) (hn : 8 ≤ n) :
    countPoly n = 7*countPoly (n-1 : ℕ) - 21*countPoly (n-2 : ℕ) +
    35*countPoly (n-3 : ℕ) - 35*countPoly (n-4 : ℕ) + 21*countPoly (n-5 : ℕ) -
    7*countPoly (n-6 : ℕ) + countPoly (n-7 : ℕ) := by
  simp only [countPoly, Nat.cast_sub (show 1 ≤ n by omega), Nat.cast_sub (show 2 ≤ n by omega),
    Nat.cast_sub (show 3 ≤ n by omega), Nat.cast_sub (show 4 ≤ n by omega),
    Nat.cast_sub (show 5 ≤ n by omega), Nat.cast_sub (show 6 ≤ n by omega),
    Nat.cast_sub (show 7 ≤ n by omega), Nat.cast_ofNat]
  ring

theorem formulas_from_closed (a : ℕ → ℤ)
    (hc : ∀ n : ℕ, 0 < n → a n = (16 * ((n+2).choose 3)^2 : ℕ)) :
    (PowerSeries.mk (fun n => if n < 1 then 0 else (a n : ℚ)) * ((1 - X) ^ 7 : PowerSeries ℚ) =
       16 * X * (1 + X) * (1 + 8 * X + X ^ 2)) ∧
    (∀ n : ℕ, 8 ≤ n → (a n : ℚ) = 7 * a (n - 1) - 21 * a (n - 2) +
      35 * a (n - 3) - 35 * a (n - 4) + 21 * a (n - 5) - 7 * a (n - 6) + a (n - 7)) := by
  have ha (n : ℕ) (hn : 0 < n) : (a n : ℚ) = countPoly n := by
    rw [hc n hn, Int.cast_natCast, cast_count_formula]
  have hv (n : ℕ) : (if n < 1 then 0 else (a n : ℚ)) = countPoly n := by
    cases n with
    | zero => norm_num [countPoly]
    | succ n => simpa using ha _ (Nat.zero_lt_succ n)
  constructor
  · let F : PowerSeries ℚ := PowerSeries.mk fun n => if n < 1 then 0 else (a n : ℚ)
    change F * _ = _
    have lhs : F * (1-X)^7 = F - 7 • (F*X^1) + 21 • (F*X^2) -
        35 • (F*X^3) + 35 • (F*X^4) - 21 • (F*X^5) + 7 • (F*X^6) - F*X^7 := by
      simp only [nsmul_eq_mul]; ring
    have rhs : 16*X*(1+X)*(1+8*X+X^2 : PowerSeries ℚ) =
        16 • X^1 + 144 • X^2 + 144 • X^3 + 16 • X^4 := by
      simp only [nsmul_eq_mul]; ring
    rw [lhs, rhs]
    ext n
    simp only [map_add, map_sub, map_nsmul, coeff_mul_X_pow', coeff_X_pow,
      F, coeff_mk, hv]
    by_cases hn : 8 ≤ n
    · simp only [if_pos (show 1 ≤ n by omega), if_pos (show 2 ≤ n by omega),
        if_pos (show 3 ≤ n by omega), if_pos (show 4 ≤ n by omega),
        if_pos (show 5 ≤ n by omega), if_pos (show 6 ≤ n by omega), if_pos (show 7 ≤ n by omega),
        if_neg (show n ≠ 1 by omega), if_neg (show n ≠ 2 by omega),
        if_neg (show n ≠ 3 by omega), if_neg (show n ≠ 4 by omega), nsmul_eq_mul]
      norm_num only [Nat.cast_ofNat, mul_zero, add_zero]
      linear_combination countPoly_recurrence n hn
    · interval_cases n <;> norm_num [countPoly]
  · intro n hn
    rw [ha n (by omega), ha (n-1) (by omega), ha (n-2) (by omega), ha (n-3) (by omega),
      ha (n-4) (by omega), ha (n-5) (by omega), ha (n-6) (by omega), ha (n-7) (by omega)]
    exact countPoly_recurrence n hn

end OMA.S_oeis_a208140

theorem OMA.solution : type_of% @OMA.S_oeis_a208140.main := by
  exact OMA.S_oeis_a208140.formulas_from_closed _ OMA.S_oeis_a208140.closed_form
