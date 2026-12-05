import OMAReductions.R_oeis_a374140_R1

/-!
# The finite cases of the symmetric Toeplitz permanent conjecture

A base-2^64 digit gives the exact permanent. A tree of partial band
permutations bounds all completions entrywise and certifies the minimum.
-/

namespace ToeplitzNine
open BigOperators Finset

def packed (n : ℕ) (w : List ℕ) : ℕ :=
  ((List.range n).map (fun j =>
    ((List.range n).map (fun i =>
      (if i = j then 1 else w.getD (Nat.dist i j - 1) 0) *
        2 ^ (64 * 2 ^ i))).sum)).prod / 2 ^ (64 * (2^n-1)) % 2 ^ 64

def packed9 := packed 9

end ToeplitzNine

namespace ToeplitzNine
open BigOperators Finset

theorem extract_digit {α : Type*} [Fintype α] (C E : α → ℕ) (b k : ℕ)
    (hb : 0 < b) (ht : ∑ i, C i < b) :
    (∑ i, C i * b ^ E i) / b ^ k % b = ∑ i, if E i = k then C i else 0 := by
  classical
  let L := ∑ i, if E i < k then C i * b ^ E i else 0
  let M := ∑ i, if E i = k then C i else 0
  let H := ∑ i, if k < E i then C i * b ^ (E i-(k+1)) else 0
  have hsum : (∑ i, C i * b ^ E i) = L + (M + H*b) * b^k := by
    dsimp only [L,M,H]
    rw [Nat.add_mul, Finset.sum_mul, Finset.sum_mul, Finset.sum_mul]
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rcases lt_trichotomy (E i) k with hl|he|hh
    · simp [hl, ne_of_lt hl, not_lt_of_ge hl.le]
    · simp [he]
    · have hl := not_lt_of_ge hh.le
      have hne := ne_of_gt hh
      simp only [hl, hne, hh, if_false, if_true, zero_mul, zero_add]
      have hx : E i = E i - (k+1) + (k+1) := by omega
      conv_lhs => rw [hx, pow_add, pow_succ]
      ring
  have hm : M < b := lt_of_le_of_lt (show M ≤ ∑ i, C i by
    apply Finset.sum_le_sum
    intro i _
    split <;> omega) ht
  have hlow : L < b^k := by
    by_cases hk : k=0
    · simp [L,hk]
    obtain ⟨d,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
    have hbound : L ≤ (∑ i, C i) * b^d := by
      rw [Finset.sum_mul]
      apply Finset.sum_le_sum
      intro i _
      split
      · apply Nat.mul_le_mul_left
        apply Nat.pow_le_pow_right hb
        omega
      · omega
    calc
      L ≤ _ := hbound
      _ < b * b^d := Nat.mul_lt_mul_of_pos_right ht (pow_pos hb d)
      _ = _ := by rw [pow_succ]; ring
  rw [hsum, Nat.add_mul_div_right _ _ (pow_pos hb k), Nat.div_eq_of_lt hlow,
      Nat.zero_add, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hm]

end ToeplitzNine

namespace ToeplitzNine
open BigOperators Finset

def radix : List ℕ → ℕ
  | [] => 0
  | a :: xs => a + 2 * radix xs

theorem radix_carry (xs : List ℕ) (c : ℕ) (he : c + radix xs + 1 = 2 ^ xs.length) :
    xs.length ≤ c + xs.sum ∧
      (c = 0 → xs.length = c + xs.sum → xs = List.replicate xs.length 1) := by
  induction xs generalizing c with
  | nil => simp
  | cons a xs ih =>
    simp only [radix, List.length_cons, pow_succ] at he
    let q := (c+a)/2
    have hq : q + radix xs + 1 = 2 ^ xs.length := by dsimp [q]; omega
    obtain ⟨hl, hcanon⟩ := ih q hq
    have hca : c+a=2*q+1 := by omega
    simp only [List.length_cons, List.sum_cons]
    constructor
    · omega
    · intro hc hs
      have z : q=0 := by omega
      have ha : a=1 := by omega
      have hxs := hcanon z (by omega)
      rw [List.replicate_succ, ha]
      exact congrArg (List.cons 1) hxs

theorem radix_ofFn {n : ℕ} (c : Fin n → ℕ) :
    radix (List.ofFn c) = ∑ j, c j * 2 ^ j.val := by
  induction n with
  | zero => simp [radix]
  | succ n ih =>
    rw [List.ofFn_succ, radix, ih, Fin.sum_univ_succ]
    simp only [Fin.val_zero, pow_zero, Nat.mul_one, Fin.val_succ, pow_succ, Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    ring

def exponent {n : ℕ} (f : Fin n → Fin n) : ℕ := ∑ j, 2 ^ (f j).val

theorem exponent_iff {n : ℕ} (f : Fin n → Fin n) :
    exponent f = 2 ^ n - 1 ↔ Function.Bijective f := by
  classical
  constructor
  · intro he
    let c : Fin n → ℕ := fun j => (univ.filter (fun i => f i = j)).card
    have hc : ∑ j, c j = n := by
      have h := Finset.card_eq_sum_card_fiberwise (s := (univ : Finset (Fin n)))
        (t := univ) (f := f) (fun i _ => Finset.mem_univ (f i))
      simpa [c] using h.symm
    have hv : ∑ j, c j * 2 ^ j.val = exponent f := by
      unfold exponent
      rw [← Finset.sum_fiberwise_of_maps_to (s := (univ : Finset (Fin n))) (t := univ)
        (g := f) (fun i _ => Finset.mem_univ (f i)) (fun i => 2 ^ (f i).val)]
      apply sum_congr rfl
      intro j _
      change (univ.filter (fun i => f i = j)).card * 2^j.val = _
      calc
       _ = ∑ i ∈ univ.filter (fun i => f i = j), 2^j.val := by simp
       _ = _ := by
        apply sum_congr rfl
        intro i hi
        rw [(Finset.mem_filter.mp hi).2]
    have hp : 0 < 2^n := pow_pos (by decide) _
    have hrad : 0 + radix (List.ofFn c) + 1 = 2^(List.ofFn c).length := by
      rw [radix_ofFn, hv, List.length_ofFn]; omega
    have ho := (radix_carry (List.ofFn c) 0 hrad).2 rfl (by simp [Fin.sum_ofFn,hc])
    have hsur : Function.Surjective f := by
      intro j
      have hm : c j ∈ List.ofFn c := List.mem_ofFn.mpr ⟨j,rfl⟩
      rw [ho] at hm
      have hj : c j = 1 := (List.mem_replicate.mp hm).2
      have hp' : 0 < (univ.filter (fun i => f i = j)).card := by change 0 < c j; omega
      obtain ⟨i,hi⟩ := Finset.card_pos.mp hp'
      exact ⟨i,(Finset.mem_filter.mp hi).2⟩
    exact ⟨(Finite.injective_iff_surjective).mpr hsur,hsur⟩
  · intro hf
    let e := Equiv.ofBijective f hf
    have heq := e.sum_comp (fun j : Fin n => 2 ^ j.val)
    change (∑ j, 2 ^ (e j).val) = _
    rw [heq]
    clear heq e hf f
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last]
      rw [ih, pow_succ]
      have hpos : 0 < 2^n := pow_pos (by decide) _
      omega

end ToeplitzNine

namespace ToeplitzNine
open BigOperators Finset

def totalTerms {n : ℕ} (A : Matrix (Fin n) (Fin n) ℕ) (f : Fin n → Fin n) := ∏ i, A (f i) i

theorem packed_matrix {n : ℕ} (hn : n≤9) (A : Matrix (Fin n) (Fin n) ℕ)
    (hbound : ∀ i j, A i j ≤ 8) :
    (∏ j, ∑ i, A i j * (2^64)^ (2^i.val)) / (2^64) ^ (2^n-1) % (2^64) = A.permanent := by
  classical
  let C := totalTerms A
  have ht : ∑ f, C f < 2^64 := by
    calc
      ∑ f, C f ≤ ∑ _f : Fin n → Fin n, (8:ℕ)^n := by
        apply Finset.sum_le_sum
        intro f _
        calc
          _ ≤ ∏ _i : Fin n, (8:ℕ) := Finset.prod_le_prod' (fun i _ => hbound (f i) i)
          _ = _ := by simp
      _ = n^n * 8^n := by simp
      _ ≤ 9^9 * 8^9 := Nat.mul_le_mul
        ((Nat.pow_le_pow_left hn n).trans (Nat.pow_le_pow_right (by decide) hn))
        (Nat.pow_le_pow_right (by decide) hn)
      _ < _ := by decide
  rw [Fintype.prod_sum]
  have hprod (f : Fin n → Fin n) :
      (∏ i, A (f i) i * (2^64)^ (2^(f i).val)) = C f * (2^64)^ (exponent f) := by
    rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
    rfl
  simp_rw [hprod]
  rw [extract_digit C exponent _ _ (by decide) ht]
  simp_rw [exponent_iff]
  rw [← Finset.sum_filter]
  unfold Matrix.permanent
  exact Finset.sum_bij (fun f h => Equiv.ofBijective f (Finset.mem_filter.mp h).2)
    (fun _ _ => Finset.mem_univ _)
    (fun _ _ _ _ h => congrArg Equiv.toFun h)
    (fun e _ => ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ _,e.bijective⟩, Equiv.ext (fun _ => rfl)⟩)
    (fun _ _ => rfl)

end ToeplitzNine

namespace ToeplitzNine
open BigOperators Finset OMA.S_oeis_a374140

private theorem finRange_val (n : ℕ) : (List.finRange n).map Fin.val = List.range n := by
  apply List.ext_getElem
  · simp
  · intro i h₁ h₂
    simp

private theorem prod_range' (n : ℕ) (g : ℕ → ℕ) :
    ∏ i : Fin n, g i.val = ((List.range n).map g).prod := by
  rw [Fin.prod_univ_def, ← finRange_val, List.map_map]
  rfl

private theorem sum_range' (n : ℕ) (g : ℕ → ℕ) :
    ∑ i : Fin n, g i.val = ((List.range n).map g).sum := by
  rw [Fin.sum_univ_def, ← finRange_val, List.map_map]
  rfl

theorem permanent_eq_packed (n : ℕ) (hn : n ≤ 9) (w : List ℕ) (hw : ∀ x ∈ w, x ≤ 8) :
    (toep n (fun d => w.getD (d-1) 0)).permanent = packed n w := by
  let f : ℕ → ℕ → ℕ := fun i j => if i=j then 1 else w.getD (Nat.dist i j - 1) 0
  have hentry (i j : Fin n) : toep n (fun d => w.getD (d-1) 0) i j = f i.val j.val := by
    simp [toep, f, Fin.ext_iff]
  have bound (i j : Fin n) : toep n (fun d => w.getD (d-1) 0) i j ≤ 8 := by
    rw [hentry]
    dsimp only [f]
    split
    · decide
    · let d := Nat.dist i.val j.val - 1
      change w.getD d 0 ≤ _
      by_cases hd : d < w.length
      · simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hd] using hw w[d] (List.getElem_mem hd)
      · simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega : w.length ≤ d)]
  rw [← packed_matrix hn _ bound]
  simp_rw [hentry, ← pow_mul]
  unfold packed
  let row : ℕ → ℕ := fun j => ((List.range n).map (fun i => f i j * 2^(64*2^i))).sum
  have hr (j : Fin n) : ∑ i : Fin n, f i j * 2 ^ (64 * 2 ^ i.val) = row j :=
    sum_range' n (fun i => f i j.val * 2 ^ (64 * 2 ^ i))
  simp_rw [hr]
  rw [prod_range' n row]

end ToeplitzNine

namespace ToeplitzNine
open OMA.S_oeis_a374140

def bands : List ℕ := [1,2,3,4,5,6,7,8]

def level (p : List ℕ) (d : ℕ) : ℕ := p.idxOf d + 1

def word (p : List ℕ) : List ℕ := bands.map (level p)

def visit (pass : List ℕ → Bool) : ℕ → List ℕ → Bool
  | 0,p => pass p
  | k+1,p => pass p || bands.all (fun x => decide (x ∈ p) || visit pass k (p ++ [x]))

theorem in_bands (d : ℕ) (hd : d ∈ Set.Icc 1 8) : d ∈ bands := by
  obtain ⟨hp,hq⟩ := hd
  interval_cases d <;> decide

theorem band_range {d : ℕ} (hd : d ∈ bands) : d ∈ Set.Icc 1 8 := by
  simp only [bands,List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with h|h|h|h|h|h|h|h <;> subst d <;> decide

theorem word_apply (p : List ℕ) (d : ℕ) (hd : d ∈ Set.Icc 1 8) :
    (word p).getD (d-1) 0 = level p d := by
  obtain ⟨hp,hq⟩ := hd
  interval_cases d <;> rfl

def Matches (p : List ℕ) (t : ℕ → ℕ) : Prop :=
   ∀ d ∈ Set.Icc 1 8, level p d = min (p.length+1) (t d)

theorem extend_matches {p : List ℕ} {t : ℕ → ℕ} {x : ℕ}
    (ht : Set.BijOn t (Set.Icc 1 8) (Set.Icc 1 8)) (hp : Matches p t)
    (hx : x ∈ Set.Icc 1 8) (hval : t x = p.length+1) :
    Matches (p++[x]) t := by
  intro d hd
  have hv := hp d hd
  simp only [level] at hv ⊢
  simp only [List.length_append,List.length_singleton]
  by_cases h : d ∈ p
  · rw [List.idxOf_append_of_mem h]
    have := List.idxOf_lt_length_of_mem h
    omega
  · rw [List.idxOf_append_of_notMem h]
    rw [List.idxOf_of_notMem h] at hv
    by_cases heq : d = x
    · subst d
      simp [hval]
    · have hne : t d ≠ t x := fun eq => heq (ht.2.1 hd hx eq)
      have hx' : d ∉ [x] := by simpa using heq
      rw [List.idxOf_of_notMem hx']
      simp only [List.length_singleton]
      omega

theorem visit_sound {pass : List ℕ → Bool} {goal : Prop}
    {t : ℕ → ℕ} (ht : Set.BijOn t (Set.Icc 1 8) (Set.Icc 1 8))
    (leaf : ∀ p, Matches p t → pass p = true → goal)
    (k : ℕ) (p : List ℕ) (hk : p.length + k = 8) (hm : Matches p t)
    (hv : visit pass k p = true) : goal := by
  induction k generalizing p with
  | zero => exact leaf p hm hv
  | succ k ih =>
    by_cases h : pass p = true
    · exact leaf p hm h
    · have hs : p.length+1 ∈ Set.Icc 1 8 := ⟨by omega,by omega⟩
      obtain ⟨x,hx,hval⟩ := ht.2.2 hs
      have hnot : x ∉ p := by
        intro hn
        have hs' := hm x hx
        simp only [level,hval,min_self] at hs'
        have := List.idxOf_lt_length_of_mem hn
        omega
      have hall : ∀ i ∈ bands, (decide (i ∈ p) || visit pass k (p++[i])) = true := by
        simpa [visit,h,List.all_eq_true] using hv
      have hchild : visit pass k (p++[x]) = true := by
        simpa [hnot] using hall x (in_bands _ hx)
      exact ih (p++[x]) (by simp; omega) (extend_matches ht hm hx hval) hchild

theorem padded_bridge (n : ℕ) (hn : n ≤ 9) (ev : List ℕ → ℕ)
    (value : ℕ) (evalid : ev bands = value)
    (spec : ∀ w : List ℕ, (∀ z ∈ w, z ≤ 8) →
      (toep n (fun d => w.getD (d-1) 0)).permanent = ev w)
    (cert : visit (fun p => decide (value ≤ ev (word p))) 8 [] = true)
    (t : ℕ → ℕ) (ht : Set.BijOn t (Set.Icc 1 (9-1)) (Set.Icc 1 (9-1))) :
    a n ≤ (toep n t).permanent := by
  have same : a n = ev bands := by
    rw [← spec bands (fun z hz => (band_range hz).2)]
    unfold a
    congr 1
    ext i j
    simp only [toep,Matrix.of_apply]
    split_ifs with h
    · rfl
    · have hne : (i:ℕ) ≠ (j:ℕ) := fun q => h (Fin.ext q)
      have hd : Nat.dist (i:ℕ) (j:ℕ) ∈ Set.Icc 1 8 := by
        have hi := i.isLt
        have hj := j.isLt
        simp only [Set.mem_Icc,Nat.dist]; omega
      generalize he : Nat.dist (i:ℕ) (j:ℕ) = d at hd ⊢
      obtain ⟨h1,h2⟩ := hd
      interval_cases d <;> rfl
  rw [same,evalid]
  apply visit_sound ht (pass := fun p => decide (value ≤ ev (word p))) _ 8 [] (by decide) _ cert
  · intro p hp hpass
    have he : value ≤ ev (word p) := of_decide_eq_true hpass
    have hb : ∀ z ∈ word p, z ≤ 8 := by
      intro z hz
      obtain ⟨d,hd,rfl⟩ := List.mem_map.mp hz
      have hd' := band_range hd
      rw [hp d hd']
      exact (min_le_right _ _).trans (ht.1 hd').2
    rw [← spec _ hb] at he
    apply he.trans
    unfold Matrix.permanent
    apply Finset.sum_le_sum
    intro q _
    apply Finset.prod_le_prod'
    intro j _
    simp only [toep,Matrix.of_apply]
    split_ifs with h
    · exact le_rfl
    · have hne : (q j : ℕ) ≠ (j:ℕ) := fun e => h (Fin.ext e)
      have hd : Nat.dist (q j : ℕ) (j:ℕ) ∈ Set.Icc 1 8 := by
        have hi := (q j).isLt
        have hj := j.isLt
        simp only [Set.mem_Icc,Nat.dist]; omega
      rw [word_apply _ _ hd,hp _ hd]
      exact min_le_right _ _
  · intro d hd
    have hp := (ht.1 hd).1
    simp [level,min_eq_left hp]

theorem branch_bridge (n : ℕ) (hn : n ≤ 9) (ev : List ℕ → ℕ)
    (value : ℕ) (evalid : ev bands = value)
    (spec : ∀ w : List ℕ, (∀ z ∈ w, z ≤ 8) →
      (toep n (fun d => w.getD (d-1) 0)).permanent = ev w)
    (cert : visit (fun p => decide (value ≤ ev (word p))) 8 [] = true)
    (t : ℕ → ℕ) (ht : Set.BijOn t (Set.Icc 1 (n-1)) (Set.Icc 1 (n-1))) :
    a n ≤ (toep n t).permanent := by
  let g : ℕ → ℕ := fun d => if d ≤ n-1 then t d else d
  have hg : Set.BijOn g (Set.Icc 1 8) (Set.Icc 1 8) := by
    constructor
    · intro x hx
      dsimp [g]
      split_ifs with h
      · have hm := ht.1 (show x ∈ Set.Icc 1 (n-1) from ⟨hx.1,h⟩)
        exact ⟨hm.1,by have := hm.2; omega⟩
      · exact hx
    constructor
    · intro x hx y hy eq
      dsimp [g] at eq
      split_ifs at eq with h1 h2 h3
      · exact ht.2.1 ⟨hx.1,h1⟩ ⟨hy.1,h2⟩ eq
      · have h := (ht.1 (show x ∈ Set.Icc 1 (n-1) from ⟨hx.1,h1⟩)).2
        omega
      · have h := (ht.1 (show y ∈ Set.Icc 1 (n-1) from ⟨hy.1,h3⟩)).2
        omega
      · exact eq
    · intro y hy
      by_cases h : y ≤ n-1
      · obtain ⟨x,hx,he⟩ := ht.2.2 (show y ∈ Set.Icc 1 (n-1) from ⟨hy.1,h⟩)
        refine ⟨x,⟨hx.1,by have := hx.2; omega⟩,?_⟩
        simpa [g,hx.2] using he
      · exact ⟨y,hy,by simp [g,h]⟩
  have eq : toep n g = toep n t := by
    ext i j
    simp only [toep,Matrix.of_apply]
    split_ifs with h
    · rfl
    · have hv : Nat.dist (i:ℕ) (j:ℕ) ≤ n-1 := by
        have hi := i.isLt
        have hj := j.isLt
        simp only [Nat.dist]; omega
      simp [g,hv]
  rw [← eq]
  exact padded_bridge n hn ev value evalid spec cert g hg

end ToeplitzNine

namespace ToeplitzNine
open OMA.S_oeis_a374140

set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
theorem cert_0 : packed 0 bands = 1 ∧ visit (fun p => decide (1 ≤ packed 0 (word p))) 8 [] = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
theorem cert_1 : packed 1 bands = 1 ∧ visit (fun p => decide (1 ≤ packed 1 (word p))) 8 [] = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
theorem cert_2 : packed 2 bands = 2 ∧ visit (fun p => decide (2 ≤ packed 2 (word p))) 8 [] = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
theorem cert_3 : packed 3 bands = 11 ∧ visit (fun p => decide (11 ≤ packed 3 (word p))) 8 [] = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
theorem cert_4 : packed 4 bands = 117 ∧ visit (fun p => decide (117 ≤ packed 4 (word p))) 8 [] = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
theorem cert_5 : packed 5 bands = 2083 ∧ visit (fun p => decide (2083 ≤ packed 5 (word p))) 8 [] = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
theorem cert_6 : packed 6 bands = 55482 ∧ visit (fun p => decide (55482 ≤ packed 6 (word p))) 8 [] = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
theorem cert_7 : packed 7 bands = 2063149 ∧ visit (fun p => decide (2063149 ≤ packed 7 (word p))) 8 [] = true := by decide
set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
theorem cert_8 : packed 8 bands = 102176977 ∧ visit (fun p => decide (102176977 ≤ packed 8 (word p))) 8 [] = true := by decide
theorem visit_split (pass : List ℕ → Bool)
    (t1 : visit pass 7 [1] = true) (t2 : visit pass 7 [2] = true)
    (t3 : visit pass 7 [3] = true) (t4 : visit pass 7 [4] = true)
    (t5 : visit pass 7 [5] = true) (t6 : visit pass 7 [6] = true)
    (t7 : visit pass 7 [7] = true) (t8 : visit pass 7 [8] = true) :
    visit pass 8 [] = true := by
  rw [visit]
  apply Bool.or_eq_true_iff.mpr
  right
  apply List.all_eq_true.mpr
  intro i hi
  simp only [bands,List.mem_cons,List.not_mem_nil,or_false] at hi
  rcases hi with h|h|h|h|h|h|h|h <;> subst i <;> assumption

set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private theorem cert9_sub1 : visit (fun p => decide (6490667261 ≤ packed 9 (word p))) 7 [1] = true := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private theorem cert9_sub2 : visit (fun p => decide (6490667261 ≤ packed 9 (word p))) 7 [2] = true := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private theorem cert9_sub3 : visit (fun p => decide (6490667261 ≤ packed 9 (word p))) 7 [3] = true := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private theorem cert9_sub4 : visit (fun p => decide (6490667261 ≤ packed 9 (word p))) 7 [4] = true := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private theorem cert9_sub5 : visit (fun p => decide (6490667261 ≤ packed 9 (word p))) 7 [5] = true := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private theorem cert9_sub6 : visit (fun p => decide (6490667261 ≤ packed 9 (word p))) 7 [6] = true := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private theorem cert9_sub7 : visit (fun p => decide (6490667261 ≤ packed 9 (word p))) 7 [7] = true := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private theorem cert9_sub8 : visit (fun p => decide (6490667261 ≤ packed 9 (word p))) 7 [8] = true := by decide

set_option maxRecDepth 100000 in
theorem cert_9 : packed 9 bands = 6490667261 ∧ visit (fun p => decide (6490667261 ≤ packed 9 (word p))) 8 [] = true := by
  exact ⟨by decide, visit_split _ cert9_sub1 cert9_sub2 cert9_sub3 cert9_sub4 cert9_sub5 cert9_sub6 cert9_sub7 cert9_sub8⟩

theorem small_of_packed
    (spec : ∀ n : ℕ, n ≤ 9 → ∀ w : List ℕ, (∀ z ∈ w, z ≤ 8) →
      (toep n (fun d => w.getD (d-1) 0)).permanent = packed n w)
    (n : ℕ) (hn : n ≤ 9) (t : ℕ → ℕ) (ht : Set.BijOn t (Set.Icc 1 (n-1)) (Set.Icc 1 (n-1))) :
    a n ≤ (toep n t).permanent := by
  interval_cases n
  · exact branch_bridge 0 (by decide) (packed 0) 1 cert_0.1 (spec 0 (by decide)) cert_0.2 t ht
  · exact branch_bridge 1 (by decide) (packed 1) 1 cert_1.1 (spec 1 (by decide)) cert_1.2 t ht
  · exact branch_bridge 2 (by decide) (packed 2) 2 cert_2.1 (spec 2 (by decide)) cert_2.2 t ht
  · exact branch_bridge 3 (by decide) (packed 3) 11 cert_3.1 (spec 3 (by decide)) cert_3.2 t ht
  · exact branch_bridge 4 (by decide) (packed 4) 117 cert_4.1 (spec 4 (by decide)) cert_4.2 t ht
  · exact branch_bridge 5 (by decide) (packed 5) 2083 cert_5.1 (spec 5 (by decide)) cert_5.2 t ht
  · exact branch_bridge 6 (by decide) (packed 6) 55482 cert_6.1 (spec 6 (by decide)) cert_6.2 t ht
  · exact branch_bridge 7 (by decide) (packed 7) 2063149 cert_7.1 (spec 7 (by decide)) cert_7.2 t ht
  · exact branch_bridge 8 (by decide) (packed 8) 102176977 cert_8.1 (spec 8 (by decide)) cert_8.2 t ht
  · exact branch_bridge 9 (by decide) (packed 9) 6490667261 cert_9.1 (spec 9 (by decide)) cert_9.2 t ht

end ToeplitzNine

theorem OMA.solution : OMA.R_oeis_a374140_R1.H1 :=
  ToeplitzNine.small_of_packed ToeplitzNine.permanent_eq_packed
