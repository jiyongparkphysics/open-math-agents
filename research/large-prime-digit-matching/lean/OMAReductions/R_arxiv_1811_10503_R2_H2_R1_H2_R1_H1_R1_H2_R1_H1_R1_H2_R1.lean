import OMAReductions.R_arxiv_1811_10503_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1

/-!
# Unique-product peeling for the eight-row, large-prime case

A failed matching contains a square whose every cell collides after deletion of its row and
column. Rows are indexed, so the argument allows repeated coefficients. A two-row core
forces two distinct decimal digits equal up to sign modulo the prime, which is impossible
for primes at least 23. For each remaining digit, following the other row in a collision
produces a cycle of length between two and the order of the square. Multiplying on that
cycle gives a modular product equation involving only the other digits.

H1 isolates finite decimal arithmetic. H2 isolates the residual bounded matching problems.
Independent integer searches give 6841 as the maximum prime after all pivot tests over
decimal subsets of orders 2 through 8. The two hypotheses below retain the parent input
restrictions and the proven minimum order of three. The orbit observation follows the
earlier reduction by jacklarmer; here it applies separately to each surviving digit.
-/

namespace OMA.R_arxiv_1811_10503_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1

variable {R C S : Type*} [DecidableEq R] [DecidableEq C]

private theorem injective_with_point {α β : Type*} (a : α) (f : α → β)
    (apart : ∀ i, i ≠ a → f i ≠ f a)
    (away : ∀ i j, i ≠ a → j ≠ a → f i = f j → i = j) : Function.Injective f := by
  intro i j hij
  by_cases hi : i = a
  · subst i
    by_contra h
    exact apart j (Ne.symm h) hij.symm
  · by_cases hj : j = a
    · subst j
      exact (apart i hi hij).elim
    · exact away i j hi hj hij

/-- A cell absent in color from the complementary submatrix extends any matching on it. -/
theorem extend {P : R → C → S} {I : Finset R} {J : Finset C} {r : R} {d : C}
    (hr : r ∈ I) (hd : d ∈ J)
    (safe : ∀ i : I.erase r, ∀ j : J.erase d, P i.val j.val ≠ P r d)
    (smaller : (∃ f : (I.erase r) → (J.erase d), Function.Injective f ∧ Function.Injective (fun i : (I.erase r) => P i.val (f i).val))) : (∃ f : I → J, Function.Injective f ∧ Function.Injective (fun i : I => P i.val (f i).val)) := by
  classical
  obtain ⟨f,hf,hcol⟩ := smaller
  let root : I := ⟨r,hr⟩
  let deleted (i : I) (hi : i ≠ root) : I.erase r :=
    ⟨i.val,Finset.mem_erase.mpr ⟨fun he => hi (Subtype.ext he),i.property⟩⟩
  let g (i : I) : J := if hi : i = root then ⟨d,hd⟩ else
    ⟨(f (deleted i hi)).val,Finset.mem_of_mem_erase (f (deleted i hi)).property⟩
  have atRoot : (g root).val = d := by simp [g]
  have atOther (i : I) (hi : i ≠ root) : (g i).val = (f (deleted i hi)).val := by simp [g,hi]
  refine ⟨g,injective_with_point root g ?_ ?_,injective_with_point root _ ?_ ?_⟩
  · intro i hi he
    have hh := congrArg Subtype.val he
    rw [atOther i hi,atRoot] at hh
    exact Finset.ne_of_mem_erase (f (deleted i hi)).property hh
  · intro i j hi hj he
    have hh := congrArg Subtype.val he
    rw [atOther i hi,atOther j hj] at hh
    exact Subtype.ext (congrArg (fun k : I.erase r => k.val) (hf (Subtype.ext hh)))
  · intro i hi
    rw [atOther i hi,atRoot]
    exact safe (deleted i hi) (f (deleted i hi))
  · intro i j hi hj he
    change P i.val (g i).val = P j.val (g j).val at he
    rw [atOther i hi,atOther j hj] at he
    exact Subtype.ext (congrArg (fun k : I.erase r => k.val)
      (hcol (a₁ := deleted i hi) (a₂ := deleted j hj) he))

omit [DecidableEq R] [DecidableEq C] in
private theorem empty (P : R → C → S) (J : Finset C) : (∃ f : ↥(∅ : Finset R) → J, Function.Injective f ∧ Function.Injective (fun i : ↥(∅ : Finset R) => P i.val (f i).val)) := by
  let f (x : (∅ : Finset R)) : J := False.elim (Finset.notMem_empty x.val x.property)
  exact ⟨f,fun i => False.elim (Finset.notMem_empty i.val i.property),
    fun i => False.elim (Finset.notMem_empty i.val i.property)⟩

/-- A failed square assignment contains a failed, fully blocked square of order at least two. -/
theorem blocked_core {P : R → C → S} {I : Finset R} {J : Finset C}
    (size : I.card = J.card) (bad : ¬ (∃ f : I → J, Function.Injective f ∧ Function.Injective (fun i : I => P i.val (f i).val))) :
    ∃ A ⊆ I, ∃ B ⊆ J, 2 ≤ A.card ∧ A.card = B.card ∧
      (∀ r ∈ A, ∀ d ∈ B, ∃ i : A.erase r, ∃ j : B.erase d, P i.val j.val = P r d) ∧ ¬ (∃ f : A → B, Function.Injective f ∧ Function.Injective (fun i : A => P i.val (f i).val)) := by
  classical
  suffices go : ∀ n (I : Finset R) (J : Finset C), I.card = n → I.card = J.card →
      ¬ (∃ f : I → J, Function.Injective f ∧ Function.Injective (fun i : I => P i.val (f i).val)) → ∃ A ⊆ I, ∃ B ⊆ J, 2 ≤ A.card ∧ A.card = B.card ∧
        (∀ r ∈ A, ∀ d ∈ B, ∃ i : A.erase r, ∃ j : B.erase d, P i.val j.val = P r d) ∧ ¬ (∃ f : A → B, Function.Injective f ∧ Function.Injective (fun i : A => P i.val (f i).val)) from go I.card I J rfl size bad
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro I J hn hcard hbad
    by_cases blocked : (∀ r ∈ I, ∀ d ∈ J, ∃ i : I.erase r, ∃ j : J.erase d, P i.val j.val = P r d)
    · have hI : I.Nonempty := by
        by_contra he
        exact hbad ((Finset.not_nonempty_iff_eq_empty.mp he).symm ▸ empty P J)
      have hJ : J.Nonempty := Finset.card_pos.mp (hcard ▸ Finset.card_pos.mpr hI)
      obtain ⟨r,hr⟩ := hI
      obtain ⟨d,hd⟩ := hJ
      obtain ⟨i,_,_⟩ := blocked r hr d hd
      have hpos := Finset.card_pos.mpr (show (I.erase r).Nonempty from ⟨i.val,i.property⟩)
      rw [Finset.card_erase_of_mem hr] at hpos
      exact ⟨I,Finset.Subset.rfl,J,Finset.Subset.rfl,by omega,hcard,blocked,hbad⟩
    · push Not at blocked
      obtain ⟨r,hr,d,hd,safe⟩ := blocked
      have hchild : ¬ (∃ f : (I.erase r) → (J.erase d), Function.Injective f ∧ Function.Injective (fun i : (I.erase r) => P i.val (f i).val)) := fun h => hbad (extend hr hd safe h)
      have hsize : (I.erase r).card = (J.erase d).card := by
        rw [Finset.card_erase_of_mem hr,Finset.card_erase_of_mem hd,hcard]
      obtain ⟨A,hA,B,hB,hrest⟩ := ih _ (hn ▸ Finset.card_erase_lt_of_mem hr)
        (I.erase r) (J.erase d) rfl hsize hchild
      exact ⟨A,hA.trans (Finset.erase_subset _ _),B,hB.trans (Finset.erase_subset _ _),hrest⟩

omit [DecidableEq R] [DecidableEq C] in
theorem univ_rows [Fintype R] {P : R → C → S} {E : Finset C} :
    (∃ f : ↥(Finset.univ : Finset R) → E, Function.Injective f ∧ Function.Injective (fun i : ↥(Finset.univ : Finset R) => P i.val (f i).val)) ↔
    ∃ f : R → E, Function.Injective f ∧ Function.Injective (fun i => P i (f i).val) := by
  constructor
  · rintro ⟨f,hf,hp⟩
    let row (i : R) : (Finset.univ : Finset R) := ⟨i,Finset.mem_univ i⟩
    have hi : Function.Injective row := fun _ _ he => congrArg Subtype.val he
    exact ⟨f ∘ row,hf.comp hi,hp.comp hi⟩
  · rintro ⟨f,hf,hp⟩
    exact ⟨f ∘ Subtype.val,hf.comp Subtype.val_injective,hp.comp Subtype.val_injective⟩

/-- Literal specialization to the eight row coefficients and natural digits in the large-prime leaf. -/
theorem eight_core {p : ℕ} (a : Fin 8 → ZMod p) (E : Finset ℕ) (hE : E.card = 8)
    (hbad : ¬ ∃ f : Fin 8 → E, Function.Injective f ∧
      Function.Injective (fun i => a i * ((f i).val : ZMod p))) :
    ∃ I : Finset (Fin 8), ∃ J ⊆ E, 2 ≤ I.card ∧ I.card = J.card ∧
      (∀ r ∈ I, ∀ d ∈ J, ∃ i : I.erase r, ∃ j : J.erase d,
        a i.val * (j.val : ZMod p) = a r * (d : ZMod p)) ∧
      ¬ ∃ f : I → J, Function.Injective f ∧
        Function.Injective (fun i => a i.val * ((f i).val : ZMod p)) := by
  let P (i : Fin 8) (d : ℕ) := a i * (d : ZMod p)
  obtain ⟨I,_,J,hJ,hrest⟩ := blocked_core (P := P) (I := Finset.univ) (J := E)
    (by simp [hE]) (fun h => hbad (univ_rows.mp h))
  exact ⟨I,J,hJ,hrest⟩

private theorem cross_ne {p d e : ℕ} [Fact p.Prime] (hp : 23 ≤ p)
    (hd : d ∈ Finset.Icc 1 10) (he : e ∈ Finset.Icc 1 10) (hne : d ≠ e)
    {a b : ZMod p} (ha : IsUnit a) (h₁ : a * (d : ZMod p) = b * e)
    (h₂ : a * (e : ZMod p) = b * d) : False := by
  obtain ⟨hd₁,hd₂⟩ := Finset.mem_Icc.mp hd
  obtain ⟨he₁,he₂⟩ := Finset.mem_Icc.mp he
  have hpowers : a * ((d : ZMod p)^2 - (e : ZMod p)^2) = 0 := by
    linear_combination (d : ZMod p) * h₁ - (e : ZMod p) * h₂
  have hs := (mul_eq_zero.mp hpowers).resolve_left ha.ne_zero
  have hfact : ((d : ZMod p)-e) * ((d : ZMod p)+e) = 0 := by linear_combination hs
  rcases mul_eq_zero.mp hfact with same | opposite
  · have h := (ZMod.natCast_eq_natCast_iff' d e p).mp (sub_eq_zero.mp same)
    rw [Nat.mod_eq_of_lt (by omega : d < p),Nat.mod_eq_of_lt (by omega : e < p)] at h
    exact hne h
  · have hz : ((d+e : ℕ) : ZMod p) = 0 := by simpa only [Nat.cast_add] using opposite
    have hle := Nat.le_of_dvd (by omega : 0 < d+e) ((ZMod.natCast_eq_zero_iff ..).mp hz)
    omega

/-- No fully blocked two-by-two submatrix on positive digits at most ten for these primes. -/
theorem no_blocked_two {R : Type*} [DecidableEq R] {p : ℕ} [Fact p.Prime]
    (hp : 23 ≤ p) (a : R → ZMod p) (ha : ∀ i, IsUnit (a i))
    {I : Finset R} {J : Finset ℕ} (hI : I.card = 2) (hJ : J.card = 2)
    (hDigits : J ⊆ Finset.Icc 1 10) : ¬ (∀ r ∈ I, ∀ d ∈ J, ∃ i : I.erase r, ∃ j : J.erase d, a i.val * (j.val : ZMod p) = a r * (d : ZMod p)) := by
  classical
  obtain ⟨i,j,hij,rfl⟩ := Finset.card_eq_two.mp hI
  obtain ⟨d,e,hde,rfl⟩ := Finset.card_eq_two.mp hJ
  intro blocked
  have hi : i ∈ ({i,j} : Finset R) := by simp
  have hd : d ∈ ({d,e} : Finset ℕ) := by simp
  have he : e ∈ ({d,e} : Finset ℕ) := by simp
  have otherRow (r : ({i,j} : Finset R).erase i) : r.val = j := by
    obtain ⟨hr,hrm⟩ := Finset.mem_erase.mp r.property
    simpa [hr] using hrm
  obtain ⟨r,t,hrt⟩ := blocked i hi d hd
  have ht : t.val = e := by
    obtain ⟨ht,htm⟩ := Finset.mem_erase.mp t.property
    simpa [ht] using htm
  obtain ⟨s,u,hsu⟩ := blocked i hi e he
  have hu : u.val = d := by
    obtain ⟨hu,hum⟩ := Finset.mem_erase.mp u.property
    simpa [hu] using hum
  apply cross_ne hp (hDigits hd) (hDigits he) hde (ha i)
    (b := a j) (by simpa only [otherRow r,ht] using hrt.symm)
    (by simpa only [otherRow s,hu] using hsu.symm)

/-- The bad square retained in the large-prime digit problem has order at least three. -/
theorem eight_core_three {p : ℕ} [Fact p.Prime] (hp : 23 ≤ p) (a : Fin 8 → ZMod p)
    (ha : ∀ i, IsUnit (a i)) (E : Finset ℕ) (hE : E.card = 8) (digits : E ⊆ Finset.Icc 1 10)
    (bad : ¬ ∃ f : Fin 8 → E, Function.Injective f ∧
      Function.Injective (fun i => a i * ((f i).val : ZMod p))) :
    ∃ I : Finset (Fin 8), ∃ J ⊆ E, 3 ≤ I.card ∧ I.card = J.card ∧
      (∀ r ∈ I, ∀ d ∈ J, ∃ i : I.erase r, ∃ j : J.erase d, a i.val * (j.val : ZMod p) = a r * (d : ZMod p)) ∧
      ¬ (∃ f : I → J, Function.Injective f ∧ Function.Injective (fun i : I => a i.val * ((f i).val : ZMod p))) := by
  obtain ⟨I,J,hJ,hsize,hEq,hblock,hbad⟩ := eight_core a E hE bad
  have hne : I.card ≠ 2 := fun he => no_blocked_two hp a ha he (hEq.symm.trans he)
    (hJ.trans digits) hblock
  exact ⟨I,J,hJ,by omega,hEq,hblock,hbad⟩

/-- Among the first `card α + 1` members of an orbit there is an ordered collision. -/
private theorem repeat_along_orbit {α : Type*} [Fintype α] (s : ℕ → α) :
    ∃ i j : ℕ, i < j ∧ j ≤ Fintype.card α ∧ s i = s j := by
  obtain ⟨a,b,hab,heq⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun i : Fin (Fintype.card α + 1) => s i.val) (by simp)
  rcases lt_or_gt_of_ne hab with h | h
  · exact ⟨a,b,h,by omega,heq⟩
  · exact ⟨b,a,h,by omega,heq.symm⟩

variable {R : Type*} [DecidableEq R]

/-- If column `e` has no removable cell, a cycle of distinct-row changes gives a short
multiplicative relation with entries from the other columns. Repeated digit factors are allowed. -/
theorem blocked_digit_product {G : Type*} [CommMonoid G] (A : R → G) (d : ℕ → G)
    {I : Finset R} {E : Finset ℕ} {e : ℕ} (hI : I.Nonempty)
    (hA : ∀ i ∈ I, IsUnit (A i))
    (collision : ∀ r ∈ I, ∃ i : I.erase r, ∃ j : E.erase e, A i.val * d j.val = A r * d e) :
    ∃ l : ℕ, 2 ≤ l ∧ l ≤ I.card ∧ ∃ f : Fin l → E.erase e,
      (d e)^l = ∏ i, d (f i).val := by
  classical
  have existsStep (r : I) : ∃ i : I, ∃ j : E.erase e, i ≠ r ∧ A i.val * d j.val = A r.val * d e := by
    obtain ⟨i,j,h⟩ := collision r r.property
    exact ⟨⟨i.val,Finset.mem_of_mem_erase i.property⟩,j,
      fun hi => Finset.ne_of_mem_erase i.property (congrArg Subtype.val hi),h⟩
  choose next digit separate rel using existsStep
  obtain ⟨x,hx⟩ := hI
  let orbit (i : ℕ) : I := next^[i] ⟨x,hx⟩
  have succ (i : ℕ) : orbit (i+1) = next (orbit i) := Function.iterate_succ_apply' _ _ _
  obtain ⟨i,j,hij,hj,heq⟩ := repeat_along_orbit orbit
  let l := j-i
  have endpt : orbit (i+l) = orbit i := by rw [show i+l=j by dsimp [l]; omega,heq]
  have lower : 2 ≤ l := by
    by_contra! small
    have lone : l = 1 := by dsimp [l] at *; omega
    rw [lone,succ] at endpt
    exact separate (orbit i) endpt
  have telescope (k : ℕ) : A (orbit i).val * (d e)^k =
      A (orbit (i+k)).val * ∏ t ∈ Finset.range k, d (digit (orbit (i+t))).val := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ,← mul_assoc,ih,Finset.prod_range_succ,← Nat.add_assoc,succ]
      rw [mul_right_comm _ _ (d e),← rel (orbit (i+k))]
      ac_rfl
  refine ⟨l,lower,?_,fun t => digit (orbit (i+t.val)),?_⟩
  · simpa [l] using (show l ≤ Fintype.card I by dsimp [l]; omega)
  · rw [Fin.prod_univ_eq_prod_range (fun t => d (digit (orbit (i+t))).val)]
    have h := telescope l
    rw [endpt] at h
    exact (hA _ (orbit i).property).mul_left_cancel h

/-- A failed matching forces a modular product relation at each digit of its blocked core. -/
theorem fullyBlocked_digit_modEq {p : ℕ} {I : Finset R} {E : Finset ℕ}
    (A : R → ZMod p) (hI : I.Nonempty) (hA : ∀ i ∈ I, IsUnit (A i))
    (hb : (∀ r ∈ I, ∀ d ∈ E, ∃ i : I.erase r, ∃ j : E.erase d, A i.val * (j.val : ZMod p) = A r * (d : ZMod p))) {e : ℕ} (he : e ∈ E) :
    ∃ l : ℕ, 2 ≤ l ∧ l ≤ I.card ∧ ∃ f : Fin l → E.erase e,
      e^l ≡ (∏ i, (f i).val) [MOD p] := by
  obtain ⟨l,hl,hu,f,h⟩ := blocked_digit_product A (fun d : ℕ => (d : ZMod p)) hI hA
    (fun r hr => hb r hr e he)
  exact ⟨l,hl,hu,f,(ZMod.natCast_eq_natCast_iff _ _ _).mp (by simpa using h)⟩

/-- Decimal sieve. Every surviving digit has a product certificate of length at most the number
of remaining digits. The conjectured bound here is an arithmetic classification without rows. -/
def H1 : Prop :=
  ∀ p : ℕ, p.Prime → 23 ≤ p → p < 10^8 →
    (∃ l : ℕ, 2 ≤ l ∧ l ≤ 8 ∧ ∃ k : Fin l → Fin 10, (∀ i, 1 ≤ (k i).val) ∧
      p ∣ 10^l - ∏ i, (k i).val) →
    ∀ E : Finset ℕ, E ⊆ Finset.Icc 1 10 → E.card = 8 → 1 ∈ E →
    ∀ J ⊆ E, 3 ≤ J.card →
      (∀ d ∈ J, ∃ l : ℕ, 2 ≤ l ∧ l ≤ J.card ∧ ∃ f : Fin l → J.erase d,
        d^l ≡ (∏ i, (f i).val) [MOD p]) → p ≤ 6841

/-- Bounded matching check. The remaining digits have passed every pivot test, and every cell
of the remaining square collides with a cell outside both its row and its column. -/
def H2 : Prop :=
  ∀ p : ℕ, p.Prime → 23 ≤ p → p ≤ 6841 →
    (∃ l : ℕ, 2 ≤ l ∧ l ≤ 8 ∧ ∃ k : Fin l → Fin 10, (∀ i, 1 ≤ (k i).val) ∧
      p ∣ 10^l - ∏ i, (k i).val) →
    ∀ A : Fin 8 → ZMod p, (∀ i, IsUnit (A i)) →
    ∀ E : Finset ℕ, E ⊆ Finset.Icc 1 10 → E.card = 8 → 1 ∈ E →
    ∀ (I : Finset (Fin 8)) (J : Finset ℕ), J ⊆ E → 3 ≤ I.card → I.card = J.card →
      (∀ d ∈ J, ∃ l : ℕ, 2 ≤ l ∧ l ≤ J.card ∧ ∃ f : Fin l → J.erase d,
        d^l ≡ (∏ i, (f i).val) [MOD p]) →
      (∀ r ∈ I, ∀ d ∈ J, ∃ i : I.erase r, ∃ j : J.erase d,
        A i.val * (j.val : ZMod p) = A r * (d : ZMod p)) →
      ∃ f : I → J, Function.Injective f ∧ Function.Injective
        (fun i => A i.val * ((f i).val : ZMod p))

theorem main : H1 → H2 → OMA.R_arxiv_1811_10503_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.H2 := by
  intro sieve finiteCheck p hp hp23 hpMax witness A hA E digits size one
  let inst : Fact p.Prime := ⟨hp⟩
  by_contra bad
  obtain ⟨I,J,hJ,three,hsize,blocked,noMatching⟩ := eight_core_three hp23 A hA E size digits bad
  have pivots : ∀ d ∈ J, ∃ l : ℕ, 2 ≤ l ∧ l ≤ J.card ∧ ∃ f : Fin l → J.erase d,
      d^l ≡ (∏ i, (f i).val) [MOD p] := by
    intro d hd
    obtain ⟨l,h2,hl,f,hf⟩ := fullyBlocked_digit_modEq A (Finset.card_pos.mp (by omega))
      (fun i _ => hA i) blocked hd
    exact ⟨l,h2,hsize ▸ hl,f,hf⟩
  have bound := sieve p hp hp23 hpMax witness E digits size one J hJ (by omega) pivots
  exact noMatching (finiteCheck p hp hp23 bound witness A hA E digits size one I J hJ
    three hsize pivots blocked)

end OMA.R_arxiv_1811_10503_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1
