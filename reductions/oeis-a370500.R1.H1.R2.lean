import OMAReductions.R_oeis_a370500_R1

/-!
# A recurrence criterion for the permutation conjecture on A370500

Compatibility of m and x means that the integers are coprime and their
prime-factor sums, counted with multiplicity, have a common factor.
If a missing m is compatible at arbitrarily late indices, the greedy rule
would force infinitely many distinct successors among the integers up to m.
-/

namespace Greedy370500

/-- If every target is compatible arbitrarily late, the greedy rule and
injectivity force every positive value to occur. -/
theorem bijOn_of_compatible_often (a : ℕ → ℕ) (C : ℕ → ℕ → Prop)
    (hfirst : a 1 = 1) (hpos : Set.MapsTo a (Set.Ici 1) (Set.Ici 1))
    (hinj : Set.InjOn a (Set.Ici 1))
    (hle : ∀ i m, 2 ≤ i → 2 ≤ m → (∀ j, 1 ≤ j → j ≤ i → a j ≠ m) →
      C m (a i) → a (i + 1) ≤ m)
    (hgate : ∀ m, 2 ≤ m → ∀ B, ∃ i, B < i ∧ C m (a i)) :
    Set.BijOn a (Set.Ici 1) (Set.Ici 1) := by
  refine ⟨hpos, hinj, ?_⟩
  intro m hm
  change 1 ≤ m at hm
  by_cases hone : m = 1
  · exact ⟨1, (show 1 ≤ (1 : ℕ) by decide), hfirst.trans hone.symm⟩
  have hm2 : 2 ≤ m := by omega
  by_contra hmiss
  have hne (j : ℕ) (hj : 1 ≤ j) : a j ≠ m :=
    fun he => hmiss ⟨j, hj, he⟩
  let g : ℕ → ℕ := fun j => a (j + 1)
  have hg : Function.Injective g := by
    intro i j he
    have hij : i + 1 = j + 1 := hinj (Nat.le_add_left 1 i) (Nat.le_add_left 1 j) he
    omega
  have hfin : (g ⁻¹' Set.Iic m).Finite := (Set.finite_Iic m).preimage hg.injOn
  obtain ⟨B, hB⟩ := hfin.bddAbove
  obtain ⟨i, hi, hc⟩ := hgate m hm2 (max 2 B)
  have hlow : a (i + 1) ≤ m := hle i m (by omega) hm2 (fun j hj _ => hne j hj) hc
  have hupper : i ≤ B := hB (show i ∈ g ⁻¹' Set.Iic m from hlow)
  omega

/-- Surjectivity ensures arbitrarily late compatible terms whenever compatible
values are unbounded. -/
theorem compatible_often_of_bijOn (a : ℕ → ℕ) (C : ℕ → ℕ → Prop)
    (hub : ∀ m B, 2 ≤ m → ∃ x, B < x ∧ C m x)
    (hbij : Set.BijOn a (Set.Ici 1) (Set.Ici 1)) :
    ∀ m, 2 ≤ m → ∀ B, ∃ i, B < i ∧ C m (a i) := by
  intro m hm B
  obtain ⟨K, hK⟩ := ((Set.finite_Iic B).image a).bddAbove
  obtain ⟨x, hx, hcx⟩ := hub m K hm
  obtain ⟨i, _, hix⟩ := hbij.surjOn (show x ∈ Set.Ici 1 from by
    change 1 ≤ x
    omega)
  refine ⟨i, ?_, hix ▸ hcx⟩
  by_contra! hib
  have hbound : x ≤ K := hK ⟨i, hib, hix⟩
  omega

end Greedy370500

namespace OMA.R_oeis_a370500_R1_H1_R2

open OMA.S_oeis_a370500

/-- Each m at least two is compatible with terms at arbitrarily large indices. -/
def H1 : Prop := ∀ m : ℕ, 2 ≤ m → ∀ B : ℕ, ∃ i : ℕ, B < i ∧
  m.Coprime (a i) ∧ ¬ (sopfr m).Coprime (sopfr (a i))

/-- The sequence starts at one, has distinct positive terms, and takes a
value at most m whenever m is an admissible unused candidate. -/
def H2 : Prop :=
  a 1 = 1 ∧ Set.MapsTo a (Set.Ici 1) (Set.Ici 1) ∧ Set.InjOn a (Set.Ici 1) ∧
    ∀ i m : ℕ, 2 ≤ i → 2 ≤ m → (∀ j : ℕ, 1 ≤ j → j ≤ i → a j ≠ m) →
      (m.Coprime (a i) ∧ ¬ (sopfr m).Coprime (sopfr (a i))) → a (i + 1) ≤ m

theorem main : H1 → H2 → OMA.R_oeis_a370500_R1.H1 := by
  intro hrec h
  obtain ⟨hfirst, hpos, hinj, hle⟩ := h
  exact Greedy370500.bijOn_of_compatible_often a
    (fun m x => m.Coprime x ∧ ¬ (sopfr m).Coprime (sopfr x)) hfirst hpos hinj hle hrec

end OMA.R_oeis_a370500_R1_H1_R2
