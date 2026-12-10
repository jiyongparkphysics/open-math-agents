import OMAReductions.R_oeis_a370500_R1_H1_R2

/-!
# Distinct positive terms and admissible prime powers for A370500

For a preceding term x at least two, a sufficiently large prime q gives
the unused candidate q^sopfr(x). Its prime-factor sum is q times sopfr(x).
This supplies a candidate at every step of the registered recurrence.
-/

namespace Greedy370500

open OMA.S_oeis_a370500

/-- Every noninitial value has a prime factor contributing at least two to its sum. -/
theorem two_le_sopfr (m : ℕ) (hm : 2 ≤ m) : 2 ≤ sopfr m := by
  obtain ⟨p, hp, hd⟩ := Nat.exists_prime_and_dvd (n := m) (by omega)
  exact hp.two_le.trans (List.le_sum_of_mem
    ((Nat.mem_primeFactorsList_iff_dvd (by omega : m ≠ 0) hp).mpr hd))

/-- Large prime powers give compatible neighbors beyond every finite bound. -/
theorem exists_large_compatible (m B : ℕ) (hm : 2 ≤ m) :
    ∃ x, B < x ∧ m.Coprime x ∧ ¬ (sopfr m).Coprime (sopfr x) := by
  obtain ⟨p, hbound, hp⟩ := Nat.exists_infinite_primes (max m B + 1)
  have hpm : m < p := by omega
  have hpB : B < p := by omega
  have hr := two_le_sopfr m hm
  have hc : p.Coprime m := hp.coprime_iff_not_dvd.mpr
    (fun hd => (Nat.le_of_dvd (by omega : 0 < m) hd).not_gt hpm)
  refine ⟨p ^ sopfr m, hpB.trans_le (le_self_pow (by omega) (by omega)),
    hc.symm.pow_right _, ?_⟩
  have hsum : sopfr (p ^ sopfr m) = sopfr m * p := by
    simp [sopfr, hp.primeFactorsList_pow]
  rw [hsum]
  intro h
  have hs := h.of_dvd_right (dvd_mul_right (sopfr m) p)
  have : sopfr m = 1 := by simpa using hs
  omega

/-- The natural-number infimum satisfies every requirement on the next term. -/
theorem next_spec (l : List ℕ) (h : 2 ≤ l.headD 0) :
    0 < next l ∧ next l ∉ l ∧ (next l).Coprime (l.headD 0) ∧
      ¬ (sopfr (next l)).Coprime (sopfr (l.headD 0)) := by
  obtain ⟨x, hx, hc, hs⟩ := exists_large_compatible (l.headD 0) l.sum h
  apply Nat.sInf_mem (s := {y : ℕ | 0 < y ∧ y ∉ l ∧ y.Coprime (l.headD 0) ∧
    ¬ (sopfr y).Coprime (sopfr (l.headD 0))})
  refine ⟨x, ?_, fun hmem => hx.not_ge (List.le_sum_of_mem hmem),
    hc.symm, fun hcop => hs hcop.symm⟩
  omega

/-- The next term is at most any unused compatible positive integer. -/
theorem next_le (l : List ℕ) (m : ℕ) (hm : 0 < m) (hu : m ∉ l)
    (hc : m.Coprime (l.headD 0)) (hs : ¬ (sopfr m).Coprime (sopfr (l.headD 0))) :
    next l ≤ m :=
  Nat.sInf_le (s := {x : ℕ | 0 < x ∧ x ∉ l ∧ x.Coprime (l.headD 0) ∧
    ¬ (sopfr x).Coprime (sopfr (l.headD 0))}) ⟨hm, hu, hc, hs⟩

end Greedy370500

namespace Greedy370500

open OMA.S_oeis_a370500

private noncomputable def indexed : ℕ → ℕ
  | 0 => 1
  | 1 => 2
  | k + 2 => next (terms k)

private theorem history_eq (k : ℕ) :
    (terms k).reverse = (List.range (k + 2)).map indexed := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [terms, List.reverse_cons, ih]
    conv_rhs => rw [List.range_succ, List.map_append]
    rfl

private theorem value_succ (k : ℕ) : a (k + 1) = indexed k := by
  simp only [a, Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel, history_eq]
  rw [List.getD_eq_getElem _ _ (by simp only [List.length_map, List.length_range]; omega)]
  simp

private theorem mem_history {m k : ℕ} :
    m ∈ terms k ↔ ∃ j < k + 2, indexed j = m := by
  rw [← List.mem_reverse, history_eq]
  simp

private theorem head_indexed (k : ℕ) : (terms k).headD 0 = indexed (k + 1) := by
  cases k <;> rfl

private theorem head_ge_two (k : ℕ) : 2 ≤ (terms k).headD 0 := by
  induction k with
  | zero => decide
  | succ k ih =>
    obtain ⟨hpos, hnew, _, _⟩ := next_spec (terms k) ih
    have hone : 1 ∈ terms k := mem_history.mpr ⟨0, by omega, rfl⟩
    have hne : next (terms k) ≠ 1 := fun h => hnew (h ▸ hone)
    change 2 ≤ next (terms k)
    omega

theorem a_one : a 1 = 1 := by rw [show 1 = 0 + 1 by rfl, value_succ]; rfl

theorem maps_pos : Set.MapsTo a (Set.Ici 1) (Set.Ici 1) := by
  intro n hn
  change 1 ≤ n at hn
  change 1 ≤ a n
  cases n with
  | zero => omega
  | succ k =>
    rw [value_succ]
    cases k with
    | zero => decide
    | succ k => exact le_trans (by decide : 1 ≤ 2) ((head_indexed k) ▸ head_ge_two k)

private theorem indexed_ne_before {i j : ℕ} (hij : i < j) : indexed i ≠ indexed j := by
  cases j with
  | zero => omega
  | succ j =>
    cases j with
    | zero =>
      have hi : i = 0 := by omega
      subst i
      decide
    | succ j =>
      have hm : indexed i ∈ terms j := mem_history.mpr ⟨i, hij, rfl⟩
      intro he
      change indexed i = next (terms j) at he
      exact (next_spec (terms j) (head_ge_two j)).2.1 (he ▸ hm)

theorem inj_pos : Set.InjOn a (Set.Ici 1) := by
  intro i hi j hj he
  change 1 ≤ i at hi
  change 1 ≤ j at hj
  cases i with
  | zero => omega
  | succ i =>
    cases j with
    | zero => omega
    | succ j =>
      simp only [value_succ] at he
      rcases lt_trichotomy i j with h | h | h
      · exact (indexed_ne_before h he).elim
      · rw [h]
      · exact (indexed_ne_before h he.symm).elim

theorem greedy_le {m i : ℕ} (hi : 2 ≤ i) (hm : 2 ≤ m)
    (hmiss : ∀ j, 1 ≤ j → j ≤ i → a j ≠ m)
    (hc : m.Coprime (a i)) (hs : ¬ (sopfr m).Coprime (sopfr (a i))) :
    a (i + 1) ≤ m := by
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, i = k + 2 := ⟨i - 2, by omega⟩
  rw [value_succ, indexed]
  apply Nat.sInf_le
  refine ⟨by omega, ?_, ?_, ?_⟩
  · intro h
    obtain ⟨j, hj, he⟩ := mem_history.mp h
    exact hmiss (j + 1) (by omega) (by omega) ((value_succ j).trans he)
  · simpa only [head_indexed, value_succ] using hc
  · simpa only [head_indexed, value_succ] using hs

end Greedy370500

theorem Greedy370500.greedy_facts : OMA.R_oeis_a370500_R1_H1_R2.H2 := by
  refine ⟨Greedy370500.a_one, Greedy370500.maps_pos, Greedy370500.inj_pos, ?_⟩
  intro i m hi hm hmiss hc
  exact Greedy370500.greedy_le hi hm hmiss hc.1 hc.2

namespace Greedy370500

open OMA.S_oeis_a370500

/-- The remaining recurrence condition is also necessary for a permutation. -/
theorem permutation_iff_recurrent :
    Set.BijOn a (Set.Ici 1) (Set.Ici 1) ↔ OMA.R_oeis_a370500_R1_H1_R2.H1 := by
  constructor
  · exact compatible_often_of_bijOn a (fun m x => m.Coprime x ∧ ¬ (sopfr m).Coprime (sopfr x))
      (fun m B hm => exists_large_compatible m B hm)
  · intro hrec
    exact OMA.R_oeis_a370500_R1_H1_R2.main hrec greedy_facts

/-- Every fixed finite range is eventually left behind. -/
theorem terms_tend_to_infinity : Filter.Tendsto a Filter.atTop Filter.atTop := by
  have hz : a 0 = 0 := by simp [a]
  have hi : Function.Injective a := by
    intro i j hij
    by_cases h₁ : i = 0
    · subst i
      by_contra h₂
      have hpos : 1 ≤ a j := maps_pos (show 1 ≤ j by omega)
      omega
    by_cases h₂ : j = 0
    · subst j
      have hpos : 1 ≤ a i := maps_pos (show 1 ≤ i by omega)
      omega
    exact inj_pos (show 1 ≤ i by omega) (show 1 ≤ j by omega) hij
  simpa only [Nat.cofinite_eq_atTop] using hi.tendsto_cofinite

end Greedy370500

theorem OMA.solution : OMA.R_oeis_a370500_R1_H1_R2.H2 := Greedy370500.greedy_facts
