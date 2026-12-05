import OMAStatements.S_oeis_a374140

namespace OMA.R_oeis_a374140_R1

open OMA.S_oeis_a374140

-- The finite initial range can be checked by exact permanent evaluation.
def H1 : Prop :=
  ∀ n : ℕ, n ≤ 9 → ∀ t : ℕ → ℕ,
    Set.BijOn t (Set.Icc 1 (n - 1)) (Set.Icc 1 (n - 1)) →
    a n ≤ (toep n t).permanent

-- Fix the first unsettled distance d by exchanging its band with the
-- carrier j of the missing label. When 2*j ≥ n, the j-edges form a matching.
def H2 : Prop :=
  ∀ (n : ℕ) (t : ℕ → ℕ) (d j : ℕ), 9 < n →
    Set.BijOn t (Set.Icc 1 (n - 1)) (Set.Icc 1 (n - 1)) →
    1 ≤ d → d < j → j < n → (∀ i, 1 ≤ i → i < d → t i = i) →
    t j = d → n ≤ 2 * j →
    (toep n (t ∘ Equiv.swap d j)).permanent ≤ (toep n t).permanent

-- With a short carrier, the graph of j-edges has overlapping consecutive edges.
def H3 : Prop :=
  ∀ (n : ℕ) (t : ℕ → ℕ) (d j : ℕ), 9 < n →
    Set.BijOn t (Set.Icc 1 (n - 1)) (Set.Icc 1 (n - 1)) →
    1 ≤ d → d < j → j < n → (∀ i, 1 ≤ i → i < d → t i = i) →
    t j = d → 2 * j < n →
    (toep n (t ∘ Equiv.swap d j)).permanent ≤ (toep n t).permanent

private lemma toep_of_fixed {n : ℕ} {t : ℕ → ℕ}
    (h : ∀ i, 1 ≤ i → i < n → t i = i) : toep n t = toep n id := by
  ext i j
  by_cases hij : i = j
  · simp [toep, hij]
  · have hne : i.val ≠ j.val := fun he => hij (Fin.ext he)
    have hi := i.isLt
    have hj := j.isLt
    have hdist : 1 ≤ Nat.dist i.val j.val ∧ Nat.dist i.val j.val < n := by
      rw [Nat.dist]
      omega
    simpa [toep, hij] using h _ hdist.1 hdist.2

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a374140.main := by
  intro small long short n
  by_cases hn : n ≤ 9
  · exact small n hn
  have sort (m : ℕ) : ∀ (d : ℕ) (t : ℕ → ℕ), 1 ≤ d → n ≤ d + m →
      Set.BijOn t (Set.Icc 1 (n - 1)) (Set.Icc 1 (n - 1)) →
      (∀ i, 1 ≤ i → i < d → t i = i) → a n ≤ (toep n t).permanent := by
    induction m with
    | zero =>
      intro d t hd hnd ht hp
      rw [toep_of_fixed (fun i hi hin => hp i hi (by omega))]
      exact le_rfl
    | succ m ih =>
      intro d t hd hnd ht hp
      by_cases hdn : d < n
      · by_cases hfixed : t d = d
        · apply ih (d + 1) t (by omega) (by omega) ht
          intro i hi hid
          by_cases he : i = d
          · simpa [he] using hfixed
          · exact hp i hi (by omega)
        · have hmem : d ∈ Set.Icc 1 (n - 1) := ⟨hd,by omega⟩
          obtain ⟨j, hj, hjd⟩ := ht.surjOn hmem
          have hlarge : d < j := by
            by_contra! hle
            rcases lt_or_eq_of_le hle with hlt | rfl
            · have he := hp j hj.1 hlt
              omega
            · exact hfixed hjd
          have hjn : j < n := by have := hj.2; omega
          have hswap := ht.comp (Equiv.bijOn_swap hmem hj)
          have hsorted := ih (d + 1) (t ∘ Equiv.swap d j) (by omega) (by omega) hswap
            (by
              intro i hi hid
              by_cases he : i = d
              · subst i
                simpa using hjd
              · simp only [Function.comp_apply,
                  Equiv.swap_apply_of_ne_of_ne he (show i ≠ j by omega)]
                exact hp i hi (by omega))
          apply hsorted.trans
          by_cases hlong : n ≤ 2*j
          · exact long n t d j (by omega) ht hd hlarge hjn hp hjd hlong
          · exact short n t d j (by omega) ht hd hlarge hjn hp hjd (by omega)
      · rw [toep_of_fixed (fun i hi hin => hp i hi (by omega))]
        exact le_rfl
  intro t ht
  exact sort n 1 t (by omega) (by omega) ht (by omega)

end OMA.R_oeis_a374140_R1
