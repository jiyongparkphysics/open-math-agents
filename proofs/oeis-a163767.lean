import OMAStatements.S_oeis_a163767

-- The counting argument comes from @xor2k's proof, later shortened by @kanato1ili.
-- Sources: https://github.com/lefttosolve2/open-math-agents/pull/7058
-- and https://github.com/lefttosolve2/open-math-agents/pull/22511
open OMA.S_oeis_a163767 Finset Nat

theorem OMA.solution : type_of% @OMA.S_oeis_a163767.main := by
  intro s hs
  let n := ∏ p ∈ s, p
  have hpf : n.primeFactors = s := primeFactors_prod hs
  have hsq : Squarefree n := by
    simpa only [radical_eq_prod_primeFactors, hpf] using
      (UniqueFactorizationMonoid.squarefree_radical (a := n))
  have hcard : a n = (finMulAntidiag n n).card := by
    unfold a
    rw [← card_eq_finsetCard]
    exact card_congr (Equiv.subtypeEquivRight fun f ↦ by simp [hsq.ne_zero])
  rw [hcard, card_finMulAntidiag_of_squarefree hsq,
    ArithmeticFunction.cardDistinctFactors_apply, ← List.card_toFinset, toFinset_factors, hpf]
