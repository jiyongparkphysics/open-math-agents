import ArithmeticSound

namespace MatchingArithmetic

private theorem list_witness (J : Finset ℕ) (p d : ℕ) (word : List ℕ)
    (lengths : 2 ≤ word.length ∧ word.length ≤ J.card)
    (allowed : ∀ a ∈ word, a ∈ J.erase d) (cong : d^word.length ≡ word.prod [MOD p]) :
    ∃ l : ℕ, 2 ≤ l ∧ l ≤ J.card ∧ ∃ f : Fin l → J.erase d,
      d^l ≡ (∏ i, (f i).val) [MOD p] := by
  let f (i : Fin word.length) : J.erase d := ⟨word.get i,allowed _ (List.get_mem _ _)⟩
  refine ⟨word.length,lengths.1,lengths.2,f,?_⟩
  change d^word.length ≡ (∏ i : Fin word.length, word.get i) [MOD p]
  simpa only [← List.prod_ofFn,List.ofFn_get] using cong

/-- The modulus 6841 attains the cutoff on a permitted eight-digit set. -/
theorem sharp_pivot_example : Nat.Prime 6841 ∧ ∃ J : Finset ℕ, J ⊆ Finset.Icc 1 10 ∧ J.card=8 ∧
    1 ∈ J ∧ AllPivots 6841 J := by
  let J : Finset ℕ := {1,2,3,4,7,8,9,10}
  refine ⟨by norm_num,J,by decide,by decide,by decide,?_⟩
  intro d hd
  simp only [J,Finset.mem_insert,Finset.mem_singleton] at hd
  rcases hd with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact list_witness J _ _ [7,8,8,8,10,10,10,10] (by decide) (by decide) (by decide)
  · exact list_witness J _ _ [1,4] (by decide) (by decide) (by decide)
  · exact list_witness J _ _ [1,9] (by decide) (by decide) (by decide)
  · exact list_witness J _ _ [2,8] (by decide) (by decide) (by decide)
  · exact list_witness J _ _ [1,1,1,2,8,8,9,10] (by decide) (by decide) (by decide)
  · exact list_witness J _ _ [7,7,7,7,7,7,7,9] (by decide) (by decide) (by decide)
  · exact list_witness J _ _ [1,1,2,7,7,8,10,10] (by decide) (by decide) (by decide)
  · exact list_witness J _ _ [1,1,1,1,7,9,9,9] (by decide) (by decide) (by decide)

end MatchingArithmetic
