import OMAStatements.S_oeis_a225665

open OMA.S_oeis_a225665 Function

namespace A225665Proof

private theorem bump_empty (i : ℕ) :
    bump i [] = List.replicate i 0 ++ [1] := by
  induction i with
  | zero => rfl
  | succ i ih => simp [bump, List.replicate_succ, ih]

private theorem hist_ones (m : ℕ) :
    histogram (List.replicate (m + 1) 1) = [0,m+1] := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [List.replicate_succ]
    change bump 1 (histogram (List.replicate (m+1) 1)) = _
    rw [ih]
    rfl

private theorem hist_zero_ones (m : ℕ) :
    histogram (List.replicate m 0 ++ [1]) = [m,1] := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [List.replicate_succ, List.cons_append]
    change bump 0 (histogram (List.replicate m 0 ++ [1])) = _
    rw [ih]
    rfl

private theorem start_three (m : ℕ) :
    histogram^[3] (List.replicate (m+4) 1) = [m+3,2] := by
  change histogram (histogram (histogram (List.replicate ((m+3)+1) 1))) = _
  rw [hist_ones]
  change histogram (bump 0 (bump ((m+3)+1) [])) = _
  rw [bump_empty, List.replicate_succ, List.cons_append]
  change bump 1 (histogram (List.replicate (m+3) 0 ++ [1])) = _
  rw [hist_zero_ones]
  rfl

private theorem drop_two (m : ℕ) : histogram^[2] [m+4,2] = [m+3,2] := by
  change histogram (0 :: 0 :: 1 :: bump (m+1) []) = _
  rw [bump_empty]
  change bump 0 (bump 0 (bump 1 (histogram (List.replicate (m+1) 0 ++ [1])))) = _
  rw [hist_zero_ones]
  rfl

private theorem descend (m : ℕ) : histogram^[2*m] [m+3,2] = [3,2] := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [Nat.mul_succ, iterate_add_apply]
    change histogram^[2*m] (histogram^[2] [m+4,2]) = _
    rw [drop_two, ih]

theorem odd_repunits (m : ℕ) : oddPreperiod (List.replicate (m+4) 1) := by
  use m+2
  have h : histogram^[2*(m+2)] (List.replicate (m+4) 1) = [0,0,1,1] := by
    rw [show 2*(m+2) = 1+(2*m+3) by omega, iterate_add_apply, iterate_add_apply,
      start_three, descend]
    rfl
  dsimp only
  rw [h]
  decide

def repunit (m : ℕ) := Nat.ofDigits 16 (List.replicate (m+4) 1)

private theorem digits_repunit (m : ℕ) :
    Nat.digits 16 (repunit m) = List.replicate (m+4) 1 := by
  apply Nat.digits_ofDigits 16 (by decide)
  · intro l hl
    have := List.eq_of_mem_replicate hl
    omega
  · intro h
    have := List.getLast_mem h
    have := List.eq_of_mem_replicate this
    omega

private theorem hexadecimal_repunit (m : ℕ) :
    hexadecimal (repunit m) = List.replicate (m+4) 1 := by
  have hn : repunit m ≠ 0 := by
    intro h
    have he := digits_repunit m
    rw [h] at he
    have := congrArg List.length he
    simp at this
  simp [hexadecimal, hn, digits_repunit]

theorem infinite_odd : {n : ℕ | oddPreperiod (hexadecimal n)}.Infinite := by
  have hi : Injective repunit := by
    intro x y h
    have he := congrArg (fun z => (Nat.digits 16 z).length) h
    simpa [digits_repunit] using he
  apply (Set.infinite_range_of_injective hi).mono
  rintro _ ⟨m,rfl⟩
  change oddPreperiod (hexadecimal (repunit m))
  rw [hexadecimal_repunit]
  exact odd_repunits m

end A225665Proof

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a225665.main) :=
  A225665Proof.infinite_odd
