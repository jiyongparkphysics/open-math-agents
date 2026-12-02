import OMAStatements.S_oeis_a335898

/-! Two alignment conditions for the feedback sequence of Altug Alkan and Andrew Booker.
A pair of identical outputs just before and at a multiple of their common
value copies the adjacent source sum at the next index. At the two scales
below this gives edges with consecutive labels. The base edges 1 through 7
are witnessed directly; the hypotheses concern only larger-scale alignment.
-/
namespace OMA.R_oeis_a335898_R2
open OMA.S_oeis_a335898

private theorem size (k : ℕ) : (pref k).length = k + 3 := by
  induction k with
  | zero => rfl
  | succ k ih => simp [pref, ih]

private theorem extendsPrefix (j k : ℕ) (h : j < k+3) :
    (pref (k+1)).getD j 0 = (pref k).getD j 0 := by
  rw [pref, List.getD_append _ _ _ _ (by simpa [size] using h)]

private theorem agrees {j k t : ℕ} (hk : k ≤ t) (hj : j < k+3) :
    (pref t).getD j 0 = (pref k).getD j 0 := by
  induction t, hk using Nat.le_induction with
  | base => rfl
  | succ t ht ih => rw [extendsPrefix j t (by omega), ih]

private theorem readAt {j k : ℕ} (h : j < k+3) : (pref k).getD j 0 = a j := by
  unfold a
  rcases le_total j k with hk | hk
  · exact agrees hk (by omega)
  · exact (agrees hk h).symm


theorem recurrence (n : ℕ) : a (n+3) = a ((n+2)/a (n+2)) + a ((n+1)/a (n+1)) := by
  rw [← readAt (k := n+1) (by omega : n+3 < n+1+3), pref,
      List.getD_append_right _ _ _ _ (by rw [size]), size, Nat.sub_self]
  simp only [List.getD_cons_zero, Nat.reduceSubDiff]
  rw [readAt (by omega : n+2 < n+3), readAt (by omega : n+1 < n+3)]
  rw [readAt (by have := Nat.div_le_self (n+2) (a (n+2)); omega),
      readAt (by have := Nat.div_le_self (n+1) (a (n+1)); omega)]

/-- At a multiple of its own value, a repeated pair copies the sum at the
two adjacent quotient indices. -/
theorem aligned_pair {d m : ℕ} (hd : 2 ≤ d)
    (previous : a (d*(m+1)-1) = d) (current : a (d*(m+1)) = d) :
    a (d*(m+1)+1) = a m + a (m+1) := by
  have expansion : d*(m+1) = m*d+d := by ring
  let j := d*(m+1)-2
  have j1 : j+1 = d*(m+1)-1 := by dsimp [j]; omega
  have j2 : j+2 = d*(m+1) := by dsimp [j]; omega
  have j3 : j+3 = d*(m+1)+1 := by dsimp [j]; omega
  have divlo : (d*(m+1)-1)/d = m := by
    have h1 : m ≤ (d*(m+1)-1)/d := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
    have h2 : (d*(m+1)-1)/d < m+1 := (Nat.div_lt_iff_lt_mul (by omega)).mpr (by
      rw [Nat.mul_comm (m+1) d]; omega)
    omega
  have divhi : d*(m+1)/d = m+1 := by simp [Nat.ne_of_gt (show 0<d by omega)]
  have eq := recurrence j
  simp only [j3,j2,j1,current,previous,divhi,divlo] at eq
  omega

private theorem initial_edge (k : ℕ) (hk : 1 ≤ k) (small : k < 8) :
    ∃ m : ℕ, 1 ≤ m ∧ ((a m = k ∧ a (m+1) = k+1) ∨ (a m = k+1 ∧ a (m+1) = k)) := by
  interval_cases k
  · exact ⟨2, by decide, by decide +kernel⟩
  · exact ⟨6, by decide, by decide +kernel⟩
  · exact ⟨10, by decide, by decide +kernel⟩
  · exact ⟨28, by decide, by decide +kernel⟩
  · exact ⟨35, by decide, by decide +kernel⟩
  · exact ⟨66, by decide, by decide +kernel⟩
  · exact ⟨70, by decide, by decide +kernel⟩

/-- Find an aligned repeated value at the scale 2*k for an existing edge. -/
def H1 : Prop :=
  ∀ k m : ℕ, 4 ≤ k → 1 ≤ m →
    ((a m = k ∧ a (m+1) = k+1) ∨ (a m = k+1 ∧ a (m+1) = k)) →
    ∃ t : ℕ, 1 ≤ t ∧ a t + a (t+1) = 2*k+1 ∧
      a ((2*k)*(t+1)-1) = 2*k ∧ a ((2*k)*(t+1)) = 2*k

/-- Find an aligned repeated value at the scale 2*k+2 for an existing edge. -/
def H2 : Prop :=
  ∀ k m : ℕ, 4 ≤ k → 1 ≤ m →
    ((a m = k ∧ a (m+1) = k+1) ∨ (a m = k+1 ∧ a (m+1) = k)) →
    ∃ t : ℕ, 1 ≤ t ∧ a t + a (t+1) = 2*k+1 ∧
      a ((2*k+2)*(t+1)-1) = 2*k+2 ∧ a ((2*k+2)*(t+1)) = 2*k+2

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a335898.main := by
  intro h1 h2
  let edge (k : ℕ) := ∃ m : ℕ, 1 ≤ m ∧
    ((a m = k ∧ a (m+1) = k+1) ∨ (a m = k+1 ∧ a (m+1) = k))
  have allEdges (k : ℕ) (hk : 1 ≤ k) : edge k := by
    induction k using Nat.strong_induction_on with
    | h k ih =>
      by_cases small : k < 8
      · exact initial_edge k hk small
      let j := k/2
      have hj : 4 ≤ j := by dsimp [j]; omega
      obtain ⟨m,hm,em⟩ := ih j (by dsimp [j]; omega) (by omega)
      rcases (show k = 2*j ∨ k = 2*j+1 by dsimp [j]; omega) with even | odd
      · obtain ⟨t,ht,src,prev,cur⟩ := h1 j m hj hm em
        have out := (aligned_pair (d := 2*j) (m := t) (by omega) prev cur).trans src
        have hp : 1 ≤ (2*j)*(t+1) := Nat.succ_le_of_lt (Nat.mul_pos (by omega) (by omega))
        exact ⟨_, hp, Or.inl ⟨by omega, by omega⟩⟩
      · obtain ⟨t,ht,src,prev,cur⟩ := h2 j m hj hm em
        have out := (aligned_pair (d := 2*j+2) (m := t) (by omega) prev cur).trans src
        have hp : 1 ≤ (2*j+2)*(t+1) := Nat.succ_le_of_lt (Nat.mul_pos (by omega) (by omega))
        exact ⟨_, hp, Or.inr ⟨by omega, by omega⟩⟩
  intro v hv
  obtain ⟨m,hm,em⟩ := allEdges v hv
  rcases em with ⟨a0,_⟩ | ⟨_,a1⟩
  · exact ⟨m,hm,a0⟩
  · exact ⟨m+1,by omega,a1⟩

end OMA.R_oeis_a335898_R2
