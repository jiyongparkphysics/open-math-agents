import A183244.Board.Growth
import A183244.Board.Aggregate
import A183244.Board.ClassSupport
import A183244.Board.PermBase

namespace OMA.Displacement.AllRows

open Finset

/-- OEIS A183244 in its original one-based row and column coordinates. -/
def entry (r n : ℕ) : ℕ :=
  ((univ : Finset (Equiv.Perm (Fin (r + 2*n - 1)))).filter fun p =>
    ∀ i, (n : ℤ) ≤ |((p i).val : ℤ) - i.val|).card

theorem entry_eq_boardCount (s n : ℕ) : entry (s+1) n = boardCount s n := by
  unfold entry
  rw [show s+1+2*n-1 = 2*n+s by omega]
  rfl

/-- Only the anti-diagonal of the base board contributes to the fixed-row tail. -/
theorem tail_by_classes (s n : ℕ) (hn : s ≤ n) :
    entry (s+1) n = ∑ k : Fin (s+1), classCount s s k.val (s-k.val) *
      ((k.val+1)*(s-k.val+1))^(n-s) := by
  rw [entry_eq_boardCount, show n = (n-s)+s by omega]
  rw [board_tail s (n-s) (fun m i j h => classCount_step s m i j h)]
  apply sum_congr rfl
  intro k _
  let j : Fin (s+1) := ⟨s-k.val, by omega⟩
  rw [Fintype.sum_eq_single j]
  · change ((k.val + 1) * (s-k.val+1))^(n-s) * _ = _
    rw [show n-s+s-s = n-s by omega, mul_comm]
  · intro l hl
    have h : k.val + l.val ≠ s := by
      intro e
      apply hl
      apply Fin.ext
      change l.val = s-k.val
      omega
    rw [base_offdiag s k.val l.val h, mul_zero]

/-- Executable first-row expansion of the finite prefix of any fixed row. -/
theorem entry_eq_expand (s n : ℕ) :
    entry (s+1) n = OMA.PermBase.expand (2*n+s) (OMA.PermBase.gap n (2*n+s)) := by
  rw [entry_eq_boardCount, ← OMA.PermBase.count_expand]
  unfold boardCount OMA.PermBase.count
  congr 1
  ext p
  simp only [mem_filter, mem_univ, true_and, gapOK, OMA.PermBase.gap, decide_eq_true_eq]

  exact ⟨fun h => (Finset.mem_filter.mp h).2, fun h => Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩⟩

end OMA.Displacement.AllRows
