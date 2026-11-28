import A183244.SpanningBridge
import A183244.FerrersEquality

namespace OMA.Displacement.AllRows

theorem wordGraph_treeCount {s : ℕ} (w : Fin s → Bool) :
    (wordGraph w).spanningTreeCount = wordWeight w := by
  have h := FerrersBound.ferrers_eq (wordGraph w) (wordGraph_ferrers w) (wordGraph_positive w)
  rw [wordGraph_degree_product] at h
  exact Nat.eq_of_mul_eq_mul_left (Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)) h

/-- The fully labelled Gessel–Stanley tree count equals the binary-word degree product sum. -/
theorem gesselStanley_wordSum (s k : ℕ) : gesselStanley s k = wordSum s k := by
  rw [gesselStanley_eq_graph]
  unfold wordSum
  exact Finset.sum_congr rfl (fun w _ => wordGraph_treeCount w.val)

end OMA.Displacement.AllRows
