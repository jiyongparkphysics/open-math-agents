import RangeApply
import RangeCoverage
import RangeNumbers0
import RangeNumbers1
import RangeNumbers2
import RangeNumbers3
import RangeNumbers4
import RangeNumbers5
import RangeNumbers6
import RangeNumbers7

namespace RationalSparse.Range

private theorem join_pass {a b : List (List ℕ × ℕ)} (ha : ∀ x ∈ a, Refutes x)
    (hb : ∀ x ∈ b, Refutes x) : ∀ x ∈ a ++ b, Refutes x := List.forall_mem_append.mpr ⟨ha,hb⟩

theorem all_pass : ∀ b ∈ batches, Refutes b :=
  join_pass (join_pass (join_pass (join_pass (join_pass (join_pass
    (join_pass passBatch0 passBatch1) passBatch2) passBatch3) passBatch4) passBatch5)
    passBatch6) passBatch7

theorem matching_above_3000 {p : ℕ} (hp : p.Prime) (big : 3000 < p)
    (A : Fin 8 → ZMod p) (units : ∀ i, IsUnit (A i)) (E : Finset ℕ)
    (hE : E ⊆ Finset.Icc 1 10) (size : E.card = 8) :
    ∃ f : Fin 8 → E, Function.Injective f ∧ Function.Injective (fun i => A i * ((f i).val : ZMod p)) :=
  matching_of_cover rules batches rules_ok all_pass cover hp big A units E hE size

end RationalSparse.Range
