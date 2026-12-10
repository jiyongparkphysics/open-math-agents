import RangeRules
import RangeIndex

namespace RationalSparse.Range
open MatchingArithmetic

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem cover : ∀ J ∈ (Finset.Icc 1 10).powerset, 3 ≤ J.card → J.card ≤ 8 →
    limit J rules = 1 ∨ ∃ b ∈ batches, J = b.1.toFinset ∧ limit J rules = b.2 := by decide +kernel

end RationalSparse.Range
