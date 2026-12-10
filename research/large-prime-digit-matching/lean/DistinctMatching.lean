import DistinctMatchingBase
import DistinctAllValues

namespace DigitPermanent

/-- For every prime at least 23, every set of at most eight numbers from 1 to 10
matches every equally long list of distinct nonzero field coefficients. -/
theorem distinct_coefficients {p k : ℕ} [Fact p.Prime] (lower : 23 ≤ p) (upto : k ≤ 8)
    (a : Fin k → ZMod p) (units : ∀ i, IsUnit (a i)) (apart : Function.Injective a)
    (D : Finset ℕ) (digits_subset : D ⊆ Finset.Icc 1 10) (count : D.card = k) :
    ∃ f : Fin k → D, Function.Injective f ∧ Function.Injective (fun i => a i * ((f i).val : ZMod p)) :=
  matching_of_checks deletions small_values lower upto a units apart D digits_subset count

end DigitPermanent
