import DecimalRows
import DigitCertificate

namespace MatchingPeeling.DecimalTable
theorem matching {p : ℕ} (hp : p ∈ primes) {R : Type*} (I : Finset R) (J : Finset ℕ)
    (size : I.card = J.card) (small : J.card ≤ 8) (digits : J ⊆ Finset.Icc 1 10)
    (a : R → ZMod p) (ha : ∀ i ∈ I, IsUnit (a i)) :
    ∃ f : I → J, Function.Injective f ∧ Function.Injective
      (fun i => a i.val * ((f i).val : ZMod p)) := by
  obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hp
  exact w.matching (of_decide_eq_true (List.all_eq_true.mp table_ok w hw)) I J size small digits a ha

end MatchingPeeling.DecimalTable
