import Mathlib

namespace MatchingPeeling.BlockedSharp
def rows : Fin 5 → ℕ := ![1,107,55,188,71]
def digits : Fin 5 → ℕ := ![2,3,4,6,9]

theorem blocked_at_211 :
    Nat.Prime 211 ∧ (∀ i : Fin 5, Nat.Coprime (rows i) 211) ∧
    (∀ j : Fin 5, digits j ∈ Finset.Icc 1 10) ∧
    (∀ i j : Fin 5, ∃ u v : Fin 5, u ≠ i ∧ v ≠ j ∧
      (rows u * digits v) % 211 = (rows i * digits j) % 211) :=
  by decide +kernel

theorem distinct_rows_and_digits :
    Function.Injective rows ∧ Function.Injective digits := by decide +kernel

theorem diagonal_matches :
    Function.Injective (fun i : Fin 5 => (rows i * digits i) % 211) := by decide +kernel

theorem upstream_prime_condition : 211 ∣ 10^4 - 1*6*7*7 := by decide +kernel
end MatchingPeeling.BlockedSharp
