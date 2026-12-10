import PrattTable

namespace MatchingPratt

def blockOK (k : ℕ) : Bool := (List.range 32).all fun j =>
  let i := k * 32 + j
  i ≥ 1561 || rowCheck table i

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
private theorem allBlocks (k : Fin 49) : blockOK k.val = true := by
  fin_cases k <;> decide +kernel

theorem allRows (i : ℕ) (hi : i < 1561) : rowCheck table i = true := by
  let k : Fin 49 := ⟨i / 32, by omega⟩
  have hh := List.all_eq_true.mp (allBlocks k) (i % 32)
    (List.mem_range.mpr (Nat.mod_lt _ (by decide)))
  have he : k.val * 32 + i % 32 = i := by dsimp [k]; omega
  simpa only [he, Bool.or_eq_true, decide_eq_true_eq, Nat.not_le.mpr hi, false_or] using hh

theorem primeAt_prime (i : ℕ) : (primeAt i).Prime := by
  by_cases h : i < 1561
  · simpa only [primeAt, if_pos h] using prime_of_rows allRows i h
  · simpa only [primeAt, if_neg h] using Nat.prime_two

end MatchingPratt
