import A183244.WordDef
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace OMA.Displacement.AllRows

/-- The fixed-row expression evaluated on the tail n ≥ s. -/
def wordTail (s n : ℕ) : ℕ :=
  ∑ k : Fin (s+1), (k.val.factorial * (s-k.val).factorial * (wordSum s k.val)^2) *
    ((k.val+1)*(s-k.val+1))^(n-s)

set_option maxRecDepth 100000
set_option maxHeartbeats 10000000

theorem word_vector_0 : ∀ k : Fin 1,
    wordSum 0 k.val = (#[1] : Array ℕ)[k.val]! := by
  decide +kernel

theorem word_vector_1 : ∀ k : Fin 2,
    wordSum 1 k.val = (#[1, 1] : Array ℕ)[k.val]! := by
  decide +kernel

theorem word_vector_5 : ∀ k : Fin 6,
    wordSum 5 k.val = (#[1, 129, 922, 922, 129, 1] : Array ℕ)[k.val]! := by
  decide +kernel

theorem word_vector_6 : ∀ k : Fin 7,
    wordSum 6 k.val = (#[1, 321, 4887, 11234, 4887, 321, 1] : Array ℕ)[k.val]! := by
  decide +kernel

theorem word_vector_7 : ∀ k : Fin 8,
    wordSum 7 k.val = (#[1, 769, 23151, 106439, 106439, 23151, 769, 1] : Array ℕ)[k.val]! := by
  decide +kernel

theorem base_vector_0 : ∀ k : Fin 1,
    k.val.factorial * (0-k.val).factorial * wordSum 0 k.val^2 =
      (#[1] : Array ℕ)[k.val]! := by
  decide +kernel

theorem base_vector_1 : ∀ k : Fin 2,
    k.val.factorial * (1-k.val).factorial * wordSum 1 k.val^2 =
      (#[1, 1] : Array ℕ)[k.val]! := by
  decide +kernel

theorem base_vector_5 : ∀ k : Fin 6,
    k.val.factorial * (5-k.val).factorial * wordSum 5 k.val^2 =
      (#[120, 399384, 10201008, 10201008, 399384, 120] : Array ℕ)[k.val]! := by
  decide +kernel

theorem base_vector_6 : ∀ k : Fin 7,
    k.val.factorial * (6-k.val).factorial * wordSum 6 k.val^2 =
      (#[720, 12364920, 1146372912, 4543299216, 1146372912, 12364920, 720] : Array ℕ)[k.val]! := by
  decide +kernel

theorem base_vector_7 : ∀ k : Fin 8,
    k.val.factorial * (7-k.val).factorial * wordSum 7 k.val^2 =
      (#[5040, 425779920, 128632512240, 1631413543824, 1631413543824, 128632512240, 425779920, 5040] : Array ℕ)[k.val]! := by
  decide +kernel

theorem wordTail_0 (t : ℕ) : wordTail 0 (0+t) =
    1 := by
  simp only [wordTail, Nat.add_sub_cancel_left, word_vector_0]
  norm_num [Fin.sum_univ_succ, Nat.factorial]

theorem wordTail_1 (t : ℕ) : wordTail 1 (1+t) =
    2 * 2^t := by
  simp only [wordTail, Nat.add_sub_cancel_left, word_vector_1]
  norm_num [Fin.sum_univ_succ, Nat.factorial]
  ring

theorem wordTail_5 (t : ℕ) : wordTail 5 (5+t) =
    240 * 6^t + 798768 * 10^t + 20402016 * 12^t := by
  simp only [wordTail, Nat.add_sub_cancel_left, word_vector_5]
  norm_num [Fin.sum_univ_succ, Nat.factorial]
  ring

theorem wordTail_6 (t : ℕ) : wordTail 6 (6+t) =
    1440 * 7^t + 24729840 * 12^t + 2292745824 * 15^t + 4543299216 * 16^t := by
  simp only [wordTail, Nat.add_sub_cancel_left, word_vector_6]
  norm_num [Fin.sum_univ_succ, Nat.factorial]
  ring

theorem wordTail_7 (t : ℕ) : wordTail 7 (7+t) =
    10080 * 8^t + 851559840 * 14^t + 257265024480 * 18^t + 3262827087648 * 20^t := by
  simp only [wordTail, Nat.add_sub_cancel_left, word_vector_7]
  norm_num [Fin.sum_univ_succ, Nat.factorial]
  ring

end OMA.Displacement.AllRows
