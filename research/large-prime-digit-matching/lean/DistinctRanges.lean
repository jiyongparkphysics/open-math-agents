import DistinctValues
import DistinctTable

namespace DigitPermanent
open Finset

set_option maxRecDepth 32768
set_option maxHeartbeats 3000000

def exponents : List ℕ := [1,3,5,7,11,13]

def eqTest (h m : ℕ) : Bool :=
  let D := digits m
  decide (D.card = 0 ∨ 8 < D.card ∨
    T h (code D) = step h (fun S => T h (code S)) D)

def batchTest (b : ℕ) : Bool :=
  (List.range 32).all fun i => exponents.all fun h => eqTest h (32*b+i)

theorem encode : ∀ S ∈ (Icc 1 10).powerset, code S < 1024 ∧ digits (code S) = S := by
  decide +kernel

theorem eval_of_batches (checked : ∀ i : Fin 32, batchTest i.val = true)
    {h : ℕ} (mem : h ∈ exponents) {k : ℕ} (d : Fin k → ℕ)
    (hd : Function.Injective d) (hsub : entries d ⊆ Icc 1 10) (hk : k ≤ 8) :
    value d h = T h (code (entries d)) := by
  apply table_sound (fun S => T h (code S)) _ _ d hd hsub hk
  · have all : ∀ e ∈ exponents, T e (code ∅) = 1 := by decide +kernel
    exact all h mem
  · intro S hs ne bound
    obtain ⟨lt,eq⟩ := encode S (mem_powerset.mpr hs)
    let m := code S
    have ck := List.all_eq_true.mp (checked ⟨m/32, by dsimp [m]; omega⟩)
      (m%32) (List.mem_range.mpr (Nat.mod_lt _ (by decide)))
    have ck' := List.all_eq_true.mp ck h mem
    change eqTest h (32*(m/32)+m%32) = true at ck'
    rw [Nat.div_add_mod] at ck'
    have alt := of_decide_eq_true ck'
    change (digits m).card = 0 ∨ 8 < (digits m).card ∨ _ at alt
    rw [show digits m = S from eq] at alt
    exact (alt.resolve_left (card_pos.mpr ne).ne').resolve_left (Nat.not_lt.mpr bound)

end DigitPermanent
