import DistinctFactorsTable
import DistinctValues

namespace DigitPermanentFactors

def rowOK (m : ℕ) : Bool :=
  let k := (DigitPermanent.digits m).card
  decide (k < 4 ∨ 8 < k) || check (fun h => DigitPermanent.T h m) (row m)

def blockOK (b : ℕ) : Bool := (List.range 32).all fun j => rowOK (32*b+j)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
private theorem allBlocks (b : Fin 32) : blockOK b.val = true := by
  fin_cases b <;> decide +kernel

theorem covered {m p : ℕ} (hm : m < 1024) (h4 : 4 ≤ (DigitPermanent.digits m).card)
    (h8 : (DigitPermanent.digits m).card ≤ 8) (hp : p.Prime) (h23 : 23 ≤ p) :
    ∃ h ∈ [1,3,5,7,11,13], (p-1).Coprime h ∧ ¬p ∣ DigitPermanent.T h m := by
  let b : Fin 32 := ⟨m/32, by omega⟩
  have hh := List.all_eq_true.mp (allBlocks b) (m % 32)
    (List.mem_range.mpr (Nat.mod_lt _ (by decide)))
  have eq : 32*b.val + m % 32 = m := by dsimp [b]; omega
  change rowOK (32*b.val + m%32) = true at hh
  rw [eq] at hh
  simp only [rowOK, Bool.or_eq_true, decide_eq_true_eq] at hh
  rcases hh with small | ok
  · omega
  · exact check_sound ok hp h23

end DigitPermanentFactors
