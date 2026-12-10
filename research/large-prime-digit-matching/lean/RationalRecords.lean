import RationalTree

namespace RationalSparse

def Refutes (b : List ℕ × ℕ) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (R : Finset (ZMod p)), p ∣ b.2 →
  (∀ d ∈ b.1, (d : ZMod p) ≠ 0) → Needs p b.1 R → R.card ≤ b.1.length → 1 ∈ R → False

theorem from_check (b : List ℕ × ℕ) (t : Tree)
    (hc : check b.2 b.1.length b.1 9 [(1,1)] t = true) : Refutes b := by
  intro p inst R hdiv hd hn hcap h1
  apply check_sound hdiv hd hn hcap 9 [(1,1)] t _ hc
  constructor
  · simp [denominatorOK]
  · simpa [val] using h1

end RationalSparse
