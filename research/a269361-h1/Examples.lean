import OMAReductions.R_oeis_a269361_R1

namespace A269361

open OMA.S_oeis_a269361 FibGraph

/-- No direct edge connects 11049 to a smaller positive integer. -/
theorem local_minimum_11049 {z : ℕ} (hz : 0 < z) (hlt : z < 11049) :
    ¬ IsFibbinary (11049*z) := by
  have checked : (List.range 11049).all
      (fun i => decide (i = 0 ∨ (11049*i) &&& (2*(11049*i)) ≠ 0)) = true := by
    decide +kernel
  intro hf
  have h := of_decide_eq_true (List.all_eq_true.mp checked z (List.mem_range.mpr hlt))
  exact (h.resolve_left hz.ne') (maskOfFib hf)

/-- `11049 = 87*(2^7-1)` and `261 = 87*3` share the neighbor obtained from
the twelve-digit base-128 repunit, divided by 261. -/
theorem two_edges_261_11049 : ∃ h : ℕ, 0 < h ∧ IsFibbinary (261*h) ∧ IsFibbinary (h*11049) := by
  exact ⟨583546417891032877645, by decide, fibOfMask (by decide), fibOfMask (by decide)⟩

/-- `24573 = 3*(2^13-1)` and `9 = 3*3` share the neighbor obtained from
the six-digit base-8192 repunit, divided by 9. -/
theorem two_edges_9_24573 : ∃ h : ℕ, 0 < h ∧ IsFibbinary (9*h) ∧ IsFibbinary (h*24573) := by
  exact ⟨4099776921874378297, by decide, fibOfMask (by decide), fibOfMask (by decide)⟩

/-- Smaller explicit bridges found by bounded search, checked against the official predicate. -/
theorem small_bridges :
    (IsFibbinary (865*12201) ∧ IsFibbinary (12201*11049)) ∧
    (IsFibbinary (1213*28217) ∧ IsFibbinary (28217*24573)) ∧
    (IsFibbinary (43145*1805881) ∧ IsFibbinary (1805881*1572861)) := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> exact fibOfMask (by decide)

end A269361
