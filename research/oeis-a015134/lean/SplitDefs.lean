import Mathlib.Data.ZMod.Basic
import Mathlib.Dynamics.PeriodicPts.Defs

namespace A015134.SplitPrimes
open Function

def SplitSpectrum (p d : ℕ) : Prop := ∀ k : ℕ, ∃ c : ZMod (p^(k+1)),
  ∀ z : ZMod (p^(k+1)) × ZMod (p^(k+1)),
    ((z.1.val : ZMod p) ≠ 0 ∨ (z.2.val : ZMod p) ≠ 0) →
    minimalPeriod (fun v : ZMod (p^(k+1)) × ZMod (p^(k+1)) => (v.2,v.1+v.2)) z =
      if z.2=c*z.1 then d*p^k else 2*(d*p^k)

end A015134.SplitPrimes
