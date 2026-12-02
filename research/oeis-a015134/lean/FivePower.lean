import FiveCount
import FiveSum
import FivePeriods

namespace A015134

theorem orbitCount_five_pow (k : ℕ) :
    (OMA.S_oeis_a015134.a (5^k) : ℚ) = (5^k+1)/2 := by
  rw [FiveCount.a_eq_sum_inverse_period]
  change totLength k = _
  induction k with
  | zero => norm_num [totLength_zero]
  | succ k ih =>
    rw [totLength_step k (primitive_period_five k), ih, pow_succ]
    ring

end A015134
