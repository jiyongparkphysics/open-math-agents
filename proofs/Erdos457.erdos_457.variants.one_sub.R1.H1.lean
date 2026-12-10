import OMAReductions.R_Erdos457_erdos_457_variants_one_sub_R1

/-! The shifted interval product and the binomial expression are both the same rising factorial. -/

open Finset Nat

theorem OMA.solution : OMA.R_Erdos457_erdos_457_variants_one_sub_R1.H1 := by
  intro n k
  rw [← Ico_add_one_right_eq_Icc, prod_Ico_eq_prod_range,
    ← ascFactorial_eq_factorial_mul_choose, ascFactorial_eq_prod_range]
  simp [Nat.add_assoc]
