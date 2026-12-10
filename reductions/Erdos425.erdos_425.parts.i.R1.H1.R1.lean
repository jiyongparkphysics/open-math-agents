import OMAReductions.R_Erdos425_erdos_425_parts_i_R1

namespace OMA.R_Erdos425_erdos_425_parts_i_R1_H1_R1

open Filter Erdos425

/-- The normalized excess has a finite limit along perfect cubes. -/
def H1 : Prop :=
  let w : ℕ → ℝ := fun n => (n : ℝ) ^ ((3 : ℝ) / 4) * (Real.log n) ^ (-(3 : ℝ) / 2)
  let e : ℕ → ℝ := fun n => (pairProductExtremal n : ℝ) - Nat.primeCounting n
  ∃ L : ℝ, Tendsto (fun j : ℕ => e (j ^ 3) / w (j ^ 3)) atTop (nhds L)

/-- Approximation by cubes: the weight ratio tends to one and the scaled
difference of the two excess counts tends to zero. -/
def H2 : Prop :=
  let w : ℕ → ℝ := fun n => (n : ℝ) ^ ((3 : ℝ) / 4) * (Real.log n) ^ (-(3 : ℝ) / 2)
  let e : ℕ → ℝ := fun n => (pairProductExtremal n : ℝ) - Nat.primeCounting n
  ∃ k : ℕ → ℕ, Tendsto k atTop atTop ∧
    Tendsto (fun n => w (k n ^ 3) / w n) atTop (nhds 1) ∧
    Tendsto (fun n => (e n - e (k n ^ 3)) / w n) atTop (nhds 0)

theorem main : H1 → H2 → OMA.R_Erdos425_erdos_425_parts_i_R1.H1 := by
  let w : ℕ → ℝ := fun n => (n : ℝ) ^ ((3 : ℝ) / 4) * (Real.log n) ^ (-(3 : ℝ) / 2)
  let e : ℕ → ℝ := fun n => (pairProductExtremal n : ℝ) - Nat.primeCounting n
  rintro ⟨L, hL⟩ ⟨k, hk, hr, hd⟩
  change Tendsto (fun j : ℕ => e (j ^ 3) / w (j ^ 3)) atTop (nhds L) at hL
  change Tendsto (fun n => w (k n ^ 3) / w n) atTop (nhds 1) at hr
  change Tendsto (fun n => (e n - e (k n ^ 3)) / w n) atTop (nhds 0) at hd
  refine ⟨L, ?_⟩
  change Tendsto (fun n => e n / w n) atTop (nhds L)
  have ht := ((hL.comp hk).mul hr).add hd
  rw [mul_one, add_zero] at ht
  apply ht.congr'
  filter_upwards [hk.eventually_ge_atTop 2, eventually_ge_atTop 2] with n hk2 hn2
  have pos (t : ℕ) (h : 2 ≤ t) : 0 < w t := by
    have ht1 : (1 : ℝ) < t := by exact_mod_cast (show 1 < t by omega)
    exact mul_pos (Real.rpow_pos_of_pos (by linarith) _) (Real.rpow_pos_of_pos (Real.log_pos ht1) _)
  have hcube : 2 ≤ k n ^ 3 := le_trans (by decide : 2 ≤ 2 ^ 3) (Nat.pow_le_pow_left hk2 3)
  have hw1 := (pos (k n ^ 3) hcube).ne'
  have hw2 := (pos n hn2).ne'
  change e (k n ^ 3) / w (k n ^ 3) * (w (k n ^ 3) / w n) +
    (e n - e (k n ^ 3)) / w n = e n / w n
  field_simp [hw1, hw2]
  ring

end OMA.R_Erdos425_erdos_425_parts_i_R1_H1_R1
