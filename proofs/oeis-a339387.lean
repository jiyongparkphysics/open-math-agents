import OMAStatements.S_oeis_a339387
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Nat.Squarefree

namespace OMA.A339387Pairs

private theorem normalized (n k d b a : ℕ) (hd : 0 < d) (hg : n.gcd k = d)
    (hn : b*d=n) (hk : a*d=k) : n.lcm k / n.gcd k = a*b := by
  rw [Nat.lcm_eq_mul_div, hg]
  have hm : n*k = d*(d*(a*b)) := by rw [← hn, ← hk]; ac_rfl
  rw [hm, Nat.mul_div_cancel_left _ hd, Nat.mul_div_cancel_left _ hd]

theorem pair_values (n k : ℕ) (hk : 0 < k) (hkn : k < n) :
    let d := n.gcd k
    let b := n/d
    let a := k/d
    (n.lcm k / n.gcd k) % k +
      (n.lcm (n-k) / n.gcd (n-k)) % (n-k) = b*(b%d) ∧
    (n.lcm k / n.gcd k) % n +
      (n.lcm (n-k) / n.gcd (n-k)) % n = b*(a%d+(b-a)%d) := by
  let d := n.gcd k
  let b := n/d
  let a := k/d
  change _ = b*(b%d) ∧ _ = b*(a%d+(b-a)%d)
  have hd : 0 < d := Nat.gcd_pos_of_pos_right n hk
  have hn : b*d=n := Nat.div_mul_cancel (Nat.gcd_dvd_left n k)
  have ha : a*d=k := Nat.div_mul_cancel (Nat.gcd_dvd_right n k)
  have hab : a ≤ b := Nat.div_le_div_right (Nat.le_of_lt hkn)
  have hc : (b-a)*d=n-k := by rw [Nat.sub_mul, hn, ha]
  have hfirst := normalized n k d b a hd rfl hn ha
  have hsecond := normalized n (n-k) d b (b-a) hd (Nat.gcd_self_sub_right (Nat.le_of_lt hkn)) hn hc
  rw [hfirst, hsecond]
  constructor
  · calc
      a*b % k + (b-a)*b % (n-k) = a*(b%d)+(b-a)*(b%d) := by
        exact congrArg₂ (· + ·) (by rw [← ha, Nat.mul_mod_mul_left]) (by rw [← hc, Nat.mul_mod_mul_left])
      _ = b*(b%d) := by rw [← Nat.add_mul, Nat.add_sub_of_le hab]
  · calc
      a*b % n + (b-a)*b % n = b*(a%d)+b*((b-a)%d) := by
        rw [← hn, Nat.mul_comm a b, Nat.mul_comm (b-a) b,
          Nat.mul_mod_mul_left, Nat.mul_mod_mul_left]
      _ = b*(a%d+(b-a)%d) := (Nat.mul_add ..).symm

end OMA.A339387Pairs

namespace OMA.A339387Pairs

open Finset

theorem sum_strict (A B : ℕ → ℕ) (n p : ℕ) (hp : 0 < p) (hpn : p < n)
    (hend : A n = B n)
    (hweak : ∀ k, 0 < k → k < n → A k + A (n-k) ≤ B k + B (n-k))
    (hstrict : A p + A (n-p) < B p + B (n-p)) :
    (∑ k ∈ Finset.Icc 1 n, A k) < ∑ k ∈ Finset.Icc 1 n, B k := by
  have hpair : (∑ k ∈ Ico 1 n, (A k + A (n-k))) <
      ∑ k ∈ Ico 1 n, (B k + B (n-k)) := by
    apply sum_lt_sum
    · intro k hk
      exact hweak k (mem_Ico.mp hk).1 (mem_Ico.mp hk).2
    · exact ⟨p, mem_Ico.mpr ⟨hp, hpn⟩, hstrict⟩
  have reflect (f : ℕ → ℕ) :
      (∑ k ∈ Ico 1 n, f (n-k)) = ∑ k ∈ Ico 1 n, f k := by
    simpa using (sum_Ico_reflect f 1 (m := n) (n := n) (by omega))
  rw [sum_add_distrib, sum_add_distrib, reflect A, reflect B] at hpair
  have split : Icc 1 n = insert n (Ico 1 n) := by
    ext k
    simp only [mem_Icc, mem_insert, mem_Ico]
    omega
  have fresh : n ∉ Ico 1 n := by simp
  rw [split, sum_insert fresh, sum_insert fresh, hend]
  omega

end OMA.A339387Pairs

namespace OMA.A339387Pairs

lemma residues_cover {a b d : ℕ} (hab : a ≤ b) :
    b % d ≤ a % d + (b - a) % d := by
  calc
    b % d = (a + (b - a)) % d := by rw [Nat.add_sub_of_le hab]
    _ = (a % d + (b - a) % d) % d := Nat.add_mod _ _ _
    _ ≤ _ := Nat.mod_le _ _

lemma prime_witness {p n : ℕ} (hn : 0 < n) (hp : Nat.Prime p) (hdiv : p * p ∣ n) :
    p < n ∧
    (let d := Nat.gcd n p
     let b := n / d
     let a := p / d
     b * (b % d) < b * (a % d + (b - a) % d)) := by
  obtain ⟨c, rfl⟩ := hdiv
  have hc : 0 < c := by cases c <;> simp_all
  have hp1 := hp.one_lt
  have hpc : 0 < p * c := Nat.mul_pos hp.pos hc
  have hg : Nat.gcd (p * p * c) p = p := Nat.gcd_eq_right (by
    exact ⟨p * c, Nat.mul_assoc _ _ _⟩)
  constructor
  · have hsq : p < p * p := by simpa using Nat.mul_lt_mul_of_pos_left hp1 hp.pos
    exact hsq.trans_le (Nat.le_of_dvd hn ⟨c, rfl⟩)
  · dsimp only
    rw [hg, Nat.mul_assoc, Nat.mul_div_cancel_left _ hp.pos, Nat.div_self hp.pos,
      Nat.mul_mod_right, Nat.mod_eq_of_lt hp1, Nat.mul_zero]
    exact Nat.mul_pos hpc (by omega)

end OMA.A339387Pairs

open OMA.S_oeis_a339387 OMA.A339387Pairs

theorem OMA.solution : type_of% @OMA.S_oeis_a339387.main := by
  intro n hn heq
  apply Nat.squarefree_iff_prime_squarefree.mpr
  intro p hp hdiv
  obtain ⟨hpn, hw⟩ := prime_witness hn hp hdiv
  have hlt : varying n < fixed n := by
    have hset : Finset.Ico 1 (n + 1) = Finset.Icc 1 n := by
      ext k
      simp only [Finset.mem_Ico, Finset.mem_Icc]
      omega
    unfold varying fixed
    rw [hset]
    apply sum_strict (fun k => quotient n k % k) (fun k => quotient n k % n)
      n p hp.pos hpn rfl
    · intro k hk hkn
      obtain ⟨h₁, h₂⟩ := pair_values n k hk hkn
      dsimp only [quotient]
      rw [h₁, h₂]
      exact Nat.mul_le_mul_left _ (residues_cover (Nat.div_le_div_right hkn.le))
    · obtain ⟨h₁, h₂⟩ := pair_values n p hp.pos hpn
      dsimp only [quotient]
      rwa [h₁, h₂]
  exact hlt.ne heq
