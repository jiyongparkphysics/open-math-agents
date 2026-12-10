import OMAReductions.R_oeis_a084318_R1_H2_R1
import Mathlib.NumberTheory.LucasPrimality
import Mathlib.Tactic.ReduceModChar

/-!
# Certificates for the 11-smooth supports in OEIS A084318

The explicit factorizations below certify the successor of each node.
Shared nodes are verified once and reused by the trajectories that meet them.
-/

namespace A84318Smooth

open OMA.S_oeis_a084318

private abbrev ReachesFixed (n : ℕ) : Prop := ∃ k : ℕ, f (f^[k] n) = f^[k] n

private theorem fixed_start {n : ℕ} (h : f n = n) : ReachesFixed n := ⟨0, h⟩

private theorem fixed_before {a b : ℕ} (he : f a = b) (hb : ReachesFixed b) : ReachesFixed a := by
  obtain ⟨k, hk⟩ := hb
  exact ⟨k + 1, by simpa only [Function.iterate_succ_apply, he] using hk⟩

private theorem support_of_list {n : ℕ} {s : List ℕ} (hm : s.prod = n)
    (hp : ∀ p ∈ s, Nat.Prime p) : n.primeFactors = s.toFinset :=
  List.toFinset_eq_of_perm _ _ (Nat.primeFactorsList_unique hm hp).symm

private theorem next_of_list {n v : ℕ} (s t : List ℕ) (hm : s.prod = n)
    (hl : s.toFinset = t.toFinset ∧ t.Nodup ∧ t.Pairwise (· ≤ ·))
    (hp : ∀ p ∈ s, Nat.Prime p) (hc : concat t = v) : f n = v := by
  obtain ⟨hs, hn, ho⟩ := hl
  unfold f
  rw [support_of_list hm hp, hs, (List.toFinset_sort _ hn).mpr ho]
  exact hc

-- Primality certificates for the factors in the trajectories. For the larger
-- primes the witness is a primitive root verified by Lucas's criterion.

private theorem prime_2 : Nat.Prime 2 := by norm_num

private theorem prime_3 : Nat.Prime 3 := by norm_num

private theorem prime_5 : Nat.Prime 5 := by norm_num

private theorem prime_7 : Nat.Prime 7 := by norm_num

private theorem prime_11 : Nat.Prime 11 := by norm_num

private theorem prime_23 : Nat.Prime 23 := by norm_num

private theorem prime_37 : Nat.Prime 37 := by norm_num

private theorem prime_19 : Nat.Prime 19 := by norm_num

private theorem prime_211 : Nat.Prime 211 := by norm_num

private theorem prime_47 : Nat.Prime 47 := by norm_num

private theorem prime_79 : Nat.Prime 79 := by norm_num

private theorem prime_257 : Nat.Prime 257 := by norm_num

private theorem prime_311 : Nat.Prime 311 := by norm_num

private theorem prime_317 : Nat.Prime 317 := by norm_num

private theorem prime_29 : Nat.Prime 29 := by norm_num

private theorem prime_331 : Nat.Prime 331 := by norm_num

private theorem prime_17 : Nat.Prime 17 := by norm_num

private theorem prime_379 : Nat.Prime 379 := by norm_num

private theorem prime_73 : Nat.Prime 73 := by norm_num

private theorem prime_547 : Nat.Prime 547 := by norm_num

private theorem prime_773 : Nat.Prime 773 := by norm_num

private theorem prime_1129 : Nat.Prime 1129 := by norm_num

private theorem prime_2311 : Nat.Prime 2311 := by norm_num

private theorem prime_2357 : Nat.Prime 2357 := by norm_num

private theorem prime_31 : Nat.Prime 31 := by norm_num

private theorem prime_2711 : Nat.Prime 2711 := by norm_num

private theorem prime_3511 : Nat.Prime 3511 := by norm_num

private theorem prime_1237 : Nat.Prime 1237 := by norm_num

private theorem prime_59 : Nat.Prime 59 := by norm_num

private theorem prime_179 : Nat.Prime 179 := by norm_num

private theorem prime_5711 : Nat.Prime 5711 := by norm_num

private theorem prime_131 : Nat.Prime 131 := by norm_num

private theorem prime_181 : Nat.Prime 181 := by norm_num

private theorem prime_3673 : Nat.Prime 3673 := by norm_num

private theorem prime_31237 : Nat.Prime 31237 := by norm_num

private theorem prime_13 : Nat.Prime 13 := by norm_num

private theorem prime_41 : Nat.Prime 41 := by norm_num

private theorem prime_67 : Nat.Prime 67 := by norm_num

private theorem prime_9209 : Nat.Prime 9209 := by norm_num

private theorem prime_73673 : Nat.Prime 73673 := by
  apply lucas_primality 73673 (3 : ZMod 73673)
  · change (3 : ZMod 73673) ^ 73672 = 1
    reduce_mod_char
  · intro q hq hdiv
    have hmem : q ∈ (73672 : ℕ).primeFactors := hq.mem_primeFactors (by exact hdiv) (by decide)
    have hs := support_of_list (n := 73672) (s := [2, 2, 2, 9209]) (by decide) (by
      simp [prime_2, prime_9209])
    rw [hs] at hmem
    rw [show ([2, 2, 2, 9209] : List ℕ).toFinset = ([2, 9209] : List ℕ).toFinset by decide] at hmem
    simp only [List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl
    · change (3 : ZMod 73673) ^ 36836 ≠ 1
      reduce_mod_char
      decide
    · change (3 : ZMod 73673) ^ 8 ≠ 1
      reduce_mod_char
      decide

private theorem prime_599 : Nat.Prime 599 := by norm_num

private theorem prime_12197 : Nat.Prime 12197 := by norm_num

private theorem prime_151 : Nat.Prime 151 := by norm_num

private theorem prime_223 : Nat.Prime 223 := by norm_num

private theorem prime_101 : Nat.Prime 101 := by norm_num

private theorem prime_137 : Nat.Prime 137 := by norm_num

private theorem prime_271 : Nat.Prime 271 := by norm_num

private theorem prime_92683 : Nat.Prime 92683 := by
  apply lucas_primality 92683 (3 : ZMod 92683)
  · change (3 : ZMod 92683) ^ 92682 = 1
    reduce_mod_char
  · intro q hq hdiv
    have hmem : q ∈ (92682 : ℕ).primeFactors := hq.mem_primeFactors (by exact hdiv) (by decide)
    have hs := support_of_list (n := 92682) (s := [2, 3, 3, 19, 271]) (by decide) (by
      simp [prime_2, prime_3, prime_19, prime_271])
    rw [hs] at hmem
    rw [show ([2, 3, 3, 19, 271] : List ℕ).toFinset = ([2, 3, 19, 271] : List ℕ).toFinset by decide] at hmem
    simp only [List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl | rfl
    · change (3 : ZMod 92683) ^ 46341 ≠ 1
      reduce_mod_char
      decide
    · change (3 : ZMod 92683) ^ 30894 ≠ 1
      reduce_mod_char
      decide
    · change (3 : ZMod 92683) ^ 4878 ≠ 1
      reduce_mod_char
      decide
    · change (3 : ZMod 92683) ^ 342 ≠ 1
      reduce_mod_char
      decide

private theorem prime_1112197 : Nat.Prime 1112197 := by
  apply lucas_primality 1112197 (2 : ZMod 1112197)
  · change (2 : ZMod 1112197) ^ 1112196 = 1
    reduce_mod_char
  · intro q hq hdiv
    have hmem : q ∈ (1112196 : ℕ).primeFactors := hq.mem_primeFactors (by exact hdiv) (by decide)
    have hs := support_of_list (n := 1112196) (s := [2, 2, 3, 92683]) (by decide) (by
      simp [prime_2, prime_3, prime_92683])
    rw [hs] at hmem
    rw [show ([2, 2, 3, 92683] : List ℕ).toFinset = ([2, 3, 92683] : List ℕ).toFinset by decide] at hmem
    simp only [List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl
    · change (2 : ZMod 1112197) ^ 556098 ≠ 1
      reduce_mod_char
      decide
    · change (2 : ZMod 1112197) ^ 370732 ≠ 1
      reduce_mod_char
      decide
    · change (2 : ZMod 1112197) ^ 12 ≠ 1
      reduce_mod_char
      decide

private theorem prime_149 : Nat.Prime 149 := by norm_num

private theorem prime_1601 : Nat.Prime 1601 := by norm_num

private theorem prime_449 : Nat.Prime 449 := by norm_num

private theorem prime_5309 : Nat.Prime 5309 := by norm_num

private theorem prime_7253 : Nat.Prime 7253 := by norm_num

private theorem prime_841349 : Nat.Prime 841349 := by
  apply lucas_primality 841349 (2 : ZMod 841349)
  · change (2 : ZMod 841349) ^ 841348 = 1
    reduce_mod_char
  · intro q hq hdiv
    have hmem : q ∈ (841348 : ℕ).primeFactors := hq.mem_primeFactors (by exact hdiv) (by decide)
    have hs := support_of_list (n := 841348) (s := [2, 2, 29, 7253]) (by decide) (by
      simp [prime_2, prime_29, prime_7253])
    rw [hs] at hmem
    rw [show ([2, 2, 29, 7253] : List ℕ).toFinset = ([2, 29, 7253] : List ℕ).toFinset by decide] at hmem
    simp only [List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl
    · change (2 : ZMod 841349) ^ 420674 ≠ 1
      reduce_mod_char
      decide
    · change (2 : ZMod 841349) ^ 29012 ≠ 1
      reduce_mod_char
      decide
    · change (2 : ZMod 841349) ^ 116 ≠ 1
      reduce_mod_char
      decide

private theorem prime_167 : Nat.Prime 167 := by norm_num

private theorem prime_22777 : Nat.Prime 22777 := by norm_num

private theorem prime_61 : Nat.Prime 61 := by norm_num

private theorem prime_131491601 : Nat.Prime 131491601 := by
  apply lucas_primality 131491601 (3 : ZMod 131491601)
  · change (3 : ZMod 131491601) ^ 131491600 = 1
    reduce_mod_char
  · intro q hq hdiv
    have hmem : q ∈ (131491600 : ℕ).primeFactors := hq.mem_primeFactors (by exact hdiv) (by decide)
    have hs := support_of_list (n := 131491600) (s := [2, 2, 2, 2, 5, 5, 17, 61, 317]) (by decide) (by
      simp [prime_2, prime_5, prime_17, prime_61, prime_317])
    rw [hs] at hmem
    rw [show ([2, 2, 2, 2, 5, 5, 17, 61, 317] : List ℕ).toFinset = ([2, 5, 17, 61, 317] : List ℕ).toFinset by decide] at hmem
    simp only [List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl | rfl | rfl
    · change (3 : ZMod 131491601) ^ 65745800 ≠ 1
      reduce_mod_char
      decide
    · change (3 : ZMod 131491601) ^ 26298320 ≠ 1
      reduce_mod_char
      decide
    · change (3 : ZMod 131491601) ^ 7734800 ≠ 1
      reduce_mod_char
      decide
    · change (3 : ZMod 131491601) ^ 2155600 ≠ 1
      reduce_mod_char
      decide
    · change (3 : ZMod 131491601) ^ 414800 ≠ 1
      reduce_mod_char
      decide

private theorem prime_683 : Nat.Prime 683 := by norm_num

private theorem prime_2531 : Nat.Prime 2531 := by norm_num

private theorem prime_58774883 : Nat.Prime 58774883 := by
  apply lucas_primality 58774883 (2 : ZMod 58774883)
  · change (2 : ZMod 58774883) ^ 58774882 = 1
    reduce_mod_char
  · intro q hq hdiv
    have hmem : q ∈ (58774882 : ℕ).primeFactors := hq.mem_primeFactors (by exact hdiv) (by decide)
    have hs := support_of_list (n := 58774882) (s := [2, 17, 683, 2531]) (by decide) (by
      simp [prime_2, prime_17, prime_683, prime_2531])
    rw [hs] at hmem
    simp only [List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl | rfl
    · change (2 : ZMod 58774883) ^ 29387441 ≠ 1
      reduce_mod_char
      decide
    · change (2 : ZMod 58774883) ^ 3457346 ≠ 1
      reduce_mod_char
      decide
    · change (2 : ZMod 58774883) ^ 86054 ≠ 1
      reduce_mod_char
      decide
    · change (2 : ZMod 58774883) ^ 23222 ≠ 1
      reduce_mod_char
      decide

private theorem prime_113 : Nat.Prime 113 := by norm_num

private theorem prime_37039 : Nat.Prime 37039 := by norm_num

private theorem prime_444469 : Nat.Prime 444469 := by
  apply lucas_primality 444469 (2 : ZMod 444469)
  · change (2 : ZMod 444469) ^ 444468 = 1
    reduce_mod_char
  · intro q hq hdiv
    have hmem : q ∈ (444468 : ℕ).primeFactors := hq.mem_primeFactors (by exact hdiv) (by decide)
    have hs := support_of_list (n := 444468) (s := [2, 2, 3, 37039]) (by decide) (by
      simp [prime_2, prime_3, prime_37039])
    rw [hs] at hmem
    rw [show ([2, 2, 3, 37039] : List ℕ).toFinset = ([2, 3, 37039] : List ℕ).toFinset by decide] at hmem
    simp only [List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl
    · change (2 : ZMod 444469) ^ 222234 ≠ 1
      reduce_mod_char
      decide
    · change (2 : ZMod 444469) ^ 148156 ≠ 1
      reduce_mod_char
      decide
    · change (2 : ZMod 444469) ^ 12 ≠ 1
      reduce_mod_char
      decide

private theorem prime_103 : Nat.Prime 103 := by norm_num

private theorem prime_809 : Nat.Prime 809 := by norm_num

private theorem prime_50159 : Nat.Prime 50159 := by
  apply lucas_primality 50159 (7 : ZMod 50159)
  · change (7 : ZMod 50159) ^ 50158 = 1
    reduce_mod_char
  · intro q hq hdiv
    have hmem : q ∈ (50158 : ℕ).primeFactors := hq.mem_primeFactors (by exact hdiv) (by decide)
    have hs := support_of_list (n := 50158) (s := [2, 31, 809]) (by decide) (by
      simp [prime_2, prime_31, prime_809])
    rw [hs] at hmem
    simp only [List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl
    · change (7 : ZMod 50159) ^ 25079 ≠ 1
      reduce_mod_char
      decide
    · change (7 : ZMod 50159) ^ 1618 ≠ 1
      reduce_mod_char
      decide
    · change (7 : ZMod 50159) ^ 62 ≠ 1
      reduce_mod_char
      decide

private theorem prime_44730492067 : Nat.Prime 44730492067 := by
  apply lucas_primality 44730492067 (2 : ZMod 44730492067)
  · change (2 : ZMod 44730492067) ^ 44730492066 = 1
    reduce_mod_char
  · intro q hq hdiv
    have hmem : q ∈ (44730492066 : ℕ).primeFactors := hq.mem_primeFactors (by exact hdiv) (by decide)
    have hs := support_of_list (n := 44730492066) (s := [2, 3, 3, 13, 37, 103, 50159]) (by decide) (by
      simp [prime_2, prime_3, prime_13, prime_37, prime_103, prime_50159])
    rw [hs] at hmem
    rw [show ([2, 3, 3, 13, 37, 103, 50159] : List ℕ).toFinset = ([2, 3, 13, 37, 103, 50159] : List ℕ).toFinset by decide] at hmem
    simp only [List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl
    · change (2 : ZMod 44730492067) ^ 22365246033 ≠ 1
      reduce_mod_char
      decide
    · change (2 : ZMod 44730492067) ^ 14910164022 ≠ 1
      reduce_mod_char
      decide
    · change (2 : ZMod 44730492067) ^ 3440807082 ≠ 1
      reduce_mod_char
      decide
    · change (2 : ZMod 44730492067) ^ 1208932218 ≠ 1
      reduce_mod_char
      decide
    · change (2 : ZMod 44730492067) ^ 434276622 ≠ 1
      reduce_mod_char
      decide
    · change (2 : ZMod 44730492067) ^ 891774 ≠ 1
      reduce_mod_char
      decide

private theorem prime_43 : Nat.Prime 43 := by norm_num

private theorem prime_1117 : Nat.Prime 1117 := by norm_num

private theorem prime_3261641 : Nat.Prime 3261641 := by
  apply lucas_primality 3261641 (6 : ZMod 3261641)
  · change (6 : ZMod 3261641) ^ 3261640 = 1
    reduce_mod_char
  · intro q hq hdiv
    have hmem : q ∈ (3261640 : ℕ).primeFactors := hq.mem_primeFactors (by exact hdiv) (by decide)
    have hs := support_of_list (n := 3261640) (s := [2, 2, 2, 5, 73, 1117]) (by decide) (by
      simp [prime_2, prime_5, prime_73, prime_1117])
    rw [hs] at hmem
    rw [show ([2, 2, 2, 5, 73, 1117] : List ℕ).toFinset = ([2, 5, 73, 1117] : List ℕ).toFinset by decide] at hmem
    simp only [List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl | rfl
    · change (6 : ZMod 3261641) ^ 1630820 ≠ 1
      reduce_mod_char
      decide
    · change (6 : ZMod 3261641) ^ 652328 ≠ 1
      reduce_mod_char
      decide
    · change (6 : ZMod 3261641) ^ 44680 ≠ 1
      reduce_mod_char
      decide
    · change (6 : ZMod 3261641) ^ 2920 ≠ 1
      reduce_mod_char
      decide

private theorem prime_293547691 : Nat.Prime 293547691 := by
  apply lucas_primality 293547691 (2 : ZMod 293547691)
  · change (2 : ZMod 293547691) ^ 293547690 = 1
    reduce_mod_char
  · intro q hq hdiv
    have hmem : q ∈ (293547690 : ℕ).primeFactors := hq.mem_primeFactors (by exact hdiv) (by decide)
    have hs := support_of_list (n := 293547690) (s := [2, 3, 3, 5, 3261641]) (by decide) (by
      simp [prime_2, prime_3, prime_5, prime_3261641])
    rw [hs] at hmem
    rw [show ([2, 3, 3, 5, 3261641] : List ℕ).toFinset = ([2, 3, 5, 3261641] : List ℕ).toFinset by decide] at hmem
    simp only [List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl | rfl
    · change (2 : ZMod 293547691) ^ 146773845 ≠ 1
      reduce_mod_char
      decide
    · change (2 : ZMod 293547691) ^ 97849230 ≠ 1
      reduce_mod_char
      decide
    · change (2 : ZMod 293547691) ^ 58709538 ≠ 1
      reduce_mod_char
      decide
    · change (2 : ZMod 293547691) ^ 90 ≠ 1
      reduce_mod_char
      decide

private theorem prime_887 : Nat.Prime 887 := by norm_num

private theorem prime_2281 : Nat.Prime 2281 := by norm_num

private theorem prime_862219 : Nat.Prime 862219 := by
  apply lucas_primality 862219 (15 : ZMod 862219)
  · change (15 : ZMod 862219) ^ 862218 = 1
    reduce_mod_char
  · intro q hq hdiv
    have hmem : q ∈ (862218 : ℕ).primeFactors := hq.mem_primeFactors (by exact hdiv) (by decide)
    have hs := support_of_list (n := 862218) (s := [2, 3, 3, 3, 7, 2281]) (by decide) (by
      simp [prime_2, prime_3, prime_7, prime_2281])
    rw [hs] at hmem
    rw [show ([2, 3, 3, 3, 7, 2281] : List ℕ).toFinset = ([2, 3, 7, 2281] : List ℕ).toFinset by decide] at hmem
    simp only [List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl | rfl
    · change (15 : ZMod 862219) ^ 431109 ≠ 1
      reduce_mod_char
      decide
    · change (15 : ZMod 862219) ^ 287406 ≠ 1
      reduce_mod_char
      decide
    · change (15 : ZMod 862219) ^ 123174 ≠ 1
      reduce_mod_char
      decide
    · change (15 : ZMod 862219) ^ 378 ≠ 1
      reduce_mod_char
      decide

private theorem prime_8622191 : Nat.Prime 8622191 := by
  apply lucas_primality 8622191 (7 : ZMod 8622191)
  · change (7 : ZMod 8622191) ^ 8622190 = 1
    reduce_mod_char
  · intro q hq hdiv
    have hmem : q ∈ (8622190 : ℕ).primeFactors := hq.mem_primeFactors (by exact hdiv) (by decide)
    have hs := support_of_list (n := 8622190) (s := [2, 5, 862219]) (by decide) (by
      simp [prime_2, prime_5, prime_862219])
    rw [hs] at hmem
    simp only [List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl
    · change (7 : ZMod 8622191) ^ 4311095 ≠ 1
      reduce_mod_char
      decide
    · change (7 : ZMod 8622191) ^ 1724438 ≠ 1
      reduce_mod_char
      decide
    · change (7 : ZMod 8622191) ^ 10 ≠ 1
      reduce_mod_char
      decide

private theorem prime_4359293547691 : Nat.Prime 4359293547691 := by
  apply lucas_primality 4359293547691 (2 : ZMod 4359293547691)
  · change (2 : ZMod 4359293547691) ^ 4359293547690 = 1
    reduce_mod_char
  · intro q hq hdiv
    have hmem : q ∈ (4359293547690 : ℕ).primeFactors := hq.mem_primeFactors (by exact hdiv) (by decide)
    have hs := support_of_list (n := 4359293547690) (s := [2, 3, 5, 19, 887, 8622191]) (by decide) (by
      simp [prime_2, prime_3, prime_5, prime_19, prime_887, prime_8622191])
    rw [hs] at hmem
    simp only [List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl
    · change (2 : ZMod 4359293547691) ^ 2179646773845 ≠ 1
      reduce_mod_char
      decide
    · change (2 : ZMod 4359293547691) ^ 1453097849230 ≠ 1
      reduce_mod_char
      decide
    · change (2 : ZMod 4359293547691) ^ 871858709538 ≠ 1
      reduce_mod_char
      decide
    · change (2 : ZMod 4359293547691) ^ 229436502510 ≠ 1
      reduce_mod_char
      decide
    · change (2 : ZMod 4359293547691) ^ 4914648870 ≠ 1
      reduce_mod_char
      decide
    · change (2 : ZMod 4359293547691) ^ 505590 ≠ 1
      reduce_mod_char
      decide

-- Each transition supplies the prime factors with multiplicities and their
-- sorted support, whose decimal concatenation gives the next term.

private theorem step_0 : f 0 = 0 := by decide +kernel

private theorem step_1 : f 1 = 0 := by decide +kernel

private theorem step_2 : f 2 = 2 := by
  apply next_of_list [2] [2] (by decide) (by decide)
  · simp [prime_2]
  · norm_num [concat, List.foldl, Nat.length_digits]

private theorem step_3 : f 3 = 3 := by
  apply next_of_list [3] [3] (by decide) (by decide)
  · simp [prime_3]
  · norm_num [concat, List.foldl, Nat.length_digits]

private theorem step_5 : f 5 = 5 := by
  apply next_of_list [5] [5] (by decide) (by decide)
  · simp [prime_5]
  · norm_num [concat, List.foldl, Nat.length_digits]

private theorem step_6 : f 6 = 23 := by
  apply next_of_list [2, 3] [2, 3] (by decide) (by decide)
  · simp [prime_2, prime_3]
  · norm_num [concat, List.foldl, Nat.length_digits]

private theorem step_7 : f 7 = 7 := by
  apply next_of_list [7] [7] (by decide) (by decide)
  · simp [prime_7]
  · norm_num [concat, List.foldl, Nat.length_digits]

private theorem step_10 : f 10 = 25 := by
  apply next_of_list [2, 5] [2, 5] (by decide) (by decide)
  · simp [prime_2, prime_5]
  · norm_num [concat, List.foldl, Nat.length_digits]

private theorem step_11 : f 11 = 11 := by
  apply next_of_list [11] [11] (by decide) (by decide)
  · simp [prime_11]
  · norm_num [concat, List.foldl, Nat.length_digits]

private theorem step_14 : f 14 = 27 := by
  apply next_of_list [2, 7] [2, 7] (by decide) (by decide)
  · simp [prime_2, prime_7]
  · norm_num [concat, List.foldl, Nat.length_digits]

private theorem step_15 : f 15 = 35 := by
  apply next_of_list [3, 5] [3, 5] (by decide) (by decide)
  · simp [prime_3, prime_5]
  · norm_num [concat, List.foldl, Nat.length_digits]

private theorem step_21 : f 21 = 37 := by
  apply next_of_list [3, 7] [3, 7] (by decide) (by decide)
  · simp [prime_3, prime_7]
  · norm_num [concat, List.foldl, Nat.length_digits]

private theorem step_22 : f 22 = 211 := by
  apply next_of_list [2, 11] [2, 11] (by decide) (by decide)
  · simp [prime_2, prime_11]
  · norm_num [concat, List.foldl, Nat.length_digits]

private theorem step_23 : f 23 = 23 := by
  apply next_of_list [23] [23] (by decide) (by decide)
  · simp [prime_23]
  · norm_num [concat, List.foldl, Nat.length_digits]

private theorem step_25 : f 25 = 5 := by
  apply next_of_list [5, 5] [5] (by decide) (by decide)
  · simp [prime_5]
  · norm_num [concat, List.foldl, Nat.length_digits]

private theorem step_27 : f 27 = 3 := by
  apply next_of_list [3, 3, 3] [3] (by decide) (by decide)
  · simp [prime_3]
  · norm_num [concat, List.foldl, Nat.length_digits]

private theorem step_30 : f 30 = 235 := by
  apply next_of_list [2, 3, 5] [2, 3, 5] (by decide) (by decide)
  · simp [prime_2, prime_3, prime_5]
  · norm_num [concat, List.foldl, Nat.length_digits]

private theorem step_33 : f 33 = 311 := by
  apply next_of_list [3, 11] [3, 11] (by decide) (by decide)
  · simp [prime_3, prime_11]
  · norm_num [concat, List.foldl, Nat.length_digits]

private theorem step_35 : f 35 = 57 := by
  apply next_of_list [5, 7] [5, 7] (by decide) (by decide)
  · simp [prime_5, prime_7]
  · norm_num [concat, List.foldl, Nat.length_digits]

private theorem step_37 : f 37 = 37 := by
  apply next_of_list [37] [37] (by decide) (by decide)
  · simp [prime_37]
  · norm_num [concat, List.foldl, Nat.length_digits]

private theorem step_42 : f 42 = 237 := by
  apply next_of_list [2, 3, 7] [2, 3, 7] (by decide) (by decide)
  · simp [prime_2, prime_3, prime_7]
  · norm_num [concat, List.foldl, Nat.length_digits]

private theorem step_55 : f 55 = 511 := by
  apply next_of_list [5, 11] [5, 11] (by decide) (by decide)
  · simp [prime_5, prime_11]
  · norm_num [concat, List.foldl, Nat.length_digits]

private theorem step_57 : f 57 = 319 := by
  apply next_of_list [3, 19] [3, 19] (by decide) (by decide)
  · simp [prime_3, prime_19]
  · norm_num [concat, List.foldl, Nat.length_digits]

private theorem step_66 : f 66 = 2311 := by
  apply next_of_list [2, 3, 11] [2, 3, 11] (by decide) (by decide)
  · simp [prime_2, prime_3, prime_11]
  · norm_num [concat, List.foldl, Nat.length_digits]

private theorem step_70 : f 70 = 257 := by
  apply next_of_list [2, 5, 7] [2, 5, 7] (by decide) (by decide)
  · simp [prime_2, prime_5, prime_7]
  · norm_num [concat, List.foldl, Nat.length_digits]

private theorem step_77 : f 77 = 711 := by
  apply next_of_list [7, 11] [7, 11] (by decide) (by decide)
  · simp [prime_7, prime_11]
  · norm_num [concat, List.foldl, Nat.length_digits]

private theorem step_105 : f 105 = 357 := by
  apply next_of_list [3, 5, 7] [3, 5, 7] (by decide) (by decide)
  · simp [prime_3, prime_5, prime_7]
  · norm_num [concat, List.foldl, Nat.length_digits]

private theorem step_110 : f 110 = 2511 := by
  apply next_of_list [2, 5, 11] [2, 5, 11] (by decide) (by decide)
  · simp [prime_2, prime_5, prime_11]
  · norm_num [concat, List.foldl, Nat.length_digits]

private theorem step_154 : f 154 = 2711 := by
  apply next_of_list [2, 7, 11] [2, 7, 11] (by decide) (by decide)
  · simp [prime_2, prime_7, prime_11]
  · norm_num [concat, List.foldl, Nat.length_digits]

private theorem step_165 : f 165 = 3511 := by
  apply next_of_list [3, 5, 11] [3, 5, 11] (by decide) (by decide)
  · simp [prime_3, prime_5, prime_11]
  · norm_num [concat, List.foldl, Nat.length_digits]

private theorem step_210 : f 210 = 2357 := by
  apply next_of_list [2, 3, 5, 7] [2, 3, 5, 7] (by decide) (by decide)
  · simp [prime_2, prime_3, prime_5, prime_7]
  · norm_num [concat, List.foldl, Nat.length_digits]

private theorem step_211 : f 211 = 211 := by
  apply next_of_list [211] [211] (by decide) (by decide)
  · simp [prime_211]
  · norm_num [concat, List.foldl, Nat.length_digits]

private theorem step_231 : f 231 = 3711 := by
  apply next_of_list [3, 7, 11] [3, 7, 11] (by decide) (by decide)
  · simp [prime_3, prime_7, prime_11]
  · norm_num [concat, List.foldl, Nat.length_digits]

private theorem step_235 : f 235 = 547 := by
  apply next_of_list [5, 47] [5, 47] (by decide) (by decide)
  · simp [prime_5, prime_47]
  · norm_num [concat, List.foldl, Nat.length_digits]

private theorem step_237 : f 237 = 379 := by
  apply next_of_list [3, 79] [3, 79] (by decide) (by decide)
  · simp [prime_3, prime_79]
  · norm_num [concat, List.foldl, Nat.length_digits]

private theorem step_257 : f 257 = 257 := by
  apply next_of_list [257] [257] (by decide) (by decide)
  · simp [prime_257]
  · norm_num [concat, List.foldl, Nat.length_digits]

private theorem step_311 : f 311 = 311 := by
  apply next_of_list [311] [311] (by decide) (by decide)
  · simp [prime_311]
  · norm_num [concat, List.foldl, Nat.length_digits]

private theorem step_317 : f 317 = 317 := by
  apply next_of_list [317] [317] (by decide) (by decide)
  · simp [prime_317]
  · norm_num [concat, List.foldl, Nat.length_digits]

private theorem step_319 : f 319 = 1129 := by
  apply next_of_list [11, 29] [11, 29] (by decide) (by decide)
  · simp [prime_11, prime_29]
  · norm_num [concat, List.foldl, Nat.length_digits]

private theorem step_331 : f 331 = 331 := by
  apply next_of_list [331] [331] (by decide) (by decide)
  · simp [prime_331]
  · norm_num [concat, List.foldl, Nat.length_digits]

private theorem step_357 : f 357 = 3717 := by
  apply next_of_list [3, 7, 17] [3, 7, 17] (by decide) (by decide)
  · simp [prime_3, prime_7, prime_17]
  · norm_num [concat, List.foldl, Nat.length_digits]

private theorem step_379 : f 379 = 379 := by
  apply next_of_list [379] [379] (by decide) (by decide)
  · simp [prime_379]
  · norm_num [concat, List.foldl, Nat.length_digits]

private theorem step_385 : f 385 = 5711 := by
  apply next_of_list [5, 7, 11] [5, 7, 11] (by decide) (by decide)
  · simp [prime_5, prime_7, prime_11]
  · norm_num [concat, List.foldl, Nat.length_digits]

private theorem step_462 : f 462 = 23711 := by
  apply next_of_list [2, 3, 7, 11] [2, 3, 7, 11] (by decide) (by decide)
  · simp [prime_2, prime_3, prime_7, prime_11]
  · norm_num [concat, List.foldl, Nat.length_digits]

private theorem step_511 : f 511 = 773 := by
  apply next_of_list [7, 73] [7, 73] (by decide) (by decide)
  · simp [prime_7, prime_73]
  · norm_num [concat, List.foldl, Nat.length_digits]

private theorem step_547 : f 547 = 547 := by
  apply next_of_list [547] [547] (by decide) (by decide)
  · simp [prime_547]
  · norm_num [concat, List.foldl, Nat.length_digits]

private theorem step_711 : f 711 = 379 := by
  apply next_of_list [3, 3, 79] [3, 79] (by decide) (by decide)
  · simp [prime_3, prime_79]
  · norm_num [concat, List.foldl, Nat.length_digits]

private theorem step_770 : f 770 = 25711 := by
  apply next_of_list [2, 5, 7, 11] [2, 5, 7, 11] (by decide) (by decide)
  · simp [prime_2, prime_5, prime_7, prime_11]
  · norm_num [concat, List.foldl, Nat.length_digits]

private theorem step_773 : f 773 = 773 := by
  apply next_of_list [773] [773] (by decide) (by decide)
  · simp [prime_773]
  · norm_num [concat, List.foldl, Nat.length_digits]

private theorem step_1129 : f 1129 = 1129 := by
  apply next_of_list [1129] [1129] (by decide) (by decide)
  · simp [prime_1129]
  · norm_num [concat, List.foldl, Nat.length_digits]

private theorem step_1155 : f 1155 = 35711 := by
  apply next_of_list [3, 5, 7, 11] [3, 5, 7, 11] (by decide) (by decide)
  · simp [prime_3, prime_5, prime_7, prime_11]
  · norm_num [concat, List.foldl, Nat.length_digits]

private theorem step_2310 : f 2310 = 235711 := by
  apply next_of_list [2, 3, 5, 7, 11] [2, 3, 5, 7, 11] (by decide) (by decide)
  · simp [prime_2, prime_3, prime_5, prime_7, prime_11]
  · norm_num [concat, List.foldl, Nat.length_digits]

private theorem step_2311 : f 2311 = 2311 := by
  apply next_of_list [2311] [2311] (by decide) (by decide)
  · simp [prime_2311]
  · norm_num [concat, List.foldl, Nat.length_digits]

private theorem step_2357 : f 2357 = 2357 := by
  apply next_of_list [2357] [2357] (by decide) (by decide)
  · simp [prime_2357]
  · norm_num [concat, List.foldl, Nat.length_digits]

private theorem step_2511 : f 2511 = 331 := by
  apply next_of_list [3, 3, 3, 3, 31] [3, 31] (by decide) (by decide)
  · simp [prime_3, prime_31]
  · norm_num [concat, List.foldl, Nat.length_digits]

private theorem step_2711 : f 2711 = 2711 := by
  apply next_of_list [2711] [2711] (by decide) (by decide)
  · simp [prime_2711]
  · norm_num [concat, List.foldl, Nat.length_digits]

private theorem step_3511 : f 3511 = 3511 := by
  apply next_of_list [3511] [3511] (by decide) (by decide)
  · simp [prime_3511]
  · norm_num [concat, List.foldl, Nat.length_digits]

private theorem step_3711 : f 3711 = 31237 := by
  apply next_of_list [3, 1237] [3, 1237] (by decide) (by decide)
  · simp [prime_3, prime_1237]
  · norm_num [concat, List.foldl, Nat.length_digits]

private theorem step_3717 : f 3717 = 3759 := by
  apply next_of_list [3, 3, 7, 59] [3, 7, 59] (by decide) (by decide)
  · simp [prime_3, prime_7, prime_59]
  · norm_num [concat, List.foldl, Nat.length_digits]

private theorem step_3759 : f 3759 = 37179 := by
  apply next_of_list [3, 7, 179] [3, 7, 179] (by decide) (by decide)
  · simp [prime_3, prime_7, prime_179]
  · norm_num [concat, List.foldl, Nat.length_digits]

private theorem step_5711 : f 5711 = 5711 := by
  apply next_of_list [5711] [5711] (by decide) (by decide)
  · simp [prime_5711]
  · norm_num [concat, List.foldl, Nat.length_digits]

private theorem step_23711 : f 23711 = 131181 := by
  apply next_of_list [131, 181] [131, 181] (by decide) (by decide)
  · simp [prime_131, prime_181]
  · norm_num [concat, List.foldl, Nat.length_digits]

private theorem step_25711 : f 25711 = 73673 := by
  apply next_of_list [7, 3673] [7, 3673] (by decide) (by decide)
  · simp [prime_7, prime_3673]
  · norm_num [concat, List.foldl, Nat.length_digits]

private theorem step_31237 : f 31237 = 31237 := by
  apply next_of_list [31237] [31237] (by decide) (by decide)
  · simp [prime_31237]
  · norm_num [concat, List.foldl, Nat.length_digits]

private theorem step_35711 : f 35711 = 134167 := by
  apply next_of_list [13, 41, 67] [13, 41, 67] (by decide) (by decide)
  · simp [prime_13, prime_41, prime_67]
  · norm_num [concat, List.foldl, Nat.length_digits]

private theorem step_37179 : f 37179 = 317 := by
  apply next_of_list [3, 3, 3, 3, 3, 3, 3, 17] [3, 17] (by decide) (by decide)
  · simp [prime_3, prime_17]
  · norm_num [concat, List.foldl, Nat.length_digits]

private theorem step_73673 : f 73673 = 73673 := by
  apply next_of_list [73673] [73673] (by decide) (by decide)
  · simp [prime_73673]
  · norm_num [concat, List.foldl, Nat.length_digits]

private theorem step_131181 : f 131181 = 373599 := by
  apply next_of_list [3, 73, 599] [3, 73, 599] (by decide) (by decide)
  · simp [prime_3, prime_73, prime_599]
  · norm_num [concat, List.foldl, Nat.length_digits]

private theorem step_134167 : f 134167 = 1112197 := by
  apply next_of_list [11, 12197] [11, 12197] (by decide) (by decide)
  · simp [prime_11, prime_12197]
  · norm_num [concat, List.foldl, Nat.length_digits]

private theorem step_235711 : f 235711 = 7151223 := by
  apply next_of_list [7, 151, 223] [7, 151, 223] (by decide) (by decide)
  · simp [prime_7, prime_151, prime_223]
  · norm_num [concat, List.foldl, Nat.length_digits]

private theorem step_373599 : f 373599 = 3101137 := by
  apply next_of_list [3, 3, 3, 101, 137] [3, 101, 137] (by decide) (by decide)
  · simp [prime_3, prime_101, prime_137]
  · norm_num [concat, List.foldl, Nat.length_digits]

private theorem step_1112197 : f 1112197 = 1112197 := by
  apply next_of_list [1112197] [1112197] (by decide) (by decide)
  · simp [prime_1112197]
  · norm_num [concat, List.foldl, Nat.length_digits]

private theorem step_3101137 : f 3101137 = 131491601 := by
  apply next_of_list [13, 149, 1601] [13, 149, 1601] (by decide) (by decide)
  · simp [prime_13, prime_149, prime_1601]
  · norm_num [concat, List.foldl, Nat.length_digits]

private theorem step_7151223 : f 7151223 = 34495309 := by
  apply next_of_list [3, 449, 5309] [3, 449, 5309] (by decide) (by decide)
  · simp [prime_3, prime_449, prime_5309]
  · norm_num [concat, List.foldl, Nat.length_digits]

private theorem step_34495309 : f 34495309 = 41841349 := by
  apply next_of_list [41, 841349] [41, 841349] (by decide) (by decide)
  · simp [prime_41, prime_841349]
  · norm_num [concat, List.foldl, Nat.length_digits]

private theorem step_41841349 : f 41841349 = 1116722777 := by
  apply next_of_list [11, 167, 22777] [11, 167, 22777] (by decide) (by decide)
  · simp [prime_11, prime_167, prime_22777]
  · norm_num [concat, List.foldl, Nat.length_digits]

private theorem step_131491601 : f 131491601 = 131491601 := by
  apply next_of_list [131491601] [131491601] (by decide) (by decide)
  · simp [prime_131491601]
  · norm_num [concat, List.foldl, Nat.length_digits]

private theorem step_1116722777 : f 1116722777 = 1958774883 := by
  apply next_of_list [19, 58774883] [19, 58774883] (by decide) (by decide)
  · simp [prime_19, prime_58774883]
  · norm_num [concat, List.foldl, Nat.length_digits]

private theorem step_1958774883 : f 1958774883 = 313113444469 := by
  apply next_of_list [3, 13, 113, 444469] [3, 13, 113, 444469] (by decide) (by decide)
  · simp [prime_3, prime_13, prime_113, prime_444469]
  · norm_num [concat, List.foldl, Nat.length_digits]

private theorem step_313113444469 : f 313113444469 = 744730492067 := by
  apply next_of_list [7, 44730492067] [7, 44730492067] (by decide) (by decide)
  · simp [prime_7, prime_44730492067]
  · norm_num [concat, List.foldl, Nat.length_digits]

private theorem step_744730492067 : f 744730492067 = 4359293547691 := by
  apply next_of_list [43, 59, 293547691] [43, 59, 293547691] (by decide) (by decide)
  · simp [prime_43, prime_59, prime_293547691]
  · norm_num [concat, List.foldl, Nat.length_digits]

private theorem step_4359293547691 : f 4359293547691 = 4359293547691 := by
  apply next_of_list [4359293547691] [4359293547691] (by decide) (by decide)
  · simp [prime_4359293547691]
  · norm_num [concat, List.foldl, Nat.length_digits]

-- Work backwards from each fixed point, sharing common suffixes.

private theorem done_0 : ReachesFixed 0 := fixed_start step_0
private theorem done_1 : ReachesFixed 1 := fixed_before step_1 done_0
private theorem done_2 : ReachesFixed 2 := fixed_start step_2
private theorem done_3 : ReachesFixed 3 := fixed_start step_3
private theorem done_5 : ReachesFixed 5 := fixed_start step_5
private theorem done_23 : ReachesFixed 23 := fixed_start step_23
private theorem done_6 : ReachesFixed 6 := fixed_before step_6 done_23
private theorem done_7 : ReachesFixed 7 := fixed_start step_7
private theorem done_25 : ReachesFixed 25 := fixed_before step_25 done_5
private theorem done_10 : ReachesFixed 10 := fixed_before step_10 done_25
private theorem done_11 : ReachesFixed 11 := fixed_start step_11
private theorem done_27 : ReachesFixed 27 := fixed_before step_27 done_3
private theorem done_14 : ReachesFixed 14 := fixed_before step_14 done_27
private theorem done_1129 : ReachesFixed 1129 := fixed_start step_1129
private theorem done_319 : ReachesFixed 319 := fixed_before step_319 done_1129
private theorem done_57 : ReachesFixed 57 := fixed_before step_57 done_319
private theorem done_35 : ReachesFixed 35 := fixed_before step_35 done_57
private theorem done_15 : ReachesFixed 15 := fixed_before step_15 done_35
private theorem done_37 : ReachesFixed 37 := fixed_start step_37
private theorem done_21 : ReachesFixed 21 := fixed_before step_21 done_37
private theorem done_211 : ReachesFixed 211 := fixed_start step_211
private theorem done_22 : ReachesFixed 22 := fixed_before step_22 done_211
private theorem done_547 : ReachesFixed 547 := fixed_start step_547
private theorem done_235 : ReachesFixed 235 := fixed_before step_235 done_547
private theorem done_30 : ReachesFixed 30 := fixed_before step_30 done_235
private theorem done_311 : ReachesFixed 311 := fixed_start step_311
private theorem done_33 : ReachesFixed 33 := fixed_before step_33 done_311
private theorem done_379 : ReachesFixed 379 := fixed_start step_379
private theorem done_237 : ReachesFixed 237 := fixed_before step_237 done_379
private theorem done_42 : ReachesFixed 42 := fixed_before step_42 done_237
private theorem done_773 : ReachesFixed 773 := fixed_start step_773
private theorem done_511 : ReachesFixed 511 := fixed_before step_511 done_773
private theorem done_55 : ReachesFixed 55 := fixed_before step_55 done_511
private theorem done_2311 : ReachesFixed 2311 := fixed_start step_2311
private theorem done_66 : ReachesFixed 66 := fixed_before step_66 done_2311
private theorem done_257 : ReachesFixed 257 := fixed_start step_257
private theorem done_70 : ReachesFixed 70 := fixed_before step_70 done_257
private theorem done_711 : ReachesFixed 711 := fixed_before step_711 done_379
private theorem done_77 : ReachesFixed 77 := fixed_before step_77 done_711
private theorem done_317 : ReachesFixed 317 := fixed_start step_317
private theorem done_37179 : ReachesFixed 37179 := fixed_before step_37179 done_317
private theorem done_3759 : ReachesFixed 3759 := fixed_before step_3759 done_37179
private theorem done_3717 : ReachesFixed 3717 := fixed_before step_3717 done_3759
private theorem done_357 : ReachesFixed 357 := fixed_before step_357 done_3717
private theorem done_105 : ReachesFixed 105 := fixed_before step_105 done_357
private theorem done_331 : ReachesFixed 331 := fixed_start step_331
private theorem done_2511 : ReachesFixed 2511 := fixed_before step_2511 done_331
private theorem done_110 : ReachesFixed 110 := fixed_before step_110 done_2511
private theorem done_2711 : ReachesFixed 2711 := fixed_start step_2711
private theorem done_154 : ReachesFixed 154 := fixed_before step_154 done_2711
private theorem done_3511 : ReachesFixed 3511 := fixed_start step_3511
private theorem done_165 : ReachesFixed 165 := fixed_before step_165 done_3511
private theorem done_2357 : ReachesFixed 2357 := fixed_start step_2357
private theorem done_210 : ReachesFixed 210 := fixed_before step_210 done_2357
private theorem done_31237 : ReachesFixed 31237 := fixed_start step_31237
private theorem done_3711 : ReachesFixed 3711 := fixed_before step_3711 done_31237
private theorem done_231 : ReachesFixed 231 := fixed_before step_231 done_3711
private theorem done_5711 : ReachesFixed 5711 := fixed_start step_5711
private theorem done_385 : ReachesFixed 385 := fixed_before step_385 done_5711
private theorem done_131491601 : ReachesFixed 131491601 := fixed_start step_131491601
private theorem done_3101137 : ReachesFixed 3101137 := fixed_before step_3101137 done_131491601
private theorem done_373599 : ReachesFixed 373599 := fixed_before step_373599 done_3101137
private theorem done_131181 : ReachesFixed 131181 := fixed_before step_131181 done_373599
private theorem done_23711 : ReachesFixed 23711 := fixed_before step_23711 done_131181
private theorem done_462 : ReachesFixed 462 := fixed_before step_462 done_23711
private theorem done_73673 : ReachesFixed 73673 := fixed_start step_73673
private theorem done_25711 : ReachesFixed 25711 := fixed_before step_25711 done_73673
private theorem done_770 : ReachesFixed 770 := fixed_before step_770 done_25711
private theorem done_1112197 : ReachesFixed 1112197 := fixed_start step_1112197
private theorem done_134167 : ReachesFixed 134167 := fixed_before step_134167 done_1112197
private theorem done_35711 : ReachesFixed 35711 := fixed_before step_35711 done_134167
private theorem done_1155 : ReachesFixed 1155 := fixed_before step_1155 done_35711
private theorem done_4359293547691 : ReachesFixed 4359293547691 := fixed_start step_4359293547691
private theorem done_744730492067 : ReachesFixed 744730492067 := fixed_before step_744730492067 done_4359293547691
private theorem done_313113444469 : ReachesFixed 313113444469 := fixed_before step_313113444469 done_744730492067
private theorem done_1958774883 : ReachesFixed 1958774883 := fixed_before step_1958774883 done_313113444469
private theorem done_1116722777 : ReachesFixed 1116722777 := fixed_before step_1116722777 done_1958774883
private theorem done_41841349 : ReachesFixed 41841349 := fixed_before step_41841349 done_1116722777
private theorem done_34495309 : ReachesFixed 34495309 := fixed_before step_34495309 done_41841349
private theorem done_7151223 : ReachesFixed 7151223 := fixed_before step_7151223 done_34495309
private theorem done_235711 : ReachesFixed 235711 := fixed_before step_235711 done_7151223
private theorem done_2310 : ReachesFixed 2310 := fixed_before step_2310 done_235711

/-- Every divisor of 2310 other than 330 reaches a fixed point. -/
theorem finite_bases (r : ℕ) (h : r ∣ 2310) (hne : r ≠ 330) :
    ∃ k : ℕ, f (f^[k] r) = f^[k] r := by
  have hmem := Nat.mem_divisors.mpr ⟨h, by decide⟩
  have hsup : (2310 : ℕ).divisors = ([1, 2, 3, 5, 6, 7, 10, 11, 14, 15, 21, 22, 30, 33, 35, 42, 55, 66, 70, 77, 105, 110, 154, 165, 210, 231, 330, 385, 462, 770, 1155, 2310] : List ℕ).toFinset := by decide +kernel
  rw [hsup, List.mem_toFinset] at hmem
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact done_1
  · exact done_2
  · exact done_3
  · exact done_5
  · exact done_6
  · exact done_7
  · exact done_10
  · exact done_11
  · exact done_14
  · exact done_15
  · exact done_21
  · exact done_22
  · exact done_30
  · exact done_33
  · exact done_35
  · exact done_42
  · exact done_55
  · exact done_66
  · exact done_70
  · exact done_77
  · exact done_105
  · exact done_110
  · exact done_154
  · exact done_165
  · exact done_210
  · exact done_231
  · exact (hne rfl).elim
  · exact done_385
  · exact done_462
  · exact done_770
  · exact done_1155
  · exact done_2310

end A84318Smooth

namespace A84318Smooth

open OMA.S_oeis_a084318 UniqueFactorizationMonoid

/-- Every positive 11-smooth input outside the support of 330 reaches a fixed point. -/
theorem smooth_orbit {n : ℕ} (hn : 0 < n)
    (hs : ∀ p : ℕ, p.Prime → p ∣ n → p ≤ 11) (he : radical n ≠ 330) :
    ∃ k : ℕ, f (f^[k] n) = f^[k] n :=
  OMA.R_oeis_a084318_R1_H2_R1.of_radical n
    (finite_bases _ ((OMA.R_oeis_a084318_R1_H2_R1.radical_dvd_2310_iff hn).2 hs) he)

end A84318Smooth

theorem OMA.solution : OMA.R_oeis_a084318_R1_H2_R1.H3 := A84318Smooth.finite_bases
