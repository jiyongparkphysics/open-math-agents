import Transport

namespace A269361Descent

open OMA.S_oeis_a269361

/-- For an odd `n`, multiply by 3 exactly when needed to reach the class 1 modulo 4. -/
def classOne (n : ℕ) : ℕ := if n % 4 = 1 then n else 3*n

private theorem residues {n : ℕ} (h : Odd n) : n%4 = 1 ∨ n%4 = 3 := by
  obtain ⟨k, hk⟩ := h
  omega

private theorem classOne_odd {n : ℕ} (h : Odd n) : Odd (classOne n) := by
  unfold classOne
  split
  · exact h
  · exact (show Odd 3 by decide).mul h

private theorem reverse_positive {a b : ℕ} (ha : 0 < a) (h : Path a b) :
    0 < b ∧ Path b a := by
  induction h with
  | refl => exact ⟨ha, .refl⟩
  | tail _ edge ih =>
    refine ⟨edge.1, (Relation.ReflTransGen.single ?_).trans ih.2⟩
    exact ⟨ih.1, by simpa only [Nat.mul_comm] using edge.2⟩

private theorem nine_connected : Path 1 9 :=
  Relation.ReflTransGen.single ⟨by decide, FibGraph.fibOfMask (by decide)⟩

theorem classOne_product {a b : ℕ} (ha : Odd a) (hb : Odd b)
    (pa : Path 1 (classOne a)) (pb : Path 1 (classOne b)) : Path 1 (classOne (a*b)) := by
  have prodPath := pa.trans (scale_root_path (classOne_odd ha) pb)
  rcases residues ha with ha1 | ha3 <;> rcases residues hb with hb1 | hb3
  · simpa [classOne, Nat.mul_mod a b, ha1, hb1] using prodPath
  · simpa [classOne, Nat.mul_mod a b, ha1, hb3, Nat.mul_left_comm] using prodPath
  · simpa [classOne, Nat.mul_mod a b, ha3, hb1, Nat.mul_assoc] using prodPath
  · have pn : Path 1 ((a*b)*9) := by
      convert prodPath using 1
      simp [classOne, ha3, hb3]
      ring
    have back := reverse_positive (Nat.mul_pos ha.pos hb.pos) (scale_root_path (ha.mul hb) nine_connected)
    simpa [classOne, Nat.mul_mod a b, ha3, hb3] using pn.trans back.2

private theorem all_odd_of_primes
    (hp1 : ∀ p : ℕ, p.Prime → p%4 = 1 → Path 1 p)
    (hp3 : ∀ p : ℕ, p.Prime → p%4 = 3 → Path 1 (3*p)) :
    ∀ n : ℕ, Odd n → Path 1 (classOne n) := by
  refine Nat.recOnMul (motive := fun n => Odd n → Path 1 (classOne n)) ?_ ?_ ?_ ?_
  · simp
  · intro _; exact .refl
  · intro p hp ho
    rcases residues ho with h | h
    · simpa [classOne, h] using hp1 p hp h
    · simpa [classOne, h] using hp3 p hp h
  · intro a b pa pb hab
    obtain ⟨ha, hb⟩ := Nat.odd_mul.mp hab
    exact classOne_product ha hb (pa ha) (pb hb)

/-- Connectivity in the 1 modulo 4 class is equivalent to connectivity at primes
in that class and at three times each prime in the 3 modulo 4 class. -/
theorem h1_iff_prime_connectivity : OMA.R_oeis_a269361_R1.H1 ↔
    (∀ p : ℕ, p.Prime → p%4 = 1 → Path 1 p) ∧
    (∀ p : ℕ, p.Prime → p%4 = 3 → Path 1 (3*p)) := by
  constructor
  · intro h1
    have conn (n : ℕ) (hn : n%4 = 1) : Path 1 n := by
      have ho : Odd n := ⟨n/2, by omega⟩
      have oh : oddPart n = n := by simpa using FibGraph.oddPartSplit 0 ho
      exact OMA.R_oeis_a269361_R1.connectedThrough n (fun y _ => h1 y)
        n le_rfl ho.pos (by rwa [oh])
    refine ⟨fun p _ h => conn p h, fun p _ h => conn (3*p) ?_⟩
    rw [Nat.mul_mod, h]
  · rintro ⟨hp1, hp3⟩ y hy hclass _
    have ho : Odd y := ⟨y/2, by omega⟩
    have result := all_odd_of_primes hp1 hp3 y ho
    refine ⟨1, by decide, by omega, by simp [oddPart], ?_⟩
    simpa only [classOne, if_pos hclass] using result

end A269361Descent
