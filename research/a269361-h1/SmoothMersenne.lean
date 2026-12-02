import SmoothDescent

namespace A269361Descent
open OMA.S_oeis_a269361 A269361

/-- The product is a concatenation of three base-four repunits, with separating zeros. -/
private theorem blocks (a l m : ℕ)
    (hm : 9*m = (2^(2*a+1)-1) * 2^(2*(a+l)+1) + 1) :
    IsFibbinary (3*(2^(2*(a+l)+1)-1)*m) := by
  let T : ℕ := 2^(2*a+1)
  let X : ℕ := 2^(2*l)
  let B : ℕ := 2^(2*(a+l)+1)
  let A := repunit 2 a
  let M := repunit 2 l
  let L := repunit 2 (a+l+1)
  have four (s : ℕ) : 3 * repunit 2 s + 1 = 2^(2*s) := by
    simpa only [pow_mul, show (2:ℕ)^2-1 = 3 by decide] using repunit_geom 2 s
  have bt : B = T*X := by
    dsimp [B,T,X]; rw [← pow_add]; congr 1; omega
  have ta : T = 6*A+2 := by
    dsimp [T,A]; rw [pow_succ, ← four]; omega
  have xm : X = 3*M+1 := (four l).symm
  have ll : 3*L+1 = 2*B := by
    dsimp [L,B]; rw [four, ← pow_succ']; congr 1
  have tpred : T-1 = 6*A+1 := by omega
  have bpred : B-1 = (6*A+2)*(3*M)+6*A+1 := by rw [bt,ta,xm,mul_add]; omega
  change 9*m = (T-1)*B+1 at hm
  have product : 3*(B-1)*m = T*B*((2*X)*A+M)+L := by
    apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 3)
    calc
      3*(3*(B-1)*m) = (B-1)*(9*m) := by ring
      _ = (B-1)*((T-1)*B+1) := by rw [hm]
      _ = 3*(T*B*((2*X)*A+M)+L) := by
        rw [bpred,tpred,bt,ta,xm]
        rw [bt,ta,xm] at ll
        nlinarith only [ll]
  have inner := separated (repunit_fib 2 l (by decide)) (repunit_fib 2 a (by decide))
    (s := 2*l) (by change M < X; omega)
  have inner' : IsFibbinary ((2*X)*A+M) := by simpa only [pow_succ', X,A,M] using inner
  have lowBound : L < B := by omega
  let s := 2*(a+l)+1+2*a
  have lowSize : L < 2^s := lowBound.trans_le (Nat.pow_le_pow_right (by decide) (by dsimp [s]; omega))
  have glue := separated (repunit_fib 2 (a+l+1) (by decide)) inner' lowSize
  have shift : (2:ℕ)^(s+1) = T*B := by
    dsimp [s,T,B]; rw [← pow_add]; congr 1; omega
  change IsFibbinary (3*(B-1)*m)
  rw [product, ← shift]
  exact glue

private theorem mersenne_blocks (a j m : ℕ)
    (hm : 9*m = (2^(2*a+1)-1)*2^(2*a+3+6*j)+1) :
    IsFibbinary (3*(2^(2*a+3+6*j)-1)*m) := by
  simpa only [show 2*(a+(3*j+1))+1 = 2*a+3+6*j by omega] using
    blocks a (3*j+1) m (by simpa only [show 2*(a+(3*j+1))+1 = 2*a+3+6*j by omega] using hm)

/-- For the three odd exponent classes we construct one neighbor of the
normalized Mersenne number. Its prime factors are strictly smaller even in
the class where the vertex has no smaller neighbor. -/
theorem mersenne_odd_exponent_witness (k : ℕ) (hk : Odd k) (large : 3 ≤ k) :
    ∃ m : ℕ, Odd m ∧ (∀ q : ℕ, q.Prime → q ∣ m → q < 2^k-1) ∧
      IsFibbinary (3*(2^k-1)*m) := by
  have geo (j : ℕ) : 2^(6*j) = 63*repunit 6 j+1 := by
    simpa only [pow_mul, show (2:ℕ)^6-1 = 63 by decide] using (repunit_geom 6 j).symm
  obtain ⟨d, hd⟩ := hk
  rcases (show (∃ j, k=3+6*j) ∨ (∃ j, k=5+6*j) ∨ (∃ j, k=7+6*j) by
    rcases (show (k-3)/2%3=0 ∨ (k-3)/2%3=1 ∨ (k-3)/2%3=2 by omega) with h|h|h
    · left; exact ⟨(k-3)/6, by omega⟩
    · right; left; exact ⟨(k-3)/6, by omega⟩
    · right; right; exact ⟨(k-3)/6, by omega⟩) with ⟨j, rfl⟩|⟨j, rfl⟩|⟨j, rfl⟩
  · let u := repunit 6 j
    have b : (2:ℕ)^(3+6*j) = 8*(63*u+1) := by rw [pow_add, geo]; rfl
    refine ⟨56*u+1, ⟨28*u, by omega⟩, ?_, ?_⟩
    · intro q _ hq
      have := Nat.le_of_dvd (show 0 < 56*u+1 by omega) hq
      rw [b]; omega
    · apply mersenne_blocks 0 j
      change 9*(56*u+1) = 1*2^(3+6*j)+1
      rw [b]; omega
  · let u := repunit 6 j
    have b : (2:ℕ)^(5+6*j) = 32*(63*u+1) := by rw [pow_add, geo]; rfl
    refine ⟨1568*u+25, ⟨784*u+12, by omega⟩, ?_, ?_⟩
    · intro q _ hq
      have := Nat.le_of_dvd (show 0 < 1568*u+25 by omega) hq
      rw [b]; omega
    · apply mersenne_blocks 1 j
      change 9*(1568*u+25) = 7*2^(5+6*j)+1
      rw [b]; omega
  · let u := repunit 6 j
    have b : (2:ℕ)^(7+6*j) = 128*(63*u+1) := by rw [pow_add, geo]; rfl
    refine ⟨7*(3968*u+63), ⟨13888*u+220, by omega⟩, ?_, ?_⟩
    · intro q hq hdiv
      rcases hq.dvd_mul.mp hdiv with h | h
      · have := Nat.le_of_dvd (by decide : 0 < 7) h
        rw [b]; omega
      · have := Nat.le_of_dvd (show 0 < 3968*u+63 by omega) h
        rw [b]; omega
    · apply mersenne_blocks 2 j
      change 9*(7*(3968*u+63)) = 31*2^(7+6*j)+1
      rw [b]; omega

/-- Every Mersenne prime satisfies the smooth-neighbor condition. -/
theorem mersenne_prime_smooth {k : ℕ} (hp : (2^k-1).Prime) : SmoothNeighbor (2^k-1) := by
  by_cases three : 2^k-1 = 3
  · rw [three]
    refine ⟨1, by decide, ?_, FibGraph.fibOfMask (by decide)⟩
    intro q hq h
    exact False.elim (hq.not_dvd_one h)
  have hk : 3 ≤ k := by
    by_contra! h
    interval_cases k <;> norm_num at *
  have ko : Odd k := by
    by_contra h
    obtain ⟨i, hi⟩ : ∃ i, k=2*i := ⟨k/2, by rw [Nat.odd_iff] at h; omega⟩
    have g := repunit_geom 2 i
    have d : 3 ∣ 2^k-1 := by
      refine ⟨repunit 2 i, ?_⟩
      rw [hi, pow_mul]
      change 3*repunit 2 i+1 = (4:ℕ)^i at g
      change (4:ℕ)^i-1 = 3*repunit 2 i
      omega
    exact three ((Nat.prime_dvd_prime_iff_eq (by decide) hp).mp d).symm
  obtain ⟨i, hi⟩ := Nat.exists_eq_add_of_le (show 2 ≤ k by omega)
  have pow : (2:ℕ)^k = 4*2^i := by rw [hi, pow_add]; rfl
  have pos := Nat.two_pow_pos i
  have residue : (2^k-1)%4 = 3 := by omega
  simpa only [SmoothNeighbor, classOne, if_neg (show (2^k-1)%4 ≠ 1 by omega)] using
    mersenne_odd_exponent_witness k ko hk

end A269361Descent
