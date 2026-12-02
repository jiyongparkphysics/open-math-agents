import OMAReductions.R_oeis_a269361_R1

/-!
Consider the candidate multiplier z at y = 3(B−1), where B = 2^(7+6k).
Writing 3z = BA+s+1 gives the three binary blocks A, s−A, and B−1−s in
the product yz, with the last two blocks padded to the width of B−1.
The bound z < y gives A ≤ 8, and the lowest five bits of s prevent a
borrow above bit 4 when forming s−A. From then on, s and its complement
both avoid adjacent ones, so their bits alternate. Groups of six
alternating bits are divisible by three. The two surviving low residues
force adjacent ones across the boundary between the last two blocks.
-/

namespace A269361.LocalMinima
open OMA.S_oeis_a269361

private theorem fib_mod {x : ℕ} (h : IsFibbinary x) (k : ℕ) :
    IsFibbinary (x % 2^k) := by
  intro i hh
  simp only [Nat.testBit_mod_two_pow, Bool.and_eq_true] at hh
  exact h i ⟨hh.1.2, hh.2.2⟩

private theorem split_blocks (k a b : ℕ) (hb : b < 2^k)
    (h : IsFibbinary (2^k*a+b)) : IsFibbinary a ∧ IsFibbinary b := by
  constructor
  · intro i hh
    apply h (k+i)
    simpa [Nat.testBit_two_pow_mul_add _ hb, show ¬k+i < k by omega,
      show ¬k+i+1 < k by omega, show k+i+1-k=i+1 by omega] using hh
  · simpa [Nat.add_mod, Nat.mod_eq_of_lt hb] using fib_mod h k

private def Alt (x start width : ℕ) : Prop :=
  ∀ i, start ≤ i → i+1 < width → x.testBit (i+1) = !x.testBit i

private theorem six (x s w : ℕ) (h : Alt x s w) {i : ℕ} (lo : s ≤ i)
    (hi : i+6 < w) : x.testBit (i+6) = x.testBit i := by
  repeat first | rw [h _ (by omega) (by omega)]
  simp

private theorem top_bit (x k : ℕ) (h : Alt x 5 (7+6*k)) :
    x.testBit (6+6*k) = x.testBit 6 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [show 6+6*(k+1)=(6+6*k)+6 by omega]
    exact (six x 5 _ h (by omega) (by omega)).trans (ih (fun i hl hh => h i hl (by omega)))

private theorem alt_mod (x k : ℕ) (h : Alt x 0 (6*k)) (hx : x < 2^(6*k)) :
    x % 3 = 0 := by
  induction k generalizing x with
  | zero => simp at hx; omega
  | succ k ih =>
    have low : x % 64 % 3 = 0 := by
      have fin : ∀ r : Fin 64,
          (∀ i : Fin 5, r.val.testBit (i.val+1) = !r.val.testBit i.val) →
          r.val % 3 = 0 := by decide +kernel
      apply fin ⟨x%64, by omega⟩
      intro i
      change (x % 2^6).testBit (i.val+1) = ! (x % 2^6).testBit i.val
      rw [Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow]
      simp only [show decide (i.val+1 < 6)=true by simp [show i.val+1 < 6 by omega],
        show decide (i.val < 6)=true by simp [show i.val < 6 by omega], Bool.true_and]
      exact h i.val (by omega) (by omega)
    have high : x / 64 % 3 = 0 := by
      apply ih
      · intro i _ hi
        change (x/2^6).testBit (i+1) = !(x/2^6).testBit i
        rw [Nat.testBit_div_two_pow, Nat.testBit_div_two_pow]
        simpa only [show i+1+6=(i+6)+1 by omega] using h (i+6) (by omega) (by omega)
      · rw [show 6*(k+1)=6*k+6 by omega, pow_add] at hx
        omega
    have := Nat.mod_add_div x 64
    omega

private abbrev LowOK (x : ℕ) := ∀ i : Fin 7,
  ¬(x.testBit i.val = true ∧ x.testBit (i.val+1) = true)

private theorem lowOK {x : ℕ} (h : IsFibbinary x) : LowOK x := fun i => h i.val

private theorem no_borrow (s a : ℕ) (ha : a ≤ s%32) : (s-a)/32 = s/32 := by
  omega

private theorem core (k z : ℕ) (hz : z < 3*(2^(7+6*k)-1)) (odd : z%2=1)
    (h : IsFibbinary (3*(2^(7+6*k)-1)*z)) : False := by
  let m := 7+6*k
  let B := 2^m
  let A := (3*z-1)/B
  let s := (3*z-1)%B
  have Bpos : 0 < B := Nat.two_pow_pos _
  have hsz : s < B := Nat.mod_lt _ Bpos
  have rep : 3*z=B*A+s+1 := by
    have := Nat.mod_add_div (3*z-1) B
    dsimp [A,s]; omega
  have hA : A < 9 := by
    by_contra! high
    have hh := Nat.mul_le_mul_left B high
    change z < 3*(B-1) at hz
    omega
  have Bcut : B=128*2^(6*k) := by simp [B,m,pow_add]
  have Beven : B%2=0 := by rw [Bcut]; omega
  have sEven : s%2=0 := by
    have heven : B*A%2=0 := by rw [Nat.mul_mod, Beven]; simp
    omega
  let v := B-(s+1)
  let head := A*(B-1)+s
  have hv : v < B := by dsimp [v]; omega
  have product : 3*(B-1)*z=B*head+v := by
    have p : B-1+1=B := by omega
    have q : v+(s+1)=B := by dsimp [v]; omega
    dsimp [head]; nlinarith
  change IsFibbinary (3*(B-1)*z) at h
  rw [product] at h
  obtain ⟨hhead,hvFib⟩ := split_blocks m head v hv h
  have vlow : v%32=31-s%32 := by
    have vb : v+s+1=B := by dsimp [v]; omega
    rw [Bcut] at vb
    omega
  have slow : 10 ≤ s % 32 := by
    have finite : ∀ r : Fin 32, LowOK (31-r.val) → 10 ≤ r.val := by decide +kernel
    apply finite ⟨s%32, by omega⟩
    rw [← vlow]
    exact lowOK (fib_mod hvFib 5)
  let u := s-A
  have hu : u < B := lt_of_le_of_lt (Nat.sub_le s A) hsz
  have headrep : head=B*A+u := by
    have p : B-1+1=B := by omega
    have q : u+A=s := by dsimp [u]; omega
    dsimp [head]; nlinarith
  rw [headrep] at hhead
  obtain ⟨hAFib,huFib⟩ := split_blocks m A u hu hhead
  have div32 : u/32=s/32 := no_borrow s A (by omega)
  have same (i : ℕ) (hi : 5 ≤ i) : u.testBit i=s.testBit i := by
    obtain ⟨d,rfl⟩ : ∃ d, i=d+5 := ⟨i-5,by omega⟩
    rw [← Nat.testBit_div_two_pow, ← Nat.testBit_div_two_pow]
    change (u/32).testBit d=(s/32).testBit d
    rw [div32]
  have complement (i : ℕ) (hi : i < m) : v.testBit i = !s.testBit i := by
    simpa [v,B,hi] using Nat.testBit_two_pow_sub_succ (n:=m) (x:=s) hsz i
  have alternating : Alt s 5 m := by
    intro i lo hi
    have hu' := huFib i
    have hv' := hvFib i
    rw [same i lo, same (i+1) (by omega)] at hu'
    rw [complement i (by omega), complement (i+1) hi] at hv'
    cases b : s.testBit i <;> cases c : s.testBit (i+1) <;>
      simp [b,c] at hu' hv' ⊢
  have highMod : s/128%3=0 := by
    apply alt_mod (s/128) k
    · intro i _ hi
      change (s/2^7).testBit (i+1) = !(s/2^7).testBit i
      rw [Nat.testBit_div_two_pow, Nat.testBit_div_two_pow]
      simpa only [show i+1+7=(i+7)+1 by omega] using
        alternating (i+7) (by omega) (by dsimp [m]; omega)
    · rw [Bcut] at hsz; omega
  have Bmod : B%3=128%3 := by
    rw [Bcut, show 2^(6*k)=(2^6)^k by rw [pow_mul], Nat.mul_mod, Nat.pow_mod]
    norm_num
  have amod : (B*A)%3=(128*A)%3 := by rw [Nat.mul_mod, Bmod, ← Nat.mul_mod]
  have residue : (128*A+s%128+1)%3=0 := by
    have := Nat.mod_add_div s 128
    omega
  have ulo : u%128=s%128-A := by dsimp [u]; omega
  have vlo : v%128=127-s%128 := by
    have vb : v+s+1=B := by dsimp [v]; omega
    rw [Bcut] at vb
    omega
  have finite : ∀ (a : Fin 9) (r : Fin 128),
      r.val%2=0 → (128*a.val+r.val+1)%3=0 → LowOK a.val →
      LowOK (r.val-a.val) → LowOK (127-r.val) →
      r.val.testBit 6=false ∧ (r.val-a.val).testBit 0=true := by decide +kernel
  have checks := finite ⟨A,hA⟩ ⟨s%128,Nat.mod_lt _ (by decide)⟩
    (by change s%128%2=0; omega) residue (lowOK hAFib)
    (by rw [← ulo]; exact lowOK (fib_mod huFib 7))
    (by rw [← vlo]; exact lowOK (fib_mod hvFib 7))
  have top : s.testBit 6=false := by
    have hx := checks.1
    change (s%2^7).testBit 6=false at hx
    simpa only [Nat.testBit_mod_two_pow, show decide (6 < 7)=true by decide, Bool.true_and] using hx
  have bottom : u.testBit 0=true := by
    have hx := checks.2
    change (s%128-A).testBit 0=true at hx
    rw [← ulo] at hx
    change (u%2^7).testBit 0=true at hx
    simpa only [Nat.testBit_mod_two_pow, show decide (0 < 7)=true by decide, Bool.true_and] using hx
  have vtop : v.testBit (6+6*k)=true := by
    rw [complement _ (by dsimp [m]; omega),top_bit s k alternating,top]
    rfl
  apply h (6+6*k)
  constructor
  · exact (Nat.testBit_two_pow_mul_add head hv _).trans (by simp [m,vtop])
  · rw [Nat.testBit_two_pow_mul_add head hv, if_neg (by dsimp [m]; omega)]
    rw [show 6+6*k+1-m=0 by dsimp [m]; omega,headrep]
    exact (Nat.testBit_two_pow_mul_add A hu 0).trans (by simp [m,bottom])

/-- For every k, the odd vertex 3(2^(7+6k)−1) has no smaller positive neighbor. -/
theorem mersenne_local_minimum (k z : ℕ) (hz : 0 < z) (small : z < 3*(2^(7+6*k)-1)) :
    ¬ IsFibbinary (3*(2^(7+6*k)-1)*z) := by
  induction z using Nat.strong_induction_on with
  | h z ih =>
    intro hf
    by_cases odd : z%2=1
    · exact core k z small odd hf
    have he : z=2*(z/2) := by omega
    have hh : IsFibbinary (2*(3*(2^(7+6*k)-1)*(z/2))) := by
      convert hf using 1
      nth_rw 2 [he]
      ring
    exact ih (z/2) (by omega) (by omega) (by omega) ((FibGraph.fibDouble _).mp hh)

#print axioms mersenne_local_minimum

end A269361.LocalMinima
