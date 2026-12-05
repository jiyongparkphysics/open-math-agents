import OMAReductions.R_oeis_a362728_R2

/-!
# Vanishing of the first harmonic moment of OEIS A362728

The final theorem uses the A108628 defined in the registered problem.
It proves the finite-field statement for all primes at least seven.
-/

section

open Finset OMA.S_oeis_a362728

namespace A362728.Harmonic

/-- The unit-denominator part of the quadratic harmonic kernel. Division by zero
in the residue field makes the multiples of the characteristic contribute zero. -/
def depleted (p : ℕ) [Fact p.Prime] (c : ℕ → ZMod p) (m : ℕ) : ZMod p :=
  ∑ k ∈ range (p*m), c k * c (p*m-k) / (k : ZMod p)^2

def raw (p : ℕ) (k : ℕ) : ZMod p := A108628 (k-1)

end A362728.Harmonic

end

section

open Finset OMA.S_oeis_a362728

namespace A362728

/-- The Apéry numbers for ζ(2). -/
def aperyZetaTwo (n : ℕ) : ℕ :=
  ∑ j ∈ range (n + 1), n.choose j ^ 2 * (n + j).choose j

private def mixed (m j : ℕ) : ℕ :=
  m.choose j * (m + 1).choose j * (m + j + 1).choose j

private def ordinary (n j : ℕ) : ℕ :=
  n.choose j ^ 2 * (n + j).choose j

private def boundary (m j : ℕ) : ℕ :=
  m.choose j ^ 2 * (m + j + 1).choose j

private theorem bridge_step (m k : ℕ) :
    5 * mixed m (k + 1) + ordinary m (k + 1) + 4 * boundary m k =
      2 * ordinary (m + 1) (k + 1) + 4 * boundary m (k + 1) := by
  let X := m.choose k
  let Y := (m + k + 1).choose k
  let A := m.choose (k + 1)
  let B := (m + 1).choose (k + 1)
  let C := (m + k + 2).choose (k + 1)
  let E := (m + k + 1).choose (k + 1)
  have ha : A * (k + 1) = X * (m - k) := Nat.choose_succ_right_eq m k
  have hb : B * (k + 1) = (m + 1) * X := by
    exact (Nat.add_one_mul_choose_eq m k).symm
  have hc : C * (k + 1) = (m + k + 2) * Y := by
    exact (Nat.add_one_mul_choose_eq (m + k + 1) k).symm
  have he : E * (k + 1) = Y * (m + 1) := by
    simpa [E, Y, show m + k + 1 - k = m + 1 by omega]
      using Nat.choose_succ_right_eq (m + k + 1) k
  change 5 * (A * B * C) + A ^ 2 * E + 4 * (X ^ 2 * Y) =
    2 * (B ^ 2 * ((m + 1 + (k + 1)).choose (k + 1))) + 4 * (A ^ 2 * C)
  rw [show m + 1 + (k + 1) = m + k + 2 by omega]
  change _ = 2 * (B ^ 2 * C) + 4 * (A ^ 2 * C)
  apply Nat.eq_of_mul_eq_mul_right (show 0 < (k + 1) ^ 3 by positivity)
  calc
    _ = 5 * (A * (k + 1)) * (B * (k + 1)) * (C * (k + 1)) +
        (A * (k + 1)) ^ 2 * (E * (k + 1)) + 4 * X ^ 2 * Y * (k + 1) ^ 3 := by ring
    _ = 2 * (B * (k + 1)) ^ 2 * (C * (k + 1)) +
        4 * (A * (k + 1)) ^ 2 * (C * (k + 1)) := by
      rw [ha, hb, hc, he]
      by_cases h : k ≤ m
      · obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le h
        simp only [Nat.add_sub_cancel_left]
        ring
      · have hx : X = 0 := Nat.choose_eq_zero_of_lt (by omega)
        simp [hx]
    _ = _ := by ring

private theorem bridge_sum (m N : ℕ) :
    5 * (∑ j ∈ range (N + 1), mixed m j) +
        (∑ j ∈ range (N + 1), ordinary m j) =
      2 * (∑ j ∈ range (N + 1), ordinary (m + 1) j) + 4 * boundary m N := by
  induction N with
  | zero => simp [mixed, ordinary, boundary]
  | succ N ih =>
    simp only [sum_range_succ _ (N + 1), Nat.mul_add]
    have hs := bridge_step m N
    omega

/-- Peter Bala's expression of the crystal-ball row by adjacent Apéry numbers, listed in A108628. -/
theorem five_mul_a108628 (m : ℕ) :
    5 * A108628 m + aperyZetaTwo m = 2 * aperyZetaTwo (m + 1) := by
  have h := bridge_sum m (m + 1)
  have hm : mixed m (m + 1) = 0 := by simp [mixed]
  have ho : ordinary m (m + 1) = 0 := by simp [ordinary]
  have hq : boundary m (m + 1) = 0 := by simp [boundary]
  rw [hq, mul_zero, add_zero] at h
  rw [sum_range_succ (mixed m) (m + 1), sum_range_succ (ordinary m) (m + 1), hm, ho,
    add_zero, add_zero] at h
  exact h

end A362728

end

section

open Finset Polynomial
namespace A362728.Reflection

private abbrev P2 (R : Type*) [CommRing R] := Polynomial (Polynomial R)

private noncomputable def diag₂ {R : Type*} [CommRing R] (n : ℕ) (F : P2 R) : R :=
  (F.coeff n).coeff n

private lemma diag_sep {R : Type*} [CommRing R] (n h m i j : ℕ) (c : R)
    (hi : i ≤ n) (hj : j ≤ n) :
    diag₂ n (C (C c * ((1+X)^h * X^i)) * ((1+X)^m * X^j)) =
      c * (h.choose (n-i) : R) * (m.choose (n-j) : R) := by
  simp only [diag₂, coeff_C_mul, coeff_mul_X_pow', if_pos hi, if_pos hj, coeff_one_add_X_pow,
    Polynomial.coeff_mul_natCast]

/-- The signed and unsigned binomial sums are two expansions of the same
diagonal coefficient of a bivariate polynomial. -/
theorem signed_sum (R : Type*) [CommRing R] (n : ℕ) :
    (∑ k ∈ range (n+1),
      (-1 : R)^k * (n.choose k : R) * ((n+k).choose k : R)^2) =
        (-1 : R)^n * (aperyZetaTwo n : R) := by
  let x : P2 R := C X
  let y : P2 R := X
  let W := (1+x)*(1+y)
  let H := W^n * ((1+x)+y)^n
  have alt : W^n * ((-W)+(x*y))^n = (-1)^n * H := by
    have e : (-W)+(x*y) = (-1)*((1+x)+y) := by dsimp [W]; ring
    rw [e, mul_pow (-1)]; dsimp only [H]; ring
  have dist (A B F : P2 R) : diag₂ n (F*(A+B)^n) =
      ∑ k ∈ range (n+1), diag₂ n (F*(A^k*B^(n-k)*(n.choose k : P2 R))) := by
    simp only [add_pow, mul_sum, diag₂, finsetSum_coeff]
  have left : diag₂ n (W^n*((-W)+(x*y))^n) =
      ∑ k ∈ range (n+1), (-1:R)^k*(n.choose k:R)*((n+k).choose k:R)^2 := by
    rw [dist]; apply sum_congr rfl; intro k hk
    have hkn : k ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hk)
    have hh := diag_sep (R:=R) n (n+k) (n+k) (n-k) (n-k)
      ((-1:R)^k*(n.choose k:R)) (by omega) (by omega)
    rw [show n-(n-k)=k by omega] at hh
    convert hh using 1
    · congr 1
      rw [show -W = (-1)*W by ring]
      dsimp [W,x,y]
      simp only [map_mul, map_add, map_pow, map_one, map_neg, map_natCast, pow_add, mul_pow]
      ring
    · ring
  have right : diag₂ n H = (aperyZetaTwo n:R) := by
    dsimp only [H]; rw [dist]; simp only [aperyZetaTwo, Nat.cast_sum, Nat.cast_mul, Nat.cast_pow]
    apply sum_congr rfl; intro k hk
    have hkn : k ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hk)
    have hh := diag_sep (R:=R) n (n+k) n 0 (n-k) (n.choose k:R) (by omega) (by omega)
    rw [Nat.sub_zero, show n-(n-k)=k by omega, Nat.choose_symm_add] at hh
    convert hh using 1
    · congr 1
      dsimp [W,x,y]
      simp only [map_mul, map_add, map_pow, map_one, map_natCast, pow_add, mul_pow, pow_zero]
      ring
    · ring
  rw [← left, alt, ← right]
  rw [show ((-1 : P2 R)^n) = C (C ((-1:R)^n)) by simp]
  simp only [diag₂, coeff_C_mul]

private lemma lower_step {R : Type*} [CommRing R] (n k : ℕ) :
    (n.choose (k+1) : R) * ((k:R)+1) = ((n:R)-k) * (n.choose k:R) := by
  by_cases h : k ≤ n
  · have e := congrArg (fun j : ℕ => (j : R)) (Nat.choose_succ_right_eq n k)
    push_cast [Nat.cast_sub h] at e
    simpa only [mul_comm] using e
  · simp [Nat.choose_eq_zero_of_lt (show n<k by omega),
      Nat.choose_eq_zero_of_lt (show n<k+1 by omega)]

private lemma complement {p : ℕ} [Fact p.Prime] (a b : ℕ) (hab : a+b+1=p)
    (k : ℕ) (hk : k < p) :
    (a.choose k : ZMod p) = (-1)^k*((b+k).choose k : ZMod p) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h := ih (by omega)
    have hs : (a : ZMod p)+(b : ZMod p)+1=0 := by
      simpa using congrArg (fun n : ℕ => (n : ZMod p)) hab
    have hn : ((k+1:ℕ):ZMod p) ≠ 0 := by
      exact fun e => Nat.not_dvd_of_pos_of_lt (by omega) hk
        ((ZMod.natCast_eq_zero_iff _ _).mp e)
    have hu := congrArg (fun j : ℕ => (j : ZMod p)) (Nat.add_one_mul_choose_eq (b+k) k)
    push_cast at hu
    apply mul_right_cancel₀ hn
    push_cast
    rw [lower_step, h, pow_succ]
    rw [show b+(k+1)=b+k+1 by omega]
    calc
      _ = (-1:ZMod p)^k * (-((b:ZMod p)+k+1) * ((b+k).choose k : ZMod p)) := by
        rw [show (a:ZMod p)-k = -((b:ZMod p)+k+1) by linear_combination hs]; ring
      _ = _ := by linear_combination -(-1:ZMod p)^k * hu

private lemma sign_sq (R : Type*) [CommRing R] (k : ℕ) : ((-1:R)^k)^2 = 1 := by
  rw [← pow_mul, Nat.mul_comm, pow_mul]; norm_num

/-- Reflection of the finite Apéry row across its midpoint in characteristic p. -/
theorem apery_reflect {p : ℕ} [Fact p.Prime] (n : ℕ) (hn : n < p) :
    (aperyZetaTwo (p-1-n) : ZMod p) = (-1)^n * (aperyZetaTwo n : ZMod p) := by
  let a := p-1-n
  have h : a+n+1=p := by dsimp [a]; omega
  have h' : n+a+1=p := by omega
  let f (k : ℕ) : ZMod p := (a.choose k : ZMod p)^2 *((a+k).choose k : ZMod p)
  let g (k : ℕ) : ZMod p := (-1)^k*(n.choose k : ZMod p)*((n+k).choose k:ZMod p)^2
  have hfg (k : ℕ) (hk : k < p) : f k = g k := by
    have u := complement a n h k hk
    have v := complement n a h' k hk
    have hs := sign_sq (ZMod p) k
    dsimp only [f,g]; rw [u, v]; ring
  have he (k : ℕ) (hk : k∈range p) (ha : k∉range (a+1)) : f k = 0 := by
    simp only [mem_range] at ha
    simp [f, Nat.choose_eq_zero_of_lt (show a<k by omega)]
  have he' (k : ℕ) (hk : k∈range p) (ha : k∉range (n+1)) : g k = 0 := by
    simp only [mem_range] at ha
    simp [g, Nat.choose_eq_zero_of_lt (show n<k by omega)]
  calc
    _ = ∑ k ∈ range (a+1), f k := by simp [a, aperyZetaTwo, f]
    _ = ∑ k ∈ range p, f k := sum_subset (range_subset_range.mpr (by omega)) he
    _ = ∑ k ∈ range p, g k := sum_congr rfl (fun k hk => hfg k (mem_range.mp hk))
    _ = ∑ k ∈ range (n+1), g k := (sum_subset (range_subset_range.mpr (by omega)) he').symm
    _ = _ := signed_sum (ZMod p) n

/-- The reflected product of raw digits uses only neighboring Apéry numbers. -/
theorem raw_pair {p : ℕ} [Fact p.Prime] {k : ℕ} (hk : 0<k) (hkp : k<p) :
    25 * Harmonic.raw p k * Harmonic.raw p (p-k) =
      (-1 : ZMod p)^(k-1) *
      (2*(aperyZetaTwo k : ZMod p)-(aperyZetaTwo (k-1) : ZMod p)) *
      ((aperyZetaTwo k : ZMod p)+2*(aperyZetaTwo (k-1) : ZMod p)) := by
  have raw_eq (j : ℕ) (hj : 0<j) :
      5 * Harmonic.raw p j = 2*(aperyZetaTwo j : ZMod p)-(aperyZetaTwo (j-1) : ZMod p) := by
    have h := congrArg (fun a : ℕ => (a : ZMod p)) (five_mul_a108628 (j-1))
    rw [show j-1+1=j by omega] at h
    push_cast at h
    dsimp only [Harmonic.raw]
    linear_combination h
  have r := apery_reflect (p:=p) k hkp
  have r' := apery_reflect (p:=p) (k-1) (by omega)
  rw [show p-1-k=p-k-1 by omega] at r
  rw [show p-1-(k-1)=p-k by omega] at r'
  have e : (-1:ZMod p)^k = -((-1:ZMod p)^(k-1)) := by
    calc (-1:ZMod p)^k = (-1)^(k-1+1) := congrArg _ (by omega : k=k-1+1)
         _ = _ := by rw [pow_succ]; ring
  calc
    _ = (5*Harmonic.raw p k)*(5*Harmonic.raw p (p-k)) := by ring
    _ = _ := by rw [raw_eq k hk, raw_eq (p-k) (by omega), r, r', e]; ring

theorem reflected_moment {p : ℕ} [Fact p.Prime] :
    25 * Harmonic.depleted p (Harmonic.raw p) 1 =
      ∑ k ∈ range p, (-1 : ZMod p)^(k-1) *
        (2*(aperyZetaTwo k : ZMod p)-(aperyZetaTwo (k-1) : ZMod p)) *
        ((aperyZetaTwo k : ZMod p)+2*(aperyZetaTwo (k-1) : ZMod p)) / (k:ZMod p)^2 := by
  simp only [Harmonic.depleted, mul_one, mul_sum]; apply sum_congr rfl
  intro k hkp
  by_cases hz : k=0
  · simp [hz]
  · rw [mul_div_assoc', ← mul_assoc, raw_pair (Nat.pos_of_ne_zero hz) (mem_range.mp hkp)]

end A362728.Reflection

end

section

open Finset

namespace A362728.MidRec

private def f (n k : ℕ) : ℚ :=
  (n.choose k : ℚ)^2 * ((n+k).choose k : ℚ)

private theorem van {n k : ℕ} (h : n<k) : f n k = 0 := by
  simp [f,Nat.choose_eq_zero_of_lt h]

private theorem up (n k : ℕ) :
    f (n+1) k * ((n:ℚ)+1-k)^2 = f n k * ((n:ℚ)+1)*(n+k+1) := by
  by_cases h : k≤n+1
  · have h1 := congrArg (fun t : ℕ => (t:ℚ)) (Nat.choose_mul_succ_eq n k)
    have h2 := congrArg (fun t : ℕ => (t:ℚ)) (Nat.choose_mul_succ_eq (n+k) k)
    rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_sub h] at h1
    rw [show n+k+1-k = n+1 by omega] at h2
    push_cast at h1 h2
    unfold f
    rw [show n+1+k=n+k+1 by omega]
    calc
      _ = (((n+1).choose k:ℚ)*((n:ℚ)+1-k))^2*((n+k+1).choose k:ℚ) := by ring
      _ = (n.choose k:ℚ)^2*((n:ℚ)+1)*(((n+k+1).choose k:ℚ)*(n+1)) := by
        rw [←h1]; ring
      _ = _ := by rw [←h2]; ring
  · rw [van (show n+1<k by omega),van (show n<k by omega)]; ring

private theorem diagonal (n j : ℕ) :
    f (n+1) (j+1) * ((j:ℚ)+1)^3 =
      f n j * ((n:ℚ)+1)^2 * (n+j+2) * (n+j+1) / (n+1) := by
  have h1 := congrArg (fun t : ℕ => (t:ℚ)) (Nat.add_one_mul_choose_eq n j)
  have h2 := congrArg (fun t : ℕ => (t:ℚ)) (Nat.add_one_mul_choose_eq (n+j+1) j)
  have h3 := congrArg (fun t : ℕ => (t:ℚ)) (Nat.choose_mul_succ_eq (n+j) j)
  rw [show n+j+1-j=n+1 by omega] at h3
  push_cast at h1 h2 h3
  unfold f
  rw [show n+1+(j+1)=n+j+1+1 by omega]
  apply (eq_div_iff (by positivity)).mpr
  calc
    _ = (((n+1).choose (j+1):ℚ)*(j+1))^2*(((n+j+1+1).choose (j+1):ℚ)*(j+1))*(n+1) := by ring
    _ = _ := by rw [←h1,←h2]; linear_combination (n.choose j:ℚ)^2 * (n+1)^2 * (n+j+2) * -h3

private def sigma (n k : ℚ) := k^2 + 3*(2*n+1)*k - 11*n^2 - 9*n - 2

private theorem step (n j : ℕ) :
    ((n:ℚ)+2)^2*f (n+2) (j+1) -
      (11*((n:ℚ)+1)^2+11*(n+1)+3)*f (n+1) (j+1) -
      ((n:ℚ)+1)^2*f n (j+1) =
      sigma (n+1) (j+1)*f (n+1) (j+1) - sigma (n+1) j*f (n+1) j := by
  have ha := up (n+1) (j+1)
  have hb := up n (j+1)
  have hc := diagonal (n+1) j
  push_cast at ha hb hc
  have hA : f (n+1) (j+1) = f (n+2) (j+1) * ((n:ℚ)+1+1-(j+1))^2 /
      (((n:ℚ)+1+1)*(n+1+(j+1)+1)) := by
    apply (eq_div_iff (by positivity)).mpr
    linear_combination -ha
  have hB : f n (j+1) = f (n+1) (j+1) * ((n:ℚ)+1-(j+1))^2 /
      (((n:ℚ)+1)*(n+(j+1)+1)) := by
    apply (eq_div_iff (by positivity)).mpr
    linear_combination -hb
  have hC : f (n+1) j = f (n+2) (j+1) * ((j:ℚ)+1)^3/
      (((n:ℚ)+2)*(n+1+j+2)*(n+1+j+1)) := by
    apply (eq_div_iff (by positivity)).mpr
    field_simp at hc
    linear_combination -hc
  rw [hB,hA,hC]
  unfold sigma
  field_simp
  ring

theorem apery_recurrence (n : ℕ) :
    (n+2)^2 * aperyZetaTwo (n+2) =
      (11*(n+1)^2 + 11*(n+1) + 3)*aperyZetaTwo (n+1) + (n+1)^2*aperyZetaTwo n := by
  let g (k : ℕ) : ℚ := sigma (n+1) k * f (n+1) k
  let u (k : ℕ) : ℚ := ((n:ℚ)+2)^2*f (n+2) k -
    (11*((n:ℚ)+1)^2+11*(n+1)+3)*f (n+1) k - ((n:ℚ)+1)^2*f n k
  have h0 : u 0 = g 0 := by simp [u,g,sigma,f]; ring
  have h1 (j : ℕ) : u (j+1) = g (j+1) - g j := by simpa [u,g] using step n j
  have hz : ∑ i ∈ range (n+2+1), u i = 0 := by
    rw [sum_range_succ',h0]
    simp_rw [h1]
    rw [sum_range_sub]
    simp [g,van (show n+1<n+2 by omega)]
  have hs (a b : ℕ) (hab : a≤b) :
      (∑ i ∈ range (b+1), f a i) = (aperyZetaTwo a : ℚ) := by
    unfold aperyZetaTwo
    push_cast
    symm
    exact sum_subset (range_mono (Nat.succ_le_succ hab)) (fun i hi hni => van (by
      simp at hni; omega))
  simp only [u,sum_sub_distrib,←mul_sum,hs _ _ (by omega : n+2≤n+2),
    hs _ _ (by omega : n+1≤n+2), hs _ _ (by omega : n≤n+2)] at hz
  exact_mod_cast (show ((n:ℚ)+2)^2*(aperyZetaTwo (n+2):ℚ) =
    (11*((n:ℚ)+1)^2+11*(n+1)+3)*(aperyZetaTwo (n+1):ℚ) +
    ((n:ℚ)+1)^2*(aperyZetaTwo n:ℚ) by linarith only [hz])

/-- At the center of the first residue block the three-term recurrence
has all three coefficients equal after multiplication by four. -/
theorem midpoint {p h : ℕ} (hh : 0 < h) (hp : 2*h+1=p) :
    (aperyZetaTwo (h+1):ZMod p) = (aperyZetaTwo h:ZMod p) + (aperyZetaTwo (h-1):ZMod p) := by
  have eq0 : 2*(h:ZMod p)+1=0 := by
    simpa only [Nat.cast_add, Nat.cast_one,Nat.cast_mul,Nat.cast_ofNat,ZMod.natCast_self] using
      congrArg (fun t : ℕ => (t : ZMod p)) hp
  have e1 : 4*((h:ZMod p)+1)^2=1 := by linear_combination (2*(h:ZMod p)+3)*eq0
  have e2 : 4*(11*(h:ZMod p)^2+11*h+3)=1 := by linear_combination 11*(2*(h:ZMod p)+1)*eq0
  have e3 : 4*(h:ZMod p)^2=1 := by linear_combination (2*(h:ZMod p)-1)*eq0
  have he := congrArg (fun t : ℕ => (t : ZMod p)) (apery_recurrence (h-1))
  rw [show h-1+2=h+1 by omega, show h-1+1=h by omega] at he
  push_cast at he
  linear_combination 4*he - (aperyZetaTwo (h+1):ZMod p)*e1 +
    (aperyZetaTwo h:ZMod p)*e2 + (aperyZetaTwo (h-1):ZMod p)*e3

end A362728.MidRec

end

section

open Finset

namespace A362728.Green

abbrev B (p n : ℕ) : ZMod p := aperyZetaTwo n

/-- The inhomogeneous equation for the first surviving deformation coefficient. -/
def recurrence (p : ℕ) [Fact p.Prime] (v : ℕ → ZMod p) (n : ℕ) : Prop :=
  ((n:ZMod p)+1)^2 * v (n+1) - (11*n*(n+1)+3 : ZMod p)*v n -
    (n:ZMod p)^2 * v (n-1) =
    -(4*B p (n+1) / ((n:ZMod p)+1)^2 -
      2*B p n * (1/((n:ZMod p)+1)^2 + 1/(n:ZMod p)^2) +
      B p (n-1)/(n:ZMod p)^2)

private def weight (p : ℕ) [Fact p.Prime] (n : ℕ) : ZMod p :=
  (-1:ZMod p)^(n-1) * (2*B p n - B p (n-1)) *
    (B p n + 2*B p (n-1)) / (n:ZMod p)^2

private def boundary (p : ℕ) [Fact p.Prime] (v : ℕ → ZMod p) (n : ℕ) : ZMod p :=
  (-1:ZMod p)^n * (n:ZMod p)^2 * (B p (n-1)*v n-B p n*v (n-1)) -
    (-1:ZMod p)^(n-1) * (4*B p (n-1)*B p n-2*B p (n-1)^2)/(n:ZMod p)^2

/-- A Green identity for one interior index. The second term of the boundary
is the forward-index part of the inhomogeneous equation. -/
private theorem green_step {p k : ℕ} [Fact p.Prime] (v : ℕ → ZMod p) (hv : recurrence p v (k+1)) :
    weight p (k+1) = boundary p v (k+1+1) - boundary p v (k+1) := by
  have hb := congrArg (fun t : ℕ => (t:ZMod p)) (MidRec.apery_recurrence k)
  push_cast at hb
  change ((k:ZMod p)+2)^2 * B p (k+2) =
    (11*((k:ZMod p)+1)^2+11*(k+1)+3)*B p (k+1) + ((k:ZMod p)+1)^2*B p k at hb
  dsimp only [recurrence] at hv
  simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, div_eq_mul_inv] at hv
  unfold weight boundary
  simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, pow_succ (-1:ZMod p),
    div_eq_mul_inv]
  linear_combination -((-1:ZMod p)^k) * (B p (k+1) * hv - v (k+1)*hb)

/-- A solution of the scalar deformation recurrence with these four boundary
values proves the original first moment at every prime at least seven. -/
theorem moment_of_recurrence {p : ℕ} [Fact p.Prime] (hp : 7 ≤ p)
    (v : ℕ → ZMod p) (v0 : v 0=0) (v1 : v 1 = -10)
    (vh : v (p-2) = -5) (ve : v (p-1)=0)
    (hrec : ∀ n : ℕ, 0<n → n+1<p → recurrence p v n) :
    Harmonic.depleted p (Harmonic.raw p) 1 = 0 := by
  have b0 : B p 0=1 := by simp [B,aperyZetaTwo]
  have b1 : B p 1=3 := by
    change (aperyZetaTwo 1 : ZMod p)=3
    rw [show aperyZetaTwo 1=3 by decide +kernel]; norm_num
  have be : B p (p-1)=1 := by
    simpa only [Nat.sub_zero,pow_zero,one_mul,b0] using
      (Reflection.apery_reflect (p:=p) 0 (by omega))
  have bh : B p (p-2) = -3 := by
    have h := Reflection.apery_reflect (p:=p) 1 (by omega)
    rw [show p-1-1=p-2 by omega] at h
    change B p (p-2) = _ * B p 1 at h
    simpa only [pow_one,b1,neg_one_mul] using h
  have hsg : (-1:ZMod p)^(p-1)=1 := by
    obtain ⟨t,ht⟩ := (Fact.out : p.Prime).odd_of_ne_two (by omega)
    exact (show Even (p-1) from ⟨t,by omega⟩).neg_one_pow
  have hsg' : (-1:ZMod p)^(p-2) = -1 := by
    obtain ⟨t,ht⟩ := (Fact.out : p.Prime).odd_of_ne_two (by omega)
    exact (show Odd (p-2) from ⟨t-1,by omega⟩).neg_one_pow
  have hc : ((p-1:ℕ):ZMod p) = -1 := by
    rw [Nat.cast_sub (by omega : 1≤p)]; simp
  have lo : boundary p v 1 = 0 := by
    norm_num [boundary, v0, v1, b0, b1]
  have hi : boundary p v (p-1) = -25 := by
    simp only [boundary, show p-1-1=p-2 by omega,hsg,hsg',hc,bh,be,ve,vh]
    norm_num
  have last : weight p (p-1)=25 := by
    simp only [weight, show p-1-1=p-2 by omega,hsg',hc,bh,be]
    norm_num
  have bulk : (∑ k ∈ range (p-2), weight p (k+1)) = -25 := by
    calc
      _ = ∑ k ∈ range (p-2), (boundary p v (k+1+1) - boundary p v (k+1)) := by
        apply sum_congr rfl
        intro k hk
        have hl := mem_range.mp hk
        exact green_step v (hrec (k+1) (by omega) (by omega))
      _ = boundary p v (p-2+1)-boundary p v 1 := sum_range_sub (fun k => boundary p v (k+1)) _
      _ = _ := by rw [show p-2+1=p-1 by omega,hi,lo,sub_zero]
  have res := Reflection.reflected_moment (p:=p)
  change 25*Harmonic.depleted p (Harmonic.raw p) 1 = ∑ k ∈ range p, weight p k at res
  have total : (∑ k ∈ range p, weight p k)=0 := by
    calc
      _ = (∑ k ∈ range (p-1+1), weight p k) := by rw [show p-1+1=p by omega]
      _ = (∑ k ∈ range (p-1), weight p (k+1)) + weight p 0 := sum_range_succ' _ _
      _ = (∑ k ∈ range (p-2), weight p (k+1)) + weight p (p-1) := by
        simp only [weight, Nat.cast_zero, zero_pow (by decide : 2≠0), div_zero,add_zero]
        conv_lhs => rw [show p-1=p-2+1 by omega,sum_range_succ]
        rw [show p-2+1=p-1 by omega]
      _ = _ := by rw [bulk,last]; ring
  rw [total] at res
  have h5 : (5:ZMod p) ≠ 0 := by
    change ((5:ℕ):ZMod p) ≠ 0
    exact fun h => Nat.not_dvd_of_pos_of_lt (by decide) (by omega) ((ZMod.natCast_eq_zero_iff _ _).mp h)
  exact (mul_eq_zero.mp res).resolve_left (by
    rw [show (25:ZMod p)=5^2 by norm_num]; exact pow_ne_zero _ h5)

end A362728.Green

end

section

open Finset
namespace A362728.Deform

variable {R : Type*} [CommRing R]

def down (x t : R) (k : ℕ) : R := ∏ j ∈ range k, ((x-j)^2-t)
def up (x : R) (k : ℕ) : R := ∏ j ∈ range k, (x+j+1)
def term (x t : R) (u : ℕ → R) (k : ℕ) : R := u k * down x t k * up x k

private theorem down_head (x t : R) (k : ℕ) :
    down x t (k+1) = (x^2-t)*down (x-1) t k := by
  unfold down
  rw [prod_range_succ']
  simp only [Nat.cast_add,Nat.cast_one,Nat.cast_zero, sub_zero]
  have h (i : ℕ) : x-(i+1) = x-1-i := by ring
  simp_rw [h]
  ring

private theorem up_head (x : R) (k : ℕ) : up x (k+1) = (x+1)*up (x+1) k := by
  unfold up
  rw [prod_range_succ']
  simp only [Nat.cast_add,Nat.cast_one,Nat.cast_zero,add_zero]
  have h (i : ℕ) : x+((i : R)+1)+1=x+1+i+1 := by ring
  simp_rw [h]
  ring

private theorem down_tail (x t : R) (k : ℕ) :
    down x t (k+1)=down x t k*((x-k)^2-t) := prod_range_succ _ _
private theorem up_tail (x : R) (k : ℕ) : up x (k+1)=up x k*(x+k+1) := prod_range_succ _ _

def ca (x t : R) := x^2*(x+1)*((x+1)^4+4*t^2)
def cb (x t : R) := (11*x*(x+1)+3)*x^2*(x+1)^3+2*t^2*((x+1)^3+x^2*(x+1))
def cc (x t : R) := (x+1)^3*(x^4-t^2)

private def cert (x t k : R) :=
  (x^2+t)*(x+1)^3*k^2+
    x*(6*x^5+21*x^4-7*x^3*t+27*x^3-16*x^2*t+15*x^2+2*x*t^2-11*x*t+3*x-2*t)*k+
    (x+1)*(-11*x^6-31*x^5-31*x^4-13*x^3+x^2*t^2-2*x^2-2*x*t^2-t^2)

private def lhs (x t : R) (u : ℕ → R) (k : ℕ) :=
  ca x t * term (x+1) t u k - cb x t * term x t u k - cc x t * term (x-1) t u k

set_option maxHeartbeats 4000000 in
private theorem step (x t : R) (u : ℕ → R) (j : ℕ)
    (hu : u (j+1)*((j:R)+1)*(((j:R)+1)^2+t)=u j) :
    lhs x t u (j+1) =
      cert x t (j+1)*term x t u (j+1) - cert x t j * term x t u j := by
  cases j with
  | zero =>
    simp only [Nat.cast_zero,Nat.zero_add] at hu ⊢
    simp only [lhs,term,down,up,cert,ca,cb,cc,prod_range_succ,prod_range_zero,
      Nat.cast_zero,sub_zero,add_zero,one_mul]
    rw [←hu]
    ring
  | succ k =>
    simp only [Nat.cast_add,Nat.cast_one] at hu ⊢
    have dxu : down (x+1) t (k+1+1) = ((x+1)^2-t)*(x^2-t)*down (x-1) t k := by
      rw [down_head,add_sub_cancel_right,down_head]; ring
    have dxm : down x t (k+1+1) = (x^2-t)*down (x-1) t k*((x-1-k)^2-t) := by
      rw [down_head,down_tail]; ring
    have dxd : down (x-1) t (k+1+1) = down (x-1) t k*((x-1-k)^2-t)*((x-1-k-1)^2-t) := by
      rw [down_tail,down_tail,Nat.cast_add,Nat.cast_one]; ring
    have uxu : up (x+1) (k+1+1) = up (x+1) k*(x+k+2)*(x+k+3) := by
      rw [up_tail,up_tail,Nat.cast_add,Nat.cast_one]; ring
    have uxm : up x (k+1+1) = (x+1)*up (x+1) k*(x+k+2) := by
      rw [up_head,up_tail]; ring
    have uxd : up (x-1) (k+1+1) = x*(x+1)*up (x+1) k := by
      rw [up_head,sub_add_cancel,up_head]; ring
    simp only [lhs,term,dxu,dxm,dxd,uxu,uxm,uxd,down_head x t k,up_head x k]
    rw [←hu]
    unfold ca cb cc cert
    ring

set_option maxHeartbeats 1000000 in
private theorem step_zero (x t : R) (u : ℕ → R) :
    lhs x t u 0 = cert x t 0 * term x t u 0 := by
  simp only [lhs,term,down,up,prod_range_zero,mul_one,ca,cb,cc,cert]
  ring

/-- Polynomial summation certificate for the fourth-order deformation.
The row is multiplied by x²(x+1)³, so the coefficient identities are
valid in any commutative ring, including a ring of truncated series. -/
theorem recurrence (x t : R) (u : ℕ → R) (N : ℕ)
    (hu : ∀ j < N, u (j+1)*((j:R)+1)*(((j:R)+1)^2+t)=u j)
    (hend : term x t u N=0) :
    ca x t * (∑ k ∈ range (N+1), term (x+1) t u k) =
    cb x t * (∑ k ∈ range (N+1), term x t u k) +
    cc x t * (∑ k ∈ range (N+1), term (x-1) t u k) := by
  let g (k : ℕ) := cert x t (k:R)*term x t u k
  have hrec : (∑ k ∈ range (N+1), lhs x t u k) = 0 := by
    rw [sum_range_succ',step_zero]
    have hh : (∑ k ∈ range N, lhs x t u (k+1)) =
        ∑ k ∈ range N, (g (k+1)-g k) := by
      apply sum_congr rfl
      intro k hk
      simpa [g] using step x t u k (hu k (mem_range.mp hk))
    rw [hh,sum_range_sub]
    simp [g,hend]
  simp only [lhs,sum_sub_distrib,←mul_sum] at hrec
  linear_combination hrec

/-- The summand at the top of the first prime block vanishes for every
interior row, including the row immediately before the upper endpoint. -/
theorem last_zero {p n : ℕ} [CharP R p] (hn : 0<n) (hlt : n<p) (t : R) (u : ℕ → R) :
    term (n:R) t u (p-1) = 0 := by
  have hx : up (n:R) (p-1) = 0 := by
    unfold up
    apply prod_eq_zero (i:=p-1-n) (mem_range.mpr (by omega))
    rw [← Nat.cast_one (R:=R),← Nat.cast_add,← Nat.cast_add,
      show n+(p-1-n)+1=p by omega,CharP.cast_eq_zero]
  rw [term,hx,mul_zero]

end A362728.Deform

end

section

open Finset Polynomial
namespace A362728.Deform

variable {R S : Type*} [CommRing R] [CommRing S]

theorem up_nat (n k : ℕ) : up (n:R) k =
    (k.factorial:R) * ((n+k).choose k : R) := by
  have h := congrArg (fun m : ℕ => (m:R)) (Nat.ascFactorial_eq_factorial_mul_choose n k)
  rw [Nat.ascFactorial_eq_prod_range,Nat.cast_prod,Nat.cast_mul] at h
  unfold up
  rw [← h]
  apply prod_congr rfl
  intro i hi
  push_cast
  ring

theorem down_zero (n k : ℕ) : down (n:R) 0 k =
    ((k.factorial:R)*(n.choose k:R))^2 := by
  have h (d : ℕ) : (∏ j ∈ range d, ((n:R)-j)) = (descPochhammer R d).eval (n:R) := by
    induction d with
    | zero => simp
    | succ d ih =>
      rw [prod_range_succ,ih,descPochhammer_succ_right]
      simp
  unfold down
  simp only [sub_zero,prod_pow, h,descPochhammer_eval_eq_descFactorial,
    Nat.descFactorial_eq_factorial_mul_choose,Nat.cast_mul]

theorem down_project_zero (m : R →+* S) {t : R} (ht : m t=0) (n k : ℕ) :
    m (down (n:R) t k) = ((k.factorial:S)*(n.choose k:S))^2 := by
  rw [← down_zero]
  simp [down,ht,map_prod]

theorem term_project_zero (m : R →+* S) {t : R} (ht : m t=0) (u : ℕ→R) (n k : ℕ)
    (hu : m (u k) * (k.factorial:S)^3=1) :
    m (term (n:R) t u k) = (n.choose k:S)^2 * ((n+k).choose k:S) := by
  rw [term,map_mul,map_mul,down_project_zero m ht,up_nat,map_mul,map_natCast,map_natCast]
  linear_combination ((n.choose k:S)^2 * ((n+k).choose k:S)) * hu

theorem normalization_project_zero (m : R →+* S) {t : R} (ht : m t=0)
    (u : ℕ→R) {N : ℕ} (hu0 : m (u 0) = 1)
    (hu : ∀ j<N, u (j+1)*((j:R)+1)*(((j:R)+1)^2+t)=u j) {k : ℕ} (hk : k ≤ N) :
    m (u k) * (k.factorial:S)^3 = 1 := by
  induction k with
  | zero => simpa using hu0
  | succ k ih =>
    have h := congrArg m (hu k (by omega))
    simp only [map_mul,map_add,map_pow,map_natCast,map_one,ht,add_zero] at h
    rw [Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one,mul_pow]
    calc
      _ = (m (u (k+1))*((k:S)+1)*((k:S)+1)^2)*(k.factorial:S)^3 := by ring
      _ = _ := by rw [h,ih (by omega)]

end A362728.Deform

end

section

open Finset PowerSeries
namespace A362728.Deform

noncomputable def norm (p : ℕ) [Fact p.Prime] : ℕ → PowerSeries (ZMod p)
  | 0 => 1
  | j+1 => norm p j *
      ((((j : PowerSeries (ZMod p))+1)*(((j : PowerSeries (ZMod p))+1)^2+X))⁻¹)

@[simp] theorem norm_zero (p : ℕ) [Fact p.Prime] : norm p 0=1 := rfl

theorem norm_step {p j : ℕ} [Fact p.Prime] (hj : j+1 < p) :
    norm p (j+1)*((j : PowerSeries (ZMod p))+1)*
      (((j : PowerSeries (ZMod p))+1)^2+X)=norm p j := by
  have hn : (j : ZMod p)+1 ≠ 0 := by
    rw [←Nat.cast_succ,ne_eq,ZMod.natCast_eq_zero_iff]
    exact Nat.not_dvd_of_pos_of_lt (by omega) hj
  rw [norm,mul_assoc,mul_assoc,PowerSeries.inv_mul_cancel _ (by simp [hn]),mul_one]

noncomputable def row (p : ℕ) [Fact p.Prime] (n : ℕ) : PowerSeries (ZMod p) :=
  ∑ k ∈ range p, term (n : PowerSeries (ZMod p)) X (norm p) k

noncomputable def ratio (p : ℕ) [Fact p.Prime] (j : ℕ) : PowerSeries (ZMod p) :=
  ∏ i ∈ range j, ((((i : PowerSeries (ZMod p))+1)^2-X) *
    (((i : PowerSeries (ZMod p))+1)^2+X)⁻¹)

end A362728.Deform

end

section

open PowerSeries
namespace A362728.Deform

/-- Extracting the quadratic coefficient of the deformed recurrence gives
the inhomogeneous recurrence whose alternating Wronskian is the moment. -/
theorem row_second {K : Type*} [Field K] (x : K) (hx : x≠0) (hx1 : x+1≠0)
    (a b c : PowerSeries K)
    (hr : ca (C x) X * a = cb (C x) X * b + cc (C x) X * c) :
    (x+1)^2*coeff 2 a - (11*x*(x+1)+3)*coeff 2 b - x^2*coeff 2 c =
      -(4/(x+1)^2*constantCoeff a -
        2*(1/(x+1)^2+1/x^2)*constantCoeff b + 1/x^2*constantCoeff c) := by
  let d := x^2*(x+1)^3
  have hd : d≠0 := mul_ne_zero (pow_ne_zero _ hx) (pow_ne_zero _ hx1)
  have hA : ca (C x) X = C (d*(x+1)^2)+C (4*x^2*(x+1))*X^2 := by
    simp [ca,d,map_mul,map_pow,map_add,map_ofNat]; ring
  have hB : cb (C x) X = C (d*(11*x*(x+1)+3))+C (2*((x+1)^3+x^2*(x+1)))*X^2 := by
    simp [cb,d,map_mul,map_pow,map_add,map_ofNat]; ring
  have hC : cc (C x) X = C (d*x^2)+C (-(x+1)^3)*X^2 := by
    simp [cc,d,map_mul,map_pow,map_add]; ring
  have hh := congrArg (fun F : PowerSeries K => coeff 2 F) hr
  simp only [hA,hB,hC,add_mul,mul_assoc,map_add,coeff_C_mul] at hh
  have shift (f : PowerSeries K) : coeff 2 (X^2*f) = constantCoeff f := by
    exact (coeff_X_pow_mul f 2 0).trans (coeff_zero_eq_constantCoeff_apply _)
  simp only [shift] at hh
  have ea : 4*x^2*(x+1) = d*(4/(x+1)^2) := by
    dsimp [d]; field_simp
  have eb : 2*((x+1)^3+x^2*(x+1)) = d*(2*(1/(x+1)^2+1/x^2)) := by
    dsimp [d]; field_simp; ring
  have ec : -(x+1)^3 = -(d*(1/x^2)) := by
    dsimp [d]; field_simp

  apply (mul_left_cancel₀ hd)
  linear_combination hh - constantCoeff a * ea + constantCoeff b * eb + constantCoeff c * ec

end A362728.Deform

end

section

open Finset PowerSeries
namespace A362728.Deform

private noncomputable def hs (p : ℕ) [Fact p.Prime] (k : ℕ) : ZMod p :=
  ∑ i ∈ range k, (((i : ZMod p)+1)^2)⁻¹

theorem ratio_step {p k : ℕ} [Fact p.Prime] (hk : k+1 < p) :
    ratio p (k+1) * (C (((k:ZMod p)+1)^2)+X) =
      ratio p k * (C (((k:ZMod p)+1)^2)-X) := by
  have hu : (k:ZMod p)+1 ≠ 0 := by
    rw [←Nat.cast_succ,ne_eq,ZMod.natCast_eq_zero_iff]
    exact Nat.not_dvd_of_pos_of_lt (by omega) hk
  rw [ratio,prod_range_succ]
  simp only [map_pow,map_add,map_natCast,map_one]
  rw [mul_assoc,mul_assoc,PowerSeries.inv_mul_cancel _ (by simp [hu]),mul_one]
  rfl

private theorem coeffs_ratio {p : ℕ} [Fact p.Prime] (k : ℕ) (hk : k < p) :
    coeff 0 (ratio p k)=1 ∧ coeff 1 (ratio p k)= -2*hs p k ∧
      coeff 2 (ratio p k)=2*(hs p k)^2 := by
  induction k with
  | zero => simp [ratio,hs,coeff_one]
  | succ k ih =>
    have ⟨z,l,q⟩ := ih (by omega)
    let a := ((k:ZMod p)+1)^2
    have ha : a ≠ 0 := by
      apply pow_ne_zero
      rw [←Nat.cast_succ,ne_eq,ZMod.natCast_eq_zero_iff]
      exact Nat.not_dvd_of_pos_of_lt (by omega) hk
    have e : ratio p (k+1) * C a + ratio p (k+1) * X =
        ratio p k * C a - ratio p k * X := by
      simpa only [mul_add,mul_sub,a] using (ratio_step (p:=p) hk)
    have e0 := congrArg (coeff (R:=ZMod p) 0) e
    simp only [map_add,map_sub,coeff_mul_C,coeff_zero_mul_X,add_zero,sub_zero,z,one_mul] at e0
    have z' : coeff 0 (ratio p (k+1))=1 := (mul_right_cancel₀ ha) (e0.trans (one_mul a).symm)
    have e1 := congrArg (coeff (R:=ZMod p) 1) e
    simp only [map_add,map_sub,coeff_mul_C,coeff_succ_mul_X,z',z,l] at e1
    have hnext : hs p (k+1) = hs p k + a⁻¹ := by rw [hs, sum_range_succ]; rfl
    have l' : coeff 1 (ratio p (k+1))= -2*hs p (k+1) := by
      rw [hnext]
      apply mul_right_cancel₀ ha
      field_simp [ha] at e1 ⊢
      linear_combination e1
    have e2 := congrArg (coeff (R:=ZMod p) 2) e
    simp only [map_add,map_sub,coeff_mul_C,coeff_succ_mul_X,l',l,q,hnext] at e2
    refine ⟨z',l',?_⟩
    rw [hnext]
    field_simp [ha] at e2 ⊢
    linear_combination e2

private theorem hs_full {p : ℕ} [pp : Fact p.Prime] (hp : 7 ≤ p) : hs p (p-1)=0 := by
  let f := fun x : ZMod p => (x^2)⁻¹
  have hr : (∑ i ∈ range p, f (i:ZMod p)) = ∑ x : ZMod p, f x := by
    rw [← Fin.sum_univ_eq_sum_range]
    have h (i : Fin p) : (i.val : ZMod p)=ZMod.finEquiv p i := by
      cases p with
      | zero => exact (pp.out.ne_zero rfl).elim
      | succ _ => exact Fin.ext (Nat.mod_eq_of_lt i.isLt)
    simp_rw [h]
    exact (ZMod.finEquiv p).toEquiv.sum_comp f
  have hinv : (∑ x : ZMod p, f x) = ∑ x : ZMod p, x^2 := by
    let I : ZMod p ≃ ZMod p := ⟨fun x => x⁻¹, fun x => x⁻¹, inv_inv, inv_inv⟩
    calc
      _ = ∑ x : ZMod p, x⁻¹ ^ 2 := sum_congr rfl (fun x _ => (inv_pow x 2).symm)
      _ = _ := I.sum_comp (fun x : ZMod p => x^2)
  have hz : ∑ x : ZMod p, x^2=0 := FiniteField.sum_pow_lt_card_sub_one _ _ (by simpa using (show 2 < p-1 by omega))
  -- Split the range without rewriting the modulus of the residue field.
  have hcut : (∑ i ∈ range ((p-1)+1), f (i:ZMod p))=0 := by
    simpa only [show p-1+1=p by omega] using hr.trans (hinv.trans hz)
  rw [sum_range_succ'] at hcut
  simpa [hs,f] using hcut

theorem ratio_jets {p : ℕ} [Fact p.Prime] (hp : 7 ≤ p) :
    coeff 0 (ratio p (p-1))=1 ∧ coeff 1 (ratio p (p-1))=0 ∧ coeff 2 (ratio p (p-1))=0 := by
  simpa only [hs_full hp,mul_zero,zero_pow (by decide : 2≠0)] using
    (coeffs_ratio (p:=p) (p-1) (by omega))

end A362728.Deform

end

section

open Finset
namespace A362728.Deform.Boundary

variable {R : Type*} [CommRing R]

def prodA (t : R) (k : ℕ) : R := ∏ i ∈ range k, (((i : R)+1)^2-t)
def b (u : ℕ → R) (k : ℕ) : R := u k * up 0 k
def P (t : R) (u : ℕ → R) (k : ℕ) := b u k * prodA t k
private def H (t : R) (u : ℕ → R) (k : ℕ) := b u (k+1) * prodA t k

private lemma b_step (t : R) (u : ℕ → R) (k : ℕ)
    (hu : u (k+1)*((k:R)+1)*(((k:R)+1)^2+t)=u k) :
    b u (k+1)*(((k:R)+1)^2+t)=b u k := by
  dsimp [b,up]
  rw [prod_range_succ,←hu]
  simp only [zero_add]
  ring

lemma P_step (t : R) (u : ℕ → R) (k : ℕ)
    (hu : u (k+1)*((k:R)+1)*(((k:R)+1)^2+t)=u k) :
    P t u (k+1)*(((k:R)+1)^2+t) = P t u k * (((k:R)+1)^2-t) := by
  dsimp [P]
  rw [show prodA t (k+1)=prodA t k*(((k:R)+1)^2-t) from prod_range_succ _ _]
  linear_combination (prodA t k*(((k:R)+1)^2-t))*b_step t u k hu

private lemma sides (t : R) (u : ℕ → R) (k : ℕ)
    (hu : u (k+1)*((k:R)+1)*(((k:R)+1)^2+t)=u k) :
    P t u (k+1)=H t u k*(((k:R)+1)^2-t) ∧
    P t u k=H t u k*(((k:R)+1)^2+t) := by
  dsimp [P,H]
  rw [show prodA t (k+1)=prodA t k*(((k:R)+1)^2-t) from prod_range_succ _ _]
  rw [←b_step t u k hu]
  constructor <;> ring

private lemma down_neg_one (t : R) (k : ℕ) : down (-1:R) t k=prodA t k := by
  apply prod_congr rfl
  intro i _
  ring

private lemma down_zero (t : R) (k : ℕ) : down (0:R) t (k+1)=(-t)*prodA t k := by
  dsimp [down,prodA]
  rw [prod_range_succ']
  simp only [Nat.cast_zero,sub_zero,zero_pow,ne_eq,OfNat.ofNat_ne_zero,
    not_false_eq_true,zero_sub,Nat.cast_add,Nat.cast_one,neg_sq]
  ring

private lemma down_one (t : R) (k : ℕ) :
    down (1:R) t (k+1+1)=(1-t)*(-t)*prodA t k := by
  calc
    _ = (1-t)*down 0 t (k+1) := by
      dsimp [down]
      rw [prod_range_succ']
      simp only [Nat.cast_zero,sub_zero,one_pow,Nat.cast_add,Nat.cast_one]
      simp_rw [show ∀ i:R, 1-(i+1)=0-i by intro i; ring]
      ring
    _ = _ := by rw [down_zero]; ring

private lemma up_one (k : ℕ) : up (1:R) k = up (0:R) k * ((k:R)+1) := by
  induction k with
  | zero => simp [up]
  | succ k ih =>
    rw [show up (1:R) (k+1)=up (1:R) k*(1+k+1) from prod_range_succ _ _,
      show up (0:R) (k+1)=up (0:R) k*(0+k+1) from prod_range_succ _ _,ih]
    push_cast
    ring

private lemma zero_step (t : R) (u : ℕ → R) (k : ℕ)
    (hu : u (k+1)*((k:R)+1)*(((k:R)+1)^2+t)=u k) :
    2*term 0 t u (k+1)=P t u (k+1)-P t u k := by
  obtain ⟨a,c⟩ := sides t u k hu
  rw [a,c]
  dsimp [term,H,b]
  rw [down_zero]
  ring

theorem zero_sum (t : R) (u : ℕ → R) (N : ℕ) (hu0 : u 0=1)
    (hu : ∀ k < N, u (k+1)*((k:R)+1)*(((k:R)+1)^2+t)=u k) :
    2*(∑ k ∈ range (N+1), term 0 t u k)=1+P t u N := by
  induction N with
  | zero => norm_num [term,P,b,prodA,down,up,hu0]
  | succ N ih =>
    rw [sum_range_succ,mul_add,ih (fun k h => hu k (by omega)),zero_step t u N (hu N (by omega))]
    ring

private def K (t x : R) : R :=
  -2*x^2*t+3*x^2+4*x*t^2-6*x*t+6*t^2+t

private def D (t : R) : R := 2*(1+4*t^2)

private def anti (t : R) (u : ℕ → R) (j : ℕ) : R :=
  (1-t)*K t ((j:R)+1)*H t u j

private lemma one_step (t : R) (u : ℕ → R) (j : ℕ)
    (hu : u (j+1+1)*((j+1:ℕ)+1:R)*(((j+1:ℕ)+1:R)^2+t)=u (j+1)) :
    D t * term 1 t u (j+1+1)=anti t u (j+1)-anti t u j := by
  have be := b_step t u (j+1) hu
  simp only [Nat.cast_add,Nat.cast_one] at be
  rw [term,up_one,down_one]
  rw [show u (j+1+1)*((1-t)*-t*prodA t j)*(up 0 (j+1+1)*((j+1+1:ℕ)+1:R)) =
    b u (j+1+1)*(1-t)*(-t)*prodA t j*((j+1+1:ℕ)+1:R) by dsimp [b]; ring]
  dsimp [anti,H,D,K]
  rw [show prodA t (j+1)=prodA t j*(((j:R)+1)^2-t) from prod_range_succ _ _,←be]
  push_cast
  ring

private lemma one_start (t : R) (u : ℕ → R) (hu0 : u 0=1)
    (hu : u 1*(1+t)=1) :
    D t*(term 1 t u 0+term 1 t u 1)= (1+t)*(3+2*t)+anti t u 0 := by
  simp only [D,term,down,up,anti,K,H,b,prodA,prod_range_zero,prod_range_one,hu0,
    Nat.cast_zero,zero_add,sub_zero,one_pow,mul_one]
  linear_combination (-6*t^2+5*t+1)*hu

theorem one_sum (t : R) (u : ℕ → R) (N : ℕ) (hu0 : u 0=1)
    (hu : ∀ k < N+1, u (k+1)*((k:R)+1)*(((k:R)+1)^2+t)=u k) :
    D t*(∑ k ∈ range (N+1+1), term 1 t u k)= (1+t)*(3+2*t)+anti t u N := by
  induction N with
  | zero =>
    have e := hu 0 (by omega)
    simp only [Nat.cast_zero,zero_add,mul_one,one_pow,hu0] at e
    simpa only [sum_range_succ,sum_range_zero,zero_add] using one_start t u hu0 e
  | succ N ih =>
    rw [sum_range_succ,mul_add,ih (fun k h => hu k (by omega)),one_step t u N (hu (N+1) (by omega))]
    ring

theorem one_sum_end (t : R) (u : ℕ → R) (N : ℕ) (hu0 : u 0=1)
    (hu : ∀ k < N+1, u (k+1)*((k:R)+1)*(((k:R)+1)^2+t)=u k)
    (hN : (N:R)+1=-1) :
    2*(1+4*t^2)*(∑ k ∈ range (N+1+1), term 1 t u k) =
      (1+P t u (N+1))*(1+t)*(3+2*t) := by
  rw [←D,one_sum t u N hu0 hu]
  rw [(sides t u N (hu N (by omega))).1]
  dsimp only [anti,K]
  rw [hN]
  ring

end A362728.Deform.Boundary

end

section

open Finset PowerSeries
namespace A362728.Deform

private theorem product_agrees {p : ℕ} [Fact p.Prime] (j : ℕ) (hj : j < p) :
    Boundary.P X (norm p) j=ratio p j := by
  induction j with
  | zero => simp [Boundary.P,Boundary.b,Boundary.prodA,up,ratio]
  | succ j ih =>
    have e := Boundary.P_step X (norm p) j (norm_step hj)
    have f := ratio_step (p:=p) (k:=j) hj
    simp only [map_pow,map_add,map_natCast,map_one] at f
    have hn : (j:ZMod p)+1 ≠ 0 := by
      rw [←Nat.cast_succ,ne_eq,ZMod.natCast_eq_zero_iff]
      exact Nat.not_dvd_of_pos_of_lt (by omega) hj
    have h : ((((j : PowerSeries (ZMod p))+1)^2+X) : PowerSeries (ZMod p)) ≠ 0 := by
      intro hz
      have bad := congrArg constantCoeff hz
      simp [hn] at bad
    apply mul_right_cancel₀ h
    rw [e,ih (by omega),f]

/-- Telescope the bottom boundary of the deformed binomial sum. -/
theorem lower_row_zero {p : ℕ} [Fact p.Prime] (hp : 7 ≤ p) :
    2*row p 0 = 1+ratio p (p-1) := by
  have h := Boundary.zero_sum X (norm p) (p-1) (norm_zero p)
    (fun j hj => norm_step (by omega))
  rw [show p-1+1=p by omega,product_agrees _ (by omega)] at h
  simpa only [row,Nat.cast_zero] using h

/-- A Gosper certificate gives the row at index one. -/
theorem lower_row_one {p : ℕ} [Fact p.Prime] (hp : 7 ≤ p) :
    2*(1+4*X^2)*row p 1 = (1+ratio p (p-1))*(1+X)*(3+2*X) := by
  have hpcast : (p : PowerSeries (ZMod p))=0 := by
    rw [←map_natCast (PowerSeries.C (R:=ZMod p)),ZMod.natCast_self,map_zero]
  have hn : ((p-2 : ℕ) : PowerSeries (ZMod p))+1=-1 := by
    rw [Nat.cast_sub (by omega : 2≤p),hpcast]; push_cast; ring
  have h := Boundary.one_sum_end X (norm p) (p-2) (norm_zero p)
    (fun j hj => norm_step (by omega)) hn
  rw [show p-2+1=p-1 by omega,show p-1+1=p by omega,product_agrees _ (by omega)] at h
  simpa only [row,Nat.cast_one] using h

/-- The quadratic coefficients of the first two deformed rows. -/
theorem lower_jets {p : ℕ} [Fact p.Prime] (hp : 7 ≤ p) :
    coeff 2 (row p 0) = 0 ∧ coeff 2 (row p 1) = -10 := by
  obtain ⟨r0,r1,r2⟩ := ratio_jets hp
  have two : (2 : ZMod p) ≠ 0 := by
    exact fun z => Nat.not_dvd_of_pos_of_lt (by decide : 0<2) (by omega : 2<p)
      ((ZMod.natCast_eq_zero_iff _ _).mp (show ((2:ℕ):ZMod p)=0 from z))
  have cm (i a : ℕ) (f : PowerSeries (ZMod p)) :
      coeff i ((a:PowerSeries (ZMod p))*f)=(a:ZMod p)*coeff i f := by
    simpa only [map_natCast] using coeff_C_mul i f (a:ZMod p)
  have c2 (i : ℕ) (f : PowerSeries (ZMod p)) : coeff i (2*f)=2*coeff i f := cm i 2 f
  have c3 (i : ℕ) (f : PowerSeries (ZMod p)) : coeff i (3*f)=3*coeff i f := cm i 3 f
  have c5 (i : ℕ) (f : PowerSeries (ZMod p)) : coeff i (5*f)=5*coeff i f := cm i 5 f
  have c8 (i : ℕ) (f : PowerSeries (ZMod p)) : coeff i (8*f)=8*coeff i f := cm i 8 f
  constructor
  · have e := congrArg (coeff (R:=ZMod p) 2) (lower_row_zero hp)
    simpa [c2,r2,two] using e
  · let w := 1+ratio p (p-1)
    have w0 : coeff 0 w=2 := by dsimp [w]; rw [map_add,r0]; norm_num
    have w1 : coeff 1 w=0 := by simp [w,r1]
    have w2 : coeff 2 w=0 := by simp [w,r2]
    let y := row p 1
    have e : 2*y + 8*((y*X)*X)=3*w + 5*(w*X) + 2*((w*X)*X) := by
      dsimp only [y,w]; linear_combination lower_row_one hp
    have z := congrArg (coeff (R:=ZMod p) 0) e
    have q := congrArg (coeff (R:=ZMod p) 2) e
    simp only [map_add,c2,c3,c5,c8,coeff_zero_mul_X,coeff_succ_mul_X,w0,w1,w2] at z q
    apply mul_left_cancel₀ two
    change 2*coeff 2 y = _
    linear_combination q-4*z

end A362728.Deform

end

section

open Finset PowerSeries
namespace A362728.Deform

private lemma last_cast {p : ℕ} [Fact p.Prime] (hp : 7 ≤ p) :
    ((p-1:ℕ) : PowerSeries (ZMod p)) = -1 := by
  rw [Nat.cast_sub (by omega : 1 ≤ p)]
  simp
  rw [←map_natCast (PowerSeries.C (R:=ZMod p)), ZMod.natCast_self, map_zero]

private lemma penultimate_cast {p : ℕ} [Fact p.Prime] (hp : 7 ≤ p) :
    ((p-2:ℕ) : PowerSeries (ZMod p)) = -2 := by
  rw [Nat.cast_sub (by omega : 2 ≤ p)]
  simp
  rw [←map_natCast (PowerSeries.C (R:=ZMod p)), ZMod.natCast_self, map_zero]

/-- At row −1 all positive-index summands have a zero rising factor. -/
theorem last_row {p : ℕ} [Fact p.Prime] (hp : 7 ≤ p) : row p (p-1)=1 := by
  unfold row
  rw [last_cast hp, sum_eq_single 0]
  · simp [term,down,up]
  · intro k _ h
    have z : up (-1 : PowerSeries (ZMod p)) k = 0 := by
      unfold up
      apply prod_eq_zero (mem_range.mpr (Nat.pos_of_ne_zero h) : 0∈range k)
      simp
    simp [term,z]
  · intro h
    exact (h (mem_range.mpr (by omega))).elim

/-- At row −2 only indices zero and one remain. -/
theorem penultimate_row {p : ℕ} [Fact p.Prime] (hp : 7 ≤ p) :
    row p (p-2)*(1+X) = -3+2*(X : PowerSeries (ZMod p)) := by
  have hrow : row p (p-2) = 1 + norm p 1 * (4-X)*(-1) := by
    unfold row
    rw [penultimate_cast hp]
    have cut : (∑ k ∈ range p, term (-2) X (norm p) k) =
        ∑ k ∈ range 2, term (-2) X (norm p) k := by
      symm
      apply sum_subset (range_subset_range.mpr (by omega))
      intro k _ h
      have hk : 1<k := by simp only [mem_range] at h; omega
      have z : up (-2 : PowerSeries (ZMod p)) k = 0 := by
        unfold up
        apply prod_eq_zero (mem_range.mpr hk : 1∈range k)
        norm_num
      simp [term,z]
    rw [cut]
    simp only [sum_range_succ, sum_range_zero, zero_add, term, down, up,prod_range_zero,
      prod_range_one, Nat.cast_zero, sub_zero, add_zero, norm_zero, mul_one]
    ring
  have u := norm_step (p:=p) (j:=0) (by omega)
  simp only [Nat.cast_zero,zero_add,mul_one,one_pow,norm_zero] at u
  rw [hrow]
  linear_combination (X-4)*u

theorem upper_jets {p : ℕ} [Fact p.Prime] (hp : 7 ≤ p) :
    coeff 2 (row p (p-2)) = -5 ∧ coeff 2 (row p (p-1)) = 0 := by
  have e : row p (p-2) + row p (p-2)*X = -C (3:ZMod p)+C (2:ZMod p)*X := by
    simpa only [mul_add,mul_one,map_ofNat] using (penultimate_row hp)
  have z := congrArg (coeff (R:=ZMod p) 0) e
  have l := congrArg (coeff (R:=ZMod p) 1) e
  have q := congrArg (coeff (R:=ZMod p) 2) e
  simp only [map_add,map_neg,coeff_zero_mul_X,coeff_succ_mul_X,coeff_C] at z l q
  norm_num at z l q
  constructor
  · linear_combination q-l+z
  · rw [last_row hp]; simp

end A362728.Deform

end

section

open Finset PowerSeries
namespace A362728.Deform

theorem row_constant {p n : ℕ} [Fact p.Prime] (hn : n < p) :
    constantCoeff (row p n) = (aperyZetaTwo n : ZMod p) := by
  unfold row aperyZetaTwo
  push_cast
  rw [map_sum]
  calc
    _ = ∑ k ∈ range p, (n.choose k : ZMod p)^2 * ((n+k).choose k : ZMod p) := by
      apply sum_congr rfl
      intro k hk
      apply term_project_zero (PowerSeries.constantCoeff (R:=ZMod p)) PowerSeries.constantCoeff_X (norm p) n k
      apply normalization_project_zero (PowerSeries.constantCoeff (R:=ZMod p)) PowerSeries.constantCoeff_X (norm p) (N:=p-1)
      · simp
      · intro j hj
        exact norm_step (by omega)
      · have := mem_range.mp hk
        omega
    _ = _ := by
      apply Eq.symm
      apply sum_subset (range_subset_range.mpr (by omega))
      intro k hk hcut
      simp only [mem_range] at hcut
      simp [Nat.choose_eq_zero_of_lt (by omega : n < k)]

theorem row_equation {p n : ℕ} [Fact p.Prime] (hn : 0 < n) (hlt : n+1 < p) :
    ca (C (n:ZMod p)) X * row p (n+1) =
      cb (C (n:ZMod p)) X * row p n + cc (C (n:ZMod p)) X * row p (n-1) := by
  let : CharP (PowerSeries (ZMod p)) p := charP_of_injective_ringHom PowerSeries.C_injective p
  have h := recurrence (n:PowerSeries (ZMod p)) X (norm p) (p-1)
    (fun j hj => norm_step (by omega)) (last_zero hn (by omega : n<p) X (norm p))
  simpa only [row, map_natCast, Nat.cast_add, Nat.cast_one, Nat.cast_sub hn,
    show p-1+1=p by omega] using h

end A362728.Deform

end

section

open PowerSeries
namespace A362728.Deform

theorem row_interior {p : ℕ} [Fact p.Prime] (_hp : 7 ≤ p) (n : ℕ)
    (hn : 0 < n) (hnp : n+1 < p) :
    Green.recurrence p (fun i => coeff 2 (row p i)) n := by
  have hx : (n:ZMod p) ≠ 0 := (ZMod.natCast_eq_zero_iff _ _).not.mpr
    (Nat.not_dvd_of_pos_of_lt hn (by omega))
  have hx1 : (n:ZMod p)+1 ≠ 0 := by
    rw [←Nat.cast_one (R:=ZMod p),←Nat.cast_add]
    exact (ZMod.natCast_eq_zero_iff _ _).not.mpr (Nat.not_dvd_of_pos_of_lt (by omega) hnp)
  have hh := row_second (n:ZMod p) hx hx1 (row p (n+1)) (row p n) (row p (n-1)) (row_equation hn hnp)
  rw [row_constant hnp,row_constant (by omega : n<p),row_constant (by omega : n-1<p)] at hh
  unfold Green.recurrence Green.B
  simp only [div_eq_mul_inv] at hh ⊢
  linear_combination hh

end A362728.Deform

end

section

open Finset PowerSeries OMA.S_oeis_a362728

namespace A362728

/-- The first A362728 harmonic moment vanishes in the prime field.
The k=0 term is zero under the field convention for division by zero. -/
theorem first_moment_zero {p : ℕ} [Fact p.Prime] (hp : 7 ≤ p) :
    (∑ k ∈ range p, (A108628 (k-1) : ZMod p) * (A108628 (p-k-1) : ZMod p)
      / (k:ZMod p)^2) = 0 := by
  obtain ⟨v0,v1⟩ := Deform.lower_jets hp
  obtain ⟨vhi,vend⟩ := Deform.upper_jets hp
  simpa only [Harmonic.depleted,Harmonic.raw,mul_one] using
    Green.moment_of_recurrence hp (fun n => coeff 2 (Deform.row p n)) v0 v1 vhi vend
      (fun n hn hnp => Deform.row_interior hp n hn hnp)

/-- The same identity with each denominator explicitly indexed from 1 to p-1. -/
theorem first_moment_zero_Ico {p : ℕ} [Fact p.Prime] (hp : 7 ≤ p) :
    (∑ k ∈ Ico 1 p, (A108628 (k-1) : ZMod p) * (A108628 (p-k-1) : ZMod p)
      / (k:ZMod p)^2) = 0 := by
  rw [sum_Ico_eq_sub _ (by omega : 1 ≤ p), first_moment_zero hp]
  simp

end A362728

end

theorem OMA.solution : OMA.R_oeis_a362728_R2.H1 := by
  intro p hp hp7
  let : Fact p.Prime := ⟨hp⟩
  exact A362728.first_moment_zero hp7
