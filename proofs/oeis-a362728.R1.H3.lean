import OMAReductions.R_oeis_a362728_R1

namespace A362728Taylor
export OMA.R_oeis_a362728_R1.Analytic (coeff_mul_bound coeff_pow_bound scalar_tail_bound subst_bound tail_series_bound euler_coeff expand_euler euler_pow euler_unique factor_powers integrated_defect estimate_delta)
end A362728Taylor

/- heighttwo.HarmonicAlgebra -/
section

open Finset
namespace A362728.HeightTwo.HarmonicLift
namespace PrivHeighttwoHarmonicalgebra
end PrivHeighttwoHarmonicalgebra
open PrivHeighttwoHarmonicalgebra
variable {R : Type*} [CommRing R]

def S (u : ℕ → R) (d n : ℕ) : R := ∑ i ∈ range n, (u i)^d
def h (u : ℕ → R) (n : ℕ) : R := ∑ i ∈ range n, u i
def e2 (u : ℕ → R) (n : ℕ) : R := ∑ i ∈ range n, u i * h u i
def e3 (u : ℕ → R) (n : ℕ) : R := ∑ i ∈ range n, u i * e2 u i
def b (u : ℕ → R) (n : ℕ) : R := ∑ i ∈ range n, (u i)^2 * h u i

theorem newton (u : ℕ → R) (n : ℕ) :
    (h u n)^2 = S u 2 n + 2*e2 u n ∧
    (h u n)^3 - 3*h u n*S u 2 n + 2*S u 3 n = 6*e3 u n := by
  induction n with
  | zero => simp [S,h,e2,e3]
  | succ n ih =>
    obtain ⟨a,b'⟩ := ih
    simp only [show ∀ d, S u d (n+1)=S u d n+(u n)^d from fun d => sum_range_succ _ _,
      show h u (n+1)=h u n+u n from sum_range_succ _ _,
      show e2 u (n+1)=e2 u n+u n*h u n from sum_range_succ _ _,
      show e3 u (n+1)=e3 u n+u n*e2 u n from sum_range_succ _ _]
    constructor
    · linear_combination a
    · linear_combination b' + 3*u n*a

private theorem PrivHeighttwoHarmonicalgebra.binom_change (u : ℕ → R) (n : ℕ) (hu : ∀ i<n+1, ((i:R)+1)*u i=1) :
    (∑ i ∈ range (n+1), (-1:R)^i*(n.choose i:R)*u i) = u n := by
  have altZ := Int.alternating_sum_range_choose_of_ne (Nat.succ_ne_zero n)
  rw [sum_range_succ'] at altZ
  have alt := congrArg (fun x : ℤ => (x:R)) altZ
  push_cast at alt
  have a : (∑ i ∈ range (n+1), (-1:R)^i*((n+1).choose (i+1):R))=1 := by
    simp only [pow_succ, mul_neg_one, neg_mul, sum_neg_distrib, Nat.choose_zero_right,
      Nat.cast_one, one_mul] at alt
    linear_combination -alt
  have w (i : ℕ) (hi : i<n+1) :
      ((n:R)+1)*((-1:R)^i*(n.choose i:R)*u i) = (-1:R)^i*((n+1).choose (i+1):R) := by
    have eqn := congrArg (fun z : ℕ => (z:R)) (Nat.add_one_mul_choose_eq n i)
    push_cast at eqn
    linear_combination (-1:R)^i*u i*eqn + (-1:R)^i*((n+1).choose (i+1):R)*hu i hi
  have e : ((n:R)+1)*(∑ i ∈ range (n+1), (-1:R)^i*(n.choose i:R)*u i)=1 := by
    rw [mul_sum]
    apply Eq.trans (b := ∑ i ∈ range (n+1), (-1:R)^i*((n+1).choose (i+1):R)) _ a
    exact sum_congr rfl (fun i hi => w i (mem_range.mp hi))
  linear_combination u n*e - (∑ i ∈ range (n+1), (-1:R)^i*(n.choose i:R)*u i)*hu n (by omega)

/-- Alternating binomial transform of the reciprocal sequence. -/
theorem harmonic_transform (u : ℕ → R) (n : ℕ) (hu : ∀ i<n, ((i:R)+1)*u i=1) :
    (∑ i ∈ range n, (-1:R)^i*(n.choose (i+1):R)*u i) = h u n := by
  induction n with
  | zero => simp [h]
  | succ n ih =>
    have hu' (i : ℕ) (hi : i<n) := hu i (by omega)
    have base : (∑ i ∈ range (n+1), (-1:R)^i*(n.choose (i+1):R)*u i)=h u n := by
      rw [sum_range_succ, Nat.choose_eq_zero_of_lt (by omega : n<n+1)]
      simpa using ih hu'
    have diff := binom_change u n hu
    have eqt (i : ℕ) : (-1:R)^i*((n+1).choose (i+1):R)*u i =
        (-1:R)^i*(n.choose (i+1):R)*u i+(-1:R)^i*(n.choose i:R)*u i := by
      rw [Nat.choose_succ_succ]; push_cast; ring
    simp_rw [eqt]
    rw [sum_add_distrib,base,diff]
    exact (sum_range_succ _ _).symm

end A362728.HeightTwo.HarmonicLift

end

/- heightthree.digits.WeightFour -/
section

open Finset

namespace A362728.HeightThree.Digits
namespace PrivDigitsWeightfour
end PrivDigitsWeightfour
open PrivDigitsWeightfour

variable {R : Type*} [CommRing R]

def recipProd (z : R) (u : ℕ → R) (t : ℕ) : R := ∏ i ∈ range t, (1+z*u i)

def tail (u : ℕ → R) (t n : ℕ) : R := ∏ i ∈ range n, u (t+i)

private theorem PrivDigitsWeightfour.tail_shift (u : ℕ → R) (t n : ℕ) :
    tail u t (n+1)=u t*tail u (t+1) n := by
  unfold tail
  rw [prod_range_succ']
  simp [Nat.add_comm, Nat.add_left_comm, mul_comm]

private theorem PrivDigitsWeightfour.alt_step (v : ℕ → R) (n : ℕ) :
    (∑ k ∈ range (n+2), (-1:R)^k*((n+1).choose k:R)*v k) =
    (∑ k ∈ range (n+1), (-1:R)^k*(n.choose k:R)*v k) -
    (∑ k ∈ range (n+1), (-1:R)^k*(n.choose k:R)*v (k+1)) := by
  rw [sum_range_succ' (n := n+1)]
  simp only [Nat.choose_succ_succ, Nat.cast_add, pow_succ, mul_neg_one,
    neg_mul, add_mul, mul_add, Nat.choose_zero_right,
    Nat.cast_one, pow_zero, one_mul]
  have h : (∑ k ∈ range (n+1), (-1:R)^k*(n.choose (k+1):R)*v (k+1)) =
       ∑ k ∈ range n, (-1:R)^k*(n.choose (k+1):R)*v (k+1) := by
    rw [sum_range_succ]; simp
  rw [sum_range_succ' (f := fun k => (-1:R)^k*(n.choose k:R)*v k) (n := n)]
  simp only [sum_neg_distrib, sum_add_distrib, pow_succ, mul_neg_one, neg_mul,
    pow_zero, Nat.choose_zero_right, Nat.cast_one, one_mul] at *
  linear_combination -h

/-- Finite-difference proof of Chu--Vandermonde, valid over rings in which
the indicated positive integers are invertible. -/
theorem alt_prefix (z : R) (u : ℕ → R) (t n : ℕ)
    (hu : ∀ i<t+n+1, ((i:R)+1)*u i=1) :
    (∑ k ∈ range (n+1), (-1:R)^k*(n.choose k:R)* (recipProd z u (t+k)*u (t+k))) =
    recipProd z u t * tail u t (n+1) * (∏ i ∈ range n, ((i:R)+1-z)) := by
  induction n generalizing t with
  | zero => simp [tail]
  | succ n ih =>
    rw [alt_step]
    have h0 := ih t (fun i hi => hu i (by omega))
    have h1 := ih (t+1) (fun i hi => hu i (by omega))
    have hshift : (∑ k ∈ range (n+1), (-1:R)^k*(n.choose k:R)*(recipProd z u (t+(k+1))*u (t+(k+1)))) =
       ∑ k ∈ range (n+1), (-1:R)^k*(n.choose k:R)*(recipProd z u (t+1+k)*u (t+1+k)) := by
      apply sum_congr rfl
      intro k _
      rw [show t+(k+1)=t+1+k by omega]
    rw [hshift]
    rw [h0,h1,prod_range_succ]
    have hfirst := tail_shift u t (n+1)
    have hlast : tail u t (n+2)=tail u t (n+1)*u (t+n+1) := by
      simp [tail, prod_range_succ, Nat.add_assoc]
    have hnext : recipProd z u (t+1) = recipProd z u t*(1+z*u t) := by
      simp only [recipProd,prod_range_succ]
    rw [hnext]
    have he : tail u t (n+1) = tail u t (n+2)*((t:R)+(n:R)+2) := by
      rw [hlast]
      have hr := hu (t+n+1) (by omega)
      push_cast at hr
      linear_combination -(tail u t (n+1))*hr
    have hs : tail u (t+1) (n+1)=tail u t (n+2)*((t:R)+1) := by
      rw [hfirst]
      linear_combination -(tail u (t+1) (n+1))*hu t (by omega)
    rw [he,hs]
    linear_combination -(recipProd z u t * tail u t (n+2) *
        (∏ i ∈ range n, ((i:R)+1-z)) * z) * hu t (by omega)

private lemma PrivDigitsWeightfour.inverse_factor (z : R) (u : ℕ → R) (n : ℕ)
    (hu : ∀ i<n, ((i:R)+1)*u i=1) :
    tail u 0 n * (∏ i ∈ range n, ((i:R)+1-z)) = recipProd (-z) u n := by
  unfold tail recipProd
  rw [←prod_mul_distrib]
  refine prod_congr rfl fun i hi => ?_
  simp only [Nat.zero_add]
  linear_combination hu i (mem_range.mp hi)

def altWeighted (z : R) (u : ℕ → R) (n : ℕ) : R :=
    ∑ k ∈ range n, (-1:R)^k*(n.choose (k+1):R)*recipProd z u k * u k

theorem weighted_prefix (z : R) (u : ℕ → R) (n : ℕ)
    (hu : ∀ i<n, ((i:R)+1)*u i=1) :
    altWeighted z u n = ∑ k ∈ range n, u k*recipProd (-z) u k := by
  induction n with
  | zero => simp [altWeighted]
  | succ n ih =>
    have ih' := ih (fun i hi => hu i (by omega))
    have h := alt_prefix z u 0 n (by simpa using hu)
    simp only [Nat.zero_add, recipProd, range_zero, prod_empty, one_mul] at h
    have ht : tail u 0 (n+1) = tail u 0 n*u n := by simp [tail,prod_range_succ]
    rw [ht] at h
    have hfactor := inverse_factor z u n (fun i hi => hu i (by omega))
    unfold altWeighted at *
    have horig : (∑ k ∈ range (n+1), (-1:R)^k*(n.choose (k+1):R)*recipProd z u k *u k) =
      ∑ k ∈ range n, (-1:R)^k*(n.choose (k+1):R)*recipProd z u k *u k := by
      rw [sum_range_succ]; simp
    rw [sum_range_succ (f := fun k => u k*recipProd (-z) u k)]
    simp_rw [Nat.choose_succ_succ, Nat.cast_add, mul_add, add_mul, sum_add_distrib]
    rw [horig,ih']
    rw [← hfactor]
    simp only [recipProd]
    simp only [←mul_assoc] at h
    linear_combination h

/-- Summing Chu--Vandermonde once with reciprocal weights. -/
theorem double_weighted_prefix (z : R) (u : ℕ → R) (n : ℕ)
    (hu : ∀ i<n, ((i:R)+1)*u i=1) :
    (∑ k ∈ range n, (-1:R)^k*(n.choose (k+1):R)*recipProd z u k * (u k)^2) =
      ∑ m ∈ range n, u m*(∑ k ∈ range (m+1), u k*recipProd (-z) u k) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have ih' := ih (fun i hi => hu i (by omega))
    have horig : (∑ k ∈ range (n+1), (-1:R)^k*(n.choose (k+1):R)*recipProd z u k *(u k)^2) =
      ∑ k ∈ range n, (-1:R)^k*(n.choose (k+1):R)*recipProd z u k *(u k)^2 := by
      rw [sum_range_succ]; simp
    rw [sum_range_succ (f := fun m => u m*(∑ k ∈ range (m+1), u k*recipProd (-z) u k))]
    rw [←weighted_prefix z u (n+1) hu]
    simp_rw [Nat.choose_succ_succ, Nat.cast_add, mul_add, add_mul, sum_add_distrib]
    rw [horig,ih']
    unfold altWeighted
    rw [mul_sum]
    have hw (k : ℕ) (hk : k<n+1) :
        (n.choose k:R) *u k = ((n+1).choose (k+1):R)*u n := by
      have hc := congrArg (fun v : ℕ => (v:R)) (Nat.add_one_mul_choose_eq n k)
      push_cast at hc
      linear_combination u n*u k*hc - (n.choose k:R)*u k*hu n (by omega) +
        ((n+1).choose (k+1):R)*u n*hu k hk
    have eqn : (∑ k ∈ range (n+1), (-1:R)^k*(n.choose k:R)*recipProd z u k*(u k)^2) =
        ∑ k ∈ range (n+1), u n*((-1:R)^k*((n+1).choose (k+1):R)*recipProd z u k*u k) := by
      apply sum_congr rfl
      intro k hk
      linear_combination (-1:R)^k*recipProd z u k*u k*hw k (mem_range.mp hk)
    linear_combination eqn

open A362728.HeightTwo.HarmonicLift
open Polynomial

def e4 (u : ℕ → R) (n : ℕ) : R := ∑ i ∈ range n, u i*e3 u i
def h112 (u : ℕ → R) (n : ℕ) : R := ∑ i ∈ range n, (u i)^2*e2 u i
def hxy (u : ℕ → R) (x y n : ℕ) : R := ∑ i ∈ range n, (u i)^y*S u x i

private theorem PrivDigitsWeightfour.prod_coeff (a : R) (u : ℕ → R) (n : ℕ) :
    let P := recipProd (X*C a) (fun i => C (u i)) n
    P.coeff 0 = 1 ∧ P.coeff 1 = a*h u n ∧ P.coeff 2 = a^2*e2 u n := by
  induction n with
  | zero => simp [recipProd,h,e2,coeff_one]
  | succ n ih =>
    obtain ⟨h0,h1,h2⟩ := ih
    have hr : recipProd (X*C a) (fun i => C (u i)) (n+1) =
        recipProd (X*C a) (fun i => C (u i)) n +
        (recipProd (X*C a) (fun i => C (u i)) n * X) * C (a*u n) := by
      unfold recipProd
      rw [prod_range_succ,map_mul]
      ring
    dsimp only
    rw [hr]
    simp only [coeff_add,coeff_mul_C,coeff_mul_X_zero,coeff_mul_X,zero_mul,add_zero,h0,h1,h2]
    rw [show h u (n+1)=h u n+u n from sum_range_succ _ _,
        show e2 u (n+1)=e2 u n+u n*h u n from sum_range_succ _ _]
    constructor
    · trivial
    · constructor <;> ring

theorem harmonic_duality (u : ℕ → R) (n : ℕ)
    (hu : ∀ i<n, ((i:R)+1)*u i=1)
    (hn : ∀ i<n, (-1:R)^i*(n.choose (i+1):R) = -1) :
    2*h112 u n = -e4 u n := by
  let v (i : ℕ) : R[X] := C (u i)
  have hv (i : ℕ) (hi : i<n) : ((i:R[X])+1)*v i=1 := by
    simpa [v] using congrArg (C : R → R[X]) (hu i hi)
  have hp (i : ℕ) (hi : i<n) : (-1:R[X])^i*(n.choose (i+1):R[X]) = -1 := by
    simpa using congrArg (C : R → R[X]) (hn i hi)
  have T := double_weighted_prefix X v n hv
  have L (i : ℕ) (hi : i∈range n) :
      (-1:R[X])^i*(n.choose (i+1):R[X])*recipProd X v i*(v i)^2 =
       -(recipProd X v i * C ((u i)^2)) := by
    rw [hp i (mem_range.mp hi),neg_one_mul,map_pow]; simp [v]
  rw [sum_congr rfl L] at T
  have T' := congrArg (fun x : R[X] => x.coeff 2) T
  simp only [finsetSum_coeff,coeff_neg,coeff_mul_C,v,coeff_C_mul] at T'
  have plus (k : ℕ) : (recipProd X (fun i => C (u i)) k).coeff 2 = e2 u k := by
    simpa using (prod_coeff (1:R) u k).2.2
  have minus (k : ℕ) : (recipProd (-X) (fun i => C (u i)) k).coeff 2 = e2 u k := by
    simpa using (prod_coeff (-1:R) u k).2.2
  simp_rw [plus,minus] at T'
  change (∑ i ∈ range n, -(e2 u i*(u i)^2)) =
     ∑ m ∈ range n, u m*(∑ i ∈ range (m+1), u i*e2 u i) at T'
  simp_rw [sum_range_succ (f := fun i => u i*e2 u i), mul_add, sum_add_distrib] at T'
  change (∑ i ∈ range n, -(e2 u i*(u i)^2)) = e4 u n +
     ∑ m ∈ range n, u m*(u m*e2 u m) at T'
  simp_rw [←mul_assoc,←sq, mul_comm (e2 u _) _, sum_neg_distrib] at T'
  change -h112 u n=e4 u n+h112 u n at T'
  linear_combination -T'

theorem newton4 (u : ℕ → R) (n : ℕ) :
    24*e4 u n=(h u n)^4 - 6*(h u n)^2*S u 2 n + 3*(S u 2 n)^2 +
        8*h u n*S u 3 n - 6*S u 4 n := by
  induction n with
  | zero => simp [e4,h,S]
  | succ n ih =>
    rw [show h u (n+1)=h u n+u n from sum_range_succ _ _,
      show e4 u (n+1)=e4 u n + u n*e3 u n from sum_range_succ _ _]
    simp_rw [show ∀ d, S u d (n+1)= S u d n + (u n)^d from fun _ => sum_range_succ _ _]
    linear_combination ih - 4*u n*(newton u n).2

def unitRecip (p i : ℕ) : ZMod p := ((i:ZMod p)+1)⁻¹

theorem sum_powers {p : ℕ} [pp : Fact p.Prime] (s : ℕ) (hs : 0<s) (hlt : s<p-1) :
    S (unitRecip p) s (p-1) = 0 := by
  let f := fun x : ZMod p => x⁻¹ ^ s
  have hr : (∑ i ∈ range p, f (i:ZMod p)) = ∑ x : ZMod p, f x := by
    rw [← Fin.sum_univ_eq_sum_range]
    have h' (i : Fin p) : (i.val : ZMod p)=ZMod.finEquiv p i := by
      cases p with
      | zero => exact (pp.out.ne_zero rfl).elim
      | succ _ => exact Fin.ext (Nat.mod_eq_of_lt i.isLt)
    simp_rw [h']
    exact (ZMod.finEquiv p).toEquiv.sum_comp f
  let I : ZMod p ≃ ZMod p := ⟨fun x => x⁻¹, fun x => x⁻¹, inv_inv, inv_inv⟩
  have hcut : (∑ i ∈ range ((p-1)+1), f (i:ZMod p))=0 := by
    rw [show p-1+1=p by omega, hr, show (∑ x, f x) = ∑ x : ZMod p, x^s from I.sum_comp _, 
      FiniteField.sum_pow_lt_card_sub_one _ _ (by simpa using hlt)]
  rw [sum_range_succ'] at hcut
  simpa [S,f,unitRecip, zero_pow hs.ne'] using hcut

theorem h112_vanish {p : ℕ} [pp : Fact p.Prime] (hp : 7≤p) :
    h112 (unitRecip p) (p-1) = 0 := by
  let u := unitRecip p
  let n := p-1
  have hu (i : ℕ) (hi : i<n) : ((i:ZMod p)+1)*u i=1 := by
    have hx : ((i+1:ℕ):ZMod p)≠0 :=
      (mt (ZMod.natCast_eq_zero_iff _ _).mp) (Nat.not_dvd_of_pos_of_lt (by omega) (by dsimp [n] at hi; omega))
    simpa [u,unitRecip] using mul_inv_cancel₀ hx
  have hchoose (i : ℕ) (hi : i≤n) : (-1:ZMod p)^i*(n.choose i:ZMod p)=1 := by
    induction i with
    | zero => simp
    | succ i ih =>
      have hui := hu i (by omega)
      have a := congrArg (fun j : ℕ => (j:ZMod p)) (Nat.choose_succ_right_eq n i)
      push_cast [Nat.cast_sub (by omega : i≤n)] at a
      have hn : (n:ZMod p) = -1 := by simp [n,Nat.cast_sub (by omega : 1≤p)]
      rw [hn] at a
      rw [pow_succ]
      linear_combination -(-1:ZMod p)^i*u i*a +
        (-1:ZMod p)^i*((n.choose i:ZMod p)+(n.choose (i+1):ZMod p))*hui + ih (by omega)
  have hd := harmonic_duality u n hu (fun i hi => by
    have c := hchoose (i+1) (by omega)
    rw [pow_succ] at c
    linear_combination -c)
  have h1 : h u n=0 := by simpa [S,h] using sum_powers (p:=p) 1 (by omega) (by omega)
  have h2 := sum_powers (p:=p) 2 (by omega) (by omega)
  have h3 := sum_powers (p:=p) 3 (by omega) (by omega)
  have h4 := sum_powers (p:=p) 4 (by omega) (by omega)
  have hn4 := newton4 u n
  change 24*e4 u n=(h u n)^4 - 6*(h u n)^2*S u 2 n + 3*(S u 2 n)^2 +
        8*h u n*S u 3 n - 6*S u 4 n at hn4
  dsimp only [u,n] at *
  rw [h1,h2,h3,h4] at hn4
  have h2u : (2:ZMod p) ≠ 0 := by
    exact_mod_cast (mt (ZMod.natCast_eq_zero_iff 2 p).mp) (Nat.not_dvd_of_pos_of_lt (by decide) (by omega))
  have h3u : (3:ZMod p) ≠ 0 := by
    exact_mod_cast (mt (ZMod.natCast_eq_zero_iff 3 p).mp) (Nat.not_dvd_of_pos_of_lt (by decide) (by omega))
  have h24u : (24:ZMod p)≠0 := by
    rw [show (24:ZMod p)=2^3*3 by ring]; exact mul_ne_zero (pow_ne_zero _ h2u) h3u
  have he4 := (mul_eq_zero.mp (show 24*e4 (unitRecip p) (p-1)=0 by simpa using hn4)).resolve_left h24u
  rw [he4,neg_zero] at hd
  exact (mul_eq_zero.mp hd).resolve_left h2u

private theorem PrivDigitsWeightfour.reflectSeg (u : ℕ → R) (n k x : ℕ) (hk : k≤n) :
    S (fun i => u (n-1-i)) x k + S u x (n-k) = S u x n := by
  unfold S
  have e : (∑ i ∈ range k, (u (n-1-i))^x) =
          ∑ i ∈ range k, (u (n-k+i))^x := by
    rw [←sum_range_reflect (fun i => (u (n-k+i))^x) k]
    apply sum_congr rfl
    intro i hi
    have hlt := mem_range.mp hi
    rw [show n-k+(k-1-i)=n-1-i by omega]
  rw [e,add_comm,←sum_range_add,Nat.sub_add_cancel hk]

theorem negRecip {p : ℕ} [pp : Fact p.Prime] (hp : 7≤p) (i : ℕ) (hi : i<p-1) :
    unitRecip p (p-1-1-i) = -unitRecip p i := by
  unfold unitRecip
  rw [Nat.cast_sub (by omega : i≤p-1-1),Nat.cast_sub (by omega : 1≤p-1),
    Nat.cast_sub (by omega : 1≤p),ZMod.natCast_self,Nat.cast_one]
  rw [show (0:ZMod p)-1-1-i+1= -((i:ZMod p)+1) by ring,inv_neg]

theorem hxy_even {p : ℕ} [Fact p.Prime] (hp : 7≤p) (x y : ℕ) (hxy4 : x+y=4)
    (hx : 0<x) (hy : 0<y) : hxy (unitRecip p) x y (p-1)=0 := by
  let n := p-1
  let u := unitRecip p
  let v := fun i => u (n-1-i)
  have hv (i : ℕ) (hi : i<n) : v i= -u i := negRecip hp i hi
  have sx := sum_powers (p:=p) x hx (by omega)
  have s4 := sum_powers (p:=p) 4 (by omega) (by omega)
  have hpow (k : ℕ) (hk : k≤n) : S v x k = (-1:ZMod p)^x * S u x k := by
    unfold S
    rw [mul_sum]
    apply sum_congr rfl
    intro i hi
    rw [hv i (lt_of_lt_of_le (mem_range.mp hi) hk),neg_eq_neg_one_mul, mul_pow]
  have evenTerm (i : ℕ) (hi : i∈range n) :
      (v i)^y * S v x i = (u i)^y*S u x i := by
    rw [hpow i (Nat.le_of_lt (mem_range.mp hi)),hv i (mem_range.mp hi),neg_eq_neg_one_mul, mul_pow]
    have hsign : (-1:ZMod p)^x * (-1:ZMod p)^y=1 := by rw [←pow_add,hxy4]; norm_num
    linear_combination (u i)^y*S u x i*hsign
  have E := sum_congr rfl evenTerm
  have per (i : ℕ) (hi : i∈range n) : (v i)^y*S v x i =
       -((u (n-1-i))^y*(S u x (n-1-i) + (u (n-1-i))^x)) := by
    have hlt := mem_range.mp hi
    have h := reflectSeg u n i x (by omega)
    rw [show n-i=(n-1-i)+1 by omega,show S u x (n-1-i+1)= S u x (n-1-i)+(u (n-1-i))^x from sum_range_succ _ _,sx] at h
    linear_combination (u (n-1-i))^y * h
  have P := sum_congr rfl per
  rw [sum_range_reflect (fun i => -(u i ^ y * (S u x i + u i ^ x))) n] at P
  rw [E] at P
  simp_rw [mul_add,sum_neg_distrib,sum_add_distrib,←pow_add,show y+x=4 by omega] at P
  change hxy u x y n = -(hxy u x y n + S u 4 n) at P
  rw [s4,add_zero] at P
  have h2 : (2:ZMod p)≠0 := by
    exact_mod_cast (mt (ZMod.natCast_eq_zero_iff 2 p).mp) (Nat.not_dvd_of_pos_of_lt (by decide) (by omega))
  have ht : 2*hxy u x y n=0 := by linear_combination P
  exact (mul_eq_zero.mp ht).resolve_left h2

end A362728.HeightThree.Digits

end

/- heightthree.digits.HarmonicFive -/
section

open Finset A362728.HeightTwo.HarmonicLift

namespace A362728.HeightThree.Digits
namespace PrivDigitsHarmonicfive
end PrivDigitsHarmonicfive
open PrivDigitsHarmonicfive

variable {R : Type*} [CommRing R]

abbrev R5 (p : ℕ) := ZMod (p^5)
def U5 (p i : ℕ) : R5 p := ((i:R5 p)+1)⁻¹

def red5 (p : ℕ) : R5 p →+* ZMod p := ZMod.castHom (dvd_pow_self p (by decide)) _

theorem U5_unit {p : ℕ} (hp : p.Prime) {i : ℕ} (hi : 0 < i) (hip : i < p) :
    IsUnit (i:R5 p) := (ZMod.isUnit_natCast_iff_not_dvd_pow hp (by decide : 0<5)).mpr
      (Nat.not_dvd_of_pos_of_lt hi hip)

theorem U5_inv {p : ℕ} [Fact p.Prime] {i : ℕ} (hi : i<p-1) :
    ((i:R5 p)+1)*U5 p i=1 := by
  have h := U5_unit (Fact.out : p.Prime) (Nat.succ_pos i) (show i+1<p by omega)
  simpa only [Nat.cast_succ,U5] using ZMod.mul_inv_of_unit _ h

theorem red5_inv {p : ℕ} [Fact p.Prime] {i : ℕ} (hi : i<p-1) :
    red5 p (U5 p i) = unitRecip p i := by
  have e := congrArg (red5 p) (U5_inv hi)
  simp only [map_mul,map_add,map_natCast,map_one] at e
  exact eq_inv_of_mul_eq_one_left (by simpa only [mul_comm] using e)

theorem lift5_zero {p : ℕ} {a : R5 p} (ha : red5 p a = 0) :
    (p:R5 p)^4 * a=0 := by
  obtain ⟨c,rfl⟩ := ZMod.intCast_surjective a
  simp only [map_intCast] at ha
  obtain ⟨k,hk⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp ha
  rw [hk,Int.cast_mul,Int.cast_natCast]
  have hz : (p:R5 p)^5=0 := by rw [←Nat.cast_pow,ZMod.natCast_self]
  linear_combination (k:R5 p)*hz

theorem red5_moments {p : ℕ} [Fact p.Prime] {k : ℕ} (hk : k≤p-1) :
    (∀ j, red5 p (S (U5 p) j k) = S (unitRecip p) j k) ∧
    red5 p (h (U5 p) k)=h (unitRecip p) k ∧
    red5 p (e2 (U5 p) k)=e2 (unitRecip p) k ∧
    red5 p (e3 (U5 p) k)=e3 (unitRecip p) k ∧
    red5 p (e4 (U5 p) k)=e4 (unitRecip p) k ∧
    red5 p (h112 (U5 p) k)=h112 (unitRecip p) k := by
  induction k with
  | zero => simp [S,h,e2,e3,e4,h112]
  | succ k ih =>
    obtain ⟨d,a,b,c,e,f⟩ := ih (by omega)
    have hc := red5_inv (p:=p) (i:=k) (by omega)
    simp only [show ∀ (u : ℕ → R5 p) j, S u j (k+1)=S u j k+(u k)^j from fun _ _ => sum_range_succ _ _,
      show ∀ (u : ℕ → ZMod p) j, S u j (k+1)=S u j k+(u k)^j from fun _ _ => sum_range_succ _ _,
      show ∀ (u : ℕ → R5 p), h u (k+1)= h u k+u k from fun _ => sum_range_succ _ _,
      show ∀ (u : ℕ → ZMod p), h u (k+1)= h u k+u k from fun _ => sum_range_succ _ _,
      show ∀ (u : ℕ → R5 p), e2 u (k+1)=e2 u k+u k*h u k from fun _ => sum_range_succ _ _,
      show ∀ (u : ℕ → ZMod p), e2 u (k+1)=e2 u k+u k*h u k from fun _ => sum_range_succ _ _,
      show ∀ (u : ℕ → R5 p), e3 u (k+1)=e3 u k+u k*e2 u k from fun _ => sum_range_succ _ _,
      show ∀ (u : ℕ → ZMod p), e3 u (k+1)=e3 u k+u k*e2 u k from fun _ => sum_range_succ _ _,
      show ∀ (u : ℕ → R5 p), e4 u (k+1)=e4 u k+u k*e3 u k from fun _ => sum_range_succ _ _,
      show ∀ (u : ℕ → ZMod p), e4 u (k+1)=e4 u k+u k*e3 u k from fun _ => sum_range_succ _ _,
      show ∀ (u : ℕ → R5 p), h112 u (k+1)=h112 u k+(u k)^2*e2 u k from fun _ => sum_range_succ _ _,
      show ∀ (u : ℕ → ZMod p), h112 u (k+1)=h112 u k+(u k)^2*e2 u k from fun _ => sum_range_succ _ _,
      map_add,map_pow,map_mul,d,a,b,c,e,f,hc,and_self]
    exact ⟨fun _ => trivial,trivial⟩

private theorem PrivDigitsHarmonicfive.signed4 (z : R) (hz : z^5=0) (u P : ℕ → R) (n : ℕ) (h0 : P 0=1)
    (hr : ∀ i<n, P (i+1)=P i*(1-z*u i)) :
    z*P n = z-z^2*h u n+z^3*e2 u n-z^4*e3 u n := by
  induction n with
  | zero => simp [h0,h,e2,e3]
  | succ n ih =>
    rw [hr n (by omega),←mul_assoc,ih (fun i hi => hr i (by omega))]
    rw [show h u (n+1)=h u n+u n from sum_range_succ _ _,
      show e2 u (n+1)=e2 u n+u n*h u n from sum_range_succ _ _,
      show e3 u (n+1)=e3 u n+u n*e2 u n from sum_range_succ _ _]
    linear_combination u n*e3 u n*hz

private theorem PrivDigitsHarmonicfive.expand4 (z : R) (hz : z^5=0) (u P : ℕ → R) (n : ℕ)
    (h0 : P 0=1) (hr : ∀ i<n, P (i+1)=P i*(1-z*u i))
    (ht : (∑ i ∈ range n, -P (i+1)*u i)=h u n) :
    2*z*h u n=z^2*(e2 u n+S u 2 n)-z^3*(e3 u n+b u n)+z^4*(e4 u n+h112 u n) := by
  have t (i : ℕ) (hi : i<n) : z*(-P (i+1)*u i) =
      -z*u i + z^2*(u i*h u i+(u i)^2) - z^3*(u i*e2 u i+(u i)^2*h u i) +
        z^4*(u i*e3 u i+(u i)^2*e2 u i) := by
    have e := signed4 z hz u P (i+1) h0 (fun j hj => hr j (by omega))
    rw [show h u (i+1)=h u i+u i from sum_range_succ _ _,
      show e2 u (i+1)=e2 u i+u i*h u i from sum_range_succ _ _,
      show e3 u (i+1)=e3 u i+u i*e2 u i from sum_range_succ _ _] at e
    linear_combination -u i*e
  have eqn := sum_congr rfl (fun i hi => t i (mem_range.mp hi))
  rw [←mul_sum,ht,sum_add_distrib,sum_sub_distrib,sum_add_distrib,←mul_sum,←mul_sum,←mul_sum,
    ←mul_sum,sum_add_distrib,sum_add_distrib,sum_add_distrib] at eqn
  change z*h u n = -z*h u n + z^2*(e2 u n+S u 2 n)-z^3*(e3 u n+b u n)+z^4*(e4 u n+h112 u n) at eqn
  linear_combination eqn

private theorem PrivDigitsHarmonicfive.pair4 (z u v : R) (hz : z^5=0) (eqn : u+v=z*u*v) :
    z*v = -z*u-z^2*u^2-z^3*u^3-z^4*u^4 ∧
    z^3*v^3 = -z^3*u^3-3*z^4*u^4 := by
  constructor
  · linear_combination (z+z^2*u+z^3*u^2+z^4*u^3)*eqn + u^4*v*hz
  · linear_combination (z^3*(v^2-u*v+u^2)+z^4*u*(v^2-2*u*v+3*u^2))*eqn +
        u^2*v*(v^2-2*u*v+3*u^2)*hz

theorem fourth_data5 {p : ℕ} [Fact p.Prime] (hp : 7≤p) :
    (p:R5 p)^4*S (U5 p) 4 (p-1)=0 ∧
    (p:R5 p)^4*e4 (U5 p) (p-1)=0 ∧
    (p:R5 p)^4*h112 (U5 p) (p-1)=0 ∧
    (∀ x y : ℕ, 0<x → 0<y → x+y=4 → (p:R5 p)^4*hxy (U5 p) x y (p-1)=0) ∧
    (p:R5 p)^4*S (U5 p) 2 (p-1)=0 := by
  obtain ⟨rs,_,_,_,re,rt⟩ := red5_moments (p:=p) (le_refl _)
  have s1 : h (unitRecip p) (p-1)=0 := by simpa [S,h] using sum_powers (p:=p) 1 (by omega) (by omega)
  have s2 := sum_powers (p:=p) 2 (by omega) (by omega)
  have s3 := sum_powers (p:=p) 3 (by omega) (by omega)
  have s4 := sum_powers (p:=p) 4 (by omega) (by omega)
  have ue (k : ℕ) (hk : 0<k) (hkp : k<p) : (k:ZMod p)≠0 :=
    mt (ZMod.natCast_eq_zero_iff _ _).mp (Nat.not_dvd_of_pos_of_lt hk hkp)
  have he := newton4 (unitRecip p) (p-1)
  rw [s1,s2,s3,s4] at he
  have hu : (24:ZMod p)≠0 := by
    rw [show (24:ZMod p)=2^3*3 by ring]
    exact mul_ne_zero (pow_ne_zero _ (ue 2 (by omega) (by omega))) (ue 3 (by omega) (by omega))
  have he0 : e4 (unitRecip p) (p-1)=0 :=
    (mul_eq_zero.mp (show 24*e4 (unitRecip p) (p-1)=0 by simpa using he)).resolve_left hu
  refine ⟨lift5_zero ((rs 4).trans s4), lift5_zero (re.trans he0), lift5_zero (rt.trans (h112_vanish hp)),
    ?_, lift5_zero ((rs 2).trans s2)⟩
  intro x y hx hy hs
  apply lift5_zero
  rw [←hxy_even hp x y hs hx hy]
  unfold hxy
  rw [map_sum]
  apply sum_congr rfl
  intro i hi
  simp only [map_mul,map_pow,red5_inv (mem_range.mp hi),
    (red5_moments (Nat.le_of_lt (mem_range.mp hi))).1]

theorem harmonic_data5 {p : ℕ} [Fact p.Prime] (hp : 7≤p) :
    (p:R5 p)^3*S (U5 p) 3 (p-1)=0 ∧
    3*(p:R5 p)^2*S (U5 p) 2 (p-1)=2*(p:R5 p)^3*b (U5 p) (p-1) ∧
    3*(p:R5 p)*h (U5 p) (p-1) = -(p:R5 p)^3*b (U5 p) (p-1) ∧
    2*(p:R5 p)^2*e2 (U5 p) (p-1)= -(p:R5 p)^2*S (U5 p) 2 (p-1) ∧
    (p:R5 p)^3*e3 (U5 p) (p-1)=0 := by
  let z : R5 p := p
  let n := p-1
  let u := U5 p
  have hz : z^5=0 := by dsimp [z]; rw [←Nat.cast_pow]; exact ZMod.natCast_self _
  have hu (i : ℕ) (hi : i<n) : ((i:R5 p)+1)*u i=1 := U5_inv hi
  have hu2 : IsUnit (2:R5 p) := U5_unit (Fact.out : p.Prime) (by decide : 0<2) (by omega : 2<p)
  have hu6 : IsUnit (6:R5 p) := U5_unit (Fact.out : p.Prime) (by decide : 0<6) (by omega : 6<p)
  obtain ⟨s4,e4',t4,_,s2'⟩ := fourth_data5 hp
  have pairs (i : ℕ) (hi : i<n) :
      z*u (n-1-i)= -z*u i-z^2*(u i)^2-z^3*(u i)^3-z^4*(u i)^4 ∧
      z^3*(u (n-1-i))^3= -z^3*(u i)^3-3*z^4*(u i)^4 := by
    have a := hu i hi
    have b' := hu (n-1-i) (by dsimp [n] at *; omega)
    have cx : ((n-1-i:ℕ):R5 p)+1 = z-((i:R5 p)+1) := by
      dsimp only [n,z]; dsimp only [n] at hi
      rw [Nat.cast_sub (by omega : i≤p-1-1),Nat.cast_sub (by omega : 1≤p-1),
        Nat.cast_sub (by omega : 1≤p),Nat.cast_one]
      ring
    rw [cx] at b'
    apply pair4 z _ _ hz
    linear_combination -u i*b' - u (n-1-i)*a
  have sr := sum_congr rfl (fun i hi => (pairs i (mem_range.mp hi)).2)
  have pr := sum_congr rfl (fun i hi => (pairs i (mem_range.mp hi)).1)
  simp only [←mul_sum, sum_sub_distrib] at sr pr
  rw [sum_range_reflect (fun i => (u i)^3) n] at sr
  rw [sum_range_reflect u n] at pr
  change z^3*S u 3 n= -z^3*S u 3 n - 3*z^4*S u 4 n at sr
  change z*h u n= -z*h u n-z^2*S u 2 n-z^3*S u 3 n-z^4*S u 4 n at pr
  change z^4*S u 4 n=0 at s4
  change z^4*S u 2 n=0 at s2'
  change z^4*e4 u n=0 at e4'
  change z^4*h112 u n=0 at t4
  have s3 : z^3*S u 3 n=0 := by
    apply hu2.mul_left_cancel
    rw [mul_zero]
    linear_combination sr-3*s4
  have pr' : 2*z*h u n = -z^2*S u 2 n := by linear_combination pr-s3-s4
  let P (i : ℕ) : R5 p := (-1)^i*(n.choose i:R5 p)
  have step (i : ℕ) (hi : i<n) : P (i+1)=P i*(1-z*u i) := by
    have a := congrArg (fun j : ℕ => (j:R5 p)) (Nat.choose_succ_right_eq n i)
    push_cast [Nat.cast_sub (Nat.le_of_lt hi)] at a
    have hn : (n:R5 p)=z-1 := by simp [n,z,Nat.cast_sub (by omega : 1≤p)]
    rw [hn] at a
    have un : ((i:R5 p)+1)*u i=1 := hu i hi
    simp only [P,pow_succ]
    linear_combination -(-1:R5 p)^i*u i*a + (-1:R5 p)^i*(((n.choose i:R5 p))+((n.choose (i+1):R5 p)))*un
  have tr := harmonic_transform u n (fun i hi => hu i hi)
  have ht : (∑ i ∈ range n, -P (i+1)*u i)=h u n := by
    simpa only [P,pow_succ,mul_neg_one,neg_mul,neg_neg] using tr
  have tx := expand4 z hz u P n (by simp [P]) step ht
  obtain ⟨n2,n3⟩ := newton u n
  have prod0 : z^3*h u n*S u 2 n = 0 := by
    apply hu2.mul_left_cancel
    rw [mul_zero]
    linear_combination z^2*S u 2 n*pr' - S u 2 n*s2'
  have square0 : z^2*(h u n)^2 = 0 := by
    apply hu2.mul_left_cancel
    rw [mul_zero]
    linear_combination z*h u n*pr' - prod0
  have en3 : z^3*e3 u n=0 := by
    apply hu6.mul_left_cancel
    rw [mul_zero]
    linear_combination -z^3*n3 + z*h u n*square0 - 3*prod0 + 2*s3
  have en2 : 2*z^2*e2 u n = -z^2*S u 2 n := by
    linear_combination square0-z^2*n2
  have res : 3*z^2*S u 2 n=2*z^3*b u n := by
    linear_combination -2*tx+2*pr'-en2+2*en3-2*e4'-2*t4
  refine ⟨s3,res,?_,en2,en3⟩
  change 3*z*h u n = -z^3*b u n
  apply hu2.mul_left_cancel
  linear_combination 3*pr'-res

end A362728.HeightThree.Digits

end

/- base.AperyBridge -/
section

open Finset OMA.S_oeis_a362728

namespace A362728
namespace PrivBaseAperybridge
end PrivBaseAperybridge
open PrivBaseAperybridge

/-- The Apéry numbers for ζ(2). -/
def aperyZetaTwo (n : ℕ) : ℕ :=
  ∑ j ∈ range (n + 1), n.choose j ^ 2 * (n + j).choose j

private def PrivBaseAperybridge.mixed (m j : ℕ) : ℕ :=
  m.choose j * (m + 1).choose j * (m + j + 1).choose j

private def PrivBaseAperybridge.ordinary (n j : ℕ) : ℕ :=
  n.choose j ^ 2 * (n + j).choose j

private def PrivBaseAperybridge.boundary (m j : ℕ) : ℕ :=
  m.choose j ^ 2 * (m + j + 1).choose j

private theorem PrivBaseAperybridge.bridge_step (m k : ℕ) :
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

private theorem PrivBaseAperybridge.bridge_sum (m N : ℕ) :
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

/- heighttwo.lifting.RefinedBinomial -/
section

open Finset
namespace A362728.HeightTwo.Binomial
namespace PrivLiftingRefinedbinomial
end PrivLiftingRefinedbinomial
open PrivLiftingRefinedbinomial

def block (p t : ℕ) : ℕ := ∏ r ∈ Ico 1 p, (p*t+r)
def freeFact (p m : ℕ) : ℕ := ∏ t ∈ range m, block p t

private lemma PrivLiftingRefinedbinomial.fact_split (p m : ℕ) (hp : 0 < p) :
    (p*m).factorial = p^m * m.factorial * freeFact p m := by
  induction m with
  | zero => simp [freeFact]
  | succ m ih =>
    have hb : (p*m).factorial * block p m = (p*m+(p-1)).factorial := by
      rw [← Nat.factorial_mul_ascFactorial,Nat.ascFactorial_eq_prod_range,
        block,prod_Ico_eq_prod_range]
      congr 1
      apply prod_congr rfl
      intro i _
      omega
    have h : p*(m+1)=(p*m+(p-1))+1 := by rw [Nat.mul_succ]; omega
    rw [h,Nat.factorial_succ,← hb,ih,pow_succ,Nat.factorial_succ]
    simp only [freeFact,prod_range_succ]
    rw [show p*m+(p-1)+1=p*(m+1) by omega]
    ring

theorem choose_cross (p a b : ℕ) (hp : 0 < p) :
    (p*(a+b)).choose (p*b) * (freeFact p a * freeFact p b) =
      (a+b).choose b * freeFact p (a+b) := by
  let k := p^(a+b) * a.factorial * b.factorial
  have hk : 0 < k := by dsimp [k]; positivity
  apply Nat.eq_of_mul_eq_mul_right hk
  have hf := Nat.add_choose_mul_factorial_mul_factorial (p*a) (p*b)
  rw [←Nat.mul_add,fact_split p a hp,fact_split p b hp,fact_split p (a+b) hp,
    ←Nat.add_choose_mul_factorial_mul_factorial a b,pow_add] at hf
  dsimp [k]
  rw [pow_add]
  linear_combination (norm := ring) hf

theorem shifted_cross (p a b : ℕ) (hp : 0 < p) (hab : 0 < a+b) :
    (p*(a+b)-1).choose (p*b) * (freeFact p a * freeFact p b) =
      (a+b-1).choose b * freeFact p (a+b) := by
  have hn : 0 < p*(a+b) := Nat.mul_pos hp hab
  have hlo := Nat.choose_mul_succ_eq (a+b-1) b
  have hhi := Nat.choose_mul_succ_eq (p*(a+b)-1) (p*b)
  rw [Nat.sub_add_cancel hab, Nat.add_sub_cancel_right] at hlo
  rw [Nat.sub_add_cancel hn, Nat.mul_add,Nat.add_sub_cancel_right,← Nat.mul_add] at hhi
  apply Nat.eq_of_mul_eq_mul_right hn
  calc
    _ = ((p*(a+b)-1).choose (p*b) * (p*(a+b))) * (freeFact p a * freeFact p b) := by ring
    _ = _ := by rw [hhi]
    _ = ((a+b).choose b*freeFact p (a+b))*(p*a) := by rw [←choose_cross p a b hp]; ring
    _ = _ := by
      calc
        _ = ((a+b).choose b * a)*(p*freeFact p (a+b)) := by ring
        _ = _ := by rw [←hlo]; ring

/-- Newton's identities through degree three over any commutative ring. -/
theorem product_cubic {R ι : Type*} [CommRing R] (s : Finset ι) (f : ι → R)
    (z : R) (hz : z^4=0) :
    6*(∏ i ∈ s, (1+z*f i)) =
      6+6*z*(∑ i ∈ s, f i) +
      3*z^2*((∑ i ∈ s, f i)^2-∑ i ∈ s, f i^2) +
      z^3*((∑ i ∈ s, f i)^3-3*(∑ i ∈ s, f i)*(∑ i ∈ s, f i^2)+2*∑ i ∈ s, f i^3) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp only [sum_insert ha,prod_insert ha]
    linear_combination (norm := (ring_nf; simp [hz])) (1+z*f a)*ih

end A362728.HeightTwo.Binomial

end

/- base.QuadraticAlt -/
section

/-! The telescoping identity below comes from the accepted A108628 proof at commit 5bb2ccd096. -/
namespace A362728Quad
def alternate (n : ℕ) : ℕ :=
  ∑ k ∈ Finset.range (n + 2),
    (Nat.choose (n + 1) k) ^ 2 * (if k = 0 then 0 else Nat.choose (n + k) (k - 1))

theorem a108628_key (n k : ℕ) :
    Nat.choose (n + 1) (k + 1) ^ 2 * Nat.choose (n + k + 1) k
      + Nat.choose n (k + 1) ^ 2 * Nat.choose (n + k + 2) (k + 1)
    = Nat.choose n (k + 1) * Nat.choose (n + 1) (k + 1) * Nat.choose (n + k + 2) (k + 1)
      + Nat.choose n k ^ 2 * Nat.choose (n + k + 1) k := by
  have hA : Nat.choose (n + 1) (k + 1) * (k + 1) = (n + 1) * Nat.choose n k :=
    by have := Nat.add_one_mul_choose_eq n k; linarith
  have hB : Nat.choose n (k + 1) * (k + 1) = Nat.choose n k * (n - k) := Nat.choose_succ_right_eq n k
  have hC : Nat.choose (n + k + 2) (k + 1) * (k + 1) = (n + k + 2) * Nat.choose (n + k + 1) k :=
    by have := Nat.add_one_mul_choose_eq (n + k + 1) k; linarith
  apply Nat.eq_of_mul_eq_mul_right (show 0 < (k + 1) ^ 3 by positivity)
  set A := Nat.choose (n + 1) (k + 1)
  set B := Nat.choose n (k + 1)
  set C := Nat.choose (n + k + 2) (k + 1)
  set Xc := Nat.choose n k
  set Y := Nat.choose (n + k + 1) k
  calc (A ^ 2 * Y + B ^ 2 * C) * (k + 1) ^ 3
      = (A * (k + 1)) ^ 2 * Y * (k + 1) + (B * (k + 1)) ^ 2 * (C * (k + 1)) := by ring
    _ = ((n + 1) * Xc) ^ 2 * Y * (k + 1) + (Xc * (n - k)) ^ 2 * ((n + k + 2) * Y) := by
        rw [hA, hB, hC]
    _ = (Xc * (n - k)) * ((n + 1) * Xc) * ((n + k + 2) * Y) + Xc ^ 2 * Y * (k + 1) ^ 3 := by
        rcases Nat.lt_or_ge n k with h | h
        · have : Xc = 0 := Nat.choose_eq_zero_of_lt h
          rw [this]; ring
        · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le h
          rw [show k + m - k = m by omega]
          ring
    _ = (B * (k + 1)) * (A * (k + 1)) * (C * (k + 1)) + Xc ^ 2 * Y * (k + 1) ^ 3 := by
        rw [hA, hB, hC]
    _ = (B * A * C + Xc ^ 2 * Y) * (k + 1) ^ 3 := by ring

theorem alternate_eq : ∀ n, alternate n = OMA.S_oeis_a362728.A108628 n := by
  intro n
  set u : ℕ → ℕ := fun j => Nat.choose n j ^ 2 * Nat.choose (n + j + 1) j with hu
  have tel : ∀ N : ℕ,
      (∑ j ∈ Finset.range N, Nat.choose (n + 1) (j + 1) ^ 2 * Nat.choose (n + j + 1) j) + u N
        = (∑ j ∈ Finset.range N,
            Nat.choose n (j + 1) * Nat.choose (n + 1) (j + 1) * Nat.choose (n + j + 2) (j + 1)) + u 0 := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ]
      have hk := a108628_key n N
      simp only [hu] at ih ⊢
      rw [show n + (N + 1) + 1 = n + N + 2 by ring]
      linarith
  have h1 := tel (n + 1)
  have hu1 : u (n + 1) = 0 := by simp [hu]
  have hu0 : u 0 = 1 := by simp [hu]
  rw [hu1, hu0, add_zero] at h1
  unfold alternate OMA.S_oeis_a362728.A108628
  rw [Finset.sum_range_succ' _ (n + 1)]
  rw [Finset.sum_range_succ' (fun k => Nat.choose n k * Nat.choose (n + 1) k * Nat.choose (n + k + 1) k) n]
  simp only [if_neg (Nat.succ_ne_zero _), Nat.add_sub_cancel, if_true, mul_zero, add_zero, Nat.choose_zero_right]
  simp only [← add_assoc] at h1 ⊢
  rw [h1, Finset.sum_range_succ]
  simp
end A362728Quad

end

/- heighttwo.lifting.RawWeights -/
section

open Finset OMA.S_oeis_a362728
namespace A362728.HeightTwo.Weights
namespace PrivLiftingRawweights
end PrivLiftingRawweights
open PrivLiftingRawweights

def W (j a : ℕ) : ℕ := (j.choose a)^2*(j+a-1).choose j
def T (j a : ℕ) : ℕ := (j.choose a)^2*(j+a).choose a
def H (j a : ℕ) : ℕ := ((j-1).choose a)^2*(j+a).choose a

theorem W_sum {j : ℕ} (hj : 0 < j) : A108628 (j-1)=∑ a ∈ range (j+1),W j a := by
  rw [← A362728Quad.alternate_eq,A362728Quad.alternate,show j-1+2=j+1 by omega]
  refine sum_congr rfl fun a _ => ?_
  rw [show j-1+1=j by omega]
  cases a with
  | zero => simp [W,Nat.choose_eq_zero_of_lt (show j-1<j by omega)]
  | succ a =>
    simp only [Nat.succ_ne_zero,if_false,Nat.succ_sub_one,W]
    rw [show j-1+(a+1)=j+a by omega,show j+(a+1)-1=j+a by omega,
      ← Nat.choose_symm (show a ≤ j+a by omega),Nat.add_sub_cancel_right]

theorem T_sum (j : ℕ) : aperyZetaTwo j=∑ a ∈ range (j+1),T j a := rfl

private theorem PrivLiftingRawweights.up_right {R : Type*} [CommRing R] (j a : ℕ) :
    ((a:R)+1)*(j.choose (a+1):R)=((j:R)-a)*(j.choose a:R) := by
  by_cases h : a ≤ j
  · have h' := congrArg (fun k : ℕ => (k:R)) (Nat.choose_succ_right_eq j a)
    push_cast [h] at h'
    linear_combination h'
  · simp [Nat.choose_eq_zero_of_lt (show j<a by omega),Nat.choose_eq_zero_of_lt (show j<a+1 by omega)]

private theorem PrivLiftingRawweights.low_top {R : Type*} [CommRing R] {j : ℕ} (hj : 0 < j) (a : ℕ) :
    (j:R)*((j-1).choose a:R)=((j:R)-a)*(j.choose a:R) := by
  by_cases h : a ≤ j
  · have h' := congrArg (fun k : ℕ => (k:R)) (Nat.choose_mul_succ_eq (j-1) a)
    rw [show j-1+1=j by omega] at h'
    push_cast [h] at h'
    linear_combination h'
  · simp [Nat.choose_eq_zero_of_lt (show j<a by omega),Nat.choose_eq_zero_of_lt (show j-1<a by omega)]

theorem w_succ {R : Type*} [CommRing R] (j a : ℕ) :
    ((a:R)+1)^2*(W j (a+1):R)=((j:R)-a)^2*(T j a:R) := by
  unfold W T
  rw [show j+(a+1)-1=j+a by omega,Nat.choose_symm_add (a:=j) (b:=a)]
  push_cast
  have h := up_right (R:=R) j a
  linear_combination (((a:R)+1)*(j.choose (a+1):R)+((j:R)-a)*(j.choose a:R))*
    ((j+a).choose a:R)*h

theorem h_deg {R : Type*} [CommRing R] {j : ℕ} (hj : 0 < j) (a : ℕ) :
    (j:R)^2*(H j a:R)=((j:R)-a)^2*(T j a:R) := by
  unfold H T
  push_cast
  have h := low_top (R:=R) hj a
  linear_combination ((j:R)*((j-1).choose a:R)+((j:R)-a)*(j.choose a:R))*
    ((j+a).choose a:R)*h

theorem w_deg {R : Type*} [CommRing R] {j : ℕ} (hj : 0 < j) (a : ℕ) :
    ((j:R)+a)*(W j a:R) = (a:R)*(T j a:R) := by
  have h := congrArg (fun k : ℕ => (k:R)) (Nat.choose_mul_succ_eq (j+a-1) j)
  rw [show j+a-1+1=j+a by omega,Nat.add_sub_cancel_left] at h
  rw [Nat.choose_symm_add (a:=j) (b:=a)] at h
  unfold W T
  push_cast at h ⊢
  linear_combination (j.choose a:R)^2*h

theorem W_next {R : Type*} [CommRing R] {j : ℕ} (hj : 0 < j) (a : ℕ) :
    ((a:R)+1)^2*(W j (a+1):R)=(j:R)^2*(H j a:R) :=
  (w_succ j a).trans (h_deg hj a).symm

theorem H_step {R : Type*} [CommRing R] {j : ℕ} (hj : 0 < j) (a : ℕ) :
    ((a:R)+1)^3*(H j (a+1):R) =
      ((j:R)-a-1)^2*((j:R)+a+1)*(H j a:R) := by
  have f := up_right (R:=R) (j-1) a
  rw [Nat.cast_sub hj,Nat.cast_one] at f
  have g := congrArg (fun k : ℕ => (k:R)) (Nat.add_one_mul_choose_eq (j+a) a)
  unfold H
  rw [show j+(a+1)=j+a+1 by omega]
  push_cast at g ⊢
  linear_combination (((a:R)+1)*((j-1).choose (a+1):R)+((j:R)-a-1)*((j-1).choose a:R))*
    ((j:R)+a+1)*((j+a).choose a:R)*f - ((j-1).choose (a+1):R)^2*((a:R)+1)^2*g

private def PrivLiftingRawweights.cert {R : Type*} [CommRing R] (j a : ℕ) : R :=
  2*((j:R)-a)*(a:R)^2*(W j a:R)

theorem correction_sum {R : Type*} [CommRing R] {j : ℕ} (hj : 0 < j) :
    (∑ a ∈ range (j+1), ((j:R)*a*(3*(j:R)-a)*(W j a:R) +
       (3*(j:R)-2)*(j:R)^2*(H j a:R))) = (j:R)^3*(aperyZetaTwo j:R) := by
  have step (a : ℕ) : (j:R)*a*(3*(j:R)-a)*(W j a:R) +
      (3*(j:R)-2)*(j:R)^2*(H j a:R) - (j:R)^3*(T j a:R) =
      cert j (a+1)-cert j a := by
    unfold cert
    push_cast
    linear_combination (a:R)*(3*(j:R)-2*a)*w_deg (R:=R) hj a +
      (3*(j:R)-2)*h_deg (R:=R) hj a - 2*((j:R)-a-1)*w_succ (R:=R) j a
  have h := sum_congr (s₁:=range (j+1)) rfl (fun a _ => step a)
  rw [sum_range_sub,sum_sub_distrib,← mul_sum,←Nat.cast_sum,←T_sum] at h
  have hz : cert (R:=R) j (j+1)=0 := by simp [cert,W]
  have h0 : cert (R:=R) j 0=0 := by simp [cert]
  rw [hz,h0,sub_zero] at h
  exact sub_eq_zero.mp h

end A362728.HeightTwo.Weights

end

/- heighttwo.lifting.RawAssembly -/
section

open Finset OMA.S_oeis_a362728
open A362728.HeightTwo.Binomial A362728.HeightTwo.Weights
namespace A362728.HeightTwo.RawBlocks

theorem split_indices {M : Type*} [AddCommMonoid M] {p : ℕ} (hp : 0 < p) (j : ℕ) (f : ℕ → M) :
    (∑ i ∈ range (p*j+1), f i) = (∑ a ∈ range (j+1), f (p*a)) +
      ∑ a ∈ range j, ∑ r ∈ Ico 1 p, f (p*a+r) := by
  have step (n : ℕ) : (∑ i ∈ range (p*n), f i) =
      (∑ a ∈ range n, f (p*a)) + ∑ a ∈ range n, ∑ r ∈ Ico 1 p, f (p*a+r) := by
    induction n with
    | zero => simp
    | succ n ih =>
      have hb : (∑ r ∈ range p, f (p*n+r)) = f (p*n) + ∑ r ∈ Ico 1 p, f (p*n+r) := by
        rw [range_eq_Ico,sum_eq_sum_Ico_succ_bot hp]
        simp
      rw [Nat.mul_succ,sum_range_add,ih,hb,sum_range_succ,sum_range_succ]
      abel
  rw [sum_range_succ,step j,sum_range_succ]
  abel

end A362728.HeightTwo.RawBlocks

end

/- heightthree.digits.BinomialFive -/
section

open Finset A362728.HeightTwo.HarmonicLift
open A362728.HeightTwo.Binomial (block freeFact choose_cross shifted_cross)
namespace A362728.HeightThree.Digits
namespace PrivDigitsBinomialfive
end PrivDigitsBinomialfive
open PrivDigitsBinomialfive

private theorem PrivDigitsBinomialfive.prod5 {R : Type*} [CommRing R] (x : R) (hx : x^5=0) (u : ℕ → R) (n : ℕ) :
    recipProd x u n = 1+x*h u n+x^2*e2 u n+x^3*e3 u n+x^4*e4 u n := by
  induction n with
  | zero => simp [recipProd,h,e2,e3,e4]
  | succ n ih =>
    rw [show recipProd x u (n+1)=recipProd x u n*(1+x*u n) from prod_range_succ _ _,ih,
      show h u (n+1)=h u n+u n from sum_range_succ _ _,
      show e2 u (n+1)=e2 u n+u n*h u n from sum_range_succ _ _,
      show e3 u (n+1)=e3 u n+u n*e2 u n from sum_range_succ _ _,
      show e4 u (n+1)=e4 u n+u n*e3 u n from sum_range_succ _ _]
    linear_combination e4 u n*u n*hx

def kap5 (p : ℕ) : R5 p := (3:R5 p)⁻¹ * b (U5 p) (p-1)

theorem block5 {p : ℕ} [Fact p.Prime] (hp : 7≤p) (t : ℕ) :
    (block p t:R5 p)=(block p 0:R5 p)*(1-(p:R5 p)^3*kap5 p*((t:R5 p)+(t:R5 p)^2)) := by
  let z : R5 p := p
  let v : R5 p := t
  let n := p-1
  let u := U5 p
  have hz : z^5=0 := by dsimp [z]; rw [←Nat.cast_pow,ZMod.natCast_self]
  have hzv : (z*v)^5=0 := by rw [mul_pow,hz,zero_mul]
  obtain ⟨_,h2,h1,he2,he3⟩ := harmonic_data5 hp
  obtain ⟨_,he4,_,_,_⟩ := fourth_data5 hp
  have h6u : IsUnit (6:R5 p) := U5_unit (Fact.out : p.Prime) (by decide : 0 < 6) (by omega : 6<p)
  have h3u : IsUnit (3:R5 p) := U5_unit (Fact.out : p.Prime) (by decide : 0 < 3) (by omega : 3<p)
  have inv := ZMod.mul_inv_of_unit (3:R5 p) h3u
  have hkap : 3*kap5 p = b u n := by
    unfold kap5; linear_combination b u n*inv
  change 3*z^2*S u 2 n=2*z^3*b u n at h2
  change 3*z*h u n= -z^3*b u n at h1
  change 2*z^2*e2 u n= -z^2*S u 2 n at he2
  change z^3*e3 u n=0 at he3
  change z^4*e4 u n=0 at he4
  have hh : recipProd (z*v) u n=1-z^3*kap5 p*(v+v^2) := by
    rw [prod5 _ hzv]
    apply h6u.mul_left_cancel
    linear_combination 2*v*h1 + 3*v^2*he2 - v^2*h2 + 6*v^3*he3 + 6*v^4*he4 +
      2*z^3*(v+v^2)*hkap
  rw [←hh]
  change (block p t:R5 p)=(block p 0:R5 p)*recipProd (z*v) u n
  unfold block recipProd
  push_cast
  rw [prod_Ico_eq_prod_range,prod_Ico_eq_prod_range,←prod_mul_distrib]
  apply prod_congr rfl
  intro i hi
  have h := U5_inv (p:=p) (i:=i) (mem_range.mp hi)
  dsimp [z,v,u]
  push_cast
  linear_combination -(p:R5 p)*(t:R5 p)*h
private lemma PrivDigitsBinomialfive.freed {p : ℕ} (g : R5 p) (hg : g^2=0)
    (h : ∀ t : ℕ, (block p t:R5 p) = (block p 0:R5 p)*
      (1-3*g*((t:R5 p)+(t:R5 p)^2))) (m : ℕ) :
    (freeFact p m:R5 p)=(block p 0:R5 p)^m *
      (1-g*((m:R5 p)^3-(m:R5 p))) := by
  induction m with
  | zero => simp [freeFact]
  | succ m ih =>
    have eqn : freeFact p (m+1) = freeFact p m * block p m := by
      simp only [freeFact,prod_range_succ]
    rw [eqn,Nat.cast_mul,ih,h m,pow_succ (block p 0:R5 p) m,Nat.cast_succ]
    ring_nf
    simp [hg]

private theorem PrivDigitsBinomialfive.resolve_cross {p : ℕ} (a b high low : ℕ) (g : R5 p) (hg : g^2=0)
    (hunit : IsUnit (block p 0:R5 p))
    (hfree : ∀ m : ℕ, (freeFact p m:R5 p)=(block p 0:R5 p)^m *
      (1-g*((m:R5 p)^3-(m:R5 p))))
    (hc : high*(freeFact p a*freeFact p b)=low*freeFact p (a+b)) :
    (high:R5 p) = (low:R5 p)*(1-3*g*(a:R5 p)*b*((a:R5 p)+b)) := by
  have h := congrArg (fun n : ℕ => (n:R5 p)) hc
  simp only [Nat.cast_mul,hfree,Nat.cast_add] at h
  have hh : (high:R5 p)*(1-g*((a:R5 p)^3-a))*(1-g*((b:R5 p)^3-b)) =
      (low:R5 p)*(1-g*(((a:R5 p)+(b:R5 p))^3-((a:R5 p)+(b:R5 p)))) := by
    apply (hunit.pow (a+b)).mul_left_cancel
    rw [pow_add] at h ⊢
    linear_combination h
  have hg3 : g^3=0 := by rw [pow_succ,hg,zero_mul]
  linear_combination (norm := (ring_nf; simp [hg,hg3]))
    (1+g*((a:R5 p)^3-a+(b:R5 p)^3-b))*hh

theorem refined_choose5 {p : ℕ} [Fact p.Prime] (h7 : 7 ≤ p) (a c : ℕ) :
    let factor := 1-(p:R5 p)^3*kap5 p*a*c*((a:R5 p)+c)
    ((p*(a+c)).choose (p*c):R5 p) = ((a+c).choose c:R5 p) * factor ∧
    (0 < a+c → ((p*(a+c)-1).choose (p*c):R5 p)=((a+c-1).choose c:R5 p)*factor) := by
  have hp : p.Prime := Fact.out
  let g := (3:R5 p)⁻¹*((p:R5 p)^3*kap5 p)
  have hi : (3:R5 p)*(3:R5 p)⁻¹=1 :=
    ZMod.mul_inv_of_unit _ (U5_unit hp (by decide) (by omega : 3 < p))
  have hz : (p:R5 p)^5=0 := by rw [← Nat.cast_pow,ZMod.natCast_self]
  have hg : g^2=0 := by
    dsimp [g]
    ring_nf
    rw [show (p:R5 p)^6=(p:R5 p)^5*(p:R5 p) by ring,hz]
    ring
  have h3g : 3*g = (p:R5 p)^3*kap5 p := by
    dsimp [g]
    linear_combination (p:R5 p)^3*kap5 p*hi
  have hb (t : ℕ) : (block p t:R5 p) = (block p 0:R5 p)*
      (1-3*g*((t:R5 p)+(t:R5 p)^2)) := by
    rw [h3g,block5 h7 t]
  have hu : IsUnit (block p 0:R5 p) := by
    have ht : block p 0 = (p-1).factorial := by
      simp only [block,Nat.mul_zero,zero_add]
      simpa only [Nat.sub_add_cancel (show 1 ≤ p by omega)] using prod_Ico_id_eq_factorial (p-1)
    rw [ht,ZMod.isUnit_natCast_iff_not_dvd_pow hp (by decide : 0 < 5),hp.dvd_factorial]
    omega
  dsimp only
  rw [←h3g]
  exact ⟨resolve_cross a c _ _ g hg hu (freed g hg hb) (choose_cross p a c hp.pos),
    fun hac => resolve_cross a c _ _ g hg hu (freed g hg hb) (shifted_cross p a c hp.pos hac)⟩

end A362728.HeightThree.Digits

end

/- heightthree.digits.RawFive -/
section

open Finset A362728.HeightTwo.HarmonicLift A362728.HeightTwo.Weights
namespace A362728.HeightThree.Digits
namespace PrivDigitsRawfive
end PrivDigitsRawfive
open PrivDigitsRawfive

theorem nil_ge5 (p k : ℕ) (h : 5≤k) : (p:R5 p)^k=0 := by
  rw [←Nat.add_sub_of_le h,pow_add,←Nat.cast_pow p 5,ZMod.natCast_self,zero_mul]

theorem base_hat5 {p : ℕ} [Fact p.Prime] (hp : 7≤p)
    {j a : ℕ} (ha : a<j) :
    (p:R5 p)^2*(H (p*j) (p*a):R5 p)=(p:R5 p)^2*(H j a:R5 p) := by
  have hs := (refined_choose5 hp (j-a) a).2 (by omega)
  rw [Nat.sub_add_cancel (by omega : a≤j)] at hs
  have hu := (refined_choose5 hp j a).1
  unfold H
  simp only [Nat.cast_mul,Nat.cast_pow]
  rw [←Nat.mul_add,hs,hu]
  ring_nf
  simp [nil_ge5 p 5 (by decide),nil_ge5 p 8 (by decide),nil_ge5 p 11 (by decide)]

def pSum {R : Type*} [CommRing R] (z x y : R) (u : ℕ → R) (k : ℕ) : R :=
  1-z*x*h u k+z^2*(x^2*e2 u k+(x*y-x^2)*S u 2 k)

private theorem PrivDigitsRawfive.pSum_step {R : Type*} [CommRing R] (z x y : R) (u : ℕ → R) (k : ℕ)
    (hz : z^5=0) :
    z^2*pSum z x y u (k+1) =
      z^2*pSum z x y u k*(1-z*x*u k+z^2*(x*y-x^2)*(u k)^2) := by
  unfold pSum
  rw [show h u (k+1)=h u k+u k from sum_range_succ _ _,
      show e2 u (k+1)=e2 u k+u k*h u k from sum_range_succ _ _,
      show S u 2 (k+1)=S u 2 k+(u k)^2 from sum_range_succ _ _]
  have hz6 : z^6=0 := by rw [pow_succ,hz,zero_mul]
  ring_nf
  simp [hz,hz6]

theorem digit_unit5 {p : ℕ} [Fact p.Prime] (a i : ℕ) (hi : i<p-1) :
    IsUnit ((p:R5 p)*(a:R5 p)+((i:R5 p)+1)) := by
  rw [←Nat.cast_succ,←Nat.cast_mul,←Nat.cast_add,ZMod.isUnit_natCast_iff_not_dvd_pow
    (Fact.out : p.Prime) (by decide : 0 < 5),Nat.dvd_add_right (Nat.dvd_mul_right _ _)]
  exact Nat.not_dvd_of_pos_of_lt (Nat.succ_pos i) (by omega)

private theorem PrivDigitsRawfive.local_ratio5 {R : Type*} [CommRing R] (z x y s u : R)
    (hz : z^5=0) (hs : s*u=1) :
    z^2*(z*y+s)^3*(1-z*x*u+z^2*(x*y-x^2)*u^2) =
      z^2*(z*(x-y)-s)^2*(z*(x+y)+s) := by
  have h1 : z*y+s=s*(1+z*y*u) := by linear_combination -z*y*hs
  have h2 : z*(x-y)-s= -s*(1+z*(y-x)*u) := by linear_combination z*(y-x)*hs
  have h3 : z*(x+y)+s=s*(1+z*(x+y)*u) := by linear_combination -z*(x+y)*hs
  rw [h1,h2,h3]
  have hn (k : ℕ) (hk : 5≤k) : z^k=0 := by rw [←Nat.add_sub_of_le hk,pow_add,hz,zero_mul]
  ring_nf
  simp [hz,hn 6 (by decide),hn 7 (by decide)]

theorem prefix_hat5 {p : ℕ} [Fact p.Prime] (hp : 7≤p)
    {j a : ℕ} (ha : a<j) (k : ℕ) (hk : k<p) :
    (p:R5 p)^2*(H (p*j) (p*a+k):R5 p) =
      (p:R5 p)^2*(H j a:R5 p)*pSum (p:R5 p) (j:R5 p) (a:R5 p) (U5 p) k := by
  induction k with
  | zero => simpa [pSum,h,e2,S] using base_hat5 hp ha
  | succ k ih =>
    let z : R5 p := p
    let x : R5 p := j
    let y : R5 p := a
    let s : R5 p := (k:R5 p)+1
    let u := U5 p k
    let A : R5 p := H j a
    let V : R5 p := H (p*j) (p*a+k)
    let V' : R5 p := H (p*j) (p*a+(k+1))
    have hS : (z*y+s)^3*V' = (z*(x-y)-s)^2*(z*(x+y)+s)*V := by
      have hh := H_step (R:=R5 p) (j:=p*j) (Nat.mul_pos (Fact.out : p.Prime).pos (by omega)) (p*a+k)
      rw [show p*a+k+1=p*a+(k+1) by omega] at hh
      push_cast at hh
      dsimp [z,x,y,s,V,V']; linear_combination hh
    have hv : z^2*V = z^2*A*pSum z x y (U5 p) k := ih (by omega)
    have hR := local_ratio5 z x y s u (nil_ge5 p 5 (by decide)) (U5_inv (by omega))
    have hP := pSum_step z x y (U5 p) k (nil_ge5 p 5 (by decide))
    have hD : IsUnit (z*y+s) := digit_unit5 a k (by omega)
    change z^2*V'=z^2*A*pSum z x y (U5 p) (k+1)
    apply (hD.pow 3).mul_left_cancel
    let T := (1-z*x*u+z^2*(x*y-x^2)*u^2)
    change z^2*(z*y+s)^3*T=_ at hR
    change z^2*pSum z x y (U5 p) (k+1)= z^2*pSum z x y (U5 p) k*T at hP
    linear_combination z^2*hS + ((z*(x-y)-s)^2*(z*(x+y)+s))*hv -
      A*(pSum z x y (U5 p) k)*hR - (z*y+s)^3*A*hP

def pTerm {R : Type*} [CommRing R] (z x y : R) (u : ℕ → R) (k : ℕ) : R :=
  z^2*(u k)^2*(1-z*(x*h u k + 2*y*u k) +
    z^2*(x^2*e2 u k+(x*y-x^2)*S u 2 k+2*x*y*u k*h u k+3*y^2*(u k)^2))

private theorem PrivDigitsRawfive.term_local {R : Type*} [CommRing R] (z x y s : R) (u : ℕ → R) (k : ℕ)
    (hz : z^5=0) (hs : s*u k=1) : (z*y+s)^2*pTerm z x y u k = z^2*pSum z x y u k := by
  unfold pTerm pSum
  have hterm : (z*y+s)^2*(z^2*(u k)^2) = z^2*(1+z*y*u k)^2 := by
    have h' : (z*y+s)*u k = 1+z*y*u k := by rw [add_mul,hs,add_comm]
    calc _ = z^2*((z*y+s)*u k)^2 := by ring
         _ = _ := by rw [h']
  rw [←mul_assoc,hterm]
  have hz6 : z^6=0 := by rw [pow_succ,hz,zero_mul]
  ring_nf
  simp [hz,hz6]

def unitNorm (m p j a k : ℕ) : ZMod m :=
    (H (p*j) (p*a+k):ZMod m) * ((p*a+k+1:ℕ):ZMod m)⁻¹^2

theorem unit_norm5 {p : ℕ} [Fact p.Prime] (hp : 7≤p)
    {j a : ℕ} (ha : a<j) (k : ℕ) (hk : k<p-1) :
    (p:R5 p)^2*unitNorm (p^5) p j a k = (H j a:R5 p)*pTerm (p:R5 p) (j:R5 p) (a:R5 p) (U5 p) k := by
  have inv' := ZMod.mul_inv_of_unit _ (digit_unit5 a k hk)
  let T := (p:R5 p)*(a:R5 p)+((k:R5 p)+1)
  have inv : T*T⁻¹=1 := inv'
  have eqT : ((p*a+k+1:ℕ):R5 p)=T := by dsimp [T]; push_cast; ring
  have term := term_local (p:R5 p) (j:R5 p) (a:R5 p) ((k:R5 p)+1) (U5 p) k
      (nil_ge5 p 5 (by decide)) (U5_inv hk)
  have pref := prefix_hat5 hp ha k (by omega)
  unfold unitNorm
  rw [eqT]
  change T^2*pTerm (p:R5 p) (j:R5 p) (a:R5 p) (U5 p) k=_ at term
  apply ((digit_unit5 a k hk).pow 2).mul_left_cancel
  change T^2*(_*(_*T⁻¹^2))=_
  have hi : T^2*T⁻¹^2=1 := by rw [←mul_pow,inv,one_pow]
  linear_combination pref - (H j a:R5 p)*term + (p:R5 p)^2*(H (p*j) (p*a+k):R5 p)*hi

theorem unit_block_normalized5 {p : ℕ} [Fact p.Prime] (hp : 7≤p)
    {j a : ℕ} (ha : a<j) :
    (p:R5 p)^2*(∑ k ∈ range (p-1),unitNorm (p^5) p j a k) =
      (p:R5 p)^3*kap5 p*(2-3*(j:R5 p))*(H j a:R5 p) := by
  let z : R5 p := p
  let x : R5 p := j
  let y : R5 p := a
  let u := U5 p
  let n := p-1
  have per (k : ℕ) : pTerm z x y u k =
      z^2*(u k)^2 - z^3*x*((u k)^2*h u k) - 2*z^3*y*((u k)^3) +
      z^4*x^2*((u k)^2*e2 u k) + z^4*(x*y-x^2)*((u k)^2*S u 2 k) +
      2*z^4*x*y*((u k)^3*S u 1 k) + 3*z^4*y^2*(u k)^4 := by
    simp [pTerm,S,h]; ring
  have hw := sum_congr rfl (fun k hk => unit_norm5 hp ha k (mem_range.mp hk))
  rw [←mul_sum,←mul_sum] at hw
  rw [hw]
  change (H j a:R5 p)*(∑ k ∈ range n,pTerm z x y u k)=_
  simp_rw [per,sum_add_distrib,sum_sub_distrib,←mul_sum]
  change (H j a:R5 p)*(z^2*S u 2 n - z^3*x*b u n -2*z^3*y*S u 3 n
    +z^4*x^2*h112 u n + z^4*(x*y-x^2)*hxy u 2 2 n +2*z^4*x*y*hxy u 1 3 n+3*z^4*y^2*S u 4 n) =
    z^3*kap5 p*(2-3*x)*(H j a:R5 p)
  obtain ⟨s3,s2,_,_,_⟩ := harmonic_data5 hp
  obtain ⟨s4,_,g112,gxy,_⟩ := fourth_data5 hp
  have g22 := gxy 2 2 (by decide) (by decide) rfl
  have g13 := gxy 1 3 (by decide) (by decide) rfl
  have inv := ZMod.mul_inv_of_unit _ (U5_unit (Fact.out : p.Prime) (by decide : 0 < 3) (by omega : 3<p))
  have kap : 3*kap5 p=b u n := by
    unfold kap5; linear_combination b u n*inv
  have div : z^2*S u 2 n = 2*z^3*kap5 p := by
    apply (U5_unit (Fact.out : p.Prime) (by decide : 0 < 3) (by omega : 3<p)).mul_left_cancel
    linear_combination s2-2*z^3*kap
  linear_combination (H j a:R5 p)*(div+z^3*x*kap-2*y*s3+x^2*g112 +
    (x*y-x^2)*g22+2*x*y*g13+3*y^2*s4)

theorem unit_weight_exact {p : ℕ} [Fact p.Prime] (e : ℕ) (he : 0 < e)
    {j a : ℕ} (hj : 0 < j) (k : ℕ) (hk : k<p-1) :
    (W (p*j) (p*a+k+1):ZMod (p^e)) =
      ((p:ZMod (p^e))*(j:ZMod (p^e)))^2*unitNorm (p^e) p j a k := by
  let T : ZMod (p^e) := ((p*a+k+1:ℕ):ZMod (p^e))
  have hnat : p*a+k+1=p*a+(k+1) := by omega
  have hunit : IsUnit T := by
    dsimp only [T]
    rw [ZMod.isUnit_natCast_iff_not_dvd_pow (Fact.out : p.Prime) he,hnat,
      Nat.dvd_add_right (Nat.dvd_mul_right _ _)]
    exact Nat.not_dvd_of_pos_of_lt (Nat.succ_pos k) (by omega)
  have h := W_next (R:=ZMod (p^e)) (j:=p*j) (Nat.mul_pos (Fact.out : p.Prime).pos hj) (p*a+k)
  have ht : T=((p*a+k:ℕ):ZMod (p^e))+1 := by simp [T]
  have h' : T^2*(W (p*j) (p*a+k+1):ZMod (p^e)) =
      ((p:ZMod (p^e))*j)^2*(H (p*j) (p*a+k):ZMod (p^e)) := by
    rw [ht]; simpa only [Nat.cast_mul] using h
  have hi : T^2*T⁻¹^2=1 := by rw [←mul_pow,ZMod.mul_inv_of_unit _ hunit,one_pow]
  unfold unitNorm
  change _ = ((p:ZMod (p^e))*j)^2*((H (p*j) (p*a+k):ZMod (p^e))*T⁻¹^2)
  apply (hunit.pow 2).mul_left_cancel
  linear_combination h' - ((p:ZMod (p^e))*j)^2*(H (p*j) (p*a+k):ZMod (p^e))*hi

theorem unit_block5 {p : ℕ} [Fact p.Prime] (hp : 7≤p)
    {j a : ℕ} (ha : a<j) :
    (∑ r ∈ Ico 1 p,(W (p*j) (p*a+r):R5 p)) =
      (p:R5 p)^3*kap5 p*(j:R5 p)^2*(2-3*(j:R5 p))*(H j a:R5 p) := by
  rw [sum_Ico_eq_sum_range]
  have hh := unit_block_normalized5 hp ha
  have h (k : ℕ) (hk : k∈range (p-1)) :
      (W (p*j) (p*a+(1+k)):R5 p) = ((p:R5 p)*(j:R5 p))^2*unitNorm (p^5) p j a k := by
    rw [show p*a+(1+k)=p*a+k+1 by omega]
    exact unit_weight_exact 5 (by decide) (by omega) k (mem_range.mp hk)
  rw [sum_congr rfl h,←mul_sum]
  linear_combination (j:R5 p)^2*hh

open OMA.S_oeis_a362728

end A362728.HeightThree.Digits

end

/- base.Kazandzidis -/
section

/-! The generalized Kazandzidis congruence below is from Daniel Whorlow (@draonbioetl), merged A362730 proof, commit 5bb2ccd096. -/
open scoped BigOperators ArithmeticFunction.Moebius
open Finset PowerSeries ArithmeticFunction
namespace A362728Kaz
namespace PrivBaseKazandzidis
end PrivBaseKazandzidis
open PrivBaseKazandzidis
def PDiv (p k : ℕ) (q : ℚ) : Prop :=
  ∃ (a : ℤ) (b : ℕ), Nat.Coprime b p ∧ q = (a : ℚ) * (p : ℚ) ^ k / (b : ℚ)

lemma PDiv.zero (p k : ℕ) : PDiv p k 0 :=
  ⟨0, 1, Nat.coprime_one_left p, by simp⟩

lemma PDiv.intCast (p : ℕ) (a : ℤ) : PDiv p 0 (a : ℚ) :=
  ⟨a, 1, Nat.coprime_one_left p, by simp⟩

lemma PDiv.natCast (p n : ℕ) : PDiv p 0 (n : ℚ) :=
  ⟨(n : ℤ), 1, Nat.coprime_one_left p, by simp⟩

lemma PDiv.pow_p (p k : ℕ) : PDiv p k ((p : ℚ) ^ k) :=
  ⟨1, 1, Nat.coprime_one_left p, by simp⟩

lemma PDiv.of_int_eq {p : ℕ} {q : ℚ} (a : ℤ) (h : q = (a : ℚ)) : PDiv p 0 q :=
  h ▸ PDiv.intCast p a

lemma PDiv.intCast_pow_dvd {p k : ℕ} {n : ℤ} (hd : ((p : ℤ) ^ k) ∣ n) : PDiv p k (n : ℚ) := by
  rcases hd with ⟨m, rfl⟩
  exact ⟨m, 1, Nat.coprime_one_left p, by push_cast; ring⟩

lemma PDiv.natCast_pow_dvd {p k n : ℕ} (hd : p ^ k ∣ n) : PDiv p k (n : ℚ) := by
  rcases hd with ⟨m, rfl⟩
  exact ⟨(m : ℤ), 1, Nat.coprime_one_left p, by push_cast; ring⟩

lemma PDiv.mono {p k₁ k₂ : ℕ} {q : ℚ} (h : PDiv p k₂ q) (hle : k₁ ≤ k₂) : PDiv p k₁ q := by
  rcases h with ⟨a, b, hb, rfl⟩
  refine ⟨a * (p : ℤ) ^ (k₂ - k₁), b, hb, ?_⟩
  push_cast
  rw [mul_assoc, ← pow_add, Nat.sub_add_cancel hle]

lemma PDiv.neg {p k : ℕ} {q : ℚ} (h : PDiv p k q) : PDiv p k (-q) := by
  rcases h with ⟨a, b, hb, rfl⟩
  exact ⟨-a, b, hb, by push_cast; ring⟩

lemma PDiv.add {p k : ℕ} {q₁ q₂ : ℚ} (hp : p.Prime)
    (h₁ : PDiv p k q₁) (h₂ : PDiv p k q₂) : PDiv p k (q₁ + q₂) := by
  rcases h₁ with ⟨a₁, b₁, hb₁, rfl⟩
  rcases h₂ with ⟨a₂, b₂, hb₂, rfl⟩
  have hb₁0 : (b₁ : ℚ) ≠ 0 := by
    intro h0; have : b₁ = 0 := by exact_mod_cast h0
    subst this; exact hp.ne_one (by simpa using hb₁)
  have hb₂0 : (b₂ : ℚ) ≠ 0 := by
    intro h0; have : b₂ = 0 := by exact_mod_cast h0
    subst this; exact hp.ne_one (by simpa using hb₂)
  refine ⟨a₁ * b₂ + a₂ * b₁, b₁ * b₂, hb₁.mul_left hb₂, ?_⟩
  push_cast; field_simp [hb₁0, hb₂0]

lemma PDiv.sub {p k : ℕ} {q₁ q₂ : ℚ} (hp : p.Prime)
    (h₁ : PDiv p k q₁) (h₂ : PDiv p k q₂) : PDiv p k (q₁ - q₂) := by
  rw [sub_eq_add_neg]
  exact h₁.add hp h₂.neg

lemma PDiv.mul {p k₁ k₂ : ℕ} {q₁ q₂ : ℚ}
    (h₁ : PDiv p k₁ q₁) (h₂ : PDiv p k₂ q₂) : PDiv p (k₁ + k₂) (q₁ * q₂) := by
  rcases h₁ with ⟨a₁, b₁, hb₁, rfl⟩
  rcases h₂ with ⟨a₂, b₂, hb₂, rfl⟩
  refine ⟨a₁ * a₂, b₁ * b₂, hb₁.mul_left hb₂, ?_⟩
  push_cast; rw [pow_add]; ring

lemma PDiv.mul_zero {p k : ℕ} {q₁ q₂ : ℚ}
    (h₁ : PDiv p k q₁) (h₂ : PDiv p 0 q₂) : PDiv p k (q₁ * q₂) := by
  simpa using h₁.mul h₂

lemma PDiv.zero_mul {p k : ℕ} {q₁ q₂ : ℚ}
    (h₁ : PDiv p 0 q₁) (h₂ : PDiv p k q₂) : PDiv p k (q₁ * q₂) := by
  simpa using h₁.mul h₂

lemma PDiv.pow {p k : ℕ} {q : ℚ} (h : PDiv p k q) : ∀ n : ℕ, PDiv p (n * k) (q ^ n)
  | 0 => by simpa using PDiv.intCast p 1
  | n + 1 => by
    rw [pow_succ, Nat.succ_mul]
    exact (h.pow n).mul h

lemma PDiv.sum {ι : Type*} {p k : ℕ} (hp : p.Prime) (s : Finset ι) (f : ι → ℚ)
    (h : ∀ i ∈ s, PDiv p k (f i)) : PDiv p k (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp; exact PDiv.zero p k
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).add hp
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

lemma PDiv.prod_zero {ι : Type*} {p : ℕ} (s : Finset ι) (f : ι → ℚ)
    (h : ∀ i ∈ s, PDiv p 0 (f i)) : PDiv p 0 (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using PDiv.intCast p 1
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact (h a (Finset.mem_insert_self a s)).mul_zero
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

lemma PDiv.div_nat_coprime {p k d : ℕ} {q : ℚ} (h : PDiv p k q) (hd : Nat.Coprime d p) :
    PDiv p k (q / (d : ℚ)) := by
  rcases h with ⟨a, b, hb, rfl⟩
  refine ⟨a, b * d, hb.mul_left hd, ?_⟩
  push_cast; ring

lemma PDiv.of_mul_nat_coprime {p k d : ℕ} {q : ℚ} (hd0 : d ≠ 0)
    (hd : Nat.Coprime d p) (h : PDiv p k ((d : ℚ) * q)) : PDiv p k q := by
  have hdiv := h.div_nat_coprime hd
  have hdq : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hd0
  have heq : (d : ℚ) * q / (d : ℚ) = q := by field_simp [hdq]
  rwa [heq] at hdiv

lemma PDiv.int_dvd_of_pdiv {p k : ℕ} {n : ℤ} (hp : p.Prime) (h : PDiv p k (n : ℚ)) :
    ((p : ℤ) ^ k) ∣ n := by
  rcases h with ⟨a, b, hb, heq⟩
  have hb0 : (b : ℚ) ≠ 0 := by
    intro h0; have : b = 0 := by exact_mod_cast h0
    subst this; exact hp.ne_one (by simpa using hb)
  have hq : (n : ℚ) * (b : ℚ) = (a : ℚ) * (p : ℚ) ^ k := by
    rw [heq]; field_simp [hb0]
  have hz : n * (b : ℤ) = a * (p : ℤ) ^ k := by exact_mod_cast hq
  have hdvd : ((p : ℤ) ^ k) ∣ (b : ℤ) * n := ⟨a, by linarith⟩
  have hcop : IsCoprime ((p : ℤ) ^ k) (b : ℤ) := by
    have : Nat.Coprime (p ^ k) b := (hb.symm).pow_left k
    exact_mod_cast this.isCoprime
  exact hcop.dvd_of_dvd_mul_left hdvd

lemma PDiv.prod_sub_prod {ι : Type*} {p k : ℕ} (hp : p.Prime) (s : Finset ι)
    (f g : ι → ℚ) (hf : ∀ i ∈ s, PDiv p 0 (f i)) (hg : ∀ i ∈ s, PDiv p 0 (g i))
    (hfg : ∀ i ∈ s, PDiv p k (f i - g i)) :
    PDiv p k ((∏ i ∈ s, f i) - ∏ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp; exact PDiv.zero p k
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have hrew : f a * (∏ i ∈ s, f i) - g a * (∏ i ∈ s, g i) =
        (f a - g a) * (∏ i ∈ s, f i) + g a * ((∏ i ∈ s, f i) - ∏ i ∈ s, g i) := by ring
    rw [hrew]
    have h1 : PDiv p k ((f a - g a) * ∏ i ∈ s, f i) :=
      (hfg a (Finset.mem_insert_self a s)).mul_zero
        (PDiv.prod_zero s f fun i hi => hf i (Finset.mem_insert_of_mem hi))
    have h2 : PDiv p k (g a * ((∏ i ∈ s, f i) - ∏ i ∈ s, g i)) :=
      (hg a (Finset.mem_insert_self a s)).zero_mul
        (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
            (fun i hi => hg i (Finset.mem_insert_of_mem hi))
            (fun i hi => hfg i (Finset.mem_insert_of_mem hi)))
    exact h1.add hp h2

private lemma PrivBaseKazandzidis.prod_one_add_sub_one {ι : Type*} {p k : ℕ} (hp : p.Prime)
    (s : Finset ι) (f : ι → ℚ) (hf : ∀ i ∈ s, PDiv p k (f i)) :
    PDiv p k ((∏ i ∈ s, (1 + f i)) - 1) := by
  have h1 : ∀ i ∈ s, PDiv p 0 (1 + f i) := fun i hi =>
    (PDiv.intCast p 1).add hp ((hf i hi).mono (Nat.zero_le k))
  have h2 : ∀ i ∈ s, PDiv p 0 (1 : ℚ) := fun _ _ => PDiv.intCast p 1
  have h3 : ∀ i ∈ s, PDiv p k ((1 + f i) - 1) := fun i hi => by simpa using hf i hi
  simpa using PDiv.prod_sub_prod hp s (fun i => 1 + f i) (fun _ => 1) h1 h2 h3

private lemma PrivBaseKazandzidis.prod_one_add_sub_linear {ι : Type*} {p k : ℕ} (hp : p.Prime)
    (s : Finset ι) (f : ι → ℚ) (hf : ∀ i ∈ s, PDiv p k (f i)) :
    PDiv p (2 * k) ((∏ i ∈ s, (1 + f i)) - 1 - ∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp; exact PDiv.zero p (2 * k)
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    have hfa : PDiv p k (f a) := hf a (Finset.mem_insert_self a s)
    have hfs : ∀ i ∈ s, PDiv p k (f i) := fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have hih := ih hfs
    have hprod_sub : PDiv p k ((∏ i ∈ s, (1 + f i)) - 1) := prod_one_add_sub_one hp s f hfs
    have hrew : (1 + f a) * (∏ i ∈ s, (1 + f i)) - 1 - (f a + ∑ i ∈ s, f i) =
        ((∏ i ∈ s, (1 + f i)) - 1 - ∑ i ∈ s, f i) + f a * ((∏ i ∈ s, (1 + f i)) - 1) := by ring
    rw [hrew]
    have hmul : PDiv p (2 * k) (f a * ((∏ i ∈ s, (1 + f i)) - 1)) := by
      simpa [two_mul] using hfa.mul hprod_sub
    exact hih.add hp hmul

private lemma PrivBaseKazandzidis.prod_one_add_sub_quad {ι : Type*} {p k : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p)
    (s : Finset ι) (f : ι → ℚ) (hf : ∀ i ∈ s, PDiv p k (f i)) :
    PDiv p (3 * k) ((∏ i ∈ s, (1 + f i)) - 1 - (∑ i ∈ s, f i) -
      ((∑ i ∈ s, f i) ^ 2 - ∑ i ∈ s, (f i) ^ 2) / 2) := by
  classical
  have _ := hp3
  induction s using Finset.induction_on with
  | empty => simp; exact PDiv.zero p (3 * k)
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, Finset.sum_insert ha]
    have hfa : PDiv p k (f a) := hf a (Finset.mem_insert_self a s)
    have hfs : ∀ i ∈ s, PDiv p k (f i) := fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have hih := ih hfs
    have hlin := prod_one_add_sub_linear hp s f hfs
    have hrew : (1 + f a) * (∏ i ∈ s, (1 + f i)) - 1 - (f a + ∑ i ∈ s, f i) -
        ((f a + ∑ i ∈ s, f i) ^ 2 - (f a ^ 2 + ∑ i ∈ s, f i ^ 2)) / 2 =
        ((∏ i ∈ s, (1 + f i)) - 1 - ∑ i ∈ s, f i -
          ((∑ i ∈ s, f i) ^ 2 - ∑ i ∈ s, f i ^ 2) / 2) +
        f a * ((∏ i ∈ s, (1 + f i)) - 1 - ∑ i ∈ s, f i) := by ring
    rw [hrew]
    have hmul : PDiv p (3 * k) (f a * ((∏ i ∈ s, (1 + f i)) - 1 - ∑ i ∈ s, f i)) := by
      have hm := hfa.mul hlin
      rwa [show k + 2 * k = 3 * k by omega] at hm
    exact hih.add hp hmul

private lemma PrivBaseKazandzidis.coprime_of_not_dvd {p n : ℕ} (hp : p.Prime) (h : ¬ p ∣ n) : Nat.Coprime n p :=
  (hp.coprime_iff_not_dvd.mpr h).symm

private lemma PrivBaseKazandzidis.coprime_two_of_ge_five {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) : Nat.Coprime 2 p :=
  coprime_of_not_dvd hp (fun hd => by have := Nat.le_of_dvd (by norm_num) hd; omega)

private lemma PrivBaseKazandzidis.coprime_three_of_ge_five {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) : Nat.Coprime 3 p :=
  coprime_of_not_dvd hp (fun hd => by have := Nat.le_of_dvd (by norm_num) hd; omega)

-- ============================================================
-- Step 2: Coprime index sets, bijections, and power-sum congruences
-- ============================================================

private def PrivBaseKazandzidis.USet (p m e : ℕ) : Finset ℕ :=
  (Finset.range (m * p ^ e)).filter (fun t => ¬ p ∣ t)

private lemma PrivBaseKazandzidis.mem_USet {p m e t : ℕ} : t ∈ USet p m e ↔ t < m * p ^ e ∧ ¬ p ∣ t := by
  simp [USet]

private lemma PrivBaseKazandzidis.pos_of_mem_USet {p m e t : ℕ} (ht : t ∈ USet p m e) : 1 ≤ t := by
  have h := (mem_USet.mp ht).2
  by_contra h0
  have ht0 : t = 0 := by omega
  subst ht0
  exact h (dvd_zero p)

private lemma PrivBaseKazandzidis.USet_one_eq_Ico {p : ℕ} (_hp : p.Prime) :
    USet p 1 1 = Finset.Ico 1 p := by
  ext t
  simp only [USet, one_mul, pow_one, Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
  constructor
  · rintro ⟨ht, hnd⟩
    refine ⟨?_, ht⟩
    by_contra h0
    have : t = 0 := by omega
    subst this
    exact hnd (dvd_zero p)
  · rintro ⟨h1, h2⟩
    refine ⟨h2, fun hd => ?_⟩
    have := Nat.le_of_dvd (by omega) hd
    omega

private lemma PrivBaseKazandzidis.sum_USet_split_blocks {R : Type*} [AddCommMonoid R] (p m e : ℕ) (he : 1 ≤ e)
    (f : ℕ → R) :
    (∑ t ∈ USet p m e, f t) =
      ∑ q ∈ Finset.range m, ∑ s ∈ USet p 1 e, f (q * p ^ e + s) := by
  rw [← Finset.sum_product']
  refine Finset.sum_bij (fun t _ => (t / p ^ e, t % p ^ e)) ?_ ?_ ?_ ?_
  · intro t ht
    rw [mem_USet] at ht
    rw [Finset.mem_product, Finset.mem_range, mem_USet, one_mul]
    have hpe : 0 < p ^ e := by
      by_contra h0
      have : p ^ e = 0 := by omega
      rw [this, mul_zero] at ht
      omega
    refine ⟨Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact ht.1), Nat.mod_lt t hpe, ?_⟩
    intro hd
    have hpe_dvd : p ∣ p ^ e := dvd_pow_self p (by omega)
    have hdiv : t = p ^ e * (t / p ^ e) + t % p ^ e := (Nat.div_add_mod t (p ^ e)).symm
    exact ht.2 (by rw [hdiv]; exact dvd_add (dvd_mul_of_dvd_left hpe_dvd _) hd)
  · intro a _ b _ hab
    have h1 : a / p ^ e = b / p ^ e := congrArg Prod.fst hab
    have h2 : a % p ^ e = b % p ^ e := congrArg Prod.snd hab
    rw [← Nat.div_add_mod a (p ^ e), ← Nat.div_add_mod b (p ^ e), h1, h2]
  · intro ⟨q, s⟩ hqs
    rw [Finset.mem_product, Finset.mem_range, mem_USet, one_mul] at hqs
    refine ⟨q * p ^ e + s, ?_, ?_⟩
    · rw [mem_USet]
      refine ⟨?_, ?_⟩
      · calc q * p ^ e + s < q * p ^ e + p ^ e := by omega
          _ = (q + 1) * p ^ e := by ring
          _ ≤ m * p ^ e := Nat.mul_le_mul_right _ (by omega)
      · intro hd
        have hpe_dvd : p ∣ p ^ e := dvd_pow_self p (by omega)
        have hmul : p ∣ q * p ^ e := dvd_mul_of_dvd_right hpe_dvd q
        exact hqs.2.2 ((Nat.dvd_add_right hmul).mp hd)
    · have hpe : 0 < p ^ e := by omega
      ext
      · dsimp
        rw [mul_comm q (p ^ e), Nat.mul_add_div hpe, Nat.div_eq_of_lt hqs.2.1, add_zero]
      · dsimp
        rw [mul_comm q (p ^ e), Nat.mul_add_mod, Nat.mod_eq_of_lt hqs.2.1]
  · intro t _
    dsimp
    rw [mul_comm (t / p ^ e) (p ^ e), Nat.div_add_mod]

private lemma PrivBaseKazandzidis.sum_USet_inv_pow_odd {p m e d : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    (he : 1 ≤ e) (hd : Odd d) :
    PDiv p e (∑ t ∈ USet p m e, ((t : ℚ)⁻¹) ^ d) := by
  have hpair : (∑ t ∈ USet p m e, ((t : ℚ)⁻¹) ^ d) =
      ∑ t ∈ USet p m e, (((m * p ^ e - t : ℕ) : ℚ)⁻¹) ^ d := by
    refine Finset.sum_bij (fun t _ => m * p ^ e - t) ?_ ?_ ?_ ?_
    · intro t ht
      rw [mem_USet] at ht ⊢
      have hpe_dvd : p ∣ m * p ^ e := dvd_mul_of_dvd_right (dvd_pow_self p (by omega)) m
      refine ⟨by have := pos_of_mem_USet (mem_USet.mpr ht); omega, fun hsub => ht.2 ?_⟩
      have hadd : m * p ^ e - t + t = m * p ^ e := Nat.sub_add_cancel (by omega)
      exact (Nat.dvd_add_right hsub).mp (hadd.symm ▸ hpe_dvd)
    · intro a ha b hb hab
      rw [mem_USet] at ha hb
      omega
    · intro t ht
      rw [mem_USet] at ht
      have ht1 := pos_of_mem_USet (mem_USet.mpr ht)
      have hpe_dvd : p ∣ m * p ^ e := dvd_mul_of_dvd_right (dvd_pow_self p (by omega)) m
      refine ⟨m * p ^ e - t, mem_USet.mpr ⟨by omega, fun hsub => ht.2 ?_⟩, by omega⟩
      have hadd : m * p ^ e - t + t = m * p ^ e := Nat.sub_add_cancel (by omega)
      exact (Nat.dvd_add_right hsub).mp (hadd.symm ▸ hpe_dvd)
    · intro t ht
      rw [mem_USet] at ht
      have hsub : m * p ^ e - (m * p ^ e - t) = t := Nat.sub_sub_self (by omega)
      rw [hsub]
  have h2 : (2 : ℚ) * (∑ t ∈ USet p m e, ((t : ℚ)⁻¹) ^ d) =
      ∑ t ∈ USet p m e, (((t : ℚ)⁻¹) ^ d + (((m * p ^ e - t : ℕ) : ℚ)⁻¹) ^ d) := by
    rw [two_mul, Finset.sum_add_distrib]
    congr 1
  apply PDiv.of_mul_nat_coprime (d := 2) (by norm_num) (coprime_two_of_ge_five hp hp5)
  rw [Nat.cast_ofNat, h2]
  apply PDiv.sum hp
  intro t ht
  have htm := mem_USet.mp ht
  have hcop_t : Nat.Coprime t p := coprime_of_not_dvd hp htm.2
  have hpe_dvd : p ∣ m * p ^ e := dvd_mul_of_dvd_right (dvd_pow_self p (by omega)) m
  have hnd_sub : ¬ p ∣ (m * p ^ e - t) := by
    intro hsub
    have hadd : m * p ^ e - t + t = m * p ^ e := Nat.sub_add_cancel (by omega)
    exact htm.2 ((Nat.dvd_add_right hsub).mp (hadd.symm ▸ hpe_dvd))
  have hcop_sub : Nat.Coprime (m * p ^ e - t) p := coprime_of_not_dvd hp hnd_sub
  have ht0 : (t : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := pos_of_mem_USet ht; omega)
  have hsub0 : ((m * p ^ e - t : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hrew : ((t : ℚ)⁻¹) ^ d + (((m * p ^ e - t : ℕ) : ℚ)⁻¹) ^ d =
      (((m * p ^ e - t : ℕ) : ℚ) ^ d + (t : ℚ) ^ d) /
        (((t ^ d * (m * p ^ e - t) ^ d : ℕ) : ℚ)) := by
    rw [inv_pow, inv_pow, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow]
    field_simp [ht0, hsub0]
  rw [hrew]
  have hdvd_nat : (m * p ^ e : ℤ) ∣ ((m * p ^ e - t : ℕ) : ℤ) ^ d + (t : ℤ) ^ d := by
    have hsum : ((m * p ^ e - t : ℕ) : ℤ) + (t : ℤ) = (m * p ^ e : ℤ) := by
      exact_mod_cast Nat.sub_add_cancel (by omega : t ≤ m * p ^ e)
    rw [← hsum]
    exact hd.add_dvd_pow_add_pow _ _
  have hpe_dvd_z : ((p : ℤ) ^ e) ∣ ((m * p ^ e - t : ℕ) : ℤ) ^ d + (t : ℤ) ^ d :=
    dvd_trans ⟨(m : ℤ), by ring⟩ hdvd_nat
  have hnum : PDiv p e ((((m * p ^ e - t : ℕ) : ℚ) ^ d + (t : ℚ) ^ d)) := by
    have := PDiv.intCast_pow_dvd hpe_dvd_z
    simpa using this
  exact hnum.div_nat_coprime ((hcop_t.pow_left d).mul_left (hcop_sub.pow_left d))

private lemma PrivBaseKazandzidis.sum_USet_inv_pow_zmod {p e d : ℕ} (hp : p.Prime) (he : 1 ≤ e) [NeZero (p ^ e)]
    (hz : (∑ u : (ZMod (p ^ e))ˣ, (((u⁻¹ : (ZMod (p ^ e))ˣ) : ZMod (p ^ e)) ^ d)) = 0) :
    PDiv p e (∑ s ∈ USet p 1 e, ((s : ℚ)⁻¹) ^ d) := by
  let S := USet p 1 e
  let D : ℕ := ∏ s ∈ S, s ^ d
  have hcop_s : ∀ s ∈ S, Nat.Coprime s p := fun s hs => coprime_of_not_dvd hp (mem_USet.mp hs).2
  have hcop_D : Nat.Coprime D p := by
    change Nat.Coprime (∏ s ∈ S, s ^ d) p
    exact Nat.Coprime.prod_left fun s hs => (hcop_s s hs).pow_left d
  have hD_pos : ∀ s ∈ S, s ^ d ∣ D := fun s hs => Finset.dvd_prod_of_mem _ hs
  let A : ℕ := ∑ s ∈ S, D / s ^ d
  have hsum_eq : (∑ s ∈ S, ((s : ℚ)⁻¹) ^ d) = (A : ℚ) / (D : ℚ) := by
    have hD0 : (D : ℚ) ≠ 0 := by
      intro h0
      have : D = 0 := by exact_mod_cast h0
      rw [this] at hcop_D
      exact hp.ne_one (by simpa using hcop_D)
    rw [eq_div_iff hD0, Finset.sum_mul]
    simp only [A, Nat.cast_sum]
    refine Finset.sum_congr rfl fun s hs => ?_
    have hs0 : (s : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := pos_of_mem_USet hs; omega)
    have hmul : (D / s ^ d) * s ^ d = D := Nat.div_mul_cancel (hD_pos s hs)
    have hmulq : ((D / s ^ d : ℕ) : ℚ) * (s : ℚ) ^ d = (D : ℚ) := by exact_mod_cast hmul
    rw [inv_pow, ← hmulq]
    field_simp [hs0]
  rw [hsum_eq]
  have hA_zmod : (A : ZMod (p ^ e)) = 0 := by
    have hbij : (A : ZMod (p ^ e)) =
        (D : ZMod (p ^ e)) *
          ∑ u : (ZMod (p ^ e))ˣ, (((u⁻¹ : (ZMod (p ^ e))ˣ) : ZMod (p ^ e)) ^ d) := by
      rw [Finset.mul_sum]
      simp only [A, Nat.cast_sum]
      refine Finset.sum_bij (fun s hs =>
          ZMod.unitOfCoprime s ((hcop_s s hs).pow_right e)) ?_ ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro a ha b hb hab
        have hval : (a : ZMod (p ^ e)) = (b : ZMod (p ^ e)) := by
          have := congrArg Units.val hab
          simpa [ZMod.coe_unitOfCoprime] using this
        have ha_lt : a < p ^ e := by simpa [S, USet] using (mem_USet.mp ha).1
        have hb_lt : b < p ^ e := by simpa [S, USet] using (mem_USet.mp hb).1
        have hmod : a % p ^ e = b % p ^ e := by
          have := (ZMod.natCast_eq_natCast_iff' a b (p ^ e)).mp hval
          exact this
        rwa [Nat.mod_eq_of_lt ha_lt, Nat.mod_eq_of_lt hb_lt] at hmod
      · intro u _
        let s : ℕ := (u : ZMod (p ^ e)).val
        have hs_lt : s < p ^ e := ZMod.val_lt _
        have hs_cast : (s : ZMod (p ^ e)) = (u : ZMod (p ^ e)) := ZMod.natCast_zmod_val _
        have hs_cop : Nat.Coprime s (p ^ e) := by
          have h1 : IsUnit (s : ZMod (p ^ e)) := by rw [hs_cast]; exact u.isUnit
          rwa [ZMod.isUnit_iff_coprime] at h1
        have hs_nd : ¬ p ∣ s := by
          intro hd
          have h1 : p ∣ Nat.gcd s (p ^ e) := Nat.dvd_gcd hd (dvd_pow_self p (by omega))
          rw [hs_cop.gcd_eq_one] at h1
          exact hp.not_dvd_one h1
        refine ⟨s, mem_USet.mpr ⟨by simpa using hs_lt, hs_nd⟩, ?_⟩
        ext
        simp [ZMod.coe_unitOfCoprime, hs_cast]
      · intro s hs
        set u : (ZMod (p ^ e))ˣ := ZMod.unitOfCoprime s ((hcop_s s hs).pow_right e)
        have hu_val : (u : ZMod (p ^ e)) = (s : ZMod (p ^ e)) := ZMod.coe_unitOfCoprime _ _
        have hmul_nat : (D / s ^ d) * s ^ d = D := Nat.div_mul_cancel (hD_pos s hs)
        have hmul_z : ((D / s ^ d : ℕ) : ZMod (p ^ e)) * (u : ZMod (p ^ e)) ^ d =
            (D : ZMod (p ^ e)) := by
          rw [hu_val]
          have hcast : (((D / s ^ d) * s ^ d : ℕ) : ZMod (p ^ e)) = (D : ZMod (p ^ e)) := by
            rw [hmul_nat]
          simpa [Nat.cast_mul, Nat.cast_pow] using hcast
        calc ((D / s ^ d : ℕ) : ZMod (p ^ e))
            = ((D / s ^ d : ℕ) : ZMod (p ^ e)) * ((u : ZMod (p ^ e)) ^ d *
                ((u⁻¹ : (ZMod (p ^ e))ˣ) : ZMod (p ^ e)) ^ d) := by
                rw [← mul_pow, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_pow, mul_one]
          _ = (((D / s ^ d : ℕ) : ZMod (p ^ e)) * (u : ZMod (p ^ e)) ^ d) *
                ((u⁻¹ : (ZMod (p ^ e))ˣ) : ZMod (p ^ e)) ^ d := by ring
          _ = (D : ZMod (p ^ e)) * ((u⁻¹ : (ZMod (p ^ e))ˣ) : ZMod (p ^ e)) ^ d := by
                rw [hmul_z]
    rw [hbij, hz, mul_zero]
  have hdvd : p ^ e ∣ A := (ZMod.natCast_eq_zero_iff A (p ^ e)).mp hA_zmod
  exact (PDiv.natCast_pow_dvd hdvd).div_nat_coprime hcop_D

private lemma PrivBaseKazandzidis.sum_USet_inv_sq {p e : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (he : 1 ≤ e) :
    PDiv p e (∑ s ∈ USet p 1 e, ((s : ℚ)⁻¹) ^ 2) := by
  have : NeZero (p ^ e) := ⟨(pow_pos hp.pos e).ne'⟩
  apply sum_USet_inv_pow_zmod hp he
  have hcop2 : Nat.Coprime 2 (p ^ e) := (coprime_two_of_ge_five hp hp5).pow_right e
  have hcop3 : Nat.Coprime 3 (p ^ e) := (coprime_three_of_ge_five hp hp5).pow_right e
  let u2 : (ZMod (p ^ e))ˣ := ZMod.unitOfCoprime 2 hcop2
  let u3 : (ZMod (p ^ e))ˣ := ZMod.unitOfCoprime 3 hcop3
  set S : ZMod (p ^ e) :=
    ∑ u : (ZMod (p ^ e))ˣ, (((u⁻¹ : (ZMod (p ^ e))ˣ) : ZMod (p ^ e)) ^ 2)
  have hshift : ((u2 : ZMod (p ^ e)) ^ 2) * S = S := by
    simp only [S, Finset.mul_sum]
    refine Finset.sum_bij (fun u _ => u2⁻¹ * u) (fun _ _ => Finset.mem_univ _)
      (fun a _ b _ h => by exact mul_left_cancel h)
      (fun u _ => ⟨u2 * u, Finset.mem_univ _, by group⟩) ?_
    intro u _
    rw [mul_inv_rev, inv_inv, Units.val_mul, mul_pow, mul_comm]
  have h4 : (u2 : ZMod (p ^ e)) ^ 2 = (4 : ZMod (p ^ e)) := by
    have : (u2 : ZMod (p ^ e)) = (2 : ZMod (p ^ e)) := by
      simp [u2]
    rw [this]; norm_num
  have h3S : (u3 : ZMod (p ^ e)) * S = 0 := by
    have hu3 : (u3 : ZMod (p ^ e)) = (3 : ZMod (p ^ e)) := by
      simp [u3]
    rw [hu3]
    rw [h4] at hshift
    have : (4 : ZMod (p ^ e)) * S - 1 * S = 0 := by rw [hshift, one_mul, sub_self]
    have h3 : ((4 : ZMod (p ^ e)) - 1) * S = 0 := by linear_combination this
    norm_num at h3
    exact h3
  have := congrArg (fun x => ((u3⁻¹ : (ZMod (p ^ e))ˣ) : ZMod (p ^ e)) * x) h3S
  simpa [← mul_assoc, ← Units.val_mul] using this

private def PrivBaseKazandzidis.E1 (p u : ℕ) : ℚ := ∑ t ∈ USet p u 1, (t : ℚ)⁻¹

private def PrivBaseKazandzidis.S2 (p e : ℕ) : ℚ := ∑ s ∈ USet p 1 e, ((s : ℚ)⁻¹) ^ 2

private lemma PrivBaseKazandzidis.sum_USet_inv_sq_blocks {p m e : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (he : 1 ≤ e) :
    PDiv p (2 * e) ((∑ t ∈ USet p m e, ((t : ℚ)⁻¹) ^ 2) - (m : ℚ) * S2 p e) := by
  rw [sum_USet_split_blocks p m e he]
  have hm : (m : ℚ) * S2 p e = ∑ q ∈ Finset.range m, S2 p e := by simp
  rw [hm, ← Finset.sum_sub_distrib]
  apply PDiv.sum hp
  intro q _
  simp only [S2]
  have hodd : PDiv p e (∑ s ∈ USet p 1 e, ((s : ℚ)⁻¹) ^ 3) :=
    sum_USet_inv_pow_odd hp hp5 he ⟨1, by norm_num⟩
  have hlin : PDiv p (2 * e) (2 * (q : ℚ) * (p : ℚ) ^ e * ∑ s ∈ USet p 1 e, ((s : ℚ)⁻¹) ^ 3) := by
    have h2q : PDiv p 0 (2 * (q : ℚ)) := PDiv.of_int_eq (2 * (q : ℤ)) (by push_cast; ring)
    have h1 : PDiv p e (2 * (q : ℚ) * (p : ℚ) ^ e) := h2q.zero_mul (PDiv.pow_p p e)
    simpa [two_mul] using h1.mul hodd
  have hrem : PDiv p (2 * e)
      (((∑ s ∈ USet p 1 e, (((q * p ^ e + s : ℕ) : ℚ)⁻¹) ^ 2) -
        ∑ s ∈ USet p 1 e, ((s : ℚ)⁻¹) ^ 2) +
        2 * (q : ℚ) * (p : ℚ) ^ e * ∑ s ∈ USet p 1 e, ((s : ℚ)⁻¹) ^ 3) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    apply PDiv.sum hp
    intro s hs
    have hsm := mem_USet.mp hs
    have hcs : Nat.Coprime s p := coprime_of_not_dvd hp hsm.2
    have hnd_qs : ¬ p ∣ (q * p ^ e + s) := by
      intro hd
      have hpe : p ∣ q * p ^ e := dvd_mul_of_dvd_right (dvd_pow_self p (by omega)) q
      exact hsm.2 ((Nat.dvd_add_right hpe).mp hd)
    have hcqs : Nat.Coprime (q * p ^ e + s) p := coprime_of_not_dvd hp hnd_qs
    have hs0 : (s : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := pos_of_mem_USet hs; omega)
    have hqs0 : ((q * p ^ e + s : ℕ) : ℚ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (by have := pos_of_mem_USet hs; omega)
    have hrew : (((q * p ^ e + s : ℕ) : ℚ)⁻¹) ^ 2 - ((s : ℚ)⁻¹) ^ 2 +
        2 * (q : ℚ) * (p : ℚ) ^ e * ((s : ℚ)⁻¹) ^ 3 =
        (p : ℚ) ^ (2 * e) * ((q : ℚ) ^ 2 * (3 * (s : ℚ) + 2 * (q : ℚ) * (p : ℚ) ^ e)) /
          (((s ^ 3 * (q * p ^ e + s) ^ 2 : ℕ) : ℚ)) := by
      push_cast
      field_simp [hs0, hqs0]
      rw [show (p : ℚ) ^ (2 * e) = ((p : ℚ) ^ e) ^ 2 by rw [← pow_mul, mul_comm]]
      ring
    rw [hrew]
    have hpoly : PDiv p 0 ((q : ℚ) ^ 2 * (3 * (s : ℚ) + 2 * (q : ℚ) * (p : ℚ) ^ e)) :=
      PDiv.of_int_eq ((q : ℤ) ^ 2 * (3 * (s : ℤ) + 2 * (q : ℤ) * (p : ℤ) ^ e)) (by push_cast; ring)
    exact ((PDiv.pow_p p (2 * e)).mul_zero hpoly).div_nat_coprime
      ((hcs.pow_left 3).mul_left (hcqs.pow_left 2))
  simpa using hrem.sub hp hlin

private lemma PrivBaseKazandzidis.E1_cong_general {p m v : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) :
    PDiv p (3 * (v + 1)) (2 * E1 p (m * p ^ v) +
      ((m : ℚ) ^ 2) * (p : ℚ) ^ (v + 1) * S2 p (v + 1)) := by
  let e := v + 1
  have he : 1 ≤ e := by omega
  have hUSet : USet p (m * p ^ v) 1 = USet p m e := by
    simp only [USet, e, pow_succ, pow_zero, one_mul, mul_assoc]
  have hE1 : E1 p (m * p ^ v) = ∑ t ∈ USet p m e, (t : ℚ)⁻¹ := by
    simp only [E1, hUSet]
  rw [hE1]
  have hpair : (∑ t ∈ USet p m e, (t : ℚ)⁻¹) =
      ∑ t ∈ USet p m e, ((m * p ^ e - t : ℕ) : ℚ)⁻¹ := by
    refine Finset.sum_bij (fun t _ => m * p ^ e - t) ?_ ?_ ?_ ?_
    · intro t ht
      rw [mem_USet] at ht ⊢
      have hpe_dvd : p ∣ m * p ^ e := dvd_mul_of_dvd_right (dvd_pow_self p (by omega)) m
      refine ⟨by have := pos_of_mem_USet (mem_USet.mpr ht); omega, fun hsub => ht.2 ?_⟩
      have hadd : m * p ^ e - t + t = m * p ^ e := Nat.sub_add_cancel (by omega)
      exact (Nat.dvd_add_right hsub).mp (hadd.symm ▸ hpe_dvd)
    · intro a ha b hb hab; rw [mem_USet] at ha hb; omega
    · intro t ht
      rw [mem_USet] at ht
      have ht1 := pos_of_mem_USet (mem_USet.mpr ht)
      have hpe_dvd : p ∣ m * p ^ e := dvd_mul_of_dvd_right (dvd_pow_self p (by omega)) m
      refine ⟨m * p ^ e - t, mem_USet.mpr ⟨by omega, fun hsub => ht.2 ?_⟩, by omega⟩
      have hadd : m * p ^ e - t + t = m * p ^ e := Nat.sub_add_cancel (by omega)
      exact (Nat.dvd_add_right hsub).mp (hadd.symm ▸ hpe_dvd)
    · intro t ht; rw [mem_USet] at ht; rw [Nat.sub_sub_self (by omega)]
  have h2E : (2 : ℚ) * (∑ t ∈ USet p m e, (t : ℚ)⁻¹) =
      ((m : ℚ) * (p : ℚ) ^ e) *
        ∑ t ∈ USet p m e, ((t : ℚ) * ((m * p ^ e - t : ℕ) : ℚ))⁻¹ := by
    rw [two_mul, Finset.mul_sum]
    conv_lhs => arg 2; rw [hpair]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun t ht => ?_
    have htm := mem_USet.mp ht
    have ht0 : (t : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := pos_of_mem_USet ht; omega)
    have hsub0 : ((m * p ^ e - t : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hadd : ((m * p ^ e - t : ℕ) : ℚ) + (t : ℚ) = (m : ℚ) * (p : ℚ) ^ e := by
      have := Nat.sub_add_cancel (by omega : t ≤ m * p ^ e)
      exact_mod_cast this
    field_simp [ht0, hsub0]
    linarith
  have hterm_id : PDiv p (3 * e)
      (2 * (∑ t ∈ USet p m e, (t : ℚ)⁻¹) +
        (m : ℚ) * (p : ℚ) ^ e * (∑ t ∈ USet p m e, ((t : ℚ)⁻¹) ^ 2) +
        (m : ℚ) ^ 2 * (p : ℚ) ^ (2 * e) * (∑ t ∈ USet p m e, ((t : ℚ)⁻¹) ^ 3)) := by
    rw [h2E, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
        ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    apply PDiv.sum hp
    intro t ht
    have htm := mem_USet.mp ht
    have hct : Nat.Coprime t p := coprime_of_not_dvd hp htm.2
    have hpe_dvd : p ∣ m * p ^ e := dvd_mul_of_dvd_right (dvd_pow_self p (by omega)) m
    have hnd_sub : ¬ p ∣ (m * p ^ e - t) := by
      intro hsub
      have hadd : m * p ^ e - t + t = m * p ^ e := Nat.sub_add_cancel (by omega)
      exact htm.2 ((Nat.dvd_add_right hsub).mp (hadd.symm ▸ hpe_dvd))
    have hcsub : Nat.Coprime (m * p ^ e - t) p := coprime_of_not_dvd hp hnd_sub
    have ht0 : (t : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := pos_of_mem_USet ht; omega)
    have hsub0 : ((m * p ^ e - t : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hsub_cast : ((m * p ^ e - t : ℕ) : ℚ) = (m : ℚ) * (p : ℚ) ^ e - (t : ℚ) := by
      have := Nat.cast_sub (R := ℚ) (by omega : t ≤ m * p ^ e)
      simpa [Nat.cast_mul, Nat.cast_pow] using this
    have hrew : (m : ℚ) * (p : ℚ) ^ e * ((t : ℚ) * ((m * p ^ e - t : ℕ) : ℚ))⁻¹ +
        (m : ℚ) * (p : ℚ) ^ e * ((t : ℚ)⁻¹) ^ 2 +
        (m : ℚ) ^ 2 * (p : ℚ) ^ (2 * e) * ((t : ℚ)⁻¹) ^ 3 =
        (p : ℚ) ^ (3 * e) * (m : ℚ) ^ 3 / (((t ^ 3 * (m * p ^ e - t) : ℕ) : ℚ)) := by
      push_cast
      field_simp [ht0, hsub0]
      rw [hsub_cast,
          show (p : ℚ) ^ (2 * e) = ((p : ℚ) ^ e) ^ 2 by rw [← pow_mul, mul_comm],
          show (p : ℚ) ^ (3 * e) = ((p : ℚ) ^ e) ^ 3 by rw [← pow_mul, mul_comm]]
      ring
    rw [hrew]
    exact ((PDiv.pow_p p (3 * e)).mul_zero (PDiv.of_int_eq ((m : ℤ) ^ 3) (by push_cast; ring))).div_nat_coprime
      ((hct.pow_left 3).mul_left hcsub)
  have hmid : PDiv p (3 * e) ((m : ℚ) ^ 2 * (p : ℚ) ^ (2 * e) *
      ∑ t ∈ USet p m e, ((t : ℚ)⁻¹) ^ 3) := by
    have h1 : PDiv p (2 * e) ((m : ℚ) ^ 2 * (p : ℚ) ^ (2 * e)) :=
      (PDiv.of_int_eq ((m : ℤ) ^ 2) (by push_cast; ring)).zero_mul (PDiv.pow_p p (2 * e))
    have h2 : PDiv p e (∑ t ∈ USet p m e, ((t : ℚ)⁻¹) ^ 3) :=
      sum_USet_inv_pow_odd hp hp5 he ⟨1, by norm_num⟩
    have hm := h1.mul h2
    rwa [show 2 * e + e = 3 * e by omega] at hm
  have hsq : PDiv p (3 * e) ((m : ℚ) * (p : ℚ) ^ e *
      ((∑ t ∈ USet p m e, ((t : ℚ)⁻¹) ^ 2) - (m : ℚ) * S2 p e)) := by
    have h1 : PDiv p e ((m : ℚ) * (p : ℚ) ^ e) :=
      (PDiv.natCast p m).zero_mul (PDiv.pow_p p e)
    have hm := h1.mul (sum_USet_inv_sq_blocks (m := m) hp hp5 he)
    rwa [show e + 2 * e = 3 * e by omega] at hm
  have hcomb : 2 * (∑ t ∈ USet p m e, (t : ℚ)⁻¹) + (m : ℚ) ^ 2 * (p : ℚ) ^ e * S2 p e =
      (2 * (∑ t ∈ USet p m e, (t : ℚ)⁻¹) +
        (m : ℚ) * (p : ℚ) ^ e * (∑ t ∈ USet p m e, ((t : ℚ)⁻¹) ^ 2) +
        (m : ℚ) ^ 2 * (p : ℚ) ^ (2 * e) * (∑ t ∈ USet p m e, ((t : ℚ)⁻¹) ^ 3)) -
      (m : ℚ) ^ 2 * (p : ℚ) ^ (2 * e) * (∑ t ∈ USet p m e, ((t : ℚ)⁻¹) ^ 3) -
      (m : ℚ) * (p : ℚ) ^ e * ((∑ t ∈ USet p m e, ((t : ℚ)⁻¹) ^ 2) - (m : ℚ) * S2 p e) := by ring
  rw [hcomb]
  exact (hterm_id.sub hp hmid).sub hp hsq

private lemma PrivBaseKazandzidis.E1_pdiv_bound {p m v : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) :
    PDiv p (2 * v + 2) (E1 p (m * p ^ v)) := by
  have h1 := E1_cong_general (p := p) (m := m) (v := v) hp hp5
  have hS2 : PDiv p (v + 1) (S2 p (v + 1)) := sum_USet_inv_sq hp hp5 (by omega)
  have h2 : PDiv p (2 * v + 2) ((m : ℚ) ^ 2 * (p : ℚ) ^ (v + 1) * S2 p (v + 1)) := by
    have ha : PDiv p (v + 1) ((m : ℚ) ^ 2 * (p : ℚ) ^ (v + 1)) :=
      (PDiv.of_int_eq ((m : ℤ) ^ 2) (by push_cast; ring)).zero_mul (PDiv.pow_p p (v + 1))
    have hm := ha.mul hS2
    rwa [show v + 1 + (v + 1) = 2 * v + 2 by omega] at hm
  have h2E : PDiv p (2 * v + 2) (2 * E1 p (m * p ^ v)) := by
    have := (h1.mono (by omega : 2 * v + 2 ≤ 3 * (v + 1))).sub hp h2
    simpa using this
  exact PDiv.of_mul_nat_coprime (d := 2) (by norm_num) (coprime_two_of_ge_five hp hp5)
    (by simpa using h2E)

-- ============================================================
-- Step 7: Product identities for binomial coefficients
-- ============================================================

private lemma PrivBaseKazandzidis.choose_add_eq_prod (n u : ℕ) :
    (((n + u).choose u : ℕ) : ℚ) = ∏ i ∈ Finset.Icc 1 u, ((n + i : ℚ) / (i : ℚ)) := by
  induction u with
  | zero => simp
  | succ u ih =>
    have hIcc : Finset.Icc 1 (u + 1) = insert (u + 1) (Finset.Icc 1 u) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIcc, Finset.prod_insert (by simp)]
    rw [← ih]
    have hrec : (n + (u + 1)).choose (u + 1) * (u + 1) = (n + u).choose u * (n + u + 1) := by
      have h1 := Nat.add_one_mul_choose_eq (n + u) u
      have h2 : (n + u).choose u * (n + u + 1) = (n + u + 1) * (n + u).choose u := mul_comm _ _
      have h3 : (n + (u + 1)).choose (u + 1) * (u + 1) = (u + 1) * (n + u + 1).choose (u + 1) := by
        rw [mul_comm, Nat.add_assoc]
      linarith
    have hu1 : ((u + 1 : ℕ) : ℚ) ≠ 0 := by positivity
    have hrecQ : (((n + (u + 1)).choose (u + 1) : ℕ) : ℚ) * ((u + 1 : ℕ) : ℚ) =
        (((n + u).choose u : ℕ) : ℚ) * ((n + u + 1 : ℕ) : ℚ) := by
      exact_mod_cast hrec
    field_simp [hu1]
    push_cast at hrecQ ⊢
    linarith

private lemma PrivBaseKazandzidis.Icc_split_dvd_prod {R : Type*} [CommMonoid R] (p u : ℕ) (hp : p.Prime)
    (f : ℕ → R) :
    ∏ i ∈ Finset.Icc 1 u, f i =
      (∏ t ∈ Finset.Icc 1 (u / p), f (p * t)) *
        (∏ i ∈ (Finset.Icc 1 u).filter (fun i => ¬ p ∣ i), f i) := by
  have hpart := (Finset.prod_filter_mul_prod_filter_not (Finset.Icc 1 u) (fun i => p ∣ i) f).symm
  rw [hpart]
  congr 1
  refine Finset.prod_bij (fun i _ => i / p) ?_ ?_ ?_ ?_
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_Icc] at hi ⊢
    rcases hi.2 with ⟨k, rfl⟩
    have hk : 1 ≤ k := by nlinarith [hp.pos]
    have hdiv : p * k / p = k := Nat.mul_div_cancel_left k hp.pos
    rw [hdiv]
    exact ⟨hk, (Nat.le_div_iff_mul_le hp.pos).mpr (by linarith)⟩
  · intro a ha b hb hab
    simp only [Finset.mem_filter] at ha hb
    have h1 := Nat.mul_div_cancel' ha.2
    have h2 := Nat.mul_div_cancel' hb.2
    linarith [congrArg (p * ·) hab]
  · intro t ht
    simp only [Finset.mem_Icc] at ht
    have hle : p * t ≤ u := by
      have := (Nat.le_div_iff_mul_le hp.pos).mp ht.2
      linarith
    refine ⟨p * t, ?_, Nat.mul_div_cancel_left t hp.pos⟩
    simp only [Finset.mem_filter, Finset.mem_Icc]
    exact ⟨⟨by nlinarith [hp.two_le], hle⟩, ⟨t, rfl⟩⟩
  · intro i hi
    simp only [Finset.mem_filter] at hi
    rw [Nat.mul_div_cancel' hi.2]

private lemma PrivBaseKazandzidis.filter_Icc_p_mul_eq_USet (p b : ℕ) (_hp : p.Prime) :
    (Finset.Icc 1 (p * b)).filter (fun i => ¬ p ∣ i) = USet p b 1 := by
  ext t
  simp only [Finset.mem_filter, Finset.mem_Icc, mem_USet, pow_one]
  have hpb : b * p = p * b := mul_comm b p
  constructor
  · rintro ⟨⟨_, hle⟩, hnd⟩
    refine ⟨?_, hnd⟩
    have hne : t ≠ p * b := fun h => hnd (h ▸ dvd_mul_right p b)
    omega
  · rintro ⟨hlt, hnd⟩
    have ht1 : 1 ≤ t := by
      by_contra h0
      have : t = 0 := by omega
      exact hnd (this ▸ dvd_zero p)
    exact ⟨⟨ht1, by linarith⟩, hnd⟩

private lemma PrivBaseKazandzidis.choose_p_mul_eq_choose_mul_prod (p a b : ℕ) (hp : p.Prime) (hba : b ≤ a) :
    (((p * a).choose (p * b) : ℕ) : ℚ) =
      ((a.choose b : ℕ) : ℚ) *
        ∏ t ∈ USet p b 1, (1 + ((p * (a - b) : ℕ) : ℚ) / (t : ℚ)) := by
  set d := a - b
  have ha : d + b = a := Nat.sub_add_cancel hba
  have hpa : p * d + p * b = p * a := by rw [← mul_add, ha]
  rw [← hpa, ← ha, choose_add_eq_prod, choose_add_eq_prod]
  rw [Icc_split_dvd_prod p (p * b) hp]
  rw [Nat.mul_div_cancel_left b hp.pos, filter_Icc_p_mul_eq_USet p b hp]
  congr 1
  · refine Finset.prod_congr rfl fun t ht => ?_
    have hp0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
    have ht0 : (t : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by simp only [Finset.mem_Icc] at ht; omega)
    push_cast
    field_simp [hp0, ht0]
  · refine Finset.prod_congr rfl fun t ht => ?_
    have ht0 : (t : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := pos_of_mem_USet ht; omega)
    push_cast
    field_simp [ht0]
    ring

private lemma PrivBaseKazandzidis.card_USet_one_even (p b : ℕ) (hp : p.Prime) (hp5 : 5 ≤ p) :
    Even (USet p b 1).card := by
  have hcard : (USet p b 1).card = b * (p - 1) := by
    have hsum : (USet p b 1).card = ∑ _t ∈ USet p b 1, (1 : ℕ) := by simp
    rw [hsum, sum_USet_split_blocks p b 1 le_rfl]
    simp only [Finset.sum_const, smul_eq_mul, mul_one, Finset.card_range]
    rw [USet_one_eq_Ico hp, Nat.card_Ico]
  rw [hcard]
  have hp_odd : Odd p := hp.odd_of_ne_two (by omega)
  rcases hp_odd with ⟨k, rfl⟩
  rw [Nat.add_sub_cancel]
  exact ⟨b * k, by ring⟩

private lemma PrivBaseKazandzidis.prod_USet_pos_eq_neg (p a b : ℕ) (hp : p.Prime) (hp5 : 5 ≤ p) (hba : b ≤ a) :
    (∏ t ∈ USet p b 1, (1 + ((p * (a - b) : ℕ) : ℚ) / (t : ℚ))) =
      ∏ s ∈ USet p b 1, (1 + ((-(p * a : ℤ) : ℚ)) / (s : ℚ)) := by
  have hpb_eq : b * p = p * b := mul_comm b p
  have h1 : ∀ t ∈ USet p b 1,
      (1 + ((p * (a - b) : ℕ) : ℚ) / (t : ℚ)) =
        (((p * a : ℚ) - ((p * b - t : ℕ) : ℚ)) / (t : ℚ)) := by
    intro t ht
    have htm := mem_USet.mp ht
    have ht0 : (t : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := pos_of_mem_USet ht; omega)
    have hle_tb : t ≤ p * b := by rw [pow_one] at htm; linarith
    have hcast1 : ((p * (a - b) : ℕ) : ℚ) = (p : ℚ) * ((a : ℚ) - (b : ℚ)) := by
      rw [Nat.cast_mul, Nat.cast_sub hba]
    have hcast2 : ((p * b - t : ℕ) : ℚ) = (p : ℚ) * (b : ℚ) - (t : ℚ) := by
      rw [Nat.cast_sub hle_tb, Nat.cast_mul]
    rw [hcast1, hcast2]
    field_simp [ht0]
    ring
  rw [Finset.prod_congr rfl h1, Finset.prod_div_distrib]
  have hnum : (∏ t ∈ USet p b 1, ((p * a : ℚ) - ((p * b - t : ℕ) : ℚ))) =
      ∏ s ∈ USet p b 1, ((p * a : ℚ) - (s : ℚ)) := by
    refine Finset.prod_bij (fun t _ => p * b - t) ?_ ?_ ?_ ?_
    · intro t ht
      rw [mem_USet] at ht ⊢
      rw [pow_one, hpb_eq] at ht ⊢
      have ht1 := pos_of_mem_USet (mem_USet.mpr (by rw [pow_one, hpb_eq]; exact ht))
      have hpb : p ∣ p * b := dvd_mul_right p b
      refine ⟨by omega, fun hsub => ht.2 ?_⟩
      have hadd : p * b - t + t = p * b := Nat.sub_add_cancel (by omega)
      exact (Nat.dvd_add_right hsub).mp (hadd.symm ▸ hpb)
    · intro x hx y hy hxy
      rw [mem_USet, pow_one, hpb_eq] at hx hy; omega
    · intro s hs
      rw [mem_USet, pow_one, hpb_eq] at hs
      have hs1 := pos_of_mem_USet (mem_USet.mpr (by rw [pow_one, hpb_eq]; exact hs))
      have hpb : p ∣ p * b := dvd_mul_right p b
      refine ⟨p * b - s, mem_USet.mpr ⟨by rw [pow_one, hpb_eq]; omega, fun hsub => hs.2 ?_⟩, by omega⟩
      have hadd : p * b - s + s = p * b := Nat.sub_add_cancel (by omega)
      exact (Nat.dvd_add_right hsub).mp (hadd.symm ▸ hpb)
    · intro _ _; rfl
  rw [hnum, ← Finset.prod_div_distrib]
  have h2 : ∀ s ∈ USet p b 1,
      ((p * a : ℚ) - (s : ℚ)) / (s : ℚ) = (-1 : ℚ) * (1 + ((-(p * a : ℤ) : ℚ)) / (s : ℚ)) := by
    intro s hs
    have hs0 : (s : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := pos_of_mem_USet hs; omega)
    push_cast
    field_simp [hs0]
    ring
  rw [Finset.prod_congr rfl h2, Finset.prod_mul_distrib, Finset.prod_const]
  have hev := card_USet_one_even p b hp hp5
  rw [hev.neg_one_pow, one_mul]

-- ============================================================
-- Step 8: Kazandzidis's congruence via PDiv
-- ============================================================

private lemma PrivBaseKazandzidis.prod_one_add_c_div_pdiv {p b x y : ℕ} {c : ℤ}
    (hp : p.Prime) (hp5 : 5 ≤ p) (hxy : x ≤ y)
    (hbx : p ^ x ∣ b) (hcy : (p : ℤ) ^ (y + 1) ∣ c) :
    PDiv p (2 * x + y + 3)
      ((∏ t ∈ USet p b 1, (1 + (c : ℚ) / (t : ℚ))) - 1) := by
  rcases hbx with ⟨m, rfl⟩
  have hbm : p ^ x * m = m * p ^ x := mul_comm _ _
  rw [hbm]
  have hUSet : USet p (m * p ^ x) 1 = USet p m (x + 1) := by
    simp only [USet, pow_succ, pow_zero, one_mul, mul_assoc]
  have hf : ∀ t ∈ USet p (m * p ^ x) 1, PDiv p (y + 1) ((c : ℚ) / (t : ℚ)) := by
    intro t ht
    have htm := mem_USet.mp ht
    exact (PDiv.intCast_pow_dvd hcy).div_nat_coprime (coprime_of_not_dvd hp htm.2)
  have hquad := prod_one_add_sub_quad hp (by omega) (USet p (m * p ^ x) 1)
    (fun t => (c : ℚ) / (t : ℚ)) hf
  have hrem : PDiv p (2 * x + y + 3)
      ((∏ t ∈ USet p (m * p ^ x) 1, (1 + (c : ℚ) / (t : ℚ))) - 1 -
        (∑ t ∈ USet p (m * p ^ x) 1, (c : ℚ) / (t : ℚ)) -
        ((∑ t ∈ USet p (m * p ^ x) 1, (c : ℚ) / (t : ℚ)) ^ 2 -
          ∑ t ∈ USet p (m * p ^ x) 1, ((c : ℚ) / (t : ℚ)) ^ 2) / 2) :=
    hquad.mono (by omega)
  have hsum1 : ∑ t ∈ USet p (m * p ^ x) 1, (c : ℚ) / (t : ℚ) = (c : ℚ) * E1 p (m * p ^ x) := by
    simp only [E1, div_eq_mul_inv, ← Finset.mul_sum]
  have hsum2 : ∑ t ∈ USet p (m * p ^ x) 1, ((c : ℚ) / (t : ℚ)) ^ 2 =
      (c : ℚ) ^ 2 * ∑ t ∈ USet p m (x + 1), ((t : ℚ)⁻¹) ^ 2 := by
    rw [hUSet, Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ => by ring
  have hE1 : PDiv p (2 * x + 2) (E1 p (m * p ^ x)) := E1_pdiv_bound hp hp5
  have hc : PDiv p (y + 1) (c : ℚ) := PDiv.intCast_pow_dvd hcy
  have hlin : PDiv p (2 * x + y + 3) ((c : ℚ) * E1 p (m * p ^ x)) := by
    have hm := hc.mul hE1
    rwa [show y + 1 + (2 * x + 2) = 2 * x + y + 3 by omega] at hm
  have hE2 : PDiv p (x + 1) (∑ t ∈ USet p m (x + 1), ((t : ℚ)⁻¹) ^ 2) := by
    have hblk := (sum_USet_inv_sq_blocks (p := p) (m := m) (e := x + 1) hp hp5 (by omega)).mono
      (by omega : x + 1 ≤ 2 * (x + 1))
    have hS2 : PDiv p (x + 1) ((m : ℚ) * S2 p (x + 1)) :=
      (PDiv.natCast p m).zero_mul (sum_USet_inv_sq hp hp5 (by omega))
    simpa using hblk.add hp hS2
  have hq1 : PDiv p (2 * x + y + 3) (((c : ℚ) * E1 p (m * p ^ x)) ^ 2) := by
    have hp2 := hlin.pow 2
    exact hp2.mono (by omega)
  have hq2 : PDiv p (2 * x + y + 3)
      ((c : ℚ) ^ 2 * ∑ t ∈ USet p m (x + 1), ((t : ℚ)⁻¹) ^ 2) := by
    have hc2 := hc.pow 2
    have hm := hc2.mul hE2
    exact hm.mono (by omega)
  have hq_div : PDiv p (2 * x + y + 3)
      ((((c : ℚ) * E1 p (m * p ^ x)) ^ 2 -
        (c : ℚ) ^ 2 * ∑ t ∈ USet p m (x + 1), ((t : ℚ)⁻¹) ^ 2) / 2) := by
    simpa using (hq1.sub hp hq2).div_nat_coprime (d := 2) (coprime_two_of_ge_five hp hp5)
  rw [hsum1, hsum2] at hrem
  have hdecomp : (∏ t ∈ USet p (m * p ^ x) 1, (1 + (c : ℚ) / (t : ℚ))) - 1 =
      ((∏ t ∈ USet p (m * p ^ x) 1, (1 + (c : ℚ) / (t : ℚ))) - 1 -
        (c : ℚ) * E1 p (m * p ^ x) -
        (((c : ℚ) * E1 p (m * p ^ x)) ^ 2 -
          (c : ℚ) ^ 2 * ∑ t ∈ USet p m (x + 1), ((t : ℚ)⁻¹) ^ 2) / 2) +
      (c : ℚ) * E1 p (m * p ^ x) +
      (((c : ℚ) * E1 p (m * p ^ x)) ^ 2 -
        (c : ℚ) ^ 2 * ∑ t ∈ USet p m (x + 1), ((t : ℚ)⁻¹) ^ 2) / 2 := by ring
  rw [hdecomp]
  exact (hrem.add hp hlin).add hp hq_div

lemma kazandzidis_choose_pdiv {p a b x y : ℕ}
    (hp : p.Prime) (hp5 : 5 ≤ p) (hba : b ≤ a) (hxy : x ≤ y)
    (hax : p ^ x ∣ a) (hbx : p ^ x ∣ b)
    (hy : p ^ y ∣ a ∨ p ^ y ∣ b ∨ p ^ y ∣ (a - b)) :
    PDiv p (2 * x + y + 3)
      ((((p * a).choose (p * b) : ℕ) : ℚ) / ((a.choose b : ℕ) : ℚ) - 1) := by
  have hpos : 0 < a.choose b := Nat.choose_pos hba
  have hne : ((a.choose b : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hpos.ne'
  have hratio : (((p * a).choose (p * b) : ℕ) : ℚ) / ((a.choose b : ℕ) : ℚ) =
      ∏ t ∈ USet p b 1, (1 + ((p * (a - b) : ℕ) : ℚ) / (t : ℚ)) := by
    rw [choose_p_mul_eq_choose_mul_prod p a b hp hba]
    exact mul_div_cancel_left₀ _ hne
  rcases hy with hya | hyb | hyd
  · rw [hratio, prod_USet_pos_eq_neg p a b hp hp5 hba]
    have hcy : (p : ℤ) ^ (y + 1) ∣ -(p * a : ℤ) := by
      rcases hya with ⟨k, rfl⟩
      refine ⟨-(k : ℤ), ?_⟩
      push_cast
      ring
    exact prod_one_add_c_div_pdiv hp hp5 hxy hbx hcy
  · have hsym1 : (p * a).choose (p * b) = (p * a).choose (p * (a - b)) := by
      rw [← Nat.choose_symm (Nat.mul_le_mul_left p hba)]
      congr 1; exact (Nat.mul_sub_left_distrib p a b).symm
    have hsym2 : a.choose b = a.choose (a - b) := (Nat.choose_symm hba).symm
    rw [hsym1, hsym2]
    have hne' : ((a.choose (a - b) : ℕ) : ℚ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.choose_pos (Nat.sub_le a b)).ne'
    have hratio' : (((p * a).choose (p * (a - b)) : ℕ) : ℚ) / ((a.choose (a - b) : ℕ) : ℚ) =
        ∏ t ∈ USet p (a - b) 1, (1 + ((p * (a - (a - b)) : ℕ) : ℚ) / (t : ℚ)) := by
      rw [choose_p_mul_eq_choose_mul_prod p a (a - b) hp (Nat.sub_le a b)]
      exact mul_div_cancel_left₀ _ hne'
    rw [hratio', Nat.sub_sub_self hba]
    have hdx : p ^ x ∣ a - b := Nat.dvd_sub hax hbx
    have hcy : (p : ℤ) ^ (y + 1) ∣ ((p * b : ℕ) : ℤ) := by
      rcases hyb with ⟨k, rfl⟩
      refine ⟨(k : ℤ), ?_⟩
      push_cast; ring
    have hcast : ∀ t ∈ USet p (a - b) 1,
        (1 + ((p * b : ℕ) : ℚ) / (t : ℚ)) = (1 + (((p * b : ℕ) : ℤ) : ℚ) / (t : ℚ)) := by
      intro t _; push_cast; rfl
    rw [Finset.prod_congr rfl hcast]
    exact prod_one_add_c_div_pdiv hp hp5 hxy hdx hcy
  · rw [hratio]
    have hcy : (p : ℤ) ^ (y + 1) ∣ ((p * (a - b) : ℕ) : ℤ) := by
      rcases hyd with ⟨k, hk⟩
      refine ⟨(k : ℤ), ?_⟩
      rw [hk]
      push_cast; ring
    have hcast : ∀ t ∈ USet p b 1,
        (1 + ((p * (a - b) : ℕ) : ℚ) / (t : ℚ)) =
          (1 + (((p * (a - b) : ℕ) : ℤ) : ℚ) / (t : ℚ)) := by
      intro t _; push_cast; rfl
    rw [Finset.prod_congr rfl hcast]
    exact prod_one_add_c_div_pdiv hp hp5 hxy hbx hcy

-- ============================================================
end A362728Kaz

end

/- base.RawQuadratic -/
section

open Finset OMA.S_oeis_a362728

namespace A362728Quad

def weight (N j : ℕ) : ℤ :=
  if j = 0 then 0 else (N.choose j : ℤ)^2 * Ring.choose ((j:ℤ)+N-1) N

lemma c_sum {N : ℕ} (hN : 0 < N) :
    (A108628 (N-1) : ℤ) = ∑ j ∈ range (N+1), weight N j := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hN.ne'
  rw [show n.succ-1=n by omega, ← alternate_eq, alternate, Nat.cast_sum]
  apply sum_congr rfl
  intro j hj
  by_cases hz : j = 0
  · simp [weight, hz]
  · have h1 : n+1 ≤ n+j := by omega
    have h2 : n+j-(n+1) = j-1 := by omega
    have he : (j:ℤ)+(n+1:ℕ)-1 = ((n+j:ℕ) : ℤ) := by push_cast; ring
    simp only [weight, if_neg hz, Nat.cast_mul, Nat.cast_pow, he, Ring.choose_natCast]
    rw [← h2, Nat.choose_symm h1]

lemma choose_dvd_height {p M i r : ℕ} (hp : p.Prime) (hM : p^r ∣ M)
    (hi : 0 < i) (hiM : i ≤ M) : p^(r - padicValNat p i) ∣ M.choose i := by
  let : Fact p.Prime := ⟨hp⟩
  have h0 := (Nat.choose_pos hiM).ne'
  have hv : p^r ∣ M.choose i * i := by
    have h := Nat.add_one_mul_choose_eq (M-1) (i-1)
    rw [Nat.sub_add_cancel (by omega), Nat.sub_add_cancel (by omega)] at h
    rw [← h]
    exact dvd_mul_of_dvd_left hM _
  have h := (padicValNat_dvd_iff_le (mul_ne_zero h0 hi.ne')).mp hv
  rw [padicValNat.mul h0 hi.ne'] at h
  exact (padicValNat_dvd_iff_le h0).mpr (by omega)

end A362728Quad

end

/- heightfour.Scale -/
section

open Finset A362728Kaz
open A362728.HeightTwo.Weights A362728.HeightThree.Digits
namespace A362728.HeightFour
namespace PrivHeightfourScale
end PrivHeightfourScale
open PrivHeightfourScale

private theorem PrivHeightfourScale.choose_mod_three {p a b : ℕ} (hp : p.Prime) (hp7 : 7≤p) (hb : b≤a) :
    ((p*a).choose (p*b):ZMod (p^3))=(a.choose b:ZMod (p^3)) := by
  have h := kazandzidis_choose_pdiv (x:=0) (y:=0) hp (by omega) hb le_rfl
    (by simp) (by simp) (Or.inl (by simp))
  have ht := h.mul (PDiv.natCast p (a.choose b))
  have hn : (a.choose b:ℚ)≠0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hb).ne'
  have eqn : ((((p*a).choose (p*b):ℚ)/(a.choose b:ℚ)-1)*(a.choose b:ℚ)) =
      ((((p*a).choose (p*b):ℤ)-(a.choose b:ℤ):ℤ):ℚ) := by push_cast; field_simp
  rw [eqn] at ht
  have hd := PDiv.int_dvd_of_pdiv hp ht
  apply sub_eq_zero.mp
  have v := (ZMod.intCast_zmod_eq_zero_iff_dvd _ (p^3)).mpr (by exact_mod_cast hd)
  simpa using v

theorem apery_scale_three {p : ℕ} (hp : p.Prime) (h7 : 7≤p) (j : ℕ) :
    (aperyZetaTwo (p*j):ZMod (p^3))=(aperyZetaTwo j:ZMod (p^3)) := by
  let : Fact p.Prime := ⟨hp⟩
  have zp : (p:ZMod (p^3))^3=0 := by rw [←Nat.cast_pow,ZMod.natCast_self]
  rw [T_sum,T_sum,Nat.cast_sum,Nat.cast_sum,HeightTwo.RawBlocks.split_indices hp.pos]
  have hmul (a : ℕ) (ha : a≤j) : (T (p*j) (p*a):ZMod (p^3))=(T j a:ZMod (p^3)) := by
    simp only [T,Nat.cast_mul,Nat.cast_pow,←Nat.mul_add,
      choose_mod_three hp h7 ha,choose_mod_three hp h7 (by omega : a≤j+a)]
  have hunit (a : ℕ) (ha : a<j) (r : ℕ) (hr : r∈Ico 1 p) :
      (T (p*j) (p*a+r):ZMod (p^3))=(W (p*j) (p*a+r):ZMod (p^3)) := by
    obtain ⟨hr0,hrp⟩ := mem_Ico.mp hr
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show r≠0 by omega)
    have hu : IsUnit ((p*a+(k+1):ℕ):ZMod (p^3)) := by
      rw [ZMod.isUnit_natCast_iff_not_dvd_pow hp (by decide : 0<3),
        Nat.dvd_add_right (Nat.dvd_mul_right _ _)]
      exact Nat.not_dvd_of_pos_of_lt (Nat.succ_pos k) hrp
    apply hu.mul_left_cancel
    rw [←w_deg (Nat.mul_pos hp.pos (by omega : 0<j))]
    have h := unit_weight_exact (p:=p) (a:=a) 3 (by decide) (by omega : 0<j) k (by omega)
    rw [show p*a+k+1=p*a+(k+1) by omega] at h
    rw [h,Nat.cast_mul]
    linear_combination (j:ZMod (p^3))^3*unitNorm (p^3) p j a k*zp
  have block (a : ℕ) (ha : a<j) : (∑ r ∈ Ico 1 p, (T (p*j) (p*a+r):ZMod (p^3)))=0 := by
    rw [sum_congr rfl (hunit a ha)]
    let red := ZMod.castHom (pow_dvd_pow p (by decide : 3≤5)) (ZMod (p^3))
    have h := congrArg red (unit_block5 (p:=p) h7 ha)
    simpa only [map_sum,map_mul,map_pow,map_natCast,zp,zero_mul] using h
  rw [sum_eq_zero (fun a ha => block a (mem_range.mp ha)),add_zero]
  exact sum_congr rfl fun a ha => hmul a (Nat.le_of_lt_succ (mem_range.mp ha))

end A362728.HeightFour

end

/- moment.Interior -/
section

open Finset
namespace A362728.Deform
namespace PrivMomentInterior
end PrivMomentInterior
open PrivMomentInterior

variable {R : Type*} [CommRing R]

def down (x t : R) (k : ℕ) : R := ∏ j ∈ range k, ((x-j)^2-t)
def up (x : R) (k : ℕ) : R := ∏ j ∈ range k, (x+j+1)
def term (x t : R) (u : ℕ → R) (k : ℕ) : R := u k * down x t k * up x k

private theorem PrivMomentInterior.down_head (x t : R) (k : ℕ) :
    down x t (k+1) = (x^2-t)*down (x-1) t k := by
  unfold down
  rw [prod_range_succ']
  simp only [Nat.cast_add,Nat.cast_one,Nat.cast_zero, sub_zero]
  have h (i : ℕ) : x-(i+1) = x-1-i := by ring
  simp_rw [h]
  ring

private theorem PrivMomentInterior.up_head (x : R) (k : ℕ) : up x (k+1) = (x+1)*up (x+1) k := by
  unfold up
  rw [prod_range_succ']
  simp only [Nat.cast_add,Nat.cast_one,Nat.cast_zero,add_zero]
  have h (i : ℕ) : x+((i : R)+1)+1=x+1+i+1 := by ring
  simp_rw [h]
  ring

private theorem PrivMomentInterior.down_tail (x t : R) (k : ℕ) :
    down x t (k+1)=down x t k*((x-k)^2-t) := prod_range_succ _ _
private theorem PrivMomentInterior.up_tail (x : R) (k : ℕ) : up x (k+1)=up x k*(x+k+1) := prod_range_succ _ _

def ca (x t : R) := x^2*(x+1)*((x+1)^4+4*t^2)
def cb (x t : R) := (11*x*(x+1)+3)*x^2*(x+1)^3+2*t^2*((x+1)^3+x^2*(x+1))
def cc (x t : R) := (x+1)^3*(x^4-t^2)

private def PrivMomentInterior.cert (x t k : R) :=
  (x^2+t)*(x+1)^3*k^2+
    x*(6*x^5+21*x^4-7*x^3*t+27*x^3-16*x^2*t+15*x^2+2*x*t^2-11*x*t+3*x-2*t)*k+
    (x+1)*(-11*x^6-31*x^5-31*x^4-13*x^3+x^2*t^2-2*x^2-2*x*t^2-t^2)

private def PrivMomentInterior.lhs (x t : R) (u : ℕ → R) (k : ℕ) :=
  ca x t * term (x+1) t u k - cb x t * term x t u k - cc x t * term (x-1) t u k

set_option maxHeartbeats 4000000 in
private theorem PrivMomentInterior.step (x t : R) (u : ℕ → R) (j : ℕ)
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
private theorem PrivMomentInterior.step_zero (x t : R) (u : ℕ → R) :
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

end A362728.Deform

end

/- finitefield.MidRec -/
section

open Finset

namespace A362728.MidRec
namespace PrivFinitefieldMidrec
end PrivFinitefieldMidrec
open PrivFinitefieldMidrec

private def PrivFinitefieldMidrec.f (n k : ℕ) : ℚ :=
  (n.choose k : ℚ)^2 * ((n+k).choose k : ℚ)

private theorem PrivFinitefieldMidrec.van {n k : ℕ} (h : n<k) : f n k = 0 := by
  simp [f,Nat.choose_eq_zero_of_lt h]

private theorem PrivFinitefieldMidrec.up (n k : ℕ) :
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

private theorem PrivFinitefieldMidrec.diagonal (n j : ℕ) :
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

private def PrivFinitefieldMidrec.sigma (n k : ℚ) := k^2 + 3*(2*n+1)*k - 11*n^2 - 9*n - 2

private theorem PrivFinitefieldMidrec.step (n j : ℕ) :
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

end A362728.MidRec

end

/- heighttwo.structural.Terminating -/
section

open Finset OMA.S_oeis_a362728

namespace A362728.HeightTwo.Terminating
namespace PrivStructuralTerminating
end PrivStructuralTerminating
open PrivStructuralTerminating

variable {R : Type*} [CommRing R]

abbrev B (R : Type*) [NatCast R] (n : ℕ) : R := (aperyZetaTwo n : R)

theorem apery_rec (n : ℕ) :
    ((n:R)+1)^2 * B R (n+1) =
    (11*(n:R)*((n:R)+1)+3)*B R n + (n:R)^2*B R (n-1) := by
  cases n with
  | zero => norm_num [B,aperyZetaTwo,sum_range_succ]
  | succ n =>
    have h := congrArg (fun m : ℕ => (m:R)) (MidRec.apery_recurrence n)
    push_cast at h
    unfold B
    simp only [Nat.add_sub_cancel,Nat.cast_add,Nat.cast_one]
    linear_combination h

def weighted (G d : ℕ → R) (i : ℕ) : R :=
  (-1:R)^(i-1)*(2*B R i-B R (i-1))*(G i+2*G (i-1))*d i

private def PrivStructuralTerminating.wronskian (δ : R) (G d : ℕ → R) (i : ℕ) : R :=
  (-1:R)^i * (i:R)^2 * (B R (i-1)*G i-B R i*G (i-1)) +
    δ*(-1:R)^(i-1)*B R (i-1)*(G i+2*G (i-1))*d i

def adjoint (δ : R) (G d : ℕ → R) (n : ℕ) : Prop :=
  ((n:R)+1)^2*G (n+1) - (11*(n:R)*((n:R)+1)+3)*G n - (n:R)^2*G (n-1) =
    δ*(G (n+1)*d (n+1)+2*G n*(d (n+1)+d n)+4*G (n-1)*d n)

private theorem PrivStructuralTerminating.green_step (δ : R) (G d : ℕ → R) (k : ℕ)
    (hg : adjoint δ G d (k+1)) :
    δ * weighted G d (k+1) = wronskian δ G d (k+2) - wronskian δ G d (k+1) := by
  have hb := apery_rec (R:=R) (k+1)
  unfold adjoint at hg
  simp only [Nat.add_sub_cancel,Nat.cast_add,Nat.cast_one] at hb hg
  unfold weighted wronskian
  simp only [show k+2=k+1+1 by omega, Nat.add_sub_cancel,Nat.cast_add,Nat.cast_one,
    pow_succ (-1:R)]
  linear_combination -((-1:R)^k)*(B R (k+1)*hg-G (k+1)*hb)

theorem green_sum (N : ℕ) (hN : 2 ≤ N) (δ : R) (G d : ℕ → R)
    (hg : ∀ i, 0 < i → i+1 < N → adjoint δ G d i) :
    δ * (∑ j ∈ range (N-1), weighted G d (j+1)) =
      wronskian δ G d (N-1) - wronskian δ G d 1 + δ*weighted G d (N-1) := by
  have hbulk : δ * (∑ j ∈ range (N-2), weighted G d (j+1)) =
      wronskian δ G d (N-1) - wronskian δ G d 1 := by
    rw [mul_sum]
    calc
      _ = ∑ j ∈ range (N-2), (wronskian δ G d (j+1+1)-wronskian δ G d (j+1)) := by
        apply sum_congr rfl
        intro j hj
        exact green_step δ G d j (hg _ (by omega) (by have := mem_range.mp hj; omega))
      _ = _ := by
        rw [sum_range_sub (fun j => wronskian δ G d (j+1))]
        simp only [show N-2+1=N-1 by omega,zero_add]
  conv_lhs => rw [show N-1=N-2+1 by omega,sum_range_succ]
  rw [mul_add,hbulk,show N-2+1=N-1 by omega]

/-- Algebraic simplification after evaluating the four endpoint rows. -/
private theorem PrivStructuralTerminating.endpoint (n q d g h K H P : R)
    (hq : (1+n^2)*q=1) (hd : (n-1)^2*d=1)
    (hg : g=(3-2*n^2)*q) (hh : h=-(3-5*n+3*n^2)*q)
    (hrec : (n-1)^2*K=n^2*P-(11*n*(n-1)+3)*H) :
    (n-1)^2*(K-h*H)-(3-g)
      + n^4*(-2*H*(1+2*h)*d-(g+2)) = n^2*(P+2*H-5) := by
  rw [hg,hh]
  have hh' : 1+2*(-(3-5*n+3*n^2)*q) = -5*(n-1)^2*q := by
    linear_combination -hq
  rw [hh']
  linear_combination hrec + 10*n^4*H*q*hd +
    ((13*n^2-11*n+3)*H+2*n^4-5*n^2+3)*hq

def row (N : ℕ) (u : ℕ → R) (x : R) : R :=
  ∑ k ∈ range N, Deform.term x ((N:R)^2) u k

def mirror (N : ℕ) (u : ℕ → R) (i : ℕ) : R :=
  (-1:R)^i * row N u (-(i:R)-1)

private lemma PrivStructuralTerminating.up_zero (x : R) {k j : ℕ} (hj : j < k) (hz : x+j+1=0) :
    Deform.up x k=0 := by
  exact prod_eq_zero (mem_range.mpr hj) hz

private lemma PrivStructuralTerminating.down_zero (x t : R) {k j : ℕ} (hj : j < k) (hz : (x-j)^2-t=0) :
    Deform.down x t k=0 := by
  exact prod_eq_zero (mem_range.mpr hj) hz

private lemma PrivStructuralTerminating.row_pair (N : ℕ) (hN : 2 ≤ N) (u : ℕ → R) (x : R) (hu : u 0=1)
    (hz : ∀ k, 2 ≤ k → k < N → Deform.term x ((N:R)^2) u k=0) :
    row N u x=1+u 1*(x^2-(N:R)^2)*(x+1) := by
  unfold row
  have h := sum_range_add (Deform.term x ((N:R)^2) u) 2 (N-2)
  rw [show 2+(N-2)=N by omega] at h
  rw [h,Finset.sum_eq_zero (f:=fun j => Deform.term x ((N:R)^2) u (2+j)) (by
    intro j hj
    exact hz _ (by omega) (by have := mem_range.mp hj; omega)),add_zero]
  simp [Deform.term,Deform.down,Deform.up,sum_range_succ,hu]

theorem mirror_endpoints (N : ℕ) (hN : 3 ≤ N) (ho : Odd N) (u : ℕ → R) (hu : u 0=1)
    (h1 : u 1*(1+(N:R)^2)=1) :
    mirror N u 0=1 ∧ mirror N u 1=(3-2*(N:R)^2)*u 1 ∧
    mirror N u (N-2)=-(3-5*(N:R)+3*(N:R)^2)*u 1 ∧ mirror N u (N-1)=1 := by
  have hs : (-1:R)^(N-1)=1 := (show Even (N-1) by obtain ⟨j,hj⟩:=ho; exact ⟨j,by omega⟩).neg_one_pow
  have ht : (-1:R)^(N-2) = -1 :=
    (show Odd (N-2) by obtain ⟨j,hj⟩:=ho; exact ⟨j-1,by omega⟩).neg_one_pow
  have lo (i : ℕ) (hi : i ≤ 1) : row N u (-(i:R)-1)=
      1+u 1*((-(i:R)-1)^2-(N:R)^2)*((-(i:R)-1)+1) := by
    apply row_pair N (by omega) u _ hu
    intro k hk _
    simp only [Deform.term,up_zero (-(i:R)-1) (j:=i) (by omega : i < k) (by ring),mul_zero]
  have high (i : ℕ) (hi : i ≤ 1) : row N u ((i:R)-(N:R))=
      1+u 1*(((i:R)-(N:R))^2-(N:R)^2)*(((i:R)-(N:R))+1) := by
    apply row_pair N (by omega) u _ hu
    intro k hk _
    simp only [Deform.term,down_zero ((i:R)-(N:R)) ((N:R)^2) (j:=i) (by omega : i < k)
      (by ring),mul_zero,zero_mul]
  unfold mirror
  rw [hs,ht,lo 0 (by decide),lo 1 (by decide)]
  have hc : -((N-2:ℕ):R)-1 = (1:ℕ)-(N:R) := by rw [Nat.cast_sub (by omega : 2 ≤ N)]; push_cast; ring
  have hc' : -((N-1:ℕ):R)-1 = (0:ℕ)-(N:R) := by rw [Nat.cast_sub (by omega : 1 ≤ N)]; push_cast; ring
  rw [hc,hc',high 1 (by decide),high 0 (by decide)]
  push_cast
  constructor
  · ring
  constructor
  · linear_combination h1
  constructor
  · linear_combination h1
  · ring

private theorem PrivStructuralTerminating.normalize (x t a b c d e : R) (hd : x^2*d=1) (he : (x+1)^2*e=1)
    (hr : Deform.ca (-x-1) t*c + Deform.cb (-x-1) t*b - Deform.cc (-x-1) t*a=0) :
    (x+1)^2*a-(11*x*(x+1)+3)*b-x^2*c =
      t^2*(a*e+2*b*(e+d)+4*c*d) := by
  have hx : IsUnit x := isUnit_iff_exists_inv.mpr ⟨x*d,by linear_combination hd⟩
  have hy : IsUnit (x+1) := isUnit_iff_exists_inv.mpr ⟨(x+1)*e,by linear_combination he⟩
  apply ((hx.pow 3).mul (hy.pow 2)).mul_left_inj.mp
  unfold Deform.ca Deform.cb Deform.cc at hr
  linear_combination hr - x*(x+1)^2*t^2*(2*b+4*c)*hd - x^3*t^2*(a+2*b)*he

theorem mirror_adjoint (N : ℕ) (u d : ℕ → R)
    (hu : ∀ k, k < N-1 → u (k+1)*((k:R)+1)*(((k:R)+1)^2+(N:R)^2)=u k)
    (hd : ∀ k, 0 < k → k < N → (k:R)^2*d k=1) (i : ℕ) (hi : 0 < i) (hiN : i+1 < N) :
    adjoint ((N:R)^4) (mirror N u) d i := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hi)
  let x : R := (k:R)+1
  have wz := Deform.recurrence (-x-1) ((N:R)^2) u (N-1) hu (by
    unfold Deform.term
    rw [up_zero (-x-1) (j:=k+1) (by omega : k+1 < N-1)
      (by dsimp [x]; push_cast; ring),mul_zero])
  rw [show N-1+1=N by omega] at wz
  change Deform.ca (-x-1) ((N:R)^2) * row N u (-x-1+1) =
    Deform.cb (-x-1) ((N:R)^2) * row N u (-x-1) +
    Deform.cc (-x-1) ((N:R)^2) * row N u (-x-1-1) at wz
  have hr : Deform.ca (-x-1) ((N:R)^2)*mirror N u k +
      Deform.cb (-x-1) ((N:R)^2)*mirror N u (k+1) -
      Deform.cc (-x-1) ((N:R)^2)*mirror N u (k+2)=0 := by
    unfold mirror
    simp only [show k+2=k+1+1 by omega, Nat.cast_add,Nat.cast_one,pow_succ (-1:R)]
    rw [show -(k:R)-1=(-x-1+1) by dsimp [x]; ring,
      show -((k:R)+1)-1=-x-1 by rfl,
      show -((k:R)+1+1)-1=-x-1-1 by dsimp [x]; ring]
    linear_combination ((-1:R)^k)*wz
  have h0 := hd (k+1) (by omega) (by omega)
  have h1 := hd (k+2) (by omega) (by omega)
  simp only [show k+2=k+1+1 by omega,Nat.cast_add,Nat.cast_one] at h0 h1
  simpa only [adjoint,Nat.succ_eq_add_one,Nat.add_sub_cancel,Nat.cast_add,Nat.cast_one,x,← pow_mul,
    show 2*2=4 by decide] using normalize x ((N:R)^2) _ _ _ _ _ h0 h1 hr

theorem finite_identity (N : ℕ) (hN : 3 ≤ N) (ho : Odd N) (u d : ℕ → R)
    (hu0 : u 0=1)
    (hu : ∀ k, k < N-1 → u (k+1)*((k:R)+1)*(((k:R)+1)^2+(N:R)^2)=u k)
    (hd : ∀ k, 0 < k → k < N → (k:R)^2*d k=1) :
    (N:R)^4*(∑ j ∈ range (N-1), weighted (mirror N u) d (j+1)) =
      (N:R)^2*(B R N+2*B R (N-1)-5) := by
  have h1 := hu 0 (by omega)
  simp only [Nat.cast_zero,zero_add,one_pow,mul_one,hu0] at h1
  obtain ⟨e0,e1,eh,ee⟩ := mirror_endpoints N hN ho u hu0 h1
  have hsum := green_sum N (by omega) ((N:R)^4) (mirror N u) d (mirror_adjoint N u d hu hd)
  have b0 : B R 0=1 := by norm_num [B,aperyZetaTwo]
  have b1 : B R 1=3 := by norm_num [B,aperyZetaTwo,sum_range_succ]
  have d1 := hd 1 (by decide) (by omega)
  simp only [Nat.cast_one,one_pow,one_mul] at d1
  have hm : ((N-1:ℕ):R)=(N:R)-1 := by rw [Nat.cast_sub (by omega : 1 ≤ N),Nat.cast_one]
  have dh := hd (N-1) (by omega) (by omega)
  rw [hm] at dh
  have hrecB := apery_rec (R:=R) (N-1)
  rw [hm,show N-1+1=N by omega,show N-1-1=N-2 by omega] at hrecB
  have hb : ((N:R)-1)^2*B R (N-2)=(N:R)^2*B R N-(11*(N:R)*((N:R)-1)+3)*B R (N-1) := by
    linear_combination -hrecB
  have hs : (-1:R)^(N-1)=1 :=
    (show Even (N-1) by obtain ⟨j,hj⟩:=ho; exact ⟨j,by omega⟩).neg_one_pow
  have ht : (-1:R)^(N-2) = -1 :=
    (show Odd (N-2) by obtain ⟨j,hj⟩:=ho; exact ⟨j-1,by omega⟩).neg_one_pow
  rw [hsum]
  unfold weighted wronskian
  simp only [show N-1-1=N-2 by omega,hs,ht,ee,eh,hm,one_mul,neg_one_mul,
    Nat.sub_self,pow_zero,pow_one,Nat.cast_one,one_pow,e0,e1,b0,b1,d1,mul_one]
  have hend := endpoint (R:=R) (N:R) (u 1) (d (N-1))
    ((3-2*(N:R)^2)*u 1) (-(3-5*(N:R)+3*(N:R)^2)*u 1)
    (B R (N-2)) (B R (N-1)) (B R N) (by simpa [mul_comm] using h1) dh rfl rfl hb
  linear_combination hend

end A362728.HeightTwo.Terminating

namespace A362728.HeightTwo.Terminating

end A362728.HeightTwo.Terminating

namespace A362728.HeightTwo.Terminating

end A362728.HeightTwo.Terminating

namespace A362728.HeightTwo.Terminating

end A362728.HeightTwo.Terminating

end

/- heightthree.RawPair -/
section

open Finset OMA.S_oeis_a362728
namespace A362728.HeightThree.Pair
open HeightTwo.Terminating

def raw (R : Type*) [NatCast R] (i : ℕ) : R := A108628 (i-1)
def U (R : Type*) [CommRing R] (n : ℕ) : R := ∑ j ∈ range n, B R j*B R (n-1-j)

/-- Symmetrize the weighted adjacent Apéry convolution at an index killed by the scalar. -/
theorem raw_pair {R : Type*} [CommRing R] (M : ℕ) (z : R) (hz : z*(M:R)=0) :
    10*z*(∑ i ∈ range M, (i:R)*raw R i*B R (M-i)) = -z*U R M := by
  let f (i : ℕ) := (i:R)*B R i*B R (M-i)
  let g (i : ℕ) := ((i:R)+1)*B R i*B R (M-1-i)
  let h (i : ℕ) := (i:R)*raw R i*B R (M-i)
  have pairf (i : ℕ) (hi : i<M+1) : z*f i+z*f (M+1-1-i)=0 := by
    simp only [f,Nat.add_sub_cancel, Nat.sub_sub_self (by omega : i≤M),Nat.cast_sub (by omega : i≤M)]
    linear_combination B R i * B R (M-i)*hz
  have sf := sum_congr rfl fun i hi => pairf i (mem_range.mp hi)
  simp only [sum_add_distrib,sum_const_zero,←mul_sum,sum_range_reflect] at sf
  have zf : 2*z*(∑ i ∈ range (M+1), f i)=0 := by linear_combination sf
  have pairg (i : ℕ) (hi : i<M) : z*g i+z*g (M-1-i)=z*(B R i*B R (M-1-i)) := by
    have hm : 1≤M := by omega
    simp only [g,Nat.sub_sub_self (by omega : i≤M-1),Nat.cast_sub (by omega : i≤M-1),
      Nat.cast_sub hm,Nat.cast_one]
    linear_combination B R i*B R (M-1-i)*hz
  have sg := sum_congr rfl fun i hi => pairg i (mem_range.mp hi)
  simp only [sum_add_distrib,←mul_sum,sum_range_reflect] at sg
  have hzero : z*h M=0 := by
    dsimp [h]; linear_combination raw R M*B R (M-M)*hz
  have addend : z*(∑ i ∈ range M, h i)=z*(∑ i ∈ range (M+1), h i) := by
    rw [sum_range_succ,mul_add,hzero,add_zero]
  have hh : 5*(∑ i ∈ range (M+1), h i)=2*(∑ i ∈ range (M+1), f i)-∑ j ∈ range M, g j := by
    rw [sum_range_succ' (f:=h),sum_range_succ' (f:=f)]
    have h0 : h 0=0 := by simp [h]
    have f0 : f 0=0 := by simp [f]
    simp only [h0,f0,add_zero,mul_sum,←sum_sub_distrib]
    apply sum_congr rfl
    intro j hj
    have ht := congrArg (fun k : ℕ => (k:R)) (five_mul_a108628 j)
    push_cast at ht
    simp only [f,g,h,raw,B,Nat.add_sub_cancel,Nat.cast_succ,show M-(j+1)=M-1-j by omega]
    linear_combination ((j:R)+1)*(aperyZetaTwo (M-1-j):R)*ht
  change 10*z*(∑ i ∈ range M, h i) = -z*U R M
  unfold U
  linear_combination 10*addend + 2*z*hh + 2*zf - sg

end A362728.HeightThree.Pair

end

/- heightfour.digits.Reflection -/
section

open Finset OMA.S_oeis_a362728
namespace A362728.HeightFour.Digits
open HeightTwo.Terminating HeightThree.Pair

def weightedU (R : Type*) [CommRing R] (M : ℕ) : R :=
  ∑ r ∈ range M, (r:R)*((r:R)+1)*B R r*B R (M-1-r)

/-- The cubic antisymmetry and the adjacent-index reflection of the raw digit correction. -/
theorem cubic_reflection {R : Type*} [CommRing R] {M : ℕ} (hm : (M:R)=0) :
    10*(∑ i ∈ range M, (i:R)^3*raw R i*(B R (M-i)-4*raw R (M-i))) =
      -(3*weightedU R M+U R M) := by
  let f (i : ℕ) := (i:R)^3*B R i*B R (M-i)
  let g (i : ℕ) := ((i:R)+1)^3*B R i*B R (M-1-i)
  let h (i : ℕ) := (i:R)^3*raw R i*B R (M-i)
  let k (i : ℕ) := (i:R)^3*raw R i*raw R (M-i)
  have oddSum (v : ℕ → R) : 2*(∑ i ∈ range (M+1), (i:R)^3*v i*v (M-i))=0 := by
    let t (i : ℕ) := (i:R)^3*v i*v (M-i)
    have pair (i : ℕ) (hi : i<M+1) : t i+t (M+1-1-i)=0 := by
      simp only [t,Nat.add_sub_cancel,Nat.sub_sub_self (by omega : i≤M),
        Nat.cast_sub (by omega : i≤M),hm]
      ring
    have s := sum_congr rfl fun i hi => pair i (mem_range.mp hi)
    simp only [sum_add_distrib,sum_const_zero,sum_range_reflect] at s
    change 2*(∑ i ∈ range (M+1), t i)=0
    linear_combination s
  have sf : 2*(∑ i ∈ range (M+1), f i)=0 := oddSum (B R)
  have sk : 2*(∑ i ∈ range (M+1), k i)=0 := oddSum (raw R)
  have adj (i : ℕ) (hi : i<M) :
      g i+g (M-1-i)=(3*(i:R)*((i:R)+1)+1)*B R i*B R (M-1-i) := by
    simp only [g,Nat.sub_sub_self (by omega : i≤M-1),Nat.cast_sub (by omega : i≤M-1),
      Nat.cast_sub (by omega : 1≤M),Nat.cast_one,hm]
    ring
  have sg := sum_congr rfl fun i hi => adj i (mem_range.mp hi)
  simp only [sum_add_distrib,sum_range_reflect] at sg
  have hh : 5*(∑ i ∈ range (M+1), h i)=2*(∑ i ∈ range (M+1), f i)-∑ j ∈ range M, g j := by
    rw [sum_range_succ' (f:=h),sum_range_succ' (f:=f)]
    have h0 : h 0=0 := by simp [h]
    have f0 : f 0=0 := by simp [f]
    simp only [h0,f0,add_zero,mul_sum,←sum_sub_distrib]
    apply sum_congr rfl
    intro j hj
    have ht := congrArg (fun u : ℕ => (u:R)) (five_mul_a108628 j)
    push_cast at ht
    simp only [f,g,h,raw,B,Nat.add_sub_cancel,Nat.cast_succ,show M-(j+1)=M-1-j by omega]
    linear_combination ((j:R)+1)^3*(aperyZetaTwo (M-1-j):R)*ht
  have expn : (∑ i ∈ range M, (i:R)^3*raw R i*(B R (M-i)-4*raw R (M-i))) =
      (∑ i ∈ range (M+1), h i)-4*(∑ i ∈ range (M+1), k i) := by
    rw [sum_range_succ (f:=h),sum_range_succ (f:=k),show h M=0 by simp [h,hm],
      show k M=0 by simp [k,hm],add_zero,add_zero,mul_sum,←sum_sub_distrib]
    exact sum_congr rfl fun i _ => by dsimp [h,k]; ring
  have sw : (∑ i ∈ range M, (3*(i:R)*((i:R)+1)+1)*B R i*B R (M-1-i)) =
      3*weightedU R M+U R M := by
    simp only [weightedU,U,mul_sum,←sum_add_distrib]
    exact sum_congr rfl fun i _ => by ring
  rw [sw] at sg
  rw [expn]
  linear_combination 2*hh+2*sf-20*sk-sg

end A362728.HeightFour.Digits

end

/- heightthree.Weighted -/
section

open Finset
namespace A362728.HeightThree.Pair
open HeightTwo.Terminating

/-- Apply the exact first-moment symmetry to both terms of the depleted sequence. -/
theorem depleted_pair {R : Type*} [CommRing R] (p m : ℕ) (hp : 0<p) (z : R)
    (f : ℕ → R) (hM : z*(p:R)*m=0)
    (hB : ∀ j, z*(p:R)*B R (p*j)=z*(p:R)*B R j)
    (hf : ∀ i : ℕ, (i:R)*f i=raw R i - if p∣i then raw R (i/p) else 0) :
    10*z*(∑ i ∈ range (p*m), f i*((p*m-i:ℕ):R)^2*B R (p*m-i)) =
      -z*U R (p*m) + z*p*U R m := by
  let M := p*m
  have hz : z*(M:R)=0 := by simpa [M,mul_assoc] using hM
  let v (i : ℕ) := z*(i:R)*raw R i*B R (M-i)
  let w (i : ℕ) := if p∣i then z*(i:R)*raw R (i/p)*B R (M-i) else 0
  let t (j : ℕ) := z*(p:R)*(j:R)*raw R j*B R (m-j)
  have row (i : ℕ) (hi : i<M) :
      z*(f i*((M-i:ℕ):R)^2*B R (M-i))=v i-w i := by
    rw [Nat.cast_sub (Nat.le_of_lt hi)]
    simp only [v,w]
    split_ifs with hd
    · have h := hf i
      rw [if_pos hd] at h
      linear_combination z*(i:R)*B R (M-i)*h +
        (f i*B R (M-i)*((M:R)-2*i))*hz
    · have h := hf i
      rw [if_neg hd,sub_zero] at h
      linear_combination z*(i:R)*B R (M-i)*h +
        (f i*B R (M-i)*((M:R)-2*i))*hz
  have sub : (∑ j ∈ range m, t j) = ∑ i ∈ range M, w i := by
    apply sum_of_injOn (fun j => p*j)
    · intro j hj k hk hjk
      exact Nat.eq_of_mul_eq_mul_left hp hjk
    · intro j hj; exact mem_range.mpr (Nat.mul_lt_mul_of_pos_left (mem_range.mp hj) hp)
    · intro i hi hnot
      have hd : ¬p∣i := by
        rintro ⟨k,rfl⟩
        apply hnot
        exact ⟨k,mem_range.mpr ((Nat.mul_lt_mul_left hp).mp (mem_range.mp hi)),rfl⟩
      simp [w,hd]
    · intro j hj
      simp only [w,t,M,dvd_mul_right,if_true,Nat.mul_div_cancel_left _ hp,←Nat.mul_sub,Nat.cast_mul]
      linear_combination -((j:R)*raw R j)*hB (m-j)
  have rows := sum_congr rfl fun i hi => row i (mem_range.mp hi)
  rw [←mul_sum,sum_sub_distrib,←sub] at rows
  have a := raw_pair M z hz
  have b' := raw_pair m (z*(p:R)) hM
  have hv : (∑ i ∈ range M, v i)=z*∑ i ∈ range M, (i:R)*raw R i*B R (M-i) := by
    rw [mul_sum]; apply sum_congr rfl; intro i _; dsimp [v]; ring
  have ht : (∑ j ∈ range m, t j)=(z*(p:R))*∑ j ∈ range m, (j:R)*raw R j*B R (m-j) := by
    rw [mul_sum]; apply sum_congr rfl; intro j _; dsimp [t]; ring
  rw [hv,ht] at rows
  change 10*z*(∑ i ∈ range M, f i*((M-i:ℕ):R)^2*B R (M-i))=_
  change _ = -z*U R M + z*p*U R m
  linear_combination 10*rows + a - b'

end A362728.HeightThree.Pair

end

/- heightfour.ReduceRing -/
section

open Finset A362728.HeightTwo.Terminating A362728.HeightThree.Pair
namespace A362728.HeightFour

abbrev Residue4 (p : ℕ) := ZMod (p^4)
def modp4 (p : ℕ) : Residue4 p →+* ZMod p :=
  ZMod.castHom (dvd_pow_self p (by decide : 4≠0)) _

theorem top_of_modp (p : ℕ) {a b : Residue4 p} (h : modp4 p a=modp4 p b) :
    (p:Residue4 p)^3*a=(p:Residue4 p)^3*b := by
  obtain ⟨x,rfl⟩ := ZMod.intCast_surjective a
  obtain ⟨y,rfl⟩ := ZMod.intCast_surjective b
  simp only [map_intCast] at h
  have hd := (ZMod.intCast_zmod_eq_zero_iff_dvd (x-y) p).mp (by simpa using sub_eq_zero.mpr h)
  obtain ⟨k,hk⟩ := hd
  have h4 : ((p:ℤ)^4:ℤ)∣(p:ℤ)^3*x-(p:ℤ)^3*y := by
    refine ⟨k,?_⟩
    linear_combination (p:ℤ)^3*hk
  have e := (ZMod.intCast_zmod_eq_zero_iff_dvd _ (p^4)).mpr (by exact_mod_cast h4)
  apply sub_eq_zero.mp
  simpa only [Int.cast_sub,Int.cast_mul,Int.cast_pow,Int.cast_natCast,Nat.cast_pow] using e

theorem apery_scale_four_weighted {p : ℕ} (hp : p.Prime) (h7 : 7≤p) (t : ℕ) :
    (p:Residue4 p)*B (Residue4 p) (p*t)=(p:Residue4 p)*B (Residue4 p) t := by
  have e := (ZMod.natCast_eq_natCast_iff _ _ _).mp (apery_scale_three hp h7 t)
  dsimp only [B]
  rw [←Nat.cast_mul,←Nat.cast_mul,ZMod.natCast_eq_natCast_iff]
  simpa only [show p^4=p*(p^3) by ring] using e.mul_left' p

theorem fourth_cubic_correction {p : ℕ} (m : ℕ) (f : ℕ → Residue4 p)
    (hf : ∀ i : ℕ, (i:Residue4 p)*f i=raw (Residue4 p) i-
      (if p∣i then raw (Residue4 p) (i/p) else 0)) :
    let M := p*m
    10*(p:Residue4 p)^3*(∑ i ∈ range M, f i*((M-i:ℕ):Residue4 p)^4*
      (B (Residue4 p) (M-i)-4*raw (Residue4 p) (M-i))) =
      -(p:Residue4 p)^3*(3*Digits.weightedU (Residue4 p) M+U (Residue4 p) M) := by
  let M := p*m
  have hm : (M:ZMod p)=0 := by simp [M]
  have eqn (i : ℕ) (hi : i<M) :
      modp4 p (f i)*((M-i:ℕ):ZMod p)^4=(i:ZMod p)^3*raw (ZMod p) i := by
    have h := congrArg (modp4 p) (hf i)
    simp only [map_mul,map_natCast,map_sub] at h
    rw [Nat.cast_sub (Nat.le_of_lt hi),hm,zero_sub]
    by_cases hd : p∣i
    · have z := (ZMod.natCast_eq_zero_iff i p).mpr hd
      simp [z]
    · simp only [if_neg hd,map_zero,sub_zero,raw,map_natCast] at h
      unfold raw
      linear_combination (i:ZMod p)^3*h
  have row := sum_congr rfl fun i hi => congrArg
      (fun v : ZMod p => v*(B (ZMod p) (M-i)-4*raw (ZMod p) (M-i))) (eqn i (mem_range.mp hi))
  have ct := Digits.cubic_reflection (R:=ZMod p) hm
  dsimp only
  have h := top_of_modp p (a:=10*(∑ i ∈ range M, f i*((M-i:ℕ):Residue4 p)^4*
            (B (Residue4 p) (M-i)-4*raw (Residue4 p) (M-i)))) 
        (b:=-(3*Digits.weightedU (Residue4 p) M+U (Residue4 p) M)) (by
    simp only [Digits.weightedU,U,B,raw,map_mul,map_add,map_neg,map_sub,map_pow,map_sum,map_natCast,map_ofNat,map_one]
    change 10*(∑ i ∈ range M, (modp4 p (f i)*((M-i:ℕ):ZMod p)^4)*
          (B (ZMod p) (M-i)-4*raw (ZMod p) (M-i)))=_
    rw [row]
    exact ct)
  linear_combination h

end A362728.HeightFour

end

/- base.CubicDivisible -/
section

open A362728Quad A362728Kaz

namespace A362728Cubic
namespace PrivBaseCubicdivisible
end PrivBaseCubicdivisible
open PrivBaseCubicdivisible

private lemma PrivBaseCubicdivisible.shifted_nat {N j : ℕ} (hj : 0 < j) :
    Ring.choose ((j:ℤ)+N-1) N = ((N+j-1).choose (j-1) : ℤ) := by
  have he : (j:ℤ)+N-1 = ((N+j-1:ℕ):ℤ) := by
    rw [Nat.cast_sub (by omega : 1 ≤ N+j)]; push_cast; ring
  rw [he, Ring.choose_natCast, ← Nat.choose_symm (by omega : N ≤ N+j-1),
    show N+j-1-N = j-1 by omega]

/-- Clearing the j² denominator leaves a bounded integer binomial product. -/
theorem weight_mul_sq {N j : ℕ} (hN : 0 < N) (hj : 0 < j) :
    (j:ℤ)^2 * weight N j =
      (N:ℤ)^2 * (((N-1).choose (j-1):ℤ)^2 * ((N+(j-1)).choose (j-1):ℤ)) := by
  have h := Nat.add_one_mul_choose_eq (N-1) (j-1)
  rw [Nat.sub_add_cancel (by omega), Nat.sub_add_cancel (by omega)] at h
  have hh := congrArg (fun a : ℕ => (a:ℤ)) h
  push_cast at hh
  simp only [weight, if_neg hj.ne', shifted_nat hj]
  rw [show N+(j-1) = N+j-1 by omega]
  linear_combination (norm := ring)
    -(((N:ℤ)*((N-1).choose (j-1):ℤ) + (N.choose j:ℤ)*j) * ((N+j-1).choose (j-1):ℤ)) * hh

private lemma PrivBaseCubicdivisible.qweight {N j : ℕ} (hj : 0 < j) :
    (weight N j : ℚ) = (N.choose j : ℚ)^2 *
      ((j : ℚ) / (N+j:ℕ)) * ((N+j).choose j : ℚ) := by
  have hc := Nat.add_one_mul_choose_eq (N+j-1) (j-1)
  rw [Nat.sub_add_cancel (by omega), Nat.sub_add_cancel (by omega)] at hc
  have hq := congrArg (fun k : ℕ => (k : ℚ)) hc
  rw [weight, if_neg hj.ne', shifted_nat hj, Int.cast_mul, Int.cast_pow]
  push_cast at hq ⊢
  field_simp
  linear_combination (norm := ring) (N.choose j : ℚ)^2 * hq

private lemma PrivBaseCubicdivisible.ratio_depth {p d : ℕ} (hp : p.Prime) {A B : ℚ}
    (ha : PDiv p d (A-1)) (hb : PDiv p d (B-1)) : PDiv p d (A^2*B-1) := by
  have hone : PDiv p 0 1 := by simpa using PDiv.intCast p 1
  have ha0 : PDiv p 0 A := by
    convert (ha.mono (Nat.zero_le _)).add hp hone using 1; ring
  have hb0 : PDiv p 0 B := by
    convert (hb.mono (Nat.zero_le _)).add hp hone using 1; ring
  have h : PDiv p d ((A-1)*(A+1)*B) := by
    simpa only [Nat.add_zero] using (ha.mul (ha0.add hp hone)).mul hb0
  convert h.add hp hb using 1; ring

/-- The part of the shifted Apéry sum where the summation index rescales
contributes at the full cubic depth, for every scaled index separately. -/
theorem divisible_weight {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (m r i : ℕ) :
    (p:ℤ)^(3*(r+1)) ∣ weight (p*(m*p^r)) (p*i) - weight (m*p^r) i := by
  by_cases hi0 : i = 0
  · simp [weight, hi0]
  let M := m*p^r
  change _ ∣ weight (p*M) (p*i) - weight M i
  by_cases hiM : i ≤ M
  · let x := min r (padicValNat p i)
    have hxr : x ≤ r := min_le_left .. 
    have hrM : p^r ∣ M := dvd_mul_left .. 
    have hxM : p^x ∣ M := (pow_dvd_pow p hxr).trans hrM
    have hxi : p^x ∣ i := (pow_dvd_pow p (min_le_right ..)).trans pow_padicValNat_dvd
    have ha := kazandzidis_choose_pdiv hp hp5 hiM hxr hxM hxi (Or.inl hrM)
    have hb := kazandzidis_choose_pdiv hp hp5 (Nat.le_add_left i M) hxr
      (dvd_add hxM hxi) hxi (Or.inr (Or.inr (by simpa using hrM)))
    let A : ℚ := ((p*M).choose (p*i):ℚ) / (M.choose i:ℚ)
    let B : ℚ := ((p*(M+i)).choose (p*i):ℚ) / ((M+i).choose i:ℚ)
    have hd : PDiv p (2*x+r+3) (A^2*B-1) := ratio_depth hp ha hb
    have hpow : (p:ℤ)^(r-x) ∣ (M.choose i:ℤ) := by
      have hx : r-x = r-padicValNat p i := by dsimp [x]; omega
      rw [hx]; exact_mod_cast choose_dvd_height hp hrM (Nat.pos_of_ne_zero hi0) hiM
    have hwt : PDiv p ((r-x)+(r-x)) (weight M i:ℚ) := by
      apply PDiv.intCast_pow_dvd
      rw [weight, if_neg hi0, pow_add, sq]
      exact dvd_mul_of_dvd_left (mul_dvd_mul hpow hpow) _
    have hdiff : (weight (p*M) (p*i) : ℚ) - (weight M i : ℚ) =
        (A^2*B-1) * (weight M i:ℚ) := by
      rw [qweight (Nat.mul_pos hp.pos (Nat.pos_of_ne_zero hi0)), qweight (Nat.pos_of_ne_zero hi0)]
      dsimp [A, B]
      rw [← Nat.mul_add]
      have hb₁ : (M.choose i : ℚ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hiM).ne'
      have hb₂ : ((M+i).choose i : ℚ) ≠ 0 := by exact_mod_cast (Nat.choose_pos (Nat.le_add_left ..)).ne'
      push_cast
      field_simp
    apply PDiv.int_dvd_of_pdiv hp
    rw [Int.cast_sub, hdiff]
    exact (hd.mul hwt).mono (by omega)
  · have hbig : M < i := by omega
    have hbig' := Nat.mul_lt_mul_of_pos_left hbig hp.pos
    simp [weight, hi0, hp.ne_zero, Nat.choose_eq_zero_of_lt hbig, Nat.choose_eq_zero_of_lt hbig']

end A362728Cubic

end

/- base.SeriesFrobenius -/
section

open PowerSeries

namespace A362728

theorem frobenius_dvd {p : ℕ} (hp : p.Prime) (Z : PowerSeries ℤ) :
    (p : PowerSeries ℤ) ∣ Z^p - expand p hp.ne_zero Z := by
  let : Fact p.Prime := ⟨hp⟩
  let red := Int.castRingHom (ZMod p)
  have heq : expand p hp.ne_zero (map red Z) = (map red Z)^p := by
    have h := MvPowerSeries.map_frobenius_expand p hp.ne_zero (f := map red Z)
    rw [ZMod.frobenius_zmod] at h
    simpa only [MvPowerSeries.map_id, RingHom.id_apply, PowerSeries.expand] using h
  let G := Z^p - expand p hp.ne_zero Z
  have hzero : map red G = 0 := by simp only [G, map_sub, map_pow, map_expand, heq, sub_self]
  have hall (n : ℕ) : (p : ℤ) ∣ coeff n G := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    change red (coeff n G) = 0
    rw [← coeff_map, hzero, map_zero]
  choose q hq using hall
  use PowerSeries.mk q
  change G = _
  have hcast : (p : PowerSeries ℤ) = C (p : ℤ) := by simp
  rw [hcast]
  ext n
  rw [coeff_C_mul, coeff_mk, hq]

end A362728

end

/- base.UnitBlockBinomial -/
section

open PowerSeries Finset

namespace A362728Blocks
namespace PrivBaseUnitblockbinomial
end PrivBaseUnitblockbinomial
open PrivBaseUnitblockbinomial

def hWeight (N u : ℕ) : ℤ := ((N-1).choose u : ℤ)^2 * ((N+u).choose u : ℤ)

private noncomputable def PrivBaseUnitblockbinomial.prefixSum (f : PowerSeries ℤ) (u : ℕ) : ℤ := ∑ k ∈ range (u+1), coeff k f

private theorem PrivBaseUnitblockbinomial.prefix_geom (f : PowerSeries ℤ) (u : ℕ) :
    prefixSum f u = coeff u (f * PowerSeries.mk 1) := by
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp [prefixSum]

private theorem PrivBaseUnitblockbinomial.prefix_expand {p : ℕ} (hp : p.Prime) (f : PowerSeries ℤ) (b i : ℕ) (hi : i < p) :
    prefixSum (expand p hp.ne_zero f) (p*b+i) = prefixSum f b := by
  unfold prefixSum
  trans ∑ j ∈ (range (b+1)).image (fun k => p*k), coeff j (expand p hp.ne_zero f)
  · symm
    apply sum_subset
    · intro j hj
      obtain ⟨k,hk,rfl⟩ := mem_image.mp hj
      have h : k ≤ b := by have := mem_range.mp hk; omega
      exact mem_range.mpr (by have := Nat.mul_le_mul_left p h; omega)
    · intro j hj hnot
      apply coeff_expand_of_not_dvd
      rintro ⟨t,rfl⟩
      apply hnot
      refine mem_image.mpr ⟨t,mem_range.mpr ?_,rfl⟩
      by_contra! e
      have h := Nat.mul_le_mul_left p e
      rw [Nat.mul_succ] at h
      have := mem_range.mp hj
      omega
  · rw [sum_image (fun _ _ _ _ e => Nat.mul_left_cancel hp.pos e)]
    simp only [coeff_expand_mul]

private theorem PrivBaseUnitblockbinomial.prefix_step {p : ℕ} (hp : p.Prime) (f : PowerSeries ℤ)
    (m v b i : ℕ) (hi : i < p) :
    (p:ℤ)^(v+1) ∣ prefixSum (f^(p*(m*p^v))) (p*b+i) - prefixSum (f^(m*p^v)) b := by
  rw [← prefix_expand hp (f^(m*p^v)) b i hi]
  have h1 := dvd_sub_pow_of_dvd_sub (A362728.frobenius_dvd hp f) v
  have h2 := h1.trans (sub_dvd_pow_sub_pow _ _ m)
  have h : C ((p:ℤ)^(v+1)) ∣ f^(p*(m*p^v)) - expand p hp.ne_zero (f^(m*p^v)) := by
    simpa only [map_pow, map_natCast, ← pow_mul, Nat.mul_assoc, Nat.mul_comm,
      Nat.mul_left_comm] using h2
  obtain ⟨Q,hQ⟩ := h
  unfold prefixSum
  rw [← sum_sub_distrib]
  apply dvd_sum
  intro k _
  rw [← map_sub, hQ, coeff_C_mul]
  apply dvd_mul_right

private theorem PrivBaseUnitblockbinomial.coeff_one_sub_pow (n j : ℕ) :
    coeff j ((1-X : PowerSeries ℤ)^n) = (-1 : ℤ)^j * n.choose j := by
  induction n generalizing j with
  | zero => cases j <;> simp [coeff_one]
  | succ n ih =>
    rw [pow_succ, mul_sub, mul_one, map_sub]
    cases j with
    | zero => simp [coeff_zero_eq_constantCoeff_apply]
    | succ j =>
      rw [coeff_succ_mul_X, ih, ih, Nat.choose_succ_succ, Nat.cast_add, pow_succ]
      ring

private theorem PrivBaseUnitblockbinomial.prefix_weight {N : ℕ} (hN : 0 < N) (u : ℕ) :
    hWeight N u = (prefixSum ((1-X)^N) u)^2 * prefixSum ((PowerSeries.mk 1)^N) u := by
  rw [prefix_geom, prefix_geom, ← pow_succ, mk_one_pow_eq_mk_choose_add, coeff_mk,
    Nat.choose_symm_add]
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hN.ne'
  have he : (1-X : PowerSeries ℤ)^(k+1) * PowerSeries.mk 1 = (1-X)^k := by
    rw [pow_succ, mul_assoc, mul_comm (1-X : PowerSeries ℤ) (PowerSeries.mk 1),
      mk_one_mul_one_sub_eq_one, mul_one]
  rw [he, coeff_one_sub_pow, mul_pow]
  have hsign : ((-1 : ℤ)^u)^2 = 1 := by
    calc
      _ = ((-1 : ℤ)^2)^u := by rw [← pow_mul, ← pow_mul, Nat.mul_comm u 2]
      _ = 1 := by simp
  simp [hWeight, hsign]

/-- Removing one base-p digit from each index changes this binomial weight by a
multiple of the full p-part guaranteed in its first index. -/
theorem hWeight_step {p : ℕ} (hp : p.Prime) (m v b i : ℕ) (hm : 0 < m) (hi : i < p) :
    (p:ℤ)^(v+1) ∣ hWeight (p*(m*p^v)) (p*b+i) - hWeight (m*p^v) b := by
  have hM : 0 < m*p^v := Nat.mul_pos hm (pow_pos hp.pos _)
  rw [prefix_weight (Nat.mul_pos hp.pos hM), prefix_weight hM]
  exact ((Int.modEq_iff_dvd.mpr (prefix_step hp (1-X) m v b i hi)).pow 2 |>.mul
    (Int.modEq_iff_dvd.mpr (prefix_step hp (PowerSeries.mk 1) m v b i hi))).dvd

end A362728Blocks

end

/- base.UnitBlockAveraging -/
section

open Finset

namespace A362728Blocks
namespace PrivBaseUnitblockaveraging
end PrivBaseUnitblockaveraging
open PrivBaseUnitblockaveraging

/-- Sum on the block starting at b*p^s, of length p^s. -/
def block (p : ℕ) (f : ℕ → ℤ) (s b : ℕ) : ℤ :=
  ∑ i ∈ range (p^s), f (p^s*b+i)

private theorem PrivBaseUnitblockaveraging.split_range {R : Type*} [AddCommMonoid R] (f : ℕ → R) (d m : ℕ) :
    (∑ k ∈ range (d*m), f k) = ∑ i ∈ range m, ∑ j ∈ range d, f (d*i+j) := by
  induction m with
  | zero => simp
  | succ m ih => rw [Nat.mul_succ, sum_range_add, ih, sum_range_succ]

theorem block_succ (p : ℕ) (f : ℕ → ℤ) (s b : ℕ) :
    block p f (s+1) b = ∑ i ∈ range p, block p f s (p*b+i) := by
  unfold block
  rw [pow_succ, split_range]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  congr 1
  ring

/-- At each scale the change of the weight is a multiple of p^(r-s), and its
block sum is a multiple of p^s. Their joint contribution vanishes modulo p^r. -/
theorem weighted_sub {p r : ℕ} (w : ℕ → ℤ) (W : ℕ → ℕ → ℤ)
    (bdiv : ∀ s ≤ r, ∀ b, (p:ℤ)^s ∣ block p w s b)
    (step : ∀ s < r, ∀ b i, i < p → (p:ℤ)^(r-s) ∣ W s (p*b+i) - W (s+1) b)
    (s : ℕ) (hs : s ≤ r) (b : ℕ) :
    (p:ℤ)^r ∣ block p (fun j => W 0 j*w j) s b - W s b * block p w s b := by
  induction s generalizing b with
  | zero => simp [block]
  | succ s ih =>
    rw [block_succ, block_succ, mul_sum, ← sum_sub_distrib]
    apply dvd_sum
    intro i hi
    let k := p*b+i
    have h₁ := ih (by omega) k
    have h₂ := mul_dvd_mul (step s (by omega) b i (mem_range.mp hi)) (bdiv s (by omega) k)
    rw [← pow_add, Nat.sub_add_cancel (by omega : s ≤ r)] at h₂
    convert dvd_add h₁ h₂ using 1
    dsimp only [k]
    ring

theorem weighted_total {p r : ℕ} (w : ℕ → ℤ) (W : ℕ → ℕ → ℤ)
    (bdiv : ∀ s ≤ r, ∀ b, (p:ℤ)^s ∣ block p w s b)
    (step : ∀ s < r, ∀ b i, i < p → (p:ℤ)^(r-s) ∣ W s (p*b+i) - W (s+1) b)
    (n : ℕ) : (p:ℤ)^r ∣ ∑ k ∈ range (p^r*n), W 0 k*w k := by
  rw [split_range]
  apply dvd_sum
  intro b _
  change (p:ℤ)^r ∣ block p (fun k => W 0 k*w k) r b
  have h := weighted_sub w W bdiv step r le_rfl b
  have hd := dvd_mul_of_dvd_right (bdiv r le_rfl b) (W r b)
  simpa only [sub_add_cancel] using dvd_add h hd

end A362728Blocks

end

/- base.UnitInverseSquares -/
section

open Finset

namespace A362728Blocks
namespace PrivBaseUnitinversesquares
end PrivBaseUnitinversesquares
open PrivBaseUnitinversesquares

/-- A positive exponent that represents inverse squares on all units modulo p^r
and vanishes there on multiples of p. -/
def powerIndex (p r : ℕ) : ℕ := (p^(r+1)).totient * (r+2) - 2

private theorem PrivBaseUnitinversesquares.index_size {p : ℕ} (hp : p.Prime) (r : ℕ) :
    r+2 ≤ (p^(r+1)).totient*(r+2) := by
  have h := Nat.totient_pos.mpr (pow_pos hp.pos (r+1))
  simpa using Nat.mul_le_mul_right (r+2) h

theorem le_powerIndex {p : ℕ} (hp : p.Prime) (r : ℕ) : r ≤ powerIndex p r := by
  have := index_size hp r
  unfold powerIndex
  omega

theorem pow_index_add_two {p a s r : ℕ} (hp : p.Prime) (ha : ¬p ∣ a) (hs : s ≤ r) :
    (a : ZMod (p^s))^(powerIndex p r+2) = 1 := by
  have hc : a.Coprime (p^(r+1)) := ((hp.coprime_iff_not_dvd.mpr ha).symm).pow_right _
  have eqn := (Nat.ModEq.pow_totient hc).pow (r+2)
  rw [one_pow, ← pow_mul] at eqn
  have h2 : powerIndex p r+2 = (p^(r+1)).totient*(r+2) := by
    have := index_size hp r
    unfold powerIndex
    omega
  have hsmall := eqn.of_dvd (pow_dvd_pow p (show s ≤ r+1 by omega))
  rw [h2]
  exact_mod_cast (ZMod.natCast_eq_natCast_iff _ _ (p^s)).mpr hsmall

private theorem PrivBaseUnitinversesquares.range_cast {M : ℕ} [NeZero M] (f : ZMod M → ZMod M) :
    (∑ i ∈ range M, f (i : ZMod M)) = ∑ i : ZMod M, f i := by
  rw [← Fin.sum_univ_eq_sum_range]
  have eqv (i : Fin M) : (i.val : ZMod M) = ZMod.finEquiv M i := by
    cases M with
    | zero => exact (NeZero.ne 0 rfl).elim
    | succ m =>
      change Fin.ofNat (m+1) i.val = i
      apply Fin.ext
      exact Nat.mod_eq_of_lt i.isLt
  simp_rw [eqv]
  exact (ZMod.finEquiv M).toEquiv.sum_comp f

theorem power_block_dvd {p r : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (s : ℕ) (hs : s ≤ r)
    (b : ℕ) : (p:ℤ)^s ∣ block p (fun j => ((j+1:ℕ):ℤ)^(powerIndex p r)) s b := by
  by_cases s0 : s=0
  · simp [s0]
  let M := p^s
  let : NeZero M := ⟨pow_ne_zero _ hp.ne_zero⟩
  let d := powerIndex p r
  have h2 : ¬p ∣ 2 := fun h => (by omega : ¬p ≤ 2) (Nat.le_of_dvd (by decide) h)
  have h3 : ¬p ∣ 3 := fun h => (by omega : ¬p ≤ 3) (Nat.le_of_dvd (by decide) h)
  have hu : IsUnit (2 : ZMod M) :=
    (ZMod.isUnit_natCast_iff_not_dvd_pow hp (Nat.pos_of_ne_zero s0)).mpr h2
  have hv : IsUnit (3 : ZMod M) :=
    (ZMod.isUnit_natCast_iff_not_dvd_pow hp (Nat.pos_of_ne_zero s0)).mpr h3
  have hres : (2:ZMod M)^(d+2)=1 := pow_index_add_two hp h2 hs
  let S := ∑ x : ZMod M, x^d
  have hx : (2:ZMod M)^d * S = S := by
    obtain ⟨v,hv⟩ := hu
    rw [← hv]
    dsimp only [S]
    rw [mul_sum]
    simp_rw [← mul_pow]
    exact Equiv.sum_comp v.mulLeft (fun z : ZMod M => z^d)
  have hz : S=0 := by
    apply hv.mul_left_cancel
    rw [mul_zero]
    have h4 : (2:ZMod M)^d * 4 = 1 := by simpa only [pow_add, show (2:ZMod M)^2=4 by norm_num] using hres
    linear_combination -4 * hx + S*h4
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ M).mp (by
    unfold block
    push_cast
    rw [← Nat.cast_pow]
    change (∑ i ∈ range M, (((M : ZMod M)*(b : ZMod M)+(i : ZMod M))+1)^d) = 0
    simp only [ZMod.natCast_self, zero_mul, zero_add]
    rw [range_cast (fun x : ZMod M => (x+1)^d)]
    exact (Equiv.sum_comp (Equiv.addRight (1 : ZMod M)) (fun x : ZMod M => x^d)).trans hz)

end A362728Blocks

end

/- base.UnitShell -/
section

open Finset

namespace A362728Blocks

/-- The scaled inverse-square sum left by the p-unit terms in the raw
Apéry supercongruence. The exponent precision t can exceed r. -/
theorem weighted_unit_shell {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    (m r t : ℕ) (hm : 0 < m) (hrt : r ≤ t) :
    (p:ℤ)^r ∣ ∑ k ∈ range (m*p^r),
      hWeight (m*p^r) k * ((k+1 : ℕ):ℤ)^(powerIndex p t) := by
  let W (s b : ℕ) := hWeight (m*p^(r-s)) b
  let w (k : ℕ) := ((k+1:ℕ):ℤ)^(powerIndex p t)
  have hdiv (s : ℕ) (hs : s ≤ r) (b : ℕ) : (p:ℤ)^s ∣ block p w s b :=
    power_block_dvd hp hp5 s (hs.trans hrt) b
  have hstep (s : ℕ) (hs : s < r) (b i : ℕ) (hi : i < p) :
      (p:ℤ)^(r-s) ∣ W s (p*b+i)-W (s+1) b := by
    let v := r-(s+1)
    have e : r-s=v+1 := by dsimp [v]; omega
    have en : m*p^(r-s)=p*(m*p^v) := by rw [e,pow_succ]; ring
    dsimp only [W]
    rw [en,e]
    exact hWeight_step hp m v b i hm hi
  simpa only [W, w, Nat.sub_zero, Nat.mul_comm (p^r) m] using
    weighted_total w W hdiv hstep m

end A362728Blocks

end

/- base.RawCubic -/
section

open Finset A362728Quad A362728Cubic A362728Blocks OMA.S_oeis_a362728

namespace A362728Cubic
namespace PrivBaseRawcubic
end PrivBaseRawcubic
open PrivBaseRawcubic

private lemma PrivBaseRawcubic.unit_slice {p m : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    (hm : 0 < m) (s : ℕ) :
    (p:ℤ)^(3*s) ∣ ∑ j ∈ (range (m*p^s+1)).filter (fun j => ¬p∣j), weight (m*p^s) j := by
  let N := m*p^s
  let t := 3*s
  let d := powerIndex p t
  have hN : 0 < N := Nat.mul_pos hm (pow_pos hp.pos _)
  have heq (j : ℕ) (hj : 0 < j) :
      (((if ¬p∣j then weight N j else 0):ℤ):(ZMod (p^t))) =
        (N:(ZMod (p^t)))^2 * ((hWeight N (j-1) : ℤ):(ZMod (p^t))) * (j:(ZMod (p^t)))^d := by
    by_cases h : p ∣ j
    · have he : p^t ∣ j^d :=
        (pow_dvd_pow p (le_powerIndex hp t)).trans (pow_dvd_pow_of_dvd h d)
      have he0 : (j:(ZMod (p^t)))^d = 0 := by
        rw [← Nat.cast_pow]
        exact (ZMod.natCast_eq_zero_iff _ _).mpr he
      simp [h, he0]
    · have he := pow_index_add_two hp h (le_refl t)
      have hh := congrArg (fun z : ℤ => (z:(ZMod (p^t)))) (weight_mul_sq hN hj)
      change _ = (N:(ZMod (p^t)))^2 * ((hWeight N (j-1):ℤ):(ZMod (p^t))) * (j:(ZMod (p^t)))^d
      rw [if_pos h]
      have he' : (j:(ZMod (p^t)))^(d+2)=1 := he
      have hbase : (j:(ZMod (p^t)))^2 * ((weight N j:ℤ):(ZMod (p^t))) =
          (N:(ZMod (p^t)))^2 * ((hWeight N (j-1):ℤ):(ZMod (p^t))) := by
        simpa only [hWeight, Int.cast_mul, Int.cast_pow, Int.cast_natCast] using hh
      rw [← hbase]
      calc
        _ = (j:(ZMod (p^t)))^(d+2) * ((weight N j:ℤ):(ZMod (p^t))) := by rw [he',one_mul]
        _ = _ := by rw [pow_add]; ring
  let W := ∑ k ∈ range N, hWeight N k * (((k+1:ℕ):ℤ)^d)
  have hw : (p:ℤ)^s ∣ W := weighted_unit_shell hp hp5 m s t hm (by dsimp [t]; omega)
  have hn : (p:ℤ)^s ∣ (N:ℤ) := by exact_mod_cast (dvd_mul_left (p^s) m)
  have hfinal : (p:ℤ)^t ∣ (N:ℤ)^2 * W := by
    simpa only [t, show 3*s = s+s+s by omega, pow_add, ← sq] using mul_dvd_mul (mul_dvd_mul hn hn) hw
  rw [show (p:ℤ)^(3*s) = ((p^t:ℕ):ℤ) by simp [t], ← ZMod.intCast_zmod_eq_zero_iff_dvd]
  change ((∑ j ∈ (range (N+1)).filter (fun j => ¬p∣j), weight N j : ℤ):(ZMod (p^t))) = 0
  rw [sum_filter, sum_range_succ']
  simp only [dvd_zero, not_true_eq_false, if_false, add_zero]
  rw [Int.cast_sum]
  calc
    _ = ∑ k ∈ range N, (N:(ZMod (p^t)))^2 * ((hWeight N k:ℤ):(ZMod (p^t))) * ((k+1:ℕ):(ZMod (p^t)))^d := by
      apply sum_congr rfl
      intro k hk
      simpa only [Nat.add_sub_cancel] using heq (k+1) (by omega)
    _ = (((N:ℤ)^2 * W : ℤ):(ZMod (p^t))) := by
      simp only [W, Int.cast_mul, Int.cast_pow, Int.cast_natCast, Int.cast_sum, mul_sum]
      apply sum_congr rfl
      intro k hk
      ring
    _ = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr (by simpa using hfinal)

/-- Cubic Gauss congruences for the shifted crystal-ball numbers before framing. -/
theorem raw_cubic {p m : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (hm : 0 < m) (r : ℕ) :
    (p : ℤ)^(3*(r+1)) ∣
      (A108628 (m*p^(r+1)-1) : ℤ) - (A108628 (m*p^r-1) : ℤ) := by
  let M := m*p^r
  have hM : 0 < M := Nat.mul_pos hm (pow_pos hp.pos _)
  have hN : m*p^(r+1) = p*M := by dsimp [M]; rw [pow_succ]; ring
  rw [hN, c_sum (Nat.mul_pos hp.pos hM), c_sum hM]
  rw [← sum_filter_add_sum_filter_not (range (p*M+1)) (fun j => p ∣ j) (weight (p*M))]
  have hdiv : (∑ j ∈ (range (p*M+1)).filter (fun j => p ∣ j), weight (p*M) j) =
      ∑ i ∈ range (M+1), weight (p*M) (p*i) := by
    apply sum_bij (fun j _ => j/p)
    · intro j hj
      obtain ⟨hj, i, rfl⟩ := mem_filter.mp hj
      simp only [mem_range, Nat.mul_div_cancel_left _ hp.pos] at hj ⊢
      exact Nat.lt_succ_of_le (Nat.le_of_mul_le_mul_left (by omega) hp.pos)
    · intro a ha b hb hab
      have h1 := Nat.div_mul_cancel (mem_filter.mp ha).2
      have h2 := Nat.div_mul_cancel (mem_filter.mp hb).2
      rw [hab] at h1
      omega
    · intro i hi
      refine ⟨p*i, mem_filter.mpr ⟨?_, dvd_mul_right _ _⟩, Nat.mul_div_cancel_left _ hp.pos⟩
      simp only [mem_range] at hi ⊢
      exact Nat.lt_succ_of_le (Nat.mul_le_mul_left _ (by omega))
    · intro j hj
      rw [Nat.mul_div_cancel' (mem_filter.mp hj).2]
  rw [hdiv, add_sub_right_comm, ← sum_sub_distrib]
  refine dvd_add (dvd_sum fun i _ => divisible_weight hp hp5 m r i) ?_
  rw [← hN]
  exact unit_slice hp hp5 hm (r+1)

end A362728Cubic

end

/- harmonic.SignedCoeffCore -/
section

open Polynomial Finset OMA.S_oeis_a362728

namespace A362728
namespace PrivHarmonicSignedcoeffcore
end PrivHarmonicSignedcoeffcore
open PrivHarmonicSignedcoeffcore

/-- The signed two-variable polynomial whose horizontal coefficient prefixes
reproduce the registered binomial sum. The outer variable is X. -/
noncomputable def rawQ : Polynomial (Polynomial ℤ) :=
  -((1-X) * (1+C X) * (1-X+C X))

private theorem PrivHarmonicSignedcoeffcore.prefix_first_difference {R : Type*} [CommRing R] (f : Polynomial R) (n : ℕ) :
    (∑ j ∈ range (n+1), ((1-X)*f).coeff j) = f.coeff n := by
  rw [sub_mul, one_mul]
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, ih, coeff_sub, coeff_X_mul]
    abel

private theorem PrivHarmonicSignedcoeffcore.coeff_one_sub_X_pow {R : Type*} [CommRing R] (n j : ℕ) :
    ((1-X : Polynomial R)^n).coeff j = (-1 : R)^j * n.choose j := by
  induction n generalizing j with
  | zero => cases j <;> simp [coeff_one]
  | succ n ih =>
    rw [pow_succ, mul_sub, mul_one, coeff_sub]
    cases j with
    | zero => simp [ih]
    | succ j =>
      rw [coeff_mul_X, ih, ih, Nat.choose_succ_succ, Nat.cast_add, pow_succ]
      ring

private theorem PrivHarmonicSignedcoeffcore.signed_term (r : Polynomial ℤ) (n a j : ℕ) (h : j ≤ n) :
    ((-1 : Polynomial ℤ)^j * a * (r^n * ((-r)^(n-(n-j)) * n.choose (n-j)))) =
      (a : Polynomial ℤ) * ((n.choose j : Polynomial ℤ) * r^(n+j)) := by
  rw [Nat.sub_sub_self h, Nat.choose_symm h, pow_add]
  have hs : (-1 : Polynomial ℤ)^j * (-r)^j = r^j := by rw [← mul_pow]; simp
  linear_combination ((a : Polynomial ℤ) * (n.choose j : Polynomial ℤ) * r^n) * hs

/-- Direct extraction of the signed coefficient prefix, before identifying it
with the named slice in the polynomial Frobenius argument. -/
theorem rawQ_prefix (k : ℕ) :
    (∑ j ∈ range (k+1+1), ((rawQ^(k+1)).coeff j).coeff (k+1)) = (A108628 k : ℤ) := by
  let r : Polynomial ℤ := 1 + X
  let g : Polynomial (Polynomial ℤ) := (1-X)^k * (C (r^(k+1)) * (X+C (-r))^(k+1))
  have hQ : rawQ = (1-X) * C r * (X+C (-r)) := by
    simp only [rawQ, r, map_add, map_one, map_neg]
    ring
  have hg : rawQ^(k+1) = (1-X)*g := by
    rw [hQ]
    simp only [g, mul_pow, map_pow, pow_succ (1-X : Polynomial (Polynomial ℤ))]
    ring
  rw [hg, ← finsetSum_coeff, prefix_first_difference]
  dsimp only [g]
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, finsetSum_coeff]
  simp only [coeff_one_sub_X_pow, coeff_C_mul, coeff_X_add_C_pow]
  unfold A108628
  push_cast
  rw [Finset.sum_range_succ _ (k+1), Nat.choose_eq_zero_of_lt (Nat.lt_succ_self k), Nat.cast_zero, mul_zero,
    zero_mul, coeff_zero, add_zero]
  apply sum_congr rfl
  intro j hj
  have hj' : j ≤ k+1 := by have := mem_range.mp hj; omega
  rw [signed_term r _ _ _ hj', coeff_natCast_mul, coeff_natCast_mul]
  simp only [r, coeff_one_add_X_pow]
  rw [show k+1+j = k+j+1 by omega,
    ← Nat.choose_symm (by omega : j ≤ k+j+1), show k+j+1-j = k+1 by omega]
  ring

end A362728

end

/- base.PolynomialSlice -/
section

open Polynomial Finset
namespace A362728

abbrev BiPoly := Polynomial (Polynomial ℤ)

/-- Sum of coefficients [x^j y^n] for 0 ≤ j ≤ n. -/
noncomputable def slice (f : BiPoly) (n : ℕ) : ℤ :=
  ∑ j ∈ range (n+1), ((f.coeff j).coeff n)

end A362728

end

/- harmonic.RawQSlice -/
section

open OMA.S_oeis_a362728

namespace A362728

theorem rawQ_slice {n : ℕ} (hn : 0 < n) :
    slice (rawQ^n) n = (A108628 (n-1) : ℤ) := by
  cases n with
  | zero => omega
  | succ k => exact rawQ_prefix k

end A362728

end

/- base.PolynomialGauss -/
section

open Polynomial Finset

namespace A362728
namespace PrivBasePolynomialgauss
end PrivBasePolynomialgauss
open PrivBasePolynomialgauss

noncomputable def expandBoth (p : ℕ) : BiPoly →+* BiPoly :=
  (mapRingHom (expand ℤ p).toRingHom).comp (expand (Polynomial ℤ) p).toRingHom

private theorem PrivBasePolynomialgauss.dvd_coeff₂ {m : ℤ} {f : BiPoly} :
    C (C m) ∣ f ↔ ∀ j k, m ∣ (f.coeff j).coeff k := by
  rw [C_dvd_iff_dvd_coeff]
  simp only [C_dvd_iff_dvd_coeff]

private theorem PrivBasePolynomialgauss.first_frobenius {p : ℕ} (hp : p.Prime) (f : BiPoly) :
    (p : BiPoly) ∣ f^p - expandBoth p f := by
  let : Fact p.Prime := ⟨hp⟩
  let red : Polynomial ℤ →+* Polynomial (ZMod p) := mapRingHom (Int.castRingHom (ZMod p))
  let red₂ := mapRingHom red
  have frob_poly : frobenius (Polynomial (ZMod p)) p = (expand (ZMod p) p).toRingHom := by
    apply RingHom.ext
    intro q
    change q ^ p = expand (ZMod p) p q
    rw [← map_frobenius_expand p q, ZMod.frobenius_zmod, map_id]
  have hr (q : Polynomial ℤ) : red (expand ℤ p q) = expand (ZMod p) p (red q) :=
    map_expand
  have hh : (red₂ (f^p - expandBoth p f)) = 0 := by
    rw [map_sub, map_pow, ← map_frobenius_expand p _, frob_poly, sub_eq_zero]
    apply Polynomial.ext
    intro j
    change ((expand _ p (f.map red)).map (expand (ZMod p) p).toRingHom).coeff j =
      ((expandBoth p f).map red).coeff j
    simp only [coeff_map, coeff_expand hp.pos, expandBoth, RingHom.comp_apply,
      coe_mapRingHom, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    by_cases h : p ∣ j <;> simp [h, hr]
  rw [show (p : BiPoly) = C (C (p : ℤ)) by simp, dvd_coeff₂]
  intro j k
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
  have h := congrArg (fun q : Polynomial (Polynomial (ZMod p)) => (q.coeff j).coeff k) hh
  change (((f^p - expandBoth p f).map red).coeff j).coeff k =
    ((0 : Polynomial (Polynomial (ZMod p))).coeff j).coeff k at h
  simpa only [coeff_map, red, coe_mapRingHom, Int.coe_castRingHom, coeff_zero] using h

private theorem PrivBasePolynomialgauss.slice_expand {p : ℕ} (hp : 0 < p) (f : BiPoly) (m : ℕ) :
    slice (expandBoth p f) (m*p) = slice f m := by
  unfold slice
  trans ∑ j ∈ (range (m+1)).image (fun i => i*p), (((expandBoth p f).coeff j).coeff (m*p))
  · symm
    apply sum_subset
    · intro j hj
      obtain ⟨i, hi, rfl⟩ := mem_image.mp hj
      simp only [mem_range] at hi ⊢
      exact Nat.lt_succ_of_le (Nat.mul_le_mul_right _ (by omega))
    · intro j hj hnot
      have hdiv : ¬p ∣ j := by
        rintro ⟨k,rfl⟩
        apply hnot
        refine mem_image.mpr ⟨k, ?_, by ring⟩
        simp only [mem_range] at hj ⊢
        rw [mul_comm p k] at hj
        exact Nat.lt_succ_of_le (Nat.le_of_mul_le_mul_right (by omega) hp)
      simp [expandBoth, coeff_map, coeff_expand hp, hdiv]
  · rw [sum_image (fun _ _ _ _ h => Nat.mul_right_cancel hp h)]
    apply sum_congr rfl
    intro i hi
    simp [expandBoth, coeff_map, coeff_expand_mul hp]

/-- A two-variable polynomial with integer coefficients has Gauss congruences
for its partial diagonal slice. -/
theorem slice_gauss (f : BiPoly) {p : ℕ} (hp : p.Prime) (m r : ℕ) :
    (p : ℤ)^(r+1) ∣ slice (f^(m*p^(r+1))) (m*p^(r+1))
       - slice (f^(m*p^r)) (m*p^r) := by
  have he := dvd_sub_pow_of_dvd_sub (first_frobenius hp f) r
  have he' := he.trans (sub_dvd_pow_sub_pow _ _ m)
  let n := m * p^r
  have h : (p : BiPoly)^(r+1) ∣ f^(n*p) - expandBoth p (f^n) := by
    simpa only [n, map_pow, ← pow_mul, Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc] using he'
  have hh : C (C ((p : ℤ)^(r+1))) ∣ f^(n*p) - expandBoth p (f^n) := by
    simpa only [map_pow, map_natCast] using h
  have hz := dvd_coeff₂.mp hh
  rw [show m*p^(r+1) = n*p by simp [n, pow_succ, mul_assoc],
    ← slice_expand hp.pos (f^n) n]
  unfold slice
  rw [← sum_sub_distrib]
  apply dvd_sum
  intro j hj
  simpa only [coeff_sub] using hz j (n*p)

end A362728

end

/- harmonic.RawGauss -/
section

open OMA.S_oeis_a362728

namespace A362728

/-- The integer binomial input satisfies the first-order Gauss congruences
at every prime and every height. -/
theorem a108628_gauss {p : ℕ} (hp : p.Prime) {m : ℕ} (hm : 0 < m) (r : ℕ) :
    (p : ℤ)^(r+1) ∣
      (A108628 (m*p^(r+1)-1) : ℤ) - (A108628 (m*p^r-1) : ℤ) := by
  have h := slice_gauss rawQ hp m r
  rwa [rawQ_slice (Nat.mul_pos hm (pow_pos hp.pos _)),
    rawQ_slice (Nat.mul_pos hm (pow_pos hp.pos _))] at h

end A362728

end

/- base.H2Audit -/
section

namespace A362728

/-- The registered reduction's ordinary input divisibility follows at every positive index. -/
theorem rawGauss_H2 : (∀ p : ℕ, p.Prime → 7 ≤ p → ∀ k : ℕ, 0 < k → p ∣ k →
    ((p ^ padicValNat p k : ℕ) : ℤ) ∣ (OMA.S_oeis_a362728.A108628 (k-1) : ℤ) - (OMA.S_oeis_a362728.A108628 (k/p-1) : ℤ)) := by
  intro p hp _ k hk hpk
  let : Fact p.Prime := ⟨hp⟩
  have hv : padicValNat p k ≠ 0 := (dvd_iff_padicValNat_ne_zero hk.ne').mp hpk
  obtain ⟨r,hr⟩ := Nat.exists_eq_succ_of_ne_zero hv
  obtain ⟨m,hm⟩ := (pow_padicValNat_dvd : p ^ padicValNat p k ∣ k)
  have hkm : k = m * p^(r+1) := by rwa [hr, mul_comm] at hm
  have hmpos : 0 < m := by
    by_contra! h
    have := Nat.eq_zero_of_le_zero h
    simp [this] at hkm
    omega
  have hdiv : k / p = m * p^r := by
    rw [hkm, pow_succ, ← mul_assoc, Nat.mul_div_cancel _ hp.pos]
  have h := a108628_gauss hp hmpos r
  rw [hr, Int.natCast_pow, hdiv, hkm]
  exact h

end A362728

end

/- harmonic.PrimeDefect -/
section

open PowerSeries Finset OMA.S_oeis_a362728

namespace A362728.PrimeIndex

def source : PowerSeries ℚ :=
  PowerSeries.mk fun k => if k=0 then 0 else (A108628 (k-1) : ℚ)

noncomputable def defect (p : ℕ) (hp : p.Prime) : PowerSeries ℚ :=
  PowerSeries.mk fun k => coeff k (source - expand p hp.ne_zero source) / (k : ℚ)

theorem defect_zero (p : ℕ) (hp : p.Prime) : constantCoeff (defect p hp) = 0 := by
  rw [← coeff_zero_eq_constantCoeff_apply, defect, coeff_mk]; simp

theorem defect_int {p : ℕ} (hp : p.Prime) (hp7 : 7 ≤ p) (k : ℕ) :
    padicNorm p (coeff k (defect p hp)) ≤ 1 := by
  rw [defect, coeff_mk]
  exact OMA.R_oeis_a362728_R1.Analytic.defect_integral hp hp7 rawGauss_H2 k

end A362728.PrimeIndex

end

/- base.BinomialLucas -/
section

open Finset

namespace A362728
namespace PrivBaseBinomiallucas
end PrivBaseBinomiallucas
open PrivBaseBinomiallucas

private theorem PrivBaseBinomiallucas.choose_digits {p : ℕ} [Fact p.Prime] {a b : ℕ}
    (ha : a < p) (hb : b < p) (s t : ℕ) :
    (a + p * s).choose (b + p * t) ≡ a.choose b * s.choose t [MOD p] := by
  have h := Choose.choose_modEq_choose_mod_mul_choose_div_nat
    (p := p) (n := a + p*s) (k := b + p*t)
  have hp := (Fact.out : p.Prime).pos
  simpa [Nat.add_mul_mod_self_left, Nat.add_mul_div_left, hp, Nat.mod_eq_of_lt ha,
    Nat.mod_eq_of_lt hb, Nat.div_eq_of_lt ha, Nat.div_eq_of_lt hb] using h

private theorem PrivBaseBinomiallucas.choose_with_carry {p : ℕ} [Fact p.Prime] {a b : ℕ}
    (ha : a < p) (hb : b < p) (s t : ℕ) :
    (a + b + p * (s + t)).choose (b + p * t) ≡
      (a + b).choose b * (s + t).choose t [MOD p] := by
  by_cases h : a + b < p
  · exact choose_digits h hb (s+t) t
  let u := a + b - p
  have hu : u < b := by dsimp [u]; omega
  have hup : u < p := hu.trans hb
  have h0 : u.choose b = 0 := Nat.choose_eq_zero_of_lt hu
  have h₁ := choose_digits hup hb (s+t+1) t
  have h₂ := choose_digits hup hb 1 0
  have huv : a + b = u + p := by dsimp [u]; omega
  rw [show u + p * (s + t + 1) = a + b + p * (s+t) by rw [huv]; ring, h0, zero_mul] at h₁
  rw [mul_one, ← huv, mul_zero, add_zero, h0, zero_mul] at h₂
  exact h₁.trans (by simpa using (h₂.mul_right ((s + t).choose t)).symm)

def kernel (x y j : ℕ) : ℕ :=
  x.choose j * y.choose j * (y + j).choose j

def rowSum (x y : ℕ) : ℕ := ∑ j ∈ range (x + 1), kernel x y j

private theorem PrivBaseBinomiallucas.kernel_digits {p : ℕ} [Fact p.Prime] {a b j : ℕ}
    (ha : a < p) (hb : b < p) (hj : j < p) (s t k : ℕ) :
    kernel (a + p*s) (b + p*t) (j + p*k) ≡ kernel a b j * kernel s t k [MOD p] := by
  have h := ((choose_digits ha hj s k).mul (choose_digits hb hj t k)).mul
    (choose_with_carry hb hj t k)
  unfold kernel
  rw [show b + p*t + (j + p*k) = b + j + p*(t+k) by ring]
  convert h using 1; ring

private theorem PrivBaseBinomiallucas.sum_modEq {p : ℕ} (f g : ℕ → ℕ) (n : ℕ)
    (h : ∀ i < n, f i ≡ g i [MOD p]) :
    (∑ i ∈ range n, f i) ≡ (∑ i ∈ range n, g i) [MOD p] := by
  induction n with
  | zero => simp only [sum_range_zero]; rfl
  | succ n ih =>
    simpa only [sum_range_succ] using
      (ih (fun i hi => h i (by omega))).add (h n (by omega))

private theorem PrivBaseBinomiallucas.sum_by_blocks (f : ℕ → ℕ) (p s : ℕ) :
    (∑ j ∈ range (p*s), f j) = ∑ k ∈ range s, ∑ j ∈ range p, f (j + p*k) := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [Nat.mul_succ, sum_range_add, ih, sum_range_succ]
    simp only [add_comm]

private theorem PrivBaseBinomiallucas.rowSum_pad {x y n : ℕ} (h : x < n) :
    rowSum x y = ∑ j ∈ range n, kernel x y j := by
  apply sum_subset (range_mono (by omega : x + 1 ≤ n))
  intro j hj hjs
  have hjx : x < j := by simpa using hjs
  simp [kernel, Nat.choose_eq_zero_of_lt hjx]

theorem rowSum_lucas {p : ℕ} [Fact p.Prime] {a b : ℕ}
    (ha : a < p) (hb : b < p) (s t : ℕ) :
    rowSum (a + p*s) (b + p*t) ≡ rowSum a b * rowSum s t [MOD p] := by
  have hcut : a + p*s < p*(s+1) := by rw [Nat.mul_succ]; omega
  rw [rowSum_pad hcut, sum_by_blocks]
  calc
    _ ≡ ∑ k ∈ range (s+1), ∑ j ∈ range p, kernel a b j * kernel s t k [MOD p] := by
      apply sum_modEq
      intro k hk
      apply sum_modEq
      intro j hj
      exact kernel_digits ha hb hj s t k
    _ = rowSum a b * rowSum s t := by
      rw [rowSum_pad ha, rowSum, mul_sum]
      simp only [sum_mul]

end A362728

end

/- wz.Reflection -/
section

open Finset Polynomial
namespace A362728.Reflection
namespace PrivWzReflection
end PrivWzReflection
open PrivWzReflection

private abbrev PrivWzReflection.P2 (R : Type*) [CommRing R] := Polynomial (Polynomial R)

private noncomputable def PrivWzReflection.diag₂ {R : Type*} [CommRing R] (n : ℕ) (F : P2 R) : R :=
  (F.coeff n).coeff n

private lemma PrivWzReflection.diag_sep {R : Type*} [CommRing R] (n h m i j : ℕ) (c : R)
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

private lemma PrivWzReflection.lower_step {R : Type*} [CommRing R] (n k : ℕ) :
    (n.choose (k+1) : R) * ((k:R)+1) = ((n:R)-k) * (n.choose k:R) := by
  by_cases h : k ≤ n
  · have e := congrArg (fun j : ℕ => (j : R)) (Nat.choose_succ_right_eq n k)
    push_cast [Nat.cast_sub h] at e
    simpa only [mul_comm] using e
  · simp [Nat.choose_eq_zero_of_lt (show n<k by omega),
      Nat.choose_eq_zero_of_lt (show n<k+1 by omega)]

private lemma PrivWzReflection.complement {p : ℕ} [Fact p.Prime] (a b : ℕ) (hab : a+b+1=p)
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

private lemma PrivWzReflection.sign_sq (R : Type*) [CommRing R] (k : ℕ) : ((-1:R)^k)^2 = 1 := by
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

end A362728.Reflection

end

/- heighttwo.defect.Cartier -/
section

open PowerSeries Finset

namespace A362728.HeightTwo

noncomputable def sectionZero (p : ℕ) (A : PowerSeries ℚ) : PowerSeries ℚ :=
  PowerSeries.mk fun k => coeff (p*k) A

theorem coeff_sectionZero (p k : ℕ) (A : PowerSeries ℚ) :
    coeff k (sectionZero p A) = coeff (p*k) A := coeff_mk _ _

/-- Every coefficient has p-adic valuation at least t. -/
def bound (p : ℕ) [Fact p.Prime] (t : ℕ) (A : PowerSeries ℚ) : Prop :=
  ∀ k, padicNorm p (coeff k A) ≤ (p:ℚ)^(-(t:ℤ))

end A362728.HeightTwo

end

/- heighttwo.defect.RawBounds -/
section

open PowerSeries OMA.S_oeis_a362728 A362728.PrimeIndex

namespace A362728.HeightTwo
namespace PrivDefectRawbounds
end PrivDefectRawbounds
open PrivDefectRawbounds

private theorem PrivDefectRawbounds.coeff_defect_multiple {p j : ℕ} [pp : Fact p.Prime] (hp7 : 7≤p) (hj : 0<j) :
    padicNorm p (coeff (p*j) (defect p pp.out)) ≤ (padicNorm p ((p*j : ℕ):ℚ))^2 := by
  let k := p*j
  have hk : 0<k := Nat.mul_pos pp.out.pos hj
  have hpk : p ∣ k := dvd_mul_right _ _
  have hv := (dvd_iff_padicValNat_ne_zero hk.ne').mp hpk
  obtain ⟨r,hr⟩ := Nat.exists_eq_succ_of_ne_zero hv
  obtain ⟨m,hm⟩ := (pow_padicValNat_dvd : p ^ padicValNat p k ∣ k)
  have hkm : k = m*p^(r+1) := by rwa [hr,mul_comm] at hm
  have hmpos : 0 < m := by by_contra! h; simp [Nat.eq_zero_of_le_zero h] at hkm; omega
  have hdiv : k/p=m*p^r := by
    rw [hkm,pow_succ,←mul_assoc,Nat.mul_div_cancel _ pp.out.pos]
  have hdj : k/p=j := Nat.mul_div_cancel_left _ pp.out.pos
  have hraw : (p:ℤ)^(3*(r+1)) ∣ (A108628 (k-1):ℤ) - (A108628 (j-1):ℤ) := by
    rw [←hdj,hdiv,hkm]
    exact A362728Cubic.raw_cubic pp.out (by omega) hmpos r
  have hrawnorm : padicNorm p ((A108628 (k-1):ℚ)-A108628 (j-1)) ≤
      (p:ℚ)^(-(3*(r+1):ℕ):ℤ) := by
    simpa using (padicNorm.dvd_iff_norm_le (p:=p)).mp hraw
  have heq : coeff (p*j) (defect p pp.out) = ((A108628 (k-1):ℚ)-A108628 (j-1)) / k := by
    rw [defect,coeff_mk,map_sub,coeff_expand_mul,source,coeff_mk,coeff_mk,if_neg hk.ne',if_neg hj.ne']
  rw [heq,padicNorm.div]
  change _ / padicNorm p (k:ℚ) ≤ (padicNorm p (k:ℚ))^2
  have hkq : (k:ℚ)≠0 := by exact_mod_cast hk.ne'
  apply (div_le_iff₀ (lt_of_le_of_ne (padicNorm.nonneg _) (Ne.symm (padicNorm.nonzero hkq)))).mpr
  apply hrawnorm.trans_eq
  rw [←pow_succ,padicNorm.eq_zpow_of_nonzero hkq,padicValRat.of_nat,hr]
  rw [←zpow_natCast ((p:ℚ)^(-(↑(r+1):ℤ))) 3,←zpow_mul]
  congr 1
  push_cast
  ring

theorem defect_section_bound {p : ℕ} [pp : Fact p.Prime] (hp7 : 7≤p) :
    bound p 2 (sectionZero p (defect p pp.out)) := by
  intro j
  by_cases h : j=0
  · rw [h,coeff_sectionZero,mul_zero,coeff_zero_eq_constantCoeff_apply,defect_zero,padicNorm.zero]
    positivity
  rw [coeff_sectionZero]
  apply (coeff_defect_multiple hp7 (Nat.pos_of_ne_zero h)).trans
  rw [Nat.cast_mul,padicNorm.mul,padicNorm.padicNorm_p_of_prime,mul_pow]
  have hj := pow_le_pow_left₀ (padicNorm.nonneg _) (padicNorm.of_nat (p:=p) j) 2
  simpa [zpow_neg] using mul_le_mul_of_nonneg_left hj (sq_nonneg ((p:ℚ)⁻¹))

theorem defect_double_bound {p : ℕ} [pp : Fact p.Prime] (hp7 : 7≤p) :
    bound p 4 (sectionZero p (sectionZero p (defect p pp.out))) := by
  intro j
  by_cases h : j=0
  · rw [h,coeff_sectionZero,mul_zero,coeff_sectionZero,mul_zero,coeff_zero_eq_constantCoeff_apply,
      defect_zero,padicNorm.zero]
    positivity
  simp only [coeff_sectionZero]
  apply (coeff_defect_multiple hp7 (Nat.mul_pos pp.out.pos (Nat.pos_of_ne_zero h))).trans
  rw [Nat.cast_mul,Nat.cast_mul,padicNorm.mul,padicNorm.mul,padicNorm.padicNorm_p_of_prime]
  have hj := pow_le_pow_left₀ (padicNorm.nonneg _) (padicNorm.of_nat (p:=p) j) 2
  calc
    _ = ((p:ℚ)⁻¹)^4 * (padicNorm p (j:ℚ))^2 := by ring
    _ ≤ ((p:ℚ)⁻¹)^4 * 1^2 := mul_le_mul_of_nonneg_left hj (by positivity)
    _ = _ := by simp [zpow_neg]

end A362728.HeightTwo

end

/- heighttwo.defect.Residual -/
section

open PowerSeries A362728Taylor A362728.PrimeIndex OMA.S_oeis_a362728

namespace A362728.HeightTwo

noncomputable def kernel (p : ℕ) (F : PowerSeries ℚ) : PowerSeries ℚ :=
  C ((p:ℚ)^2)⁻¹ * sectionZero p (F*sectionZero p F) +
  C (1/(2*(p:ℚ))) * sectionZero p (sectionZero p (F^2))

end A362728.HeightTwo

end

/- heighttwo.defect.Criterion -/
section

open PowerSeries A362728.PrimeIndex OMA.S_oeis_a362728

namespace A362728.HeightTwo

end A362728.HeightTwo

namespace A362728.HeightTwo.Blocks

open Finset
variable {R : Type*} [CommRing R]

def conv (k : ℕ) (f g : ℕ → R) : R := ∑ i ∈ range k, f i*g (k-i)

end A362728.HeightTwo.Blocks

namespace A362728.HeightTwo

open Finset Blocks

private theorem norm_section_quotient {p : ℕ} [pp : Fact p.Prime] (hp7 : 7≤p) (k : ℕ) :
    padicNorm p (coeff (p*k) (defect p pp.out) / (p:ℚ)^2) ≤ 1 := by
  have h := defect_section_bound hp7 k
  rw [coeff_sectionZero] at h
  rw [padicNorm.div,IsAbsoluteValue.abv_pow (padicNorm p),padicNorm.padicNorm_p_of_prime]
  apply (div_le_one (by positivity)).mpr
  simpa only [Nat.cast_ofNat,zpow_neg,zpow_ofNat,inv_pow] using h

noncomputable def liftF {p : ℕ} [pp : Fact p.Prime] (hp7 : 7≤p) (k : ℕ) : ℤ_[p] :=
  ⟨((coeff k (defect p pp.out) : ℚ) : ℚ_[p]), by
    rw [Padic.eq_padicNorm]; exact_mod_cast defect_int pp.out hp7 k⟩

noncomputable def liftG {p : ℕ} [pp : Fact p.Prime] (hp7 : 7≤p) (k : ℕ) : ℤ_[p] :=
  ⟨((coeff (p*k) (defect p pp.out) / (p:ℚ)^2 : ℚ) : ℚ_[p]), by
    rw [Padic.eq_padicNorm]; exact_mod_cast norm_section_quotient hp7 k⟩

end A362728.HeightTwo

namespace A362728.HeightTwo.Bridge

abbrev rawC (i : ℕ) : ℕ := A108628 (i-1)

theorem coeffF_unit {p j : ℕ} [pp : Fact p.Prime] (hj : ¬p ∣ j) :
    coeff j (defect p pp.out) * (j:ℚ)=rawC j := by
  have hj0 : j≠0 := by rintro rfl; simp at hj
  rw [defect,coeff_mk,map_sub,coeff_expand_of_not_dvd _ _ _ hj,sub_zero,source,coeff_mk,
    if_neg hj0,div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr hj0)]

theorem apery_lucas {p : ℕ} [pp : Fact p.Prime] (t i : ℕ) (hi : i < p) :
    aperyZetaTwo (p*t+i) ≡ aperyZetaTwo t*aperyZetaTwo i [MOD p] := by
  have hb (k : ℕ) : A362728.rowSum k k = aperyZetaTwo k := by
    simp [A362728.rowSum,A362728.kernel,aperyZetaTwo,sq]
  rw [Nat.add_comm,Nat.mul_comm (aperyZetaTwo t),←hb,←hb,←hb]
  exact A362728.rowSum_lucas hi hi t t

end A362728.HeightTwo.Bridge

end

/- heightthree.kernel.Previous -/
section

open Finset PowerSeries A362728Taylor A362728.PrimeIndex OMA.S_oeis_a362728
open A362728.HeightTwo A362728.HeightTwo.Blocks

namespace A362728.HeightThree
namespace PrivKernelPrevious
end PrivKernelPrevious
open PrivKernelPrevious

private theorem PrivKernelPrevious.coeff_defect_multiple {p j : ℕ} [pp : Fact p.Prime] (hp7 : 7≤p) (hj : 0<j) :
    padicNorm p (coeff (p*j) (defect p pp.out)) ≤ (padicNorm p ((p*j : ℕ):ℚ))^2 := by
  let k := p*j
  have hk : 0<k := Nat.mul_pos pp.out.pos hj
  have hpk : p ∣ k := dvd_mul_right _ _
  have hv := (dvd_iff_padicValNat_ne_zero hk.ne').mp hpk
  obtain ⟨r,hr⟩ := Nat.exists_eq_succ_of_ne_zero hv
  obtain ⟨m,hm⟩ := (pow_padicValNat_dvd : p ^ padicValNat p k ∣ k)
  have hkm : k = m*p^(r+1) := by rwa [hr,mul_comm] at hm
  have hmpos : 0 < m := by by_contra! h; simp [Nat.eq_zero_of_le_zero h] at hkm; omega
  have hdiv : k/p=m*p^r := by
    rw [hkm,pow_succ,←mul_assoc,Nat.mul_div_cancel _ pp.out.pos]
  have hdj : k/p=j := Nat.mul_div_cancel_left _ pp.out.pos
  have hraw : (p:ℤ)^(3*(r+1)) ∣ (A108628 (k-1):ℤ) - (A108628 (j-1):ℤ) := by
    rw [←hdj,hdiv,hkm]
    exact A362728Cubic.raw_cubic pp.out (by omega) hmpos r
  have hrawnorm : padicNorm p ((A108628 (k-1):ℚ)-A108628 (j-1)) ≤
      (p:ℚ)^(-(3*(r+1):ℕ):ℤ) := by
    simpa using (padicNorm.dvd_iff_norm_le (p:=p)).mp hraw
  have heq : coeff (p*j) (defect p pp.out) = ((A108628 (k-1):ℚ)-A108628 (j-1)) / k := by
    rw [defect,coeff_mk,map_sub,coeff_expand_mul,source,coeff_mk,coeff_mk,if_neg hk.ne',if_neg hj.ne']
  rw [heq,padicNorm.div]
  change _ / padicNorm p (k:ℚ) ≤ (padicNorm p (k:ℚ))^2
  have hkq : (k:ℚ)≠0 := by exact_mod_cast hk.ne'
  apply (div_le_iff₀ (lt_of_le_of_ne (padicNorm.nonneg _) (Ne.symm (padicNorm.nonzero hkq)))).mpr
  apply hrawnorm.trans_eq
  rw [←pow_succ,padicNorm.eq_zpow_of_nonzero hkq,padicValRat.of_nat,hr]
  rw [←zpow_natCast ((p:ℚ)^(-(↑(r+1):ℤ))) 3,←zpow_mul]
  congr 1
  push_cast
  ring

theorem triple_bound {p : ℕ} [pp : Fact p.Prime] (hp7 : 7≤p) :
    bound p 6 (sectionZero p (sectionZero p (sectionZero p (defect p pp.out)))) := by
  intro j
  by_cases h : j=0
  · rw [h,coeff_sectionZero,mul_zero,coeff_sectionZero,mul_zero,coeff_sectionZero,mul_zero,coeff_zero_eq_constantCoeff_apply,defect_zero,padicNorm.zero]
    positivity
  simp only [coeff_sectionZero]
  apply (coeff_defect_multiple hp7 (Nat.mul_pos pp.out.pos (Nat.mul_pos pp.out.pos (Nat.pos_of_ne_zero h)))).trans
  simp only [Nat.cast_mul,padicNorm.mul,padicNorm.padicNorm_p_of_prime]
  calc
    _ = ((p:ℚ)⁻¹)^6 * (padicNorm p (j:ℚ))^2 := by ring
    _ ≤ ((p:ℚ)⁻¹)^6 * 1^2 := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (padicNorm.nonneg _) (padicNorm.of_nat j) 2) (by positivity)
    _ = _ := by simp [zpow_neg]

end A362728.HeightThree

end

/- heightthree.kernel.Residual -/
section

open PowerSeries A362728Taylor A362728.PrimeIndex OMA.S_oeis_a362728
open A362728.HeightTwo
namespace A362728.HeightThree

/-- The first possible digit of the defect at height three. -/
noncomputable def kernelThree (p : ℕ) (F : PowerSeries ℚ) : PowerSeries ℚ :=
  C ((p:ℚ)^4)⁻¹ * sectionZero p (F*sectionZero p (sectionZero p F)) +
  C (p:ℚ)⁻¹ * sectionZero p (HeightTwo.kernel p F)

end A362728.HeightThree

end

/- heightthree.kernel.Digit -/
section

open Finset PowerSeries A362728.PrimeIndex
open A362728.HeightTwo A362728.HeightTwo.Blocks
namespace A362728.HeightThree
namespace PrivKernelDigit
end PrivKernelDigit
open PrivKernelDigit

private theorem PrivKernelDigit.coeff_conv_three (A B : PowerSeries ℚ) (k : ℕ) (b0 : coeff 0 B=0) :
    coeff k (A*B)=conv k (fun j => coeff j A) (fun j => coeff j B) := by
  rw [coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,sum_range_succ]
  simp only [Nat.sub_self,b0,mul_zero,add_zero,conv]

private theorem PrivKernelDigit.conv_div_three (s : ℕ) (p : ℕ) (k : ℕ) (f g : ℕ → ℚ) :
    conv k f (fun j => g j/(p:ℚ)^s) = ((p:ℚ)^s)⁻¹*conv k f g := by
  rw [conv,conv,mul_sum]
  apply sum_congr rfl
  intro j _
  rw [div_eq_mul_inv]; ring

theorem scaled_kernel_three (p m : ℕ) (hp : 0<p) (F : PowerSeries ℚ) (f0 : coeff 0 F=0) :
    2*(p:ℚ)^2*coeff m (kernelThree p F) =
      2*p^2*conv (p*m) (fun i => coeff i F) (fun j => coeff (p*(p*j)) F/(p:ℚ)^4) +
      2*p*conv (p*(p*m)) (fun i => coeff i F) (fun j => coeff (p*j) F/(p:ℚ)^2) +
      conv (p*(p*(p*m))) (fun i => coeff i F) (fun j => coeff j F) := by
  have hpq : (p:ℚ) ≠ 0 := by exact_mod_cast hp.ne'
  have f1 : coeff 0 (sectionZero p F)=0 := by rw [coeff_sectionZero,mul_zero,f0]
  have f2 : coeff 0 (sectionZero p (sectionZero p F))=0 := by rw [coeff_sectionZero,mul_zero,f1]
  rw [kernelThree,map_add,coeff_C_mul,coeff_C_mul,coeff_sectionZero,coeff_sectionZero,
    HeightTwo.kernel,map_add,coeff_C_mul,coeff_C_mul,coeff_sectionZero,coeff_sectionZero,coeff_sectionZero,
    coeff_conv_three _ _ _ f2,coeff_conv_three _ _ _ f1,pow_two F,coeff_conv_three _ _ _ f0,conv_div_three,conv_div_three]
  simp only [coeff_sectionZero]
  field_simp
  ring

noncomputable def liftJ {p : ℕ} [pp : Fact p.Prime] (hp7 : 7≤p) (j : ℕ) : ℤ_[p] :=
  ⟨((coeff (p*(p*j)) (defect p pp.out)/(p:ℚ)^4 : ℚ) : ℚ_[p]), by
    rw [Padic.eq_padicNorm]
    have hq : padicNorm p (coeff (p*(p*j)) (defect p pp.out)/(p:ℚ)^4) ≤ 1 := by
      have h := defect_double_bound hp7 j
      rw [coeff_sectionZero,coeff_sectionZero] at h
      rw [padicNorm.div,IsAbsoluteValue.abv_pow (padicNorm p),padicNorm.padicNorm_p_of_prime]
      apply (div_le_one (by positivity)).mpr
      simpa only [Nat.cast_ofNat,zpow_neg,zpow_ofNat,inv_pow] using h
    exact_mod_cast hq⟩

end A362728.HeightThree

end

/- heightthree.apery.Residue -/
section

open Finset
namespace A362728.HeightThree.Residue

variable {R : Type*} [CommRing R]

/-- A fraction with a denominator whose image is a unit has a well-defined
residue in `R`. This description also applies to composite residue rings. -/
def agrees (q : ℚ) (z : R) : Prop :=
  ∃ a b : ℤ, q*b=a ∧ IsUnit (b:R) ∧ z*b=a

theorem unique {q : ℚ} {x y : R} (hx : agrees q x) (hy : agrees q y) : x=y := by
  obtain ⟨a,b,hab,hb,hx'⟩ := hx
  obtain ⟨c,d,hcd,hd,hy'⟩ := hy
  have h : a*d=c*b := by exact_mod_cast (show (a:ℚ)*d=c*b by rw [←hab,←hcd]; ring)
  have h' := congrArg (fun i : ℤ => (i:R)) h
  push_cast at h'
  apply (hb.mul hd).mul_left_inj.mp
  linear_combination (d:R)*hx'-(b:R)*hy'+h'

theorem integer (n : ℤ) : agrees (n:ℚ) (n:R) := ⟨n,1,by simp,by simp,by simp⟩
theorem nat (n : ℕ) : agrees (n:ℚ) (n:R) := by simpa using integer (R:=R) (n:ℤ)
theorem zero : agrees 0 (0:R) := by simpa using integer (R:=R) 0
theorem one : agrees 1 (1:R) := by simpa using integer (R:=R) 1

theorem add {q t : ℚ} {x y : R} (hx : agrees q x) (hy : agrees t y) : agrees (q+t) (x+y) := by
  obtain ⟨a,b,ha,hu,hb⟩ := hx
  obtain ⟨c,d,hc,hv,hd⟩ := hy
  refine ⟨a*d+c*b,b*d,?_,by simpa using hu.mul hv,?_⟩ <;> push_cast
  · linear_combination (d:ℚ)*ha+(b:ℚ)*hc
  · linear_combination (d:R)*hb+(b:R)*hd

theorem neg {q : ℚ} {x : R} (hx : agrees q x) : agrees (-q) (-x) := by
  obtain ⟨a,b,ha,hu,hb⟩ := hx
  exact ⟨-a,b,by simpa using congrArg Neg.neg ha,hu,by simpa using congrArg Neg.neg hb⟩

theorem sub {q t : ℚ} {x y : R} (hx : agrees q x) (hy : agrees t y) : agrees (q-t) (x-y) := by
  simpa only [sub_eq_add_neg] using add hx (neg hy)

theorem mul {q t : ℚ} {x y : R} (hx : agrees q x) (hy : agrees t y) : agrees (q*t) (x*y) := by
  obtain ⟨a,b,ha,hu,hb⟩ := hx
  obtain ⟨c,d,hc,hv,hd⟩ := hy
  refine ⟨a*c,b*d,?_,by simpa using hu.mul hv,?_⟩ <;> push_cast
  · linear_combination (t*d)*ha+(a:ℚ)*hc
  · linear_combination (y*d)*hb+(a:R)*hd

theorem pow {q : ℚ} {x : R} (hx : agrees q x) (n : ℕ) : agrees (q^n) (x^n) := by
  induction n with
  | zero => simpa using (one (R:=R))
  | succ n ih => simpa only [pow_succ] using mul ih hx

theorem inverse {q : ℚ} {x y : R} (hx : agrees q x) (hq : q≠0) (hy : x*y=1) :
    agrees q⁻¹ y := by
  obtain ⟨a,b,ha,hu,hb⟩ := hx
  have hx' := isUnit_iff_exists_inv.mpr ⟨y,hy⟩
  refine ⟨b,a,?_,hb ▸ hx'.mul hu,?_⟩
  · rw [←ha]; field_simp
  · linear_combination -y*hb+(b:R)*hy

theorem sum {α : Type*} (s : Finset α) (f : α → ℚ) (g : α → R)
    (h : ∀ i∈s, agrees (f i) (g i)) : agrees (∑ i ∈ s, f i) (∑ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (zero (R:=R))
  | insert a s ha ih =>
    rw [sum_insert ha,sum_insert ha]
    exact add (h _ (mem_insert_self _ _)) (ih fun i hi => h i (mem_insert_of_mem hi))

theorem prod {α : Type*} (s : Finset α) (f : α → ℚ) (g : α → R)
    (h : ∀ i∈s, agrees (f i) (g i)) : agrees (∏ i ∈ s, f i) (∏ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (one (R:=R))
  | insert a s ha ih =>
    rw [prod_insert ha,prod_insert ha]
    exact mul (h _ (mem_insert_self _ _)) (ih fun i hi => h i (mem_insert_of_mem hi))

end A362728.HeightThree.Residue

end

/- heightthree.apery.Shift -/
section

open Finset

namespace A362728.HeightThree.Shift
namespace PrivAperyShift
end PrivAperyShift
open PrivAperyShift

variable {R : Type*} [CommRing R]

/-- The edge form of the finite Green identity. The four entries are the two
adjacent rows of each solution. The second solution is read backwards. -/
def flux (x U V a b c d : R) : R :=
  (x^2-V)*a*c + (x^2+4*U)*b*d + 2*(V-U)*a*d

def recRow (x U U' a b c : R) : Prop :=
  ((x+1)^2+4*U')*c = (11*x*(x+1)+3+2*(U+U'))*b + (x^2-U)*a

theorem flux_step (x U U' V V' a b B C c d : R)
    (hf : recRow x U U' a b B) (hg : recRow (-x-1) V' V C c d) :
    flux (x+1) U' V' b B C c - flux x U V a b c d =
      (V-U)*(2*b-a)*(2*d-c) := by
  unfold recRow at hf hg
  unfold flux
  linear_combination c*hf-b*hg

/-- The arrays `F` and `H` are shifted by one to include the zero fictitious
row to the left of their respective initial values. -/
theorem sum_flux (N : ℕ) (s : R) (U V F H : ℕ → R)
    (hf : ∀ i<N, recRow (s+i) (U i) (U (i+1)) (F i) (F (i+1)) (F (i+2)))
    (hg : ∀ i<N, recRow (-(s+i)-1) (V (i+1)) (V i)
      (H (N-(i+1))) (H (N-i)) (H (N+1-i))) :
    (∑ i ∈ range N, (V i-U i)*(2*F (i+1)-F i)*(2*H (N+1-i)-H (N-i))) =
      flux (s+N) (U N) (V N) (F N) (F (N+1)) (H 0) (H 1) -
        flux s (U 0) (V 0) (F 0) (F 1) (H N) (H (N+1)) := by
  let edge (i : ℕ) := flux (s+i) (U i) (V i) (F i) (F (i+1)) (H (N-i)) (H (N+1-i))
  calc
    _ = ∑ i ∈ range N, (edge (i+1)-edge i) := by
      refine sum_congr rfl fun i hi => ?_
      have lt := mem_range.mp hi
      unfold edge
      rw [show N+1-(i+1)=N-i by omega,Nat.cast_succ,←add_assoc]
      exact (flux_step _ _ _ _ _ _ _ _ _ _ _ (hf i lt) (hg i lt)).symm
    _ = _ := by rw [sum_range_sub]; simp [edge]

theorem finite_flux (N : ℕ) (hN : 0<N) (s : R) (U V F H : ℕ → R)
    (hf : ∀ i<N, recRow (s+i) (U i) (U (i+1)) (F i) (F (i+1)) (F (i+2)))
    (hg : ∀ i<N, recRow (-(s+i)-1) (V (i+1)) (V i)
      (H (N-(i+1))) (H (N-i)) (H (N+1-i)))
    (hU : U 0=s^2) (hV : V N=(s+N)^2) (hF : F 1=1) (hH : H 1=1) :
    (∑ j ∈ range (N-1), (V (j+1)-U (j+1))*(2*F (j+2)-F (j+1))*
        (2*H (N+1-(j+1))-H (N-(j+1)))) =
      ((s+N)^2+4*U N)*F (N+1)+2*(V N-U N)*F N -
        ((s^2+4*V 0)*H (N+1)+2*(U 0-V 0)*H N) := by
  have h := sum_flux N s U V F H hf hg
  conv_lhs at h => rw [show N=N-1+1 by omega, sum_range_succ']
  simp only [show N-1+1=N by omega,Nat.sub_zero,zero_add] at h
  unfold flux at h
  rw [hU,hV,hF,hH] at *
  linear_combination h

def normalizer (s : ℚ) (k : ℕ) : ℚ :=
  ∏ i ∈ range k, ((((i:ℚ)+1)*(((i:ℚ)+1)^2+s^2))⁻¹)

def rows (N : ℕ) (s x : ℚ) : ℚ :=
  ∑ k ∈ range (N+1), Deform.term x (s^2) (normalizer s) k

private theorem PrivAperyShift.normalizer_step (s : ℚ) (k : ℕ) :
    normalizer s (k+1)*((k:ℚ)+1)*(((k:ℚ)+1)^2+s^2)=normalizer s k := by
  have h : 0<((k:ℚ)+1)^2+s^2 := by positivity
  rw [normalizer,prod_range_succ]
  change normalizer s k * _ * _ * _ = _
  field_simp

theorem row_rec (N i : ℕ) (hi : i<N) (s : ℚ)
    (h0 : s+i≠0) (h1 : s+(i:ℚ)+1≠0) :
    recRow (s+i) (s^4/(s+i)^2) (s^4/(s+(i:ℚ)+1)^2)
      (rows N s (s+i-1)) (rows N s (s+i)) (rows N s (s+i+1)) := by
  have hw := Deform.recurrence (s+(i:ℚ)) (s^2) (normalizer s) N
    (fun k _ => normalizer_step s k) (by
      have h : Deform.down (s+i) (s^2) N=0 := by
        exact prod_eq_zero (mem_range.mpr hi) (by ring)
      simp only [Deform.term,h,mul_zero,zero_mul])
  change Deform.ca _ _ * rows N s (s+i+1) = Deform.cb _ _ * rows N s (s+i)+
    Deform.cc _ _ * rows N s (s+i-1) at hw
  unfold Deform.ca Deform.cb Deform.cc at hw
  unfold recRow
  field_simp
  apply mul_left_cancel₀ h1
  linear_combination hw

theorem rows_at_start (N : ℕ) (s : ℚ) : rows N s s=1 := by
  unfold rows
  rw [sum_eq_single 0]
  · simp [Deform.term,Deform.down,Deform.up,normalizer]
  · intro k _ hk
    have h : Deform.down s (s^2) k=0 := prod_eq_zero (mem_range.mpr (Nat.pos_of_ne_zero hk)) (by simp)
    simp [Deform.term,h]
  · simp

def padded (N : ℕ) (s : ℚ) (i : ℕ) := rows N s (s+(i:ℚ)-1)

def w (N : ℕ) (s : ℚ) (i : ℕ) :=
  (2*padded N s (i+1)-padded N s i)*
    (2*padded N (-(N:ℚ)-s) (N+1-i)-padded N (-(N:ℚ)-s) (N-i))/(s+i)^2

def endpoint (N : ℕ) (s : ℚ) :=
  (((s+N)^4+4*s^4)*padded N s (N+1)+2*((s+N)^4-s^4)*padded N s N)/(s+N)^2

/-- Exact shifted two-solution identity, before any reduction modulo a prime. -/
theorem rational_flux (N : ℕ) (hN : 0<N) (s : ℚ) (hs : ∀ k≤N, s+k≠0) :
    ((-(N:ℚ)-s)^4-s^4)*(∑ j ∈ range (N-1), w N s (j+1)) =
      endpoint N s - endpoint N (-(N:ℚ)-s) := by
  let t : ℚ := -(N:ℚ)-s
  let U (i : ℕ) := s^4/(s+i)^2
  let V (i : ℕ) := t^4/(s+i)^2
  have hF (i : ℕ) (hi : i<N) : recRow (s+i) (U i) (U (i+1))
      (padded N s i) (padded N s (i+1)) (padded N s (i+2)) := by
    have hn := hs (i+1) (by omega)
    rw [Nat.cast_succ,←add_assoc] at hn
    have h := row_rec N i hi s (hs i (by omega)) hn
    simpa only [padded,U,Nat.cast_succ,Nat.cast_add,Nat.cast_ofNat,←add_assoc,
      add_sub_cancel_right,show (2:ℚ)=1+1 by norm_num] using h
  have hG (i : ℕ) (hi : i<N) : recRow (-(s+i)-1) (V (i+1)) (V i)
      (padded N t (N-(i+1))) (padded N t (N-i)) (padded N t (N+1-i)) := by
    have hidx : t+((N-(i+1):ℕ):ℚ)= -(s+i)-1 := by
      rw [Nat.cast_sub (by omega : i+1≤N),Nat.cast_succ]; dsimp [t]; ring
    have hn := hs (i+1) (by omega)
    rw [Nat.cast_succ,←add_assoc] at hn
    have h := row_rec N (N-(i+1)) (by omega) t (by rw [hidx]; intro e; apply hn; linarith)
      (by rw [hidx]; intro e; apply hs i (by omega); linarith)
    rw [hidx] at h
    unfold padded V
    have ha : t+((N-i:ℕ):ℚ)-1= -(s+i)-1 := by
      rw [Nat.cast_sub (by omega : i≤N)]; dsimp [t]; ring
    have hb : t+((N+1-i:ℕ):ℚ)-1= -(s+i)-1+1 := by
      rw [Nat.cast_sub (by omega : i≤N+1),Nat.cast_succ]; dsimp [t]; ring
    rw [hidx,ha,hb]
    convert h using 2 <;> push_cast <;> ring
  have hs0 := hs 0 (by omega)
  have hsN := hs N (by omega)
  simp only [Nat.cast_zero,add_zero] at hs0
  have hu : U 0=s^2 := by simp [U]; field_simp
  have hv : V N=(s+N)^2 := by dsimp [V,t]; field_simp; ring
  have hf (q : ℚ) : padded N q 1=1 := by simpa [padded] using rows_at_start N q
  have h := finite_flux N hN s U V (padded N s) (padded N t) hF hG hu hv (hf _) (hf _)
  rw [mul_sum]
  calc
    _ = ∑ j ∈ range (N-1), (V (j+1)-U (j+1))*(2*padded N s (j+2)-padded N s (j+1))*
        (2*padded N t (N+1-(j+1))-padded N t (N-(j+1))) := by
      refine sum_congr rfl fun j _ => ?_
      unfold w U V; dsimp only [t]; ring
    _ = _ := by
      rw [h]
      dsimp only [endpoint,U,V,t,Nat.cast_zero,add_zero]
      have he : -(N:ℚ)-s+N = -s := by ring
      rw [he,neg_sq]; field_simp [hs0,hsN]; ring

end A362728.HeightThree.Shift

end

/- heightthree.ShiftBase -/
section

open Finset
namespace A362728.HeightThree.ShiftBase
namespace PrivHeightthreeShiftbase
end PrivHeightthreeShiftbase
open PrivHeightthreeShiftbase
open HeightTwo.Terminating Shift

private lemma PrivHeightthreeShiftbase.one_row (N : ℕ) (hN : 1≤N) : rows N 0 1=3 := by
  unfold rows
  have h := sum_range_add (Deform.term (1:ℚ) (0^2) (normalizer 0)) 2 (N-1)
  rw [show 2+(N-1)=N+1 by omega] at h
  rw [h]
  have hn (k : ℕ) : Deform.down (1:ℚ) (0^2) (2+k)=0 := by
    apply prod_eq_zero (mem_range.mpr (by omega : 1<2+k))
    norm_num
  rw [sum_eq_zero (f:=fun k => Deform.term (1:ℚ) (0^2) (normalizer 0) (2+k)) (fun k _ => by
    simp only [Deform.term,hn k,mul_zero,zero_mul])]
  norm_num [Deform.term,Deform.down,Deform.up,normalizer,sum_range_succ]

theorem positive_row (N i : ℕ) (_hN : 3≤N) (hi : i≤N) : rows N 0 i=B ℚ i := by
  induction i using Nat.twoStepInduction with
  | zero => rw [Nat.cast_zero,rows_at_start]; norm_num [B,aperyZetaTwo]
  | one => rw [Nat.cast_one,one_row N (by omega)]; norm_num [B,aperyZetaTwo,sum_range_succ]
  | more k a b =>
    have kn : (0:ℚ)+(k+1:ℕ)≠0 := by positivity
    have kn' : (0:ℚ)+(k+1:ℕ)+1≠0 := by positivity
    have eqn := row_rec N (k+1) (by omega) 0 kn kn'
    have br := apery_rec (R:=ℚ) (k+1)
    simp only [recRow,Nat.cast_succ,zero_add,zero_pow (by decide : 4≠0),zero_div,
      mul_zero,add_zero,sub_zero,add_sub_cancel_right,Nat.add_sub_cancel] at eqn br
    have hk := a (by omega)
    have hk' := b (by omega)
    push_cast at hk' ⊢
    rw [hk,hk'] at eqn
    apply mul_left_cancel₀ (by positivity : ((k:ℚ)+1+1)^2≠0)
    rw [show (k:ℚ)+2=k+1+1 by ring]
    linear_combination eqn-br

private lemma PrivHeightthreeShiftbase.mirror_row (N i : ℕ) (hi : i<N) :
    mirror N (normalizer (-(N:ℚ))) i = (-1:ℚ)^i*rows N (-(N:ℚ)) (-(i:ℚ)-1) := by
  have hz : Deform.up (-(i:ℚ)-1) N=0 := prod_eq_zero (mem_range.mpr hi) (by ring)
  simp only [mirror,row,rows,neg_sq,sum_range_succ,Deform.term,hz,mul_zero,add_zero]

/-- The unshifted finite row, with the exact rational boundary numerator. -/
theorem zero_flux (N : ℕ) (hN : 3≤N) (ho : Odd N) :
    (N:ℚ)^2*(∑ j ∈ range (N-1), Shift.w N 0 (j+1)) =
      B ℚ N+2*B ℚ (N-1)-5 := by
  let u := normalizer (-(N:ℚ))
  let d (i : ℕ) := ((i:ℚ)^2)⁻¹
  have hu (k : ℕ) (_ : k<N-1) : u (k+1)*((k:ℚ)+1)*(((k:ℚ)+1)^2+(N:ℚ)^2)=u k := by
    have hpos : 0<(((k:ℚ)+1)^2+(N:ℚ)^2) := by positivity
    dsimp only [u,normalizer]; rw [prod_range_succ]; simp only [neg_sq]; field_simp
  have e := finite_identity (R:=ℚ) N hN ho u d (by simp [u,normalizer]) hu
    (fun i hi _ => by dsimp [d]; exact mul_inv_cancel₀ (by positivity))
  have terms (j : ℕ) (hj : j<N-1) : weighted (mirror N u) d (j+1)=Shift.w N 0 (j+1) := by
    have p0 := positive_row N j hN (by omega)
    have p1 := positive_row N (j+1) hN (by omega)
    have m0 := mirror_row N j (by omega)
    have m1 := mirror_row N (j+1) (by omega)
    have idx : (-(N:ℚ)+((N+1-(j+1):ℕ):ℚ)-1)= -(j:ℚ)-1 := by
      rw [Nat.cast_sub (by omega : j+1≤N+1)]; push_cast; ring
    have idx' : (-(N:ℚ)+((N-(j+1):ℕ):ℚ)-1)= -((j+1:ℕ):ℚ)-1 := by
      rw [Nat.cast_sub (by omega : j+1≤N)]; push_cast; ring
    have sg : (-1:ℚ)^j*(-1)^j=1 := by rw [←mul_pow]; norm_num
    unfold weighted Shift.w Shift.padded
    simp only [zero_add,sub_zero,Nat.add_sub_cancel,u,m0,m1,idx,idx',Nat.cast_succ,
      add_sub_cancel_right,pow_succ (-1:ℚ),d]
    push_cast at p1
    rw [p0,p1]
    simp only [Nat.cast_succ] at m1
    rw [div_eq_mul_inv]
    linear_combination ((2*B ℚ (j+1)-B ℚ j)*
      (2*rows N (-(N:ℚ)) (-(j:ℚ)-1)-rows N (-(N:ℚ)) (-((j:ℚ)+1)-1))*
      (((j:ℚ)+1)^2)⁻¹)*sg
  rw [sum_congr rfl (fun j hj => terms j (mem_range.mp hj))] at e
  apply mul_left_cancel₀ (by positivity : (N:ℚ)^2≠0)
  linear_combination e

theorem zero_flux_padded (N : ℕ) (hN : 3≤N) (ho : Odd N) :
    (N:ℚ)^2*(∑ j ∈ range (N-1), Shift.w N 0 (j+1)) =
      Shift.padded N 0 (N+1)+2*Shift.padded N 0 N-5 := by
  have h := positive_row N (N-1) hN (by omega)
  rw [Nat.cast_sub (by omega : 1≤N),Nat.cast_one] at h
  simpa only [Shift.padded,zero_add,Nat.cast_succ,add_sub_cancel_right,positive_row N N hN le_rfl,h]
    using zero_flux N hN ho

end A362728.HeightThree.ShiftBase

end

/- heightthree.apery.Boundary -/
section

open Finset
namespace A362728.HeightThree.Shift
namespace PrivAperyBoundary
end PrivAperyBoundary
open PrivAperyBoundary

def lrat (y s k : ℚ) := (((1-y/k)^2-(s/k)^2)*(1+y/k))/(1+(s/k)^2)
def frat (y s k : ℚ) := ((y^2-s^2)*(1+y/k))/(k^2+s^2)
def grat (y s k : ℚ) := (y/k)*((1-y/k)^2-(s/k)^2)/(1+(s/k)^2)

def lprefix (y s : ℚ) (k : ℕ) := ∏ j ∈ range k, lrat y s (j+1)

private theorem PrivAperyBoundary.step_term (x s : ℚ) (k : ℕ) :
    Deform.term x (s^2) (normalizer s) (k+1) = Deform.term x (s^2) (normalizer s) k *
      ((((x-k)^2-s^2)*(x+k+1))/(((k:ℚ)+1)*(((k:ℚ)+1)^2+s^2))) := by
  simp only [Deform.term,Deform.down,Deform.up,normalizer,prod_range_succ]
  ring

private theorem PrivAperyBoundary.upper_step (y s k : ℚ) (hk : 0<k) :
    frat y s k * ((((y-k)^2-s^2)*(y+k+1))/((k+1)*((k+1)^2+s^2))) =
      lrat y s k * frat y s (k+1) := by
  unfold frat lrat
  have ha : 0<k^2+s^2 := by positivity
  have hb : 0<(k+1)^2+s^2 := by positivity
  have hc : 0<1+(s/k)^2 := by positivity
  field_simp; ring

private theorem PrivAperyBoundary.lower_step (y s k : ℚ) (hk : 0<k) :
    grat y s k * ((((y-1-k)^2-s^2)*(y-1+k+1))/((k+1)*((k+1)^2+s^2))) =
      lrat y s k * grat y s (k+1) := by
  unfold grat lrat
  have ha : 0<1+(s/k)^2 := by positivity
  have hb : 0<1+(s/(k+1))^2 := by positivity
  have hc : 0<(k+1)^2+s^2 := by positivity
  field_simp; ring

theorem endpoint_terms (y s : ℚ) (k : ℕ) :
    Deform.term y (s^2) (normalizer s) (k+1)=lprefix y s k*frat y s (k+1) ∧
    Deform.term (y-1) (s^2) (normalizer s) (k+1)=lprefix y s k*grat y s (k+1) := by
  induction k with
  | zero =>
    constructor <;> simp [Deform.term,normalizer,Deform.up,Deform.down,lprefix,frat,grat] <;> ring
  | succ k ih =>
    rw [step_term y s (k+1),step_term (y-1) s (k+1),ih.1,ih.2,Nat.cast_succ]
    have h : lprefix y s (k+1)=lprefix y s k*lrat y s (k+1) := prod_range_succ _ _
    rw [h]
    constructor
    · rw [mul_assoc,upper_step _ _ _ (by positivity),mul_assoc]
    · rw [mul_assoc,lower_step _ _ _ (by positivity),mul_assoc]

def profile (r t y s : ℚ) (N : ℕ) :=
  r+t+r*frat y s N + ∑ j ∈ range (N-1), lprefix y s j *
    (r*frat y s (j+1)+t*grat y s (j+1)+r*frat y s N*(lrat y s (j+1)-1))

theorem profile_rows (r t s : ℚ) (N : ℕ) (hN : 0<N) :
    r*padded N s (N+1)+t*padded N s N=profile r t (s+N) s N := by
  let y := s+(N:ℚ)
  have n0 : (N:ℚ)≠0 := by exact_mod_cast (Nat.ne_of_gt hN)
  have g0 : grat y s N=0 := by
    unfold grat; dsimp [y]; field_simp; ring
  have hsum (x : ℚ) (q : ℚ → ℚ)
      (hq : ∀ k, Deform.term x (s^2) (normalizer s) (k+1)=lprefix y s k*q (k+1)) :
      rows N s x = 1 + (∑ j ∈ range (N-1), lprefix y s j*q (j+1)) + lprefix y s (N-1)*q N := by
    unfold rows
    rw [sum_range_succ']
    simp_rw [hq]
    rw [show N=(N-1)+1 by omega,sum_range_succ]
    simp [Deform.term,normalizer,Deform.down,Deform.up,show N-1+1=N by omega,
      show ((N-1:ℕ):ℚ)+1=N by rw [Nat.cast_sub (by omega : 1≤N)]; push_cast; ring]
    ring
  have ha := hsum y (frat y s) (fun k => (endpoint_terms y s k).1)
  have hb := hsum (y-1) (grat y s) (fun k => (endpoint_terms y s k).2)
  rw [g0] at hb
  have ht : (∑ j ∈ range (N-1), lprefix y s j*(lrat y s (j+1)-1)) = lprefix y s (N-1)-1 := by
    calc
      _ = ∑ j ∈ range (N-1), (lprefix y s (j+1)-lprefix y s j) := by
        refine sum_congr rfl (fun j _ => ?_)
        rw [show lprefix y s (j+1)=lprefix y s j*lrat y s (j+1) from prod_range_succ _ _]; ring
      _ = _ := by rw [sum_range_sub]; simp [lprefix]
  have ht' : padded N s (N+1)=rows N s y := by simp [padded,y,←add_assoc]
  rw [ht',ha,show padded N s N=rows N s (y-1) by rfl,hb]
  change _=profile r t y s N
  unfold profile
  simp_rw [mul_add,show ∀ j : ℕ, lprefix y s j*(r*frat y s (j+1))=r*(lprefix y s j*frat y s (j+1)) by intros; ring,
    show ∀ j : ℕ, lprefix y s j*(t*grat y s (j+1))=t*(lprefix y s j*grat y s (j+1)) by intros; ring,
    show ∀ j : ℕ, lprefix y s j*(r*frat y s N*(lrat y s (j+1)-1)) =
      r*frat y s N*(lprefix y s j*(lrat y s (j+1)-1)) by intros; ring]
  rw [sum_add_distrib,sum_add_distrib,←mul_sum,←mul_sum,←mul_sum,ht]; ring

end A362728.HeightThree.Shift

end

/- heightthree.apery.Expansion -/
section

open Finset
namespace A362728.HeightThree.Expansion

variable {R : Type*} [CommRing R]

def word (u : ℕ → R) : List ℕ → ℕ → R
  | [], _ => 1
  | d::w,n => ∑ k ∈ range n, (u k)^d*word u w k

theorem word_step (u : ℕ → R) (d : ℕ) (w : List ℕ) (n : ℕ) :
    word u (d::w) (n+1) = word u (d::w) n + (u n)^d*word u w n :=
  sum_range_succ _ _

def coeff4 (a b c d : R) : ℕ → R
  | 1 => a
  | 2 => b
  | 3 => c
  | 4 => d
  | _ => 0

end A362728.HeightThree.Expansion

end

/- heightthree.apery.Profile -/
section

open Finset A362728.HeightThree.Expansion
namespace A362728.HeightThree.Shift
namespace PrivAperyProfile
end PrivAperyProfile
open PrivAperyProfile

inductive Sample where | plus | minus | base

def Sample.a : Sample → ℤ | .plus => 1 | .minus => -2 | .base => 0
def Sample.r : Sample → ℚ | .plus => 5 | .minus => 65 | .base => 1
def Sample.t : Sample → ℚ | .plus => 15/2 | .minus => -30 | .base => 2
def Sample.c : Sample → ℤ | .plus => 35 | .minus => 35 | .base => 5

def Sample.l {R : Type*} [CommRing R] : Sample → ℕ → R
  | .plus => coeff4 (-2) (-6) 8 6
  | .minus => coeff4 1 (-9) (-1) 36
  | .base => coeff4 (-1) (-1) 1 0

def Sample.k {R : Type*} [CommRing R] : Sample → ℕ → R
  | .plus => coeff4 (-30) (-180) 240 180
  | .minus => coeff4 30 (-135) (-15) 540
  | .base => coeff4 0 (-5) 5 0

def ratJet (a : ℤ) (d : ℕ → ℚ) (x : ℚ) :=
  (d 1*x+d 2*x^2+(d 3+(a:ℚ)^2*d 1)*x^3+(d 4+(a:ℚ)^2*d 2)*x^4)/(1+(a:ℚ)^2*x^2)

def qProfile (q : Sample) (N : ℕ) := (q.c:ℚ) + ∑ j ∈ range (N-1),
  (∏ i ∈ range j, (1+ratJet q.a q.l ((N:ℚ)/(i+1))))*ratJet q.a q.k ((N:ℚ)/(j+1))

private theorem PrivAperyProfile.lfactor (a b n x : ℚ) : lrat (b*n) (a*n) x =
    (((1-b*(n/x))^2-(a*(n/x))^2)*(1+b*(n/x)))/(1+(a*(n/x))^2) := by
  unfold lrat; ring

private theorem PrivAperyProfile.ffactor (a b n x : ℚ) (hx : x≠0) : frat (b*n) (a*n) x =
    (b^2-a^2)*(n/x)^2*(1+b*(n/x))/(1+(a*(n/x))^2) := by
  unfold frat
  have hu : 0<x^2+(a*n)^2 := by have h : 0<x^2 := sq_pos_of_ne_zero hx; positivity
  have hv : 0<1+(a*(n/x))^2 := by positivity
  field_simp

private theorem PrivAperyProfile.gfactor (a b n x : ℚ) : grat (b*n) (a*n) x =
    (b*(n/x))*((1-b*(n/x))^2-(a*(n/x))^2)/(1+(a*(n/x))^2) := by
  unfold grat; ring

theorem profile_rep (q : Sample) (N : ℕ) (hN : 0<N) :
    q.r*padded N ((q.a:ℚ)*N) (N+1)+q.t*padded N ((q.a:ℚ)*N) N=qProfile q N := by
  let a : ℚ := q.a
  let b := a+1
  let j0 := (b^2-a^2)*(1+b)/(1+a^2)
  have n0 : (N:ℚ)≠0 := by exact_mod_cast Nat.ne_of_gt hN
  have endJ : frat (b*N) (a*N) N=j0 := by rw [ffactor _ _ _ _ n0,div_self n0]; simp [j0]
  have fL (x : ℚ) : lrat (b*N) (a*N) x = 1+ratJet q.a q.l ((N:ℚ)/x) := by
    rw [lfactor]
    generalize (N:ℚ)/x=v
    cases q <;> norm_num [a,b,ratJet,Sample.a,Sample.l,coeff4] <;> field_simp <;> ring
  have fK (x : ℚ) (hx : x≠0) : q.r*frat (b*N) (a*N) x+q.t*grat (b*N) (a*N) x +
      q.r*j0*(lrat (b*N) (a*N) x-1)=ratJet q.a q.k ((N:ℚ)/x) := by
    rw [lfactor,ffactor _ _ _ _ hx,gfactor]
    generalize (N:ℚ)/x=v
    cases q <;> norm_num [a,b,j0,ratJet,Sample.a,Sample.r,Sample.t,Sample.k,coeff4] <;> field_simp <;> ring
  have hc : q.r+q.t+q.r*j0=(q.c:ℚ) := by
    cases q <;> norm_num [a,b,j0,Sample.a,Sample.c,Sample.r,Sample.t]
  rw [profile_rows _ _ _ _ hN]
  change profile q.r q.t (a*N+N) (a*N) N=qProfile q N
  rw [show a*(N:ℚ)+N=b*N by dsimp [b]; ring]
  unfold profile qProfile
  rw [endJ,hc]
  congr 1
  refine sum_congr rfl fun j _ => ?_
  rw [fK _ (by positivity)]
  simp only [lprefix,fL]

end A362728.HeightThree.Shift

end

/- heightthree.apery.Matching -/
section

open Finset A362728.HeightThree.Expansion A362728.HeightThree.Digits
namespace A362728.HeightThree.Shift

theorem one_flux (N : ℕ) (hN : 0<N) :
    15*(N:ℚ)^2*(∑ j ∈ range (N-1), w N N (j+1)) = qProfile .plus N-qProfile .minus N := by
  have hn : (N:ℚ)≠0 := by exact_mod_cast Nat.ne_of_gt hN
  have fact := rational_flux N hN (N:ℚ) (fun k _ => by positivity)
  have plus := profile_rep .plus N hN
  have minus := profile_rep .minus N hN
  norm_num [Sample.r,Sample.t,Sample.a] at plus minus
  rw [←plus,←minus]
  have ep : endpoint N N = (N:ℚ)^2*(5*padded N N (N+1)+15/2*padded N N N) := by
    unfold endpoint; field_simp [show (N:ℚ)+N≠0 by positivity]; ring
  have hm : -(N:ℚ)-N = -2*N := by ring
  have em : endpoint N (-(N:ℚ)-N) = (N:ℚ)^2*(65*padded N (-2*N) (N+1)-30*padded N (-2*N) N) := by
    unfold endpoint; rw [hm,show -2*(N:ℚ)+N= -N by ring,neg_sq]; field_simp; ring
  rw [ep,em] at fact
  simp only [neg_mul] at fact
  apply mul_left_cancel₀ (pow_ne_zero 2 hn)
  linear_combination fact

end A362728.HeightThree.Shift

end

/- heightthree.digits.TransferSeven -/
section

open Finset A362728.HeightTwo.HarmonicLift
namespace A362728.HeightThree.Digits

theorem row_unit {p : ℕ} [Fact p.Prime] {e i : ℕ} (he : 0 < e) (s : ℕ) (hi : i<p-1) :
    IsUnit ((p:ZMod (p^e))*(s:ZMod (p^e))+((i:ZMod (p^e))+1)) := by
  rw [←Nat.cast_succ,←Nat.cast_mul,←Nat.cast_add,ZMod.isUnit_natCast_iff_not_dvd_pow
    (Fact.out : p.Prime) he,Nat.dvd_add_right (Nat.dvd_mul_right _ _)]
  exact Nat.not_dvd_of_pos_of_lt (Nat.succ_pos i) (by omega)

def rowInv (p e s i : ℕ) : ZMod (p^e) := ((p:ZMod (p^e))*s+((i:ZMod (p^e))+1))⁻¹

end A362728.HeightThree.Digits

end

/- heightfour.kernel.Residual -/
section

open PowerSeries A362728Taylor A362728.PrimeIndex OMA.S_oeis_a362728
open A362728.HeightTwo A362728.HeightThree
namespace A362728.HeightFour

noncomputable def kernelFour (p : ℕ) (F : PowerSeries ℚ) : PowerSeries ℚ :=
  C ((p:ℚ)^6)⁻¹ * sectionZero p (F * sectionZero p (sectionZero p (sectionZero p F))) +
  C (p:ℚ)⁻¹ * sectionZero p (kernelThree p F)

end A362728.HeightFour

end

/- heightfour.kernel.Digit -/
section

open Finset PowerSeries A362728.PrimeIndex
open A362728.HeightThree A362728.HeightTwo A362728.HeightTwo.Blocks
namespace A362728.HeightFour
namespace PrivKernelDigit
end PrivKernelDigit
open PrivKernelDigit

private theorem PrivKernelDigit.coeff_conv_four (A B : PowerSeries ℚ) (k : ℕ) (b0 : coeff 0 B=0) :
    coeff k (A*B)=conv k (fun j => coeff j A) (fun j => coeff j B) := by
  rw [coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,sum_range_succ]
  simp only [Nat.sub_self,b0,mul_zero,add_zero,conv]

private theorem PrivKernelDigit.map_conv_four {R S : Type*} [CommRing R] [CommRing S] (h : R →+* S)
    (k : ℕ) (a b : ℕ → R) : h (conv k a b)=conv k (fun i => h (a i)) (fun i => h (b i)) := by
  simp only [conv,map_sum,map_mul]

private theorem PrivKernelDigit.conv_div_four (s : ℕ) (p : ℕ) (k : ℕ) (f g : ℕ → ℚ) :
    conv k f (fun j => g j/(p:ℚ)^s) = ((p:ℚ)^s)⁻¹*conv k f g := by
  rw [conv,conv,mul_sum]
  apply sum_congr rfl
  intro j _
  rw [div_eq_mul_inv]; ring

theorem scaled_kernel_four (p m : ℕ) (hp : 0 < p) (F : PowerSeries ℚ) (f0 : coeff 0 F=0) :
    2*(p:ℚ)^3*coeff m (kernelFour p F) =
      2*p^3*conv (p*m) (fun i => coeff i F) (fun j => coeff (p*(p*(p*j))) F/(p:ℚ)^6) +
      2*p^2*conv (p*(p*m)) (fun i => coeff i F) (fun j => coeff (p*(p*j)) F/(p:ℚ)^4) +
      2*p*conv (p*(p*(p*m))) (fun i => coeff i F) (fun j => coeff (p*j) F/(p:ℚ)^2) +
      conv (p*(p*(p*(p*m)))) (fun i => coeff i F) (fun j => coeff j F) := by
  have hpq : (p:ℚ) ≠ 0 := by exact_mod_cast hp.ne'
  let I := sectionZero p (sectionZero p (sectionZero p F))
  have f3 : coeff 0 I=0 := by dsimp only [I]; simp only [coeff_sectionZero,mul_zero,f0]
  have h := scaled_kernel_three p (p*m) hp F f0
  rw [kernelFour,map_add,coeff_C_mul,coeff_C_mul,coeff_sectionZero,coeff_sectionZero]
  change 2*(p:ℚ)^3*(((p:ℚ)^6)⁻¹*coeff (p*m) (F*I)+(p:ℚ)⁻¹*coeff (p*m) (kernelThree p F))=_
  rw [coeff_conv_four _ _ _ f3,conv_div_four 6 p]
  dsimp only [I]
  simp only [coeff_sectionZero]
  linear_combination (norm := (field_simp; ring)) h

noncomputable def liftI {p : ℕ} [pp : Fact p.Prime] (hp7 : 7≤p) (j : ℕ) : ℤ_[p] :=
  ⟨((coeff (p*(p*(p*j))) (defect p pp.out)/(p:ℚ)^6 : ℚ) : ℚ_[p]), by
    rw [Padic.eq_padicNorm]
    have hq : padicNorm p (coeff (p*(p*(p*j))) (defect p pp.out)/(p:ℚ)^6) ≤ 1 := by
      have h := triple_bound hp7 j
      rw [coeff_sectionZero,coeff_sectionZero,coeff_sectionZero] at h
      rw [padicNorm.div,IsAbsoluteValue.abv_pow (padicNorm p),padicNorm.padicNorm_p_of_prime]
      apply (div_le_one (by positivity)).mpr
      simpa only [Nat.cast_ofNat,zpow_neg,zpow_ofNat,inv_pow] using h
    exact_mod_cast hq⟩

noncomputable def digitF4 {p : ℕ} [Fact p.Prime] (hp7 : 7≤p) (j : ℕ) : ZMod (p^4) :=
  PadicInt.toZModPow 4 (liftF hp7 j)

noncomputable def digitG4 {p : ℕ} [Fact p.Prime] (hp7 : 7≤p) (j : ℕ) : ZMod (p^4) :=
  PadicInt.toZModPow 4 (liftG hp7 j)

noncomputable def digitJ4 {p : ℕ} [Fact p.Prime] (hp7 : 7≤p) (j : ℕ) : ZMod (p^4) :=
  PadicInt.toZModPow 4 (liftJ hp7 j)

noncomputable def digitI4 {p : ℕ} [Fact p.Prime] (hp7 : 7≤p) (j : ℕ) : ZMod (p^4) :=
  PadicInt.toZModPow 4 (liftI hp7 j)

/-- The remaining height-four digit is detected by four finite sums in ℤ/p⁴ℤ. -/
theorem coeff_kernel_four_mod_iff {p : ℕ} [pp : Fact p.Prime] (hp7 : 7≤p) (m : ℕ) :
    padicNorm p (coeff m (kernelFour p (defect p pp.out))) ≤ (p:ℚ)⁻¹ ↔
      2*(p:ZMod (p^4))^3*conv (p*m) (digitF4 hp7) (digitI4 hp7)+
      2*(p:ZMod (p^4))^2*conv (p*(p*m)) (digitF4 hp7) (digitJ4 hp7)+
      2*(p:ZMod (p^4))*conv (p*(p*(p*m))) (digitF4 hp7) (digitG4 hp7)+
      conv (p*(p*(p*(p*m)))) (digitF4 hp7) (digitF4 hp7)=0 := by
  let F := defect p pp.out
  let W : ℤ_[p] := 2*p^3*conv (p*m) (liftF hp7) (liftI hp7)+
    2*p^2*conv (p*(p*m)) (liftF hp7) (liftJ hp7)+
    2*p*conv (p*(p*(p*m))) (liftF hp7) (liftG hp7)+conv (p*(p*(p*(p*m)))) (liftF hp7) (liftF hp7)
  have hw : PadicInt.toZModPow 4 W = 2*(p:ZMod (p^4))^3*conv (p*m) (digitF4 hp7) (digitI4 hp7)+
      2*(p:ZMod (p^4))^2*conv (p*(p*m)) (digitF4 hp7) (digitJ4 hp7)+
      2*(p:ZMod (p^4))*conv (p*(p*(p*m))) (digitF4 hp7) (digitG4 hp7)+
      conv (p*(p*(p*(p*m)))) (digitF4 hp7) (digitF4 hp7) := by
    simp only [W,map_add,map_mul,map_ofNat,map_natCast,map_pow,map_conv_four]; rfl
  have hq := scaled_kernel_four p m pp.out.pos F (by rw [coeff_zero_eq_constantCoeff_apply,defect_zero])
  have hcast : (W:ℚ_[p])=((2*(p:ℚ)^3*coeff m (kernelFour p F):ℚ):ℚ_[p]) := by
    rw [hq]
    change (PadicInt.Coe.ringHom (p:=p)) W = (Rat.castHom ℚ_[p]) _
    simp only [W,map_add,map_mul,map_ofNat,map_natCast,map_pow,map_conv_four]; rfl
  rw [←hw,←RingHom.mem_ker,PadicInt.ker_toZModPow,←PadicInt.norm_le_pow_iff_mem_span_pow,
    PadicInt.norm_def,hcast,Padic.eq_padicNorm]
  have h2 : padicNorm p (2:ℚ)=1 := (padicNorm.nat_eq_one_iff 2).mpr
    (Nat.not_dvd_of_pos_of_lt (by decide) (by omega))
  have hpq : (0:ℚ) < p := by exact_mod_cast pp.out.pos
  change _ ↔ (↑(padicNorm p (2*(p:ℚ)^3*coeff m (kernelFour p F))):ℝ) ≤ _
  have ex : (p:ℝ)^(-(4:ℕ):ℤ)=((((p:ℚ)⁻¹)^3*(p:ℚ)⁻¹:ℚ):ℝ) := by
    rw [zpow_neg,zpow_natCast,Rat.cast_mul,Rat.cast_pow,Rat.cast_inv,Rat.cast_natCast,←pow_succ,inv_pow]
  rw [ex,Rat.cast_le,padicNorm.mul,padicNorm.mul,h2,IsAbsoluteValue.abv_pow (padicNorm p),
    padicNorm.padicNorm_p_of_prime,one_mul]
  exact (mul_le_mul_iff_of_pos_left (by positivity)).symm

end A362728.HeightFour

end

/- heightfour.kernel.Lift -/
section

open PowerSeries OMA.S_oeis_a362728 A362728.PrimeIndex
open A362728.HeightTwo A362728.HeightTwo.Bridge

namespace A362728.HeightFour.Lift
namespace PrivKernelLift
end PrivKernelLift
open PrivKernelLift
private abbrev PrivKernelLift.R (p : ℕ) := ZMod (p^4)

private lemma PrivKernelLift.defect_at {p : ℕ} [pp : Fact p.Prime] (a : ℕ) (ha : 0<a) :
    ((p*a:ℕ):ℚ)*coeff (p*a) (defect p pp.out)=(rawC (p*a):ℚ)-rawC a := by
  have hpa : 0<p*a := Nat.mul_pos pp.out.pos ha
  rw [defect,coeff_mk,map_sub,coeff_expand_mul,source,coeff_mk,coeff_mk,
    if_neg hpa.ne',if_neg ha.ne']
  unfold rawC
  exact mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hpa.ne')

theorem f_weight {p : ℕ} [pp : Fact p.Prime] (hp : 7≤p) (i : ℕ) :
    (i:R p)*digitF4 hp i=(rawC i:R p)-(if p∣i then (rawC (i/p):R p) else 0) := by
  cases i with
  | zero => simp
  | succ i =>
    by_cases hd : p∣i+1
    · obtain ⟨a,ha⟩ := hd
      have hou : 0<a := by by_contra! e; simp [Nat.eq_zero_of_le_zero e] at ha
      have h := defect_at a hou (p:=p)
      have hpz : ((p*a:ℕ):ℤ_[p])*liftF hp (p*a)=(rawC (p*a):ℤ_[p])-rawC a := by
        apply PadicInt.ext
        rw [PadicInt.coe_mul,PadicInt.coe_sub,PadicInt.coe_natCast,PadicInt.coe_natCast,PadicInt.coe_natCast]
        change ((p*a:ℕ):ℚ_[p])*((coeff (p*a) (defect p pp.out):ℚ):ℚ_[p])=_
        simpa only [Rat.cast_natCast,Rat.cast_sub,Rat.cast_mul] using congrArg (fun x : ℚ => (x:ℚ_[p])) h
      rw [ha,if_pos (dvd_mul_right p a),Nat.mul_div_cancel_left _ pp.out.pos]
      simpa only [digitF4,map_mul,map_sub,map_natCast] using congrArg (PadicInt.toZModPow 4) hpz
    · rw [if_neg hd,sub_zero]
      have h := Bridge.coeffF_unit hd
      have hpz : liftF hp (i+1)*((i+1:ℕ):ℤ_[p])=rawC (i+1) := by
        apply PadicInt.ext
        rw [PadicInt.coe_mul,PadicInt.coe_natCast,PadicInt.coe_natCast]
        change ((coeff (i+1) (defect p pp.out):ℚ):ℚ_[p])*((i+1:ℕ):ℚ_[p])=_
        simpa only [Rat.cast_natCast,Rat.cast_mul] using congrArg (fun x : ℚ => (x:ℚ_[p])) h
      have v := congrArg (PadicInt.toZModPow 4) hpz
      simpa only [digitF4,map_mul,map_natCast,mul_comm] using v

private theorem PrivKernelLift.scale {p : ℕ} [pp : Fact p.Prime] (a : ℚ) (s : ℕ)
    (x y : ℤ_[p]) (hx : (x:ℚ_[p])=((a/(p:ℚ)^s:ℚ):ℚ_[p]))
    (hy : (y:ℚ_[p])=((a/(p:ℚ)^(s+2):ℚ):ℚ_[p])) :
    PadicInt.toZModPow 4 x=(p:R p)^2*PadicInt.toZModPow 4 y := by
  have q : a/(p:ℚ)^s=(p:ℚ)^2*(a/(p:ℚ)^(s+2)) := by
    have hpq : (p:ℚ)≠0 := Nat.cast_ne_zero.mpr pp.out.ne_zero
    rw [pow_add]
    field_simp
  have h : x=(p:ℤ_[p])^2*y := by
    apply PadicInt.ext
    rw [PadicInt.coe_mul,PadicInt.coe_pow,PadicInt.coe_natCast,hx,hy]
    simpa only [Rat.cast_mul,Rat.cast_pow,Rat.cast_natCast,Rat.cast_div] using congrArg (fun z : ℚ => (z:ℚ_[p])) q
  simpa only [map_mul,map_natCast,map_pow] using congrArg (PadicInt.toZModPow 4) h

theorem f_multiple {p : ℕ} [pp : Fact p.Prime] (hp : 7≤p) (a : ℕ) :
    digitF4 hp (p*a)=(p:R p)^2*digitG4 hp a := by
  exact scale (coeff (p*a) (defect p pp.out)) 0 (liftF hp (p*a)) (liftG hp a)
    (by simp only [pow_zero,div_one]; rfl) rfl

theorem g_multiple {p : ℕ} [pp : Fact p.Prime] (hp : 7≤p) (a : ℕ) :
    digitG4 hp (p*a)=(p:R p)^2*digitJ4 hp a :=
  scale (coeff (p*(p*a)) (defect p pp.out)) 2 (liftG hp (p*a)) (HeightThree.liftJ hp a) rfl rfl

private lemma PrivKernelLift.normalize_unit {p : ℕ} [pp : Fact p.Prime] (j a s e : ℕ) (unit : ¬p∣j)
    (he : s+e=4) (x : ℤ_[p]) (D K : ℤ)
    (hx : (p:ℤ_[p])^a*j*x=D)
    (hd : (p:ℤ)^(a+s) ∣ D+(p:ℤ)^a*j*K) :
    (p:R p)^e * (PadicInt.toZModPow 4 x) = -(p:R p)^e*(K:R p) := by
  obtain ⟨w,hw⟩ := hd
  have hw' := congrArg (fun i : ℤ => (i:ℤ_[p])) hw
  push_cast at hw'
  rw [pow_add] at hw'
  have h : (j:ℤ_[p])*(x+K)=(p:ℤ_[p])^s*w := by
    apply mul_left_cancel₀ (pow_ne_zero a (Nat.cast_ne_zero.mpr pp.out.ne_zero : (p:ℤ_[p])≠0))
    linear_combination hx+hw'
  have v := congrArg (PadicInt.toZModPow 4) h
  simp only [map_mul,map_natCast,map_add,map_intCast,map_pow] at v
  have u := (ZMod.isUnit_natCast_iff_not_dvd_pow pp.out (by decide : 0<4)).mpr unit
  apply u.mul_left_cancel
  have hn : (p:R p)^s*(p:R p)^e=0 := by rw [←pow_add,he,←Nat.cast_pow,ZMod.natCast_self]
  linear_combination (p:R p)^e*v + (w:R p)*hn

private theorem PrivKernelLift.normalized_equation {p : ℕ} [pp : Fact p.Prime] {j a v : ℕ} (hj : 0<j)
    (hpa : p^v*j=p*a) (qa : a=p^(v-1)*j) (_hv : 0<v) (X : ℤ_[p])
    (hX : (X:ℚ_[p])=((coeff (p*a) (defect p pp.out)/(p:ℚ)^(2*v):ℚ):ℚ_[p])) :
    (p:ℤ_[p])^(3*v)*j*X = ((rawC (p*a):ℤ)-(rawC a:ℤ):ℤ) := by
  have ha : 0<a := by rw [qa]; exact Nat.mul_pos (pow_pos pp.out.pos _) hj
  have hb := defect_at (p:=p) a ha
  have hj' := congrArg (fun k : ℕ => (k:ℚ)) hpa
  push_cast at hj' hb
  have hp0 : (p:ℚ)≠0 := Nat.cast_ne_zero.mpr pp.out.ne_zero
  have hq : (p:ℚ)^(3*v)*j*(coeff (p*a) (defect p pp.out)/(p:ℚ)^(2*v)) =
      (rawC (p*a):ℚ)-rawC a := by
    have hc : (p:ℚ)^(2*v)*(coeff (p*a) (defect p pp.out)/(p:ℚ)^(2*v))=
        coeff (p*a) (defect p pp.out) := mul_div_cancel₀ _ (pow_ne_zero _ hp0)
    rw [show 3*v=v+2*v by omega,pow_add,mul_right_comm ((p:ℚ)^v) _ (j:ℚ),hj',mul_assoc,hc,hb]
  apply PadicInt.ext
  rw [PadicInt.coe_mul,PadicInt.coe_mul,PadicInt.coe_pow,PadicInt.coe_natCast,PadicInt.coe_natCast,hX]
  push_cast
  simpa only [Rat.cast_mul,Rat.cast_natCast,Rat.cast_sub,Rat.cast_pow,Rat.cast_div] using
    congrArg (fun x : ℚ => (x:ℚ_[p])) hq

theorem g_unit {p : ℕ} [pp : Fact p.Prime] (hp : 7≤p) (j : ℕ) (hj : ¬p∣j) (D : ℤ)
    (hd : (p:ℤ)^6 ∣ (rawC (p*j):ℤ)-rawC (j)+(p:ℤ)^3*j*D) :
    (p:R p)^1*digitG4 hp j= -(p:R p)^1*(D:R p) := by
  have hpos : 0<j := by by_contra! h; exact hj (by simp [Nat.eq_zero_of_le_zero h])
  have hX := normalized_equation (v:=1) (a:=j) (p:=p) hpos (by ring) (by simp) (by decide) (liftG hp j) rfl
  exact normalize_unit j 3 3 1 hj (by decide) (liftG hp j) _ _ hX hd

theorem j_unit {p : ℕ} [pp : Fact p.Prime] (hp : 7≤p) (j : ℕ) (hj : ¬p∣j) (D : ℤ)
    (hd : (p:ℤ)^8 ∣ (rawC (p*(p*j)):ℤ)-rawC (p*j)+(p:ℤ)^6*j*D) :
    (p:R p)^2*digitJ4 hp j= -(p:R p)^2*(D:R p) := by
  have hpos : 0<j := by by_contra! h; exact hj (by simp [Nat.eq_zero_of_le_zero h])
  have hX := normalized_equation (v:=2) (a:=p*j) (p:=p) hpos (by ring) (by simp) (by decide) (HeightThree.liftJ hp j) rfl
  exact normalize_unit j 6 2 2 hj (by decide) (HeightThree.liftJ hp j) _ _ hX hd

theorem i_unit {p : ℕ} [pp : Fact p.Prime] (hp : 7≤p) (j : ℕ) (hj : ¬p∣j) (D : ℤ)
    (hd : (p:ℤ)^10 ∣ (rawC (p*(p*(p*j))):ℤ)-rawC (p*(p*j))+(p:ℤ)^9*j*D) :
    (p:R p)^3*digitI4 hp j= -(p:R p)^3*(D:R p) := by
  have hpos : 0<j := by by_contra! h; exact hj (by simp [Nat.eq_zero_of_le_zero h])
  have hX := normalized_equation (v:=3) (a:=p*(p*j)) (p:=p) hpos (by ring) (by ring) (by decide) (liftI hp j) rfl
  exact normalize_unit j 9 1 3 hj (by decide) (liftI hp j) _ _ hX hd

end A362728.HeightFour.Lift

end

/- heightfour.Mixed -/
section

open Finset A362728.HeightTwo A362728.HeightTwo.Terminating A362728.HeightTwo.Blocks
open A362728.HeightThree.Pair
namespace A362728.HeightFour
namespace PrivHeightfourMixed
end PrivHeightfourMixed
open PrivHeightfourMixed

private abbrev PrivHeightfourMixed.R (p : ℕ) := Residue4 p

def quarticSum (R : Type*) [CommRing R] (M : ℕ) (f : ℕ → R) : R :=
  ∑ i ∈ range M, f i*((M-i:ℕ):R)^4*(B R (M-i)-4*raw R (M-i))

private theorem PrivHeightfourMixed.mixed_layer {p : ℕ} [pp : Fact p.Prime] (h7 : 7≤p) (m : ℕ)
    (K z e : R p) (d : ℕ → R p) (hM : z*(p:R p)*m=0)
    (hd : ∀ j, ¬p∣j → z*d j= -z*K*(j:R p)^2*B (R p) j +
       e*(j:R p)^4*(B (R p) j-4*raw (R p) j))
    (zero : ∀ i j : ℕ, p∣i → p∣j →
       digitF4 h7 i*(z*d j+z*K*(j:R p)^2*B (R p) j-e*(j:R p)^4*(B (R p) j-4*raw (R p) j))=0) :
    10*z*conv (p*m) (digitF4 h7) d=z*K*U (R p) (p*m)-z*p*K*U (R p) m+
      10*e*quarticSum (R p) (p*m) (digitF4 h7) := by
  let M := p*m
  let f := digitF4 h7
  have hb (j : ℕ) : z*(p:R p)*B (R p) (p*j)=z*(p:R p)*B (R p) j := by
    linear_combination z*apery_scale_four_weighted pp.out h7 j
  have q := depleted_pair p m pp.out.pos z f hM hb (Lift.f_weight h7)
  have row (i : ℕ) (hi : i<M) :
      z*(f i*d (M-i)) = -K*(z*(f i*((M-i:ℕ):R p)^2*B (R p) (M-i)))+
         e*(f i*((M-i:ℕ):R p)^4*(B (R p) (M-i)-4*raw (R p) (M-i))) := by
    by_cases h : p∣M-i
    · have hpi : p∣i := by
        have h' := Nat.dvd_sub (dvd_mul_right p m) h
        rwa [show p*m-(M-i)=i by dsimp [M] at *; omega] at h'
      linear_combination zero i (M-i) hpi h
    · linear_combination f i*hd (M-i) h
  have s := sum_congr rfl fun i hi => row i (mem_range.mp hi)
  simp only [sum_add_distrib,←mul_sum] at s
  change 10*z*(∑ i ∈ range M, f i*d (M-i))=z*K*U (R p) M-z*p*K*U (R p) m+
    10*e*(∑ i ∈ range M,f i*((M-i:ℕ):R p)^4*(B (R p) (M-i)-4*raw (R p) (M-i)))
  linear_combination 10*s-K*q

/-- Gathering the three linear terms leaves one quadratic and one quartic weight. -/
theorem four_mixed {p : ℕ} [pp : Fact p.Prime] (h7 : 7≤p) (m : ℕ) (K b : R p)
    (hg : ∀ j, ¬p∣j → (p:R p)*digitG4 h7 j= -(p:R p)*K*(j:R p)^2*B (R p) j +
      5*(p:R p)^3*b*(j:R p)^4*(B (R p) j-4*raw (R p) j))
    (hj : ∀ j, ¬p∣j → (p:R p)^2*digitJ4 h7 j= -(p:R p)^2*K*(j:R p)^2*B (R p) j)
    (hi : ∀ j, ¬p∣j → (p:R p)^3*digitI4 h7 j= -(p:R p)^3*K*(j:R p)^2*B (R p) j) :
    5*(2*(p:R p)^3*conv (p*m) (digitF4 h7) (digitI4 h7)+
       2*(p:R p)^2*conv (p*(p*m)) (digitF4 h7) (digitJ4 h7)+
       2*(p:R p)*conv (p*(p*(p*m))) (digitF4 h7) (digitG4 h7)) =
       (p:R p)*K*U (R p) (p*(p*(p*m))) -
       5*(p:R p)^3*b*(3*Digits.weightedU (R p) (p*(p*(p*m)))+U (R p) (p*(p*(p*m)))) := by
  let z : R p := p
  have nil : z^4=0 := by dsimp [z]; rw [←Nat.cast_pow,ZMod.natCast_self]
  have zap (k : ℕ) (hk : 4≤k) : (p:R p)^k=0 := by
    dsimp only [z] at nil
    calc
      (p:R p)^k=(p:R p)^(4+(k-4)) := congrArg _ (Nat.add_sub_of_le hk).symm
      _=0 := by rw [pow_add,nil,zero_mul]
  have cm := mixed_layer h7 (p*(p*m)) K z (5*z^3*b) (digitG4 h7)
    (by push_cast; linear_combination (m:R p)*nil) hg (by
      rintro _ _ ⟨a,rfl⟩ ⟨c,rfl⟩
      rw [Lift.f_multiple h7,Lift.g_multiple h7]
      push_cast
      dsimp only [z] at nil ⊢
      ring_nf
      simp (disch := decide) [zap])
  have cj := mixed_layer h7 (p*m) K (z^2) 0 (digitJ4 h7)
    (by push_cast; linear_combination (m:R p)*nil) (fun j h => by simpa using hj j h) (by
      rintro _ _ ⟨a,rfl⟩ ⟨c,rfl⟩
      rw [Lift.f_multiple h7]; push_cast
      dsimp only [z] at nil ⊢
      ring_nf
      simp (disch := decide) [zap])
  have ci := mixed_layer h7 m K (z^3) 0 (digitI4 h7)
    (by linear_combination (m:R p)*nil) (fun j h => by simpa using hi j h) (by
      rintro _ _ ⟨a,rfl⟩ ⟨c,rfl⟩
      rw [Lift.f_multiple h7]; push_cast
      dsimp only [z] at nil ⊢
      ring_nf
      simp (disch := decide) [zap])
  have q := fourth_cubic_correction (p:=p) (p*(p*m)) (digitF4 h7) (Lift.f_weight h7)
  change 10*z^3*quarticSum (R p) (p*(p*(p*m))) (digitF4 h7) =
    -z^3*(3*Digits.weightedU (R p) (p*(p*(p*m)))+U (R p) (p*(p*(p*m)))) at q
  dsimp only [z] at cm cj ci q nil
  linear_combination cm+cj+ci-K*U (R p) m*nil+5*b*q

end A362728.HeightFour

end

/- heightfour.digits.Quintic -/
section

open Finset OMA.S_oeis_a362728
namespace A362728.HeightFour.Digits
namespace PrivDigitsQuintic
end PrivDigitsQuintic
open PrivDigitsQuintic
open HeightTwo.Weights

def binQuint {R : Type*} [CommRing R] (j a : R) : R :=
  2*(j-a)*a*j*((j-a)^2+(j-a)*a+a^2)+j*a*(j+a)*(j^2+j*a+a^2)

def unitQuint {R : Type*} [CommRing R] (j a : R) : R :=
  8-11*j+15*j^2-5*j^3+(24-22*j+5*j^2)*a+(24-10*j)*a^2

private def PrivDigitsQuintic.qcert {R : Type*} [CommRing R] (j a : R) :=
  8*a^3-11*j*a^2+15*j^2*a-10*j^3

private def PrivDigitsQuintic.edge {R : Type*} [CommRing R] (j a : ℕ) : R :=
  (a:R)^2*qcert (j:R) a*(W j a:R)

/-- Exact identity of the fifth-degree Apéry correction for every positive index. -/
theorem quintic_sum {R : Type*} [CommRing R] {j : ℕ} (hj : 0<j) :
    (∑ a ∈ range (j+1), (-2*binQuint (j:R) a*(W j a:R) +
      (j:R)^2*unitQuint (j:R) a*(H j a:R))) =
    5*(j:R)^5*((aperyZetaTwo j:R)-4*(A108628 (j-1):R)) := by
  have step (a : ℕ) :
      -2*binQuint (j:R) a*(W j a:R)+(j:R)^2*unitQuint (j:R) a*(H j a:R)
        -5*(j:R)^5*((T j a:R)-4*(W j a:R))=edge j (a+1)-edge j a := by
    dsimp [edge]
    push_cast
    unfold binQuint unitQuint qcert
    linear_combination (8*(a:R)^4-17*(j:R)*a^3+20*(j:R)^2*a^2-26*(j:R)^3*a+20*(j:R)^4)*
        w_deg (R:=R) hj a +
      (8-11*(j:R)+15*(j:R)^2-5*(j:R)^3+(24-22*(j:R)+5*(j:R)^2)*a+
        (24-10*(j:R))*(a:R)^2)*h_deg (R:=R) hj a -
      (8*((a:R)+1)^3-11*(j:R)*((a:R)+1)^2+15*(j:R)^2*((a:R)+1)-10*(j:R)^3)*
        w_succ (R:=R) j a
  have s := sum_congr (s₁:=range (j+1)) rfl (fun a _ => step a)
  rw [sum_range_sub,sum_sub_distrib,←mul_sum,sum_sub_distrib,←mul_sum,
    ←Nat.cast_sum,←Nat.cast_sum,←T_sum,←W_sum hj] at s
  have hz : edge (R:=R) j (j+1)=0 := by simp [edge,W]
  have h0 : edge (R:=R) j 0=0 := by simp [edge]
  rw [hz,h0,sub_zero] at s
  exact sub_eq_zero.mp s

end A362728.HeightFour.Digits

end

/- heightfour.digits.BinomialCore -/
section

open Finset
namespace A362728.HeightFour.Digits
namespace PrivDigitsBinomialcore
end PrivDigitsBinomialcore
open PrivDigitsBinomialcore
open HeightTwo.Binomial

def primitive {R : Type*} [CommRing R] (g h m : R) :=
  g*(m^3-m)+h*(m^5-m)

def blockPoly {R : Type*} [CommRing R] (g h m : R) :=
  3*g*m*(m+1)+5*h*(m*(m+1)+(m*(m+1))^2)

def crossPoly {R : Type*} [CommRing R] (g h a b : R) :=
  a*b*(a+b)*(3*g+5*h*(a^2+a*b+b^2))

private theorem PrivDigitsBinomialcore.small_mul {R : Type*} [CommRing R] {v : R} (h : v^2=0) (a b : R) :
    (1+v*a)*(1+v*b)=1+v*(a+b) := by linear_combination a*b*h

private theorem PrivDigitsBinomialcore.small_inv {R : Type*} [CommRing R] {v : R} (h : v^2=0) (a : R) :
    (1+v*a)*(1-v*a)=1 := by linear_combination -a^2*h

theorem free_quintic {R : Type*} [CommRing R] {p : ℕ} {v g h : R} (hv : v^2=0)
    (hb : ∀ t : ℕ, (block p t:R)=(block p 0:R)*(1+v*blockPoly g h t)) (m : ℕ) :
    (freeFact p m:R)=(block p 0:R)^m*(1+v*primitive g h m) := by
  induction m with
  | zero => simp [freeFact,primitive]
  | succ m ih =>
    have step : freeFact p (m+1)=freeFact p m*block p m := by simp [freeFact,prod_range_succ]
    have pd : primitive g h ((m:R)+1) = primitive g h m+blockPoly g h m := by
      unfold primitive blockPoly
      ring
    rw [step,Nat.cast_mul,ih,hb m,pow_succ,Nat.cast_succ,pd,←small_mul hv]
    ring

theorem choose_quintic_from_block {R : Type*} [CommRing R] {p : ℕ} (hp : 0<p)
    (hu : IsUnit (block p 0:R)) {v g h : R} (hv : v^2=0)
    (hb : ∀ t : ℕ, (block p t:R)=(block p 0:R)*(1+v*blockPoly g h t))
    (a b : ℕ) :
    let f := 1+v*crossPoly g h (a:R) b
    ((p*(a+b)).choose (p*b):R)=((a+b).choose b:R)*f ∧
    (0<a+b → ((p*(a+b)-1).choose (p*b):R)=((a+b-1).choose b:R)*f) := by
  have resolve (high low : ℕ) (hc : high*(freeFact p a*freeFact p b)=low*freeFact p (a+b)) :
      (high:R)=(low:R)*(1+v*crossPoly g h a b) := by
    have f := free_quintic hv hb
    have e := congrArg (fun n : ℕ => (n:R)) hc
    simp only [Nat.cast_mul,Nat.cast_add,f] at e
    have t : (high:R)*((1+v*primitive g h a)*(1+v*primitive g h b)) =
        (low:R)*(1+v*primitive g h ((a:R)+b)) := by
      apply (hu.pow (a+b)).mul_left_cancel
      rw [pow_add] at e ⊢
      linear_combination e
    rw [small_mul hv] at t
    let x := primitive g h (a:R)+primitive g h (b:R)
    have pd : primitive g h ((a:R)+b)-x=crossPoly g h a b := by
      dsimp [x,primitive,crossPoly]; ring
    have inv := small_inv hv x
    have r : (1+v*primitive g h ((a:R)+b))*(1-v*x)=1+v*crossPoly g h a b := by
      linear_combination v*pd-primitive g h ((a:R)+b)*x*hv
    change (high:R)*(1+v*x)=(low:R)*(1+v*primitive g h ((a:R)+b)) at t
    linear_combination (1-v*x)*t-(high:R)*inv+(low:R)*r
  exact ⟨resolve _ _ (choose_cross p a b hp),fun h => resolve _ _ (shifted_cross p a b hp h)⟩

end A362728.HeightFour.Digits

end

/- heightfour.digits.UnitJet -/
section

open Finset
namespace A362728.HeightFour.Digits
namespace PrivDigitsUnitjet
end PrivDigitsUnitjet
open PrivDigitsUnitjet
open HeightTwo.Weights HeightThree.Digits

def prefixJet {R : Type*} [CommRing R] (j a t : R) :=
  1-j*t+(a*j-j^2)*t^2+(-a^2*j+2*a*j^2+j^3)*t^3

def endpointJet {R : Type*} [CommRing R] (a t : R) :=
  t^2-2*a*t^3+3*a^2*t^4-4*a^3*t^5

private theorem PrivDigitsUnitjet.prefix_relation {R : Type*} [CommRing R] (z j a s u : R)
    (hz : z^6=0) (hs : s*u=1) :
    z^2*(z*a+s)^3*prefixJet j a (z*u) = z^2*(z*(j-a)-s)^2*(z*(j+a)+s) := by
  have h1 : z*a+s=s*(1+a*(z*u)) := by linear_combination -z*a*hs
  have h2 : z*(j-a)-s= -s*(1+(a-j)*(z*u)) := by linear_combination z*(a-j)*hs
  have h3 : z*(j+a)+s=s*(1+(a+j)*(z*u)) := by linear_combination -z*(a+j)*hs
  rw [h1,h2,h3]
  have hn (k : ℕ) (hk : 6≤k) : z^k=0 := by rw [←Nat.add_sub_of_le hk,pow_add,hz,zero_mul]
  unfold prefixJet
  ring_nf
  simp [hz,hn 7 (by decide),hn 8 (by decide)]

theorem endpoint_relation {R : Type*} [CommRing R] (z a s u : R) (hz : z^6=0)
    (hs : s*u=1) : (z*a+s)^2*endpointJet a (z*u)=z^2 := by
  have v : (z*a+s)*u=1+a*(z*u) := by rw [add_mul,hs]; ring
  have eqn : (z*a+s)^2*endpointJet a (z*u)=
      ((z*a+s)*u)^2*z^2*(1-2*a*(z*u)+3*a^2*(z*u)^2-4*a^3*(z*u)^3) := by
    unfold endpointJet; ring
  rw [eqn,v]
  have hz7 : z^7=0 := by rw [pow_succ,hz,zero_mul]
  ring_nf
  simp [hz,hz7]

abbrev D6 (p : ℕ) := ZMod (p^6)
def recip6 (p k : ℕ) : D6 p := ((k:D6 p)+1)⁻¹

theorem recip6_inv {p : ℕ} [Fact p.Prime] {k : ℕ} (hk : k<p-1) :
    ((k:D6 p)+1)*recip6 p k=1 := by
  have u := row_unit (p:=p) (e:=6) (by decide) 0 hk
  simpa [recip6] using ZMod.mul_inv_of_unit _ u

def pref6 (p j a k : ℕ) : D6 p :=
  ∏ i ∈ range k, prefixJet (j:D6 p) a ((p:D6 p)*recip6 p i)

theorem prefix6 {p : ℕ} [Fact p.Prime] {j a : ℕ} (hj : 0<j) (k : ℕ) (hk : k<p) :
    (p:D6 p)^2*(H (p*j) (p*a+k):D6 p) =
    (p:D6 p)^2*(H (p*j) (p*a):D6 p)*pref6 p j a k := by
  induction k with
  | zero => simp [pref6]
  | succ k ih =>
    let z : D6 p := p
    let x : D6 p := j
    let y : D6 p := a
    let s : D6 p := (k:D6 p)+1
    let u := recip6 p k
    let J := prefixJet x y (z*u)
    let A : D6 p := H (p*j) (p*a)
    let V : D6 p := H (p*j) (p*a+k)
    let V' : D6 p := H (p*j) (p*a+(k+1))
    have hS : (z*y+s)^3*V' = (z*(x-y)-s)^2*(z*(x+y)+s)*V := by
      have h := H_step (R:=D6 p) (j:=p*j) (Nat.mul_pos (Fact.out : p.Prime).pos hj) (p*a+k)
      rw [show p*a+k+1=p*a+(k+1) by omega] at h
      push_cast at h
      dsimp [z,x,y,s,V,V']; linear_combination h
    have hz : z^6=0 := by dsimp [z]; rw [←Nat.cast_pow,ZMod.natCast_self]
    have hR := prefix_relation z x y s u hz (recip6_inv (by omega))
    change z^2*(z*y+s)^3*J=_ at hR
    have hv : z^2*V = z^2*A*pref6 p j a k := ih (by omega)
    have he : pref6 p j a (k+1)=pref6 p j a k*J := prod_range_succ _ _
    rw [he]
    apply ((row_unit (p:=p) (e:=6) (by decide) a (by omega : k<p-1)).pow 3).mul_left_cancel
    change (z*y+s)^3*(z^2*V')=(z*y+s)^3*(z^2*A*(pref6 p j a k*J))
    linear_combination z^2*hS+((z*(x-y)-s)^2*(z*(x+y)+s))*hv -
      A*pref6 p j a k*hR

theorem normalized_unit6 {p : ℕ} [Fact p.Prime] {j a : ℕ} (hj : 0<j)
    (k : ℕ) (hk : k<p-1) :
    (p:D6 p)^2*unitNorm (p^6) p j a k =
    (H (p*j) (p*a):D6 p)*pref6 p j a k*endpointJet (a:D6 p) ((p:D6 p)*recip6 p k) := by
  let z : D6 p := p
  let s : D6 p := (k:D6 p)+1
  let r := z*(a:D6 p)+s
  have hr : ((p*a+k+1:ℕ):D6 p)=r := by dsimp [z,s,r];push_cast;ring
  have ur : IsUnit r := row_unit (p:=p) (e:=6) (by decide) a hk
  have inv : r^2*r⁻¹^2=1 := by rw [←mul_pow,ZMod.mul_inv_of_unit _ ur,one_pow]
  have hz : z^6=0 := by dsimp [z]; rw [←Nat.cast_pow,ZMod.natCast_self]
  have er := endpoint_relation z (a:D6 p) s (recip6 p k) hz (recip6_inv hk)
  change r^2*endpointJet (a:D6 p) (z*recip6 p k) = z^2 at er
  have pf := prefix6 (p:=p) (a:=a) hj k (by omega)
  unfold unitNorm
  rw [hr]
  apply (ur.pow 2).mul_left_cancel
  linear_combination z^2*(H (p*j) (p*a+k):D6 p)*inv+pf-
    (H (p*j) (p*a):D6 p)*pref6 p j a k*er

end A362728.HeightFour.Digits

end

/- heightfour.digits.Blocks -/
section

open Finset
namespace A362728.HeightFour.Digits
open HeightTwo.Weights HeightThree.Digits

def correction {R : Type*} [CommRing R] (C D a b : R) :=
  a*b*(a+b)*(C-2*D*(a^2+a*b+b^2))

def ChooseFactor (p : ℕ) {R : Type*} [CommRing R] (v C D : R) : Prop := ∀ a b : ℕ,
  ((p*(a+b)).choose (p*b):R)=((a+b).choose b:R)*(1+v*correction C D (a:R) b) ∧
  (0<a+b → ((p*(a+b)-1).choose (p*b):R)=
    ((a+b-1).choose b:R)*(1+v*correction C D (a:R) b))

theorem multiple_from_choose {R : Type*} [CommRing R] {p j a : ℕ} (hj : 0<j) (ha : a≤j)
    (v C D : R) (hv : v^2=0) (hc : ChooseFactor p v C D) :
    (W (p*j) (p*a):R)=(W j a:R)+
      v*C*((j:R)*a*(3*(j:R)-a)*(W j a:R))+
      v*D*(-2*binQuint (j:R) a*(W j a:R)) := by
  have cf := (hc (j-a) a).1
  rw [Nat.sub_add_cancel ha,Nat.cast_sub ha] at cf
  have ct := (hc a j).2 (by omega)
  rw [Nat.add_comm a j] at ct
  unfold W
  simp only [Nat.cast_mul,Nat.cast_pow]
  rw [←Nat.mul_add,cf,ct]
  have hv3 : v^3=0 := by rw [pow_succ,hv,zero_mul]
  unfold correction binQuint
  ring_nf
  simp [hv,hv3]

theorem scaled_hat {R : Type*} [CommRing R] {p j a : ℕ} (ha : a<j)
    (v C D : R) (hv : v^2=0) (hc : ChooseFactor p v C D) :
    v*(H (p*j) (p*a):R)=v*(H j a:R) := by
  have cf := (hc (j-a) a).2 (by omega)
  rw [Nat.sub_add_cancel (by omega : a≤j)] at cf
  have ct := (hc j a).1
  unfold H
  simp only [Nat.cast_mul,Nat.cast_pow]
  rw [←Nat.mul_add,cf,ct]
  have h (k : ℕ) (hk : 2≤k) : v^k=0 := by rw [←Nat.add_sub_of_le hk,pow_add,hv,zero_mul]
  ring_nf
  simp [hv,h 3 (by decide),h 4 (by decide)]

end A362728.HeightFour.Digits

end

/- heightfour.digits.Transfer -/
section

open Finset
namespace A362728.HeightFour.Digits
open HeightThree.Digits

def reducePow (p k d : ℕ) : ZMod (p^(k+d)) →+* ZMod (p^k) :=
  ZMod.castHom (pow_dvd_pow p (by omega : k≤k+d)) _

theorem van_power (p n k : ℕ) (hk : n≤k) : (p:ZMod (p^n))^k=0 := by
  let z : ZMod (p^n) := p
  have hz : z^n=0 := by dsimp [z]; rw [←Nat.cast_pow,ZMod.natCast_self]
  calc z^k=z^(n+(k-n)) := congrArg (fun v : ℕ => z^v) (by omega)
       _ = z^n*z^(k-n) := pow_add _ _ _
       _ = 0 := by rw [hz,zero_mul]

theorem layer_power {R : Type*} [CommRing R] (z : R) (n s : ℕ) :
    z^(n+n*s)=z^n*(z^s)^n := by rw [pow_add,Nat.mul_comm n s,pow_mul]

theorem lift_pow {p k d : ℕ} {x y : ZMod (p^(k+d))} (h : reducePow p k d x=reducePow p k d y) :
    (p:ZMod (p^(k+d)))^d*x=(p:ZMod (p^(k+d)))^d*y := by
  obtain ⟨a,rfl⟩ := ZMod.intCast_surjective x
  obtain ⟨b,rfl⟩ := ZMod.intCast_surjective y
  simp only [map_intCast] at h
  have l : ((a-b:ℤ):ZMod (p^k))=0 := by push_cast; exact sub_eq_zero.mpr h
  obtain ⟨v,hv⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp l
  have q : ((p:ℤ)^(k+d))∣(p:ℤ)^d*a-(p:ℤ)^d*b := by
    refine ⟨v,?_⟩
    push_cast at hv
    rw [pow_add]
    linear_combination (p:ℤ)^d*hv
  have e := (ZMod.intCast_zmod_eq_zero_iff_dvd _ (p^(k+d))).mpr (by exact_mod_cast q)
  push_cast at e
  exact sub_eq_zero.mp e

theorem reduce_recip {p k d m : ℕ} [Fact p.Prime] (hk : 0<k) (hm : ¬p∣m) :
    reducePow p k d ((m:ZMod (p^(k+d)))⁻¹) = (m:ZMod (p^k))⁻¹ := by
  have ur := (ZMod.isUnit_natCast_iff_not_dvd_pow (Fact.out : p.Prime) hk).mpr hm
  have us := (ZMod.isUnit_natCast_iff_not_dvd_pow (Fact.out : p.Prime) (by omega : 0<k+d)).mpr hm
  have e := congrArg (reducePow p k d) (ZMod.mul_inv_of_unit _ us)
  simp only [map_mul,map_natCast,map_one] at e
  apply ur.mul_left_cancel
  rw [e,ZMod.mul_inv_of_unit _ ur]

theorem reduce_norm {p k d : ℕ} [Fact p.Prime] (hk : 0<k) (j a : ℕ) {i : ℕ} (hi : i<p-1) :
    reducePow p k d (unitNorm (p^(k+d)) p j a i)=unitNorm (p^k) p j a i := by
  have hm : ¬p∣p*a+i+1 := by
    rw [show p*a+i+1=p*a+(i+1) by omega,Nat.dvd_add_right (Nat.dvd_mul_right _ _)]
    exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
  unfold unitNorm
  rw [map_mul,map_natCast,map_pow,reduce_recip hk hm]

end A362728.HeightFour.Digits

end

/- heightfour.digits.GroupedWeights -/
section

open Finset
namespace A362728.HeightFour.Digits
namespace PrivDigitsGroupedweights
end PrivDigitsGroupedweights
open PrivDigitsGroupedweights
open HeightTwo.Weights

def GroupChoose (p q : ℕ) {R : Type*} [CommRing R] (v C D : R) : Prop := ∀ a b : ℕ,
  ((p*(q*(a+b))).choose (p*(q*b)):R)=((q*(a+b)).choose (q*b):R)*(1+v*correction C D (a:R) b) ∧
  (0<a+b → ((p*(q*(a+b))-1).choose (p*(q*b)):R)=
    ((q*(a+b)-1).choose (q*b):R)*(1+v*correction C D (a:R) b))

def factor {R : Type*} [CommRing R] (v C D j a : R) :=
  1+v*(C*j*a*(3*j-a)-2*D*binQuint j a)

private theorem PrivDigitsGroupedweights.factor_identity {R : Type*} [CommRing R] (v C D j a : R) (hv : v^2=0) :
    (1+v*correction C D (j-a) a)^2*(1+v*correction C D a j)=factor v C D j a := by
  have hv3 : v^3=0 := by rw [pow_succ,hv,zero_mul]
  have combine (u w : R) : (1+v*u)^2*(1+v*w)=1+v*(2*u+w) := by
    ring_nf
    simp [hv,hv3]
  rw [combine]
  unfold correction factor binQuint
  ring

theorem group_weight {p q j a : ℕ} {R : Type*} [CommRing R] (hj : 0<j) (ha : a≤j)
    {v C D : R} (hv : v^2=0) (hc : GroupChoose p q v C D) :
    (W (p*(q*j)) (p*(q*a)):R) = (W (q*j) (q*a):R)*factor v C D j a := by
  have f := (hc (j-a) a).1
  rw [Nat.sub_add_cancel ha,Nat.cast_sub ha] at f
  have g := (hc a j).2 (by omega)
  rw [Nat.add_comm a j] at g
  unfold W
  simp only [Nat.cast_mul,Nat.cast_pow]
  rw [←Nat.mul_add,←Nat.mul_add,f,g,←factor_identity v C D (j:R) a hv]
  ring

def stripped (q j a : ℕ) : ℕ :=
  ((q*j-1).choose (q*(j-a)))^2*(q*(j+a)-1).choose (q*j)

theorem strip_weight (q j a : ℕ) (hq : 0<q) (hj : 0<j) (ha : a≤j) :
    a^2*W (q*j) (q*a)=j^2*stripped q j a := by
  have h := Nat.choose_mul_succ_eq (q*j-1) (q*(j-a))
  rw [show q*j-1+1=q*j by have := Nat.mul_pos hq hj; omega,←Nat.mul_sub,Nat.sub_sub_self ha,
    Nat.mul_sub,Nat.choose_symm (Nat.mul_le_mul_left q ha)] at h
  have e : a*(q*j).choose (q*a)=j*(q*j-1).choose (q*(j-a)) := by
    apply Nat.eq_of_mul_eq_mul_left hq
    rw [Nat.mul_sub]
    linear_combination -h
  unfold stripped W
  rw [←Nat.mul_add,show a^2*((q*j).choose (q*a)^2*(q*(j+a)-1).choose (q*j)) =
      (a*(q*j).choose (q*a))^2*(q*(j+a)-1).choose (q*j) by ring,e]
  ring

theorem group_stripped {p q j a : ℕ} {R : Type*} [CommRing R] (hj : 0<j) (ha : a≤j)
    {v C D : R} (hv : v^2=0) (hc : GroupChoose p q v C D) :
    (stripped (p*q) j a:R)=(stripped q j a:R)*factor v C D j a := by
  have f := (hc a (j-a)).2 (by omega)
  rw [show a+(j-a)=j by omega,Nat.cast_sub ha] at f
  have g := (hc a j).2 (by omega)
  rw [Nat.add_comm a j] at g
  unfold stripped
  simp only [Nat.cast_mul,Nat.cast_pow,Nat.mul_assoc]
  rw [f,g,←factor_identity v C D (j:R) a hv]
  have swap : correction C D (a:R) ((j:R)-a) = correction C D ((j:R)-a) a := by
    unfold correction; ring
  rw [swap]
  ring

theorem lift_stripped {p q j a k s : ℕ} [Fact p.Prime] (hk : 0<k)
    (hq : 0<q) (hj : 0<j) (ha : a≤j) (u : ¬p∣a) (hs : p^s ∣ j)
    (f : ZMod (p^(k+2*s))) (low :
      (stripped (p*q) j a:ZMod (p^k))=(stripped q j a:ZMod (p^k))*reducePow p k (2*s) f) :
    (W (p*(q*j)) (p*(q*a)):ZMod (p^(k+2*s))) = (W (q*j) (q*a):ZMod (p^(k+2*s)))*f := by
  let R := ZMod (p^(k+2*s))
  have hr := lift_pow (k:=k) (d:=2*s) (p:=p) (x:=(stripped (p*q) j a:R)) (y:=(stripped q j a:R)*f)
    (by simpa only [map_natCast,map_mul] using low)
  have high := congrArg (fun n : ℕ => (n:R)) (strip_weight (p*q) j a (Nat.mul_pos (Fact.out : p.Prime).pos hq) hj ha)
  have base := congrArg (fun n : ℕ => (n:R)) (strip_weight q j a hq hj ha)
  dsimp only [R] at high base
  simp only [Nat.cast_mul,Nat.cast_pow,Nat.mul_assoc] at high base
  have hu : IsUnit (a:R) := (ZMod.isUnit_natCast_iff_not_dvd_pow (Fact.out : p.Prime)
    (by omega : 0<k+2*s)).mpr u
  apply (hu.pow 2).mul_left_cancel
  obtain ⟨b,hb⟩ := hs
  have eqn : (j:R)^2=(p:R)^(2*s)*(b:R)^2 := by
    rw [hb,Nat.cast_mul,Nat.cast_pow,mul_pow,←pow_mul,show s*2=2*s by omega]
  rw [eqn] at high base
  linear_combination high-f*base+(b:R)^2*hr

end A362728.HeightFour.Digits

end

/- heightfour.digits.Grid -/
section

open Finset
namespace A362728.HeightFour.Digits
namespace PrivDigitsGrid
end PrivDigitsGrid
open PrivDigitsGrid
open HeightTwo.Binomial (product_cubic)

private theorem PrivDigitsGrid.reflect_double {R : Type*} [AddCommMonoid R] (f : ℕ → ℕ → R) (m n : ℕ) :
    (∑ s ∈ range m, ∑ i ∈ range n, f (m-1-s) (n-1-i)) =
      ∑ s ∈ range m, ∑ i ∈ range n,f s i := by
  simp_rw [sum_range_reflect]
  exact sum_range_reflect (fun s => ∑ i ∈ range n,f s i) m

def moment {R : Type*} [CommRing R] (m n : ℕ) (u : ℕ → ℕ → R) (d : ℕ) :=
  ∑ a ∈ range m, ∑ i ∈ range n,(u a i)^d

theorem reflected_cubic_product {R : Type*} [CommRing R] (q G t : R) (m n : ℕ)
    (u : ℕ → ℕ → R) (hq : q^4=0) (hg : G^2=0) (u2 : IsUnit (2:R)) (u6 : IsUnit (6:R))
    (hs : q^2*moment m n u 2=2*G)
    (pair : ∀ a < m, ∀ i < n, u a i+u (m-1-a) (n-1-i)=q*u a i*u (m-1-a) (n-1-i)) :
    (∏ a ∈ range m, ∏ i ∈ range n,(1+q*t*u a i))=1-G*(t+t^2) := by
  have pr (a i : ℕ) (ha : a < m) (hi : i < n) :
      let x := u a i
      let y := u (m-1-a) (n-1-i)
      q*y = -q*x-q^2*x^2-q^3*x^3 ∧ q^3*y^3 = -q^3*x^3 := by
    dsimp only
    let x := u a i
    let y := u (m-1-a) (n-1-i)
    have e : x+y=q*x*y := pair a ha i hi
    change q*y= -q*x-q^2*x^2-q^3*x^3 ∧ q^3*y^3= -q^3*x^3
    exact ⟨by linear_combination (q+q^2*x+q^3*x^2)*e+x^3*y*hq,
      by linear_combination q^3*(x^2-x*y+y^2)*e+x*y*(x^2-x*y+y^2)*hq⟩
  have h1 := sum_congr rfl (fun a ha => sum_congr rfl (fun i hi => (pr a i (mem_range.mp ha) (mem_range.mp hi)).1))
  have h3 := sum_congr rfl (fun a ha => sum_congr rfl (fun i hi => (pr a i (mem_range.mp ha) (mem_range.mp hi)).2))
  simp only [sum_sub_distrib,←mul_sum] at h1 h3
  rw [reflect_double u] at h1
  rw [reflect_double (fun a i => (u a i)^3)] at h3
  have s3 : q^3*moment m n u 3=0 := by
    apply u2.mul_left_cancel
    unfold moment
    linear_combination h3
  have s1 : q*moment m n u 1= -G := by
    apply u2.mul_left_cancel
    unfold moment at s3 hs ⊢
    simp only [pow_one]
    linear_combination h1-s3-hs
  let grid := (range m) ×ˢ (range n)
  let f (b : ℕ × ℕ) := u b.1 b.2
  have fm (d : ℕ) : (∑ x ∈ grid,(f x)^d)=moment m n u d := by simp [grid,f,moment,sum_product]
  have fm1 : (∑ x ∈ grid,f x)=moment m n u 1 := by simpa only [pow_one] using fm 1
  have pp := product_cubic grid f (q*t) (by rw [mul_pow,hq,zero_mul])
  rw [fm1,fm 2,fm 3] at pp
  have r11 : q^2*(moment m n u 1)^2=0 := by rw [←mul_pow,s1]; simpa using hg
  have r111 : q^3*(moment m n u 1)^3=0 := by
    calc _ = (q^2*(moment m n u 1)^2)*(q*moment m n u 1) := by ring
         _ = 0 := by rw [r11,zero_mul]
  have r12 : q^3*moment m n u 1*moment m n u 2=0 := by
    calc _ = (q*moment m n u 1)*(q^2*moment m n u 2) := by ring
         _ = 0 := by rw [s1,hs]; linear_combination -2*hg
  rw [show (∏ a ∈ range m, ∏ i ∈ range n,(1+q*t*u a i))=
    ∏ x ∈ grid,(1+q*t*f x) by simp [grid,f,prod_product]]
  apply u6.mul_left_cancel
  linear_combination pp+6*t*s1+3*t^2*r11-3*t^2*hs+t^3*r111-3*t^3*r12+2*t^3*s3

end A362728.HeightFour.Digits

end

/- heightfour.digits.GroupBlock -/
section

open Finset
namespace A362728.HeightFour.Digits
open HeightTwo.Binomial (block freeFact)
open HeightThree.Digits (rowInv row_unit)

def groupBlock (p m t : ℕ) := ∏ a ∈ range m,block p (m*t+a)

theorem groupBlock_unit {p e : ℕ} [Fact p.Prime] (he : 0<e) (m : ℕ) :
    IsUnit (groupBlock p m 0:ZMod (p^e)) := by
  simp only [groupBlock,block,Nat.cast_prod,Nat.mul_zero,Nat.zero_add]
  apply IsUnit.prod_iff.mpr
  intro a _
  rw [prod_Ico_eq_prod_range]
  apply IsUnit.prod_iff.mpr
  intro i hi
  simpa only [Nat.cast_add,Nat.cast_mul,Nat.cast_one,add_comm (1:ZMod (p^e))] using
    row_unit (p:=p) (e:=e) he a (mem_range.mp hi)

theorem groupBlock_eval {p e : ℕ} [Fact p.Prime] (h7 : 7≤p) (he : 0<e) (m t : ℕ)
    (G : ZMod (p^e))
    (hq : ((p:ZMod (p^e))*m)^4=0) (hg : G^2=0)
    (hs : ((p:ZMod (p^e))*m)^2*moment m (p-1) (rowInv p e) 2=2*G) :
    (groupBlock p m t:ZMod (p^e))=(groupBlock p m 0:ZMod (p^e))*
      (1-G*((t:ZMod (p^e))+(t:ZMod (p^e))^2)) := by
  let R := ZMod (p^e)
  let q := (p:R)*(m:R)
  let u := rowInv p e
  have small (r : ℕ) (hr : 0<r) (hlt : r<p) : IsUnit (r:R) :=
    (ZMod.isUnit_natCast_iff_not_dvd_pow (Fact.out : p.Prime) he).mpr (Nat.not_dvd_of_pos_of_lt hr hlt)
  have pair (a : ℕ) (ha : a < m) (i : ℕ) (hi : i<p-1) :
      u a i+u (m-1-a) (p-1-1-i)=q*u a i*u (m-1-a) (p-1-1-i) := by
    let r := (p:R)*(a:R)+((i:R)+1)
    have re : (p:R)*((m-1-a:ℕ):R)+(((p-1-1-i:ℕ):R)+1)=q-r := by
      rw [Nat.cast_sub (by omega : a ≤ m-1),Nat.cast_sub (by omega : i≤p-1-1),
        Nat.cast_sub (by omega : 1≤p-1),Nat.cast_sub (by omega : 1≤p),
        Nat.cast_sub (by omega : 1 ≤ m),Nat.cast_one]
      dsimp [q,r]; ring
    have h1 : r*u a i=1 := ZMod.mul_inv_of_unit _ (row_unit (p:=p) he a hi)
    have h2 := ZMod.mul_inv_of_unit _ (row_unit (p:=p) (e:=e) (i:=p-1-1-i) he (m-1-a) (by omega))
    change _*u (m-1-a) (p-1-1-i)=1 at h2
    rw [re] at h2
    linear_combination -u (m-1-a) (p-1-1-i)*h1-u a i*h2
  have prod := reflected_cubic_product q G (t:R) m (p-1) u hq hg
    (small 2 (by decide) (by omega)) (small 6 (by decide) (by omega)) hs pair
  rw [←prod]
  simp only [groupBlock,block,Nat.cast_prod,Nat.cast_add,Nat.cast_mul,Nat.mul_zero,Nat.zero_add]
  rw [←prod_mul_distrib]
  apply prod_congr rfl
  intro a _
  rw [prod_Ico_eq_prod_range,prod_Ico_eq_prod_range,←prod_mul_distrib]
  apply prod_congr rfl
  intro i hi
  have hi' := ZMod.mul_inv_of_unit _ (row_unit (p:=p) (e:=e) he a (mem_range.mp hi))
  change _*u a i=1 at hi'
  dsimp [q]
  push_cast
  linear_combination -(p:R)*(m:R)*(t:R)*hi'

theorem group_free (p m t : ℕ) : freeFact p (m*t)=∏ a ∈ range t,groupBlock p m a := by
  induction t with
  | zero => simp [freeFact]
  | succ t ih =>
    rw [prod_range_succ,←ih,Nat.mul_succ]
    simp [freeFact,groupBlock,prod_range_add]

end A362728.HeightFour.Digits

end

/- heightfour.digits.Expansion -/
section

open Finset
namespace A362728.HeightFour.Expansion
namespace PrivDigitsExpansion
end PrivDigitsExpansion
open PrivDigitsExpansion
open HeightThree.Expansion (word word_step)
variable {R : Type*} [CommRing R]

def jet (d : ℕ → R) (v : R) := d 1*v+d 2*v^2+d 3*v^3+d 4*v^4+d 5*v^5

def evalWords (z : R) (u l d : ℕ → R) (n : ℕ) :=
  d 1*z^1*word u [1] n +
  l 1*d 1*z^2*word u [1,1] n +
  d 2*z^2*word u [2] n +
  l 1*l 1*d 1*z^3*word u [1,1,1] n +
  l 1*d 2*z^3*word u [2,1] n +
  l 2*d 1*z^3*word u [1,2] n +
  d 3*z^3*word u [3] n +
  l 1*l 1*l 1*d 1*z^4*word u [1,1,1,1] n +
  l 1*l 1*d 2*z^4*word u [2,1,1] n +
  l 1*l 2*d 1*z^4*word u [1,2,1] n +
  l 1*d 3*z^4*word u [3,1] n +
  l 2*l 1*d 1*z^4*word u [1,1,2] n +
  l 2*d 2*z^4*word u [2,2] n +
  l 3*d 1*z^4*word u [1,3] n +
  d 4*z^4*word u [4] n +
  l 1*l 1*l 1*l 1*d 1*z^5*word u [1,1,1,1,1] n +
  l 1*l 1*l 1*d 2*z^5*word u [2,1,1,1] n +
  l 1*l 1*l 2*d 1*z^5*word u [1,2,1,1] n +
  l 1*l 1*d 3*z^5*word u [3,1,1] n +
  l 1*l 2*l 1*d 1*z^5*word u [1,1,2,1] n +
  l 1*l 2*d 2*z^5*word u [2,2,1] n +
  l 1*l 3*d 1*z^5*word u [1,3,1] n +
  l 1*d 4*z^5*word u [4,1] n +
  l 2*l 1*l 1*d 1*z^5*word u [1,1,1,2] n +
  l 2*l 1*d 2*z^5*word u [2,1,2] n +
  l 2*l 2*d 1*z^5*word u [1,2,2] n +
  l 2*d 3*z^5*word u [3,2] n +
  l 3*l 1*d 1*z^5*word u [1,1,3] n +
  l 3*d 2*z^5*word u [2,3] n +
  l 4*d 1*z^5*word u [1,4] n +
  d 5*z^5*word u [5] n

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
private theorem PrivDigitsExpansion.expand_step (z : R) (hz : z^6=0) (u l d : ℕ → R) (n : ℕ) :
    evalWords z u l d (n+1) = evalWords z u l d n +
      (1+evalWords z u l l n)*jet d (z*u n) := by
  unfold evalWords jet
  simp only [word_step,show ∀ n, word u [] n=1 from fun _ => rfl]
  have zn (k : ℕ) (hk : 6≤k) : z^k=0 := by rw [←Nat.add_sub_of_le hk,pow_add,hz,zero_mul]
  ring_nf
  simp only [zn 6 (by decide),zn 7 (by decide),zn 8 (by decide),
    zn 9 (by decide),zn 10 (by decide),zero_mul,mul_zero,add_zero]

theorem prod_expansion (z : R) (hz : z^6=0) (u l : ℕ → R) (n : ℕ) :
    (∏ i ∈ range n, (1+jet l (z*u i)))=1+evalWords z u l l n := by
  induction n with
  | zero => simp [evalWords,word]
  | succ n ih => rw [prod_range_succ,ih,expand_step z hz]; ring

theorem sum_expansion (z : R) (hz : z^6=0) (u l d : ℕ → R) (n : ℕ) :
    (∑ k ∈ range n, (∏ j ∈ range k, (1+jet l (z*u j)))*jet d (z*u k)) =
      evalWords z u l d n := by
  induction n with
  | zero => simp [evalWords,word]
  | succ n ih => rw [sum_range_succ,ih,prod_expansion z hz,expand_step z hz]

def coeff5 (a b c d e : R) : ℕ → R
  | 1 => a
  | 2 => b
  | 3 => c
  | 4 => d
  | 5 => e
  | _ => 0

end A362728.HeightFour.Expansion

end

/- heightfour.digits.Words -/
section

open Finset
namespace A362728.HeightFour.Digits
open HeightThree.Expansion (word word_step)
open HeightFour.Expansion (jet coeff5 evalWords sum_expansion)
variable {R : Type*} [CommRing R]

def scaledWord (z : R) (u : ℕ → R) (n : ℕ) (w : List ℕ) : R :=
  z^w.sum * word u w.reverse n

def summedJet (X : List ℕ → R) (j a : R) :=
  1*X [2] +
  (-j)*1*X [1,2] +
  (-2*a)*X [3] +
  (-j)*(-j)*1*X [1,1,2] +
  (-j)*(-2*a)*X [1,3] +
  (a*j-j^2)*1*X [2,2] +
  (3*a^2)*X [4] +
  (-j)*(-j)*(-j)*1*X [1,1,1,2] +
  (-j)*(-j)*(-2*a)*X [1,1,3] +
  (-j)*(a*j-j^2)*1*X [1,2,2] +
  (-j)*(3*a^2)*X [1,4] +
  (a*j-j^2)*(-j)*1*X [2,1,2] +
  (a*j-j^2)*(-2*a)*X [2,3] +
  (-a^2*j+2*a*j^2+j^3)*1*X [3,2] +
  (-4*a^3)*X [5]

theorem eval_unit_words (z : R) (hz : z^6=0) (u : ℕ → R) (n : ℕ) (j a : R) :
    (∑ k ∈ range n, (∏ i ∈ range k, prefixJet j a (z*u i))*endpointJet a (z*u k)) =
    summedJet (scaledWord z u n) j a := by
  let l := coeff5 (-j) (a*j-j^2) (-a^2*j+2*a*j^2+j^3) 0 0
  let d := coeff5 0 1 (-2*a) (3*a^2) (-4*a^3)
  have L (t : R) : prefixJet j a t=1+jet l t := by norm_num [prefixJet,jet,l,coeff5]; ring
  have D (t : R) : endpointJet a t=jet d t := by norm_num [endpointJet,jet,d,coeff5]; ring
  simp_rw [L,D]
  rw [sum_expansion z hz]
  unfold evalWords summedJet scaledWord
  norm_num [l,d,coeff5,List.sum_cons]
  ring

theorem unit_jet_data (X : List ℕ → R) (j a : R)
  (h2 : 30*X [2]=(20)*X [1,2]+(2)*X [1,4])
  (h3 : 30*X [3]=(0)*X [1,2]+(-36)*X [1,4])
  (h112 : 30*X [1,1,2]=(0)*X [1,2]+(33)*X [1,4])
  (h13 : 30*X [1,3]=(0)*X [1,2]+(-27)*X [1,4])
  (h22 : 30*X [2,2]=(0)*X [1,2]+(-12)*X [1,4])
  (h4 : 30*X [4]=(0)*X [1,2]+(24)*X [1,4])
  (h1112 : 30*X [1,1,1,2]=(0)*X [1,2]+(30)*X [1,4])
  (h113 : 30*X [1,1,3]=(0)*X [1,2]+(15)*X [1,4])
  (h122 : 30*X [1,2,2]=(0)*X [1,2]+(-45)*X [1,4])
  (h212 : 30*X [2,1,2]=(0)*X [1,2]+(0)*X [1,4])
  (h23 : 30*X [2,3]=(0)*X [1,2]+(-60)*X [1,4])
  (h32 : 30*X [3,2]=(0)*X [1,2]+(60)*X [1,4])
  (h5 : 30*X [5]=(0)*X [1,2]+(0)*X [1,4]) :
    30*summedJet X j a=(-10*X [1,2]+11*X [1,4])*(3*j-2)+3*X [1,4]*unitQuint j a := by
  unfold summedJet unitQuint
  linear_combination 1*h2 +
    (-2*a)*h3 +
    (-j)*(-j)*1*h112 +
    (-j)*(-2*a)*h13 +
    (a*j-j^2)*1*h22 +
    (3*a^2)*h4 +
    (-j)*(-j)*(-j)*1*h1112 +
    (-j)*(-j)*(-2*a)*h113 +
    (-j)*(a*j-j^2)*1*h122 +
    (a*j-j^2)*(-j)*1*h212 +
    (a*j-j^2)*(-2*a)*h23 +
    (-a^2*j+2*a*j^2+j^3)*1*h32 +
    (-4*a^3)*h5

theorem simple_product_words (z : R) (hz : z^6=0) (u : ℕ → R) (n : ℕ) (t : R) :
    (∏ k ∈ range n, (1+z*t*u k)) =
    1+t^1*(scaledWord z u n [1])+t^2*(scaledWord z u n [1,1])+t^3*(scaledWord z u n [1,1,1])+t^4*(scaledWord z u n [1,1,1,1])+t^5*(scaledWord z u n [1,1,1,1,1]) := by
  induction n with
  | zero => simp [scaledWord,word]
  | succ n ih =>
    rw [prod_range_succ,ih]
    simp only [scaledWord]
    norm_num [List.sum_cons,List.reverse_cons,word_step,show ∀ n, word u [] n=1 from fun _ => rfl]
    linear_combination t^6*u n*word u [1,1,1,1,1] n*hz

theorem block_jet_data (X : List ℕ → R) (t : R)
  (h1 : 30*X [1]=(-10)*X [1,2]+(5)*X [1,4])
  (h11 : 30*X [1,1]=(-10)*X [1,2]+(-1)*X [1,4])
  (h111 : 30*X [1,1,1]=(0)*X [1,2]+(-12)*X [1,4])
  (h1111 : 30*X [1,1,1,1]=(0)*X [1,2]+(-6)*X [1,4])
  (h11111 : 30*X [1,1,1,1,1]=(0)*X [1,2]+(0)*X [1,4]) :
    30*(t^1*X [1]+t^2*X [1,1]+t^3*X [1,1,1]+t^4*X [1,1,1,1]+t^5*X [1,1,1,1,1]) =
    (-10*X [1,2]+11*X [1,4])*t*(t+1)-6*X [1,4]*(t*(t+1)+(t*(t+1))^2) := by
  linear_combination t^1*h1+t^2*h11+t^3*h111+t^4*h1111+t^5*h11111

end A362728.HeightFour.Digits

end

/- heightfour.digits.RawAssembly -/
section

open Finset OMA.S_oeis_a362728
namespace A362728.HeightFour.Digits
open HeightTwo.Weights

/-- Assemble digit formulae at any precision at which the termwise congruences hold. -/
theorem raw_from_blocks {R : Type*} [CommRing R] {p j : ℕ} (hp : 0<p) (hj : 0<j)
    (A D : R)
    (hm : ∀ a≤j, (W (p*j) (p*a):R)=(W j a:R)
      +A*((j:R)*a*(3*(j:R)-a)*(W j a:R))
      +D*(-2*binQuint (j:R) a*(W j a:R)))
    (hu : ∀ a<j, (∑ r ∈ Ico 1 p,(W (p*j) (p*a+r):R)) =
      A*((3*(j:R)-2)*(j:R)^2*(H j a:R))+
      D*((j:R)^2*unitQuint (j:R) a*(H j a:R))) :
    (A108628 (p*j-1):R)-(A108628 (j-1):R) =
    A*(j:R)^3*(aperyZetaTwo j:R)+5*D*(j:R)^5*((aperyZetaTwo j:R)-4*(A108628 (j-1):R)) := by
  let m (a : ℕ) := (j:R)*a*(3*(j:R)-a)*(W j a:R)
  let w (a : ℕ) := -2*binQuint (j:R) a*(W j a:R)
  let u (a : ℕ) := (3*(j:R)-2)*(j:R)^2*(H j a:R)
  let y (a : ℕ) := (j:R)^2*unitQuint (j:R) a*(H j a:R)
  let s := range (j+1)
  have c3 : (∑ a ∈ s, m a)+(∑ a ∈ s,u a)=(j:R)^3*(aperyZetaTwo j:R) := by
    rw [←sum_add_distrib]; exact correction_sum hj
  have c5 : (∑ a ∈ s, w a)+(∑ a ∈ s,y a)=
      5*(j:R)^5*((aperyZetaTwo j:R)-4*(A108628 (j-1):R)) := by
    rw [←sum_add_distrib]; exact quintic_sum hj
  have multi : (∑ a ∈ s,(W (p*j) (p*a):R))=
      (∑ a ∈ s,(W j a:R))+A*(∑ a ∈ s,m a)+D*(∑ a ∈ s,w a) := by
    simp only [mul_sum,←sum_add_distrib]
    exact sum_congr rfl fun a ha => hm a (by have := mem_range.mp ha; omega)
  have h0 : H j j=0 := by simp [H,Nat.choose_eq_zero_of_lt (show j-1<j by omega)]
  have units : (∑ a ∈ range j, ∑ r ∈ Ico 1 p,(W (p*j) (p*a+r):R)) =
      A*(∑ a ∈ s,u a)+D*(∑ a ∈ s,y a) := by
    dsimp only [s]
    rw [sum_range_succ (f:=u),sum_range_succ (f:=y),
      show u j=0 by simp [u,h0],show y j=0 by simp [y,h0],add_zero,add_zero,
      mul_sum,mul_sum,←sum_add_distrib]
    exact sum_congr rfl fun a ha => hu a (mem_range.mp ha)
  have ws := congrArg (fun k : ℕ => (k:R)) (W_sum (Nat.mul_pos hp hj))
  have ws' := congrArg (fun k : ℕ => (k:R)) (W_sum hj)
  simp only [Nat.cast_sum] at ws ws'
  rw [HeightTwo.RawBlocks.split_indices hp j] at ws
  change _=(∑ a ∈ s, (W (p*j) (p*a):R))+_ at ws
  rw [multi,units] at ws
  linear_combination ws-ws'+A*c3+D*c5

end A362728.HeightFour.Digits

end

/- heightfour.digits.Six -/
section

open Finset OMA.S_oeis_a362728
namespace A362728.HeightFour.Digits
open HeightTwo.Weights HeightTwo.Binomial HeightThree.Digits
open HeightThree.Expansion (word)

def H12 (p : ℕ) := word (recip6 p) [2,1] (p-1)
def H14 (p : ℕ) := word (recip6 p) [4,1] (p-1)
def K (p : ℕ) : ℕ := ((30:D6 p)⁻¹*(10*H12 p-11*(p:D6 p)^2*H14 p)).val
def beta (p : ℕ) : ℕ := (H14 p).val
def beta10 (p : ℕ) : ℕ := ((10:D6 p)⁻¹*H14 p).val
def X6 (p : ℕ) := scaledWord (p:D6 p) (recip6 p) (p-1)

structure RawHarmonics (p : ℕ) : Prop where
  unit : ∀ j a : D6 p, 30*summedJet (X6 p) j a =
    (-10*X6 p [1,2]+11*X6 p [1,4])*(3*j-2)+3*X6 p [1,4]*unitQuint j a
  block : ∀ t : D6 p,
    30*(t^1*X6 p [1]+t^2*X6 p [1,1]+t^3*X6 p [1,1,1]+
      t^4*X6 p [1,1,1,1]+t^5*X6 p [1,1,1,1,1]) =
    (-10*X6 p [1,2]+11*X6 p [1,4])*t*(t+1)-6*X6 p [1,4]*(t*(t+1)+(t*(t+1))^2)

theorem constants6 {p : ℕ} [Fact p.Prime] (hp : 7≤p) :
    30*(K p:D6 p)=10*H12 p-11*(p:D6 p)^2*H14 p ∧
    10*(beta10 p:D6 p)=H14 p := by
  have uni (n : ℕ) (hn : ¬p ∣ n) : IsUnit (n:D6 p) :=
    (ZMod.isUnit_natCast_iff_not_dvd_pow (Fact.out : p.Prime) (by decide : 0<6)).mpr hn
  have h2 : ¬p∣2 := Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
  have h3 : ¬p∣3 := Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
  have h5 : ¬p∣5 := Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
  have h10 : ¬p∣10 := by
    rw [show 10=2*5 by decide,(Fact.out : p.Prime).dvd_mul]; tauto
  have h30 : ¬p∣30 := by
    rw [show 30=3*10 by decide,(Fact.out : p.Prime).dvd_mul]; tauto
  have u30 := ZMod.mul_inv_of_unit _ (uni 30 h30)
  have u10 := ZMod.mul_inv_of_unit _ (uni 10 h10)
  unfold K beta10
  rw [ZMod.natCast_zmod_val,ZMod.natCast_zmod_val]
  norm_num at u30 u10
  exact ⟨by linear_combination (10*H12 p-11*(p:D6 p)^2*H14 p)*u30,
    by linear_combination H14 p*u10⟩

theorem small6 {p : ℕ} (hp : p.Prime) (h7 : 7≤p) :
    IsUnit (2:D6 p) ∧ IsUnit (3:D6 p) ∧ IsUnit (5:D6 p) := by
  have h (n : ℕ) (hn : 0<n) (hn' : n<p) : IsUnit (n:D6 p) :=
    (ZMod.isUnit_natCast_iff_not_dvd_pow hp (by decide : 0<6)).mpr
      (Nat.not_dvd_of_pos_of_lt hn hn')
  exact ⟨h 2 (by decide) (by omega),h 3 (by decide) (by omega),h 5 (by decide) (by omega)⟩

theorem trace6 {p : ℕ} [Fact p.Prime] (h7 : 7≤p) (ht : RawHarmonics p) (t : ℕ) :
    (block p t:D6 p)=(block p 0:D6 p)*(1+(p:D6 p)^3*
    blockPoly (-(3:D6 p)⁻¹*(K p:D6 p)) (-(2:D6 p)*(5:D6 p)⁻¹*(p:D6 p)^2*(beta10 p:D6 p)) t) := by
  let z : D6 p := p
  let x : D6 p := t
  let u := recip6 p
  let X := X6 p
  have hz : z^6=0 := by dsimp [z]; rw [←Nat.cast_pow,ZMod.natCast_self]
  have ⟨_,u3,u5⟩ := small6 (Fact.out : p.Prime) h7
  have u30 : IsUnit (30:D6 p) := by convert ((small6 (Fact.out : p.Prime) h7).1.mul u3).mul u5 using 1; norm_num
  have i3 := ZMod.mul_inv_of_unit _ u3
  have i5 := ZMod.mul_inv_of_unit _ u5
  obtain ⟨k,b⟩ := constants6 h7
  have trace := simple_product_words z hz u (p-1) x
  change _ = 1+x^1*X [1]+x^2*X [1,1]+x^3*X [1,1,1]+x^4*X [1,1,1,1]+x^5*X [1,1,1,1,1] at trace
  have h := ht.block x
  change 30*_=(-10*(z^3*H12 p)+11*(z^5*H14 p))*x*(x+1)-6*(z^5*H14 p)*(x*(x+1)+(x*(x+1))^2) at h
  let g := -(3:D6 p)⁻¹*(K p:D6 p)
  let d := -(2:D6 p)*(5:D6 p)⁻¹*z^2*(beta10 p:D6 p)
  have gg : 3*g=-(K p:D6 p) := by dsimp [g]; linear_combination -(K p:D6 p)*i3
  have dd : 5*d= -2*z^2*(beta10 p:D6 p) := by dsimp [d]; linear_combination -2*z^2*(beta10 p:D6 p)*i5
  have prod : (∏ i ∈ range (p-1), (1+z*x*u i)) = 1+z^3*blockPoly g d x := by
    apply u30.mul_left_cancel
    unfold blockPoly
    linear_combination 30*trace+h+z^3*x*(x+1)*k+6*z^5*(x*(x+1)+(x*(x+1))^2)*b-
      30*z^3*x*(x+1)*gg-30*z^3*(x*(x+1)+(x*(x+1))^2)*dd
  change _=(block p 0:D6 p)*(1+z^3*blockPoly g d x)
  rw [←prod]
  unfold block
  push_cast
  rw [prod_Ico_eq_prod_range,prod_Ico_eq_prod_range,←prod_mul_distrib]
  apply prod_congr rfl
  intro i hi
  have hu := recip6_inv (p:=p) (mem_range.mp hi)
  dsimp [z,x,u]
  push_cast
  linear_combination -(p:D6 p)*(t:D6 p)*hu

theorem choose6 {p : ℕ} [Fact p.Prime] (h7 : 7≤p) (ht : RawHarmonics p) :
    ChooseFactor p ((p:D6 p)^3) (-(K p:D6 p)) ((p:D6 p)^2*(beta10 p:D6 p)) := by
  let z : D6 p := p
  let g := -(3:D6 p)⁻¹*(K p:D6 p)
  let d := -(2:D6 p)*(5:D6 p)⁻¹*z^2*(beta10 p:D6 p)
  have hp : p.Prime := Fact.out
  have dz : (z^3)^2=0 := by dsimp [z]; rw [←pow_mul,←Nat.cast_pow,ZMod.natCast_self]
  have ⟨_,u3,u5⟩ := small6 hp h7
  have gg : 3*g=-(K p:D6 p) := by
    dsimp [g]; linear_combination -(K p:D6 p)*ZMod.mul_inv_of_unit _ u3
  have dd : 5*d= -2*z^2*(beta10 p:D6 p) := by
    dsimp [d]; linear_combination -2*z^2*(beta10 p:D6 p)*ZMod.mul_inv_of_unit _ u5
  have hu : IsUnit (block p 0:D6 p) := by
    have e : block p 0=(p-1).factorial := by
      simp only [block,Nat.mul_zero,zero_add]
      simpa only [Nat.sub_add_cancel (show 1≤p by omega)] using prod_Ico_id_eq_factorial (p-1)
    rw [e,ZMod.isUnit_natCast_iff_not_dvd_pow hp (by decide : 0<6),hp.dvd_factorial]
    omega
  intro a b
  have eqn : crossPoly g d (a:D6 p) b =
      correction (-(K p:D6 p)) (z^2*(beta10 p:D6 p)) (a:D6 p) b := by
    unfold crossPoly correction
    linear_combination (a:D6 p)*b*((a:D6 p)+b)*(gg+((a:D6 p)^2+a*b+(b:D6 p)^2)*dd)
  have h := choose_quintic_from_block hp.pos hu dz (g:=g) (h:=d) (trace6 h7 ht) a b
  dsimp only at h
  rw [eqn] at h
  exact h

theorem eval6 {p : ℕ} [Fact p.Prime] (h7 : 7≤p) (ht : RawHarmonics p) (j a : D6 p) :
    summedJet (X6 p) j a=(p:D6 p)^3*(-(K p:D6 p)*(3*j-2)+
      (p:D6 p)^2*(beta10 p:D6 p)*unitQuint j a) := by
  let z : D6 p := p
  have k := (constants6 h7).1
  have b := (constants6 h7).2
  have h := ht.unit j a
  change 30*summedJet (X6 p) j a=(-10*(z^3*H12 p)+11*(z^5*H14 p))*
    (3*j-2)+3*(z^5*H14 p)*unitQuint j a at h
  have ⟨u2,u3,u5⟩ := small6 (Fact.out : p.Prime) h7
  have u30 : IsUnit (30:D6 p) := by convert (u2.mul u3).mul u5 using 1; norm_num
  apply u30.mul_left_cancel
  linear_combination h+z^3*(3*j-2)*k-3*z^5*unitQuint j a*b

theorem norm6 {p : ℕ} [Fact p.Prime] (h7 : 7≤p) (ht : RawHarmonics p)
    {a j : ℕ} (ha : a<j) :
    (p:D6 p)^2*(∑ k ∈ range (p-1),unitNorm (p^6) p j a k)=
    (p:D6 p)^3*(H j a:D6 p)*(-(K p:D6 p)*(3*(j:D6 p)-2)+
      (p:D6 p)^2*(beta10 p:D6 p)*unitQuint (j:D6 p) a) := by
  let z : D6 p := p
  let X := X6 p
  let u := recip6 p
  let A : D6 p := H (p*j) (p*a)
  let L := -(K p:D6 p)*(3*(j:D6 p)-2)+z^2*(beta10 p:D6 p)*unitQuint (j:D6 p) a
  let terms (k : ℕ) := pref6 p j a k*endpointJet (a:D6 p) (z*u k)
  have hper (k : ℕ) (hk : k∈range (p-1)) : z^2*unitNorm (p^6) p j a k=A*terms k := by
    dsimp only [terms,A,z,u]
    rw [normalized_unit6 (by omega) k (mem_range.mp hk),mul_assoc]
  have s := sum_congr rfl hper
  simp only [←mul_sum] at s
  have hz : z^6=0 := by dsimp [z]; rw [←Nat.cast_pow,ZMod.natCast_self]
  have jet : (∑ k ∈ range (p-1),terms k) = summedJet X (j:D6 p) a :=
    eval_unit_words z hz u (p-1) _ _
  have ex : summedJet X (j:D6 p) a=z^3*L := eval6 h7 ht _ _
  have hv : (z^3)^2=0 := by simpa only [←pow_mul] using hz
  have bh : z^3*A=z^3*(H j a:D6 p) := scaled_hat ha _ _ _ hv (choose6 h7 ht)
  rw [jet,ex] at s
  change _=z^3*(H j a:D6 p)*L
  linear_combination s+L*bh

theorem units6 {p : ℕ} [Fact p.Prime] (h7 : 7≤p) (ht : RawHarmonics p) {a j : ℕ} (ha : a<j) :
    (∑ r ∈ Ico 1 p,(W (p*j) (p*a+r):D6 p)) =
      (p:D6 p)^3*(-(K p:D6 p))*((3*(j:D6 p)-2)*(j:D6 p)^2*(H j a:D6 p))+
      (p:D6 p)^3*((p:D6 p)^2*(beta10 p:D6 p))*((j:D6 p)^2*unitQuint (j:D6 p) a*(H j a:D6 p)) := by
  rw [sum_Ico_eq_sum_range]
  have per (k : ℕ) (hk : k∈range (p-1)) : (W (p*j) (p*a+(1+k)):D6 p) =
      ((p:D6 p)*(j:D6 p))^2*unitNorm (p^6) p j a k := by
    rw [show p*a+(1+k)=p*a+k+1 by omega]
    exact unit_weight_exact 6 (by decide) (by omega) k (mem_range.mp hk)
  rw [sum_congr rfl per,←mul_sum]
  linear_combination (j:D6 p)^2*norm6 h7 ht ha

theorem raw_six {p : ℕ} [Fact p.Prime] (h7 : 7≤p) (ht : RawHarmonics p) {j : ℕ} (hj : 0<j) :
    (A108628 (p*j-1):D6 p)-(A108628 (j-1):D6 p) =
      -(p:D6 p)^3*(K p:D6 p)*(j:D6 p)^3*(aperyZetaTwo j:D6 p)+
      5*(p:D6 p)^5*(beta10 p:D6 p)*(j:D6 p)^5*((aperyZetaTwo j:D6 p)-4*(A108628 (j-1):D6 p)) := by
  have hv : ((p:D6 p)^3)^2=0 := by rw [←pow_mul,←Nat.cast_pow,ZMod.natCast_self]
  have h := raw_from_blocks (R:=D6 p) (Fact.out : p.Prime).pos hj
    ((p:D6 p)^3*(-(K p:D6 p))) ((p:D6 p)^3*((p:D6 p)^2*(beta10 p:D6 p)))
    (fun a ha => multiple_from_choose hj ha _ _ _ hv (choose6 h7 ht))
    (fun a ha => units6 h7 ht ha)
  linear_combination h

end A362728.HeightFour.Digits

end

/- heightfour.digits.Rows -/
section

open Finset
namespace A362728.HeightFour.Digits
open HeightThree.Digits

def gridMoment (p e m d : ℕ) : ZMod (p^e) :=
  ∑ a ∈ range m, ∑ i ∈ range (p-1), (rowInv p e a i)^d

theorem row_square_six {p : ℕ} [Fact p.Prime] (h7 : 7≤p) (ht : RawHarmonics p) (a : ℕ) :
    (p:D6 p)^2*(∑ i ∈ range (p-1),(rowInv p 6 a i)^2) =
    2*(p:D6 p)^3*(K p:D6 p)+(p:D6 p)^5*(beta10 p:D6 p)*(8+24*(a:D6 p)+24*(a:D6 p)^2) := by
  let z : D6 p := p
  let u := recip6 p
  have hz : z^6=0 := by dsimp [z]; rw [←Nat.cast_pow,ZMod.natCast_self]
  have per (k : ℕ) (hk : k∈range (p-1)) :
      z^2*(rowInv p 6 a k)^2=endpointJet (a:D6 p) (z*u k) := by
    let s : D6 p := (k:D6 p)+1
    let r := z*(a:D6 p)+s
    have ur : IsUnit r := row_unit (p:=p) (e:=6) (by decide) a (mem_range.mp hk)
    have inv : r^2*r⁻¹^2=1 := by rw [←mul_pow,ZMod.mul_inv_of_unit _ ur,one_pow]
    have ep := endpoint_relation z (a:D6 p) s (u k) hz (recip6_inv (mem_range.mp hk))
    apply (ur.pow 2).mul_left_cancel
    change r^2*(z^2*r⁻¹^2)=r^2*endpointJet (a:D6 p) (z*u k)
    linear_combination z^2*inv-ep
  have total := sum_congr rfl per
  rw [←mul_sum] at total
  have words := eval_unit_words z hz u (p-1) 0 (a:D6 p)
  simp only [prefixJet,zero_mul,mul_zero,zero_pow (by decide : 2≠0),zero_pow (by decide : 3≠0),
    sub_zero,add_zero,prod_const_one,one_mul] at words
  have val := eval6 h7 ht 0 (a:D6 p)
  change summedJet (scaledWord z u (p-1)) 0 (a:D6 p)=_ at val
  unfold unitQuint at val
  linear_combination total+words+val

theorem partial_square_six {p : ℕ} [Fact p.Prime] (h7 : 7≤p) (ht : RawHarmonics p) (m : ℕ) :
    (p:D6 p)^2*gridMoment p 6 m 2 =
    2*(p:D6 p)^3*(K p:D6 p)*m+8*(p:D6 p)^5*(beta10 p:D6 p)*(m:D6 p)^3 := by
  induction m with
  | zero => simp [gridMoment]
  | succ m ih =>
    unfold gridMoment at ih ⊢
    rw [sum_range_succ,Nat.cast_succ]
    linear_combination ih+row_square_six h7 ht m

theorem reduce_grid {p k d : ℕ} [Fact p.Prime] (hk : 0<k) (m n : ℕ) :
    reducePow p k d (gridMoment p (k+d) m n)=gridMoment p k m n := by
  simp only [gridMoment,map_sum]
  refine sum_congr rfl fun a _ => sum_congr rfl fun i hi => ?_
  rw [map_pow]
  let q := p*a+(i+1)
  have hu : ¬p∣q := by
    unfold q
    rw [Nat.dvd_add_right (Nat.dvd_mul_right _ _)]
    exact Nat.not_dvd_of_pos_of_lt (by omega) (by have := mem_range.mp hi; omega)
  have id' (e : ℕ) : rowInv p e a i=(q:ZMod (p^e))⁻¹ := by simp [rowInv,q,Nat.cast_add,Nat.cast_mul]
  rw [id',id',reduce_recip hk hu]

theorem deep_square {p s : ℕ} [Fact p.Prime] (h7 : 7≤p) (ht : RawHarmonics p) (hs : 0<s) :
    let R := ZMod (p^(6+2*s))
    ((p:R)^(s+1))^2*gridMoment p (6+2*s) (p^s) 2 =
      2*(p:R)^(3+3*s)*(K p:R) := by
  let R := ZMod (p^(6+2*s))
  let z : R := p
  have h := partial_square_six h7 ht (p^s)
  have hn : (p:D6 p)^(5+3*s)=0 := by
    rw [←Nat.add_sub_of_le (show 6≤5+3*s by omega),pow_add,←Nat.cast_pow p 6,ZMod.natCast_self,zero_mul]
  rw [Nat.cast_pow] at h
  have l : (p:D6 p)^2*gridMoment p 6 (p^s) 2=2*(p:D6 p)^(3+s)*(K p:D6 p) := by
    rw [pow_add] at hn ⊢
    rw [show 3*s=s*3 by omega,pow_mul] at hn
    linear_combination h+8*(beta10 p:D6 p)*hn
  have e := lift_pow (k:=6) (d:=2*s) (p:=p) (x:=z^2*gridMoment p (6+2*s) (p^s) 2)
    (y:=2*z^(3+s)*(K p:R)) (by simpa only [z,map_mul,map_pow,map_natCast,map_ofNat,reduce_grid (k:=6) (by decide)] using l)
  change (z^(s+1))^2*gridMoment p (6+2*s) (p^s) 2=2*z^(3+3*s)*(K p:R)
  have power : (z^(s+1))^2=z^(2*s)*z^2 := by
    calc _=z^((s+1)*2) := (pow_mul z _ _).symm
         _=z^(2*s+2) := congrArg (fun k : ℕ => z^k) (by omega)
         _=_ := pow_add _ _ _
  have power' : z^(3+3*s)=z^(2*s)*z^(3+s) :=
    (congrArg (fun k : ℕ => z^k) (by omega : 3+3*s=2*s+(3+s))).trans (pow_add _ _ _)
  rw [power,power']
  linear_combination e

end A362728.HeightFour.Digits

end

/- heightfour.digits.GroupChoose -/
section

open Finset
namespace A362728.HeightFour.Digits
namespace PrivDigitsGroupchoose
end PrivDigitsGroupchoose
open PrivDigitsGroupchoose
open HeightTwo.Binomial (block freeFact choose_cross shifted_cross)

private theorem PrivDigitsGroupchoose.group_primitive {R : Type*} [CommRing R] {p m : ℕ} {g : R} (hg : g^2=0)
    (hb : ∀ t : ℕ, (groupBlock p m t:R)=(groupBlock p m 0:R)*(1-3*g*((t:R)+(t:R)^2))) (t : ℕ) :
    (freeFact p (m*t):R)=(groupBlock p m 0:R)^t*(1-g*((t:R)^3-t)) := by
  induction t with
  | zero => simp [freeFact]
  | succ t ih =>
    have e : freeFact p (m*(t+1))=freeFact p (m*t)*groupBlock p m t := by
      rw [group_free p m (t+1),group_free p m t,prod_range_succ]
    rw [e,Nat.cast_mul,ih,hb t,pow_succ (groupBlock p m 0:R) t,Nat.cast_succ]
    ring_nf
    simp [hg]

private theorem PrivDigitsGroupchoose.group_cross {R : Type*} [CommRing R] {p m : ℕ} {g : R} (hg : g^2=0)
    (hu : IsUnit (groupBlock p m 0:R))
    (hb : ∀ t : ℕ, (groupBlock p m t:R)=(groupBlock p m 0:R)*(1-3*g*((t:R)+(t:R)^2)))
    (a b high low : ℕ) (cross : high*(freeFact p (m*a)*freeFact p (m*b))=low*freeFact p (m*(a+b))) :
    (high:R)=(low:R)*(1-3*g*(a:R)*b*((a:R)+b)) := by
  have h := congrArg (fun k : ℕ => (k:R)) cross
  simp only [Nat.cast_mul,group_primitive hg hb,Nat.cast_add] at h
  have e : (high:R)*(1-g*((a:R)^3-a))*(1-g*((b:R)^3-b))=
      (low:R)*(1-g*(((a:R)+b)^3-((a:R)+b))) := by
    apply (hu.pow (a+b)).mul_left_cancel
    rw [pow_add] at h ⊢
    linear_combination h
  have hg3 : g^3=0 := by rw [pow_succ,hg,zero_mul]
  linear_combination (norm := (ring_nf; simp [hg,hg3]))
    (1+g*((a:R)^3-a+(b:R)^3-b))*e

theorem choose_deep {p s : ℕ} [Fact p.Prime] (h7 : 7≤p) (ht : RawHarmonics p) (hs : 0<s) :
    let R := ZMod (p^(6+2*s))
    GroupChoose p (p^s) ((p:R)^(3+3*s)) (-(K p:R)) ((p:R)^(2+2*s)*(beta10 p:R)) := by
  let R := ZMod (p^(6+2*s))
  let z : R := p
  let m := p^s
  let v := z^(3+3*s)
  let G := v*(K p:R)
  let g := (3:R)⁻¹*G
  have hp : p.Prime := Fact.out
  have he : 0<6+2*s := by omega
  have nil (d : ℕ) (hd : 6+2*s≤d) : z^d=0 := van_power p _ d hd
  have hv : v^2=0 := by dsimp [v]; rw [←pow_mul]; exact nil _ (by omega)
  have hG : G^2=0 := by dsimp [G]; rw [mul_pow,hv,zero_mul]
  have hg : g^2=0 := by dsimp [g]; rw [mul_pow,hG,mul_zero]
  have u3 : IsUnit (3:R) := (ZMod.isUnit_natCast_iff_not_dvd_pow hp he).mpr
    (Nat.not_dvd_of_pos_of_lt (by decide : 0<3) (by omega : 3<p))
  have i3 := ZMod.mul_inv_of_unit _ u3
  have eg : 3*g=G := by dsimp [g]; linear_combination G*i3
  have hm : (m:R)=z^s := by simp [m,z]
  have hq : (z*(m:R))^4=0 := by
    rw [hm,←pow_succ',←pow_mul]; exact nil _ (by omega)
  have hsq : (z*(m:R))^2*moment m (p-1) (HeightThree.Digits.rowInv p (6+2*s)) 2=2*G := by
    rw [hm,←pow_succ']
    change (z^(s+1))^2*gridMoment p (6+2*s) (p^s) 2=2*(v*(K p:R))
    linear_combination deep_square h7 ht hs
  have hb (t : ℕ) : (groupBlock p m t:R)=(groupBlock p m 0:R)*(1-3*g*((t:R)+(t:R)^2)) := by
    rw [eg]
    exact groupBlock_eval h7 he m t G hq hG hsq
  have hu : IsUnit (groupBlock p m 0:R) := groupBlock_unit he m
  have hzero : v*z^(2+2*s)=0 := by dsimp [v];rw [←pow_add];exact nil _ (by omega)
  change GroupChoose p m v (-(K p:R)) (z^(2+2*s)*(beta10 p:R))
  intro a b
  have term : 1+v*correction (-(K p:R)) (z^(2+2*s)*(beta10 p:R)) (a:R) b =
      1-3*g*(a:R)*b*((a:R)+b) := by
    rw [eg]
    dsimp only [G,correction]
    linear_combination -2*(beta10 p:R)*(a:R)*b*((a:R)+b)*((a:R)^2+a*b+(b:R)^2)*hzero
  rw [term]
  have cross := choose_cross p (m*a) (m*b) hp.pos
  rw [←Nat.mul_add] at cross
  refine ⟨group_cross hg hu hb a b _ _ cross,?_⟩
  intro hpab
  have sm := shifted_cross p (m*a) (m*b) hp.pos
    (by rw [←Nat.mul_add];exact Nat.mul_pos (pow_pos hp.pos _) hpab)
  rw [←Nat.mul_add] at sm
  exact group_cross hg hu hb a b _ _ sm

end A362728.HeightFour.Digits

end

/- heightfour.digits.DeepUnits -/
section

open Finset
namespace A362728.HeightFour.Digits
open HeightTwo.Weights HeightThree.Digits

theorem deep_units {p j a s : ℕ} [Fact p.Prime] (hp : 7≤p) (ht : RawHarmonics p)
    (ha : a<j) (hs : p^s∣j) :
    let R := ZMod (p^(6+2*s))
    (∑ r ∈ Ico 1 p,(W (p*j) (p*a+r):R)) =
      (p:R)^3*(-(K p:R))*((3*(j:R)-2)*(j:R)^2*(H j a:R))+
      (p:R)^3*((p:R)^2*(beta10 p:R))*((j:R)^2*unitQuint (j:R) a*(H j a:R)) := by
  let R := ZMod (p^(6+2*s))
  let z : R := p
  let l := ∑ i ∈ range (p-1), unitNorm (p^(6+2*s)) p j a i
  let r : R := z^3*(H j a:R)*(-(K p:R)*(3*(j:R)-2)+z^2*(beta10 p:R)*unitQuint (j:R) a)
  have hl : reducePow p 6 (2*s) l=∑ i ∈ range (p-1),unitNorm (p^6) p j a i := by
    unfold l; rw [map_sum]
    exact sum_congr rfl fun i hi => reduce_norm (by decide) j a (mem_range.mp hi)
  have lift : z^(2*s)*(z^2*l)=z^(2*s)*r := by
    apply lift_pow
    simp only [r,z,map_mul,map_pow,map_natCast,map_add,map_sub,map_neg,map_ofNat,unitQuint,hl]
    exact norm6 hp ht ha
  have block : (∑ q ∈ Ico 1 p,(W (p*j) (p*a+q):R)) = (z*(j:R))^2*l := by
    rw [sum_Ico_eq_sum_range]
    have per (k : ℕ) (hk : k∈range (p-1)) : (W (p*j) (p*a+(1+k)):R) =
        (z*(j:R))^2*unitNorm (p^(6+2*s)) p j a k := by
      rw [show p*a+(1+k)=p*a+k+1 by omega]
      exact unit_weight_exact _ (by omega) (by omega) k (mem_range.mp hk)
    rw [sum_congr rfl per,←mul_sum]
  obtain ⟨t,eqt⟩ := hs
  have eqn : (j:R)=z^s*(t:R) := by rw [eqt,Nat.cast_mul,Nat.cast_pow]
  change _ = z^3*(-(K p:R))*((3*(j:R)-2)*(j:R)^2*(H j a:R))+
      z^3*(z^2*(beta10 p:R))*((j:R)^2*unitQuint (j:R) a*(H j a:R))
  rw [block]
  dsimp only [r] at lift
  have power : z^(2*s) = (z^s)^2 :=
    (congrArg (fun k : ℕ => z^k) (by omega : 2*s=s*2)).trans (pow_mul z s 2)
  rw [power] at lift
  rw [eqn] at lift ⊢
  linear_combination (t:R)^2*lift

end A362728.HeightFour.Digits

end

/- heightfour.digits.DeepRaw -/
section

open Finset OMA.S_oeis_a362728
namespace A362728.HeightFour.Digits
namespace PrivDigitsDeepraw
end PrivDigitsDeepraw
open PrivDigitsDeepraw
open HeightTwo.Weights

theorem choose_level {p : ℕ} [Fact p.Prime] (h7 : 7≤p) (ht : RawHarmonics p) (s : ℕ) :
    let R := ZMod (p^(6+2*s))
    GroupChoose p (p^s) ((p:R)^(3+3*s)) (-(K p:R)) ((p:R)^(2+2*s)*(beta10 p:R)) := by
  rcases s with _|s
  · simpa only [Nat.mul_zero,Nat.add_zero,pow_zero,GroupChoose,ChooseFactor,one_mul] using choose6 h7 ht
  · exact choose_deep h7 ht (by omega)

private def PrivDigitsDeepraw.F (R : Type*) [CommRing R] (p j a : ℕ) := factor ((p:R)^3) (-(K p:R)) ((p:R)^2*(beta10 p:R)) (j:R) a

private theorem PrivDigitsDeepraw.scale_factor (R : Type*) [CommRing R] (p t j a : ℕ) :
    F R p (p^t*j) (p^t*a) =
    factor ((p:R)^(3+3*t)) (-(K p:R)) ((p:R)^(2+2*t)*(beta10 p:R)) (j:R) a := by
  unfold F factor binQuint
  push_cast
  rw [pow_add,pow_add,show 3*t=t*3 by omega,show 2*t=t*2 by omega,pow_mul,pow_mul]
  ring

private theorem PrivDigitsDeepraw.nil_level (p t : ℕ) :
    ((p:ZMod (p^(6+2*t)))^(3+3*t))^2=0 := by
  exact (pow_mul _ _ _).symm.trans (van_power p (6+2*t) ((3+3*t)*2) (by omega))

private theorem PrivDigitsDeepraw.split_degree {p s a : ℕ} (h : ¬p^s∣a) :
    ∃ t d u : ℕ, s=t+d ∧ a=p^t*u ∧ ¬p∣u := by
  induction s with
  | zero => simp at h
  | succ s ih =>
    by_cases v : p^s∣a
    · obtain ⟨u,hu⟩ := v
      refine ⟨s,1,u,rfl,hu,?_⟩
      rintro ⟨b,hb⟩
      exact h ⟨b,by rw [hu,hb,pow_succ];ring⟩
    · obtain ⟨t,d,u,hs,ha,hu⟩ := ih v
      exact ⟨t,d+1,u,by omega,ha,hu⟩

private theorem PrivDigitsDeepraw.unit_case {p t d j a : ℕ} [Fact p.Prime] (h7 : 7≤p) (ht : RawHarmonics p)
    (hj : 0<j) (ha : a≤j) (ua : ¬p∣a) (hd : p^d∣j) :
    let R := ZMod (p^((6+2*t)+2*d))
    (W (p*(p^t*j)) (p*(p^t*a)):R) = (W (p^t*j) (p^t*a):R)*F R p (p^t*j) (p^t*a) := by
  let R := ZMod (p^((6+2*t)+2*d))
  let r := ZMod (p^(6+2*t))
  let f := F R p (p^t*j) (p^t*a)
  have hmap : reducePow p (6+2*t) (2*d) f=F r p (p^t*j) (p^t*a) := by
    simp only [f,F,factor,binQuint,map_add,map_sub,map_neg,map_mul,map_pow,map_natCast,map_one,map_ofNat]
  apply lift_stripped (k:=6+2*t) (s:=d) (by omega) (pow_pos (Fact.out : p.Prime).pos _) hj ha ua hd f
  rw [hmap,scale_factor]
  exact group_stripped hj ha (nil_level p t) (choose_level h7 ht t)

theorem deep_multiple {p s j a : ℕ} [Fact p.Prime] (h7 : 7≤p) (ht : RawHarmonics p)
    (hj : 0<j) (ha : a≤j) (hs : p^s∣j) :
    let R := ZMod (p^(6+2*s))
    (W (p*j) (p*a):R)=(W j a:R)+
      (p:R)^3*(-(K p:R))*((j:R)*a*(3*(j:R)-a)*(W j a:R))+
      (p:R)^3*((p:R)^2*(beta10 p:R))*(-2*binQuint (j:R) a*(W j a:R)) := by
  let R := ZMod (p^(6+2*s))
  dsimp only
  suffices eqn : (W (p*j) (p*a):R) = (W j a:R)*F R p j a by
    rw [eqn]; unfold F factor;ring
  have hp : p.Prime := Fact.out
  by_cases hA : p^s∣a
  · obtain ⟨b,rfl⟩ := hA
    obtain ⟨l,rfl⟩ := hs
    have hlea := Nat.le_of_mul_le_mul_left ha (pow_pos hp.pos s)
    have hpos : 0<l := Nat.pos_of_mul_pos_left hj
    rw [scale_factor]
    exact group_weight hpos hlea (nil_level p s) (choose_level h7 ht s)
  · obtain ⟨t,d,b,sd,ab,ub⟩ := split_degree hA
    subst s
    obtain ⟨l,hl⟩ := hs
    have eqj : j=p^t*(p^d*l) := by rw [hl,pow_add];ring
    have lez : b≤p^d*l := Nat.le_of_mul_le_mul_left (by simpa only [ab,eqj] using ha) (pow_pos hp.pos t)
    have pos : 0<p^d*l := Nat.pos_of_mul_pos_left (by simpa only [eqj] using hj)
    rw [eqj,ab]
    let claim (e : ℕ) := (W (p*(p^t*(p^d*l))) (p*(p^t*b)):ZMod (p^e))=
      (W (p^t*(p^d*l)) (p^t*b):ZMod (p^e))*F (ZMod (p^e)) p (p^t*(p^d*l)) (p^t*b)
    have h : claim ((6+2*t)+2*d) := unit_case (t:=t) h7 ht pos lez ub (dvd_mul_right _ _)
    change claim (6+2*(t+d))
    rwa [show 6+2*(t+d)=6+2*t+2*d by omega]

theorem raw_deep {p s j : ℕ} [Fact p.Prime] (h7 : 7≤p) (ht : RawHarmonics p)
    (hj : 0<j) (hs : p^s∣j) :
    let R := ZMod (p^(6+2*s))
    (A108628 (p*j-1):R)-(A108628 (j-1):R)=
      -(p:R)^3*(K p:R)*(j:R)^3*(aperyZetaTwo j:R)+
      5*(p:R)^5*(beta10 p:R)*(j:R)^5*((aperyZetaTwo j:R)-4*(A108628 (j-1):R)) := by
  let R := ZMod (p^(6+2*s))
  have e := raw_from_blocks (R:=R) (Fact.out : p.Prime).pos hj
    ((p:R)^3*(-(K p:R))) ((p:R)^3*((p:R)^2*(beta10 p:R)))
    (fun a ha => deep_multiple h7 ht hj ha hs)
    (fun a ha => deep_units h7 ht ha hs)
  linear_combination e

theorem raw_six_dvd {p j : ℕ} [Fact p.Prime] (h7 : 7≤p) (ht : RawHarmonics p) (hj : 0<j) :
    (p:ℤ)^6 ∣ (A108628 (p*j-1):ℤ)-A108628 (j-1)+(p:ℤ)^3*K p*j^3*aperyZetaTwo j-
    5*(p:ℤ)^5*beta10 p*j^5*((aperyZetaTwo j:ℤ)-4*A108628 (j-1)) := by
  have h := raw_six h7 ht hj
  rw [←Nat.cast_pow p 6]
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
  push_cast
  linear_combination h

theorem raw_large_dvd {p s j : ℕ} [Fact p.Prime] (h7 : 7≤p) (ht : RawHarmonics p) (hs : 0<s) (hj : 0<j) :
    (p:ℤ)^(6+2*s) ∣ (A108628 (p*(p^s*j)-1):ℤ)-A108628 (p^s*j-1)+
      (p:ℤ)^(3+3*s)*K p*j^3*aperyZetaTwo (p^s*j) := by
  let R := ZMod (p^(6+2*s))
  let z : R := p
  have hn : z^(5+5*s)=0 := van_power p _ _ (by omega)
  have h := raw_deep h7 ht (Nat.mul_pos (pow_pos (Fact.out : p.Prime).pos s) hj) (dvd_mul_right (p^s) j)
  change _-_ = -z^3*(K p:R)*((p^s*j:ℕ):R)^3*(aperyZetaTwo (p^s*j):R)+
    5*z^5*(beta10 p:R)*((p^s*j:ℕ):R)^5*
      ((aperyZetaTwo (p^s*j):R)-4*(A108628 (p^s*j-1):R)) at h
  have e : ((p^s*j:ℕ):R)=z^s*(j:R) := by rw [Nat.cast_mul,Nat.cast_pow]
  rw [e] at h
  rw [←Nat.cast_pow p (6+2*s)]
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
  push_cast at h ⊢
  change _-_+z^(3+3*s)*(K p:R)*(j:R)^3*(aperyZetaTwo (p^s*j):R)=0
  rw [layer_power z 3 s]
  rw [layer_power z 5 s] at hn
  linear_combination h+5*(beta10 p:R)*(j:R)^5*
    ((aperyZetaTwo (p^s*j):R)-4*(A108628 (p^s*j-1):R))*hn

end A362728.HeightFour.Digits

end

/- heightfour.Normalized -/
section

open OMA.S_oeis_a362728 A362728.HeightTwo A362728.HeightTwo.Terminating A362728.HeightTwo.Blocks
open A362728.HeightThree.Pair A362728.HeightFour.Digits
namespace A362728.HeightFour
namespace PrivHeightfourNormalized
end PrivHeightfourNormalized
open PrivHeightfourNormalized

private abbrev PrivHeightfourNormalized.R (p : ℕ) := Residue4 p

theorem normalized_mixed {p : ℕ} [pp : Fact p.Prime] (h7 : 7≤p) (ht : RawHarmonics p) (m : ℕ) :
    5*(2*(p:R p)^3*conv (p*m) (digitF4 h7) (digitI4 h7)+
       2*(p:R p)^2*conv (p*(p*m)) (digitF4 h7) (digitJ4 h7)+
       2*(p:R p)*conv (p*(p*(p*m))) (digitF4 h7) (digitG4 h7)) =
       (p:R p)*(K p:R p)*U (R p) (p*(p*(p*m))) -
       5*(p:R p)^3*(beta10 p:R p)*(3*weightedU (R p) (p*(p*(p*m)))+U (R p) (p*(p*(p*m)))) := by
  apply four_mixed
  · intro j hj
    have jp : 0<j := by by_contra! h; exact hj (by simp [Nat.eq_zero_of_le_zero h])
    let z : ℤ := (K p:ℤ)*j^2*aperyZetaTwo j -
      5*(p:ℤ)^2*(beta10 p:ℤ)*j^4*((aperyZetaTwo j:ℤ)-4*A108628 (j-1))
    have h := raw_six_dvd h7 ht jp
    have d : (p:ℤ)^6 ∣ (Bridge.rawC (p*j):ℤ)-Bridge.rawC j+(p:ℤ)^3*j*z := by
      convert h using 1
      unfold Bridge.rawC z
      ring
    have v := Lift.g_unit h7 j hj z d
    simp only [z,pow_one,Int.cast_sub,Int.cast_mul,Int.cast_pow,Int.cast_natCast,Int.cast_ofNat] at v
    dsimp only [B,raw]
    linear_combination v
  · intro j hj
    have jp : 0<j := by by_contra! h; exact hj (by simp [Nat.eq_zero_of_le_zero h])
    let z : ℤ := (K p:ℤ)*j^2*aperyZetaTwo (p*j)
    have h := raw_large_dvd (s:=1) h7 ht (by decide) jp
    have d : (p:ℤ)^8 ∣ (Bridge.rawC (p*(p*j)):ℤ)-Bridge.rawC (p*j)+(p:ℤ)^6*j*z := by
      convert h using 1
      simp only [Bridge.rawC,z,pow_one]
      ring
    have v := Lift.j_unit h7 j hj z d
    simp only [z,Int.cast_mul,Int.cast_pow,Int.cast_natCast] at v
    dsimp only [B]
    linear_combination v-(p:R p)*(K p:R p)*(j:R p)^2*apery_scale_four_weighted pp.out h7 j
  · intro j hj
    have jp : 0<j := by by_contra! h; exact hj (by simp [Nat.eq_zero_of_le_zero h])
    let z : ℤ := (K p:ℤ)*j^2*aperyZetaTwo (p*(p*j))
    have h := raw_large_dvd (s:=2) h7 ht (by decide) jp
    have d : (p:ℤ)^10 ∣ (Bridge.rawC (p*(p*(p*j))):ℤ)-Bridge.rawC (p*(p*j))+(p:ℤ)^9*j*z := by
      convert h using 1
      simp only [Bridge.rawC,z,pow_two,Nat.mul_assoc]
      ring
    have v := Lift.i_unit h7 j hj z d
    simp only [z,Int.cast_mul,Int.cast_pow,Int.cast_natCast] at v
    dsimp only [B]
    linear_combination v-(p:R p)^2*(K p:R p)*(j:R p)^2*
      (apery_scale_four_weighted pp.out h7 (p*j)+apery_scale_four_weighted pp.out h7 j)

end A362728.HeightFour

end

/- heightfour.EndJets -/
section

open Finset A362728.HeightThree A362728.HeightThree.Shift
open A362728.HeightFour.Digits A362728.HeightFour.Expansion
namespace A362728.HeightFour.Endpoints
namespace PrivHeightfourEndjets
end PrivHeightfourEndjets
open PrivHeightfourEndjets

inductive Family where | baseUpper | baseLower | shiftUpper | shiftLower | twoFirst | twoSecond
  deriving DecidableEq

def polynomial {R : Type*} [CommRing R] (x : R) : List ℤ → R
  | [] => 0
  | a::xs => a+x*polynomial x xs

def Family.a : Family → ℤ
  | .baseUpper => 0
  | .baseLower => 0
  | .shiftUpper => -2
  | .shiftLower => -2
  | .twoFirst => 0
  | .twoSecond => 0

def Family.b : Family → ℤ
  | .baseUpper => 1
  | .baseLower => 1
  | .shiftUpper => -1
  | .shiftLower => -1
  | .twoFirst => 2
  | .twoSecond => 2

def Family.offset : Family → ℤ
  | .baseUpper => 0
  | .baseLower => 0
  | .shiftUpper => 0
  | .shiftLower => 0
  | .twoFirst => 0
  | .twoSecond => 1

def Family.r : Family → ℤ
  | .baseUpper => 1
  | .baseLower => 0
  | .shiftUpper => 1
  | .shiftLower => 0
  | .twoFirst => 4
  | .twoSecond => 4

def Family.t : Family → ℤ
  | .baseUpper => 0
  | .baseLower => 1
  | .shiftUpper => 0
  | .shiftLower => 1
  | .twoFirst => 8
  | .twoSecond => 8

def Family.e : Family → ℤ
  | .baseUpper => 2
  | .baseLower => 0
  | .shiftUpper => 0
  | .shiftLower => 0
  | .twoFirst => 8
  | .twoSecond => 8

def Family.den : Family → List ℤ
  | .baseUpper => [1,0,0,0]
  | .baseLower => [1,0,0,0]
  | .shiftUpper => [1,0,4,0]
  | .shiftLower => [1,0,4,0]
  | .twoFirst => [1,0,0,0]
  | .twoSecond => [1,3,3,1]

def Family.numL : Family → List ℤ
  | .baseUpper => [0,-1,-1,1]
  | .baseLower => [0,-1,-1,1]
  | .shiftUpper => [0,1,-9,3]
  | .shiftLower => [0,1,-9,3]
  | .twoFirst => [0,-2,-4,8]
  | .twoSecond => [0,-2,-8,2]

def Family.numD : Family → List ℤ
  | .baseUpper => [0,-2,-1,3]
  | .baseLower => [0,1,-2,1]
  | .shiftUpper => [0,0,-3,3]
  | .shiftLower => [0,-1,-2,3]
  | .twoFirst => [0,0,-80,160]
  | .twoSecond => [0,0,-80,80]

def Family.L {R : Type*} [CommRing R] : Family → ℕ → R
  | .baseUpper => coeff5 (-1) (-1) 1 0 0
  | .baseLower => coeff5 (-1) (-1) 1 0 0
  | .shiftUpper => coeff5 1 (-9) (-1) 36 4
  | .shiftLower => coeff5 1 (-9) (-1) 36 4
  | .twoFirst => coeff5 (-2) (-4) 8 0 0
  | .twoSecond => coeff5 (-2) (-2) 14 (-34) 62

def Family.D {R : Type*} [CommRing R] : Family → ℕ → R
  | .baseUpper => coeff5 (-2) (-1) 3 0 0
  | .baseLower => coeff5 1 (-2) 1 0 0
  | .shiftUpper => coeff5 0 (-3) 3 12 (-12)
  | .shiftLower => coeff5 (-1) (-2) 7 8 (-28)
  | .twoFirst => coeff5 0 (-80) 160 0 0
  | .twoSecond => coeff5 0 (-80) 320 (-720) 1280

private theorem PrivHeightfourEndjets.poly_agrees {R : Type*} [CommRing R] {q : ℚ} {x : R}
    (h : Residue.agrees q x) (xs : List ℤ) :
    Residue.agrees (polynomial q xs) (polynomial x xs) := by
  induction xs with
  | nil => exact Residue.zero
  | cons a xs ih => exact Residue.add (Residue.integer a) (Residue.mul h ih)

private theorem PrivHeightfourEndjets.quotient {R : Type*} [CommRing R] {q d : ℚ} {Q D y : R}
    (hq : Residue.agrees q Q) (hd : Residue.agrees d D) (h0 : d≠0) (hu : IsUnit D)
    (hy : y*D=Q) : Residue.agrees (q/d) y := by
  obtain ⟨v,hv⟩ := isUnit_iff_exists_inv.mp hu
  have h := Residue.mul hq (Residue.inverse hd h0 hv)
  rw [show Q*v=y by rw [←hy,mul_assoc,hv,mul_one]] at h
  exact div_eq_mul_inv q d ▸ h

private theorem PrivHeightfourEndjets.jet_polynomial {R : Type*} [CommRing R] (q : Family) (x : R) (hx : x^6=0) :
    jet q.L x * polynomial x q.den=polynomial x q.numL ∧
    jet q.D x * polynomial x q.den=polynomial x q.numD := by
  have zn (k : ℕ) (hk : 6≤k) : x^k=0 := by rw [←Nat.add_sub_of_le hk,pow_add,hx,zero_mul]
  cases q <;> constructor <;>
    norm_num [jet,Family.L,Family.D,Family.den,Family.numL,Family.numD,coeff5,polynomial] <;>
    ring_nf <;> simp [hx,zn 7 (by decide),zn 8 (by decide)]

def localL (q : Family) (P k : ℚ) := lrat (q.b*P) (q.a*P) (q.offset*P+k)
def localD (q : Family) (P k : ℚ) :=
  q.r*frat (q.b*P) (q.a*P) (q.offset*P+k)+q.t*grat (q.b*P) (q.a*P) (q.offset*P+k)+
    q.e*(localL q P k-1)

private theorem PrivHeightfourEndjets.local_eq (q : Family) (P k : ℚ) (hp : 0<P) (hk : 0<k) :
    localL q P k=1+polynomial (P/k) q.numL / polynomial (P/k) q.den ∧
    localD q P k=polynomial (P/k) q.numD / polynomial (P/k) q.den := by
  cases q <;> constructor <;>
    norm_num [localL,localD,lrat,frat,grat,Family.a,Family.b,Family.offset,Family.r,Family.t,Family.e,
      Family.numL,Family.numD,Family.den,polynomial] <;>
    field_simp <;> (ring_nf; try simp)

private theorem PrivHeightfourEndjets.local_agrees {p : ℕ} [pp : Fact p.Prime] (q : Family) (i : ℕ) (hi : i<p-1) :
    Residue.agrees (localL q p (i+1)) (1+jet q.L ((p:D6 p)*recip6 p i)) ∧
    Residue.agrees (localD q p (i+1)) (jet q.D ((p:D6 p)*recip6 p i)) := by
  let x : D6 p := p*recip6 p i
  let y : ℚ := p/(i+1)
  have hx : x^6=0 := by dsimp [x]; rw [mul_pow,←Nat.cast_pow,ZMod.natCast_self,zero_mul]
  have hy : 0<y := div_pos (by exact_mod_cast pp.out.pos) (by positivity)
  have ha : Residue.agrees y x := by
    rw [show y=(p:ℚ)*((i:ℚ)+1)⁻¹ by rfl]
    exact Residue.mul (Residue.nat p) (Residue.inverse (Residue.add (Residue.nat i) Residue.one)
      (by positivity) (recip6_inv hi))
  have hq : polynomial y q.den ≠ 0 := by
    cases q <;> norm_num [Family.den,polynomial] <;> positivity
  have hu : IsUnit (polynomial x q.den) := by
    have nil (z : D6 p) : IsNilpotent (x*z) := ⟨6,by rw [mul_pow,hx,zero_mul]⟩
    cases q <;> simp only [Family.den,polynomial,Int.cast_zero,Int.cast_one,zero_add,mul_zero,add_zero]
    all_goals first | exact isUnit_one | apply (nil _).isUnit_one_add
  have j := jet_polynomial q x hx
  obtain ⟨hl,he⟩ := local_eq q p (i+1) (by exact_mod_cast pp.out.pos) (by positivity)
  rw [hl,he]
  exact ⟨Residue.add Residue.one (quotient (poly_agrees ha _) (poly_agrees ha _) hq hu j.1),
    quotient (poly_agrees ha _) (poly_agrees ha _) hq hu j.2⟩

def terms (q : Family) (p : ℕ) : ℚ := ∑ i ∈ range (p-1),
  (∏ j ∈ range i,localL q p (j+1))*localD q p (i+1)

def wordValue (q : Family) (p : ℕ) : D6 p := evalWords (p:D6 p) (recip6 p) q.L q.D (p-1)

theorem terms_agree {p : ℕ} [Fact p.Prime] (q : Family) :
    Residue.agrees (terms q p) (wordValue q p) := by
  rw [wordValue,←sum_expansion _ (by rw [←Nat.cast_pow,ZMod.natCast_self])]
  apply Residue.sum
  intro i hi
  apply Residue.mul
  · apply Residue.prod
    intro j hj
    exact (local_agrees q j (lt_trans (mem_range.mp hj) (mem_range.mp hi))).1
  · exact (local_agrees q i (mem_range.mp hi)).2

theorem pref_agrees {p : ℕ} [Fact p.Prime] (q : Family) :
    Residue.agrees (∏ i ∈ range (p-1), localL q p (i+1))
      (1+evalWords (p:D6 p) (recip6 p) q.L q.L (p-1)) := by
  rw [←prod_expansion _ (by rw [←Nat.cast_pow,ZMod.natCast_self])]
  exact Residue.prod _ _ _ fun i hi => (local_agrees q i (mem_range.mp hi)).1

end A362728.HeightFour.Endpoints

end

/- heightfour.apery.WordAlgebra -/
section

open Finset A362728.HeightThree.Expansion
namespace A362728.HeightFour.Harmonic
variable {R : Type*} [CommRing R]

theorem word_nil (u : ℕ → R) (n : ℕ) : word u [] n=1 := rfl

theorem word_congr (u v : ℕ → R) (w : List ℕ) (n : ℕ) (h : ∀ i<n, u i=v i) :
    word u w n=word v w n := by
  induction w generalizing n with
  | nil => rfl
  | cons d w ih =>
    unfold word
    refine sum_congr rfl fun i hi => ?_
    rw [h _ (mem_range.mp hi),ih i (fun j hj => h j (by have := mem_range.mp hi; omega))]

theorem word_front (u : ℕ → R) (w : List ℕ) (d n : ℕ) :
    word u (w++[d]) (n+1) =
      word (fun i => u (i+1)) (w++[d]) n + u 0^d * word (fun i => u (i+1)) w n := by
  induction w generalizing n with
  | nil =>
    change (∑ k ∈ range (n+1), (u k)^d*1) = (∑ k ∈ range n,(u (k+1))^d*1)+u 0^d*1
    exact sum_range_succ' _ _
  | cons j w ih =>
    simp only [List.cons_append,word]
    rw [sum_range_succ']
    have he (k : ℕ) : (u (k+1))^j * word u (w++[d]) (k+1) =
        (u (k+1))^j * word (fun i => u (i+1)) (w++[d]) k +
        u 0^d * ((u (k+1))^j*word (fun i => u (i+1)) w k) := by rw [ih]; ring
    have h0 : word u (w++[d]) 0=0 := by cases w <;> simp [word]
    simp_rw [he,sum_add_distrib,←mul_sum]
    rw [h0,mul_zero,add_zero]

theorem word_reverse (u : ℕ → R) (w : List ℕ) (n : ℕ) :
    word u w n=word (fun i => u (n-1-i)) w.reverse n := by
  induction n generalizing w with
  | zero => cases w with
            | nil => rfl
            | cons d w =>
                simp only [List.reverse_cons,word,range_zero,sum_empty]
                cases hw : w.reverse <;> simp [word]
  | succ n ih =>
    cases w with
    | nil => rfl
    | cons d w =>
      rw [word_step,List.reverse_cons,word_front]
      have h (v : List ℕ) : word (fun i => u (n+1-1-(i+1))) v n = word (fun i => u (n-1-i)) v n := by
        apply word_congr
        intro i _
        congr 1
        omega
      rw [h,h,←ih w,←List.reverse_cons,←ih (d::w)]
      simp

theorem word_ringMap {S : Type*} [CommRing S] (f : R →+* S) (u : ℕ → R) (v : ℕ → S)
    (w : List ℕ) (n : ℕ) (h : ∀ i<n, f (u i)=v i) : f (word u w n)=word v w n := by
  induction w generalizing n with
  | nil => exact f.map_one
  | cons d w ih =>
    simp only [word,map_sum,map_mul,map_pow]
    exact sum_congr rfl fun i hi => by
      rw [h _ (mem_range.mp hi),ih i (fun j hj => h j (by have := mem_range.mp hi;omega))]

end A362728.HeightFour.Harmonic

end

/- heightfour.apery.Reflection -/
section

open Finset A362728.HeightThree.Expansion
namespace A362728.HeightFour.Harmonic
variable {R : Type*} [CommRing R]

theorem nil_power (z : R) (hz : z^6=0) (k : ℕ) (hk : 6≤k) : z^k=0 := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [pow_add,hz,zero_mul]

theorem pair_series (z a b : R) (hz : z^6=0) (he : a+b=z*a*b) :
    z*b = -(z*a)-(z*a)^2-(z*a)^3-(z*a)^4-(z*a)^5 := by
  linear_combination (z+z^2*a+z^3*a^2+z^4*a^3+z^5*a^4)*he + a^5*b*hz

theorem rexp_1 (z : R) (hz : z^6=0) (u v : ℕ → R) (N : ℕ)
    (hv : ∀ i<N, u i+v i=z*u i*v i) (n : ℕ) (hn : n≤N) :
    (z^1*word v [1] n) = (-1)*(z^1*word u [1] n) + (-1)*(z^2*word u [2] n) + (-1)*(z^3*word u [3] n) + (-1)*(z^4*word u [4] n) + (-1)*(z^5*word u [5] n) := by
  induction n with
  | zero => simp [word]
  | succ n ih =>
    calc
      _ = (z^1*word v [1] n) + (z*v n)^1*1 := by
        rw [word_step]; rw [word_nil];  ring
      _ = _ := by
        rw [ih (by omega),pair_series z _ _ hz (hv n (by omega))]
        simp only [word_step,word_nil]
        ring_nf

theorem rexp_2 (z : R) (hz : z^6=0) (u v : ℕ → R) (N : ℕ)
    (hv : ∀ i<N, u i+v i=z*u i*v i) (n : ℕ) (hn : n≤N) :
    (z^2*word v [2] n) = (z^2*word u [2] n) + (2)*(z^3*word u [3] n) + (3)*(z^4*word u [4] n) + (4)*(z^5*word u [5] n) := by
  induction n with
  | zero => simp [word]
  | succ n ih =>
    calc
      _ = (z^2*word v [2] n) + (z*v n)^2*1 := by
        rw [word_step]; rw [word_nil];  ring
      _ = _ := by
        rw [ih (by omega),pair_series z _ _ hz (hv n (by omega))]
        simp only [word_step,word_nil]
        ring_nf; simp (disch := decide) [nil_power z hz]

theorem rexp_3 (z : R) (hz : z^6=0) (u v : ℕ → R) (N : ℕ)
    (hv : ∀ i<N, u i+v i=z*u i*v i) (n : ℕ) (hn : n≤N) :
    (z^3*word v [3] n) = (-1)*(z^3*word u [3] n) + (-3)*(z^4*word u [4] n) + (-6)*(z^5*word u [5] n) := by
  induction n with
  | zero => simp [word]
  | succ n ih =>
    calc
      _ = (z^3*word v [3] n) + (z*v n)^3*1 := by
        rw [word_step]; rw [word_nil];  ring
      _ = _ := by
        rw [ih (by omega),pair_series z _ _ hz (hv n (by omega))]
        simp only [word_step,word_nil]
        ring_nf; simp (disch := decide) [nil_power z hz]

theorem rexp_11 (z : R) (hz : z^6=0) (u v : ℕ → R) (N : ℕ)
    (hv : ∀ i<N, u i+v i=z*u i*v i) (n : ℕ) (hn : n≤N) :
    (z^2*word v [1,1] n) = (z^2*word u [1,1] n) + (z^3*word u [2,1] n) + (z^3*word u [1,2] n) + (z^4*word u [3,1] n) + (z^4*word u [2,2] n) + (z^4*word u [1,3] n) + (z^5*word u [4,1] n) + (z^5*word u [3,2] n) + (z^5*word u [2,3] n) + (z^5*word u [1,4] n) := by
  induction n with
  | zero => simp [word]
  | succ n ih =>
    calc
      _ = (z^2*word v [1,1] n) + (z*v n)^1*(z^1*word v [1] n) := by
        rw [word_step];  ring
      _ = _ := by
        rw [ih (by omega),pair_series z _ _ hz (hv n (by omega)), rexp_1 z hz u v N hv n (by omega)]
        simp only [word_step]
        ring_nf; simp (disch := decide) [nil_power z hz]

theorem rexp_12 (z : R) (hz : z^6=0) (u v : ℕ → R) (N : ℕ)
    (hv : ∀ i<N, u i+v i=z*u i*v i) (n : ℕ) (hn : n≤N) :
    (z^3*word v [2,1] n) = (-1)*(z^3*word u [2,1] n) + (-2)*(z^4*word u [3,1] n) + (-1)*(z^4*word u [2,2] n) + (-3)*(z^5*word u [4,1] n) + (-2)*(z^5*word u [3,2] n) + (-1)*(z^5*word u [2,3] n) := by
  induction n with
  | zero => simp [word]
  | succ n ih =>
    calc
      _ = (z^3*word v [2,1] n) + (z*v n)^2*(z^1*word v [1] n) := by
        rw [word_step];  ring
      _ = _ := by
        rw [ih (by omega),pair_series z _ _ hz (hv n (by omega)), rexp_1 z hz u v N hv n (by omega)]
        simp only [word_step]
        ring_nf; simp (disch := decide) [nil_power z hz]

theorem rexp_21 (z : R) (hz : z^6=0) (u v : ℕ → R) (N : ℕ)
    (hv : ∀ i<N, u i+v i=z*u i*v i) (n : ℕ) (hn : n≤N) :
    (z^3*word v [1,2] n) = (-1)*(z^3*word u [1,2] n) + (-1)*(z^4*word u [2,2] n) + (-2)*(z^4*word u [1,3] n) + (-1)*(z^5*word u [3,2] n) + (-2)*(z^5*word u [2,3] n) + (-3)*(z^5*word u [1,4] n) := by
  induction n with
  | zero => simp [word]
  | succ n ih =>
    calc
      _ = (z^3*word v [1,2] n) + (z*v n)^1*(z^2*word v [2] n) := by
        rw [word_step];  ring
      _ = _ := by
        rw [ih (by omega),pair_series z _ _ hz (hv n (by omega)), rexp_2 z hz u v N hv n (by omega)]
        simp only [word_step]
        ring_nf; simp (disch := decide) [nil_power z hz]

theorem rexp_22 (z : R) (hz : z^6=0) (u v : ℕ → R) (N : ℕ)
    (hv : ∀ i<N, u i+v i=z*u i*v i) (n : ℕ) (hn : n≤N) :
    (z^4*word v [2,2] n) = (z^4*word u [2,2] n) + (2)*(z^5*word u [3,2] n) + (2)*(z^5*word u [2,3] n) := by
  induction n with
  | zero => simp [word]
  | succ n ih =>
    calc
      _ = (z^4*word v [2,2] n) + (z*v n)^2*(z^2*word v [2] n) := by
        rw [word_step];  ring
      _ = _ := by
        rw [ih (by omega),pair_series z _ _ hz (hv n (by omega)), rexp_2 z hz u v N hv n (by omega)]
        simp only [word_step]
        ring_nf; simp (disch := decide) [nil_power z hz]

theorem rexp_31 (z : R) (hz : z^6=0) (u v : ℕ → R) (N : ℕ)
    (hv : ∀ i<N, u i+v i=z*u i*v i) (n : ℕ) (hn : n≤N) :
    (z^4*word v [1,3] n) = (z^4*word u [1,3] n) + (z^5*word u [2,3] n) + (3)*(z^5*word u [1,4] n) := by
  induction n with
  | zero => simp [word]
  | succ n ih =>
    calc
      _ = (z^4*word v [1,3] n) + (z*v n)^1*(z^3*word v [3] n) := by
        rw [word_step];  ring
      _ = _ := by
        rw [ih (by omega),pair_series z _ _ hz (hv n (by omega)), rexp_3 z hz u v N hv n (by omega)]
        simp only [word_step]
        ring_nf; simp (disch := decide) [nil_power z hz]

theorem rexp_111 (z : R) (hz : z^6=0) (u v : ℕ → R) (N : ℕ)
    (hv : ∀ i<N, u i+v i=z*u i*v i) (n : ℕ) (hn : n≤N) :
    (z^3*word v [1,1,1] n) = (-1)*(z^3*word u [1,1,1] n) + (-1)*(z^4*word u [2,1,1] n) + (-1)*(z^4*word u [1,2,1] n) + (-1)*(z^4*word u [1,1,2] n) + (-1)*(z^5*word u [3,1,1] n) + (-1)*(z^5*word u [2,2,1] n) + (-1)*(z^5*word u [1,3,1] n) + (-1)*(z^5*word u [2,1,2] n) + (-1)*(z^5*word u [1,2,2] n) + (-1)*(z^5*word u [1,1,3] n) := by
  induction n with
  | zero => simp [word]
  | succ n ih =>
    calc
      _ = (z^3*word v [1,1,1] n) + (z*v n)^1*(z^2*word v [1,1] n) := by
        rw [word_step];  ring
      _ = _ := by
        rw [ih (by omega),pair_series z _ _ hz (hv n (by omega)), rexp_11 z hz u v N hv n (by omega)]
        simp only [word_step]
        ring_nf; simp (disch := decide) [nil_power z hz]

theorem rexp_112 (z : R) (hz : z^6=0) (u v : ℕ → R) (N : ℕ)
    (hv : ∀ i<N, u i+v i=z*u i*v i) (n : ℕ) (hn : n≤N) :
    (z^4*word v [2,1,1] n) = (z^4*word u [2,1,1] n) + (2)*(z^5*word u [3,1,1] n) + (z^5*word u [2,2,1] n) + (z^5*word u [2,1,2] n) := by
  induction n with
  | zero => simp [word]
  | succ n ih =>
    calc
      _ = (z^4*word v [2,1,1] n) + (z*v n)^2*(z^2*word v [1,1] n) := by
        rw [word_step];  ring
      _ = _ := by
        rw [ih (by omega),pair_series z _ _ hz (hv n (by omega)), rexp_11 z hz u v N hv n (by omega)]
        simp only [word_step]
        ring_nf; simp (disch := decide) [nil_power z hz]

theorem rexp_121 (z : R) (hz : z^6=0) (u v : ℕ → R) (N : ℕ)
    (hv : ∀ i<N, u i+v i=z*u i*v i) (n : ℕ) (hn : n≤N) :
    (z^4*word v [1,2,1] n) = (z^4*word u [1,2,1] n) + (z^5*word u [2,2,1] n) + (2)*(z^5*word u [1,3,1] n) + (z^5*word u [1,2,2] n) := by
  induction n with
  | zero => simp [word]
  | succ n ih =>
    calc
      _ = (z^4*word v [1,2,1] n) + (z*v n)^1*(z^3*word v [2,1] n) := by
        rw [word_step];  ring
      _ = _ := by
        rw [ih (by omega),pair_series z _ _ hz (hv n (by omega)), rexp_12 z hz u v N hv n (by omega)]
        simp only [word_step]
        ring_nf; simp (disch := decide) [nil_power z hz]

theorem rexp_211 (z : R) (hz : z^6=0) (u v : ℕ → R) (N : ℕ)
    (hv : ∀ i<N, u i+v i=z*u i*v i) (n : ℕ) (hn : n≤N) :
    (z^4*word v [1,1,2] n) = (z^4*word u [1,1,2] n) + (z^5*word u [2,1,2] n) + (z^5*word u [1,2,2] n) + (2)*(z^5*word u [1,1,3] n) := by
  induction n with
  | zero => simp [word]
  | succ n ih =>
    calc
      _ = (z^4*word v [1,1,2] n) + (z*v n)^1*(z^3*word v [1,2] n) := by
        rw [word_step];  ring
      _ = _ := by
        rw [ih (by omega),pair_series z _ _ hz (hv n (by omega)), rexp_21 z hz u v N hv n (by omega)]
        simp only [word_step]
        ring_nf; simp (disch := decide) [nil_power z hz]

theorem rexp_221 (z : R) (hz : z^6=0) (u v : ℕ → R) (N : ℕ)
    (hv : ∀ i<N, u i+v i=z*u i*v i) (n : ℕ) (hn : n≤N) :
    (z^5*word v [1,2,2] n) = (-1)*(z^5*word u [1,2,2] n) := by
  induction n with
  | zero => simp [word]
  | succ n ih =>
    calc
      _ = (z^5*word v [1,2,2] n) + (z*v n)^1*(z^4*word v [2,2] n) := by
        rw [word_step];  ring
      _ = _ := by
        rw [ih (by omega),pair_series z _ _ hz (hv n (by omega)), rexp_22 z hz u v N hv n (by omega)]
        simp only [word_step]
        ring_nf; simp (disch := decide) [nil_power z hz]

theorem rexp_311 (z : R) (hz : z^6=0) (u v : ℕ → R) (N : ℕ)
    (hv : ∀ i<N, u i+v i=z*u i*v i) (n : ℕ) (hn : n≤N) :
    (z^5*word v [1,1,3] n) = (-1)*(z^5*word u [1,1,3] n) := by
  induction n with
  | zero => simp [word]
  | succ n ih =>
    calc
      _ = (z^5*word v [1,1,3] n) + (z*v n)^1*(z^4*word v [1,3] n) := by
        rw [word_step];  ring
      _ = _ := by
        rw [ih (by omega),pair_series z _ _ hz (hv n (by omega)), rexp_31 z hz u v N hv n (by omega)]
        simp only [word_step]
        ring_nf; simp (disch := decide) [nil_power z hz]

theorem rexp_1111 (z : R) (hz : z^6=0) (u v : ℕ → R) (N : ℕ)
    (hv : ∀ i<N, u i+v i=z*u i*v i) (n : ℕ) (hn : n≤N) :
    (z^4*word v [1,1,1,1] n) = (z^4*word u [1,1,1,1] n) + (z^5*word u [2,1,1,1] n) + (z^5*word u [1,2,1,1] n) + (z^5*word u [1,1,2,1] n) + (z^5*word u [1,1,1,2] n) := by
  induction n with
  | zero => simp [word]
  | succ n ih =>
    calc
      _ = (z^4*word v [1,1,1,1] n) + (z*v n)^1*(z^3*word v [1,1,1] n) := by
        rw [word_step];  ring
      _ = _ := by
        rw [ih (by omega),pair_series z _ _ hz (hv n (by omega)), rexp_111 z hz u v N hv n (by omega)]
        simp only [word_step]
        ring_nf; simp (disch := decide) [nil_power z hz]

theorem rexp_2111 (z : R) (hz : z^6=0) (u v : ℕ → R) (N : ℕ)
    (hv : ∀ i<N, u i+v i=z*u i*v i) (n : ℕ) (hn : n≤N) :
    (z^5*word v [1,1,1,2] n) = (-1)*(z^5*word u [1,1,1,2] n) := by
  induction n with
  | zero => simp [word]
  | succ n ih =>
    calc
      _ = (z^5*word v [1,1,1,2] n) + (z*v n)^1*(z^4*word v [1,1,2] n) := by
        rw [word_step];  ring
      _ = _ := by
        rw [ih (by omega),pair_series z _ _ hz (hv n (by omega)), rexp_211 z hz u v N hv n (by omega)]
        simp only [word_step]
        ring_nf; simp (disch := decide) [nil_power z hz]

theorem rexp_11111 (z : R) (hz : z^6=0) (u v : ℕ → R) (N : ℕ)
    (hv : ∀ i<N, u i+v i=z*u i*v i) (n : ℕ) (hn : n≤N) :
    (z^5*word v [1,1,1,1,1] n) = (-1)*(z^5*word u [1,1,1,1,1] n) := by
  induction n with
  | zero => simp [word]
  | succ n ih =>
    calc
      _ = (z^5*word v [1,1,1,1,1] n) + (z*v n)^1*(z^4*word v [1,1,1,1] n) := by
        rw [word_step];  ring
      _ = _ := by
        rw [ih (by omega),pair_series z _ _ hz (hv n (by omega)), rexp_1111 z hz u v N hv n (by omega)]
        simp only [word_step]
        ring_nf; simp (disch := decide) [nil_power z hz]

end A362728.HeightFour.Harmonic

end

/- heightfour.apery.Stuffle -/
section

open Finset A362728.HeightThree.Expansion
namespace A362728.HeightFour.Harmonic
variable {R : Type*} [CommRing R]

theorem st_1_1 (u : ℕ → R) (n : ℕ) :
    word u [1] n*word u [1] n = (2)*word u [1,1] n + word u [2] n := by
  induction n with
  | zero => simp [word]
  | succ n ih =>
    simp only [word_step,word_nil]
    linear_combination ih

theorem st_1_11 (u : ℕ → R) (n : ℕ) :
    word u [1] n*word u [1,1] n = (3)*word u [1,1,1] n + word u [1,2] n + word u [2,1] n := by
  induction n with
  | zero => simp [word]
  | succ n ih =>
    simp only [word_step,word_nil]
    linear_combination ih + (u n)^1*(st_1_1 u n)

theorem st_1_2 (u : ℕ → R) (n : ℕ) :
    word u [1] n*word u [2] n = word u [1,2] n + word u [2,1] n + word u [3] n := by
  induction n with
  | zero => simp [word]
  | succ n ih =>
    simp only [word_step,word_nil]
    linear_combination ih

theorem st_1_3 (u : ℕ → R) (n : ℕ) :
    word u [1] n*word u [3] n = word u [1,3] n + word u [3,1] n + word u [4] n := by
  induction n with
  | zero => simp [word]
  | succ n ih =>
    simp only [word_step,word_nil]
    linear_combination ih

theorem st_11_11 (u : ℕ → R) (n : ℕ) :
    word u [1,1] n*word u [1,1] n = (6)*word u [1,1,1,1] n + (2)*word u [1,1,2] n + (2)*word u [1,2,1] n + (2)*word u [2,1,1] n + word u [2,2] n := by
  induction n with
  | zero => simp [word]
  | succ n ih =>
    simp only [word_step]
    linear_combination ih + (u n)^1*(st_1_11 u n) + (u n)^1*(st_1_11 u n) + (u n)^2*(st_1_1 u n)

theorem st_1_12 (u : ℕ → R) (n : ℕ) :
    word u [1] n*word u [2,1] n = word u [1,2,1] n + (2)*word u [2,1,1] n + word u [2,2] n + word u [3,1] n := by
  induction n with
  | zero => simp [word]
  | succ n ih =>
    simp only [word_step,word_nil]
    linear_combination ih + (u n)^2*(st_1_1 u n)

theorem st_11_2 (u : ℕ → R) (n : ℕ) :
    word u [1,1] n*word u [2] n = word u [1,1,2] n + word u [1,2,1] n + word u [1,3] n + word u [2,1,1] n + word u [3,1] n := by
  induction n with
  | zero => simp [word]
  | succ n ih =>
    simp only [word_step,word_nil]
    linear_combination ih + (u n)^1*(st_1_2 u n)

theorem st_1_111 (u : ℕ → R) (n : ℕ) :
    word u [1] n*word u [1,1,1] n = (4)*word u [1,1,1,1] n + word u [1,1,2] n + word u [1,2,1] n + word u [2,1,1] n := by
  induction n with
  | zero => simp [word]
  | succ n ih =>
    simp only [word_step,word_nil]
    linear_combination ih + (u n)^1*(st_1_11 u n)

end A362728.HeightFour.Harmonic

end

/- heightfour.apery.Base -/
section

open Finset A362728.HeightThree.Expansion A362728.HeightThree.Digits A362728.HeightTwo.HarmonicLift
namespace A362728.HeightFour.Harmonic
namespace PrivAperyBase
end PrivAperyBase
open PrivAperyBase

abbrev R6 (p : ℕ) := ZMod (p^6)
def U6 (p i : ℕ) : R6 p := ((i:R6 p)+1)⁻¹
def x (p : ℕ) (w : List ℕ) : R6 p := (p:R6 p)^w.sum * word (U6 p) w.reverse (p-1)

theorem nil6 (p : ℕ) : (p:R6 p)^6=0 := by rw [←Nat.cast_pow,ZMod.natCast_self]

theorem U6_unit {p : ℕ} [Fact p.Prime] {k : ℕ} (hk : 0<k) (hkp : k<p) : IsUnit (k:R6 p) :=
  (ZMod.isUnit_natCast_iff_not_dvd_pow (Fact.out : p.Prime) (by decide : 0<6)).mpr
    (Nat.not_dvd_of_pos_of_lt hk hkp)

theorem U6_inv {p : ℕ} [Fact p.Prime] {i : ℕ} (hi : i<p-1) :
    ((i:R6 p)+1)*U6 p i=1 := by
  have h := U6_unit (p:=p) (Nat.succ_pos i) (by omega : i+1<p)
  simpa only [Nat.cast_succ,U6] using ZMod.mul_inv_of_unit _ h

theorem U6_reflect {p : ℕ} [Fact p.Prime] {i : ℕ} (hi : i<p-1) :
    U6 p i + U6 p (p-1-1-i) = (p:R6 p)*U6 p i*U6 p (p-1-1-i) := by
  have h := U6_inv (p:=p) (i:=p-1-1-i) (by omega)
  have hf : ((p-1-1-i:ℕ):R6 p) = (p:R6 p)-1-1-i := by
    rw [Nat.cast_sub (by omega),Nat.cast_sub (by omega),Nat.cast_sub (by omega),Nat.cast_one]
  rw [hf] at h
  linear_combination -(U6 p i)*h -(U6 p (p-1-1-i))*U6_inv hi

def signed (p n : ℕ) : R6 p := (-1)^n*((p-1).choose n:R6 p)

theorem signed_step {p : ℕ} [Fact p.Prime] {i : ℕ} (hi : i<p-1) :
    signed p (i+1)=signed p i*(1-(p:R6 p)*U6 p i) := by
  have a := congrArg (fun j : ℕ => (j:R6 p)) (Nat.choose_succ_right_eq (p-1) i)
  push_cast [Nat.cast_sub (Nat.le_of_lt hi),Nat.cast_sub (by omega : 1≤p)] at a
  simp only [signed,pow_succ]
  linear_combination -(-1:R6 p)^i*U6 p i*a +
      (-1:R6 p)^i*((((p-1).choose i:R6 p))+(((p-1).choose (i+1):R6 p)))*U6_inv hi

private abbrev PrivAperyBase.R3h (p : ℕ) := ZMod (p^3)
private def PrivAperyBase.m3 (p k : ℕ) (h : 3≤k) : ZMod (p^k) →+* R3h p :=
  ZMod.castHom (pow_dvd_pow p h) _
private def PrivAperyBase.u3 (p i : ℕ) : R3h p := ((i:R3h p)+1)⁻¹

private theorem PrivAperyBase.map_inv {p k : ℕ} (hk : 3≤k) (u : ℕ → ZMod (p^k))
    (h : ∀ i<p-1, ((i:ZMod (p^k))+1)*u i=1) (i : ℕ) (hi : i<p-1) :
    m3 p k hk (u i)=u3 p i := by
  have e := congrArg (m3 p k hk) (h i hi)
  simp only [map_mul,map_add,map_natCast,map_one] at e
  have is : IsUnit ((i:R3h p)+1) := IsUnit.of_mul_eq_one _ e
  exact is.mul_left_cancel (e.trans (ZMod.mul_inv_of_unit _ is).symm)

private theorem PrivAperyBase.lift_three {p : ℕ} {a : R6 p} (ha : m3 p 6 (by decide) a=0) :
    ∃ t : R6 p, a=(p:R6 p)^3*t := by
  obtain ⟨b,rfl⟩ := ZMod.intCast_surjective a
  rw [map_intCast] at ha
  obtain ⟨c,e⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp ha
  exact ⟨c,by rw [e]; push_cast; rfl⟩

private theorem PrivAperyBase.units3 {p : ℕ} [Fact p.Prime] {k : ℕ} (hk : 0<k) (hkp : k<p) : IsUnit (k:R3h p) :=
  (ZMod.isUnit_natCast_iff_not_dvd_pow (Fact.out : p.Prime) (by decide : 0<3)).mpr
    (Nat.not_dvd_of_pos_of_lt hk hkp)

theorem low_three {p : ℕ} [Fact p.Prime] (hp : 7≤p) :
    (∃ t : R6 p, x p [1]=(p:R6 p)^3*t) ∧
    (∃ t : R6 p, x p [1,1]=(p:R6 p)^3*t) ∧
    (∃ t : R6 p, x p [2]=(p:R6 p)^3*t) := by
  let P := (p:R3h p)
  let u := u3 p
  let n := p-1
  let f := m3 p 5 (by decide)
  let g := m3 p 6 (by decide)
  have fw (w : List ℕ) : f (word (U5 p) w n)=word u w n :=
    word_ringMap f _ _ w n (fun i hi => map_inv _ (U5 p) (fun j hj => U5_inv hj) i hi)
  have gw (w : List ℕ) : g (word (U6 p) w n)=word u w n :=
    word_ringMap g _ _ w n (fun i hi => map_inv _ (U6 p) (fun j hj => U6_inv hj) i hi)
  have v1 (s : ℕ → R5 p) (k : ℕ) : h s k=word s [1] k := by simp [h,word]
  have v2 (s : ℕ → R5 p) : S s 2 n=word s [2] n := by simp [S,word]
  have ve (s : ℕ → R5 p) : e2 s n=word s [1,1] n := by simp [e2,word,h]
  obtain ⟨_,b,c,d,_⟩ := harmonic_data5 hp
  change 3*(p:R5 p)^2*S (U5 p) 2 n=_ at b
  change 3*(p:R5 p)*h (U5 p) n=_ at c
  change 2*(p:R5 p)^2*e2 (U5 p) n= -(p:R5 p)^2*S (U5 p) 2 n at d
  rw [v1] at c
  rw [v2] at b d
  rw [ve] at d
  have b' := congrArg f b
  have c' := congrArg f c
  have d' := congrArg f d
  have hz : (p:R3h p)^3=0 := by rw [←Nat.cast_pow,ZMod.natCast_self]
  simp only [map_mul,map_natCast,map_neg,map_ofNat,map_pow,hz,zero_mul,mul_zero,neg_zero,fw] at b' c' d'
  have h3 : IsUnit (3:R3h p) := units3 (k:=3) (by decide) (by omega)
  have h2 : IsUnit (2:R3h p) := units3 (k:=2) (by decide) (by omega)
  have s2 : (p:R3h p)^2*word u [2] n=0 := h3.mul_left_cancel (by simpa [mul_assoc] using b')
  have s1 : (p:R3h p)*word u [1] n=0 := h3.mul_left_cancel (by simpa [mul_assoc] using c')
  have s11 : (p:R3h p)^2*word u [1,1] n=0 := h2.mul_left_cancel (by simpa [mul_assoc,s2] using d')
  refine ⟨lift_three ?_,lift_three ?_,lift_three ?_⟩ <;>
    change g (_ * word (U6 p) _ n)=0 <;> rw [map_mul,map_pow,map_natCast,gw]
  · simpa using s1
  · simpa using s11
  · simpa using s2

end A362728.HeightFour.Harmonic

end

/- heightfour.apery.Relations -/
section

open Finset A362728.HeightThree.Expansion
namespace A362728.HeightFour.Harmonic
variable {R : Type*} [CommRing R]

theorem ref_1 {p : ℕ} [Fact p.Prime] : (2)*x p [1] + x p [2] + x p [3] + x p [4] + x p [5]=0 := by
  let u := U6 p
  let v := fun i => u (p-1-1-i)
  let z := (p:R6 p)
  let n := p-1
  have r : word u [1] n=word v [1] n := word_reverse u [1] n
  have e := rexp_1 z (nil6 p) u v n (fun i hi => U6_reflect hi) n (le_refl _)
  rw [←r] at e
  change (2)*(z^1*word u [1] n) + (z^2*word u [2] n) + (z^3*word u [3] n) + (z^4*word u [4] n) + (z^5*word u [5] n)=0
  linear_combination e

theorem ref_11 {p : ℕ} [Fact p.Prime] : (-1)*x p [1,2] + (-1)*x p [2,1] + (-1)*x p [1,3] + (-1)*x p [2,2] + (-1)*x p [3,1] + (-1)*x p [1,4] + (-1)*x p [2,3] + (-1)*x p [3,2] + (-1)*x p [4,1]=0 := by
  let u := U6 p
  let v := fun i => u (p-1-1-i)
  let z := (p:R6 p)
  let n := p-1
  have r : word u [1,1] n=word v [1,1] n := word_reverse u [1,1] n
  have e := rexp_11 z (nil6 p) u v n (fun i hi => U6_reflect hi) n (le_refl _)
  rw [←r] at e
  change (-1)*(z^3*word u [2,1] n) + (-1)*(z^3*word u [1,2] n) + (-1)*(z^4*word u [3,1] n) + (-1)*(z^4*word u [2,2] n) + (-1)*(z^4*word u [1,3] n) + (-1)*(z^5*word u [4,1] n) + (-1)*(z^5*word u [3,2] n) + (-1)*(z^5*word u [2,3] n) + (-1)*(z^5*word u [1,4] n)=0
  linear_combination e

theorem ref_111 {p : ℕ} [Fact p.Prime] : (2)*x p [1,1,1] + x p [1,1,2] + x p [1,2,1] + x p [2,1,1] + x p [1,1,3] + x p [1,2,2] + x p [1,3,1] + x p [2,1,2] + x p [2,2,1] + x p [3,1,1]=0 := by
  let u := U6 p
  let v := fun i => u (p-1-1-i)
  let z := (p:R6 p)
  let n := p-1
  have r : word u [1,1,1] n=word v [1,1,1] n := word_reverse u [1,1,1] n
  have e := rexp_111 z (nil6 p) u v n (fun i hi => U6_reflect hi) n (le_refl _)
  rw [←r] at e
  change (2)*(z^3*word u [1,1,1] n) + (z^4*word u [2,1,1] n) + (z^4*word u [1,2,1] n) + (z^4*word u [1,1,2] n) + (z^5*word u [3,1,1] n) + (z^5*word u [2,2,1] n) + (z^5*word u [1,3,1] n) + (z^5*word u [2,1,2] n) + (z^5*word u [1,2,2] n) + (z^5*word u [1,1,3] n)=0
  linear_combination e

theorem ref_1111 {p : ℕ} [Fact p.Prime] : (-1)*x p [1,1,1,2] + (-1)*x p [1,1,2,1] + (-1)*x p [1,2,1,1] + (-1)*x p [2,1,1,1]=0 := by
  let u := U6 p
  let v := fun i => u (p-1-1-i)
  let z := (p:R6 p)
  let n := p-1
  have r : word u [1,1,1,1] n=word v [1,1,1,1] n := word_reverse u [1,1,1,1] n
  have e := rexp_1111 z (nil6 p) u v n (fun i hi => U6_reflect hi) n (le_refl _)
  rw [←r] at e
  change (-1)*(z^5*word u [2,1,1,1] n) + (-1)*(z^5*word u [1,2,1,1] n) + (-1)*(z^5*word u [1,1,2,1] n) + (-1)*(z^5*word u [1,1,1,2] n)=0
  linear_combination e

theorem ref_11111 {p : ℕ} [Fact p.Prime] : (2)*x p [1,1,1,1,1]=0 := by
  let u := U6 p
  let v := fun i => u (p-1-1-i)
  let z := (p:R6 p)
  let n := p-1
  have r : word u [1,1,1,1,1] n=word v [1,1,1,1,1] n := word_reverse u [1,1,1,1,1] n
  have e := rexp_11111 z (nil6 p) u v n (fun i hi => U6_reflect hi) n (le_refl _)
  rw [←r] at e
  change (2)*(z^5*word u [1,1,1,1,1] n)=0
  linear_combination e

theorem ref_1112 {p : ℕ} [Fact p.Prime] : x p [1,1,1,2] + x p [2,1,1,1]=0 := by
  let u := U6 p
  let v := fun i => u (p-1-1-i)
  let z := (p:R6 p)
  let n := p-1
  have r : word u [2,1,1,1] n=word v [1,1,1,2] n := word_reverse u [2,1,1,1] n
  have e := rexp_2111 z (nil6 p) u v n (fun i hi => U6_reflect hi) n (le_refl _)
  rw [←r] at e
  change (z^5*word u [2,1,1,1] n) + (z^5*word u [1,1,1,2] n)=0
  linear_combination e

theorem ref_112 {p : ℕ} [Fact p.Prime] : x p [1,1,2] + (-1)*x p [2,1,1] + (-1)*x p [2,1,2] + (-1)*x p [2,2,1] + (-2)*x p [3,1,1]=0 := by
  let u := U6 p
  let v := fun i => u (p-1-1-i)
  let z := (p:R6 p)
  let n := p-1
  have r : word u [2,1,1] n=word v [1,1,2] n := word_reverse u [2,1,1] n
  have e := rexp_211 z (nil6 p) u v n (fun i hi => U6_reflect hi) n (le_refl _)
  rw [←r] at e
  change (z^4*word u [2,1,1] n) + (-1)*(z^4*word u [1,1,2] n) + (-1)*(z^5*word u [2,1,2] n) + (-1)*(z^5*word u [1,2,2] n) + (-2)*(z^5*word u [1,1,3] n)=0
  linear_combination e

theorem ref_113 {p : ℕ} [Fact p.Prime] : x p [1,1,3] + x p [3,1,1]=0 := by
  let u := U6 p
  let v := fun i => u (p-1-1-i)
  let z := (p:R6 p)
  let n := p-1
  have r : word u [3,1,1] n=word v [1,1,3] n := word_reverse u [3,1,1] n
  have e := rexp_311 z (nil6 p) u v n (fun i hi => U6_reflect hi) n (le_refl _)
  rw [←r] at e
  change (z^5*word u [3,1,1] n) + (z^5*word u [1,1,3] n)=0
  linear_combination e

theorem ref_12 {p : ℕ} [Fact p.Prime] : x p [1,2] + x p [2,1] + x p [2,2] + (2)*x p [3,1] + x p [2,3] + (2)*x p [3,2] + (3)*x p [4,1]=0 := by
  let u := U6 p
  let v := fun i => u (p-1-1-i)
  let z := (p:R6 p)
  let n := p-1
  have r : word u [2,1] n=word v [1,2] n := word_reverse u [2,1] n
  have e := rexp_21 z (nil6 p) u v n (fun i hi => U6_reflect hi) n (le_refl _)
  rw [←r] at e
  change (z^3*word u [2,1] n) + (z^3*word u [1,2] n) + (z^4*word u [2,2] n) + (2)*(z^4*word u [1,3] n) + (z^5*word u [3,2] n) + (2)*(z^5*word u [2,3] n) + (3)*(z^5*word u [1,4] n)=0
  linear_combination e

theorem ref_121 {p : ℕ} [Fact p.Prime] : (-1)*x p [1,2,2] + (-2)*x p [1,3,1] + (-1)*x p [2,2,1]=0 := by
  let u := U6 p
  let v := fun i => u (p-1-1-i)
  let z := (p:R6 p)
  let n := p-1
  have r : word u [1,2,1] n=word v [1,2,1] n := word_reverse u [1,2,1] n
  have e := rexp_121 z (nil6 p) u v n (fun i hi => U6_reflect hi) n (le_refl _)
  rw [←r] at e
  change (-1)*(z^5*word u [2,2,1] n) + (-2)*(z^5*word u [1,3,1] n) + (-1)*(z^5*word u [1,2,2] n)=0
  linear_combination e

theorem ref_122 {p : ℕ} [Fact p.Prime] : x p [1,2,2] + x p [2,2,1]=0 := by
  let u := U6 p
  let v := fun i => u (p-1-1-i)
  let z := (p:R6 p)
  let n := p-1
  have r : word u [2,2,1] n=word v [1,2,2] n := word_reverse u [2,2,1] n
  have e := rexp_221 z (nil6 p) u v n (fun i hi => U6_reflect hi) n (le_refl _)
  rw [←r] at e
  change (z^5*word u [2,2,1] n) + (z^5*word u [1,2,2] n)=0
  linear_combination e

theorem ref_13 {p : ℕ} [Fact p.Prime] : x p [1,3] + (-1)*x p [3,1] + (-1)*x p [3,2] + (-3)*x p [4,1]=0 := by
  let u := U6 p
  let v := fun i => u (p-1-1-i)
  let z := (p:R6 p)
  let n := p-1
  have r : word u [3,1] n=word v [1,3] n := word_reverse u [3,1] n
  have e := rexp_31 z (nil6 p) u v n (fun i hi => U6_reflect hi) n (le_refl _)
  rw [←r] at e
  change (z^4*word u [3,1] n) + (-1)*(z^4*word u [1,3] n) + (-1)*(z^5*word u [2,3] n) + (-3)*(z^5*word u [1,4] n)=0
  linear_combination e

theorem ref_2 {p : ℕ} [Fact p.Prime] : (-2)*x p [3] + (-3)*x p [4] + (-4)*x p [5]=0 := by
  let u := U6 p
  let v := fun i => u (p-1-1-i)
  let z := (p:R6 p)
  let n := p-1
  have r : word u [2] n=word v [2] n := word_reverse u [2] n
  have e := rexp_2 z (nil6 p) u v n (fun i hi => U6_reflect hi) n (le_refl _)
  rw [←r] at e
  change (-2)*(z^3*word u [3] n) + (-3)*(z^4*word u [4] n) + (-4)*(z^5*word u [5] n)=0
  linear_combination e

theorem ref_21 {p : ℕ} [Fact p.Prime] : x p [2,1] + x p [1,2] + (2)*x p [1,3] + x p [2,2] + (3)*x p [1,4] + (2)*x p [2,3] + x p [3,2]=0 := by
  let u := U6 p
  let v := fun i => u (p-1-1-i)
  let z := (p:R6 p)
  let n := p-1
  have r : word u [1,2] n=word v [2,1] n := word_reverse u [1,2] n
  have e := rexp_12 z (nil6 p) u v n (fun i hi => U6_reflect hi) n (le_refl _)
  rw [←r] at e
  change (z^3*word u [1,2] n) + (z^3*word u [2,1] n) + (2)*(z^4*word u [3,1] n) + (z^4*word u [2,2] n) + (3)*(z^5*word u [4,1] n) + (2)*(z^5*word u [3,2] n) + (z^5*word u [2,3] n)=0
  linear_combination e

theorem ref_211 {p : ℕ} [Fact p.Prime] : x p [2,1,1] + (-1)*x p [1,1,2] + (-2)*x p [1,1,3] + (-1)*x p [1,2,2] + (-1)*x p [2,1,2]=0 := by
  let u := U6 p
  let v := fun i => u (p-1-1-i)
  let z := (p:R6 p)
  let n := p-1
  have r : word u [1,1,2] n=word v [2,1,1] n := word_reverse u [1,1,2] n
  have e := rexp_112 z (nil6 p) u v n (fun i hi => U6_reflect hi) n (le_refl _)
  rw [←r] at e
  change (z^4*word u [1,1,2] n) + (-1)*(z^4*word u [2,1,1] n) + (-2)*(z^5*word u [3,1,1] n) + (-1)*(z^5*word u [2,2,1] n) + (-1)*(z^5*word u [2,1,2] n)=0
  linear_combination e

theorem ref_3 {p : ℕ} [Fact p.Prime] : (2)*x p [3] + (3)*x p [4] + (6)*x p [5]=0 := by
  let u := U6 p
  let v := fun i => u (p-1-1-i)
  let z := (p:R6 p)
  let n := p-1
  have r : word u [3] n=word v [3] n := word_reverse u [3] n
  have e := rexp_3 z (nil6 p) u v n (fun i hi => U6_reflect hi) n (le_refl _)
  rw [←r] at e
  change (2)*(z^3*word u [3] n) + (3)*(z^4*word u [4] n) + (6)*(z^5*word u [5] n)=0
  linear_combination e

theorem prod_1_1 {p : ℕ} [Fact p.Prime] (hp : 7≤p) : (2)*x p [1,1] + x p [2]=0 := by
  obtain ⟨h1,h11,h2⟩ := low_three hp
  have a1 := h1
  obtain ⟨q,hq⟩ := a1
  obtain ⟨k,hk⟩ := h1
  have h : x p [1]*x p [1]=0 := by
    calc
      _ = ((p:R6 p)^3*k)*((p:R6 p)^3*q) := congrArg₂ (·*·) hk hq
      _ = 0 := by linear_combination k*q*nil6 p
  let z := (p:R6 p)
  let u := U6 p
  let n := p-1
  change (z^1*word u [1] n)*(z^1*word u [1] n)=0 at h
  change (2)*(z^2*word u [1,1] n) + (z^2*word u [2] n)=0
  linear_combination h - z^2*(st_1_1 u n)

theorem prod_1_11 {p : ℕ} [Fact p.Prime] (hp : 7≤p) : (3)*x p [1,1,1] + x p [2,1] + x p [1,2]=0 := by
  obtain ⟨h1,h11,h2⟩ := low_three hp
  obtain ⟨q,hq⟩ := h11
  obtain ⟨k,hk⟩ := h1
  have h : x p [1]*x p [1,1]=0 := by
    calc
      _ = ((p:R6 p)^3*k)*((p:R6 p)^3*q) := congrArg₂ (·*·) hk hq
      _ = 0 := by linear_combination k*q*nil6 p
  let z := (p:R6 p)
  let u := U6 p
  let n := p-1
  change (z^1*word u [1] n)*(z^2*word u [1,1] n)=0 at h
  change (3)*(z^3*word u [1,1,1] n) + (z^3*word u [1,2] n) + (z^3*word u [2,1] n)=0
  linear_combination h - z^3*(st_1_11 u n)

theorem prod_1_111 {p : ℕ} [Fact p.Prime] (hp : 7≤p) : (4)*x p [1,1,1,1] + x p [2,1,1] + x p [1,2,1] + x p [1,1,2]=0 := by
  obtain ⟨h1,h11,h2⟩ := low_three hp
  let q := word (U6 p) [1,1,1] (p-1)
  have hq : x p [1,1,1]=(p:R6 p)^3*q := rfl
  obtain ⟨k,hk⟩ := h1
  have h : x p [1]*x p [1,1,1]=0 := by
    calc
      _ = ((p:R6 p)^3*k)*((p:R6 p)^3*q) := congrArg₂ (·*·) hk hq
      _ = 0 := by linear_combination k*q*nil6 p
  let z := (p:R6 p)
  let u := U6 p
  let n := p-1
  change (z^1*word u [1] n)*(z^3*word u [1,1,1] n)=0 at h
  change (4)*(z^4*word u [1,1,1,1] n) + (z^4*word u [1,1,2] n) + (z^4*word u [1,2,1] n) + (z^4*word u [2,1,1] n)=0
  linear_combination h - z^4*(st_1_111 u n)

theorem prod_1_12 {p : ℕ} [Fact p.Prime] (hp : 7≤p) : x p [1,2,1] + (2)*x p [1,1,2] + x p [2,2] + x p [1,3]=0 := by
  obtain ⟨h1,h11,h2⟩ := low_three hp
  let q := word (U6 p) [2,1] (p-1)
  have hq : x p [1,2]=(p:R6 p)^3*q := rfl
  obtain ⟨k,hk⟩ := h1
  have h : x p [1]*x p [1,2]=0 := by
    calc
      _ = ((p:R6 p)^3*k)*((p:R6 p)^3*q) := congrArg₂ (·*·) hk hq
      _ = 0 := by linear_combination k*q*nil6 p
  let z := (p:R6 p)
  let u := U6 p
  let n := p-1
  change (z^1*word u [1] n)*(z^3*word u [2,1] n)=0 at h
  change (z^4*word u [1,2,1] n) + (2)*(z^4*word u [2,1,1] n) + (z^4*word u [2,2] n) + (z^4*word u [3,1] n)=0
  linear_combination h - z^4*(st_1_12 u n)

theorem prod_1_2 {p : ℕ} [Fact p.Prime] (hp : 7≤p) : x p [2,1] + x p [1,2] + x p [3]=0 := by
  obtain ⟨h1,h11,h2⟩ := low_three hp
  obtain ⟨q,hq⟩ := h2
  obtain ⟨k,hk⟩ := h1
  have h : x p [1]*x p [2]=0 := by
    calc
      _ = ((p:R6 p)^3*k)*((p:R6 p)^3*q) := congrArg₂ (·*·) hk hq
      _ = 0 := by linear_combination k*q*nil6 p
  let z := (p:R6 p)
  let u := U6 p
  let n := p-1
  change (z^1*word u [1] n)*(z^2*word u [2] n)=0 at h
  change (z^3*word u [1,2] n) + (z^3*word u [2,1] n) + (z^3*word u [3] n)=0
  linear_combination h - z^3*(st_1_2 u n)

end A362728.HeightFour.Harmonic

end

/- heightfour.apery.BinTransform -/
section

open Finset
namespace A362728.HeightFour.Harmonic
namespace PrivAperyBintransform
end PrivAperyBintransform
open PrivAperyBintransform

variable {R : Type*} [CommRing R]

/-- Signed binomial transform at the positive upper index `n`. -/
def trans (f : ℕ → R) (n : ℕ) := ∑ i ∈ range n, (-1:R)^i*(n.choose (i+1):R)*f i

def point (u f : ℕ → R) (i : ℕ) := u i*f i
def accum (u f : ℕ → R) (i : ℕ) := ∑ j ∈ range (i+1), u j*f j

private theorem PrivAperyBintransform.pascal (n i : ℕ) :
    (-1:R)^i*((n+1).choose (i+1):R) = (-1:R)^i*(n.choose i:R)+(-1:R)^i*(n.choose (i+1):R) := by
  rw [Nat.choose_succ_succ]; push_cast; ring

private theorem PrivAperyBintransform.bin_succ (f : ℕ → R) (n : ℕ) :
    trans f (n+1) = trans f n + ∑ i ∈ range (n+1), (-1:R)^i*(n.choose i:R)*f i := by
  unfold trans
  simp_rw [pascal,add_mul,sum_add_distrib]
  rw [sum_range_succ (f:=fun i => (-1:R)^i*(n.choose (i+1):R)*f i)]
  simp [add_comm]

private theorem PrivAperyBintransform.inv_choose (u : ℕ → R) (n i : ℕ)
    (hn : ((n:R)+1)*u n=1) (hi : ((i:R)+1)*u i=1) :
    (n.choose i:R)*u i = ((n+1).choose (i+1):R)*u n := by
  have e := congrArg (fun k : ℕ => (k:R)) (Nat.add_one_mul_choose_eq n i)
  push_cast at e
  linear_combination u n*u i*e - (n.choose i:R)*u i*hn + ((n+1).choose (i+1):R)*u n*hi

private theorem PrivAperyBintransform.partial_sum (f : ℕ → R) (n : ℕ) :
    trans (fun i => ∑ j ∈ range (i+1), f j) (n+1) =
      ∑ i ∈ range (n+1), (-1:R)^i*(n.choose i:R)*f i := by
  let g (i : ℕ) := (-1:R)^i*(n.choose i:R)*(∑ j ∈ range i, f j)
  have step (i : ℕ) : (-1:R)^i*((n+1).choose (i+1):R)*(∑ j ∈ range (i+1), f j) =
      (-1:R)^i*(n.choose i:R)*f i + (g i-g (i+1)) := by
    rw [pascal]
    dsimp [g]
    rw [sum_range_succ,pow_succ]; ring
  unfold trans
  simp_rw [step,sum_add_distrib]
  have eq : (∑ i ∈ range (n+1), (g i-g (i+1)))=0 := by
    have h := sum_range_sub g (n+1)
    simp [g] at h
    calc
      _ = ∑ i ∈ range (n+1), -(g (i+1)-g i) := by congr 1; ext i; ring
      _ = 0 := by rw [sum_neg_distrib]; change -(∑ i ∈ range (n+1), (g (i+1)-g i))=0; simpa using congrArg Neg.neg h
  rw [eq,add_zero]

theorem trans_accum (u f : ℕ → R) (n : ℕ) (hu : ∀ i≤n, ((i:R)+1)*u i=1) :
    trans (accum u f) (n+1)=point u (fun i => trans f (i+1)) n := by
  change trans (fun i => ∑ j ∈ range (i+1), u j * f j) (n+1) = u n * trans f (n+1)
  rw [partial_sum,trans,mul_sum]
  refine sum_congr rfl fun i hi => ?_
  have h := inv_choose u n i (hu n (le_refl _)) (hu i (by have := mem_range.mp hi; omega))
  linear_combination (-1:R)^i*f i*h

theorem trans_point (u f : ℕ → R) (n : ℕ) (hu : ∀ i≤n, ((i:R)+1)*u i=1) :
    trans (point u f) (n+1)=accum u (fun i => trans f (i+1)) n := by
  have hr (k : ℕ) (hk : k≤n) : trans (point u f) (k+1)=trans (point u f) k + u k *trans f (k+1) := by
    rw [bin_succ]
    apply congrArg (trans (point u f) k + ·)
    rw [trans,mul_sum]
    refine sum_congr rfl fun i hi => ?_
    have e := inv_choose u k i (hu k hk) (hu i (by have := mem_range.mp hi; omega))
    unfold point
    linear_combination (-1:R)^i*f i*e
  have aux (k : ℕ) (hk : k≤n+1) : trans (point u f) k=∑ i ∈ range k, u i*trans f (i+1) := by
    induction k with
    | zero => simp [trans]
    | succ k ih => rw [hr k (by omega),ih (by omega),sum_range_succ]
  exact aux (n+1) (le_refl _)

def chain (u : ℕ → R) : List Bool → ℕ → R
  | [],_ => 1
  | false::bs,i => point u (chain u bs) i
  | true::bs,i => accum u (chain u bs) i

theorem binomial_duality (u : ℕ → R) (w : List Bool) (n : ℕ)
    (hu : ∀ i≤n, ((i:R)+1)*u i=1) :
    trans (chain u w) (n+1)=chain u (w.map (!·)) n := by
  induction w generalizing n with
  | nil =>
    have h := Int.alternating_sum_range_choose_of_ne (Nat.succ_ne_zero n)
    have h' := congrArg (fun z : ℤ => (z:R)) h
    rw [sum_range_succ'] at h'
    push_cast at h'
    simp only [chain,List.map_nil,trans,mul_one]
    simp only [pow_succ,mul_neg_one,neg_mul,sum_neg_distrib,one_mul,Nat.choose_zero_right,Nat.cast_one] at h'
    linear_combination -h'
  | cons b bs ih =>
    cases b with
    | false =>
      change trans (point u (chain u bs)) (n+1)=accum u (chain u (bs.map (!·))) n
      rw [trans_point _ _ _ hu]
      unfold accum
      exact sum_congr rfl fun i hi => congrArg (u i*·) (ih i (fun j hj => hu j (by have := mem_range.mp hi; omega)))
    | true =>
      change trans (accum u (chain u bs)) (n+1)=point u (chain u (bs.map (!·))) n
      rw [trans_accum _ _ _ hu]; exact congrArg (u n*·) (ih n hu)

end A362728.HeightFour.Harmonic

end

/- heightfour.apery.Chains -/
section

open Finset A362728.HeightThree.Expansion
namespace A362728.HeightFour.Harmonic
variable {R : Type*} [CommRing R]

theorem chain_empty (u : ℕ → R) (n : ℕ) : chain u [] n = ((u n)^0*word u [] n) := by
  simp [chain,word]

theorem chain_d (u : ℕ → R) (n : ℕ) : chain u [false] n = ((u n)^1*word u [] n) := by
  change u n * chain u [] n = _
  rw [chain_empty]; ring

theorem integral_a (u : ℕ → R) (n : ℕ) :
    (∑ i ∈ range n, u i*chain u [] i) = word u [1] n := by
  induction n with
  | zero => simp [word]
  | succ n ih =>
    rw [sum_range_succ,ih,chain_empty]
    simp only [word_step]
    ring

theorem chain_a (u : ℕ → R) (n : ℕ) : chain u [true] n = ((u n)^1*word u [] n) + ((u n)^0*word u [1] n) := by
  change (∑ i ∈ range (n+1), u i*chain u [] i)=_
  rw [integral_a]; simp only [word_step]; ring

theorem chain_dd (u : ℕ → R) (n : ℕ) : chain u [false,false] n = ((u n)^2*word u [] n) := by
  change u n * chain u [false] n = _
  rw [chain_d]; ring

theorem chain_da (u : ℕ → R) (n : ℕ) : chain u [false,true] n = ((u n)^2*word u [] n) + ((u n)^1*word u [1] n) := by
  change u n * chain u [true] n = _
  rw [chain_a]; ring

theorem integral_ad (u : ℕ → R) (n : ℕ) :
    (∑ i ∈ range n, u i*chain u [false] i) = word u [2] n := by
  induction n with
  | zero => simp [word]
  | succ n ih =>
    rw [sum_range_succ,ih,chain_d]
    simp only [word_step]
    ring

theorem chain_ad (u : ℕ → R) (n : ℕ) : chain u [true,false] n = ((u n)^2*word u [] n) + ((u n)^0*word u [2] n) := by
  change (∑ i ∈ range (n+1), u i*chain u [false] i)=_
  rw [integral_ad]; simp only [word_step]; ring

theorem integral_aa (u : ℕ → R) (n : ℕ) :
    (∑ i ∈ range n, u i*chain u [true] i) = word u [2] n + word u [1,1] n := by
  induction n with
  | zero => simp [word]
  | succ n ih =>
    rw [sum_range_succ,ih,chain_a]
    simp only [word_step]
    ring

theorem chain_aa (u : ℕ → R) (n : ℕ) : chain u [true,true] n = ((u n)^2*word u [] n) + ((u n)^0*word u [2] n) + ((u n)^1*word u [1] n) + ((u n)^0*word u [1,1] n) := by
  change (∑ i ∈ range (n+1), u i*chain u [true] i)=_
  rw [integral_aa]; simp only [word_step]; ring

theorem chain_dda (u : ℕ → R) (n : ℕ) : chain u [false,false,true] n = ((u n)^3*word u [] n) + ((u n)^2*word u [1] n) := by
  change u n * chain u [false,true] n = _
  rw [chain_da]; ring

theorem chain_dad (u : ℕ → R) (n : ℕ) : chain u [false,true,false] n = ((u n)^3*word u [] n) + ((u n)^1*word u [2] n) := by
  change u n * chain u [true,false] n = _
  rw [chain_ad]; ring

theorem chain_daa (u : ℕ → R) (n : ℕ) : chain u [false,true,true] n = ((u n)^3*word u [] n) + ((u n)^1*word u [2] n) + ((u n)^2*word u [1] n) + ((u n)^1*word u [1,1] n) := by
  change u n * chain u [true,true] n = _
  rw [chain_aa]; ring

theorem integral_add (u : ℕ → R) (n : ℕ) :
    (∑ i ∈ range n, u i*chain u [false,false] i) = word u [3] n := by
  induction n with
  | zero => simp [word]
  | succ n ih =>
    rw [sum_range_succ,ih,chain_dd]
    simp only [word_step]
    ring

theorem integral_ada (u : ℕ → R) (n : ℕ) :
    (∑ i ∈ range n, u i*chain u [false,true] i) = word u [3] n + word u [2,1] n := by
  induction n with
  | zero => simp [word]
  | succ n ih =>
    rw [sum_range_succ,ih,chain_da]
    simp only [word_step]
    ring

theorem chain_ada (u : ℕ → R) (n : ℕ) : chain u [true,false,true] n = ((u n)^3*word u [] n) + ((u n)^0*word u [3] n) + ((u n)^2*word u [1] n) + ((u n)^0*word u [2,1] n) := by
  change (∑ i ∈ range (n+1), u i*chain u [false,true] i)=_
  rw [integral_ada]; simp only [word_step]; ring

theorem integral_aad (u : ℕ → R) (n : ℕ) :
    (∑ i ∈ range n, u i*chain u [true,false] i) = word u [3] n + word u [1,2] n := by
  induction n with
  | zero => simp [word]
  | succ n ih =>
    rw [sum_range_succ,ih,chain_ad]
    simp only [word_step]
    ring

theorem chain_ddad (u : ℕ → R) (n : ℕ) : chain u [false,false,true,false] n = ((u n)^4*word u [] n) + ((u n)^2*word u [2] n) := by
  change u n * chain u [false,true,false] n = _
  rw [chain_dad]; ring

theorem chain_dada (u : ℕ → R) (n : ℕ) : chain u [false,true,false,true] n = ((u n)^4*word u [] n) + ((u n)^1*word u [3] n) + ((u n)^3*word u [1] n) + ((u n)^1*word u [2,1] n) := by
  change u n * chain u [true,false,true] n = _
  rw [chain_ada]; ring

theorem integral_adad (u : ℕ → R) (n : ℕ) :
    (∑ i ∈ range n, u i*chain u [false,true,false] i) = word u [4] n + word u [2,2] n := by
  induction n with
  | zero => simp [word]
  | succ n ih =>
    rw [sum_range_succ,ih,chain_dad]
    simp only [word_step]
    ring

theorem integral_aada (u : ℕ → R) (n : ℕ) :
    (∑ i ∈ range n, u i*chain u [true,false,true] i) = word u [4] n + word u [1,3] n + word u [3,1] n + word u [1,2,1] n := by
  induction n with
  | zero => simp [word]
  | succ n ih =>
    rw [sum_range_succ,ih,chain_ada]
    simp only [word_step]
    ring

end A362728.HeightFour.Harmonic

end

/- heightfour.apery.BinRelations -/
section

open Finset A362728.HeightThree.Expansion
namespace A362728.HeightFour.Harmonic
variable {R : Type*} [CommRing R]

theorem signed_1 (z : R) (hz : z^6=0) (u P : ℕ → R) (N : ℕ)
    (h0 : P 0=1) (hs : ∀ i<N, P (i+1)=P i*(1-z*u i)) (n : ℕ) (hn : n≤N) :
    z^1*P n=(z^1*word u [] n) + (-1)*(z^2*word u [1] n) + (z^3*word u [1,1] n) + (-1)*(z^4*word u [1,1,1] n) + (z^5*word u [1,1,1,1] n) := by
  induction n with
  | zero => simp [h0,word]
  | succ n ih =>
    rw [hs n (by omega),←mul_assoc,ih (by omega)]
    simp only [word_step,word_nil]
    linear_combination -u n*word u [1,1,1,1] n*hz

theorem signed_2 (z : R) (hz : z^6=0) (u P : ℕ → R) (N : ℕ)
    (h0 : P 0=1) (hs : ∀ i<N, P (i+1)=P i*(1-z*u i)) (n : ℕ) (hn : n≤N) :
    z^2*P n=(z^2*word u [] n) + (-1)*(z^3*word u [1] n) + (z^4*word u [1,1] n) + (-1)*(z^5*word u [1,1,1] n) := by
  induction n with
  | zero => simp [h0,word]
  | succ n ih =>
    rw [hs n (by omega),←mul_assoc,ih (by omega)]
    simp only [word_step,word_nil]
    linear_combination u n*word u [1,1,1] n*hz

theorem signed_3 (z : R) (hz : z^6=0) (u P : ℕ → R) (N : ℕ)
    (h0 : P 0=1) (hs : ∀ i<N, P (i+1)=P i*(1-z*u i)) (n : ℕ) (hn : n≤N) :
    z^3*P n=(z^3*word u [] n) + (-1)*(z^4*word u [1] n) + (z^5*word u [1,1] n) := by
  induction n with
  | zero => simp [h0,word]
  | succ n ih =>
    rw [hs n (by omega),←mul_assoc,ih (by omega)]
    simp only [word_step,word_nil]
    linear_combination -u n*word u [1,1] n*hz

theorem signed_4 (z : R) (hz : z^6=0) (u P : ℕ → R) (N : ℕ)
    (h0 : P 0=1) (hs : ∀ i<N, P (i+1)=P i*(1-z*u i)) (n : ℕ) (hn : n≤N) :
    z^4*P n=(z^4*word u [] n) + (-1)*(z^5*word u [1] n) := by
  induction n with
  | zero => simp [h0,word]
  | succ n ih =>
    rw [hs n (by omega),←mul_assoc,ih (by omega)]
    simp only [word_step,word_nil]
    linear_combination u n*word u [1] n*hz

theorem bin_integral_21 (z : R) (hz : z^6=0) (u P : ℕ → R) (N : ℕ)
    (h0 : P 0=1) (hs : ∀ i<N, P (i+1)=P i*(1-z*u i)) (n : ℕ) (hn : n≤N) :
    z^3*(∑ i ∈ range n, -P (i+1)*chain u [false,true,false] i) = (-1)*(z^3*word u [3] n) + (-1)*(z^3*word u [1,2] n) + (z^4*word u [3,1] n) + (z^4*word u [1,1,2] n) + (z^4*word u [1,2,1] n) + (z^4*word u [1,3] n) + (z^4*word u [4] n) + (z^4*word u [2,2] n) + (-1)*(z^5*word u [3,1,1] n) + (-1)*(z^5*word u [1,1,1,2] n) + (-1)*(z^5*word u [1,1,2,1] n) + (-1)*(z^5*word u [1,1,3] n) + (-1)*(z^5*word u [1,2,1,1] n) + (-1)*(z^5*word u [1,3,1] n) + (-1)*(z^5*word u [4,1] n) + (-1)*(z^5*word u [2,1,2] n) + (-1)*(z^5*word u [2,2,1] n) + (-1)*(z^5*word u [2,3] n) := by
  induction n with
  | zero => simp [word]
  | succ n ih =>
    have ep : z^3*(-P (n+1)*chain u [false,true,false] n)=(-1)*(z^3*(u n)^3*word u [] n) + (-1)*(z^3*(u n)^1*word u [2] n) + (z^4*(u n)^3*word u [1] n) + (z^4*(u n)^1*word u [1,2] n) + (z^4*(u n)^1*word u [2,1] n) + (z^4*(u n)^1*word u [3] n) + (z^4*(u n)^4*word u [] n) + (z^4*(u n)^2*word u [2] n) + (-1)*(z^5*(u n)^3*word u [1,1] n) + (-1)*(z^5*(u n)^1*word u [1,1,2] n) + (-1)*(z^5*(u n)^1*word u [1,2,1] n) + (-1)*(z^5*(u n)^1*word u [1,3] n) + (-1)*(z^5*(u n)^1*word u [2,1,1] n) + (-1)*(z^5*(u n)^1*word u [3,1] n) + (-1)*(z^5*(u n)^4*word u [1] n) + (-1)*(z^5*(u n)^2*word u [1,2] n) + (-1)*(z^5*(u n)^2*word u [2,1] n) + (-1)*(z^5*(u n)^2*word u [3] n) := by
      calc
        _ = -(z^3*P (n+1))*chain u [false,true,false] n := by ring
        _ = _ := by
          rw [signed_3 z hz u P N h0 hs (n+1) (by omega),chain_dad]
          simp only [word_step,word_nil]
          linear_combination ((1)*z^4*(u n)^1 + (-1)*z^5*(u n)^2)*(st_1_2 u n) + ((-1)*z^5*(u n)^1)*(st_11_2 u n)
    rw [sum_range_succ,mul_add,ih (by omega),ep]
    simp only [word_step]
    ring

theorem bin_21 {p : ℕ} [Fact p.Prime] (hp : 7≤p) : x p [1,2] + (2)*x p [3] + x p [2,1] + (-1)*x p [1,2,1] + (-1)*x p [1,3] + (-1)*x p [2,1,1] + (-1)*x p [2,2] + (-1)*x p [3,1] + (-1)*x p [4] + x p [1,1,2,1] + x p [1,1,3] + x p [1,2,1,1] + x p [1,2,2] + x p [2,1,1,1] + x p [2,1,2] + x p [3,1,1] + x p [3,2] + x p [1,3,1] + x p [1,4]=0 := by
  let n := p-2
  have hn : n+1=p-1 := by dsimp [n]; omega
  have hu (i : ℕ) (hi : i≤n) : ((i:R6 p)+1)*U6 p i=1 := U6_inv (by omega)
  have e := binomial_duality (U6 p) [false,true,false] n hu
  change trans (chain (U6 p) [false,true,false]) (n+1)=∑ i ∈ range (n+1), U6 p i*chain (U6 p) [false,true] i at e
  rw [integral_ada,hn] at e
  unfold trans at e
  have e' : (∑ i ∈ range (p-1), -(signed p (i+1))*chain (U6 p) [false,true,false] i)=word (U6 p) [3] (p-1) + word (U6 p) [2,1] (p-1) :=
    by simpa only [signed,pow_succ,mul_neg_one,neg_mul,neg_neg] using e
  have h := bin_integral_21 (p:R6 p) (nil6 p) (U6 p) (signed p) (p-1) (by simp [signed])
    (fun i hi => signed_step hi) (p-1) (le_refl _)
  rw [e'] at h
  change ((p:R6 p)^3*word (U6 p) [2,1] (p-1)) + (2)*((p:R6 p)^3*word (U6 p) [3] (p-1)) + ((p:R6 p)^3*word (U6 p) [1,2] (p-1)) + (-1)*((p:R6 p)^4*word (U6 p) [1,2,1] (p-1)) + (-1)*((p:R6 p)^4*word (U6 p) [3,1] (p-1)) + (-1)*((p:R6 p)^4*word (U6 p) [1,1,2] (p-1)) + (-1)*((p:R6 p)^4*word (U6 p) [2,2] (p-1)) + (-1)*((p:R6 p)^4*word (U6 p) [1,3] (p-1)) + (-1)*((p:R6 p)^4*word (U6 p) [4] (p-1)) + ((p:R6 p)^5*word (U6 p) [1,2,1,1] (p-1)) + ((p:R6 p)^5*word (U6 p) [3,1,1] (p-1)) + ((p:R6 p)^5*word (U6 p) [1,1,2,1] (p-1)) + ((p:R6 p)^5*word (U6 p) [2,2,1] (p-1)) + ((p:R6 p)^5*word (U6 p) [1,1,1,2] (p-1)) + ((p:R6 p)^5*word (U6 p) [2,1,2] (p-1)) + ((p:R6 p)^5*word (U6 p) [1,1,3] (p-1)) + ((p:R6 p)^5*word (U6 p) [2,3] (p-1)) + ((p:R6 p)^5*word (U6 p) [1,3,1] (p-1)) + ((p:R6 p)^5*word (U6 p) [4,1] (p-1))=0
  linear_combination h

theorem bin_integral_121 (z : R) (hz : z^6=0) (u P : ℕ → R) (N : ℕ)
    (h0 : P 0=1) (hs : ∀ i<N, P (i+1)=P i*(1-z*u i)) (n : ℕ) (hn : n≤N) :
    z^4*(∑ i ∈ range n, -P (i+1)*chain u [false,true,false,true] i) = (-1)*(z^4*word u [4] n) + (-1)*(z^4*word u [1,3] n) + (-1)*(z^4*word u [3,1] n) + (-1)*(z^4*word u [1,2,1] n) + (2)*(z^5*word u [4,1] n) + (z^5*word u [1,1,3] n) + (2)*(z^5*word u [1,3,1] n) + (z^5*word u [1,4] n) + (2)*(z^5*word u [3,1,1] n) + (z^5*word u [3,2] n) + (z^5*word u [1,1,2,1] n) + (2)*(z^5*word u [1,2,1,1] n) + (z^5*word u [1,2,2] n) + (z^5*word u [5] n) + (z^5*word u [2,3] n) + (z^5*word u [2,2,1] n) := by
  induction n with
  | zero => simp [word]
  | succ n ih =>
    have ep : z^4*(-P (n+1)*chain u [false,true,false,true] n)=(-1)*(z^4*(u n)^4*word u [] n) + (-1)*(z^4*(u n)^1*word u [3] n) + (-1)*(z^4*(u n)^3*word u [1] n) + (-1)*(z^4*(u n)^1*word u [2,1] n) + (2)*(z^5*(u n)^4*word u [1] n) + (z^5*(u n)^1*word u [1,3] n) + (2)*(z^5*(u n)^1*word u [3,1] n) + (z^5*(u n)^1*word u [4] n) + (2)*(z^5*(u n)^3*word u [1,1] n) + (z^5*(u n)^3*word u [2] n) + (z^5*(u n)^1*word u [1,2,1] n) + (2)*(z^5*(u n)^1*word u [2,1,1] n) + (z^5*(u n)^1*word u [2,2] n) + (z^5*(u n)^5*word u [] n) + (z^5*(u n)^2*word u [3] n) + (z^5*(u n)^2*word u [2,1] n) := by
      calc
        _ = -(z^4*P (n+1))*chain u [false,true,false,true] n := by ring
        _ = _ := by
          rw [signed_4 z hz u P N h0 hs (n+1) (by omega),chain_dada]
          simp only [word_step,word_nil]
          linear_combination ((1)*z^5*(u n)^1)*(st_1_3 u n) + ((1)*z^5*(u n)^3)*(st_1_1 u n) + ((1)*z^5*(u n)^1)*(st_1_12 u n)
    rw [sum_range_succ,mul_add,ih (by omega),ep]
    simp only [word_step]
    ring

theorem bin_121 {p : ℕ} [Fact p.Prime] (hp : 7≤p) : x p [2,2] + (2)*x p [4] + x p [1,2,1] + x p [1,3] + x p [3,1] + (-2)*x p [1,1,2,1] + (-2)*x p [1,1,3] + (-1)*x p [2,2,1] + (-1)*x p [2,3] + (-1)*x p [1,2,1,1] + (-1)*x p [1,2,2] + (-2)*x p [1,3,1] + (-2)*x p [1,4] + (-1)*x p [3,1,1] + (-1)*x p [3,2] + (-1)*x p [4,1] + (-1)*x p [5]=0 := by
  let n := p-2
  have hn : n+1=p-1 := by dsimp [n]; omega
  have hu (i : ℕ) (hi : i≤n) : ((i:R6 p)+1)*U6 p i=1 := U6_inv (by omega)
  have e := binomial_duality (U6 p) [false,true,false,true] n hu
  change trans (chain (U6 p) [false,true,false,true]) (n+1)=∑ i ∈ range (n+1), U6 p i*chain (U6 p) [false,true,false] i at e
  rw [integral_adad,hn] at e
  unfold trans at e
  have e' : (∑ i ∈ range (p-1), -(signed p (i+1))*chain (U6 p) [false,true,false,true] i)=word (U6 p) [4] (p-1) + word (U6 p) [2,2] (p-1) :=
    by simpa only [signed,pow_succ,mul_neg_one,neg_mul,neg_neg] using e
  have h := bin_integral_121 (p:R6 p) (nil6 p) (U6 p) (signed p) (p-1) (by simp [signed])
    (fun i hi => signed_step hi) (p-1) (le_refl _)
  rw [e'] at h
  change ((p:R6 p)^4*word (U6 p) [2,2] (p-1)) + (2)*((p:R6 p)^4*word (U6 p) [4] (p-1)) + ((p:R6 p)^4*word (U6 p) [1,2,1] (p-1)) + ((p:R6 p)^4*word (U6 p) [3,1] (p-1)) + ((p:R6 p)^4*word (U6 p) [1,3] (p-1)) + (-2)*((p:R6 p)^5*word (U6 p) [1,2,1,1] (p-1)) + (-2)*((p:R6 p)^5*word (U6 p) [3,1,1] (p-1)) + (-1)*((p:R6 p)^5*word (U6 p) [1,2,2] (p-1)) + (-1)*((p:R6 p)^5*word (U6 p) [3,2] (p-1)) + (-1)*((p:R6 p)^5*word (U6 p) [1,1,2,1] (p-1)) + (-1)*((p:R6 p)^5*word (U6 p) [2,2,1] (p-1)) + (-2)*((p:R6 p)^5*word (U6 p) [1,3,1] (p-1)) + (-2)*((p:R6 p)^5*word (U6 p) [4,1] (p-1)) + (-1)*((p:R6 p)^5*word (U6 p) [1,1,3] (p-1)) + (-1)*((p:R6 p)^5*word (U6 p) [2,3] (p-1)) + (-1)*((p:R6 p)^5*word (U6 p) [1,4] (p-1)) + (-1)*((p:R6 p)^5*word (U6 p) [5] (p-1))=0
  linear_combination h

theorem bin_integral_11 (z : R) (hz : z^6=0) (u P : ℕ → R) (N : ℕ)
    (h0 : P 0=1) (hs : ∀ i<N, P (i+1)=P i*(1-z*u i)) (n : ℕ) (hn : n≤N) :
    z^2*(∑ i ∈ range n, -P (i+1)*chain u [false,true] i) = (-1)*(z^2*word u [2] n) + (-1)*(z^2*word u [1,1] n) + (2)*(z^3*word u [2,1] n) + (2)*(z^3*word u [1,1,1] n) + (z^3*word u [1,2] n) + (z^3*word u [3] n) + (-3)*(z^4*word u [2,1,1] n) + (-3)*(z^4*word u [1,1,1,1] n) + (-1)*(z^4*word u [1,1,2] n) + (-1)*(z^4*word u [1,2,1] n) + (-1)*(z^4*word u [3,1] n) + (-1)*(z^4*word u [2,2] n) + (4)*(z^5*word u [2,1,1,1] n) + (4)*(z^5*word u [1,1,1,1,1] n) + (z^5*word u [1,1,1,2] n) + (z^5*word u [1,1,2,1] n) + (z^5*word u [1,2,1,1] n) + (z^5*word u [3,1,1] n) + (z^5*word u [2,1,2] n) + (z^5*word u [2,2,1] n) := by
  induction n with
  | zero => simp [word]
  | succ n ih =>
    have ep : z^2*(-P (n+1)*chain u [false,true] n)=(-1)*(z^2*(u n)^2*word u [] n) + (-1)*(z^2*(u n)^1*word u [1] n) + (2)*(z^3*(u n)^2*word u [1] n) + (2)*(z^3*(u n)^1*word u [1,1] n) + (z^3*(u n)^1*word u [2] n) + (z^3*(u n)^3*word u [] n) + (-3)*(z^4*(u n)^2*word u [1,1] n) + (-3)*(z^4*(u n)^1*word u [1,1,1] n) + (-1)*(z^4*(u n)^1*word u [1,2] n) + (-1)*(z^4*(u n)^1*word u [2,1] n) + (-1)*(z^4*(u n)^3*word u [1] n) + (-1)*(z^4*(u n)^2*word u [2] n) + (4)*(z^5*(u n)^2*word u [1,1,1] n) + (4)*(z^5*(u n)^1*word u [1,1,1,1] n) + (z^5*(u n)^1*word u [1,1,2] n) + (z^5*(u n)^1*word u [1,2,1] n) + (z^5*(u n)^1*word u [2,1,1] n) + (z^5*(u n)^3*word u [1,1] n) + (z^5*(u n)^2*word u [1,2] n) + (z^5*(u n)^2*word u [2,1] n) := by
      calc
        _ = -(z^2*P (n+1))*chain u [false,true] n := by ring
        _ = _ := by
          rw [signed_2 z hz u P N h0 hs (n+1) (by omega),chain_da]
          simp only [word_step,word_nil]
          linear_combination ((1)*z^3*(u n)^1 + (-1)*z^4*(u n)^2)*(st_1_1 u n) + ((-1)*z^4*(u n)^1 + (1)*z^5*(u n)^2)*(st_1_11 u n) + ((1)*z^5*(u n)^1)*(st_1_111 u n)
    rw [sum_range_succ,mul_add,ih (by omega),ep]
    simp only [word_step]
    ring

theorem bin_11 {p : ℕ} [Fact p.Prime] (hp : 7≤p) : (2)*x p [2] + x p [1,1] + (-2)*x p [1,1,1] + (-2)*x p [1,2] + (-1)*x p [2,1] + (-1)*x p [3] + (3)*x p [1,1,1,1] + (3)*x p [1,1,2] + x p [2,1,1] + x p [2,2] + x p [1,2,1] + x p [1,3] + (-4)*x p [1,1,1,1,1] + (-4)*x p [1,1,1,2] + (-1)*x p [2,1,1,1] + (-1)*x p [2,1,2] + (-1)*x p [1,2,1,1] + (-1)*x p [1,2,2] + (-1)*x p [1,1,2,1] + (-1)*x p [1,1,3]=0 := by
  let n := p-2
  have hn : n+1=p-1 := by dsimp [n]; omega
  have hu (i : ℕ) (hi : i≤n) : ((i:R6 p)+1)*U6 p i=1 := U6_inv (by omega)
  have e := binomial_duality (U6 p) [false,true] n hu
  change trans (chain (U6 p) [false,true]) (n+1)=∑ i ∈ range (n+1), U6 p i*chain (U6 p) [false] i at e
  rw [integral_ad,hn] at e
  unfold trans at e
  have e' : (∑ i ∈ range (p-1), -(signed p (i+1))*chain (U6 p) [false,true] i)=word (U6 p) [2] (p-1) :=
    by simpa only [signed,pow_succ,mul_neg_one,neg_mul,neg_neg] using e
  have h := bin_integral_11 (p:R6 p) (nil6 p) (U6 p) (signed p) (p-1) (by simp [signed])
    (fun i hi => signed_step hi) (p-1) (le_refl _)
  rw [e'] at h
  change (2)*((p:R6 p)^2*word (U6 p) [2] (p-1)) + ((p:R6 p)^2*word (U6 p) [1,1] (p-1)) + (-2)*((p:R6 p)^3*word (U6 p) [1,1,1] (p-1)) + (-2)*((p:R6 p)^3*word (U6 p) [2,1] (p-1)) + (-1)*((p:R6 p)^3*word (U6 p) [1,2] (p-1)) + (-1)*((p:R6 p)^3*word (U6 p) [3] (p-1)) + (3)*((p:R6 p)^4*word (U6 p) [1,1,1,1] (p-1)) + (3)*((p:R6 p)^4*word (U6 p) [2,1,1] (p-1)) + ((p:R6 p)^4*word (U6 p) [1,1,2] (p-1)) + ((p:R6 p)^4*word (U6 p) [2,2] (p-1)) + ((p:R6 p)^4*word (U6 p) [1,2,1] (p-1)) + ((p:R6 p)^4*word (U6 p) [3,1] (p-1)) + (-4)*((p:R6 p)^5*word (U6 p) [1,1,1,1,1] (p-1)) + (-4)*((p:R6 p)^5*word (U6 p) [2,1,1,1] (p-1)) + (-1)*((p:R6 p)^5*word (U6 p) [1,1,1,2] (p-1)) + (-1)*((p:R6 p)^5*word (U6 p) [2,1,2] (p-1)) + (-1)*((p:R6 p)^5*word (U6 p) [1,1,2,1] (p-1)) + (-1)*((p:R6 p)^5*word (U6 p) [2,2,1] (p-1)) + (-1)*((p:R6 p)^5*word (U6 p) [1,2,1,1] (p-1)) + (-1)*((p:R6 p)^5*word (U6 p) [3,1,1] (p-1))=0
  linear_combination h

theorem bin_integral_22 (z : R) (hz : z^6=0) (u P : ℕ → R) (N : ℕ)
    (h0 : P 0=1) (hs : ∀ i<N, P (i+1)=P i*(1-z*u i)) (n : ℕ) (hn : n≤N) :
    z^4*(∑ i ∈ range n, -P (i+1)*chain u [false,false,true,false] i) = (-1)*(z^4*word u [4] n) + (-1)*(z^4*word u [2,2] n) + (z^5*word u [4,1] n) + (z^5*word u [2,1,2] n) + (z^5*word u [2,2,1] n) + (z^5*word u [2,3] n) + (z^5*word u [5] n) + (z^5*word u [3,2] n) := by
  induction n with
  | zero => simp [word]
  | succ n ih =>
    have ep : z^4*(-P (n+1)*chain u [false,false,true,false] n)=(-1)*(z^4*(u n)^4*word u [] n) + (-1)*(z^4*(u n)^2*word u [2] n) + (z^5*(u n)^4*word u [1] n) + (z^5*(u n)^2*word u [1,2] n) + (z^5*(u n)^2*word u [2,1] n) + (z^5*(u n)^2*word u [3] n) + (z^5*(u n)^5*word u [] n) + (z^5*(u n)^3*word u [2] n) := by
      calc
        _ = -(z^4*P (n+1))*chain u [false,false,true,false] n := by ring
        _ = _ := by
          rw [signed_4 z hz u P N h0 hs (n+1) (by omega),chain_ddad]
          simp only [word_step,word_nil]
          linear_combination ((1)*z^5*(u n)^2)*(st_1_2 u n)
    rw [sum_range_succ,mul_add,ih (by omega),ep]
    simp only [word_step]
    ring

theorem bin_22 {p : ℕ} [Fact p.Prime] (hp : 7≤p) : x p [1,2,1] + x p [1,3] + x p [3,1] + (2)*x p [4] + x p [2,2] + (-1)*x p [1,2,2] + (-1)*x p [1,4] + (-1)*x p [2,1,2] + (-1)*x p [2,3] + (-1)*x p [3,2] + (-1)*x p [5]=0 := by
  let n := p-2
  have hn : n+1=p-1 := by dsimp [n]; omega
  have hu (i : ℕ) (hi : i≤n) : ((i:R6 p)+1)*U6 p i=1 := U6_inv (by omega)
  have e := binomial_duality (U6 p) [false,false,true,false] n hu
  change trans (chain (U6 p) [false,false,true,false]) (n+1)=∑ i ∈ range (n+1), U6 p i*chain (U6 p) [true,false,true] i at e
  rw [integral_aada,hn] at e
  unfold trans at e
  have e' : (∑ i ∈ range (p-1), -(signed p (i+1))*chain (U6 p) [false,false,true,false] i)=word (U6 p) [4] (p-1) + word (U6 p) [1,3] (p-1) + word (U6 p) [3,1] (p-1) + word (U6 p) [1,2,1] (p-1) :=
    by simpa only [signed,pow_succ,mul_neg_one,neg_mul,neg_neg] using e
  have h := bin_integral_22 (p:R6 p) (nil6 p) (U6 p) (signed p) (p-1) (by simp [signed])
    (fun i hi => signed_step hi) (p-1) (le_refl _)
  rw [e'] at h
  change ((p:R6 p)^4*word (U6 p) [1,2,1] (p-1)) + ((p:R6 p)^4*word (U6 p) [3,1] (p-1)) + ((p:R6 p)^4*word (U6 p) [1,3] (p-1)) + (2)*((p:R6 p)^4*word (U6 p) [4] (p-1)) + ((p:R6 p)^4*word (U6 p) [2,2] (p-1)) + (-1)*((p:R6 p)^5*word (U6 p) [2,2,1] (p-1)) + (-1)*((p:R6 p)^5*word (U6 p) [4,1] (p-1)) + (-1)*((p:R6 p)^5*word (U6 p) [2,1,2] (p-1)) + (-1)*((p:R6 p)^5*word (U6 p) [3,2] (p-1)) + (-1)*((p:R6 p)^5*word (U6 p) [2,3] (p-1)) + (-1)*((p:R6 p)^5*word (U6 p) [5] (p-1))=0
  linear_combination h

theorem bin_integral_12 (z : R) (hz : z^6=0) (u P : ℕ → R) (N : ℕ)
    (h0 : P 0=1) (hs : ∀ i<N, P (i+1)=P i*(1-z*u i)) (n : ℕ) (hn : n≤N) :
    z^3*(∑ i ∈ range n, -P (i+1)*chain u [false,false,true] i) = (-1)*(z^3*word u [3] n) + (-1)*(z^3*word u [2,1] n) + (2)*(z^4*word u [3,1] n) + (2)*(z^4*word u [2,1,1] n) + (z^4*word u [2,2] n) + (z^4*word u [4] n) + (-3)*(z^5*word u [3,1,1] n) + (-3)*(z^5*word u [2,1,1,1] n) + (-1)*(z^5*word u [2,1,2] n) + (-1)*(z^5*word u [2,2,1] n) + (-1)*(z^5*word u [4,1] n) + (-1)*(z^5*word u [3,2] n) := by
  induction n with
  | zero => simp [word]
  | succ n ih =>
    have ep : z^3*(-P (n+1)*chain u [false,false,true] n)=(-1)*(z^3*(u n)^3*word u [] n) + (-1)*(z^3*(u n)^2*word u [1] n) + (2)*(z^4*(u n)^3*word u [1] n) + (2)*(z^4*(u n)^2*word u [1,1] n) + (z^4*(u n)^2*word u [2] n) + (z^4*(u n)^4*word u [] n) + (-3)*(z^5*(u n)^3*word u [1,1] n) + (-3)*(z^5*(u n)^2*word u [1,1,1] n) + (-1)*(z^5*(u n)^2*word u [1,2] n) + (-1)*(z^5*(u n)^2*word u [2,1] n) + (-1)*(z^5*(u n)^4*word u [1] n) + (-1)*(z^5*(u n)^3*word u [2] n) := by
      calc
        _ = -(z^3*P (n+1))*chain u [false,false,true] n := by ring
        _ = _ := by
          rw [signed_3 z hz u P N h0 hs (n+1) (by omega),chain_dda]
          simp only [word_step,word_nil]
          linear_combination ((1)*z^4*(u n)^2 + (-1)*z^5*(u n)^3)*(st_1_1 u n) + ((-1)*z^5*(u n)^2)*(st_1_11 u n)
    rw [sum_range_succ,mul_add,ih (by omega),ep]
    simp only [word_step]
    ring

theorem bin_12 {p : ℕ} [Fact p.Prime] (hp : 7≤p) : x p [2,1] + (2)*x p [3] + x p [1,2] + (-2)*x p [1,1,2] + (-2)*x p [1,3] + (-1)*x p [2,2] + (-1)*x p [4] + (3)*x p [1,1,1,2] + (3)*x p [1,1,3] + x p [2,1,2] + x p [2,3] + x p [1,2,2] + x p [1,4]=0 := by
  let n := p-2
  have hn : n+1=p-1 := by dsimp [n]; omega
  have hu (i : ℕ) (hi : i≤n) : ((i:R6 p)+1)*U6 p i=1 := U6_inv (by omega)
  have e := binomial_duality (U6 p) [false,false,true] n hu
  change trans (chain (U6 p) [false,false,true]) (n+1)=∑ i ∈ range (n+1), U6 p i*chain (U6 p) [true,false] i at e
  rw [integral_aad,hn] at e
  unfold trans at e
  have e' : (∑ i ∈ range (p-1), -(signed p (i+1))*chain (U6 p) [false,false,true] i)=word (U6 p) [3] (p-1) + word (U6 p) [1,2] (p-1) :=
    by simpa only [signed,pow_succ,mul_neg_one,neg_mul,neg_neg] using e
  have h := bin_integral_12 (p:R6 p) (nil6 p) (U6 p) (signed p) (p-1) (by simp [signed])
    (fun i hi => signed_step hi) (p-1) (le_refl _)
  rw [e'] at h
  change ((p:R6 p)^3*word (U6 p) [1,2] (p-1)) + (2)*((p:R6 p)^3*word (U6 p) [3] (p-1)) + ((p:R6 p)^3*word (U6 p) [2,1] (p-1)) + (-2)*((p:R6 p)^4*word (U6 p) [2,1,1] (p-1)) + (-2)*((p:R6 p)^4*word (U6 p) [3,1] (p-1)) + (-1)*((p:R6 p)^4*word (U6 p) [2,2] (p-1)) + (-1)*((p:R6 p)^4*word (U6 p) [4] (p-1)) + (3)*((p:R6 p)^5*word (U6 p) [2,1,1,1] (p-1)) + (3)*((p:R6 p)^5*word (U6 p) [3,1,1] (p-1)) + ((p:R6 p)^5*word (U6 p) [2,1,2] (p-1)) + ((p:R6 p)^5*word (U6 p) [3,2] (p-1)) + ((p:R6 p)^5*word (U6 p) [2,2,1] (p-1)) + ((p:R6 p)^5*word (U6 p) [4,1] (p-1))=0
  linear_combination h

theorem bin_integral_111 (z : R) (hz : z^6=0) (u P : ℕ → R) (N : ℕ)
    (h0 : P 0=1) (hs : ∀ i<N, P (i+1)=P i*(1-z*u i)) (n : ℕ) (hn : n≤N) :
    z^3*(∑ i ∈ range n, -P (i+1)*chain u [false,true,true] i) = (-1)*(z^3*word u [3] n) + (-1)*(z^3*word u [1,2] n) + (-1)*(z^3*word u [2,1] n) + (-1)*(z^3*word u [1,1,1] n) + (2)*(z^4*word u [3,1] n) + (2)*(z^4*word u [1,1,2] n) + (2)*(z^4*word u [1,2,1] n) + (z^4*word u [1,3] n) + (3)*(z^4*word u [2,1,1] n) + (2)*(z^4*word u [2,2] n) + (3)*(z^4*word u [1,1,1,1] n) + (z^4*word u [4] n) + (-3)*(z^5*word u [3,1,1] n) + (-3)*(z^5*word u [1,1,1,2] n) + (-3)*(z^5*word u [1,1,2,1] n) + (-1)*(z^5*word u [1,1,3] n) + (-3)*(z^5*word u [1,2,1,1] n) + (-1)*(z^5*word u [1,3,1] n) + (-6)*(z^5*word u [2,1,1,1] n) + (-3)*(z^5*word u [2,1,2] n) + (-3)*(z^5*word u [2,2,1] n) + (-6)*(z^5*word u [1,1,1,1,1] n) + (-1)*(z^5*word u [1,2,2] n) + (-1)*(z^5*word u [4,1] n) + (-1)*(z^5*word u [2,3] n) + (-1)*(z^5*word u [3,2] n) := by
  induction n with
  | zero => simp [word]
  | succ n ih =>
    have ep : z^3*(-P (n+1)*chain u [false,true,true] n)=(-1)*(z^3*(u n)^3*word u [] n) + (-1)*(z^3*(u n)^1*word u [2] n) + (-1)*(z^3*(u n)^2*word u [1] n) + (-1)*(z^3*(u n)^1*word u [1,1] n) + (2)*(z^4*(u n)^3*word u [1] n) + (2)*(z^4*(u n)^1*word u [1,2] n) + (2)*(z^4*(u n)^1*word u [2,1] n) + (z^4*(u n)^1*word u [3] n) + (3)*(z^4*(u n)^2*word u [1,1] n) + (2)*(z^4*(u n)^2*word u [2] n) + (3)*(z^4*(u n)^1*word u [1,1,1] n) + (z^4*(u n)^4*word u [] n) + (-3)*(z^5*(u n)^3*word u [1,1] n) + (-3)*(z^5*(u n)^1*word u [1,1,2] n) + (-3)*(z^5*(u n)^1*word u [1,2,1] n) + (-1)*(z^5*(u n)^1*word u [1,3] n) + (-3)*(z^5*(u n)^1*word u [2,1,1] n) + (-1)*(z^5*(u n)^1*word u [3,1] n) + (-6)*(z^5*(u n)^2*word u [1,1,1] n) + (-3)*(z^5*(u n)^2*word u [1,2] n) + (-3)*(z^5*(u n)^2*word u [2,1] n) + (-6)*(z^5*(u n)^1*word u [1,1,1,1] n) + (-1)*(z^5*(u n)^1*word u [2,2] n) + (-1)*(z^5*(u n)^4*word u [1] n) + (-1)*(z^5*(u n)^2*word u [3] n) + (-1)*(z^5*(u n)^3*word u [2] n) := by
      calc
        _ = -(z^3*P (n+1))*chain u [false,true,true] n := by ring
        _ = _ := by
          rw [signed_3 z hz u P N h0 hs (n+1) (by omega),chain_daa]
          simp only [word_step,word_nil]
          linear_combination ((1)*z^4*(u n)^1 + (-1)*z^5*(u n)^2)*(st_1_2 u n) + ((1)*z^4*(u n)^2 + (-1)*z^5*(u n)^3)*(st_1_1 u n) + ((1)*z^4*(u n)^1 + (-1)*z^5*(u n)^2 + (-1)*z^5*(u n)^2)*(st_1_11 u n) + ((-1)*z^5*(u n)^1)*(st_11_2 u n) + ((-1)*z^5*(u n)^1)*(st_11_11 u n)
    rw [sum_range_succ,mul_add,ih (by omega),ep]
    simp only [word_step]
    ring

theorem bin_111 {p : ℕ} [Fact p.Prime] (hp : 7≤p) : (2)*x p [3] + x p [1,1,1] + x p [1,2] + x p [2,1] + (-3)*x p [1,1,1,1] + (-3)*x p [1,1,2] + (-2)*x p [2,1,1] + (-2)*x p [2,2] + (-2)*x p [1,2,1] + (-2)*x p [1,3] + (-1)*x p [3,1] + (-1)*x p [4] + (6)*x p [1,1,1,1,1] + (6)*x p [1,1,1,2] + (3)*x p [2,1,1,1] + (3)*x p [2,1,2] + (3)*x p [1,2,1,1] + (3)*x p [1,2,2] + (3)*x p [1,1,2,1] + (3)*x p [1,1,3] + x p [2,2,1] + x p [2,3] + x p [3,1,1] + x p [3,2] + x p [1,3,1] + x p [1,4]=0 := by
  let n := p-2
  have hn : n+1=p-1 := by dsimp [n]; omega
  have hu (i : ℕ) (hi : i≤n) : ((i:R6 p)+1)*U6 p i=1 := U6_inv (by omega)
  have e := binomial_duality (U6 p) [false,true,true] n hu
  change trans (chain (U6 p) [false,true,true]) (n+1)=∑ i ∈ range (n+1), U6 p i*chain (U6 p) [false,false] i at e
  rw [integral_add,hn] at e
  unfold trans at e
  have e' : (∑ i ∈ range (p-1), -(signed p (i+1))*chain (U6 p) [false,true,true] i)=word (U6 p) [3] (p-1) :=
    by simpa only [signed,pow_succ,mul_neg_one,neg_mul,neg_neg] using e
  have h := bin_integral_111 (p:R6 p) (nil6 p) (U6 p) (signed p) (p-1) (by simp [signed])
    (fun i hi => signed_step hi) (p-1) (le_refl _)
  rw [e'] at h
  change (2)*((p:R6 p)^3*word (U6 p) [3] (p-1)) + ((p:R6 p)^3*word (U6 p) [1,1,1] (p-1)) + ((p:R6 p)^3*word (U6 p) [2,1] (p-1)) + ((p:R6 p)^3*word (U6 p) [1,2] (p-1)) + (-3)*((p:R6 p)^4*word (U6 p) [1,1,1,1] (p-1)) + (-3)*((p:R6 p)^4*word (U6 p) [2,1,1] (p-1)) + (-2)*((p:R6 p)^4*word (U6 p) [1,1,2] (p-1)) + (-2)*((p:R6 p)^4*word (U6 p) [2,2] (p-1)) + (-2)*((p:R6 p)^4*word (U6 p) [1,2,1] (p-1)) + (-2)*((p:R6 p)^4*word (U6 p) [3,1] (p-1)) + (-1)*((p:R6 p)^4*word (U6 p) [1,3] (p-1)) + (-1)*((p:R6 p)^4*word (U6 p) [4] (p-1)) + (6)*((p:R6 p)^5*word (U6 p) [1,1,1,1,1] (p-1)) + (6)*((p:R6 p)^5*word (U6 p) [2,1,1,1] (p-1)) + (3)*((p:R6 p)^5*word (U6 p) [1,1,1,2] (p-1)) + (3)*((p:R6 p)^5*word (U6 p) [2,1,2] (p-1)) + (3)*((p:R6 p)^5*word (U6 p) [1,1,2,1] (p-1)) + (3)*((p:R6 p)^5*word (U6 p) [2,2,1] (p-1)) + (3)*((p:R6 p)^5*word (U6 p) [1,2,1,1] (p-1)) + (3)*((p:R6 p)^5*word (U6 p) [3,1,1] (p-1)) + ((p:R6 p)^5*word (U6 p) [1,2,2] (p-1)) + ((p:R6 p)^5*word (U6 p) [3,2] (p-1)) + ((p:R6 p)^5*word (U6 p) [1,1,3] (p-1)) + ((p:R6 p)^5*word (U6 p) [2,3] (p-1)) + ((p:R6 p)^5*word (U6 p) [1,3,1] (p-1)) + ((p:R6 p)^5*word (U6 p) [4,1] (p-1))=0
  linear_combination h

theorem bin_integral_1 (z : R) (hz : z^6=0) (u P : ℕ → R) (N : ℕ)
    (h0 : P 0=1) (hs : ∀ i<N, P (i+1)=P i*(1-z*u i)) (n : ℕ) (hn : n≤N) :
    z^1*(∑ i ∈ range n, -P (i+1)*chain u [false] i) = (-1)*(z^1*word u [1] n) + (z^2*word u [1,1] n) + (z^2*word u [2] n) + (-1)*(z^3*word u [1,1,1] n) + (-1)*(z^3*word u [2,1] n) + (z^4*word u [1,1,1,1] n) + (z^4*word u [2,1,1] n) + (-1)*(z^5*word u [1,1,1,1,1] n) + (-1)*(z^5*word u [2,1,1,1] n) := by
  induction n with
  | zero => simp [word]
  | succ n ih =>
    have ep : z^1*(-P (n+1)*chain u [false] n)=(-1)*(z^1*(u n)^1*word u [] n) + (z^2*(u n)^1*word u [1] n) + (z^2*(u n)^2*word u [] n) + (-1)*(z^3*(u n)^1*word u [1,1] n) + (-1)*(z^3*(u n)^2*word u [1] n) + (z^4*(u n)^1*word u [1,1,1] n) + (z^4*(u n)^2*word u [1,1] n) + (-1)*(z^5*(u n)^1*word u [1,1,1,1] n) + (-1)*(z^5*(u n)^2*word u [1,1,1] n) := by
      calc
        _ = -(z^1*P (n+1))*chain u [false] n := by ring
        _ = _ := by
          rw [signed_1 z hz u P N h0 hs (n+1) (by omega),chain_d]
          simp only [word_step,word_nil]
          ring
    rw [sum_range_succ,mul_add,ih (by omega),ep]
    simp only [word_step]
    ring

theorem bin_1 {p : ℕ} [Fact p.Prime] (hp : 7≤p) : (2)*x p [1] + (-1)*x p [1,1] + (-1)*x p [2] + x p [1,1,1] + x p [1,2] + (-1)*x p [1,1,1,1] + (-1)*x p [1,1,2] + x p [1,1,1,1,1] + x p [1,1,1,2]=0 := by
  let n := p-2
  have hn : n+1=p-1 := by dsimp [n]; omega
  have hu (i : ℕ) (hi : i≤n) : ((i:R6 p)+1)*U6 p i=1 := U6_inv (by omega)
  have e := binomial_duality (U6 p) [false] n hu
  change trans (chain (U6 p) [false]) (n+1)=∑ i ∈ range (n+1), U6 p i*chain (U6 p) [] i at e
  rw [integral_a,hn] at e
  unfold trans at e
  have e' : (∑ i ∈ range (p-1), -(signed p (i+1))*chain (U6 p) [false] i)=word (U6 p) [1] (p-1) :=
    by simpa only [signed,pow_succ,mul_neg_one,neg_mul,neg_neg] using e
  have h := bin_integral_1 (p:R6 p) (nil6 p) (U6 p) (signed p) (p-1) (by simp [signed])
    (fun i hi => signed_step hi) (p-1) (le_refl _)
  rw [e'] at h
  change (2)*((p:R6 p)^1*word (U6 p) [1] (p-1)) + (-1)*((p:R6 p)^2*word (U6 p) [1,1] (p-1)) + (-1)*((p:R6 p)^2*word (U6 p) [2] (p-1)) + ((p:R6 p)^3*word (U6 p) [1,1,1] (p-1)) + ((p:R6 p)^3*word (U6 p) [2,1] (p-1)) + (-1)*((p:R6 p)^4*word (U6 p) [1,1,1,1] (p-1)) + (-1)*((p:R6 p)^4*word (U6 p) [2,1,1] (p-1)) + ((p:R6 p)^5*word (U6 p) [1,1,1,1,1] (p-1)) + ((p:R6 p)^5*word (U6 p) [2,1,1,1] (p-1))=0
  linear_combination h

theorem bin_integral_2 (z : R) (hz : z^6=0) (u P : ℕ → R) (N : ℕ)
    (h0 : P 0=1) (hs : ∀ i<N, P (i+1)=P i*(1-z*u i)) (n : ℕ) (hn : n≤N) :
    z^2*(∑ i ∈ range n, -P (i+1)*chain u [false,false] i) = (-1)*(z^2*word u [2] n) + (z^3*word u [2,1] n) + (z^3*word u [3] n) + (-1)*(z^4*word u [2,1,1] n) + (-1)*(z^4*word u [3,1] n) + (z^5*word u [2,1,1,1] n) + (z^5*word u [3,1,1] n) := by
  induction n with
  | zero => simp [word]
  | succ n ih =>
    have ep : z^2*(-P (n+1)*chain u [false,false] n)=(-1)*(z^2*(u n)^2*word u [] n) + (z^3*(u n)^2*word u [1] n) + (z^3*(u n)^3*word u [] n) + (-1)*(z^4*(u n)^2*word u [1,1] n) + (-1)*(z^4*(u n)^3*word u [1] n) + (z^5*(u n)^2*word u [1,1,1] n) + (z^5*(u n)^3*word u [1,1] n) := by
      calc
        _ = -(z^2*P (n+1))*chain u [false,false] n := by ring
        _ = _ := by
          rw [signed_2 z hz u P N h0 hs (n+1) (by omega),chain_dd]
          simp only [word_step,word_nil]
          ring
    rw [sum_range_succ,mul_add,ih (by omega),ep]
    simp only [word_step]
    ring

theorem bin_2 {p : ℕ} [Fact p.Prime] (hp : 7≤p) : x p [1,1] + (2)*x p [2] + (-1)*x p [1,2] + (-1)*x p [3] + x p [1,1,2] + x p [1,3] + (-1)*x p [1,1,1,2] + (-1)*x p [1,1,3]=0 := by
  let n := p-2
  have hn : n+1=p-1 := by dsimp [n]; omega
  have hu (i : ℕ) (hi : i≤n) : ((i:R6 p)+1)*U6 p i=1 := U6_inv (by omega)
  have e := binomial_duality (U6 p) [false,false] n hu
  change trans (chain (U6 p) [false,false]) (n+1)=∑ i ∈ range (n+1), U6 p i*chain (U6 p) [true] i at e
  rw [integral_aa,hn] at e
  unfold trans at e
  have e' : (∑ i ∈ range (p-1), -(signed p (i+1))*chain (U6 p) [false,false] i)=word (U6 p) [2] (p-1) + word (U6 p) [1,1] (p-1) :=
    by simpa only [signed,pow_succ,mul_neg_one,neg_mul,neg_neg] using e
  have h := bin_integral_2 (p:R6 p) (nil6 p) (U6 p) (signed p) (p-1) (by simp [signed])
    (fun i hi => signed_step hi) (p-1) (le_refl _)
  rw [e'] at h
  change ((p:R6 p)^2*word (U6 p) [1,1] (p-1)) + (2)*((p:R6 p)^2*word (U6 p) [2] (p-1)) + (-1)*((p:R6 p)^3*word (U6 p) [2,1] (p-1)) + (-1)*((p:R6 p)^3*word (U6 p) [3] (p-1)) + ((p:R6 p)^4*word (U6 p) [2,1,1] (p-1)) + ((p:R6 p)^4*word (U6 p) [3,1] (p-1)) + (-1)*((p:R6 p)^5*word (U6 p) [2,1,1,1] (p-1)) + (-1)*((p:R6 p)^5*word (U6 p) [3,1,1] (p-1))=0
  linear_combination h

end A362728.HeightFour.Harmonic

end

/- heightfour.apery.Table -/
section

open Finset A362728.HeightThree.Expansion
namespace A362728.HeightFour.Harmonic
variable {R : Type*} [CommRing R]

theorem word_1 {p : ℕ} [Fact p.Prime] (hp : 7≤p) :
    30*x p [1]=(-10)*x p [1,2]+(5)*x p [1,4] := by
  apply (U6_unit (p:=p) (k:=2) (by decide) (by omega)).mul_left_cancel
  change (2:R6 p)*_=_
  linear_combination (30)*(ref_1 (p:=p)) + (10)*(prod_1_1 hp) + (10)*(ref_2 (p:=p)) + (-15)*(ref_112 (p:=p)) + (-25)*(ref_211 (p:=p)) + (60)*(ref_11 (p:=p)) + (10)*(ref_13 (p:=p)) + (-20)*(bin_111 hp) + (-20)*(bin_11 hp) + (-15)*(ref_121 (p:=p)) + (-40)*(ref_1111 (p:=p)) + (20)*(ref_21 (p:=p)) + (-10)*(ref_111 (p:=p)) + (-10)*(bin_22 hp) + (20)*(ref_11111 (p:=p)) + (30)*(ref_12 (p:=p)) + (10)*(prod_1_2 hp)

theorem word_11 {p : ℕ} [Fact p.Prime] (hp : 7≤p) :
    30*x p [1,1]=(-10)*x p [1,2]+(-1)*x p [1,4] := by
  apply (U6_unit (p:=p) (k:=4) (by decide) (by omega)).mul_left_cancel
  change (4:R6 p)*_=_
  linear_combination (-120)*(bin_1 hp) + (120)*(ref_1 (p:=p)) + (-2)*(ref_111 (p:=p)) + (98)*(ref_2 (p:=p)) + (-33)*(ref_112 (p:=p)) + (28)*(ref_11111 (p:=p)) + (-53)*(ref_211 (p:=p)) + (-33)*(ref_121 (p:=p)) + (42)*(ref_3 (p:=p)) + (80)*(prod_1_1 hp) + (192)*(ref_11 (p:=p)) + (20)*(ref_13 (p:=p)) + (-64)*(bin_111 hp) + (-112)*(bin_11 hp) + (-80)*(ref_1111 (p:=p)) + (88)*(ref_21 (p:=p)) + (-20)*(bin_22 hp) + (84)*(ref_12 (p:=p)) + (-48)*(bin_2 hp) + (-24)*(bin_12 hp) + (-12)*(prod_1_11 hp) + (8)*(prod_1_2 hp) + (6)*(prod_1_111 hp)

theorem word_2 {p : ℕ} [Fact p.Prime] (hp : 7≤p) :
    30*x p [2]=(20)*x p [1,2]+(2)*x p [1,4] := by
  apply (U6_unit (p:=p) (k:=2) (by decide) (by omega)).mul_left_cancel
  change (2:R6 p)*_=_
  linear_combination (-20)*(prod_1_1 hp) + (-98)*(ref_2 (p:=p)) + (33)*(ref_112 (p:=p)) + (53)*(ref_211 (p:=p)) + (-42)*(ref_3 (p:=p)) + (-192)*(ref_11 (p:=p)) + (-20)*(ref_13 (p:=p)) + (64)*(bin_111 hp) + (112)*(bin_11 hp) + (120)*(bin_1 hp) + (-120)*(ref_1 (p:=p)) + (33)*(ref_121 (p:=p)) + (80)*(ref_1111 (p:=p)) + (-88)*(ref_21 (p:=p)) + (2)*(ref_111 (p:=p)) + (20)*(bin_22 hp) + (-28)*(ref_11111 (p:=p)) + (-84)*(ref_12 (p:=p)) + (12)*(prod_1_11 hp) + (48)*(bin_2 hp) + (24)*(bin_12 hp) + (-8)*(prod_1_2 hp) + (-6)*(prod_1_111 hp)

theorem word_111 {p : ℕ} [Fact p.Prime] (hp : 7≤p) :
    30*x p [1,1,1]=(0)*x p [1,2]+(-12)*x p [1,4] := by
  apply (U6_unit (p:=p) (k:=2) (by decide) (by omega)).mul_left_cancel
  change (2:R6 p)*_=_
  linear_combination (18)*(ref_111 (p:=p)) + (-3)*(ref_112 (p:=p)) + (-48)*(bin_2 hp) + (108)*(ref_2 (p:=p)) + (-12)*(ref_11111 (p:=p)) + (-3)*(ref_121 (p:=p)) + (52)*(ref_3 (p:=p)) + (-72)*(bin_11 hp) + (72)*(ref_11 (p:=p)) + (24)*(ref_12 (p:=p)) + (48)*(ref_21 (p:=p)) + (-3)*(ref_211 (p:=p)) + (-120)*(bin_1 hp) + (120)*(ref_1 (p:=p)) + (-24)*(bin_12 hp) + (8)*(prod_1_11 hp) + (-24)*(bin_111 hp) + (-32)*(prod_1_2 hp) + (6)*(prod_1_111 hp)

theorem word_12 {p : ℕ} [Fact p.Prime] (_hp : 7≤p) :
    30*x p [1,2]=(30)*x p [1,2]+(0)*x p [1,4] := by
  ring

theorem word_21 {p : ℕ} [Fact p.Prime] (hp : 7≤p) :
    30*x p [2,1]=(-30)*x p [1,2]+(36)*x p [1,4] := by
  apply (U6_unit (p:=p) (k:=2) (by decide) (by omega)).mul_left_cancel
  change (2:R6 p)*_=_
  linear_combination (-72)*(ref_12 (p:=p)) + (-216)*(ref_11 (p:=p)) + (-324)*(ref_2 (p:=p)) + (144)*(bin_2 hp) + (360)*(bin_1 hp) + (-360)*(ref_1 (p:=p)) + (-54)*(ref_111 (p:=p)) + (9)*(ref_112 (p:=p)) + (36)*(ref_11111 (p:=p)) + (9)*(ref_121 (p:=p)) + (-156)*(ref_3 (p:=p)) + (216)*(bin_11 hp) + (-144)*(ref_21 (p:=p)) + (72)*(bin_111 hp) + (9)*(ref_211 (p:=p)) + (72)*(bin_12 hp) + (36)*(prod_1_11 hp) + (96)*(prod_1_2 hp) + (-18)*(prod_1_111 hp)

theorem word_3 {p : ℕ} [Fact p.Prime] (hp : 7≤p) :
    30*x p [3]=(0)*x p [1,2]+(-36)*x p [1,4] := by
  apply (U6_unit (p:=p) (k:=2) (by decide) (by omega)).mul_left_cancel
  change (2:R6 p)*_=_
  linear_combination (324)*(ref_2 (p:=p)) + (-36)*(prod_1_2 hp) + (72)*(ref_12 (p:=p)) + (216)*(ref_11 (p:=p)) + (-144)*(bin_2 hp) + (-360)*(bin_1 hp) + (360)*(ref_1 (p:=p)) + (54)*(ref_111 (p:=p)) + (-9)*(ref_112 (p:=p)) + (-36)*(ref_11111 (p:=p)) + (-9)*(ref_121 (p:=p)) + (156)*(ref_3 (p:=p)) + (-216)*(bin_11 hp) + (144)*(ref_21 (p:=p)) + (-72)*(bin_111 hp) + (-9)*(ref_211 (p:=p)) + (-72)*(bin_12 hp) + (-36)*(prod_1_11 hp) + (18)*(prod_1_111 hp)

theorem word_1111 {p : ℕ} [Fact p.Prime] (hp : 7≤p) :
    30*x p [1,1,1,1]=(0)*x p [1,2]+(-6)*x p [1,4] := by
  apply (U6_unit (p:=p) (k:=2) (by decide) (by omega)).mul_left_cancel
  change (2:R6 p)*_=_
  linear_combination (-36)*(bin_11 hp) + (-60)*(bin_1 hp) + (60)*(ref_1 (p:=p)) + (-6)*(ref_111 (p:=p)) + (54)*(ref_2 (p:=p)) + (-9)*(ref_112 (p:=p)) + (-9)*(ref_211 (p:=p)) + (-9)*(ref_121 (p:=p)) + (26)*(ref_3 (p:=p)) + (36)*(ref_11 (p:=p)) + (12)*(ref_12 (p:=p)) + (24)*(ref_21 (p:=p)) + (-24)*(bin_2 hp) + (-6)*(ref_11111 (p:=p)) + (-12)*(bin_12 hp) + (4)*(prod_1_11 hp) + (-12)*(bin_111 hp) + (-16)*(prod_1_2 hp) + (18)*(prod_1_111 hp)

theorem word_112 {p : ℕ} [Fact p.Prime] (hp : 7≤p) :
    30*x p [1,1,2]=(0)*x p [1,2]+(33)*x p [1,4] := by
  apply (U6_unit (p:=p) (k:=4) (by decide) (by omega)).mul_left_cancel
  change (4:R6 p)*_=_
  linear_combination (9)*(ref_112 (p:=p)) + (-48)*(bin_111 hp) + (426)*(ref_2 (p:=p)) + (-264)*(bin_11 hp) + (-480)*(bin_1 hp) + (480)*(ref_1 (p:=p)) + (-51)*(ref_211 (p:=p)) + (-51)*(ref_121 (p:=p)) + (120)*(ref_113 (p:=p)) + (194)*(ref_3 (p:=p)) + (228)*(ref_12 (p:=p)) + (216)*(ref_21 (p:=p)) + (60)*(ref_13 (p:=p)) + (-216)*(bin_2 hp) + (-120)*(bin_21 hp) + (504)*(ref_11 (p:=p)) + (66)*(ref_111 (p:=p)) + (-168)*(bin_12 hp) + (-44)*(prod_1_11 hp) + (-144)*(ref_11111 (p:=p)) + (-60)*(bin_22 hp) + (176)*(prod_1_2 hp) + (-60)*(ref_122 (p:=p)) + (42)*(prod_1_111 hp)

theorem word_121 {p : ℕ} [Fact p.Prime] (hp : 7≤p) :
    30*x p [1,2,1]=(0)*x p [1,2]+(-27)*x p [1,4] := by
  apply (U6_unit (p:=p) (k:=4) (by decide) (by omega)).mul_left_cancel
  change (4:R6 p)*_=_
  linear_combination (480)*(bin_1 hp) + (-480)*(ref_1 (p:=p)) + (-174)*(ref_111 (p:=p)) + (-474)*(ref_2 (p:=p)) + (-171)*(ref_112 (p:=p)) + (456)*(ref_11111 (p:=p)) + (-51)*(ref_121 (p:=p)) + (120)*(ref_122 (p:=p)) + (-240)*(ref_113 (p:=p)) + (-226)*(ref_3 (p:=p)) + (96)*(bin_11 hp) + (144)*(ref_11 (p:=p)) + (108)*(ref_12 (p:=p)) + (-360)*(ref_1111 (p:=p)) + (-24)*(ref_21 (p:=p)) + (60)*(ref_13 (p:=p)) + (-168)*(bin_111 hp) + (-111)*(ref_211 (p:=p)) + (76)*(prod_1_11 hp) + (384)*(bin_2 hp) + (312)*(bin_12 hp) + (60)*(bin_22 hp) + (-304)*(prod_1_2 hp) + (240)*(bin_21 hp) + (-78)*(prod_1_111 hp) + (120)*(prod_1_12 hp)

theorem word_13 {p : ℕ} [Fact p.Prime] (hp : 7≤p) :
    30*x p [1,3]=(0)*x p [1,2]+(-27)*x p [1,4] := by
  apply (U6_unit (p:=p) (k:=4) (by decide) (by omega)).mul_left_cancel
  change (4:R6 p)*_=_
  linear_combination (-12)*(ref_12 (p:=p)) + (144)*(ref_11 (p:=p)) + (-164)*(prod_1_11 hp) + (246)*(ref_111 (p:=p)) + (159)*(ref_112 (p:=p)) + (-336)*(bin_2 hp) + (786)*(ref_2 (p:=p)) + (-444)*(ref_11111 (p:=p)) + (99)*(ref_121 (p:=p)) + (434)*(ref_3 (p:=p)) + (-264)*(bin_11 hp) + (216)*(ref_21 (p:=p)) + (-60)*(ref_13 (p:=p)) + (72)*(bin_111 hp) + (99)*(ref_211 (p:=p)) + (-600)*(bin_1 hp) + (600)*(ref_1 (p:=p)) + (-288)*(bin_12 hp) + (60)*(bin_22 hp) + (360)*(ref_1111 (p:=p)) + (176)*(prod_1_2 hp) + (102)*(prod_1_111 hp) + (-120)*(prod_1_12 hp) + (-60)*(ref_122 (p:=p)) + (120)*(ref_113 (p:=p)) + (-120)*(bin_21 hp)

theorem word_211 {p : ℕ} [Fact p.Prime] (hp : 7≤p) :
    30*x p [2,1,1]=(0)*x p [1,2]+(18)*x p [1,4] := by
  apply (U6_unit (p:=p) (k:=2) (by decide) (by omega)).mul_left_cancel
  change (2:R6 p)*_=_
  linear_combination (156)*(bin_111 hp) + (-192)*(ref_2 (p:=p)) + (228)*(bin_11 hp) + (240)*(bin_1 hp) + (-240)*(ref_1 (p:=p)) + (117)*(ref_211 (p:=p)) + (87)*(ref_121 (p:=p)) + (-88)*(ref_3 (p:=p)) + (-216)*(ref_12 (p:=p)) + (180)*(ref_1111 (p:=p)) + (-192)*(ref_21 (p:=p)) + (-60)*(ref_13 (p:=p)) + (12)*(bin_2 hp) + (-468)*(ref_11 (p:=p)) + (78)*(ref_111 (p:=p)) + (117)*(ref_112 (p:=p)) + (-24)*(bin_12 hp) + (-32)*(prod_1_11 hp) + (-132)*(ref_11111 (p:=p)) + (128)*(prod_1_2 hp) + (6)*(prod_1_111 hp) + (-60)*(prod_1_12 hp) + (-30)*(ref_122 (p:=p)) + (60)*(ref_113 (p:=p)) + (-60)*(bin_21 hp)

theorem word_22 {p : ℕ} [Fact p.Prime] (hp : 7≤p) :
    30*x p [2,2]=(0)*x p [1,2]+(-12)*x p [1,4] := by
  apply (U6_unit (p:=p) (k:=2) (by decide) (by omega)).mul_left_cancel
  change (2:R6 p)*_=_
  linear_combination (-648)*(ref_11 (p:=p)) + (-582)*(ref_2 (p:=p)) + (192)*(bin_2 hp) + (540)*(bin_1 hp) + (-540)*(ref_1 (p:=p)) + (-102)*(ref_111 (p:=p)) + (-3)*(ref_112 (p:=p)) + (138)*(ref_11111 (p:=p)) + (27)*(ref_121 (p:=p)) + (-298)*(ref_3 (p:=p)) + (348)*(bin_11 hp) + (-312)*(ref_21 (p:=p)) + (-60)*(ref_13 (p:=p)) + (96)*(bin_111 hp) + (57)*(ref_211 (p:=p)) + (156)*(bin_12 hp) + (-112)*(prod_1_2 hp) + (-276)*(ref_12 (p:=p)) + (88)*(prod_1_11 hp) + (-54)*(prod_1_111 hp) + (60)*(prod_1_12 hp) + (30)*(ref_122 (p:=p)) + (-60)*(ref_113 (p:=p)) + (60)*(bin_21 hp)

theorem word_31 {p : ℕ} [Fact p.Prime] (hp : 7≤p) :
    30*x p [3,1]=(0)*x p [1,2]+(3)*x p [1,4] := by
  apply (U6_unit (p:=p) (k:=4) (by decide) (by omega)).mul_left_cancel
  change (4:R6 p)*_=_
  linear_combination (-84)*(prod_1_11 hp) + (66)*(ref_111 (p:=p)) + (1224)*(ref_11 (p:=p)) + (-171)*(ref_112 (p:=p)) + (-336)*(bin_2 hp) + (1026)*(ref_2 (p:=p)) + (96)*(ref_11111 (p:=p)) + (-171)*(ref_121 (p:=p)) + (474)*(ref_3 (p:=p)) + (-864)*(bin_11 hp) + (588)*(ref_12 (p:=p)) + (576)*(ref_21 (p:=p)) + (180)*(ref_13 (p:=p)) + (-408)*(bin_111 hp) + (-231)*(ref_211 (p:=p)) + (-1200)*(bin_1 hp) + (1200)*(ref_1 (p:=p)) + (-168)*(bin_12 hp) + (-60)*(bin_22 hp) + (-360)*(ref_1111 (p:=p)) + (-144)*(prod_1_2 hp) + (42)*(prod_1_111 hp)

theorem word_4 {p : ℕ} [Fact p.Prime] (hp : 7≤p) :
    30*x p [4]=(0)*x p [1,2]+(24)*x p [1,4] := by
  linear_combination (12)*(prod_1_2 hp) + (-138)*(ref_2 (p:=p)) + (-24)*(ref_12 (p:=p)) + (-72)*(ref_11 (p:=p)) + (48)*(bin_2 hp) + (120)*(bin_1 hp) + (-120)*(ref_1 (p:=p)) + (-18)*(ref_111 (p:=p)) + (3)*(ref_112 (p:=p)) + (12)*(ref_11111 (p:=p)) + (3)*(ref_121 (p:=p)) + (-72)*(ref_3 (p:=p)) + (72)*(bin_11 hp) + (-48)*(ref_21 (p:=p)) + (24)*(bin_111 hp) + (3)*(ref_211 (p:=p)) + (24)*(bin_12 hp) + (12)*(prod_1_11 hp) + (-6)*(prod_1_111 hp)

theorem word_11111 {p : ℕ} [Fact p.Prime] (_hp : 7≤p) :
    30*x p [1,1,1,1,1]=(0)*x p [1,2]+(0)*x p [1,4] := by
  linear_combination (15)*(ref_11111 (p:=p))

theorem word_1112 {p : ℕ} [Fact p.Prime] (hp : 7≤p) :
    30*x p [1,1,1,2]=(0)*x p [1,2]+(30)*x p [1,4] := by
  apply (U6_unit (p:=p) (k:=2) (by decide) (by omega)).mul_left_cancel
  change (2:R6 p)*_=_
  linear_combination (-60)*(bin_12 hp) + (90)*(ref_2 (p:=p)) + (45)*(ref_112 (p:=p)) + (60)*(bin_111 hp) + (-60)*(bin_1 hp) + (60)*(ref_1 (p:=p)) + (-150)*(ref_11111 (p:=p)) + (45)*(ref_211 (p:=p)) + (15)*(ref_121 (p:=p)) + (-30)*(ref_122 (p:=p)) + (50)*(ref_3 (p:=p)) + (120)*(ref_1111 (p:=p)) + (-60)*(bin_2 hp) + (-60)*(bin_21 hp) + (60)*(ref_113 (p:=p)) + (30)*(prod_1_111 hp) + (30)*(ref_111 (p:=p)) + (-20)*(prod_1_11 hp) + (80)*(prod_1_2 hp)

theorem word_1121 {p : ℕ} [Fact p.Prime] (hp : 7≤p) :
    30*x p [1,1,2,1]=(0)*x p [1,2]+(-60)*x p [1,4] := by
  linear_combination (30)*(ref_1112 (p:=p)) + (-150)*(ref_1111 (p:=p)) + (-30)*(bin_121 hp) + (150)*(bin_1 hp) + (-150)*(ref_1 (p:=p)) + (-270)*(ref_2 (p:=p)) + (-90)*(ref_112 (p:=p)) + (195)*(ref_11111 (p:=p)) + (-15)*(ref_121 (p:=p)) + (45)*(ref_122 (p:=p)) + (-120)*(ref_113 (p:=p)) + (-160)*(ref_3 (p:=p)) + (-60)*(ref_11 (p:=p)) + (-60)*(ref_21 (p:=p)) + (30)*(ref_13 (p:=p)) + (-90)*(bin_111 hp) + (-60)*(ref_211 (p:=p)) + (90)*(bin_21 hp) + (150)*(bin_2 hp) + (120)*(bin_12 hp) + (60)*(prod_1_12 hp) + (-90)*(ref_111 (p:=p)) + (40)*(prod_1_11 hp) + (-160)*(prod_1_2 hp) + (-30)*(prod_1_111 hp)

theorem word_113 {p : ℕ} [Fact p.Prime] (hp : 7≤p) :
    30*x p [1,1,3]=(0)*x p [1,2]+(15)*x p [1,4] := by
  apply (U6_unit (p:=p) (k:=4) (by decide) (by omega)).mul_left_cancel
  change (4:R6 p)*_=_
  linear_combination (30)*(prod_1_111 hp) + (240)*(bin_11 hp) + (120)*(bin_1 hp) + (-120)*(ref_1 (p:=p)) + (150)*(ref_111 (p:=p)) + (90)*(ref_2 (p:=p)) + (195)*(ref_112 (p:=p)) + (135)*(ref_211 (p:=p)) + (135)*(ref_121 (p:=p)) + (90)*(ref_3 (p:=p)) + (-360)*(ref_11 (p:=p)) + (-180)*(ref_12 (p:=p)) + (360)*(ref_1111 (p:=p)) + (-120)*(ref_21 (p:=p)) + (-60)*(ref_13 (p:=p)) + (-120)*(bin_2 hp) + (-300)*(ref_11111 (p:=p)) + (-60)*(prod_1_11 hp) + (240)*(bin_111 hp) + (60)*(bin_22 hp) + (240)*(prod_1_2 hp) + (-120)*(prod_1_12 hp) + (-60)*(ref_122 (p:=p)) + (120)*(ref_113 (p:=p)) + (-120)*(bin_21 hp) + (-120)*(bin_12 hp)

theorem word_1211 {p : ℕ} [Fact p.Prime] (hp : 7≤p) :
    30*x p [1,2,1,1]=(0)*x p [1,2]+(60)*x p [1,4] := by
  linear_combination (30)*(bin_121 hp) + (-150)*(bin_1 hp) + (150)*(ref_1 (p:=p)) + (270)*(ref_2 (p:=p)) + (90)*(ref_112 (p:=p)) + (-195)*(ref_11111 (p:=p)) + (15)*(ref_121 (p:=p)) + (-45)*(ref_122 (p:=p)) + (120)*(ref_113 (p:=p)) + (160)*(ref_3 (p:=p)) + (60)*(ref_11 (p:=p)) + (120)*(ref_1111 (p:=p)) + (60)*(ref_21 (p:=p)) + (-30)*(ref_13 (p:=p)) + (90)*(bin_111 hp) + (60)*(ref_211 (p:=p)) + (-90)*(bin_21 hp) + (-150)*(bin_2 hp) + (-120)*(bin_12 hp) + (-60)*(ref_1112 (p:=p)) + (-60)*(prod_1_12 hp) + (90)*(ref_111 (p:=p)) + (-40)*(prod_1_11 hp) + (160)*(prod_1_2 hp) + (30)*(prod_1_111 hp)

theorem word_122 {p : ℕ} [Fact p.Prime] (hp : 7≤p) :
    30*x p [1,2,2]=(0)*x p [1,2]+(-45)*x p [1,4] := by
  apply (U6_unit (p:=p) (k:=4) (by decide) (by omega)).mul_left_cancel
  change (4:R6 p)*_=_
  linear_combination (180)*(ref_122 (p:=p)) + (-60)*(bin_22 hp) + (720)*(bin_1 hp) + (-720)*(ref_1 (p:=p)) + (-990)*(ref_2 (p:=p)) + (-105)*(ref_112 (p:=p)) + (480)*(ref_11111 (p:=p)) + (-45)*(ref_121 (p:=p)) + (-550)*(ref_3 (p:=p)) + (240)*(bin_11 hp) + (-720)*(ref_11 (p:=p)) + (-300)*(ref_12 (p:=p)) + (-360)*(ref_1111 (p:=p)) + (-360)*(ref_21 (p:=p)) + (-120)*(bin_111 hp) + (-45)*(ref_211 (p:=p)) + (240)*(bin_21 hp) + (480)*(bin_2 hp) + (360)*(bin_12 hp) + (-90)*(prod_1_111 hp) + (-210)*(ref_111 (p:=p)) + (-60)*(ref_13 (p:=p)) + (100)*(prod_1_11 hp) + (-400)*(prod_1_2 hp) + (120)*(prod_1_12 hp) + (-120)*(ref_113 (p:=p))

theorem word_131 {p : ℕ} [Fact p.Prime] (_hp : 7≤p) :
    30*x p [1,3,1]=(0)*x p [1,2]+(0)*x p [1,4] := by
  linear_combination (-15)*(ref_121 (p:=p)) + (-15)*(ref_122 (p:=p))

theorem word_14 {p : ℕ} [Fact p.Prime] (_hp : 7≤p) :
    30*x p [1,4]=(0)*x p [1,2]+(30)*x p [1,4] := by
  ring

theorem word_2111 {p : ℕ} [Fact p.Prime] (hp : 7≤p) :
    30*x p [2,1,1,1]=(0)*x p [1,2]+(-30)*x p [1,4] := by
  apply (U6_unit (p:=p) (k:=2) (by decide) (by omega)).mul_left_cancel
  change (2:R6 p)*_=_
  linear_combination (60)*(bin_12 hp) + (-90)*(ref_2 (p:=p)) + (-45)*(ref_112 (p:=p)) + (-60)*(bin_111 hp) + (60)*(bin_1 hp) + (-60)*(ref_1 (p:=p)) + (150)*(ref_11111 (p:=p)) + (60)*(ref_1112 (p:=p)) + (-45)*(ref_211 (p:=p)) + (-15)*(ref_121 (p:=p)) + (30)*(ref_122 (p:=p)) + (-50)*(ref_3 (p:=p)) + (-120)*(ref_1111 (p:=p)) + (60)*(bin_2 hp) + (60)*(bin_21 hp) + (-60)*(ref_113 (p:=p)) + (-30)*(prod_1_111 hp) + (-30)*(ref_111 (p:=p)) + (20)*(prod_1_11 hp) + (-80)*(prod_1_2 hp)

theorem word_212 {p : ℕ} [Fact p.Prime] (_hp : 7≤p) :
    30*x p [2,1,2]=(0)*x p [1,2]+(0)*x p [1,4] := by
  linear_combination (-15)*(ref_122 (p:=p)) + (-30)*(ref_113 (p:=p)) + (-15)*(ref_211 (p:=p)) + (-15)*(ref_112 (p:=p))

theorem word_221 {p : ℕ} [Fact p.Prime] (hp : 7≤p) :
    30*x p [2,2,1]=(0)*x p [1,2]+(45)*x p [1,4] := by
  apply (U6_unit (p:=p) (k:=4) (by decide) (by omega)).mul_left_cancel
  change (4:R6 p)*_=_
  linear_combination (60)*(bin_22 hp) + (-720)*(bin_1 hp) + (720)*(ref_1 (p:=p)) + (990)*(ref_2 (p:=p)) + (105)*(ref_112 (p:=p)) + (-480)*(ref_11111 (p:=p)) + (45)*(ref_121 (p:=p)) + (550)*(ref_3 (p:=p)) + (-240)*(bin_11 hp) + (720)*(ref_11 (p:=p)) + (300)*(ref_12 (p:=p)) + (360)*(ref_1111 (p:=p)) + (360)*(ref_21 (p:=p)) + (120)*(bin_111 hp) + (45)*(ref_211 (p:=p)) + (-240)*(bin_21 hp) + (-480)*(bin_2 hp) + (-360)*(bin_12 hp) + (90)*(prod_1_111 hp) + (210)*(ref_111 (p:=p)) + (60)*(ref_13 (p:=p)) + (-100)*(prod_1_11 hp) + (400)*(prod_1_2 hp) + (-120)*(prod_1_12 hp) + (-60)*(ref_122 (p:=p)) + (120)*(ref_113 (p:=p))

theorem word_23 {p : ℕ} [Fact p.Prime] (hp : 7≤p) :
    30*x p [2,3]=(0)*x p [1,2]+(-60)*x p [1,4] := by
  apply (U6_unit (p:=p) (k:=2) (by decide) (by omega)).mul_left_cancel
  change (2:R6 p)*_=_
  linear_combination (240)*(ref_21 (p:=p)) + (540)*(ref_11 (p:=p)) + (240)*(ref_12 (p:=p)) + (60)*(prod_1_12 hp) + (-165)*(ref_112 (p:=p)) + (-90)*(ref_111 (p:=p)) + (120)*(ref_2 (p:=p)) + (270)*(ref_11111 (p:=p)) + (30)*(ref_122 (p:=p)) + (-60)*(ref_113 (p:=p)) + (20)*(ref_3 (p:=p)) + (-300)*(bin_11 hp) + (-165)*(ref_211 (p:=p)) + (60)*(bin_21 hp) + (-300)*(bin_1 hp) + (300)*(ref_1 (p:=p)) + (60)*(bin_12 hp) + (40)*(prod_1_11 hp) + (-160)*(prod_1_2 hp) + (-30)*(prod_1_111 hp) + (-135)*(ref_121 (p:=p)) + (-360)*(ref_1111 (p:=p)) + (-240)*(bin_111 hp) + (-60)*(bin_22 hp) + (60)*(ref_13 (p:=p))

theorem word_311 {p : ℕ} [Fact p.Prime] (hp : 7≤p) :
    30*x p [3,1,1]=(0)*x p [1,2]+(-15)*x p [1,4] := by
  apply (U6_unit (p:=p) (k:=4) (by decide) (by omega)).mul_left_cancel
  change (4:R6 p)*_=_
  linear_combination (-30)*(prod_1_111 hp) + (-240)*(bin_11 hp) + (-120)*(bin_1 hp) + (120)*(ref_1 (p:=p)) + (-150)*(ref_111 (p:=p)) + (-90)*(ref_2 (p:=p)) + (-195)*(ref_112 (p:=p)) + (-135)*(ref_211 (p:=p)) + (-135)*(ref_121 (p:=p)) + (-90)*(ref_3 (p:=p)) + (360)*(ref_11 (p:=p)) + (180)*(ref_12 (p:=p)) + (-360)*(ref_1111 (p:=p)) + (120)*(ref_21 (p:=p)) + (60)*(ref_13 (p:=p)) + (120)*(bin_2 hp) + (300)*(ref_11111 (p:=p)) + (60)*(prod_1_11 hp) + (-240)*(bin_111 hp) + (-60)*(bin_22 hp) + (-240)*(prod_1_2 hp) + (120)*(prod_1_12 hp) + (60)*(ref_122 (p:=p)) + (120)*(bin_21 hp) + (120)*(bin_12 hp)

theorem word_32 {p : ℕ} [Fact p.Prime] (hp : 7≤p) :
    30*x p [3,2]=(0)*x p [1,2]+(60)*x p [1,4] := by
  apply (U6_unit (p:=p) (k:=2) (by decide) (by omega)).mul_left_cancel
  change (2:R6 p)*_=_
  linear_combination (-60)*(prod_1_12 hp) + (165)*(ref_112 (p:=p)) + (90)*(ref_111 (p:=p)) + (-120)*(ref_2 (p:=p)) + (-270)*(ref_11111 (p:=p)) + (-30)*(ref_122 (p:=p)) + (60)*(ref_113 (p:=p)) + (-20)*(ref_3 (p:=p)) + (300)*(bin_11 hp) + (-360)*(ref_11 (p:=p)) + (-180)*(ref_21 (p:=p)) + (165)*(ref_211 (p:=p)) + (-60)*(bin_21 hp) + (300)*(bin_1 hp) + (-300)*(ref_1 (p:=p)) + (-60)*(bin_12 hp) + (-40)*(prod_1_11 hp) + (160)*(prod_1_2 hp) + (30)*(prod_1_111 hp) + (135)*(ref_121 (p:=p)) + (360)*(ref_1111 (p:=p)) + (240)*(bin_111 hp) + (60)*(bin_22 hp) + (-120)*(ref_12 (p:=p))

theorem word_41 {p : ℕ} [Fact p.Prime] (_hp : 7≤p) :
    30*x p [4,1]=(0)*x p [1,2]+(-30)*x p [1,4] := by
  linear_combination (-30)*(ref_13 (p:=p)) + (-30)*(ref_12 (p:=p)) + (-30)*(ref_11 (p:=p))

theorem word_5 {p : ℕ} [Fact p.Prime] (_hp : 7≤p) :
    30*x p [5]=(0)*x p [1,2]+(0)*x p [1,4] := by
  linear_combination (15)*(ref_3 (p:=p)) + (15)*(ref_2 (p:=p))

end A362728.HeightFour.Harmonic

end

/- heightfour.Reduced -/
section

open Finset A362728.HeightThree A362728.HeightThree.Shift A362728.HeightTwo.Terminating
open A362728.HeightFour.Digits A362728.HeightFour.Expansion A362728.HeightFour.Harmonic
namespace A362728.HeightFour.Endpoints

def prefValue (p : ℕ) : D6 p :=
  A362728.HeightFour.Expansion.evalWords (p:D6 p) (recip6 p) Family.twoFirst.L Family.twoFirst.L (p-1)

set_option maxHeartbeats 2200000 in
theorem reduced_baseUpper {p : ℕ} [Fact p.Prime] (h7 : 7≤p) :
    30*(wordValue .baseUpper p)=(-50)*x p [1,2]+(70)*x p [1,4] := by
  have form : wordValue .baseUpper p=(-2)*x p [1] + (2)*x p [1,1] + (-1)*x p [2] + (-2)*x p [1,1,1] + (1)*x p [1,2] + (2)*x p [2,1] + (3)*x p [3] + (2)*x p [1,1,1,1] + (-1)*x p [1,1,2] + (-2)*x p [1,2,1] + (-3)*x p [1,3] + (-2)*x p [2,1,1] + (1)*x p [2,2] + (-2)*x p [3,1] + (-2)*x p [1,1,1,1,1] + (1)*x p [1,1,1,2] + (2)*x p [1,1,2,1] + (3)*x p [1,1,3] + (2)*x p [1,2,1,1] + (-1)*x p [1,2,2] + (2)*x p [1,3,1] + (2)*x p [2,1,1,1] + (-1)*x p [2,1,2] + (-2)*x p [2,2,1] + (-3)*x p [2,3] + (2)*x p [3,1,1] + (-1)*x p [3,2] := by
    norm_num [wordValue,prefValue,A362728.HeightFour.Expansion.evalWords,Family.L,Family.D,coeff5,x,List.sum_cons,show recip6 p=U6 p from rfl]
    ring
  rw [form]
  linear_combination (-2)*word_1 (p:=p) h7 + (2)*word_11 (p:=p) h7 + (-1)*word_2 (p:=p) h7 + (-2)*word_111 (p:=p) h7 + (1)*word_12 (p:=p) h7 + (2)*word_21 (p:=p) h7 + (3)*word_3 (p:=p) h7 + (2)*word_1111 (p:=p) h7 + (-1)*word_112 (p:=p) h7 + (-2)*word_121 (p:=p) h7 + (-3)*word_13 (p:=p) h7 + (-2)*word_211 (p:=p) h7 + (1)*word_22 (p:=p) h7 + (-2)*word_31 (p:=p) h7 + (-2)*word_11111 (p:=p) h7 + (1)*word_1112 (p:=p) h7 + (2)*word_1121 (p:=p) h7 + (3)*word_113 (p:=p) h7 + (2)*word_1211 (p:=p) h7 + (-1)*word_122 (p:=p) h7 + (2)*word_131 (p:=p) h7 + (2)*word_2111 (p:=p) h7 + (-1)*word_212 (p:=p) h7 + (-2)*word_221 (p:=p) h7 + (-3)*word_23 (p:=p) h7 + (2)*word_311 (p:=p) h7 + (-1)*word_32 (p:=p) h7

set_option maxHeartbeats 2200000 in
theorem reduced_baseLower {p : ℕ} [Fact p.Prime] (h7 : 7≤p) :
    30*(wordValue .baseLower p)=(50)*x p [1,2]+(50)*x p [1,4] := by
  have form : wordValue .baseLower p=(1)*x p [1] + (-1)*x p [1,1] + (-2)*x p [2] + (1)*x p [1,1,1] + (2)*x p [1,2] + (-1)*x p [2,1] + (1)*x p [3] + (-1)*x p [1,1,1,1] + (-2)*x p [1,1,2] + (1)*x p [1,2,1] + (-1)*x p [1,3] + (1)*x p [2,1,1] + (2)*x p [2,2] + (1)*x p [3,1] + (1)*x p [1,1,1,1,1] + (2)*x p [1,1,1,2] + (-1)*x p [1,1,2,1] + (1)*x p [1,1,3] + (-1)*x p [1,2,1,1] + (-2)*x p [1,2,2] + (-1)*x p [1,3,1] + (-1)*x p [2,1,1,1] + (-2)*x p [2,1,2] + (1)*x p [2,2,1] + (-1)*x p [2,3] + (-1)*x p [3,1,1] + (-2)*x p [3,2] := by
    norm_num [wordValue,prefValue,A362728.HeightFour.Expansion.evalWords,Family.L,Family.D,coeff5,x,List.sum_cons,show recip6 p=U6 p from rfl]
    ring
  rw [form]
  linear_combination (1)*word_1 (p:=p) h7 + (-1)*word_11 (p:=p) h7 + (-2)*word_2 (p:=p) h7 + (1)*word_111 (p:=p) h7 + (2)*word_12 (p:=p) h7 + (-1)*word_21 (p:=p) h7 + (1)*word_3 (p:=p) h7 + (-1)*word_1111 (p:=p) h7 + (-2)*word_112 (p:=p) h7 + (1)*word_121 (p:=p) h7 + (-1)*word_13 (p:=p) h7 + (1)*word_211 (p:=p) h7 + (2)*word_22 (p:=p) h7 + (1)*word_31 (p:=p) h7 + (1)*word_11111 (p:=p) h7 + (2)*word_1112 (p:=p) h7 + (-1)*word_1121 (p:=p) h7 + (1)*word_113 (p:=p) h7 + (-1)*word_1211 (p:=p) h7 + (-2)*word_122 (p:=p) h7 + (-1)*word_131 (p:=p) h7 + (-1)*word_2111 (p:=p) h7 + (-2)*word_212 (p:=p) h7 + (1)*word_221 (p:=p) h7 + (-1)*word_23 (p:=p) h7 + (-1)*word_311 (p:=p) h7 + (-2)*word_32 (p:=p) h7

set_option maxHeartbeats 2200000 in
theorem reduced_shiftUpper {p : ℕ} [Fact p.Prime] (h7 : 7≤p) :
    30*(wordValue .shiftUpper p)=(-150)*x p [1,2]+(570)*x p [1,4] := by
  have form : wordValue .shiftUpper p=(-3)*x p [2] + (-3)*x p [1,2] + (3)*x p [3] + (-3)*x p [1,1,2] + (3)*x p [1,3] + (27)*x p [2,2] + (12)*x p [4] + (-3)*x p [1,1,1,2] + (3)*x p [1,1,3] + (27)*x p [1,2,2] + (12)*x p [1,4] + (27)*x p [2,1,2] + (-27)*x p [2,3] + (3)*x p [3,2] + (-12)*x p [5] := by
    norm_num [wordValue,prefValue,A362728.HeightFour.Expansion.evalWords,Family.L,Family.D,coeff5,x,List.sum_cons,show recip6 p=U6 p from rfl]
    ring
  rw [form]
  linear_combination (-3)*word_2 (p:=p) h7 + (-3)*word_12 (p:=p) h7 + (3)*word_3 (p:=p) h7 + (-3)*word_112 (p:=p) h7 + (3)*word_13 (p:=p) h7 + (27)*word_22 (p:=p) h7 + (12)*word_4 (p:=p) h7 + (-3)*word_1112 (p:=p) h7 + (3)*word_113 (p:=p) h7 + (27)*word_122 (p:=p) h7 + (12)*word_14 (p:=p) h7 + (27)*word_212 (p:=p) h7 + (-27)*word_23 (p:=p) h7 + (3)*word_32 (p:=p) h7 + (-12)*word_5 (p:=p) h7

set_option maxHeartbeats 2200000 in
theorem reduced_shiftLower {p : ℕ} [Fact p.Prime] (h7 : 7≤p) :
    30*(wordValue .shiftLower p)=(-350)*x p [1,2]+(250)*x p [1,4] := by
  have form : wordValue .shiftLower p=(-1)*x p [1] + (-1)*x p [1,1] + (-2)*x p [2] + (-1)*x p [1,1,1] + (-2)*x p [1,2] + (9)*x p [2,1] + (7)*x p [3] + (-1)*x p [1,1,1,1] + (-2)*x p [1,1,2] + (9)*x p [1,2,1] + (7)*x p [1,3] + (9)*x p [2,1,1] + (18)*x p [2,2] + (1)*x p [3,1] + (8)*x p [4] + (-1)*x p [1,1,1,1,1] + (-2)*x p [1,1,1,2] + (9)*x p [1,1,2,1] + (7)*x p [1,1,3] + (9)*x p [1,2,1,1] + (18)*x p [1,2,2] + (1)*x p [1,3,1] + (8)*x p [1,4] + (9)*x p [2,1,1,1] + (18)*x p [2,1,2] + (-81)*x p [2,2,1] + (-63)*x p [2,3] + (1)*x p [3,1,1] + (2)*x p [3,2] + (-36)*x p [4,1] + (-28)*x p [5] := by
    norm_num [wordValue,prefValue,A362728.HeightFour.Expansion.evalWords,Family.L,Family.D,coeff5,x,List.sum_cons,show recip6 p=U6 p from rfl]
    ring
  rw [form]
  linear_combination (-1)*word_1 (p:=p) h7 + (-1)*word_11 (p:=p) h7 + (-2)*word_2 (p:=p) h7 + (-1)*word_111 (p:=p) h7 + (-2)*word_12 (p:=p) h7 + (9)*word_21 (p:=p) h7 + (7)*word_3 (p:=p) h7 + (-1)*word_1111 (p:=p) h7 + (-2)*word_112 (p:=p) h7 + (9)*word_121 (p:=p) h7 + (7)*word_13 (p:=p) h7 + (9)*word_211 (p:=p) h7 + (18)*word_22 (p:=p) h7 + (1)*word_31 (p:=p) h7 + (8)*word_4 (p:=p) h7 + (-1)*word_11111 (p:=p) h7 + (-2)*word_1112 (p:=p) h7 + (9)*word_1121 (p:=p) h7 + (7)*word_113 (p:=p) h7 + (9)*word_1211 (p:=p) h7 + (18)*word_122 (p:=p) h7 + (1)*word_131 (p:=p) h7 + (8)*word_14 (p:=p) h7 + (9)*word_2111 (p:=p) h7 + (18)*word_212 (p:=p) h7 + (-81)*word_221 (p:=p) h7 + (-63)*word_23 (p:=p) h7 + (1)*word_311 (p:=p) h7 + (2)*word_32 (p:=p) h7 + (-36)*word_41 (p:=p) h7 + (-28)*word_5 (p:=p) h7

set_option maxHeartbeats 2200000 in
theorem reduced_twoFirst {p : ℕ} [Fact p.Prime] (h7 : 7≤p) :
    30*(wordValue .twoFirst p)=(3200)*x p [1,2]+(45920)*x p [1,4] := by
  have form : wordValue .twoFirst p=(-80)*x p [2] + (160)*x p [1,2] + (160)*x p [3] + (-320)*x p [1,1,2] + (-320)*x p [1,3] + (320)*x p [2,2] + (640)*x p [1,1,1,2] + (640)*x p [1,1,3] + (-640)*x p [1,2,2] + (-640)*x p [2,1,2] + (-640)*x p [2,3] + (-640)*x p [3,2] := by
    norm_num [wordValue,prefValue,A362728.HeightFour.Expansion.evalWords,Family.L,Family.D,coeff5,x,List.sum_cons,show recip6 p=U6 p from rfl]
    ring
  rw [form]
  linear_combination (-80)*word_2 (p:=p) h7 + (160)*word_12 (p:=p) h7 + (160)*word_3 (p:=p) h7 + (-320)*word_112 (p:=p) h7 + (-320)*word_13 (p:=p) h7 + (320)*word_22 (p:=p) h7 + (640)*word_1112 (p:=p) h7 + (640)*word_113 (p:=p) h7 + (-640)*word_122 (p:=p) h7 + (-640)*word_212 (p:=p) h7 + (-640)*word_23 (p:=p) h7 + (-640)*word_32 (p:=p) h7

set_option maxHeartbeats 2200000 in
theorem reduced_twoPref {p : ℕ} [Fact p.Prime] (h7 : 7≤p) :
    30*(prefValue p)=(-100)*x p [1,2]+(-214)*x p [1,4] := by
  have form : prefValue p=(-2)*x p [1] + (4)*x p [1,1] + (-4)*x p [2] + (-8)*x p [1,1,1] + (8)*x p [1,2] + (8)*x p [2,1] + (8)*x p [3] + (16)*x p [1,1,1,1] + (-16)*x p [1,1,2] + (-16)*x p [1,2,1] + (-16)*x p [1,3] + (-16)*x p [2,1,1] + (16)*x p [2,2] + (-16)*x p [3,1] + (-32)*x p [1,1,1,1,1] + (32)*x p [1,1,1,2] + (32)*x p [1,1,2,1] + (32)*x p [1,1,3] + (32)*x p [1,2,1,1] + (-32)*x p [1,2,2] + (32)*x p [1,3,1] + (32)*x p [2,1,1,1] + (-32)*x p [2,1,2] + (-32)*x p [2,2,1] + (-32)*x p [2,3] + (32)*x p [3,1,1] + (-32)*x p [3,2] := by
    norm_num [wordValue,prefValue,A362728.HeightFour.Expansion.evalWords,Family.L,Family.D,coeff5,x,List.sum_cons,show recip6 p=U6 p from rfl]
    ring
  rw [form]
  linear_combination (-2)*word_1 (p:=p) h7 + (4)*word_11 (p:=p) h7 + (-4)*word_2 (p:=p) h7 + (-8)*word_111 (p:=p) h7 + (8)*word_12 (p:=p) h7 + (8)*word_21 (p:=p) h7 + (8)*word_3 (p:=p) h7 + (16)*word_1111 (p:=p) h7 + (-16)*word_112 (p:=p) h7 + (-16)*word_121 (p:=p) h7 + (-16)*word_13 (p:=p) h7 + (-16)*word_211 (p:=p) h7 + (16)*word_22 (p:=p) h7 + (-16)*word_31 (p:=p) h7 + (-32)*word_11111 (p:=p) h7 + (32)*word_1112 (p:=p) h7 + (32)*word_1121 (p:=p) h7 + (32)*word_113 (p:=p) h7 + (32)*word_1211 (p:=p) h7 + (-32)*word_122 (p:=p) h7 + (32)*word_131 (p:=p) h7 + (32)*word_2111 (p:=p) h7 + (-32)*word_212 (p:=p) h7 + (-32)*word_221 (p:=p) h7 + (-32)*word_23 (p:=p) h7 + (32)*word_311 (p:=p) h7 + (-32)*word_32 (p:=p) h7

set_option maxHeartbeats 2200000 in
theorem reduced_twoSecond {p : ℕ} [Fact p.Prime] (h7 : 7≤p) :
    30*(wordValue .twoSecond p)=(3200)*x p [1,2]+(43040)*x p [1,4] := by
  have form : wordValue .twoSecond p=(-80)*x p [2] + (160)*x p [1,2] + (320)*x p [3] + (-320)*x p [1,1,2] + (-640)*x p [1,3] + (160)*x p [2,2] + (-720)*x p [4] + (640)*x p [1,1,1,2] + (1280)*x p [1,1,3] + (-320)*x p [1,2,2] + (1440)*x p [1,4] + (-320)*x p [2,1,2] + (-640)*x p [2,3] + (-1120)*x p [3,2] + (1280)*x p [5] := by
    norm_num [wordValue,prefValue,A362728.HeightFour.Expansion.evalWords,Family.L,Family.D,coeff5,x,List.sum_cons,show recip6 p=U6 p from rfl]
    ring
  rw [form]
  linear_combination (-80)*word_2 (p:=p) h7 + (160)*word_12 (p:=p) h7 + (320)*word_3 (p:=p) h7 + (-320)*word_112 (p:=p) h7 + (-640)*word_13 (p:=p) h7 + (160)*word_22 (p:=p) h7 + (-720)*word_4 (p:=p) h7 + (640)*word_1112 (p:=p) h7 + (1280)*word_113 (p:=p) h7 + (-320)*word_122 (p:=p) h7 + (1440)*word_14 (p:=p) h7 + (-320)*word_212 (p:=p) h7 + (-640)*word_23 (p:=p) h7 + (-1120)*word_32 (p:=p) h7 + (1280)*word_5 (p:=p) h7

end A362728.HeightFour.Endpoints

end

/- heightfour.TwoBlock -/
section

open Finset A362728.HeightThree.Shift A362728.HeightTwo.Terminating
namespace A362728.HeightFour.Profiles
namespace PrivHeightfourTwoblock
end PrivHeightfourTwoblock
open PrivHeightfourTwoblock

def pref {R : Type*} [CommMonoid R] (l : ℕ → R) (n : ℕ) := ∏ i ∈ range n, l i

def accumulated {R : Type*} [CommRing R] (l d : ℕ → R) (n : ℕ) :=
  ∑ i ∈ range n, pref l i*d i

private theorem PrivHeightfourTwoblock.append {R : Type*} [CommRing R] (l d : ℕ → R) (n z : ℕ) :
    accumulated l d (n+1+z) = accumulated l d n + pref l n*d n +
      pref l n*l n*accumulated (fun i => l (n+1+i)) (fun i => d (n+1+i)) z := by
  unfold accumulated
  rw [sum_range_add,sum_range_succ]
  congr 1
  rw [mul_sum]
  apply sum_congr rfl
  intro i _
  dsimp only
  have h : pref l (n+1+i)=pref l n*l n*pref (fun j => l (n+1+j)) i := by
    unfold pref
    rw [prod_range_add,prod_range_succ]
  rw [h,mul_assoc]

def twoL (N : ℕ) (i : ℕ) := lrat (2*N) 0 (i+1)
def twoD (N : ℕ) (i : ℕ) : ℚ :=
  4*frat (2*N) 0 (i+1)+8*grat (2*N) 0 (i+1)+8*(twoL N i-1)

/-- The two true Apéry endpoints use only two unit blocks and the central term. -/
theorem double_profile (N : ℕ) (hN : 3≤N) :
    4*B ℚ (2*N)+8*B ℚ (2*N-1) =
      20+accumulated (twoL N) (twoD N) (N-1) +80*pref (twoL N) (N-1)+
      3*pref (twoL N) (N-1)*accumulated (fun i => twoL N (N+i)) (fun i => twoD N (N+i)) (N-1) := by
  let M := 2*N
  have hm : 3≤M := by dsimp [M]; omega
  have hm0 : 0<M := by omega
  have mpos : (M:ℚ)≠0 := by exact_mod_cast hm0.ne'
  have npos : (N:ℚ)≠0 := by exact_mod_cast (show N≠0 by omega)
  have ea : padded M 0 (M+1)=B ℚ M := by
    simp only [padded,Nat.cast_succ,zero_add,add_sub_cancel_right]
    exact A362728.HeightThree.ShiftBase.positive_row M M hm le_rfl
  have eb : padded M 0 M=B ℚ (M-1) := by
    have he := A362728.HeightThree.ShiftBase.positive_row M (M-1) hm (by omega)
    rw [Nat.cast_sub (by omega : 1≤M),Nat.cast_one] at he
    simpa only [padded,zero_add] using he
  have h := profile_rows 4 8 0 M hm0
  rw [ea,eb,zero_add] at h
  have fe : frat M 0 M=2 := by unfold frat; field_simp; ring
  rw [profile,fe] at h
  have sumrep : 4*B ℚ M+8*B ℚ (M-1)=20+accumulated (twoL N) (twoD N) (M-1) := by
    dsimp only [accumulated,twoD,twoL,pref]
    dsimp only [M,lprefix] at h
    push_cast at h
    simpa only [M,show (4:ℚ)*2=8 by norm_num,show (4:ℚ)+8+8=20 by norm_num] using h
  have e : (N-1)+1=N := by omega
  have midL : twoL N (N-1)=3 := by
    unfold twoL lrat
    rw [Nat.cast_sub (by omega : 1≤N),Nat.cast_one,sub_add_cancel]
    field_simp; ring
  have midD : twoD N (N-1)=80 := by
    unfold twoD
    rw [midL]
    unfold frat grat
    rw [Nat.cast_sub (by omega : 1≤N),Nat.cast_one,sub_add_cancel]
    field_simp; ring
  rw [show 2*N=M by rfl,sumrep,show M-1=(N-1)+1+(N-1) by dsimp [M]; omega,
    append,midL,midD,e]
  ring

end A362728.HeightFour.Profiles

end

/- heightfour.ProfileRows -/
section

open Finset A362728.HeightThree A362728.HeightThree.Shift A362728.HeightTwo.Terminating
open A362728.HeightFour.Profiles
namespace A362728.HeightFour.Endpoints
namespace PrivHeightfourProfilerows
end PrivHeightfourProfilerows
open PrivHeightfourProfilerows

private theorem PrivHeightfourProfilerows.profile_split (q : Family) (N : ℕ) (hN : 0<N)
    (b : (q.b:ℚ)=q.a+1) (e : (q.r:ℚ)*frat (q.b*N) (q.a*N) N=q.e)
    (shift : q.offset=0) :
    q.r*padded N (q.a*N) (N+1)+q.t*padded N (q.a*N) N =
        (q.r+q.t+q.e:ℚ)+terms q N := by
  rw [profile_rows _ _ _ _ hN,show (q.a:ℚ)*N+N=q.b*N by rw [b]; ring]
  simp only [profile,e,terms,localL,localD,shift,Int.cast_zero,zero_mul,zero_add,lprefix]

private theorem PrivHeightfourProfilerows.base_rows (N : ℕ) (hN : 3≤N) :
    padded N 0 (N+1)=B ℚ N ∧ padded N 0 N=B ℚ (N-1) := by
  have h := ShiftBase.positive_row N (N-1) hN (by omega)
  rw [Nat.cast_sub (by omega : 1≤N),Nat.cast_one] at h
  exact ⟨by simpa only [padded,zero_add,Nat.cast_succ,add_sub_cancel_right] using
    ShiftBase.positive_row N N hN le_rfl, by simpa only [padded,zero_add] using h⟩

theorem simple_profile (N : ℕ) (hN : 3≤N) :
    B ℚ N=3+terms .baseUpper N ∧ B ℚ (N-1)=1+terms .baseLower N ∧
    padded N (-2*N) (N+1)=1+terms .shiftUpper N ∧ padded N (-2*N) N=1+terms .shiftLower N := by
  have hn : (N:ℚ)≠0 := Nat.cast_ne_zero.mpr (by omega)
  have fe : frat N 0 N=2 := by unfold frat; field_simp; ring
  have fs : frat (-(N:ℚ)) (-2*N) N=0 := by unfold frat; rw [neg_div,div_self hn]; norm_num
  obtain ⟨u,v⟩ := base_rows N hN
  have hu := profile_split .baseUpper N (by omega) (by norm_num [Family.a,Family.b])
    (by simpa [Family.r,Family.b,Family.a,Family.e] using fe) rfl
  have hv := profile_split .baseLower N (by omega) (by norm_num [Family.a,Family.b])
    (by simp [Family.r,Family.e]) rfl
  have hs := profile_split .shiftUpper N (by omega) (by norm_num [Family.a,Family.b])
    (by simpa [Family.r,Family.b,Family.a,Family.e] using fs) rfl
  have ht := profile_split .shiftLower N (by omega) (by norm_num [Family.a,Family.b])
    (by simp [Family.r,Family.e]) rfl
  norm_num [Family.r,Family.t,Family.a,Family.e,u,v] at hu hv hs ht
  exact ⟨hu,hv,by simpa only [neg_mul] using hs,by simpa only [neg_mul] using ht⟩

theorem large_profile (N : ℕ) (hN : 3≤N) :
    let P := ∏ i ∈ range (N-1), localL .twoFirst N (i+1)
    4*B ℚ (2*N)+8*B ℚ (2*N-1)=20+terms .twoFirst N+80*P+3*P*terms .twoSecond N := by
  have h := double_profile N hN
  dsimp only
  simpa [accumulated,pref,terms,twoL,twoD,localL,localD,Family.a,Family.b,Family.offset,
    Family.r,Family.t,Family.e,add_assoc] using h

end A362728.HeightFour.Endpoints

end

/- heightfour.EndpointValues -/
section

open Finset A362728.HeightThree A362728.HeightThree.Shift A362728.HeightTwo.Terminating
open A362728.HeightFour.Digits A362728.HeightFour.Harmonic
namespace A362728.HeightFour.Endpoints
namespace PrivHeightfourEndpointvalues
end PrivHeightfourEndpointvalues
open PrivHeightfourEndpointvalues

theorem unit30 {p : ℕ} [Fact p.Prime] (h7 : 7≤p) : IsUnit (30:D6 p) := by
  convert ((U6_unit (p:=p) (k:=2) (by decide) (by omega)).mul
    (U6_unit (p:=p) (k:=3) (by decide) (by omega))).mul
    (U6_unit (p:=p) (k:=5) (by decide) (by omega)) using 1; norm_num

private theorem PrivHeightfourEndpointvalues.norm_val {p : ℕ} [Fact p.Prime] (h7 : 7≤p)
    {c v t : D6 p} (he : 30*v=10*t) : c+v=c+t*(3:D6 p)⁻¹ := by
  have h3 := ZMod.mul_inv_of_unit _ (U6_unit (p:=p) (k:=3) (by decide) (by omega))
  apply (unit30 h7).mul_left_cancel
  linear_combination he-10*t*h3

private theorem PrivHeightfourEndpointvalues.plus_const {p : ℕ} {r q : ℚ} {v : D6 p} (c : ℕ)
    (he : r=(c:ℚ)+q) (hv : Residue.agrees q v) : Residue.agrees r ((c:D6 p)+v) := by
  rw [he]; exact Residue.add (Residue.nat c) hv

theorem base_upper_value {p : ℕ} [Fact p.Prime] (h7 : 7≤p) :
    Residue.agrees (B ℚ p) (3+(-5*x p [1,2]+7*x p [1,4])*(3:D6 p)⁻¹) := by
  have e := plus_const 3 (simple_profile p (by omega)).1 (terms_agree .baseUpper)
  norm_num only [Nat.cast_ofNat] at e
  rw [norm_val h7 (c:=3) (v:=wordValue .baseUpper p) (t:= -5*x p [1,2]+7*x p [1,4])
    (by linear_combination reduced_baseUpper h7)] at e
  exact e

theorem base_lower_value {p : ℕ} [Fact p.Prime] (h7 : 7≤p) :
    Residue.agrees (B ℚ (p-1)) (1+(5*x p [1,2]+5*x p [1,4])*(3:D6 p)⁻¹) := by
  have e := plus_const 1 (simple_profile p (by omega)).2.1 (terms_agree .baseLower)
  rw [Nat.cast_one] at e
  rw [norm_val h7 (c:=1) (v:=wordValue .baseLower p) (t:=5*x p [1,2]+5*x p [1,4])
    (by linear_combination reduced_baseLower h7)] at e
  exact e

theorem shift_upper_value {p : ℕ} [Fact p.Prime] (h7 : 7≤p) :
    Residue.agrees (padded p (-2*p) (p+1)) (1+(-15*x p [1,2]+57*x p [1,4])*(3:D6 p)⁻¹) := by
  have e := plus_const 1 (simple_profile p (by omega)).2.2.1 (terms_agree .shiftUpper)
  rw [Nat.cast_one] at e
  rw [norm_val h7 (c:=1) (v:=wordValue .shiftUpper p) (t:= -15*x p [1,2]+57*x p [1,4])
    (by linear_combination reduced_shiftUpper h7)] at e
  exact e

theorem shift_lower_value {p : ℕ} [Fact p.Prime] (h7 : 7≤p) :
    Residue.agrees (padded p (-2*p) p) (1+(-35*x p [1,2]+25*x p [1,4])*(3:D6 p)⁻¹) := by
  have e := plus_const 1 (simple_profile p (by omega)).2.2.2 (terms_agree .shiftLower)
  rw [Nat.cast_one] at e
  rw [norm_val h7 (c:=1) (v:=wordValue .shiftLower p) (t:= -35*x p [1,2]+25*x p [1,4])
    (by linear_combination reduced_shiftLower h7)] at e
  exact e

/-- Multiplying two positive-weight combinations gives zero in the working ring. -/
theorem sqzero {p : ℕ} (s t u v : D6 p) :
    (s*x p [1,2]+t*x p [1,4])*(u*x p [1,2]+v*x p [1,4])=0 := by
  let z : D6 p := p
  let a := HeightThree.Expansion.word (U6 p) [2,1] (p-1)
  let b := HeightThree.Expansion.word (U6 p) [4,1] (p-1)
  change (s*(z^3*a)+t*(z^5*b))*(u*(z^3*a)+v*(z^5*b))=0
  linear_combination ((s*a+t*z^2*b)*(u*a+v*z^2*b))*nil6 p

theorem double_value {p : ℕ} [Fact p.Prime] (h7 : 7≤p) :
    Residue.agrees (4*B ℚ (2*p)+8*B ℚ (2*p-1))
      (100+(480*x p [1,2]+15792*x p [1,4])*(3:D6 p)⁻¹) := by
  let a := wordValue .twoFirst p
  let b := wordValue .twoSecond p
  let v := prefValue p
  let X := x p [1,2]
  let Y := x p [1,4]
  have hp := pref_agrees (p:=p) .twoFirst
  change Residue.agrees _ (1+v) at hp
  have S := Residue.add
    (Residue.add (Residue.add (Residue.nat (R:=D6 p) 20) (terms_agree (p:=p) .twoFirst))
        (Residue.mul (Residue.nat 80) hp))
    (Residue.mul (Residue.mul (Residue.nat 3) hp) (terms_agree .twoSecond))
  norm_num only [Nat.cast_ofNat] at S
  rw [←large_profile p (by omega)] at S
  have ea : 30*a=3200*X+45920*Y := reduced_twoFirst h7
  have eb : 30*b=3200*X+43040*Y := reduced_twoSecond h7
  have ev : 30*v= -100*X-214*Y := by linear_combination reduced_twoPref h7
  have e0 : v*b=0 := by
    apply (unit30 h7).mul_left_cancel
    apply (unit30 h7).mul_left_cancel
    have hr := sqzero (p:=p) (-100) (-214) 3200 43040
    change (-100*X + -214*Y)*(3200*X+43040*Y)=0 at hr
    linear_combination 30*b*ev + (-100*X-214*Y)*eb+hr
  have h3 := ZMod.mul_inv_of_unit _ (U6_unit (p:=p) (k:=3) (by decide) (by omega))
  have result : 20+a+80*(1+v)+3*(1+v)*b=100+(480*X+15792*Y)*(3:D6 p)⁻¹ := by
    apply (unit30 h7).mul_left_cancel
    linear_combination ea+80*ev+3*eb+90*e0-10*(480*X+15792*Y)*h3
  change Residue.agrees _ (20+a+80*(1+v)+3*(1+v)*b) at S
  rw [result] at S
  exact S
end A362728.HeightFour.Endpoints

end

/- heightfour.TrueSample -/
section

open Finset A362728.HeightTwo.Terminating A362728.HeightThree.Shift
namespace A362728.HeightFour.Sample

/-- The true Apéry block and the translated terminating block, with their common abscissa. -/
def trueMoment (N : ℕ) : ℚ := ∑ j ∈ range (N-1),
  (2*B ℚ (N+j+1)-B ℚ (N+j))*
  (2*padded N (-2*N) (N+1-(j+1))-padded N (-2*N) (N-(j+1)))/((N:ℚ)+j+1)^2

theorem true_flux (N : ℕ) (hn : 0<N) :
    16*(N:ℚ)^2*trueMoment N = 4*B ℚ (2*N)+8*B ℚ (2*N-1)
      -65*B ℚ N*padded N (-2*N) (N+1)
      +(32*B ℚ N-B ℚ (N-1))*padded N (-2*N) N := by
  let s : ℚ := N
  let t : ℚ := -2*s
  let F (i : ℕ) := B ℚ (N+i-1)
  let G := padded N t
  let V (i : ℕ) := t^4/(s+i)^2
  have ss : s ≠ 0 := by dsimp [s]; exact_mod_cast hn.ne'
  have hf (i : ℕ) (_ : i<N) : recRow (s+i) 0 0 (F i) (F (i+1)) (F (i+2)) := by
    have h := apery_rec (R:=ℚ) (N+i)
    simp only [F,recRow,mul_zero,add_zero,sub_zero,
      show N+(i+1)-1=N+i by omega,show N+(i+2)-1=N+i+1 by omega]
    simpa only [Nat.cast_add,s] using h
  have hg (i : ℕ) (hi : i<N) : recRow (-(s+i)-1) (V (i+1)) (V i)
      (G (N-(i+1))) (G (N-i)) (G (N+1-i)) := by
    have hidx : t+((N-(i+1):ℕ):ℚ)= -(s+i)-1 := by
      rw [Nat.cast_sub (by omega : i+1≤N),Nat.cast_succ]; dsimp [t,s]; ring
    have hpos : 0 < s+(i:ℚ) := by dsimp [s]; positivity
    have h := row_rec N (N-(i+1)) (by omega) t
      (by rw [hidx]; linarith) (by rw [hidx]; linarith)
    rw [hidx] at h
    unfold G padded V
    have ha : t+((N-i:ℕ):ℚ)-1= -(s+i)-1 := by
      rw [Nat.cast_sub (by omega : i≤N)]; dsimp [t,s]; ring
    have hb : t+((N+1-i:ℕ):ℚ)-1= -(s+i)-1+1 := by
      rw [Nat.cast_sub (by omega : i≤N+1),Nat.cast_succ]; dsimp [t,s]; ring
    rw [hidx,ha,hb]
    convert h using 2 <;> push_cast <;> ring
  have h := sum_flux N s (fun _ => 0) V F G hf hg
  conv_lhs at h => rw [show N=N-1+1 by omega,sum_range_succ']
  simp only [show N-1+1=N by omega,Nat.sub_zero,zero_add] at h
  have vN : V N=4*s^2 := by change (-2*s)^4/(s+s)^2=_; field_simp; ring
  have v0 : V 0=16*s^2 := by dsimp [V,t]; simp only [add_zero]; field_simp; ring
  have g1 : G 1=1 := by simpa only [G,padded,Nat.cast_one,add_sub_cancel_right] using rows_at_start N t
  have f0 : F 0=B ℚ (N-1) := by simp [F]
  have f1 : F 1=B ℚ N := by simp [F]
  have fn : F N=B ℚ (2*N-1) := by simp only [F,two_mul]
  have fn1 : F (N+1)=B ℚ (2*N) := by dsimp only [F]; congr 1; omega
  have interior : (∑ j ∈ range (N-1), (V (j+1)-0)*(2*F (j+2)-F (j+1))*
       (2*G (N+1-(j+1))-G (N-(j+1)))) = 16*s^4*trueMoment N := by
    rw [trueMoment,mul_sum]
    apply sum_congr rfl
    intro j _
    dsimp only [F,G,V,t,s]
    rw [show N+(j+2)-1=N+j+1 by omega,show N+(j+1)-1=N+j by omega]
    push_cast
    ring
  rw [interior,v0,vN,f0,f1,fn,fn1,g1] at h
  unfold flux at h
  change 16*s^2*trueMoment N=_ 
  apply mul_left_cancel₀ (pow_ne_zero 2 ss)
  dsimp only [G,t] at h
  dsimp only [s] at *
  linear_combination h

end A362728.HeightFour.Sample

end

/- heightfour.kernel.Transport -/
section

open Finset A362728.HeightTwo.Terminating
namespace A362728.HeightFour.Transport
namespace PrivKernelTransport
end PrivKernelTransport
open PrivKernelTransport

variable {R : Type*} [CommRing R]

/-- Expansion through the cubic term in a translation by a multiple of P. -/
def Jet (P : R) (f : R → R) : Prop :=
  ∃ a b c d : R, ∀ t, f t=a+(P*t)*b+(P*t)^2*c+(P*t)^3*d

private theorem PrivKernelTransport.const_jet (P a : R) : Jet P (fun _ => a) := ⟨a,0,0,0,fun _ => by ring⟩

private theorem PrivKernelTransport.translate_jet (P : R) : Jet P (fun t => P*t) := ⟨0,1,0,0,fun _ => by ring⟩

private theorem PrivKernelTransport.add_jet {P : R} {f g : R → R} (hf : Jet P f) (hg : Jet P g) :
    Jet P (fun t => f t+g t) := by
  obtain ⟨a,b,c,d,h⟩ := hf
  obtain ⟨e,i,j,k,l⟩ := hg
  exact ⟨a+e,b+i,c+j,d+k,fun t => by simp only [h,l]; ring⟩

private theorem PrivKernelTransport.sub_jet {P : R} {f g : R → R} (hf : Jet P f) (hg : Jet P g) :
    Jet P (fun t => f t-g t) := by
  obtain ⟨a,b,c,d,h⟩ := hf
  obtain ⟨e,i,j,k,l⟩ := hg
  exact ⟨a-e,b-i,c-j,d-k,fun t => by simp only [h,l]; ring⟩

private theorem PrivKernelTransport.mul_jet {P : R} (hP : P^4=0) {f g : R → R} (hf : Jet P f) (hg : Jet P g) :
    Jet P (fun t => f t*g t) := by
  obtain ⟨a,b,c,d,h⟩ := hf
  obtain ⟨e,i,j,k,l⟩ := hg
  refine ⟨a*e,b*e+a*i,c*e+b*i+a*j,d*e+c*i+b*j+a*k,fun t => ?_⟩
  simp only [h,l]
  linear_combination (t^4*(b*k+c*j+d*i+(P*t)*(c*k+d*j)+(P*t)^2*(d*k)))*hP

private theorem PrivKernelTransport.sq_jet {P : R} (hP : P^4=0) {f : R → R} (hf : Jet P f) :
    Jet P (fun t => (f t)^2) := by simpa only [pow_two] using mul_jet hP hf hf

private theorem PrivKernelTransport.flip_jet {P : R} {f : R → R} (hf : Jet P f) :
    Jet P (fun t => f (-1-t)) := by
  obtain ⟨a,b,c,d,h⟩ := hf
  exact ⟨a-P*b+P^2*c-P^3*d,-b+2*P*c-3*P^2*d,c-3*P*d,-d,fun t => by simp only [h]; ring⟩

private theorem PrivKernelTransport.sum_jet {α : Type*} (s : Finset α) (P : R) (f : α → R → R)
    (hf : ∀ i ∈ s, Jet P (f i)) : Jet P (fun t => ∑ i ∈ s, f i t) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [sum_empty] using const_jet P 0
  | insert a s ha ih =>
    simp only [sum_insert ha]
    exact add_jet (hf _ (mem_insert_self ..)) (ih (fun i hi => hf _ (mem_insert_of_mem hi)))

theorem quadratic_of_reflection {P : R} {f : R → R} (hf : Jet P f) (six : IsUnit (6:R))
    (hm : f (-1)=f 0) (hn : f (-2)=f 1) (t : R) :
    2*(f t-f 0)=t*(t+1)*(f 1-f 0) := by
  obtain ⟨a,b,c,d,h⟩ := hf
  rw [h,h] at hm hn
  simp only [h]
  have hd : 6*(P^3*d)=0 := by linear_combination 3*hm-hn
  have hd0 : P^3*d=0 := six.mul_left_cancel (by rw [hd,mul_zero])
  linear_combination (t^2-t)*hm+(2*t^3-2*t)*hd0

theorem affine_scaled {P : R} (hP : P^4=0) {f : R → R} (hf : Jet P f) (t : R) :
    P^2*f t=P^2*f 0+t*(P^2*(f 1-f 0)) := by
  obtain ⟨a,b,c,d,h⟩ := hf
  simp only [h]
  linear_combination ((t^2-t)*c+P*(t^3-t)*d)*hP

abbrev R4 (p : ℕ) := ZMod (p^4)

private theorem PrivKernelTransport.quartic (p : ℕ) : (p:R4 p)^4=0 := by rw [←Nat.cast_pow,ZMod.natCast_self]

private theorem PrivKernelTransport.nat_unit {p i : ℕ} (hp : p.Prime) (hi : 0 < i) (hip : i < p) : IsUnit (i:R4 p) :=
  (ZMod.isUnit_natCast_iff_not_dvd_pow hp (by decide : 0 < 4)).mpr (Nat.not_dvd_of_pos_of_lt hi hip)

theorem shifted_unit {p i : ℕ} (hp : p.Prime) (hi : 0 < i) (hip : i < p) (t : R4 p) :
    IsUnit ((i:R4 p)+p*t) :=
  (IsNilpotent.isUnit_add_left_of_commute ⟨4,by rw [mul_pow,quartic,zero_mul]⟩
    (nat_unit hp hi hip) (Commute.all _ _))

private theorem PrivKernelTransport.inv_shift_jet {p i : ℕ} (hp : p.Prime) (hi : 0 < i) (hip : i < p) :
    Jet (p:R4 p) (fun t => ((i:R4 p)+(p:R4 p)*t)⁻¹) := by
  let x : R4 p := i
  have hx : x*x⁻¹=1 := ZMod.mul_inv_of_unit _ (nat_unit hp hi hip)
  refine ⟨x⁻¹,-(x⁻¹)^2,(x⁻¹)^3,-(x⁻¹)^4,fun t => ?_⟩
  let s : R4 p := p*t
  have hs : s^4=0 := by rw [show s^4=(p:R4 p)^4*t^4 by dsimp [s]; ring,quartic,zero_mul]
  have u := shifted_unit hp hi hip t
  apply u.mul_left_cancel
  rw [ZMod.mul_inv_of_unit _ u]
  change 1=(x+s)*(x⁻¹+s*(-(x⁻¹)^2)+s^2*(x⁻¹)^3+s^3*(-(x⁻¹)^4))
  linear_combination -(1-s*x⁻¹+s^2*(x⁻¹)^2-s^3*(x⁻¹)^3)*hx+(x⁻¹)^4*hs

/-- Solve the shifted Apéry recurrence with prescribed values at zero and one. -/
def seq {p : ℕ} (s a b : R4 p) : ℕ → R4 p
  | 0 => a
  | 1 => b
  | i+2 =>
    ((((i+2:ℕ):R4 p)+s)⁻¹)^2*
      ((11*(((i+1:ℕ):R4 p)+s)*(((i+2:ℕ):R4 p)+s)+3)*seq s a b (i+1)+
        (((i+1:ℕ):R4 p)+s)^2*seq s a b i)

def row (p : ℕ) (s : R4 p) := seq s 1 (3+5*s-5*s^3)
def second (p : ℕ) (s : R4 p) := seq s 0 (((1+s)⁻¹)^2)
def V {R : Type*} [Ring R] (v : ℕ → R) (i : ℕ) := 2*v i-v (i-1)

private theorem PrivKernelTransport.seq_jet {p : ℕ} (hp : p.Prime) (a b : R4 p → R4 p)
    (ha : Jet (p:R4 p) a) (hb : Jet (p:R4 p) b) (i : ℕ) (hi : i < p) :
    Jet (p:R4 p) (fun t => seq (p*t) (a t) (b t) i) := by
  induction i using Nat.strong_induction_on with
  | h i ih =>
    cases i with
    | zero => exact ha
    | succ k =>
      cases k with
      | zero => exact hb
      | succ k =>
        let P : R4 p := p
        have q : P^4=0 := quartic p
        have x := add_jet (const_jet P ((k+1:ℕ):R4 p)) (translate_jet P)
        have y := add_jet (const_jet P ((k+2:ℕ):R4 p)) (translate_jet P)
        apply mul_jet q (sq_jet q (inv_shift_jet hp (i:=k+2) (by omega) hi))
        apply add_jet
        · exact mul_jet q (add_jet (mul_jet q (mul_jet q (const_jet P 11) x) y) (const_jet P 3))
            (ih (k+1) (by omega) (by omega))
        · exact mul_jet q (sq_jet q x) (ih k (by omega) (by omega))

theorem row_jet {p i : ℕ} (hp : p.Prime) (hi : i < p) :
    Jet (p:R4 p) (fun t => row p (p*t) i) := by
  apply seq_jet hp _ _ (const_jet _ 1) _ i hi
  have s := translate_jet (p:R4 p)
  have q := quartic p
  have s3 : Jet (p:R4 p) (fun t => ((p:R4 p)*t)^3) := by
    simpa only [pow_succ] using mul_jet q (sq_jet q s) s
  exact sub_jet (add_jet (const_jet _ 3) (mul_jet q (const_jet _ 5) s)) (mul_jet q (const_jet _ 5) s3)

theorem second_jet {p i : ℕ} (hp : p.Prime) (hi : i < p) (h7 : 7≤p) :
    Jet (p:R4 p) (fun t => second p (p*t) i) := by
  apply seq_jet hp _ _ (const_jet _ 0) _ i hi
  simpa only [Nat.cast_one] using sq_jet (quartic p) (inv_shift_jet hp (i:=1) (by decide) (by omega))

theorem V_jet {p i : ℕ} (f : R4 p → ℕ → R4 p) (hi : i < p)
    (h : ∀ j, j < p → Jet (p:R4 p) (fun t => f (p*t) j)) :
    Jet (p:R4 p) (fun t => V (f (p*t)) i) :=
  sub_jet (mul_jet (quartic p) (const_jet _ 2) (h i hi)) (h (i-1) (by omega))

def moment (p : ℕ) (f g : R4 p → ℕ → R4 p) (t : R4 p) : R4 p :=
  ∑ j ∈ range (p-1), V (f (p*t)) (j+1)*V (g (p*(-1-t))) (p-(j+1))*
    ((((j+1:ℕ):R4 p)+p*t)⁻¹)^2

theorem moment_jet {p : ℕ} (hp : p.Prime) (f g : R4 p → ℕ → R4 p)
    (hf : ∀ j, j < p → Jet (p:R4 p) (fun t => f (p*t) j))
    (hg : ∀ j, j < p → Jet (p:R4 p) (fun t => g (p*t) j)) : Jet (p:R4 p) (moment p f g) := by
  apply sum_jet
  intro j hj
  have h := mem_range.mp hj
  exact mul_jet (quartic p) (mul_jet (quartic p) (V_jet f (by omega : j+1 < p) hf)
    (flip_jet (V_jet g (by omega : p-(j+1) < p) hg)))
    (sq_jet (quartic p) (inv_shift_jet hp (Nat.succ_pos _) (by omega)))

theorem moment_reflect {p : ℕ} (hp : p.Prime) (f g : R4 p → ℕ → R4 p) (t : R4 p) :
    moment p f g (-1-t)=moment p g f t := by
  rw [moment,moment,←sum_range_reflect]
  apply sum_congr rfl
  intro j hj
  have h := mem_range.mp hj
  let i := j+1
  have hip : i < p := by dsimp [i]; omega
  have hi : 0 < i := Nat.succ_pos j
  have e : p-1-1-j+1=p-i := by dsimp [i]; omega
  have ee : p-(p-i)=i := by omega
  have he : -1-(-1-t)=t := by ring
  have hc : ((p-i:ℕ):R4 p)+p*(-1-t) = -((i:R4 p)+p*t) := by
    rw [Nat.cast_sub (by omega : i≤p)]; ring
  let x : R4 p := (i:R4 p)+p*t
  have u : IsUnit x := shifted_unit hp hi hip t
  have inv : (-x)⁻¹= -x⁻¹ := by
    apply u.neg.mul_left_cancel
    rw [ZMod.mul_inv_of_unit _ u.neg,neg_mul_neg,ZMod.mul_inv_of_unit _ u]
  rw [e,ee,he,hc,inv,neg_sq]
  ring

theorem pure_interpolation {p : ℕ} (hp : p.Prime) (h7 : 7≤p) (t : R4 p) :
    2*(moment p (row p) (row p) t-moment p (row p) (row p) 0)=
      t*(t+1)*(moment p (row p) (row p) 1-moment p (row p) (row p) 0) := by
  let f := moment p (row p) (row p)
  have hf : Jet (p:R4 p) f := moment_jet hp _ _ (fun _ hi => row_jet hp hi) (fun _ hi => row_jet hp hi)
  apply quadratic_of_reflection hf (nat_unit hp (i:=6) (by decide) (by omega))
  · simpa only [sub_zero] using moment_reflect hp (row p) (row p) 0
  · simpa only [show (-1:R4 p)-1= -2 by ring] using moment_reflect hp (row p) (row p) 1

theorem mixed_interpolation {p : ℕ} (hp : p.Prime) (h7 : 7≤p) (t : R4 p) :
    (p:R4 p)^2*moment p (second p) (row p) t=(p:R4 p)^2*moment p (second p) (row p) 0+
       t*((p:R4 p)^2*(moment p (second p) (row p) 1-moment p (second p) (row p) 0)) := by
  exact affine_scaled (quartic p) (moment_jet hp _ _ (fun _ hi => second_jet hp hi h7)
    (fun _ hi => row_jet hp hi)) t

end A362728.HeightFour.Transport

end

/- heightfour.kernel.Block -/
section

open A362728.HeightTwo.Terminating OMA.S_oeis_a362728
namespace A362728.HeightFour.Transport

def boundary (p t : ℕ) : R4 p := B (R4 p) (p*t-1)-2*B (R4 p) (p*t)

theorem seq_rec {p : ℕ} (hp : p.Prime) (t a b : R4 p) (k : ℕ) (hk : k+2 < p) :
    (((k+2:ℕ):R4 p)+p*t)^2*seq ((p:R4 p)*t) a b (k+2) =
      (11*(((k+1:ℕ):R4 p)+p*t)*(((k+2:ℕ):R4 p)+p*t)+3)*seq ((p:R4 p)*t) a b (k+1)+
      (((k+1:ℕ):R4 p)+p*t)^2*seq ((p:R4 p)*t) a b k := by
  have u := shifted_unit hp (i:=k+2) (by omega) hk t
  rw [seq,←mul_assoc,←mul_pow,ZMod.mul_inv_of_unit _ u,one_pow,one_mul]

theorem block {p : ℕ} (hp : p.Prime) (_h7 : 7≤p) (t i : ℕ) (hi : i < p) :
    B (R4 p) (p*t+i)=B (R4 p) (p*t)*row p ((p:R4 p)*t) i +
      ((p:R4 p)*t)^2*boundary p t*second p ((p:R4 p)*t) i := by
  let s : R4 p := p*t
  let b := B (R4 p) (p*t)
  let d := boundary p t
  have hs : s^4=0 := by dsimp [s]; rw [mul_pow,←Nat.cast_pow,ZMod.natCast_self,zero_mul]
  change B (R4 p) (p*t+i)=b*row p s i+s^2*d*second p s i
  induction i using Nat.twoStepInduction with
  | zero => simp [row,second,seq,b]
  | one =>
    have hb := apery_rec (R:=R4 p) (p*t)
    rw [Nat.cast_mul] at hb
    change (s+1)^2*B (R4 p) (p*t+1)=(11*s*(s+1)+3)*b+s^2*B (R4 p) (p*t-1) at hb
    have u : IsUnit (1+s) := by simpa only [Nat.cast_one] using shifted_unit hp (i:=1) (by decide) (by omega) (t:R4 p)
    have hu := ZMod.mul_inv_of_unit _ u
    apply (u.pow 2).mul_left_cancel
    change (1+s)^2*B (R4 p) (p*t+1)=(1+s)^2*(b*(3+5*s-5*s^3)+s^2*d*(((1+s)⁻¹)^2))
    have inv : (1+s)^2*((1+s)⁻¹)^2=1 := by rw [←mul_pow,hu,one_pow]
    dsimp only [d,boundary] at *
    linear_combination hb-(s^2*(B (R4 p) (p*t-1)-2*b))*inv+(10+5*s)*b*hs
  | more k prev curr =>
    have hprev := prev (by omega)
    have hcurr := curr (by omega)
    have hb := apery_rec (R:=R4 p) (p*t+(k+1))
    rw [show p*t+(k+1)+1=p*t+(k+2) by omega,
      show p*t+(k+1)-1=p*t+k by omega,hcurr,hprev,Nat.cast_add,Nat.cast_mul] at hb
    have hr := seq_rec hp (t:R4 p) 1 (3+5*s-5*s^3) k hi
    have hc := seq_rec hp (t:R4 p) 0 (((1+s)⁻¹)^2) k hi
    have u := shifted_unit hp (i:=k+2) (by omega) hi (t:R4 p)
    apply (u.pow 2).mul_left_cancel
    change (((k+2:ℕ):R4 p)+s)^2*B (R4 p) (p*t+(k+2)) =
      (((k+2:ℕ):R4 p)+s)^2*(b*row p s (k+2)+s^2*d*second p s (k+2))
    change (s+((k+1:ℕ):R4 p)+1)^2*B (R4 p) (p*t+(k+2)) = _ at hb
    change _=(11*(s+((k+1:ℕ):R4 p))*(s+((k+1:ℕ):R4 p)+1)+3)*
      (b*row p s (k+1)+s^2*d*second p s (k+1))+
      (s+((k+1:ℕ):R4 p))^2*(b*row p s k+s^2*d*second p s k) at hb
    change (((k+2:ℕ):R4 p)+s)^2*row p s (k+2)=
      (11*(((k+1:ℕ):R4 p)+s)*(((k+2:ℕ):R4 p)+s)+3)*row p s (k+1)+
      (((k+1:ℕ):R4 p)+s)^2*row p s k at hr
    change (((k+2:ℕ):R4 p)+s)^2*second p s (k+2)=
      (11*(((k+1:ℕ):R4 p)+s)*(((k+2:ℕ):R4 p)+s)+3)*second p s (k+1)+
      (((k+1:ℕ):R4 p)+s)^2*second p s k at hc
    push_cast at hb hr hc ⊢
    linear_combination hb-b*hr-(s^2*d)*hc

theorem raw_block {p : ℕ} (hp : p.Prime) (h7 : 7≤p) (t i : ℕ) (hi : 0 < i) (hip : i < p) :
    5*(A108628 (p*t+i-1):R4 p)=B (R4 p) (p*t)*V (row p ((p:R4 p)*t)) i+
      ((p:R4 p)*t)^2*boundary p t*V (second p ((p:R4 p)*t)) i := by
  have h := congrArg (fun m : ℕ => (m:R4 p)) (five_mul_a108628 (p*t+i-1))
  rw [show p*t+i-1+1=p*t+i by omega] at h
  rw [show p*t+i-1=p*t+(i-1) by omega] at h ⊢
  push_cast at h
  change 5*(A108628 (p*t+(i-1)):R4 p)+B (R4 p) (p*t+(i-1))=2*B (R4 p) (p*t+i) at h
  rw [block hp h7 t i hip,block hp h7 t (i-1) (by omega)] at h
  unfold V
  linear_combination h

end A362728.HeightFour.Transport

end

/- heightfour.kernel.Sample -/
section

open Finset A362728.HeightTwo.Terminating A362728.HeightThree
open A362728.HeightFour.Transport (R4)
namespace A362728.HeightFour.Sample
namespace PrivKernelSample
end PrivKernelSample
open PrivKernelSample

def weight {p : ℕ} (s : R4 p) (k : ℕ) : R4 p :=
  ∏ j ∈ range k, ((((j+1:ℕ):R4 p)⁻¹)^3 - s^2*((((j+1:ℕ):R4 p)⁻¹)^5))

def row (p : ℕ) (s : R4 p) (i : ℕ) : R4 p :=
  ∑ k ∈ range p, Deform.term ((i:R4 p)+s) (s^2) (weight s) k

private def PrivKernelSample.vrow (p : ℕ) (s : R4 p) (i : ℕ) := 2*row p s i-row p s (i-1)

private theorem PrivKernelSample.nat_unit {p i : ℕ} (hp : p.Prime) (hi : 0 < i) (hip : i < p) : IsUnit (i:R4 p) :=
  (ZMod.isUnit_natCast_iff_not_dvd_pow hp (by decide : 0 < 4)).mpr (Nat.not_dvd_of_pos_of_lt hi hip)

private theorem PrivKernelSample.shift_unit {p i : ℕ} (hp : p.Prime) (hi : 0 < i) (hip : i < p) (s : R4 p) (hs : s^4=0) :
    IsUnit ((i:R4 p)+s) :=
  (IsNilpotent.isUnit_add_left_of_commute ⟨4,hs⟩ (nat_unit hp hi hip) (Commute.all _ _))

theorem weight_step {p j : ℕ} (hp : p.Prime) (hj : j+1 < p) (s : R4 p) (hs : s^4=0) :
    weight s (j+1)*((j:R4 p)+1)*(((j:R4 p)+1)^2+s^2)=weight s j := by
  let x : R4 p := j+1
  have hx : x*x⁻¹=1 := by
    simpa only [Nat.cast_succ,x] using ZMod.mul_inv_of_unit _ (nat_unit hp (Nat.succ_pos j) hj)
  have step : weight s (j+1)=weight s j*(x⁻¹^3-s^2*x⁻¹^5) := by
    simp only [weight,prod_range_succ _ j,Nat.cast_succ,x]
  rw [step]
  let a := weight s j
  change a*(x⁻¹^3-s^2*x⁻¹^5)*x*(x^2+s^2)=a
  linear_combination a*(1+x*x⁻¹+(x*x⁻¹)^2-s^2*x*x⁻¹^3*(x*x⁻¹+1))*hx -
    a*x*x⁻¹^5*hs

private theorem PrivKernelSample.term_zero {p i k : ℕ} (hik : i < k) (s : R4 p) :
    Deform.term ((i:R4 p)+s) (s^2) (weight s) k=0 := by
  have hz : Deform.down ((i:R4 p)+s) (s^2) k=0 := prod_eq_zero (mem_range.mpr hik) (by ring)
  rw [Deform.term,hz,mul_zero,zero_mul]

theorem row_truncate {p i : ℕ} (hi : i < p) (s : R4 p) :
    row p s i=∑ k ∈ range (i+1), Deform.term ((i:R4 p)+s) (s^2) (weight s) k := by
  unfold row
  have h := sum_range_add (Deform.term ((i:R4 p)+s) (s^2) (weight s)) (i+1) (p-(i+1))
  rw [show i+1+(p-(i+1))=p by omega] at h
  rw [h]
  rw [Finset.sum_eq_zero (f:=fun j => Deform.term ((i:R4 p)+s) (s^2) (weight s) (i+1+j))
      (fun j _ => term_zero (by omega) s),add_zero]

theorem row_initial {p : ℕ} (h7 : 7≤p) (s : R4 p) (hs : s^4=0) :
    row p s 0=1 ∧ row p s 1=3+5*s-5*s^3 := by
  rw [row_truncate (by omega : 0 < p),row_truncate (by omega : 1 < p)]
  norm_num [sum_range_succ,Deform.term,Deform.down,Deform.up,weight,prod_range_succ]
  linear_combination -2*hs

theorem row_rec {p i : ℕ} (hp : p.Prime) (hi : 0 < i) (hip : i+1 < p)
    (s : R4 p) (hs : s^4=0) :
    (((i:R4 p)+s)+1)^2*row p s (i+1)=
    (11*((i:R4 p)+s)*(((i:R4 p)+s)+1)+3)*row p s i+
      ((i:R4 p)+s)^2*row p s (i-1) := by
  let x := (i:R4 p)+s
  have wz := Deform.recurrence x (s^2) (weight s) (p-1)
    (fun j hj => weight_step hp (by omega) s hs) (term_zero (by omega : i < p-1) s)
  rw [show p-1+1=p by omega] at wz
  have xm : x-1=((i-1:ℕ):R4 p)+s := by dsimp [x]; rw [Nat.cast_sub (by omega : 1 ≤ i)]; push_cast; ring
  have xp : x+1=((i+1:ℕ):R4 p)+s := by dsimp [x]; push_cast; ring
  simp only [xp,xm] at wz
  change Deform.ca x (s^2)*row p s (i+1)=Deform.cb x (s^2)*row p s i+
    Deform.cc x (s^2)*row p s (i-1) at wz
  have h4 : (s^2)^2=0 := by linear_combination hs
  simp only [Deform.ca,Deform.cb,Deform.cc,h4,mul_zero,zero_mul,add_zero,sub_zero] at wz
  have ux := shift_unit hp hi (by omega) s hs
  have uy : IsUnit (x+1) := xp.symm ▸ shift_unit hp (Nat.succ_pos i) hip s hs
  apply ((ux.pow 2).mul (uy.pow 3)).mul_left_cancel
  change (x^2*(x+1)^3)*((x+1)^2*_)=(x^2*(x+1)^3)*((11*x*(x+1)+3)*_+x^2*_)
  linear_combination wz

theorem row_compare {p i : ℕ} (hp : p.Prime) (h7 : 7≤p) (t : R4 p) (hi : i < p) :
    row p (p*t) i=Transport.row p (p*t) i := by
  let s : R4 p := p*t
  have hs : s^4=0 := by dsimp only [s]; rw [mul_pow,show (p:R4 p)^4=0 by rw [←Nat.cast_pow,ZMod.natCast_self],zero_mul]
  obtain ⟨a,b⟩ := row_initial h7 s hs
  change row p s i=Transport.row p s i
  induction i using Nat.twoStepInduction with
  | zero => exact a
  | one => exact b
  | more k prev curr =>
    have h := row_rec hp (i:=k+1) (by omega) hi s hs
    have g := Transport.seq_rec hp t 1 (3+5*s-5*s^3) k hi
    rw [show k+1-1=k by omega,prev (by omega),curr (by omega)] at h
    have u := Transport.shifted_unit hp (i:=k+2) (by omega) hi t
    apply (u.pow 2).mul_left_cancel
    change (((k+2:ℕ):R4 p)+s)^2*row p s (k+2)=(((k+2:ℕ):R4 p)+s)^2*Transport.row p s (k+2)
    change (((k+2:ℕ):R4 p)+s)^2*Transport.row p s (k+2)=
      (11*(((k+1:ℕ):R4 p)+s)*(((k+2:ℕ):R4 p)+s)+3)*Transport.row p s (k+1)+
      (((k+1:ℕ):R4 p)+s)^2*Transport.row p s k at g
    push_cast at h g ⊢
    linear_combination h-g

private theorem PrivKernelSample.normalizer_agrees {p : ℕ} (hp : p.Prime) {a : ℚ} {s : R4 p}
    (ha : Residue.agrees a s) (hs : s^4=0) {k : ℕ} (hk : k < p) :
    Residue.agrees (Shift.normalizer a k) (weight s k) := by
  apply Residue.prod
  intro j hj
  have hlt := mem_range.mp hj
  let x : R4 p := j+1
  have hu : IsUnit ((j+1:ℕ):R4 p) :=
    (ZMod.isUnit_natCast_iff_not_dvd_pow hp (by decide : 0 < 4)).mpr
      (Nat.not_dvd_of_pos_of_lt (Nat.succ_pos j) (by omega))
  have hx : x*x⁻¹=1 := by simpa only [x,Nat.cast_succ] using ZMod.mul_inv_of_unit _ hu
  have hr : Residue.agrees ((j:ℚ)+1) x := Residue.add (Residue.nat j) Residue.one
  have h3 := Residue.mul hr (Residue.add (Residue.pow hr 2) (Residue.pow ha 2))
  apply Residue.inverse h3 (by positivity)
  simp only [Nat.cast_succ]
  change x*(x^2+s^2)*(x⁻¹^3-s^2*x⁻¹^5)=1
  linear_combination (1+x*x⁻¹+(x*x⁻¹)^2-s^2*x*x⁻¹^3*(x*x⁻¹+1))*hx-x*x⁻¹^5*hs

private theorem PrivKernelSample.rows_agree {p i : ℕ} (hp : p.Prime) {a : ℚ} {s : R4 p} (ha : Residue.agrees a s)
    (hs : s^4=0) (hi : i < p) : Residue.agrees (Shift.rows p a (a+i)) (row p s i) := by
  have zero : Deform.term (a+i) (a^2) (Shift.normalizer a) p=0 := by
    have hz : Deform.down (a+i) (a^2) p=0 := prod_eq_zero (mem_range.mpr hi) (by ring)
    simp only [Deform.term,hz,mul_zero,zero_mul]
  rw [Shift.rows,sum_range_succ,zero,add_zero]
  apply Residue.sum
  intro k hk
  have hx : Residue.agrees (a+i) ((i:R4 p)+s) := by rw [add_comm (i:R4 p)]; exact Residue.add ha (Residue.nat i)
  apply Residue.mul
  · apply Residue.mul (normalizer_agrees hp ha hs (mem_range.mp hk))
    apply Residue.prod
    intro j _
    exact Residue.sub (Residue.pow (Residue.sub hx (Residue.nat j)) 2) (Residue.pow ha 2)
  · apply Residue.prod
    intro j _
    exact Residue.add (Residue.add hx (Residue.nat j)) Residue.one

private theorem PrivKernelSample.vrow_agrees {p i : ℕ} (hp : p.Prime) {a : ℚ} {s : R4 p}
    (ha : Residue.agrees a s) (hs : s^4=0) (hi : 0 < i) (hip : i < p) :
    Residue.agrees (2*Shift.padded p a (i+1)-Shift.padded p a i) (vrow p s i) := by
  have hi' : ((i-1:ℕ):ℚ)=(i:ℚ)-1 := by rw [Nat.cast_sub (by omega : 1 ≤ i),Nat.cast_one]
  simp only [Shift.padded,Nat.cast_succ,←add_assoc,add_sub_cancel_right]
  rw [show a+i-1=a+((i-1:ℕ):ℚ) by rw [hi']; ring]
  apply Residue.sub (Residue.mul (by simpa using (Residue.nat (R:=R4 p) 2)) (rows_agree hp ha hs hip))
  exact rows_agree hp ha hs (by omega)

theorem moment_agrees {p : ℕ} (hp : p.Prime) (h7 : 7≤p) (t : ℕ) :
    Residue.agrees (∑ j ∈ range (p-1), Shift.w p ((p:ℚ)*t) (j+1)) (Transport.moment p (Transport.row p) (Transport.row p) (t:R4 p)) := by
  apply Residue.sum
  intro j hj
  let i := j+1
  have hi : 0 < i := Nat.succ_pos j
  have hi' : i < p := by have := mem_range.mp hj; dsimp [i]; omega
  let s : R4 p := p*t
  let a : ℚ := p*t
  let u : R4 p := p*(-1-(t:R4 p))
  have ha : Residue.agrees a s := Residue.mul (Residue.nat p) (Residue.nat t)
  have hc : (p:R4 p)^4=0 := by rw [←Nat.cast_pow,ZMod.natCast_self]
  have hs : s^4=0 := by dsimp [s]; rw [mul_pow,hc,zero_mul]
  have hu : u^4=0 := by dsimp [u]; rw [mul_pow,hc,zero_mul]
  have hmir : Residue.agrees (-(p:ℚ)-a) u := by
    rw [show u= -(p:R4 p)-s by dsimp [s,u]; ring]
    exact Residue.sub (Residue.neg (Residue.nat p)) ha
  have hm := vrow_agrees hp hmir hu (show 0 < p-i by omega) (show p-i < p by omega)
  have h := vrow_agrees hp ha hs hi hi'
  have huI : IsUnit (i:R4 p) := (ZMod.isUnit_natCast_iff_not_dvd_pow hp (by decide : 0 < 4)).mpr
    (Nat.not_dvd_of_pos_of_lt hi hi')
  have hnil : IsNilpotent s := ⟨4,hs⟩
  have ui := hnil.isUnit_add_left_of_commute huI (Commute.all _ _)
  have z := ZMod.mul_inv_of_unit _ ui
  have inv := Residue.inverse (Residue.add (Residue.nat i) ha)
    (by dsimp [a]; positivity) z
  rw [Shift.w,show p+1-(j+1)=(p-i)+1 by dsimp [i]; omega,div_eq_mul_inv,←inv_pow]
  change Residue.agrees ((_)*(_)*((a+i)⁻¹)^2) (Transport.V (Transport.row p s) i*Transport.V (Transport.row p u) (p-i)*(((i:R4 p)+s)⁻¹)^2)
  unfold vrow at h hm
  unfold Transport.V
  rw [←row_compare hp h7 (t:R4 p) hi',←row_compare hp h7 (t:R4 p) (by omega : i-1 < p),
    ←row_compare hp h7 (-1-(t:R4 p)) (by omega : p-i < p),←row_compare hp h7 (-1-(t:R4 p)) (by omega : p-i-1 < p)]
  rw [add_comm a (i:ℚ)]
  exact Residue.mul (Residue.mul h hm) (Residue.pow inv 2)

theorem literal_row_agrees {p i : ℕ} (hp : p.Prime) (h7 : 7≤p) (t : ℤ) (hi : 0 < i) (hip : i < p) :
    Residue.agrees (2*Shift.padded p ((p:ℚ)*t) (i+1)-Shift.padded p ((p:ℚ)*t) i)
      (Transport.V (Transport.row p ((p:R4 p)*t)) i) := by
  let s : R4 p := p*t
  have h4 : s^4=0 := by
    dsimp only [s]; rw [mul_pow,show (p:R4 p)^4=0 by rw [←Nat.cast_pow,ZMod.natCast_self],zero_mul]
  have h := vrow_agrees hp (Residue.mul (Residue.nat p) (Residue.integer t)) h4 hi hip
  unfold Transport.V
  rw [←row_compare hp h7 (t:R4 p) hip,←row_compare hp h7 (t:R4 p) (by omega : i-1 < p)]
  exact h

theorem true_moment_agrees {p : ℕ} (hp : p.Prime) (h7 : 7≤p) :
    Residue.agrees (∑ j ∈ range (p-1),
      (2*B ℚ (p+j+1)-B ℚ (p+j))*
      (2*Shift.padded p (-2*p) (p+1-(j+1))-Shift.padded p (-2*p) (p-(j+1)))/((p:ℚ)+j+1)^2)
      (B (R4 p) p*Transport.moment p (Transport.row p) (Transport.row p) 1+
        (p:R4 p)^2*Transport.boundary p 1*Transport.moment p (Transport.second p) (Transport.row p) 1) := by
  rw [Transport.moment,Transport.moment,mul_sum,mul_sum,←sum_add_distrib]
  apply Residue.sum
  intro j hj
  let i := j+1
  have hi : 0 < i := Nat.succ_pos j
  have hip : i < p := by have := mem_range.mp hj; dsimp only [i]; omega
  have mirror := literal_row_agrees hp h7 (-2) (by omega : 0 < p-i) (by omega : p-i < p)
  have hnegQ : (p:ℚ)*((-2:ℤ):ℚ)= -2*p := by push_cast; ring
  have hnegR : (p:R4 p)*((-2:ℤ):R4 p)=p*(-1-(1:R4 p)) := by push_cast; ring
  rw [hnegQ,hnegR] at mirror
  have hf : Residue.agrees (2*B ℚ (p+i)-B ℚ (p+j)) (2*B (R4 p) (p+i)-B (R4 p) (p+j)) :=
    Residue.sub (Residue.mul (by simpa using (Residue.nat (R:=R4 p) 2))
      (Residue.nat _)) (Residue.nat _)
  have den := Residue.add (Residue.nat i (R:=R4 p)) (Residue.nat p)
  have u := Transport.shifted_unit hp hi hip (1:R4 p)
  rw [mul_one] at u
  have hinv := Residue.inverse den (by positivity) (ZMod.mul_inv_of_unit _ u)
  have w := Residue.mul (Residue.mul hf mirror) (Residue.pow hinv 2)
  have eq (k : ℕ) (hk : k < p) : B (R4 p) (p+k)=B (R4 p) p*Transport.row p (p:R4 p) k+
      (p:R4 p)^2*Transport.boundary p 1*Transport.second p (p:R4 p) k := by
    simpa only [mul_one,Nat.cast_one] using Transport.block hp h7 1 k hk
  rw [eq i hip,eq j (by dsimp [i] at hip; omega)] at w
  rw [show p+1-(j+1)=(p-i)+1 by dsimp [i]; omega,div_eq_mul_inv,←inv_pow]
  have hx : (p:ℚ)+j+1=(i:ℚ)+p := by dsimp only [i]; push_cast; ring
  rw [hx,show p+j+1=p+i by dsimp only [i]; omega]
  convert w using 1
  simp only [Transport.V,mul_one,Nat.add_sub_cancel]
  ring

end A362728.HeightFour.Sample

end

/- heightfour.kernel.Precision -/
section

open A362728.HeightThree
namespace A362728.HeightFour.Sample

theorem cancel_precision {p s k : ℕ} (hp : p.Prime) {q : ℚ} {x : ZMod (p^k)}
    (hx : Residue.agrees q x) (h : Residue.agrees ((p:ℚ)^s*q) (0:ZMod (p^(s+k)))) : x=0 := by
  obtain ⟨a,b,hab,hb,hxa⟩ := hx
  obtain ⟨c,d,hcd,hd,hc⟩ := h
  have e : (p:ℤ)^s*a*d=c*b := by
    exact_mod_cast (show (p:ℚ)^s*(a:ℚ)*d=c*b by rw [←hab,←hcd]; ring)
  have hcz : (c:ZMod (p^(s+k)))=0 := by simpa only [zero_mul] using hc.symm
  have e5 := congrArg (fun i : ℤ => (i:ZMod (p^(s+k)))) e
  push_cast at e5
  rw [hcz,zero_mul] at e5
  have ev : (p:ZMod (p^(s+k)))^s*(a:ZMod (p^(s+k)))=0 := hd.mul_right_cancel (by rwa [zero_mul])
  have dv : (p:ℤ)^(s+k)∣(p:ℤ)^s*a := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (by push_cast; exact ev)
  obtain ⟨w,hw⟩ := dv
  have nz : (p:ℤ)≠0 := by exact_mod_cast hp.ne_zero
  have eq : a=(p:ℤ)^k*w := by
    apply mul_left_cancel₀ (pow_ne_zero s nz); rw [pow_add] at hw; linear_combination hw
  have a3 : (a:ZMod (p^k))=0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr (by exact_mod_cast (show (p:ℤ)^k∣a from ⟨w,eq⟩))
  apply hb.mul_right_cancel
  rw [zero_mul,hxa,a3]

end A362728.HeightFour.Sample

end

/- heightfour.Positive -/
section

open Finset A362728.HeightThree A362728.HeightThree.Shift A362728.HeightTwo.Terminating
open A362728.HeightFour.Endpoints A362728.HeightFour.Digits A362728.HeightFour.Harmonic
namespace A362728.HeightFour.Sample
namespace PrivHeightfourPositive
end PrivHeightfourPositive
open PrivHeightfourPositive

private theorem PrivHeightfourPositive.ZQ {p : ℕ} (i : ℕ) : Residue.agrees (i:ℚ) (i:D6 p) := Residue.nat _

theorem positive_six {p : ℕ} [pp : Fact p.Prime] (h7 : 7≤p) :
    Residue.agrees (16*(p:ℚ)^2*(trueMoment p-
      B ℚ p*∑ j ∈ range (p-1),Shift.w p 0 (j+1))) (2000*x p [1,4]) := by
  let X := x p [1,2]
  let Y := x p [1,4]
  let d := (3:D6 p)⁻¹
  let b := 3+(-5*X+7*Y)*d
  let a := 1+(5*X+5*Y)*d
  let v := 1+(-15*X+57*Y)*d
  let w := 1+(-35*X+25*Y)*d
  have hb : Residue.agrees (B ℚ p) b := base_upper_value h7
  have ha : Residue.agrees (B ℚ (p-1)) a := base_lower_value h7
  have hv : Residue.agrees (padded p (-2*p) (p+1)) v := shift_upper_value h7
  have hw : Residue.agrees (padded p (-2*p) p) w := shift_lower_value h7
  have h := Residue.sub
    (Residue.add (Residue.sub (double_value h7) (Residue.mul (Residue.mul (ZQ 65) hb) hv))
      (Residue.mul (Residue.sub (Residue.mul (ZQ 32) hb) ha) hw))
    (Residue.mul (Residue.mul (ZQ 16) hb) (Residue.sub (Residue.add hb (Residue.mul (ZQ 2) ha)) (ZQ 5)))
  have div3 : 3*d=1 := ZMod.mul_inv_of_unit _ (U6_unit (p:=p) (k:=3) (by decide) (by omega))
  have sq (i j k l : D6 p) : (i*X+j*Y)*(k*X+l*Y)=0 := sqzero _ _ _ _
  have e : 100+(480*X+15792*Y)*d-65*b*v+(32*b-a)*w-16*b*(b+2*a-5)=2000*Y := by
    dsimp only [a,b,v,w]
    linear_combination 2000*Y*div3 -65*d^2*sq (-5) 7 (-15) 57 +
      32*d^2*sq (-5) 7 (-35) 25-d^2*sq 5 5 (-35) 25 -
      16*d^2*sq (-5) 7 (-5) 7-32*d^2*sq (-5) 7 5 5
  have flux := true_flux p pp.out.pos
  have zero := ShiftBase.zero_flux p (by omega) (pp.out.odd_of_ne_two (by omega))
  rw [show 16*(p:ℚ)^2*(trueMoment p-B ℚ p*∑ j ∈ range (p-1), Shift.w p 0 (j+1)) =
    (4*B ℚ (2*p)+8*B ℚ (2*p-1)-65*B ℚ p*padded p (-2*p) (p+1)+
       (32*B ℚ p-B ℚ (p-1))*padded p (-2*p) p)-16*B ℚ p*(B ℚ p+2*B ℚ (p-1)-5)
     by linear_combination flux-16*B ℚ p*zero]
  rw [←e]
  exact h

theorem positive_four {p : ℕ} [pp : Fact p.Prime] (h7 : 7≤p) :
    let m := Transport.moment p (Transport.row p) (Transport.row p)
    let t := Transport.moment p (Transport.second p) (Transport.row p)
    16*(B (Residue4 p) p*(m 1-m 0)+(p:Residue4 p)^2*Transport.boundary p 1*t 1)=
      2000*(p:Residue4 p)^3*(beta p:Residue4 p) := by
  let m := Transport.moment p (Transport.row p) (Transport.row p)
  let t := Transport.moment p (Transport.second p) (Transport.row p)
  let q : ℚ := ∑ j ∈ range (p-1), Shift.w p 0 (j+1)
  let a := 16*(trueMoment p-B ℚ p*q)-2000*(p:ℚ)^3*(beta p:ℚ)
  let nz : Residue4 p := 16*((B (Residue4 p) p*m 1+(p:Residue4 p)^2*Transport.boundary p 1*t 1)-
    B (Residue4 p) p*m 0)-2000*(p:Residue4 p)^3*(beta p:Residue4 p)
  have hm : Residue.agrees q (m 0) := by
    simpa only [q,m,Nat.cast_zero,mul_zero] using moment_agrees pp.out h7 0
  have ha : Residue.agrees a nz := Residue.sub
    (Residue.mul (Residue.nat 16) (Residue.sub (true_moment_agrees pp.out h7)
       (Residue.mul (Residue.nat (aperyZetaTwo p)) hm)))
    (Residue.mul (Residue.mul (Residue.nat 2000) (Residue.pow (Residue.nat p) 3)) (Residue.nat (beta p)))
  have hx : x p [1,4]=(p:D6 p)^5*(beta p:D6 p) := by
    simp only [beta,ZMod.natCast_zmod_val]; rfl
  have hs := Residue.sub (positive_six h7)
    (Residue.mul (Residue.mul (Residue.nat (R:=D6 p) 2000) (Residue.pow (Residue.nat p) 5))
      (Residue.nat (beta p)))
  norm_num only [Nat.cast_ofNat] at hs
  rw [show (2000:D6 p)*x p [1,4]-2000*(p:D6 p)^5*(beta p:D6 p)=0 by rw [hx]; ring] at hs
  have h := cancel_precision (s:=2) (k:=4) pp.out ha (by
    change Residue.agrees ((p:ℚ)^2*a) (0:D6 p)
    convert hs using 1; dsimp only [a,q]; ring)
  dsimp only [nz,t,m] at h
  dsimp only
  linear_combination h

theorem positive_constant {p : ℕ} [pp : Fact p.Prime] (h7 : 7≤p)
    (curvature : let m := Transport.moment p (Transport.row p) (Transport.row p)
      m 1-m 0=45*(p:Residue4 p)^3*(beta p:Residue4 p)) :
    (p:Residue4 p)^2*Transport.moment p (Transport.second p) (Transport.row p) 1=
       2*(p:Residue4 p)^3*(beta p:Residue4 p) := by
  let b := B (Residue4 p) p
  let a := Transport.boundary p 1
  let t := Transport.moment p (Transport.second p) (Transport.row p) 1
  have hb : modp4 p b=3 := by
    have q := HeightTwo.Bridge.apery_lucas (p:=p) 1 0 pp.out.pos
    simp only [mul_one,add_zero,show aperyZetaTwo 0=1 by decide,
      show aperyZetaTwo 1=3 by decide] at q
    change modp4 p (aperyZetaTwo p:Residue4 p)=3
    rw [map_natCast]
    exact (ZMod.natCast_eq_natCast_iff _ _ _).mpr q
  have hh : (aperyZetaTwo (p-1):ZMod p)=1 := by
    simpa only [Nat.sub_zero,pow_zero,one_mul,show aperyZetaTwo 0=1 by decide,Nat.cast_one] using
      A362728.Reflection.apery_reflect (p:=p) 0 pp.out.pos
  have ea : modp4 p a = -5 := by
    simp only [a,Transport.boundary,mul_one,map_sub,map_mul,map_ofNat]
    change modp4 p (aperyZetaTwo (p-1):Residue4 p)-2*modp4 p b= -5
    rw [map_natCast,hh,hb]; ring
  have c : (p:Residue4 p)^3*(125-45*b-2*a)=0 := by
    simpa only [mul_zero] using top_of_modp p (b:=0) (a:=125-45*b-2*a) (by
      simp only [map_sub,map_ofNat,map_mul,map_zero,hb,ea]; ring)
  have hunit : IsUnit a := by
    obtain ⟨k,hk⟩ := ZMod.natCast_zmod_surjective a
    rw [←hk,map_natCast] at ea
    rw [←hk,ZMod.isUnit_natCast_iff_not_dvd_pow pp.out (by decide : 0<4)]
    intro hd
    have h5 : (5:ZMod p)≠0 := fun e =>
      (Nat.not_dvd_of_pos_of_lt (by decide : 0<5) (by omega : 5<p)) ((ZMod.natCast_eq_zero_iff _ _).mp e)
    exact h5 (by simpa [(ZMod.natCast_eq_zero_iff _ _).mpr hd] using ea)
  have two := (ZMod.isUnit_natCast_iff_not_dvd_pow pp.out (by decide : 0<4)).mpr
     (Nat.not_dvd_of_pos_of_lt (by decide : 0<2) (by omega : 2<p))
  have sixteen : IsUnit (16:Residue4 p) := by convert two.pow 4 using 1; norm_num
  apply hunit.mul_left_cancel
  apply sixteen.mul_left_cancel
  have x := positive_four h7
  dsimp only at curvature x
  rw [curvature] at x
  change 16*(b*(45*(p:Residue4 p)^3*(beta p:Residue4 p))+(p:Residue4 p)^2*a*t)=_ at x
  linear_combination x+16*(beta p:Residue4 p)*c

end A362728.HeightFour.Sample

end

/- heightfour.DoubleLower -/
section

open OMA.S_oeis_a362728 A362728.HeightThree A362728.HeightThree.Shift A362728.HeightTwo.Terminating
open A362728.HeightFour.Harmonic A362728.HeightFour.Digits
namespace A362728.HeightFour.Endpoints

theorem double_lower_value {p : ℕ} [pp : Fact p.Prime] (h7 : 7≤p) (ht : RawHarmonics p) :
    Residue.agrees (B ℚ (2*p-1))
      (3+(200*x p [1,2]+1844*x p [1,4])*(3:D6 p)⁻¹) := by
  let X := x p [1,2]
  let Y := x p [1,4]
  let a := B (D6 p) (2*p-1)
  let b := B (D6 p) (2*p)
  let c := (A108628 (2*p-1):D6 p)
  let d := (3:D6 p)⁻¹
  have h3 : 3*d=1 := ZMod.mul_inv_of_unit _ (U6_unit (p:=p) (k:=3) (by decide) (by omega))
  have h := raw_six (j:=2) h7 ht (by decide)
  have r : c-7= -152*(p:D6 p)^3*(K p:D6 p)-1440*(p:D6 p)^5*(beta10 p:D6 p) := by
    have e1 : A108628 (2-1)=7 := by decide
    have e2 : aperyZetaTwo 2=19 := by decide
    rw [e1,e2,Nat.mul_comm p 2] at h
    dsimp only [c]
    push_cast at h
    linear_combination h
  obtain ⟨hk,hb⟩ := constants6 (p:=p) h7
  have v : 30*(p:D6 p)^3*(K p:D6 p)=10*X-11*Y := by
    change _=10*((p:D6 p)^3*H12 p)-11*((p:D6 p)^5*H14 p)
    linear_combination (p:D6 p)^3*hk
  have w : 10*(p:D6 p)^5*(beta10 p:D6 p)=Y := by
    change _=(p:D6 p)^5*H14 p
    linear_combination (p:D6 p)^5*hb
  have hv : 30*(c-7)= -1520*X-2648*Y := by
    linear_combination 30*r-152*v-4320*w
  have f := congrArg (fun j : ℕ => (j:D6 p)) (five_mul_a108628 (2*p-1))
  simp only [show 2*p-1+1=2*p by omega] at f
  push_cast at f
  have fc : 5*c+a=2*b := by exact f
  have s : Residue.agrees (4*B ℚ (2*p)+8*B ℚ (2*p-1)) (4*b+8*a) :=
    Residue.add (Residue.mul (Residue.nat 4) (Residue.nat _))
      (Residue.mul (Residue.nat 8) (Residue.nat _))
  have hc : 4*b+8*a=100+(480*X+15792*Y)*d := Residue.unique s (double_value h7)
  have target : a=3+(200*X+1844*Y)*d := by
    apply (unit30 h7).mul_left_cancel
    linear_combination 3*hc+6*fc-hv-(1520*X+2648*Y)*h3
  rw [←target]
  exact Residue.nat _

end A362728.HeightFour.Endpoints

end

/- heightfour.kernel.Interpolation -/
section

namespace A362728.HeightFour.Transport

theorem mixed_constant_from_reflected_samples {p : ℕ} (hp : p.Prime) (h7 : 7≤p) (H : R4 p)
    (h1 : (p:R4 p)^2*moment p (second p) (row p) 1=H)
    (h2 : (p:R4 p)^2*moment p (second p) (row p) (-2)=H)
    (t : R4 p) : (p:R4 p)^2*moment p (second p) (row p) t=H := by
  let f := moment p (second p) (row p)
  have h := mixed_interpolation hp h7 (-2:R4 p)
  have three := (ZMod.isUnit_natCast_iff_not_dvd_pow hp (by decide : 0 < 4)).mpr
    (Nat.not_dvd_of_pos_of_lt (by decide : 0 < 3) (by omega : 3 < p))
  change (p:R4 p)^2*f 1=H at h1
  change (p:R4 p)^2*f (-2)=H at h2
  change (p:R4 p)^2*f (-2)=(p:R4 p)^2*f 0+(-2)*((p:R4 p)^2*(f 1-f 0)) at h
  have h0 : (p:R4 p)^2*f 0=H := by
    apply three.mul_left_cancel
    linear_combination h2-h+2*h1
  have ht := mixed_interpolation hp h7 t
  change (p:R4 p)^2*f t=(p:R4 p)^2*f 0+t*((p:R4 p)^2*(f 1-f 0)) at ht
  change (p:R4 p)^2*f t=H
  linear_combination ht+(1-t)*h0+t*h1

end A362728.HeightFour.Transport

end

/- heightfour.digits.HarmonicBridge -/
section

namespace A362728.HeightFour.Digits
open HeightFour.Harmonic

theorem raw_harmonics {p : ℕ} [Fact p.Prime] (hp : 7≤p) : RawHarmonics p := by
  constructor
  · intro j a
    exact unit_jet_data (X6 p) j a (word_2 hp) (word_3 hp) (word_112 hp) (word_13 hp)
      (word_22 hp) (word_4 hp) (word_1112 hp) (word_113 hp) (word_122 hp) (word_212 hp)
      (word_23 hp) (word_32 hp) (word_5 hp)
  · intro t
    exact block_jet_data (X6 p) t (word_1 hp) (word_11 hp) (word_111 hp) (word_1111 hp)
      (word_11111 hp)

end A362728.HeightFour.Digits

end

/- heightfour.apery.Pure -/
section

open Finset A362728.HeightThree
open A362728.HeightThree.Shift
open A362728.HeightThree.Expansion (coeff4)
open A362728.HeightFour.Expansion
namespace A362728.HeightFour.Pure
open A362728.HeightFour.Harmonic (R6 U6 x U6_inv)

def extend {R : Type*} [CommRing R] (a : ℤ) (d : ℕ → R) (i : ℕ) : R :=
  if i=5 then -(a:R)^2*d 3 else d i

theorem jet_agrees {R : Type*} [CommRing R] (a : ℤ) (d : ℕ → ℚ) (e : ℕ → R)
    (h : ∀ i, Residue.agrees (d i) (e i)) (x : ℚ) (v : R) (hv : v^6=0) (hx : Residue.agrees x v) :
    Residue.agrees (ratJet a d x) (A362728.HeightFour.Expansion.jet (extend a e) v) := by
  let b : R := (a:R)^2
  let num := e 1*v+e 2*v^2+(e 3+b*e 1)*v^3+(e 4+b*e 2)*v^4
  let den := 1+b*v^2
  let inv := 1-b*v^2+b^2*v^4
  have ha : Residue.agrees ((a:ℚ)^2) b := Residue.pow (Residue.integer a) 2
  have hn : Residue.agrees (d 1*x+d 2*x^2+(d 3+(a:ℚ)^2*d 1)*x^3+(d 4+(a:ℚ)^2*d 2)*x^4) num :=
    Residue.add (Residue.add (Residue.add (Residue.mul (h 1) hx) (Residue.mul (h 2) (Residue.pow hx 2)))
      (Residue.mul (Residue.add (h 3) (Residue.mul ha (h 1))) (Residue.pow hx 3)))
      (Residue.mul (Residue.add (h 4) (Residue.mul ha (h 2))) (Residue.pow hx 4))
  have hd : Residue.agrees (1+(a:ℚ)^2*x^2) den := Residue.add Residue.one (Residue.mul ha (Residue.pow hx 2))
  have hi : den*inv=1 := by dsimp [den,inv]; linear_combination b^3*hv
  have hr : A362728.HeightFour.Expansion.jet (extend a e) v*den=num := by norm_num [A362728.HeightFour.Expansion.jet,extend,den,num]; linear_combination b*(e 4-b*e 3*v)*hv
  have hunit : IsUnit den := isUnit_iff_exists_inv.mpr ⟨inv,hi⟩
  have hm : num*inv=A362728.HeightFour.Expansion.jet (extend a e) v := by
    apply hunit.mul_left_inj.mp
    linear_combination num*hi-hr
  rw [←hm,ratJet,div_eq_mul_inv]
  exact Residue.mul hn (Residue.inverse hd (by positivity) hi)

theorem coeff_match {R : Type*} [CommRing R] (a b c d : ℤ) (i : ℕ) :
    Residue.agrees (coeff4 (a:ℚ) b c d i) (coeff4 (a:R) b c d i) := by
  rcases i with _|(_|(_|(_|(_|i)))) <;> simp only [coeff4] <;> first | exact Residue.zero | apply Residue.integer

theorem qprofile_six {p : ℕ} [Fact p.Prime] (q : Sample) :
    Residue.agrees (qProfile q p) ((q.c:R6 p)+A362728.HeightFour.Expansion.evalWords (p:R6 p) (U6 p) (extend q.a q.l) (extend q.a q.k) (p-1)) := by
  have hz : (p:R6 p)^6=0 := by rw [←Nat.cast_pow,ZMod.natCast_self]
  have recip (i : ℕ) (hi : i<p-1) : Residue.agrees ((p:ℚ)/(i+1)) ((p:R6 p)*U6 p i) := by
    rw [div_eq_mul_inv]
    exact Residue.mul (Residue.nat p) (Residue.inverse (Residue.add (Residue.nat i) Residue.one) (by positivity) (U6_inv hi))
  have localjet (i : ℕ) (hi : i<p-1) (d : ℕ → ℚ) (e : ℕ → R6 p)
      (he : ∀ h, Residue.agrees (d h) (e h)) : Residue.agrees (ratJet q.a d ((p:ℚ)/(i+1))) (A362728.HeightFour.Expansion.jet (extend q.a e) ((p:R6 p)*U6 p i)) :=
    jet_agrees q.a d e he _ _ (by rw [mul_pow,hz,zero_mul]) (recip i hi)
  have l (j : ℕ) : Residue.agrees ((q.l j):ℚ) ((q.l j):R6 p) := by
    cases q with
    | plus => simpa [Sample.l,Sample.k] using coeff_match (R:=R6 p) (-2) (-6) 8 6 j
    | minus => simpa [Sample.l,Sample.k] using coeff_match (R:=R6 p) 1 (-9) (-1) 36 j
    | base => simpa [Sample.l,Sample.k] using coeff_match (R:=R6 p) (-1) (-1) 1 0 j
  have k (j : ℕ) : Residue.agrees ((q.k j):ℚ) ((q.k j):R6 p) := by
    cases q with
    | plus => simpa [Sample.l,Sample.k] using coeff_match (R:=R6 p) (-30) (-180) 240 180 j
    | minus => simpa [Sample.l,Sample.k] using coeff_match (R:=R6 p) 30 (-135) (-15) 540 j
    | base => simpa [Sample.l,Sample.k] using coeff_match (R:=R6 p) 0 (-5) 5 0 j
  rw [←A362728.HeightFour.Expansion.sum_expansion _ hz]
  refine Residue.add (Residue.integer q.c) (Residue.sum _ _ _ fun i hi => ?_)
  have hii := mem_range.mp hi
  refine Residue.mul (Residue.prod _ _ _ fun j hj => Residue.add Residue.one (localjet j (by have := mem_range.mp hj; omega) q.l q.l l))
    (localjet i hii q.k q.k k)

def value (p : ℕ) (q : Sample) : R6 p :=
  A362728.HeightFour.Expansion.evalWords (p:R6 p) (U6 p) (extend q.a q.l) (extend q.a q.k) (p-1)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
theorem value_plus {p : ℕ} [Fact p.Prime] (hp : 7≤p) :
    30*value p .plus=(1500)*x p [1,2] + (52350)*x p [1,4] := by
  have h : value p .plus=(-30)*x p [1] + (60)*x p [1,1] + (-180)*x p [2] + (-120)*x p [1,1,1] + (360)*x p [1,2] + (180)*x p [2,1] + (240)*x p [3] + (240)*x p [1,1,1,1] + (-720)*x p [1,1,2] + (-360)*x p [1,2,1] + (-480)*x p [1,3] + (-360)*x p [2,1,1] + (1080)*x p [2,2] + (-240)*x p [3,1] + (180)*x p [4] + (-480)*x p [1,1,1,1,1] + (1440)*x p [1,1,1,2] + (720)*x p [1,1,2,1] + (960)*x p [1,1,3] + (720)*x p [1,2,1,1] + (-2160)*x p [1,2,2] + (480)*x p [1,3,1] + (-360)*x p [1,4] + (720)*x p [2,1,1,1] + (-2160)*x p [2,1,2] + (-1080)*x p [2,2,1] + (-1440)*x p [2,3] + (480)*x p [3,1,1] + (-1440)*x p [3,2] + (-180)*x p [4,1] + (-240)*x p [5] := by
    unfold value A362728.HeightFour.Expansion.evalWords x
    norm_num [Sample.a,Sample.l,Sample.k,extend,coeff4]
    ring
  rw [h]
  linear_combination (-30)*(Harmonic.word_1 hp) + (60)*(Harmonic.word_11 hp) + (-180)*(Harmonic.word_2 hp) + (-120)*(Harmonic.word_111 hp) + (360)*(Harmonic.word_12 hp) + (180)*(Harmonic.word_21 hp) + (240)*(Harmonic.word_3 hp) + (240)*(Harmonic.word_1111 hp) + (-720)*(Harmonic.word_112 hp) + (-360)*(Harmonic.word_121 hp) + (-480)*(Harmonic.word_13 hp) + (-360)*(Harmonic.word_211 hp) + (1080)*(Harmonic.word_22 hp) + (-240)*(Harmonic.word_31 hp) + (180)*(Harmonic.word_4 hp) + (-480)*(Harmonic.word_11111 hp) + (1440)*(Harmonic.word_1112 hp) + (720)*(Harmonic.word_1121 hp) + (960)*(Harmonic.word_113 hp) + (720)*(Harmonic.word_1211 hp) + (-2160)*(Harmonic.word_122 hp) + (480)*(Harmonic.word_131 hp) + (-360)*(Harmonic.word_14 hp) + (720)*(Harmonic.word_2111 hp) + (-2160)*(Harmonic.word_212 hp) + (-1080)*(Harmonic.word_221 hp) + (-1440)*(Harmonic.word_23 hp) + (480)*(Harmonic.word_311 hp) + (-1440)*(Harmonic.word_32 hp) + (-180)*(Harmonic.word_41 hp) + (-240)*(Harmonic.word_5 hp)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
theorem value_minus {p : ℕ} [Fact p.Prime] (hp : 7≤p) :
    30*value p .minus=(750)*x p [1,2] + (29550)*x p [1,4] := by
  have h : value p .minus=(-135)*x p [2] + (-135)*x p [1,2] + (-15)*x p [3] + (-135)*x p [1,1,2] + (-15)*x p [1,3] + (1215)*x p [2,2] + (540)*x p [4] + (-135)*x p [1,1,1,2] + (-15)*x p [1,1,3] + (1215)*x p [1,2,2] + (540)*x p [1,4] + (1215)*x p [2,1,2] + (135)*x p [2,3] + (135)*x p [3,2] + (60)*x p [5] + (30)*x p [1] + (30)*x p [1,1] + (30)*x p [1,1,1] + (-270)*x p [2,1] + (30)*x p [1,1,1,1] + (-270)*x p [1,2,1] + (-270)*x p [2,1,1] + (-30)*x p [3,1] + (30)*x p [1,1,1,1,1] + (-270)*x p [1,1,2,1] + (-270)*x p [1,2,1,1] + (-30)*x p [1,3,1] + (-270)*x p [2,1,1,1] + (2430)*x p [2,2,1] + (-30)*x p [3,1,1] + (1080)*x p [4,1] := by
    unfold value A362728.HeightFour.Expansion.evalWords x
    norm_num [Sample.a,Sample.l,Sample.k,extend,coeff4]
    ring
  rw [h]
  linear_combination (-135)*(Harmonic.word_2 hp) + (-135)*(Harmonic.word_12 hp) + (-15)*(Harmonic.word_3 hp) + (-135)*(Harmonic.word_112 hp) + (-15)*(Harmonic.word_13 hp) + (1215)*(Harmonic.word_22 hp) + (540)*(Harmonic.word_4 hp) + (-135)*(Harmonic.word_1112 hp) + (-15)*(Harmonic.word_113 hp) + (1215)*(Harmonic.word_122 hp) + (540)*(Harmonic.word_14 hp) + (1215)*(Harmonic.word_212 hp) + (135)*(Harmonic.word_23 hp) + (135)*(Harmonic.word_32 hp) + (60)*(Harmonic.word_5 hp) + (30)*(Harmonic.word_1 hp) + (30)*(Harmonic.word_11 hp) + (30)*(Harmonic.word_111 hp) + (-270)*(Harmonic.word_21 hp) + (30)*(Harmonic.word_1111 hp) + (-270)*(Harmonic.word_121 hp) + (-270)*(Harmonic.word_211 hp) + (-30)*(Harmonic.word_31 hp) + (30)*(Harmonic.word_11111 hp) + (-270)*(Harmonic.word_1121 hp) + (-270)*(Harmonic.word_1211 hp) + (-30)*(Harmonic.word_131 hp) + (-270)*(Harmonic.word_2111 hp) + (2430)*(Harmonic.word_221 hp) + (-30)*(Harmonic.word_311 hp) + (1080)*(Harmonic.word_41 hp)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
theorem value_base {p : ℕ} [Fact p.Prime] (hp : 7≤p) :
    30*value p .base=(50)*x p [1,2] + (170)*x p [1,4] := by
  have h : value p .base=(-5)*x p [2] + (5)*x p [1,2] + (5)*x p [3] + (-5)*x p [1,1,2] + (-5)*x p [1,3] + (5)*x p [2,2] + (5)*x p [1,1,1,2] + (5)*x p [1,1,3] + (-5)*x p [1,2,2] + (-5)*x p [2,1,2] + (-5)*x p [2,3] + (-5)*x p [3,2] := by
    unfold value A362728.HeightFour.Expansion.evalWords x
    norm_num [Sample.a,Sample.l,Sample.k,extend,coeff4]
    ring
  rw [h]
  linear_combination (-5)*(Harmonic.word_2 hp) + (5)*(Harmonic.word_12 hp) + (5)*(Harmonic.word_3 hp) + (-5)*(Harmonic.word_112 hp) + (-5)*(Harmonic.word_13 hp) + (5)*(Harmonic.word_22 hp) + (5)*(Harmonic.word_1112 hp) + (5)*(Harmonic.word_113 hp) + (-5)*(Harmonic.word_122 hp) + (-5)*(Harmonic.word_212 hp) + (-5)*(Harmonic.word_23 hp) + (-5)*(Harmonic.word_32 hp)

theorem curve_six {p : ℕ} [Fact p.Prime] (hp : 7≤p) :
    Residue.agrees (15*(p:ℚ)^2*((∑ j ∈ range (p-1), w p p (j+1))-
      (∑ j ∈ range (p-1),w p 0 (j+1)))) (675*x p [1,4]) := by
  have pr : p.Prime := Fact.out
  have ha := one_flux p (by omega)
  have hb := profile_rep .base p (by omega)
  have hzero := ShiftBase.zero_flux_padded p (by omega) (pr.odd_of_ne_two (by omega))
  norm_num [Sample.r,Sample.t,Sample.a] at hb
  have diff : 15*(p:ℚ)^2*((∑ j ∈ range (p-1), w p p (j+1))-(∑ j ∈ range (p-1),w p 0 (j+1)))=
      qProfile .plus p-qProfile .minus p-15*qProfile .base p+75 := by
    linear_combination ha-15*hzero-15*hb
  rw [diff]
  have ht := Residue.add (Residue.sub (Residue.sub (qprofile_six (p:=p) .plus) (qprofile_six (p:=p) .minus))
    (Residue.mul (Residue.nat (R:=R6 p) 15) (qprofile_six (p:=p) .base))) (Residue.nat (R:=R6 p) 75)
  norm_num only [Sample.c,Int.cast_ofNat,Nat.cast_ofNat] at ht
  change Residue.agrees _ ((35+value p .plus)-(35+value p .minus)-15*(5+value p .base)+75) at ht
  convert ht using 1
  have hu : IsUnit (30:R6 p) := by
    rw [show (30:R6 p)=5*6 by ring]
    exact (Harmonic.U6_unit (p:=p) (k:=5) (by decide) (by omega)).mul
      (Harmonic.U6_unit (p:=p) (k:=6) (by decide) (by omega))
  apply hu.mul_left_cancel
  linear_combination -(value_plus hp)+(value_minus hp)+15*(value_base hp)

theorem baseline_six {p : ℕ} [Fact p.Prime] (hp : 7≤p) :
    Residue.agrees (3*(p:ℚ)^2*(∑ j ∈ range (p-1), w p 0 (j+1)))
      (5*x p [1,2]+17*x p [1,4]) := by
  have pr : p.Prime := Fact.out
  have hb := profile_rep .base p (by omega)
  have hzero := ShiftBase.zero_flux_padded p (by omega) (pr.odd_of_ne_two (by omega))
  norm_num [Sample.r,Sample.t,Sample.a] at hb
  have diff : 3*(p:ℚ)^2*(∑ j ∈ range (p-1), w p 0 (j+1))=3*(qProfile .base p-5) := by
    linear_combination 3*hzero + 3*hb
  rw [diff]
  have ht := Residue.mul (Residue.nat (R:=R6 p) 3)
    (Residue.sub (qprofile_six (p:=p) .base) (Residue.nat (R:=R6 p) 5))
  norm_num only [Sample.c,Int.cast_ofNat,Nat.cast_ofNat] at ht
  change Residue.agrees _ (3*((5+value p .base)-5)) at ht
  convert ht using 1
  have u : IsUnit (10:R6 p) := by
    rw [show (10:R6 p)=2*5 by ring]
    exact (Harmonic.U6_unit (p:=p) (k:=2) (by decide) (by omega)).mul
      (Harmonic.U6_unit (p:=p) (k:=5) (by decide) (by omega))
  apply u.mul_left_cancel
  linear_combination -(value_base hp)

end A362728.HeightFour.Pure

end

/- heightfour.apery.Precision -/
section

open Finset A362728.HeightThree
open A362728.HeightThree.Shift (w)
namespace A362728.HeightFour.Pure
open A362728.HeightFour.Harmonic (x R6)
open A362728.HeightFour.Digits (K beta)

theorem cancel_to {p : ℕ} (hp : p.Prime) {q : ℚ} {y : Transport.R4 p} (z : ℤ)
    (hy : Residue.agrees q y)
    (h : Residue.agrees ((p:ℚ)^2*q) ((p:R6 p)^2*z)) : y=(z:Transport.R4 p) := by
  apply sub_eq_zero.mp
  apply A362728.HeightFour.Sample.cancel_precision (s:=2) (k:=4) hp (Residue.sub hy (Residue.integer z))
  have e := Residue.sub h (Residue.mul (Residue.pow (Residue.nat (R:=R6 p) p) 2) (Residue.integer z))
  convert e using 1 <;> ring

def M (p : ℕ) (t : Transport.R4 p) := Transport.moment p (Transport.row p) (Transport.row p) t
def QM (p : ℕ) (t : ℕ) := ∑ j ∈ range (p-1), w p ((p:ℚ)*t) (j+1)

theorem x14_beta (p : ℕ) [Fact p.Prime] : x p [1,4]=(p:R6 p)^5*(beta p:R6 p) := by
  change _=(p:R6 p)^5*((Digits.H14 p).val:R6 p)
  rw [ZMod.natCast_zmod_val]
  rfl

theorem x12_K {p : ℕ} [Fact p.Prime] (h7 : 7≤p) :
    30*(p:R6 p)^3*(K p:R6 p)=10*x p [1,2]-11*x p [1,4] := by
  have a := (Digits.constants6 h7).1
  change 30*(p:R6 p)^3*(K p:R6 p)=10*((p:R6 p)^3*Digits.H12 p)-11*((p:R6 p)^5*Digits.H14 p)
  linear_combination (p:R6 p)^3*a

theorem curvature_four {p : ℕ} [pp : Fact p.Prime] (h7 : 7≤p) :
    M p 1-M p 0=45*(p:Transport.R4 p)^3*(beta p:Transport.R4 p) := by
  have hp : p.Prime := pp.out
  have q := curve_six (p:=p) h7
  have hq : Residue.agrees ((p:ℚ)^2*(15*(QM p 1-QM p 0)))
        ((p:R6 p)^2*((675*(p:ℤ)^3*beta p:ℤ):R6 p)) := by
    convert q using 1
    · simp [QM]; ring
    · rw [x14_beta]; push_cast; ring
  have hy := Residue.mul (Residue.nat (R:=Transport.R4 p) 15)
    (Residue.sub (Sample.moment_agrees hp h7 1) (Sample.moment_agrees hp h7 0))
  have c := cancel_to hp (675*(p:ℤ)^3*beta p) hy hq
  have u : IsUnit (15:Transport.R4 p) := by
    rw [show (15:Transport.R4 p)=3*5 by ring]
    have unit (i : ℕ) (hi : 0 < i) (hip : i < p) : IsUnit (i:Transport.R4 p) :=
      (ZMod.isUnit_natCast_iff_not_dvd_pow hp (by decide : 0<4)).mpr (Nat.not_dvd_of_pos_of_lt hi hip)
    exact (unit 3 (by decide) (by omega)).mul (unit 5 (by decide) (by omega))
  apply u.mul_left_cancel
  push_cast at c
  change 15*(M p 1-M p 0)=_ at c
  linear_combination c

theorem baseline_four {p : ℕ} [pp : Fact p.Prime] (h7 : 7≤p) :
    2*M p 0=10*(p:Transport.R4 p)*(K p:Transport.R4 p)+15*(p:Transport.R4 p)^3*(beta p:Transport.R4 p) := by
  have hp : p.Prime := pp.out
  have q := Residue.mul (Residue.nat (R:=R6 p) 2) (baseline_six (p:=p) h7)
  let z : ℤ := 30*(p:ℤ)*(K p:ℤ)+45*(p:ℤ)^3*(beta p:ℤ)
  have hq : Residue.agrees ((p:ℚ)^2*(6*QM p 0)) ((p:R6 p)^2*z) := by
    convert q using 1
    · simp [QM]; ring
    · dsimp only [z]; push_cast
      linear_combination x12_K h7 - 45*(x14_beta p)
  have hy := Residue.mul (Residue.nat (R:=Transport.R4 p) 6) (Sample.moment_agrees hp h7 0)
  have c := cancel_to hp z hy hq
  dsimp only [z] at c
  push_cast at c
  have u : IsUnit (3:Transport.R4 p) :=
    (ZMod.isUnit_natCast_iff_not_dvd_pow hp (by decide : 0<4)).mpr (Nat.not_dvd_of_pos_of_lt (by decide) (by omega : 3<p))
  apply u.mul_left_cancel
  change 6*(M p 0)=_ at c
  linear_combination c

end A362728.HeightFour.Pure

end

/- heightfour.apery.MirrorSample -/
section

open Finset A362728.HeightTwo.Terminating A362728.HeightThree.Shift
namespace A362728.HeightFour.Mirror

def ordinary (R : Type*) [CommRing R] (N i : ℕ) : R := -(-1:R)^i * B R (2*N-i)

theorem ordinary_rec {R : Type*} [CommRing R] {N i : ℕ} (hi : i<N) :
    recRow ((-2:R)*N+i) 0 0 (ordinary R N i) (ordinary R N (i+1)) (ordinary R N (i+2)) := by
  let k := 2*N-i-1
  have e := apery_rec (R:=R) k
  have h0 : 2*N-i=k+1 := by dsimp only [k]; omega
  have h1 : 2*N-(i+1)=k := by dsimp only [k]; omega
  have h2 : 2*N-(i+2)=k-1 := by dsimp only [k]; omega
  have ck : (k:R)=2*(N:R)-i-1 := by
    dsimp only [k]
    rw [Nat.cast_sub (by omega),Nat.cast_sub (by omega),Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one]
  rw [←show -(k:R)-1=(-2:R)*N+i by rw [ck]; ring]
  simp only [recRow,ordinary,h0,h1,h2,pow_succ (-1:R)]
  linear_combination (-1:R)^i*e

def trueMoment (N : ℕ) : ℚ := ∑ j ∈ range (N-1),
    (2*ordinary ℚ N (j+2)-ordinary ℚ N (j+1))*
    (2*padded N N (N+1-(j+1))-padded N N (N-(j+1)))/((-2:ℚ)*N+j+1)^2

theorem true_flux {N : ℕ} (hn : 0<N) (odd : Odd N) :
    2*(N:ℚ)^2*trueMoment N = 4*B ℚ N-2*B ℚ (N-1) -
      10*B ℚ (2*N-1)*padded N N (N+1) +
      (8*B ℚ (2*N)+B ℚ (2*N-1))*padded N N N := by
  let n : ℚ := N
  let s : ℚ := -2*n
  let F := ordinary ℚ N
  let G := padded N n
  let V (i : ℕ) := n^4/(s+i)^2
  have nz : n≠0 := by dsimp [n]; exact_mod_cast hn.ne'
  have negs (k : ℕ) (hk : k≤N) : s+(k:ℚ)<0 := by
    have e : (k:ℚ)≤n := by dsimp [n]; exact_mod_cast hk
    have a : (0:ℚ)<n := by dsimp [n]; exact_mod_cast hn
    dsimp only [s]
    linarith
  have hg (i : ℕ) (hi : i<N) : recRow (-(s+i)-1) (V (i+1)) (V i)
      (G (N-(i+1))) (G (N-i)) (G (N+1-i)) := by
    have hidx : n+((N-(i+1):ℕ):ℚ)= -(s+i)-1 := by
      rw [Nat.cast_sub (by omega : i+1≤N),Nat.cast_succ]; dsimp [s,n]; ring
    have he := negs i (by omega)
    have he' := negs (i+1) (by omega)
    rw [Nat.cast_succ] at he'
    have h := row_rec N (N-(i+1)) (by omega) n (by rw [hidx]; linarith) (by rw [hidx]; linarith)
    rw [hidx] at h
    unfold G padded V
    have ha : n+((N-i:ℕ):ℚ)-1= -(s+i)-1 := by
      rw [Nat.cast_sub (by omega : i≤N)]; dsimp [s,n]; ring
    have hb : n+((N+1-i:ℕ):ℚ)-1= -(s+i)-1+1 := by
      rw [Nat.cast_sub (by omega : i≤N+1),Nat.cast_succ]; dsimp [s,n]; ring
    rw [hidx,ha,hb]; convert h using 2 <;> push_cast <;> ring
  have h := sum_flux N s (fun _ => 0) V F G (fun _ hi => ordinary_rec hi) hg
  conv_lhs at h => rw [show N=N-1+1 by omega,sum_range_succ']
  simp only [show N-1+1=N by omega,Nat.sub_zero,zero_add] at h
  have vN : V N=n^2 := by change n^4/(-2*n+n)^2=_; field_simp; ring
  have v0 : V 0=n^2/4 := by dsimp only [V,s]; simp only [Nat.cast_zero,add_zero]; field_simp; ring
  have g1 : G 1=1 := by simpa only [G,padded,Nat.cast_one,add_sub_cancel_right] using rows_at_start N n
  have f0 : F 0= -B ℚ (2*N) := by simp [F,ordinary]
  have f1 : F 1=B ℚ (2*N-1) := by simp [F,ordinary]
  have fn : F N=B ℚ N := by simp only [F,ordinary,odd.neg_one_pow,neg_neg,one_mul,show 2*N-N=N by omega]
  have fn1 : F (N+1)= -B ℚ (N-1) := by simp [F,ordinary,pow_succ,odd.neg_one_pow,show 2*N-(N+1)=N-1 by omega]
  have interior : (∑ j ∈ range (N-1), (V (j+1)-0)*(2*F (j+2)-F (j+1))*
       (2*G (N+1-(j+1))-G (N-(j+1)))) = n^4*trueMoment N := by
    rw [trueMoment,mul_sum]
    apply sum_congr rfl
    intro j _
    dsimp only [F,G,V,s,n]
    push_cast
    ring
  rw [interior,v0,vN,f0,f1,fn,fn1,g1] at h
  unfold flux at h
  apply mul_left_cancel₀ (pow_ne_zero 2 nz)
  dsimp only [G,s,n] at *
  linear_combination 2*h

end A362728.HeightFour.Mirror

end

/- heightfour.apery.MirrorEnd -/
section

open Finset A362728.HeightThree
open A362728.HeightThree.Shift
open A362728.HeightThree.Expansion (coeff4)
open A362728.HeightFour.Expansion
namespace A362728.HeightFour.Mirror
open A362728.HeightFour.Harmonic (R6 U6 x U6_inv)
open A362728.HeightFour.Pure (extend)

def lowerR (N : ℕ) : ℚ := 1+∑ j ∈ range (N-1),
  (∏ i ∈ range j, (1+ratJet 1 (coeff4 (-2) (-6) 8 6) ((N:ℚ)/(i+1))))*
    ratJet 1 (coeff4 2 (-8) 4 8) ((N:ℚ)/(j+1))

def lowerV (p : ℕ) : R6 p := A362728.HeightFour.Expansion.evalWords (p:R6 p) (U6 p)
  (extend 1 (coeff4 (-2) (-6) 8 6)) (extend 1 (coeff4 2 (-8) 4 8)) (p-1)

theorem lower_rep (N : ℕ) (hn : 0<N) : padded N N N=lowerR N := by
  have h := profile_rows 0 1 N N hn
  simp only [zero_mul,one_mul,zero_add] at h
  rw [h]
  simp only [profile,zero_add,zero_mul,one_mul,add_zero,lowerR]
  have l (i : ℕ) : lrat ((N:ℚ)+N) N (i+1)=
      1+ratJet 1 (coeff4 (-2) (-6) 8 6) ((N:ℚ)/(i+1)) := by
    unfold lrat ratJet
    rw [add_div]
    generalize (N:ℚ)/(i+1)=v
    norm_num [coeff4]
    field_simp
    ring
  have g (i : ℕ) : grat ((N:ℚ)+N) N (i+1)=ratJet 1 (coeff4 2 (-8) 4 8) ((N:ℚ)/(i+1)) := by
    unfold grat ratJet
    rw [add_div]
    generalize (N:ℚ)/(i+1)=v
    norm_num [coeff4]
    field_simp
    ring
  simp only [lprefix,l,g]

theorem lower_agrees {p : ℕ} [Fact p.Prime] (hp : 7≤p) :
    Residue.agrees (padded p p p) (1+lowerV p) := by
  rw [lower_rep p (by omega),lowerR,lowerV,←A362728.HeightFour.Expansion.sum_expansion _ (Harmonic.nil6 p)]
  have jetA (a b c d : ℤ) (i : ℕ) (hi : i<p-1) :
      Residue.agrees (ratJet 1 (coeff4 (a:ℚ) b c d) ((p:ℚ)/(i+1)))
        (A362728.HeightFour.Expansion.jet (extend 1 (coeff4 (a:R6 p) b c d)) ((p:R6 p)*U6 p i)) := by
    apply Pure.jet_agrees 1 _ _ (Pure.coeff_match a b c d) _ _
    · rw [mul_pow,Harmonic.nil6,zero_mul]
    · rw [div_eq_mul_inv]
      exact Residue.mul (Residue.nat p) (Residue.inverse (Residue.add (Residue.nat i) Residue.one) (by positivity) (U6_inv hi))
  refine Residue.add Residue.one (Residue.sum _ _ _ fun i hi => ?_)
  apply Residue.mul
  · apply Residue.prod
    intro j hj
    apply Residue.add Residue.one
    have e := jetA (-2) (-6) 8 6 j (by have := mem_range.mp hi; have := mem_range.mp hj; omega)
    simpa only [Int.cast_neg,Int.cast_ofNat] using e
  · simpa only [Int.cast_neg,Int.cast_ofNat] using jetA 2 (-8) 4 8 i (mem_range.mp hi)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
theorem lower_value {p : ℕ} [Fact p.Prime] (hp : 7≤p) :
    3*lowerV p=70*x p [1,2]+643*x p [1,4] := by
  have h : lowerV p=(2)*x p [1] + (-4)*x p [1,1] + (-8)*x p [2] + (8)*x p [1,1,1] + (16)*x p [1,2] + (-12)*x p [2,1] + (4)*x p [3] + (-16)*x p [1,1,1,1] + (-32)*x p [1,1,2] + (24)*x p [1,2,1] + (-8)*x p [1,3] + (24)*x p [2,1,1] + (48)*x p [2,2] + (16)*x p [3,1] + (8)*x p [4] + (32)*x p [1,1,1,1,1] + (64)*x p [1,1,1,2] + (-48)*x p [1,1,2,1] + (16)*x p [1,1,3] + (-48)*x p [1,2,1,1] + (-96)*x p [1,2,2] + (-32)*x p [1,3,1] + (-16)*x p [1,4] + (-48)*x p [2,1,1,1] + (-96)*x p [2,1,2] + (72)*x p [2,2,1] + (-24)*x p [2,3] + (-32)*x p [3,1,1] + (-64)*x p [3,2] + (12)*x p [4,1] + (-4)*x p [5] := by
    unfold lowerV A362728.HeightFour.Expansion.evalWords x
    norm_num [extend,coeff4]
    ring
  rw [h]
  have hu : IsUnit (10:R6 p) := by
    rw [show (10:R6 p)=2*5 by ring]
    exact (Harmonic.U6_unit (p:=p) (k:=2) (by decide) (by omega)).mul
      (Harmonic.U6_unit (p:=p) (k:=5) (by decide) (by omega))
  apply hu.mul_left_cancel
  linear_combination (2)*(Harmonic.word_1 hp) + (-4)*(Harmonic.word_11 hp) + (-8)*(Harmonic.word_2 hp) + (8)*(Harmonic.word_111 hp) + (16)*(Harmonic.word_12 hp) + (-12)*(Harmonic.word_21 hp) + (4)*(Harmonic.word_3 hp) + (-16)*(Harmonic.word_1111 hp) + (-32)*(Harmonic.word_112 hp) + (24)*(Harmonic.word_121 hp) + (-8)*(Harmonic.word_13 hp) + (24)*(Harmonic.word_211 hp) + (48)*(Harmonic.word_22 hp) + (16)*(Harmonic.word_31 hp) + (8)*(Harmonic.word_4 hp) + (32)*(Harmonic.word_11111 hp) + (64)*(Harmonic.word_1112 hp) + (-48)*(Harmonic.word_1121 hp) + (16)*(Harmonic.word_113 hp) + (-48)*(Harmonic.word_1211 hp) + (-96)*(Harmonic.word_122 hp) + (-32)*(Harmonic.word_131 hp) + (-16)*(Harmonic.word_14 hp) + (-48)*(Harmonic.word_2111 hp) + (-96)*(Harmonic.word_212 hp) + (72)*(Harmonic.word_221 hp) + (-24)*(Harmonic.word_23 hp) + (-32)*(Harmonic.word_311 hp) + (-64)*(Harmonic.word_32 hp) + (12)*(Harmonic.word_41 hp) + (-4)*(Harmonic.word_5 hp)

end A362728.HeightFour.Mirror

end

/- heightfour.kernel.GeneralBlock -/
section

namespace A362728.HeightFour.Transport

/-- Recover any ordinary shifted Apéry solution from its two initial data. -/
theorem block_of_recurrence {p : ℕ} (hp : p.Prime) (_h7 : 7≤p) (t b c : R4 p) (F : ℕ → R4 p)
    (h0 : F 0=b)
    (h1 : ((p:R4 p)*t+1)^2*F 1=(11*((p:R4 p)*t)*((p:R4 p)*t+1)+3)*b+((p:R4 p)*t)^2*c)
    (hr : ∀ k : ℕ, k+2 < p →
      (((k+2:ℕ):R4 p)+(p:R4 p)*t)^2*F (k+2)=
      (11*(((k+1:ℕ):R4 p)+(p:R4 p)*t)*(((k+2:ℕ):R4 p)+(p:R4 p)*t)+3)*F (k+1)+
      (((k+1:ℕ):R4 p)+(p:R4 p)*t)^2*F k) (i : ℕ) (hi : i < p) :
    F i=b*row p ((p:R4 p)*t) i+((p:R4 p)*t)^2*(c-2*b)*second p ((p:R4 p)*t) i := by
  let s : R4 p := p*t
  have hs : s^4=0 := by dsimp [s]; rw [mul_pow,←Nat.cast_pow,ZMod.natCast_self,zero_mul]
  change F i=b*row p s i+s^2*(c-2*b)*second p s i
  induction i using Nat.twoStepInduction with
  | zero => simp [h0,row,second,seq]
  | one =>
    have u : IsUnit (1+s) := by simpa only [Nat.cast_one] using shifted_unit hp (i:=1) (by decide) (by omega) t
    have hu := ZMod.mul_inv_of_unit _ u
    apply (u.pow 2).mul_left_cancel
    change (1+s)^2*F 1=(1+s)^2*(b*(3+5*s-5*s^3)+s^2*(c-2*b)*(((1+s)⁻¹)^2))
    have inv : (1+s)^2*((1+s)⁻¹)^2=1 := by rw [←mul_pow,hu,one_pow]
    change (s+1)^2*F 1=(11*s*(s+1)+3)*b+s^2*c at h1
    linear_combination h1-s^2*(c-2*b)*inv+(10+5*s)*b*hs
  | more k prev curr =>
    have h := hr k hi
    rw [prev (by omega),curr (by omega)] at h
    have a := seq_rec hp t 1 (3+5*s-5*s^3) k hi
    have d := seq_rec hp t 0 (((1+s)⁻¹)^2) k hi
    have u := shifted_unit hp (i:=k+2) (by omega) hi t
    apply (u.pow 2).mul_left_cancel
    change (((k+2:ℕ):R4 p)+s)^2*F (k+2) =
      (((k+2:ℕ):R4 p)+s)^2*(b*row p s (k+2)+s^2*(c-2*b)*second p s (k+2))
    change (((k+2:ℕ):R4 p)+s)^2*row p s (k+2)=
      (11*(((k+1:ℕ):R4 p)+s)*(((k+2:ℕ):R4 p)+s)+3)*row p s (k+1)+
      (((k+1:ℕ):R4 p)+s)^2*row p s k at a
    change (((k+2:ℕ):R4 p)+s)^2*second p s (k+2)=
      (11*(((k+1:ℕ):R4 p)+s)*(((k+2:ℕ):R4 p)+s)+3)*second p s (k+1)+
      (((k+1:ℕ):R4 p)+s)^2*second p s k at d
    change (((k+2:ℕ):R4 p)+s)^2*F (k+2)=
      (11*(((k+1:ℕ):R4 p)+s)*(((k+2:ℕ):R4 p)+s)+3)*
      (b*row p s (k+1)+s^2*(c-2*b)*second p s (k+1))+
      (((k+1:ℕ):R4 p)+s)^2*(b*row p s k+s^2*(c-2*b)*second p s k) at h
    linear_combination h-b*a-s^2*(c-2*b)*d

end A362728.HeightFour.Transport

end

/- heightfour.apery.MirrorBlock -/
section

open Finset A362728.HeightThree A362728.HeightThree.Shift A362728.HeightTwo.Terminating
namespace A362728.HeightFour.Mirror
namespace PrivAperyMirrorblock
end PrivAperyMirrorblock
open PrivAperyMirrorblock

def b (p : ℕ) : Transport.R4 p := B (Transport.R4 p) (2*p-1)
def c (p : ℕ) : Transport.R4 p := -B (Transport.R4 p) (2*p)
def sequence (p k : ℕ) : Transport.R4 p := ordinary (Transport.R4 p) p (k+1)

theorem transfer {p i : ℕ} (hp : p.Prime) (h7 : 7≤p) (hi : i < p) :
    sequence p i=b p*Transport.row p ((p:Transport.R4 p)*(-2)) i+
      ((p:Transport.R4 p)*(-2))^2*(c p-2*b p)*Transport.second p ((p:Transport.R4 p)*(-2)) i := by
  apply Transport.block_of_recurrence hp h7 (-2) (b p) (c p) (sequence p) _ _ _ i hi
  · simp [sequence,ordinary,b]
  · have h := ordinary_rec (R:=Transport.R4 p) (N:=p) (i:=0) (by omega)
    have h0 : ordinary (Transport.R4 p) p 0=c p := by simp [ordinary,c]
    have h1 : ordinary (Transport.R4 p) p 1=b p := by simp [ordinary,b]
    simp only [recRow,Nat.cast_zero,add_zero,sub_zero,h0,h1] at h
    change _*ordinary (Transport.R4 p) p 2=_ 
    linear_combination h
  · intro k hk
    have h := ordinary_rec (R:=Transport.R4 p) (N:=p) (i:=k+1) (by omega)
    simp only [recRow,Nat.cast_succ,add_zero,sub_zero] at h
    dsimp only [sequence]
    push_cast
    linear_combination h

private theorem PrivAperyMirrorblock.agree_ord {p : ℕ} (i : ℕ) : Residue.agrees (ordinary ℚ p i) (ordinary (Transport.R4 p) p i) :=
  Residue.mul (Residue.neg (Residue.pow (Residue.neg Residue.one) i)) (Residue.nat _)

def S (p : ℕ) (t : Transport.R4 p) := Transport.moment p (Transport.second p) (Transport.row p) t

theorem true_agrees {p : ℕ} (hp : p.Prime) (h7 : 7≤p) :
    Residue.agrees (trueMoment p) (b p*Transport.moment p (Transport.row p) (Transport.row p) (-2)+
      4*(p:Transport.R4 p)^2*(c p-2*b p)*S p (-2)) := by
  let s := (p:Transport.R4 p)*(-2)
  let D := 4*(p:Transport.R4 p)^2*(c p-2*b p)
  have pointv (i : ℕ) (hi : i < p) :
      Transport.V (sequence p) i = b p*Transport.V (Transport.row p s) i+D*Transport.V (Transport.second p s) i := by
    simp only [Transport.V,transfer hp h7 hi,transfer hp h7 (by omega : i-1<p)]
    dsimp only [s,D]; ring
  have raw : Residue.agrees (trueMoment p) (∑ j ∈ range (p-1),
      Transport.V (sequence p) (j+1)*Transport.V (Transport.row p (p*(1:Transport.R4 p))) (p-(j+1))*
      (((((j+1:ℕ):Transport.R4 p)+s)⁻¹)^2)) := by
    apply Residue.sum
    intro j hj
    have hjp := mem_range.mp hj
    let i := j+1
    have hi : 0 < i := Nat.succ_pos _
    have hip : i < p := by dsimp [i]; omega
    have u := Transport.shifted_unit hp hi hip (-2)
    have un : Residue.agrees (((i:ℚ)+(-2)*p)⁻¹) ((((i:Transport.R4 p)+s)⁻¹)) := by
      apply Residue.inverse (Residue.add (Residue.nat i) ?_) ?_ (ZMod.mul_inv_of_unit _ u)
      · rw [mul_comm (p:Transport.R4 p) (-2)]; exact Residue.mul (by simpa using Residue.integer (R:=Transport.R4 p) (-2)) (Residue.nat p)
      · have less : (i:ℚ)<p := by exact_mod_cast hip
        linarith
    have h1 : Residue.agrees (2*ordinary ℚ p (j+2)-ordinary ℚ p (j+1)) (Transport.V (sequence p) i) := by
      simpa only [Transport.V,i,Nat.add_sub_cancel,sequence] using
        (Residue.sub (Residue.mul (by simpa using Residue.nat (R:=Transport.R4 p) 2) (agree_ord (p:=p) (j+2))) (agree_ord (p:=p) (j+1)))
    have h2 := Sample.literal_row_agrees (p:=p) (i:=p-i) hp h7 1 (by omega) (by omega)
    simp only [Int.cast_one,mul_one] at h2
    rw [show p+1-(j+1)=p-i+1 by dsimp [i]; omega,div_eq_mul_inv,←inv_pow,
      show (-2:ℚ)*p+j+1=(i:ℚ)+(-2)*p by dsimp [i]; push_cast; ring]
    simpa only [mul_one] using Residue.mul (Residue.mul h1 h2) (Residue.pow un 2)
  convert raw using 1
  dsimp only [S,Transport.moment]
  rw [mul_sum,mul_sum,←sum_add_distrib]
  apply sum_congr rfl
  intro j hj
  rw [pointv (j+1) (by have := mem_range.mp hj; omega)]
  rw [show (-1:Transport.R4 p)-(-2)=1 by ring]
  dsimp only [D,s]
  ring

end A362728.HeightFour.Mirror

end

/- heightfour.apery.MirrorFinal -/
section

open Finset A362728.HeightThree A362728.HeightThree.Shift A362728.HeightTwo.Terminating
open A362728.HeightFour.Endpoints A362728.HeightFour.Digits A362728.HeightFour.Harmonic
namespace A362728.HeightFour.Mirror
namespace PrivAperyMirrorfinal
end PrivAperyMirrorfinal
open PrivAperyMirrorfinal

private theorem PrivAperyMirrorfinal.nat6 {p : ℕ} (i : ℕ) : Residue.agrees (i:ℚ) (i:R6 p) := Residue.nat _

theorem negative_six {p : ℕ} [pp : Fact p.Prime] (h7 : 7≤p)
    (hb2 : Residue.agrees (B ℚ (2*p-1))
      (3+(200*x p [1,2]+1844*x p [1,4])*(3:R6 p)⁻¹)) :
    Residue.agrees (2*(p:ℚ)^2*(trueMoment p-
      B ℚ (2*p-1)*∑ j ∈ range (p-1),w p 0 (j+1))) ((-130)*x p [1,4]) := by
  let X := x p [1,2]
  let Y := x p [1,4]
  let d := (3:R6 p)⁻¹
  let a := 3+(-5*X+7*Y)*d
  let h := 1+(5*X+5*Y)*d
  let g := 3+(200*X+1844*Y)*d
  let c := 100+(480*X+15792*Y)*d
  let l := 1+(70*X+643*Y)*d
  let q := 35+50*X+1745*Y
  have ha : Residue.agrees (B ℚ p) a := base_upper_value h7
  have hh : Residue.agrees (B ℚ (p-1)) h := base_lower_value h7
  have hc : Residue.agrees (4*B ℚ (2*p)+8*B ℚ (2*p-1)) c := double_value h7
  have hg : Residue.agrees (B ℚ (2*p-1)) g := hb2
  have d3 : 3*d=1 := ZMod.mul_inv_of_unit _ (U6_unit (p:=p) (k:=3) (by decide) (by omega))
  have hq : Residue.agrees (qProfile .plus p) q := by
    have e := Pure.qprofile_six (p:=p) .plus
    norm_num only [Sample.c,Int.cast_ofNat] at e
    change Residue.agrees _ (35+Pure.value p .plus) at e
    convert e using 1
    apply (unit30 h7).mul_left_cancel
    dsimp only [q,X,Y]
    linear_combination -(Pure.value_plus h7)
  have hl : Residue.agrees (padded p p p) l := by
    convert lower_agrees (p:=p) h7 using 1
    apply (U6_unit (p:=p) (k:=3) (by decide) (by omega)).mul_left_cancel
    dsimp only [l]
    linear_combination (70*X+643*Y)*d3 - lower_value h7
  have sq (s t u v : R6 p) : (s*X+t*Y)*(u*X+v*Y)=0 := sqzero s t u v
  have final : 4*a-2*h-2*g*q+2*c*l-2*g*(a+2*h-5) = (-130)*Y := by
    dsimp only [a,h,g,q,c,l]
    linear_combination (300*X+10340*Y)*d3 - 2*d*sq 200 1844 50 1745 +
      2*d^2*sq 480 15792 70 643 - 2*d^2*sq 200 1844 5 17
  have val := Residue.sub
    (Residue.add (Residue.sub (Residue.sub (Residue.mul (nat6 4) ha) (Residue.mul (nat6 2) hh))
      (Residue.mul (Residue.mul (nat6 2) hg) hq)) (Residue.mul (Residue.mul (nat6 2) hc) hl))
    (Residue.mul (Residue.mul (nat6 2) hg) (Residue.sub (Residue.add ha (Residue.mul (nat6 2) hh)) (nat6 5)))
  have f := true_flux pp.out.pos (pp.out.odd_of_ne_two (by omega))
  have z := ShiftBase.zero_flux p (by omega) (pp.out.odd_of_ne_two (by omega))
  have plus := profile_rep .plus p (by omega)
  norm_num [Sample.r,Sample.t,Sample.a] at plus
  rw [←final]
  norm_num only [Nat.cast_ofNat] at val
  convert val using 1
  linear_combination f - 2*B ℚ (2*p-1)*z - 2*B ℚ (2*p-1)*plus

theorem negative_four {p : ℕ} [pp : Fact p.Prime] (h7 : 7≤p)
    (hb2 : Residue.agrees (B ℚ (2*p-1))
      (3+(200*x p [1,2]+1844*x p [1,4])*(3:R6 p)⁻¹)) :
    2*(b p*(Pure.M p (-2)-Pure.M p 0)+4*(p:Residue4 p)^2*(c p-2*b p)*S p (-2))=
      (-130)*(p:Residue4 p)^3*(beta p:Residue4 p) := by
  let q := ∑ j ∈ range (p-1),w p 0 (j+1)
  have h0 : Residue.agrees q (Pure.M p 0) := by simpa only [Pure.M,q,Nat.cast_zero,mul_zero] using Sample.moment_agrees pp.out h7 0
  have hb : Residue.agrees (B ℚ (2*p-1)) (b p) := Residue.nat _
  have hx := Residue.mul (Residue.nat (R:=Residue4 p) 2) (Residue.sub (true_agrees pp.out h7) (Residue.mul hb h0))
  have hh := negative_six h7 hb2
  have he : Residue.agrees ((p:ℚ)^2*(2*(trueMoment p-B ℚ (2*p-1)*q)))
      ((p:R6 p)^2*(((-130)*(p:ℤ)^3*(beta p:ℤ):ℤ):R6 p)) := by
    convert hh using 1
    · dsimp only [q]; ring
    · rw [Pure.x14_beta]; push_cast; ring
  have ee := Pure.cancel_to pp.out ((-130)*(p:ℤ)^3*(beta p:ℤ)) hx he
  push_cast at ee
  dsimp only [Pure.M] at ee ⊢
  linear_combination ee

theorem negative_constant {p : ℕ} [pp : Fact p.Prime] (h7 : 7≤p)
    (hb2 : Residue.agrees (B ℚ (2*p-1))
      (3+(200*x p [1,2]+1844*x p [1,4])*(3:R6 p)⁻¹)) :
    (p:Residue4 p)^2*S p (-2) = 2*(p:Residue4 p)^3*(beta p:Residue4 p) := by
  let A := c p-2*b p
  have bb : modp4 p (b p)=3 := by
    have hr : (A362728.aperyZetaTwo (p-1):ZMod p)=1 := by
      simpa [B,A362728.aperyZetaTwo,Finset.sum_range_succ] using A362728.Reflection.apery_reflect (p:=p) 0 pp.out.pos
    have q := HeightTwo.Bridge.apery_lucas (p:=p) 1 (p-1) (by omega)
    rw [show p*1+(p-1)=2*p-1 by omega] at q
    change modp4 p (A362728.aperyZetaTwo (2*p-1):Residue4 p)=3
    rw [map_natCast]
    have h := (ZMod.natCast_eq_natCast_iff _ _ _).mpr q
    rw [Nat.cast_mul,hr,mul_one,show A362728.aperyZetaTwo 1=3 by decide +kernel] at h
    exact h
  have cc : modp4 p (c p)= -19 := by
    have q := HeightTwo.Bridge.apery_lucas (p:=p) 2 0 pp.out.pos
    rw [add_zero,Nat.mul_comm p 2] at q
    change modp4 p (-(A362728.aperyZetaTwo (2*p):Residue4 p))= -19
    rw [map_neg,map_natCast]
    have h := (ZMod.natCast_eq_natCast_iff _ _ _).mpr q
    rw [show A362728.aperyZetaTwo 0=1 by decide +kernel,show A362728.aperyZetaTwo 2=19 by decide +kernel,mul_one] at h
    simpa using congrArg Neg.neg h
  have ea : modp4 p A= -25 := by simp only [A,map_sub,map_mul,map_ofNat,bb,cc]; ring
  have hunit : IsUnit A := by
    obtain ⟨k,hk⟩ := ZMod.natCast_zmod_surjective A
    rw [←hk,map_natCast] at ea
    rw [←hk,ZMod.isUnit_natCast_iff_not_dvd_pow pp.out (by decide : 0<4)]
    intro hd
    have h5 : (5:ZMod p)≠0 := fun e =>
      (Nat.not_dvd_of_pos_of_lt (by decide : 0<5) (by omega : 5<p)) ((ZMod.natCast_eq_zero_iff _ _).mp e)
    have h25 : (25:ZMod p)≠0 := by rw [show (25:ZMod p)=5^2 by ring]; exact pow_ne_zero _ h5
    exact h25 (by simpa [(ZMod.natCast_eq_zero_iff _ _).mpr hd] using ea)
  have ht : (p:Residue4 p)^3*(-130-90*b p-16*A)=0 := by
    simpa only [mul_zero] using top_of_modp p (b:=0) (a:= -130-90*b p-16*A) (by
      simp only [map_sub,map_neg,map_ofNat,map_mul,map_zero,bb,ea]; ring)
  have two : IsUnit (2:Residue4 p) :=
    (ZMod.isUnit_natCast_iff_not_dvd_pow pp.out (by decide : 0<4)).mpr
      (Nat.not_dvd_of_pos_of_lt (by decide : 0<2) (by omega : 2<p))
  have eight : IsUnit (8:Residue4 p) := by convert two.pow 3 using 1; norm_num
  have d2 : Pure.M p (-2)-Pure.M p 0=45*(p:Residue4 p)^3*(beta p:Residue4 p) := by
    have hm := Transport.pure_interpolation pp.out h7 (-2:Residue4 p)
    change 2*(Pure.M p (-2)-Pure.M p 0)=_ at hm
    change _=(-2:Residue4 p)*(-2+1)*(Pure.M p 1-Pure.M p 0) at hm
    rw [Pure.curvature_four h7] at hm
    apply two.mul_left_cancel
    linear_combination hm
  apply hunit.mul_left_cancel
  apply eight.mul_left_cancel
  have v := negative_four h7 hb2
  rw [d2] at v
  change 2*(b p*(45*(p:Residue4 p)^3*(beta p:Residue4 p))+4*(p:Residue4 p)^2*A*S p (-2))=_ at v
  linear_combination v+(beta p:Residue4 p)*ht

end A362728.HeightFour.Mirror

end

/- heightfour.Weighted -/
section

open Finset OMA.S_oeis_a362728 A362728.HeightTwo.Terminating
namespace A362728.HeightFour
namespace PrivHeightfourWeighted
end PrivHeightfourWeighted
open PrivHeightfourWeighted

private abbrev PrivHeightfourWeighted.c (R : Type*) [NatCast R] (i : ℕ) : R := (A108628 (i-1) : R)

private theorem PrivHeightfourWeighted.five_c {R : Type*} [CommRing R] {i : ℕ} (hi : 0 < i) :
    5*c R i = 2*B R i-B R (i-1) := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi.ne'
  have h := congrArg (fun x : ℕ => (x:R)) (five_mul_a108628 j)
  push_cast at h
  change 5*(A108628 j:R)=2*(aperyZetaTwo (j+1):R)-(aperyZetaTwo j:R)
  linear_combination h

private def PrivHeightfourWeighted.discrepancy (R : Type*) [CommRing R] (i : ℕ) : R :=
  2*(i:R)^2*c R i-(1+3*i*((i:R)+1))*B R i

private theorem PrivHeightfourWeighted.discrepancy_rec {R : Type*} [CommRing R] (i : ℕ) :
    5*discrepancy R i = -(((i:R)+1)^2*B R (i+1)+(i:R)^2*B R (i-1))
      -2*(2*i+1)*B R i := by
  have h := apery_rec (R:=R) i
  dsimp only [discrepancy]
  rcases i with _|j
  · push_cast at h ⊢
    linear_combination h
  · linear_combination h+2*((j+1:ℕ):R)^2*five_c (R:=R) (Nat.succ_pos j)

private theorem PrivHeightfourWeighted.digit_moment {p : ℕ} [pp : Fact p.Prime] (h7 : 7≤p) :
    ∑ i ∈ range p, discrepancy (ZMod p) i * B (ZMod p) (p-1-i) = 0 := by
  let b := B (ZMod p)
  let w (i : ℕ) := (2*(i:ZMod p)+1)*b i*b (p-1-i)
  have anti (i : ℕ) (hi : i<p) : w i+w (p-1-i)=0 := by
    simp only [w,Nat.sub_sub_self (by omega : i≤p-1),Nat.cast_sub (by omega : i≤p-1),
      Nat.cast_sub (by omega : 1≤p),Nat.cast_one,ZMod.natCast_self]
    ring
  have s := sum_congr rfl fun i hi => anti i (mem_range.mp hi)
  simp only [sum_add_distrib,sum_range_reflect,sum_const_zero] at s
  let q (i : ℕ) := (-1:ZMod p)^i*(i:ZMod p)^2*b i*b (i-1)
  have eqn (i : ℕ) (hi : i<p) :
      5*(discrepancy (ZMod p) i*b (p-1-i)) + 2*w i = q (i+1)-q i := by
    have reflect := Reflection.apery_reflect (p:=p) i hi
    change b (p-1-i)=(-1:ZMod p)^i*b i at reflect
    unfold w q
    rw [reflect]
    simp only [Nat.cast_add,Nat.cast_one,Nat.add_sub_cancel,pow_succ (-1:ZMod p)]
    linear_combination ((-1:ZMod p)^i*b i)*discrepancy_rec (R:=ZMod p) i
  have e := sum_congr rfl fun i hi => eqn i (mem_range.mp hi)
  simp only [sum_add_distrib,←mul_sum] at e
  rw [sum_range_sub] at e
  have qp : q p=0 := by simp [q]
  have qz : q 0=0 := by simp [q]
  rw [qp,qz,sub_self] at e
  have h5 : (5:ZMod p)≠0 := by
    exact fun h => (Nat.not_dvd_of_pos_of_lt (by decide : 0<5) (by omega : 5<p)) ((ZMod.natCast_eq_zero_iff _ _).mp h)
  apply (mul_right_inj' h5).mp
  change 5*(∑ i ∈ range p, discrepancy (ZMod p) i*b (p-1-i))=5*0
  linear_combination e-s

private theorem PrivHeightfourWeighted.lucas {p : ℕ} [Fact p.Prime] (t i : ℕ) (hi : i<p) :
    B (ZMod p) (p*t+i)= B (ZMod p) t*B (ZMod p) i := by
  simpa only [B,←Nat.cast_mul,ZMod.natCast_eq_natCast_iff] using HeightTwo.Bridge.apery_lucas t i hi

private theorem PrivHeightfourWeighted.discrepancy_block {p : ℕ} [Fact p.Prime] (h7 : 7≤p) (t i : ℕ) (hi : i<p) :
    discrepancy (ZMod p) (p*t+i)=B (ZMod p) t*discrepancy (ZMod p) i := by
  rcases i with _|i
  · simpa [discrepancy] using congrArg Neg.neg (lucas t 0 hi)
  have hu := five_c (R:=ZMod p) (i:=p*t+(i+1)) (Nat.succ_pos _)
  have hv := five_c (R:=ZMod p) (Nat.succ_pos i)
  rw [show p*t+(i+1)-1=p*t+i by omega,lucas t (i+1) hi,lucas t i (by omega)] at hu
  dsimp only [discrepancy]
  rw [lucas t (i+1) hi]
  simp only [Nat.cast_add,Nat.cast_mul,ZMod.natCast_self,zero_mul,zero_add]
  have h5 : (5:ZMod p)≠0 := by
    exact fun h => (Nat.not_dvd_of_pos_of_lt (by decide : 0<5) (by omega : 5<p)) ((ZMod.natCast_eq_zero_iff _ _).mp h)
  apply (mul_right_inj' h5).mp
  change 5*c (ZMod p) (i+1) = 2*B (ZMod p) (i+1)-B (ZMod p) i at hv
  linear_combination 2*((i:ZMod p)+1)^2*(hu-B (ZMod p) t*hv)

private theorem PrivHeightfourWeighted.sum_blocks {S : Type*} [AddCommMonoid S] (f : ℕ → S) (p m : ℕ) :
    ∑ i ∈ range (p*m), f i = ∑ t ∈ range m, ∑ j ∈ range p, f (p*t+j) := by
  induction m with
  | zero => simp
  | succ m ih => rw [Nat.mul_succ,sum_range_add,ih,sum_range_succ]

/-- The weight-two Apéry convolution that remains after the fourth-height corrections vanishes. -/
theorem fourth_moment {p : ℕ} [pp : Fact p.Prime] (h7 : 7≤p) (m : ℕ) :
    2*(∑ i ∈ range (p*m), (i:ZMod p)^2*(A108628 (i-1):ZMod p)*B (ZMod p) (p*m-1-i)) =
    ∑ i ∈ range (p*m), (1+3*(i:ZMod p)*(i+1))*B (ZMod p) i*B (ZMod p) (p*m-1-i) := by
  have d : ∑ i ∈ range (p*m), discrepancy (ZMod p) i*B (ZMod p) (p*m-1-i) = 0 := by
    rw [sum_blocks (fun i => discrepancy (ZMod p) i*B (ZMod p) (p*m-1-i))]
    apply sum_eq_zero
    intro t ht
    have ht' := mem_range.mp ht
    have fac (i : ℕ) (hi : i<p) :
        discrepancy (ZMod p) (p*t+i)*B (ZMod p) (p*m-1-(p*t+i)) =
        (B (ZMod p) t*B (ZMod p) (m-1-t))*(discrepancy (ZMod p) i*B (ZMod p) (p-1-i)) := by
      have ix : p*m-1-(p*t+i) = p*(m-1-t)+(p-1-i) := by
        have h : p*(m-1-t)+p+p*t=p*m := by
          rw [←Nat.mul_succ,←Nat.mul_add]
          congr 1; omega
        omega
      rw [ix,discrepancy_block h7 t i hi,lucas _ _ (by omega)]
      ring
    rw [sum_congr rfl (fun i hi => fac i (mem_range.mp hi)),←mul_sum,digit_moment h7,mul_zero]
  simp only [discrepancy,sub_mul,mul_assoc,sum_sub_distrib,←mul_sum] at d
  simpa only [mul_assoc] using sub_eq_zero.mp d

end A362728.HeightFour

end

/- heightfour.kernel.Weights -/
section

open Finset OMA.S_oeis_a362728 A362728.HeightTwo.Terminating A362728.HeightThree.Pair
open A362728.HeightFour.Transport (R4)
namespace A362728.HeightFour.Cancel
namespace PrivKernelWeights
end PrivKernelWeights
open PrivKernelWeights

def adj (p N : ℕ) : R4 p := ∑ i ∈ range N, (i:R4 p)^2*Transport.boundary p i*B (R4 p) (p*(N-1-i))

private theorem PrivKernelWeights.rescale_raw {p t : ℕ} (hp : p.Prime) (h7 : 7≤p) (ht : 0 < t) :
    (A108628 (p*t-1):ZMod p)=A108628 (t-1) := by
  have h := A362728Cubic.raw_cubic hp (by omega) ht 0
  simp only [zero_add,pow_one,pow_zero,mul_one] at h
  have div : (p:ℤ)∣(A108628 (t*p-1):ℤ)-A108628 (t-1) :=
    (dvd_pow_self (p:ℤ) (by decide : 3≠0)).trans h
  have eq := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr div
  rw [Int.cast_sub,Int.cast_natCast,Int.cast_natCast,sub_eq_zero] at eq
  simpa only [mul_comm p t] using eq

private theorem PrivKernelWeights.boundary_raw {p t : ℕ} (hp : p.Prime) (h7 : 7≤p) (ht : 0 < t) :
    B (ZMod p) (p*t-1)-2*B (ZMod p) (p*t)= -5*(A108628 (t-1):ZMod p) := by
  have ht' := Nat.mul_pos hp.pos ht
  have h := congrArg (fun k : ℕ => (k:ZMod p)) (five_mul_a108628 (p*t-1))
  rw [show p*t-1+1=p*t by omega] at h
  push_cast at h
  dsimp only [A362728.HeightTwo.Terminating.B]
  linear_combination h-5*rescale_raw hp h7 ht

theorem boundary_top {p : ℕ} [pp : Fact p.Prime] (h7 : 7≤p) (m : ℕ)
    (red : R4 p →+* ZMod p)
    (top : ∀ {a b : R4 p}, red a=red b → (p:R4 p)^3*a=(p:R4 p)^3*b) :
    2*(p:R4 p)^3*adj p (p*m)= -5*(p:R4 p)^3*(U (R4 p) (p*m)+3*Digits.weightedU (R4 p) (p*m)) := by
  let N := p*m
  have bl (j : ℕ) : B (ZMod p) (p*j)=B (ZMod p) j := by
    have b0 : aperyZetaTwo 0=1 := by decide +kernel
    have h := HeightTwo.Bridge.apery_lucas (p:=p) j 0 pp.out.pos
    simpa only [add_zero,b0,mul_one,A362728.HeightTwo.Terminating.B,ZMod.natCast_eq_natCast_iff] using h
  let Q := ∑ i ∈ range N, (i:ZMod p)^2*(A108628 (i-1):ZMod p)*B (ZMod p) (N-1-i)
  have d : red (adj p N)= -5*Q := by
    dsimp only [adj,Q]
    simp only [map_sum,map_mul,map_pow,map_natCast,Transport.boundary,map_sub,map_ofNat,A362728.HeightTwo.Terminating.B,mul_sum]
    apply sum_congr rfl
    intro i _
    by_cases hi : i=0
    · simp [hi]
    have eq := boundary_raw pp.out h7 (Nat.pos_of_ne_zero hi)
    have e := bl (N-1-i)
    dsimp only [A362728.HeightTwo.Terminating.B] at eq e
    rw [e,eq]; ring
  have q := fourth_moment h7 m
  change 2*Q = ∑ i ∈ range N, (1+3*(i:ZMod p)*(i+1))*B (ZMod p) i*B (ZMod p) (N-1-i) at q
  have rhs : 2*Q=red (U (R4 p) N+3*Digits.weightedU (R4 p) N) := by
    rw [q]
    simp only [U,Digits.weightedU,map_add,map_mul,map_ofNat,map_natCast,map_one,map_sum,A362728.HeightTwo.Terminating.B,mul_sum,←sum_add_distrib]
    apply sum_congr rfl
    intro i _
    ring
  have e := top (a:=2*adj p N) (b:=-5*(U (R4 p) N+3*Digits.weightedU (R4 p) N)) (by
    simp only [map_mul,map_ofNat,map_neg]
    linear_combination 2*d-5*rhs)
  change 2*(p:R4 p)^3*adj p N= -5*(p:R4 p)^3*(U (R4 p) N+3*Digits.weightedU (R4 p) N)
  linear_combination e

end A362728.HeightFour.Cancel

end

/- heightfour.kernel.Square -/
section

open Finset A362728.HeightTwo A362728.HeightTwo.Blocks
namespace A362728.HeightFour.Square
namespace PrivKernelSquare
end PrivKernelSquare
open PrivKernelSquare

abbrev R (p : ℕ) := ZMod (p^4)

private theorem PrivKernelSquare.quartic (p : ℕ) : (p:R p)^4=0 := by rw [←Nat.cast_pow,ZMod.natCast_self]

private theorem PrivKernelSquare.shifted_unit {p i : ℕ} (hp : p.Prime) (hi : 0 < i) (hip : i < p) (t : ℕ) :
    IsUnit ((p:R p)*t+i) := by
  have u := (ZMod.isUnit_natCast_iff_not_dvd_pow hp (by decide : 0 < 4)).mpr
    (Nat.not_dvd_of_pos_of_lt hi hip)
  have h : IsNilpotent ((p:R p)*t) := ⟨4,by rw [mul_pow,quartic,zero_mul]⟩
  rw [add_comm]
  exact h.isUnit_add_left_of_commute u (Commute.all _ _)

def moment (p : ℕ) (v w : ℕ → ℕ → R p) (t u : ℕ) : R p :=
  ∑ j ∈ range (p-1), v t (j+1)*w u (p-(j+1))*((((p:R p)*t+(j+1:ℕ))⁻¹)^2)

private theorem PrivKernelSquare.reflect_shift {p m t : ℕ} (ht : t < m) (hm : (p:R p)*(m:R p)=0)
    {i : ℕ} (_hi : 0 < i) (hip : i < p) :
    (p:R p)*(m-1-t:ℕ)+(p-i:ℕ)= -((p:R p)*t+i) := by
  have h := congrArg (fun k : ℕ => (k:R p)) (show m-1-t+1+t=m by omega)
  push_cast at h
  rw [Nat.cast_sub (by omega : i≤p)]
  linear_combination (p:R p)*h+hm

private theorem PrivKernelSquare.reflect_inv {p m t : ℕ} (hp : p.Prime) (ht : t < m) (hm : (p:R p)*(m:R p)=0)
    {i : ℕ} (hi : 0 < i) (hip : i < p) :
    ((p:R p)*(m-1-t:ℕ)+(p-i:ℕ))⁻¹= -((p:R p)*t+i)⁻¹ := by
  rw [reflect_shift ht hm hi hip]
  let a : R p := (p:R p)*t+i
  have u : IsUnit a := shifted_unit hp hi hip t
  apply u.neg.mul_left_cancel
  rw [ZMod.mul_inv_of_unit _ u.neg,neg_mul_neg,ZMod.mul_inv_of_unit _ u]

private theorem PrivKernelSquare.moment_reflect {p m t : ℕ} (hp : p.Prime) (ht : t < m) (hm : (p:R p)*(m:R p)=0)
    (v w : ℕ → ℕ → R p) :
    moment p w v (m-1-t) t=moment p v w t (m-1-t) := by
  rw [moment,moment,←sum_range_reflect]
  apply sum_congr rfl
  intro j hj
  have := mem_range.mp hj
  have e : p-1-1-j+1=p-(j+1) := by omega
  have ee : p-(p-(j+1))=j+1 := by omega
  rw [e,ee,reflect_inv hp ht hm (by omega : 0 < j+1) (by omega)]
  ring

private theorem PrivKernelSquare.sum_blocks {S : Type*} [AddCommMonoid S] (f : ℕ → S) (p m : ℕ) :
    ∑ i ∈ range (p*m), f i = ∑ t ∈ range m, ∑ j ∈ range p, f (p*t+j) := by
  induction m with
  | zero => simp
  | succ m ih => rw [Nat.mul_succ,sum_range_add,ih,sum_range_succ]

private theorem PrivKernelSquare.decompose_sq {p : ℕ} [pp : Fact p.Prime] (h7 : 7≤p) (m : ℕ) :
    conv (p*m) (digitF4 h7) (digitF4 h7)=
    ∑ t ∈ range m, ∑ j ∈ range (p-1), digitF4 h7 (p*t+(j+1))*digitF4 h7 (p*(m-1-t)+(p-(j+1))) := by
  rw [conv,sum_blocks]
  apply sum_congr rfl
  intro t ht
  have htm := mem_range.mp ht
  rw [show range p=range (p-1+1) from congrArg range (by omega),sum_range_succ']
  have zeroTerm : digitF4 h7 (p*t)*digitF4 h7 (p*m-p*t)=0 := by
    rw [←Nat.mul_sub,Lift.f_multiple,Lift.f_multiple]
    linear_combination digitG4 h7 t*digitG4 h7 (m-t)*quartic p
  simp only [add_zero,zeroTerm]
  apply sum_congr rfl
  intro i hi
  have := mem_range.mp hi
  have htop := congrArg (p*·) (show (m-1-t)+1+t=m by omega)
  rw [Nat.mul_add,Nat.mul_add,Nat.mul_one] at htop
  rw [show p*m-(p*t+(i+1))=p*(m-1-t)+(p-(i+1)) by omega]

/-- The two translated mixed moments have identical sums over paired blocks. -/
theorem projected_square {p : ℕ} [pp : Fact p.Prime] (h7 : 7≤p) (m : ℕ)
    (hm : (p:R p)*(m:R p)=0) (A D : ℕ → R p) (V W : ℕ → ℕ → R p)
    (row : ∀ t i : ℕ, 0 < i → i < p →
      5*digitF4 h7 (p*t+i)*(p*t+i:R p)=A t*V t i+(p:R p)^2*D t*W t i) :
    25*conv (p*m) (digitF4 h7) (digitF4 h7) =
      -(∑ t ∈ range m, A t*A (m-1-t)*moment p V V t (m-1-t))-
      2*(p:R p)^2*(∑ t ∈ range m, D t*A (m-1-t)*moment p W V t (m-1-t)) := by
  have one (t i : ℕ) (hi : 0 < i) (hip : i < p) :
      5*digitF4 h7 (p*t+i)=(A t*V t i+(p:R p)^2*D t*W t i)*((p:R p)*t+i)⁻¹ := by
    have e := row t i hi hip
    rw [←e,mul_assoc,ZMod.mul_inv_of_unit _ (shifted_unit pp.out hi hip t),mul_one]
  have block (t : ℕ) (ht : t < m) :
      25*(∑ j ∈ range (p-1), digitF4 h7 (p*t+(j+1))*digitF4 h7 (p*(m-1-t)+(p-(j+1)))) =
      -(A t*A (m-1-t))*moment p V V t (m-1-t)-
      (p:R p)^2*(D t*A (m-1-t))*moment p W V t (m-1-t)-
      (p:R p)^2*(A t*D (m-1-t))*moment p V W t (m-1-t) := by
    simp only [moment,mul_sum,←sum_sub_distrib]
    apply sum_congr rfl
    intro j hj
    let i := j+1
    let u := m-1-t
    have hip : i < p := by have := mem_range.mp hj; dsimp [i]; omega
    have hi : 0 < i := Nat.succ_pos _
    have e : (25:R p)*(digitF4 h7 (p*t+i)*digitF4 h7 (p*u+(p-i))) =
      (5*digitF4 h7 (p*t+i))*(5*digitF4 h7 (p*u+(p-i))) := by ring
    rw [e,one t i hi hip,one u (p-i) (by omega) (by omega),reflect_inv pp.out ht hm hi hip]
    linear_combination (norm := ring) -(D t*D u*W t i*W u (p-i)*(((p:R p)*t+i)⁻¹)^2)*quartic p
  have reflect : (∑ t ∈ range m, A t*D (m-1-t)*moment p V W t (m-1-t)) =
      ∑ t ∈ range m, D t*A (m-1-t)*moment p W V t (m-1-t) := by
    rw [←sum_range_reflect]
    apply sum_congr rfl
    intro t ht
    have h := mem_range.mp ht
    rw [show m-1-(m-1-t)=t by omega,moment_reflect pp.out h hm]
    ring
  rw [decompose_sq h7 m]
  have e := sum_congr rfl (fun t ht => block t (mem_range.mp ht))
  simp only [sum_sub_distrib,neg_mul,sum_neg_distrib,mul_assoc,←mul_sum] at e
  simp only [mul_assoc] at reflect ⊢
  rw [e,reflect]
  ring

end A362728.HeightFour.Square

end

/- heightfour.kernel.Evaluated -/
section

open Finset A362728.HeightTwo A362728.HeightTwo.Blocks A362728.HeightTwo.Terminating
open A362728.HeightFour.Transport (R4)
namespace A362728.HeightFour.Square

theorem evaluated {p : ℕ} [pp : Fact p.Prime] (h7 : 7≤p) (m : ℕ)
    (hm : (p:R4 p)*(m:R4 p)=0) (M D H : R4 p)
    (h0 : Transport.moment p (Transport.row p) (Transport.row p) 0=M)
    (hD : Transport.moment p (Transport.row p) (Transport.row p) 1-M=2*D)
    (hmix : ∀ t : R4 p, (p:R4 p)^2*Transport.moment p (Transport.second p) (Transport.row p) t=H) :
    25*conv (p*m) (digitF4 h7) (digitF4 h7) =
    -(∑ t ∈ range m, (M+(t:R4 p)*(t+1)*D)*B (R4 p) (p*t)*B (R4 p) (p*(m-1-t)))-
    2*H*(∑ t ∈ range m, (t:R4 p)^2*Transport.boundary p t*B (R4 p) (p*(m-1-t))) := by
  let A (t : ℕ) := B (R4 p) (p*t)
  let C (t : ℕ) := (t:R4 p)^2*Transport.boundary p t
  let V (t i : ℕ) := Transport.V (Transport.row p ((p:R4 p)*t)) i
  let W (t i : ℕ) := Transport.V (Transport.second p ((p:R4 p)*t)) i
  have row (t i : ℕ) (hi : 0 < i) (hip : i < p) : 5*digitF4 h7 (p*t+i)*(p*t+i:R4 p)=
      A t*V t i+(p:R4 p)^2*C t*W t i := by
    have hnd : ¬p∣p*t+i := (Nat.dvd_add_right (dvd_mul_right p t)).not.mpr (Nat.not_dvd_of_pos_of_lt hi hip)
    have h := Lift.f_weight h7 (p*t+i)
    rw [if_neg hnd,sub_zero,Nat.cast_add,Nat.cast_mul] at h
    have r := Transport.raw_block pp.out h7 t i hi hip
    dsimp only [A,V,W,C,Bridge.rawC] at *
    linear_combination 5*h+r
  have e := projected_square h7 m hm A C V W row
  have mv (f : R4 p → ℕ → R4 p) (t : ℕ) (ht : t < m) :
      moment p (fun u i => Transport.V (f ((p:R4 p)*u)) i) V t (m-1-t)=
      Transport.moment p f (Transport.row p) (t:R4 p) := by
    have a := congrArg (fun j : ℕ => (j:R4 p)) (show m-1-t+1+t=m by omega)
    push_cast at a
    have hshift : (p:R4 p)*(m-1-t:ℕ)=p*(-1-(t:R4 p)) := by linear_combination (p:R4 p)*a+hm
    rw [moment,Transport.moment]
    apply sum_congr rfl
    intro j _
    dsimp only [V]
    rw [hshift,add_comm ((p:R4 p)*t)]
  have pure (t : ℕ) : Transport.moment p (Transport.row p) (Transport.row p) (t:R4 p)=
      M+(t:R4 p)*(t+1)*D := by
    have h := Transport.pure_interpolation pp.out h7 (t:R4 p)
    rw [h0,hD] at h
    have two := (ZMod.isUnit_natCast_iff_not_dvd_pow pp.out (by decide : 0 < 4)).mpr
      (Nat.not_dvd_of_pos_of_lt (by decide : 0 < 2) (by omega : 2 < p))
    apply two.mul_left_cancel
    linear_combination h
  rw [e]
  congr 1
  · congr 1
    apply sum_congr rfl
    intro t ht
    rw [mv (Transport.row p) t (mem_range.mp ht),pure]
    dsimp [A]; ring
  · rw [mul_sum,mul_sum]
    apply sum_congr rfl
    intro t ht
    rw [mv (Transport.second p) t (mem_range.mp ht)]
    dsimp only [A,C]
    linear_combination 2*(t:R4 p)^2*Transport.boundary p t*B (R4 p) (p*(m-1-t))*hmix (t:R4 p)

end A362728.HeightFour.Square

end

/- heightfour.kernel.Cancel -/
section

open Finset A362728.HeightTwo A362728.HeightTwo.Blocks A362728.HeightTwo.Terminating A362728.HeightThree.Pair
open A362728.HeightFour.Transport (R4)
namespace A362728.HeightFour.Cancel
namespace PrivKernelCancel
end PrivKernelCancel
open PrivKernelCancel

private theorem PrivKernelCancel.pair_scale {p : ℕ} (N : ℕ) (w : ℕ → R4 p)
    (scale : ∀ i, (p:R4 p)*B (R4 p) (p*i)=p*B (R4 p) i) :
    (p:R4 p)*(∑ t ∈ range N, w t*B (R4 p) (p*t)*B (R4 p) (p*(N-1-t)))=
    (p:R4 p)*(∑ t ∈ range N, w t*B (R4 p) t*B (R4 p) (N-1-t)) := by
  rw [mul_sum,mul_sum]
  apply sum_congr rfl
  intro t _
  linear_combination (w t*B (R4 p) (p*(N-1-t)))*scale t+(w t*B (R4 p) t)*scale (N-1-t)

theorem square_sum {p : ℕ} [pp : Fact p.Prime] (h7 : 7≤p) (m : ℕ) (K b : R4 p)
    (scale : ∀ i, (p:R4 p)*B (R4 p) (p*i)=p*B (R4 p) i)
    (red : R4 p →+* ZMod p) (top : ∀ {a c : R4 p}, red a=red c → (p:R4 p)^3*a=(p:R4 p)^3*c)
    (h0 : 2*Transport.moment p (Transport.row p) (Transport.row p) 0=
      10*(p:R4 p)*K+15*(p:R4 p)^3*(10*b))
    (h1 : 2*(Transport.moment p (Transport.row p) (Transport.row p) 1-
      Transport.moment p (Transport.row p) (Transport.row p) 0)=90*(p:R4 p)^3*(10*b))
    (hT : ∀ t : R4 p, (p:R4 p)^2*Transport.moment p (Transport.second p) (Transport.row p) t=
      2*(p:R4 p)^3*(10*b)) :
    25*conv (p*(p*(p*(p*m)))) (digitF4 h7) (digitF4 h7)=
      -5*(p:R4 p)*K*U (R4 p) (p*(p*(p*m)))+
      25*(p:R4 p)^3*b*(3*Digits.weightedU (R4 p) (p*(p*(p*m)))+U (R4 p) (p*(p*(p*m)))) := by
  let P : R4 p := p
  let N := p*(p*(p*m))
  let T := Transport.moment p (Transport.row p) (Transport.row p)
  let V0 := ∑ i ∈ range N, B (R4 p) (p*i)*B (R4 p) (p*(N-1-i))
  let w (i : ℕ) := (i:R4 p)*(i+1)
  let V1 := ∑ i ∈ range N, w i*B (R4 p) (p*i)*B (R4 p) (p*(N-1-i))
  have two := (ZMod.isUnit_natCast_iff_not_dvd_pow pp.out (by decide : 0 < 4)).mpr
    (Nat.not_dvd_of_pos_of_lt (by decide : 0 < 2) (by omega : 2 < p))
  have a : T 0=5*P*K+75*P^3*b := by apply two.mul_left_cancel; linear_combination h0
  have d : T 1-(5*P*K+75*P^3*b)=2*(225*P^3*b) := by
    apply two.mul_left_cancel
    change 2*(T 1-T 0)=90*P^3*(10*b) at h1
    linear_combination h1+2*a
  have hn : P*(N:R4 p)=0 := by
    have nil : P^4=0 := by dsimp only [P]; rw [←Nat.cast_pow,ZMod.natCast_self]
    dsimp only [N,P] at nil ⊢
    push_cast
    linear_combination (m:R4 p)*nil
  have h := Square.evaluated h7 N hn (5*P*K+75*P^3*b) (225*P^3*b) (20*P^3*b) a d
    (fun t => by linear_combination hT t)
  have split : (∑ t ∈ range N, (5*P*K+75*P^3*b+(t:R4 p)*(t+1)*(225*P^3*b))*
      B (R4 p) (p*t)*B (R4 p) (p*(N-1-t)))=(5*P*K+75*P^3*b)*V0+225*P^3*b*V1 := by
    dsimp only [V0,V1]
    rw [mul_sum,mul_sum,←sum_add_distrib]
    apply sum_congr rfl
    intro t _
    dsimp only [w]; ring
  rw [split] at h
  change 25*conv (p*N) (digitF4 h7) (digitF4 h7)=
    -((5*P*K+75*P^3*b)*V0+225*P^3*b*V1)-2*(20*P^3*b)*adj p N at h
  have s0 : P*V0=P*U (R4 p) N := by
    simpa only [V0,U,one_mul] using pair_scale N (fun _ => (1:R4 p)) scale
  have s1 : P*V1=P*Digits.weightedU (R4 p) N := pair_scale N w scale
  have z := boundary_top h7 (p*(p*m)) red top
  change 2*P^3*adj p N= -5*P^3*(U (R4 p) N+3*Digits.weightedU (R4 p) N) at z
  change 25*conv (p*N) (digitF4 h7) (digitF4 h7)=
    -5*P*K*U (R4 p) N+25*P^3*b*(3*Digits.weightedU (R4 p) N+U (R4 p) N)
  linear_combination h-(5*K+75*P^2*b)*s0-(225*P^2*b)*s1-20*b*z

end A362728.HeightFour.Cancel

end

/- heightfour.pack.H3Arithmetic -/
section

open Finset PowerSeries OMA.S_oeis_a362728 A362728.PrimeIndex
open A362728.HeightTwo A362728.HeightTwo.Blocks A362728.HeightTwo.Terminating A362728.HeightThree.Pair
open A362728.HeightFour.Transport (R4)
namespace A362728.HeightFour

theorem kernel_from_mixed_samples {p : ℕ} [pp : Fact p.Prime] (h7 : 7≤p)
    (K b : R4 p)
    (mixed : ∀ m : ℕ, 5*(2*(p:R4 p)^3*conv (p*m) (digitF4 h7) (digitI4 h7)+
      2*(p:R4 p)^2*conv (p*(p*m)) (digitF4 h7) (digitJ4 h7)+
      2*(p:R4 p)*conv (p*(p*(p*m))) (digitF4 h7) (digitG4 h7)) =
      (p:R4 p)*K*U (R4 p) (p*(p*(p*m)))-
      5*(p:R4 p)^3*b*(3*Digits.weightedU (R4 p) (p*(p*(p*m)))+U (R4 p) (p*(p*(p*m)))))
    (h0 : 2*Transport.moment p (Transport.row p) (Transport.row p) 0=
      10*(p:R4 p)*K+15*(p:R4 p)^3*(10*b))
    (h1 : 2*(Transport.moment p (Transport.row p) (Transport.row p) 1-
      Transport.moment p (Transport.row p) (Transport.row p) 0)=90*(p:R4 p)^3*(10*b))
    (hT : ∀ t : R4 p, (p:R4 p)^2*Transport.moment p (Transport.second p) (Transport.row p) t=
      2*(p:R4 p)^3*(10*b))
    : ∀ m, padicNorm p (coeff m (kernelFour p (defect p pp.out))) ≤ (p:ℚ)⁻¹ := by
  intro m
  apply (coeff_kernel_four_mod_iff h7 m).mpr
  have s := Cancel.square_sum h7 m K b (apery_scale_four_weighted pp.out h7) (modp4 p)
    (fun {_ _} h => top_of_modp p h) h0 h1 hT
  have q := mixed m
  have five := (ZMod.isUnit_natCast_iff_not_dvd_pow pp.out (by decide : 0 < 4)).mpr
    (Nat.not_dvd_of_pos_of_lt (by decide : 0 < 5) (by omega : 5 < p))
  apply (five.pow 2).mul_left_cancel
  linear_combination s+5*q

end A362728.HeightFour

open PowerSeries OMA.S_oeis_a362728 A362728.PrimeIndex A362728.HeightTwo A362728.HeightFour.Digits
namespace A362728.HeightFour

/-- Each coefficient of the fourth Cartier kernel is divisible by p. -/
theorem fourth_kernel {p : ℕ} (hp : p.Prime) (h7 : 7≤p) :
    ∀ m, padicNorm p (coeff m (kernelFour p (defect p hp))) ≤ (p:ℚ)⁻¹ := by
  let : Fact p.Prime := ⟨hp⟩
  have ht := raw_harmonics (p:=p) h7
  have hc := Pure.curvature_four (p:=p) h7
  have h0 := Pure.baseline_four (p:=p) h7
  dsimp only [Pure.M] at hc h0
  have pos := Sample.positive_constant (p:=p) h7 hc
  have neg := Mirror.negative_constant (p:=p) h7 (Endpoints.double_lower_value h7 ht)
  have beta_eq : (p:Residue4 p)^3*(beta p:Residue4 p)=
      (p:Residue4 p)^3*(10*(beta10 p:Residue4 p)) := by
    let red := ZMod.castHom (pow_dvd_pow p (by decide : 4≤6)) (Residue4 p)
    have h := (constants6 (p:=p) h7).2
    rw [show H14 p=(beta p:D6 p) by simp [beta]] at h
    have v := congrArg red h
    simp only [map_mul,map_ofNat,map_natCast] at v
    rw [v]
  apply kernel_from_mixed_samples h7 (K p:Residue4 p) (beta10 p:Residue4 p)
    (normalized_mixed h7 ht) _ _ _
  · linear_combination h0+15*beta_eq
  · linear_combination 2*hc+90*beta_eq
  · intro t
    have h := Transport.mixed_constant_from_reflected_samples hp h7
        (2*(p:Residue4 p)^3*(beta p:Residue4 p)) pos neg t
    linear_combination h+2*beta_eq

end A362728.HeightFour

end

theorem OMA.solution : OMA.R_oeis_a362728_R1.H3 := by
  intro p hp h7
  exact A362728.HeightFour.fourth_kernel hp h7
