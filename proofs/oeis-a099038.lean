import OMAStatements.S_oeis_a099038

/-!
Mathar's recurrence for the Krawtchouk diagonal sums.
The product of the algebraic discriminant and the squared generating function
is one. The formal derivative of this identity gives the required recurrence.
The coefficient calculation uses the central binomial generating series and
a finite reindexing of the original alternating binomial sum.
The earlier team note 135302 also proposed the diagonal-series approach.
-/

open PowerSeries
noncomputable section

namespace Krawtchouk

abbrev Series := PowerSeries ℤ

def discriminant : Series := (1-X+X^2)^2 - C 4 * X^3

private def shifted (c : ℤ) (k : ℕ) (s : Series) := C c * (X^k*s)

private theorem readShift (c : ℤ) (k n : ℕ) (s : Series) (h : k ≤ n) :
    coeff n (shifted c k s) = c * coeff (n-k) s := by
  unfold shifted
  rw [coeff_C_mul, coeff_X_pow_mul', if_pos h]

private theorem euler (a : ℕ → ℤ) :
    (X : Series) * derivative ℤ (mk a) = mk (fun n : ℕ => (n:ℤ)*a n) := by
  ext n
  cases n with
  | zero => simp [coeff_zero_eq_constantCoeff]
  | succ n =>
    rw [coeff_succ_X_mul, coeff_derivative]
    simp [mul_comm]

private theorem differential {s : Series} (h : discriminant * s^2 = 1) :
    discriminant * derivative ℤ s + (-1+3*X-9*X^2+2*X^3)*s = 0 := by
  let t : Series := X
  have hs : s ≠ 0 := by rintro rfl; simp at h
  have hD : derivative ℤ discriminant = 2*(-1+3*t-9*t^2+2*t^3) := by
    have hc : derivative ℤ (4 : Series) = 0 := (derivative ℤ).map_natCast 4
    simp [discriminant, t, Derivation.leibniz, smul_eq_mul, hc] <;> ring
  have h₁ := congrArg (derivative ℤ) h
  rw [Derivation.leibniz, derivative_pow, hD] at h₁
  simp [smul_eq_mul, t] at h₁
  have h₂ : (2*s) * (discriminant * derivative ℤ s +
      (-1+3*X-9*X^2+2*X^3)*s) = 0 := by linear_combination h₁
  have htwo : (2 : Series) ≠ 0 := by
    intro hzero
    have he : (1 : Series) + 1 = 0 := by simpa only [one_add_one_eq_two] using hzero
    have hx := congrArg (constantCoeff (R := ℤ)) he
    simp only [map_add, map_one, map_zero] at hx
    omega
  exact (mul_eq_zero.mp h₂).resolve_left (mul_ne_zero htwo hs)

/-- The integral algebraic generating-function identity implies the exact
five-lag recurrence in Mathar's conjecture, including its endpoint n=5. -/
theorem recurrence_of_generating_function (a : ℕ → ℤ)
    (h : discriminant * (mk a)^2 = 1) (n : ℕ) (hn : 5 ≤ n) :
    (n:ℤ)*a n - n*a (n-1) + n*a (n-2) + 3*(-(n:ℤ)+1)*a (n-3) +
      (-5*(n:ℤ)+13)*a (n-4) + ((n:ℤ)-3)*a (n-5) = 0 := by
  let s : Series := mk a
  let e : Series := X * derivative ℤ s
  have ode := differential h
  have hsum :
      e + shifted (-1) 1 e + shifted 1 2 e + shifted (-3) 3 e
        + shifted (-5) 4 e + shifted 1 5 e
        + shifted (-1) 1 s + shifted 2 2 s + shifted (-6) 3 s
        + shifted (-7) 4 s + shifted 2 5 s = 0 := by
    dsimp [shifted, e, s, discriminant] at *
    norm_num at *
    linear_combination (X*(1+X))*ode
  have hout := congrArg (coeff n) hsum
  simp only [map_add, map_zero, readShift _ 1 n _ (by omega),
    readShift _ 2 n _ (by omega), readShift _ 3 n _ (by omega),
    readShift _ 4 n _ (by omega), readShift _ 5 n _ hn] at hout
  dsimp only [e,s] at hout
  rw [euler] at hout
  simp only [coeff_mk] at hout
  push_cast [Nat.cast_sub (show 1 ≤ n by omega), Nat.cast_sub (show 2 ≤ n by omega),
    Nat.cast_sub (show 3 ≤ n by omega), Nat.cast_sub (show 4 ≤ n by omega),
    Nat.cast_sub hn] at hout
  linear_combination hout

end Krawtchouk
end

namespace Krawtchouk.CentralBinomial
open PowerSeries
noncomputable section

def series : PowerSeries ℤ := PowerSeries.mk (fun n => (n.centralBinom : ℤ))

lemma euler_coeff (n : ℕ) :
    coeff n (X * derivative ℤ series) = n * (n.centralBinom : ℤ) := by
  cases n with
  | zero => simp [coeff_zero_eq_constantCoeff]
  | succ n => rw [coeff_succ_X_mul, coeff_derivative]; simp [series, mul_comm]

lemma dispatch : derivative ℤ series - C 4 * (X * derivative ℤ series) = C 2 * series := by
  ext n
  rw [map_sub, coeff_C_mul, coeff_C_mul, euler_coeff, coeff_derivative]
  simp only [series, coeff_mk]
  have h : ((n : ℤ) + 1) * ((n+1).centralBinom : ℤ) =
      2 * (2*n+1) * (n.centralBinom : ℤ) := by
    exact_mod_cast Nat.succ_mul_centralBinom_succ n
  linarith only [h]

/-- The square of the central-binomial generating function is 1/(1-4X). -/
theorem quadratic : (1-C 4 * X) * series ^ 2 = 1 := by
  let F : PowerSeries ℤ := (1-C 4 * X) * series ^ 2
  have hder : derivative ℤ F = 0 := by
    dsimp [F]
    simp only [Derivation.leibniz, map_sub, derivative_one, derivative_C, derivative_X,
      derivative_pow, smul_eq_mul, zero_sub, mul_zero, add_zero, mul_one, pow_one, Nat.reduceSub]
    have h := dispatch
    have c2 : (C (2 : ℤ) : PowerSeries ℤ) = 2 := by norm_num
    have c4 : (C (4 : ℤ) : PowerSeries ℤ) = 4 := by norm_num
    rw [c2, c4] at h
    rw [c4]
    linear_combination (2 * series) * h
  change F = 1
  ext n
  cases n with
  | zero => simp [F, coeff_zero_eq_constantCoeff, series, Nat.centralBinom]
  | succ n =>
    have h := congrArg (coeff n) hder
    rw [coeff_derivative, map_zero] at h
    have hz := (mul_eq_zero.mp h).resolve_right (by omega : (n : ℤ) + 1 ≠ 0)
    simpa using hz

end
end Krawtchouk.CentralBinomial

namespace Krawtchouk.CentralBinomial
open PowerSeries
noncomputable section

abbrev P := PowerSeries ℤ

def denom : P := 1-X+X^2

def invDenom : P := PowerSeries.invOfUnit denom 1

lemma cancel_denom : denom * invDenom = 1 := by
  apply PowerSeries.mul_invOfUnit
  simp [denom]

def arg : P := X^3 * invDenom^2

lemma arg_ok : PowerSeries.HasSubst arg :=
  PowerSeries.HasSubst.of_constantCoeff_zero' (by simp [arg])

def closedForm : P := invDenom * PowerSeries.subst arg series

theorem closedForm_equation : (denom^2 - 4*X^3) * closedForm^2 = 1 := by
  let phi : P →ₐ[ℤ] P := PowerSeries.substAlgHom arg_ok
  have hx : phi X = arg := PowerSeries.substAlgHom_X arg_ok
  have hs : phi series = PowerSeries.subst arg series := by
    dsimp [phi]
    rw [PowerSeries.coe_substAlgHom]
  have hq := congrArg phi quadratic
  have c4 : (C (4 : ℤ) : P) = 4 := by norm_num
  rw [c4] at hq
  simp only [map_mul, map_sub, map_one, map_pow, map_ofNat, hx, hs] at hq
  have hinv : denom^2 * invDenom^2 = 1 := by rw [← mul_pow, cancel_denom, one_pow]
  unfold closedForm
  calc
    (denom^2-4*X^3) * (invDenom * subst arg series)^2 =
        (denom^2 * invDenom^2 - 4 * arg) * (subst arg series)^2 := by unfold arg; ring
    _ = 1 := by rw [hinv]; exact hq

end
end Krawtchouk.CentralBinomial

namespace Krawtchouk.CentralBinomial
open PowerSeries Finset
noncomputable section

lemma subst_truncated {F B : P} (hB : PowerSeries.HasSubst B) (n i : ℕ)
    (vanishes : ∀ j, n < j → coeff i (B^j) = 0) :
    coeff i (subst B F) = coeff i (∑ j ∈ range (n+1), C (coeff j F) * B^j) := by
  rw [coeff_subst' hB, map_sum]
  simp only [coeff_C_mul, smul_eq_mul]
  apply finsum_eq_sum_of_support_subset
  intro j hj
  change coeff j F * coeff i (B^j) ≠ 0 at hj
  by_contra h
  have hlt : n < j := by simpa using h
  exact hj (by simp [vanishes j hlt])

lemma power_arg (j : ℕ) : arg^j = X^(3*j) * invDenom^(2*j) := by
  rw [arg, mul_pow, ← pow_mul, ← pow_mul]

lemma closedForm_coeff (n : ℕ) :
    coeff n closedForm = ∑ j ∈ range (n+1), (j.centralBinom : ℤ) *
      coeff n (X^(3*j) * invDenom^(2*j+1)) := by
  let F := ∑ j ∈ range (n+1), C (coeff j series) * arg^j
  have trunc {i : ℕ} (hi : i ≤ n) : coeff i (subst arg series) = coeff i F := by
    apply subst_truncated arg_ok n i
    intro j hj
    rw [power_arg, coeff_X_pow_mul', if_neg (by omega)]
  have hprod : coeff n closedForm = coeff n (invDenom * F) := by
    rw [closedForm, coeff_mul, coeff_mul]
    apply sum_congr rfl
    intro p hp
    have he := mem_antidiagonal.mp hp
    rw [trunc (by omega : p.2 ≤ n)]
  rw [hprod]
  dsimp only [F]
  rw [mul_sum, map_sum]
  apply sum_congr rfl
  intro j hj
  have h : invDenom * (C (coeff j series) * arg^j) =
      C (coeff j series) * (X^(3*j) * invDenom^(2*j+1)) := by
    rw [power_arg, pow_succ]
    ring
  rw [h, coeff_C_mul]
  simp [series]

end
end Krawtchouk.CentralBinomial

namespace Krawtchouk.CentralBinomial

open Finset PowerSeries

lemma signed_pow_coeff (r v : ℕ) :
    PowerSeries.coeff v ((1-X : P)^r) = (-1:ℤ)^v * r.choose v := by
  have hbase : (1-Polynomial.X : Polynomial ℤ) =
      Polynomial.C (-1) * (Polynomial.X + Polynomial.C (-1)) := by simp [sub_eq_add_neg]
  have h : ((1-Polynomial.X : Polynomial ℤ)^r).coeff v =
      (-1:ℤ)^v * r.choose v := by
    rw [hbase, mul_pow, ← map_pow, Polynomial.coeff_C_mul, Polynomial.coeff_X_add_C_pow]
    by_cases hv : v ≤ r
    · rw [← mul_assoc, ← pow_add, show r+(r-v) = v+2*(r-v) by omega, pow_add, pow_mul]
      norm_num
    · simp [Nat.choose_eq_zero_of_lt (by omega : r < v)]
  rw [← Polynomial.coeff_coe, Polynomial.coe_pow, Polynomial.coe_sub, Polynomial.coe_one,
    Polynomial.coe_X] at h
  exact h

theorem coeff_invDenom_pow (d m : ℕ) :
    PowerSeries.coeff m (invDenom^(d+1)) =
    ∑ v ∈ Finset.range (m/2+1), (-1:ℤ)^v * ((d+(m-v)).choose d : ℤ) *
      ((m-v).choose v : ℤ) := by
  let y : P := X*(1-X)
  have hy : HasSubst y := HasSubst.of_constantCoeff_zero' (by simp [y])
  let Φ : P →ₐ[ℤ] P := substAlgHom hy
  have hx : Φ X = y := substAlgHom_X hy
  have hyden : 1-y = denom := by dsimp [y,denom]; ring
  have geo : Φ (mk 1) * denom = 1 := by
    have h := congrArg Φ (mk_one_mul_one_sub_eq_one ℤ)
    simpa only [map_mul,map_sub,map_one,hx,hyden] using h
  have hu : Φ (mk 1) = invDenom := by
    calc
      _ = Φ (mk 1) * (denom * invDenom) := by rw [cancel_denom,mul_one]
      _ = invDenom := by rw [← mul_assoc,geo,one_mul]
  let B : P := mk (fun r => ((d+r).choose d : ℤ))
  have hp : invDenom^(d+1) = subst y B := by
    rw [← hu, ← map_pow, mk_one_pow_eq_mk_choose_add ℤ d]
    exact congrFun (coe_substAlgHom hy) B
  have hc (r : ℕ) : coeff m (y^r) =
      if r ≤ m then (-1:ℤ)^(m-r) * r.choose (m-r) else 0 := by
    dsimp [y]
    rw [mul_pow,coeff_X_pow_mul']
    split_ifs
    · exact signed_pow_coeff _ _
    · rfl
  let term (r : ℕ) : ℤ := ((d+r).choose d : ℤ) * ((-1:ℤ)^(m-r) * r.choose (m-r))
  have sumRange : coeff m (subst y B) = ∑ r ∈ range (m+1), term r := by
    rw [coeff_subst' hy]
    rw [finsum_eq_finsetSum_of_support_subset _ (s := range (m+1))]
    · apply sum_congr rfl
      intro r hr
      have hrm := mem_range.mp hr
      rw [hc, if_pos (by omega)]
      simp [term,B,coeff_mk]
    · intro r hr
      by_contra! hn
      simp only [Finset.mem_coe,mem_range,not_lt] at hn
      apply hr
      change (coeff r B) • (coeff m (y^r)) = 0
      rw [hc,if_neg (by omega)]
      simp
  let J := (range (m+1)).filter (fun r => m-r ≤ r)
  have jcut : ∑ r ∈ J, term r = ∑ r ∈ range (m+1), term r := by
    apply sum_subset (filter_subset _ _)
    intro r hr hnot
    simp only [J,mem_filter,hr,true_and] at hnot
    have hrv : r < m-r := by omega
    simp [term,Nat.choose_eq_zero_of_lt hrv]
  rw [hp,sumRange,← jcut]
  refine sum_bij' (fun r _ => m-r) (fun v _ => m-v) ?_ ?_ ?_ ?_ ?_
  · intro r hr
    simp only [J,mem_filter,mem_range] at hr ⊢
    omega
  · intro v hv
    simp only [J,mem_filter,mem_range] at hv ⊢
    exact ⟨by omega,by omega⟩
  · intro r hr
    simp only [J,mem_filter,mem_range] at hr
    omega
  · intro v hv
    have := mem_range.mp hv
    omega
  · intro r hr
    simp only [J,mem_filter,mem_range] at hr
    rw [show m-(m-r)=r by omega]
    dsimp [term]
    ring

end Krawtchouk.CentralBinomial

namespace Krawtchouk

open Finset

/-- Choose the four kinds of terms in either order. There are u scalar t
terms, v scalar -t² terms, j factors tz and j factors t²/z. -/
theorem multinomial_balance (u v j : ℕ) :
    (u+v+2*j).choose (j+v) * (j+v).choose v * (u+j).choose j =
    (2*j).choose j * (u+v+2*j).choose (2*j) * (u+v).choose v := by
  let N := u+v+2*j
  have fact (n k l : ℕ) (hn : n = k+l) :
      n.choose k * (k.factorial * l.factorial) = n.factorial := by
    have h := Nat.choose_mul_factorial_mul_factorial (show k ≤ n by omega)
    rw [show n-k=l by omega, Nat.mul_assoc] at h
    exact h
  change N.choose (j+v) * _ * _ = _ * N.choose (2*j) * _
  apply Nat.eq_of_mul_eq_mul_right (Nat.mul_pos (Nat.mul_pos (Nat.factorial_pos u)
    (Nat.factorial_pos v)) (pow_pos (Nat.factorial_pos j) 2))
  calc
    _ = N.choose (j+v) * (((j+v).choose v * (v.factorial*j.factorial)) *
        ((u+j).choose j * (j.factorial*u.factorial))) := by ring
    _ = N.factorial := by
      rw [fact _ v j (by omega), fact _ j u (by omega), fact N (j+v) (u+j) (by dsimp [N]; omega)]
    _ = N.choose (2*j) * (((2*j).choose j * (j.factorial*j.factorial)) *
        ((u+v).choose v * (v.factorial*u.factorial))) := by
      rw [fact _ j j (by omega), fact _ v u (by omega), fact N (2*j) (u+v) (by dsimp [N]; omega)]
    _ = _ := by ring

/-- After j pairs of opposite powers have been chosen, the two other
classes have sizes u and v with u+2v+3j=n. -/
def balancedTerm (n j v : ℕ) : ℤ :=
  let u := n-(3*j+2*v)
  (-1:ℤ)^v * ((2*j).choose j : ℤ) * ((u+v+2*j).choose (2*j) : ℤ) *
    ((u+v).choose v : ℤ)

theorem finite_balance (n : ℕ) :
    (∑ k ∈ range (n/2+1), ((n-k).choose k : ℤ) *
      ∑ i ∈ range (n+1), (-1:ℤ)^i * k.choose i *
        (if i ≤ k then ((n-2*k).choose (k-i) : ℤ) else 0)) =
    ∑ p ∈ ((range (n+1) ×ˢ range (n+1)).filter fun p => 3*p.1+2*p.2 ≤ n),
      balancedTerm n p.1 p.2 := by
  let I := range (n/2+1) ×ˢ range (n+1)
  let U := I.filter fun p => p.2 ≤ p.1 ∧ p.1-p.2 ≤ n-2*p.1
  let raw (p : ℕ × ℕ) : ℤ := ((n-p.1).choose p.1 : ℤ) *
    ((-1:ℤ)^p.2 * p.1.choose p.2 * (if p.2 ≤ p.1 then ((n-2*p.1).choose (p.1-p.2) : ℤ) else 0))
  have cut : ∑ p ∈ U, raw p = ∑ p ∈ I, raw p := by
    apply sum_subset (filter_subset _ _)
    intro p hp hout
    simp only [U, mem_filter, hp, true_and] at hout
    by_cases hi : p.2 ≤ p.1
    · have hb : n-2*p.1 < p.1-p.2 := by omega
      simp [raw, hi, Nat.choose_eq_zero_of_lt hb]
    · simp [raw, hi]
  calc
    _ = ∑ p ∈ I, raw p := by
      rw [sum_product]
      simp only [raw, Finset.mul_sum]
    _ = ∑ p ∈ U, raw p := cut.symm
    _ = _ := by
      refine sum_bij' (fun p _ => (p.1-p.2,p.2)) (fun q _ => (q.1+q.2,q.2)) ?_ ?_ ?_ ?_ ?_
      · rintro ⟨k,i⟩ h
        simp only [U,I,mem_filter,mem_product,mem_range] at h ⊢
        exact ⟨⟨by omega,by omega⟩,by omega⟩
      · rintro ⟨j,v⟩ h
        simp only [U,I,mem_filter,mem_product,mem_range] at h ⊢
        exact ⟨⟨by omega,by omega⟩,by omega,by omega⟩
      · rintro ⟨k,i⟩ h
        simp only [U,I,mem_filter,mem_product,mem_range] at h
        exact Prod.ext (by dsimp; omega) rfl
      · rintro ⟨j,v⟩ h
        simp
      · rintro ⟨k,i⟩ h
        simp only [U,I,mem_filter,mem_product,mem_range] at h
        obtain ⟨⟨hk,hi⟩,hik,hbi⟩ := h
        let j := k-i
        let u := n-(3*j+2*i)
        have ek : k=j+i := by dsimp [j]; omega
        have en : n-k=u+i+2*j := by dsimp [u,j]; omega
        have em : n-2*k=u+j := by dsimp [u,j]; omega
        have ei : k-i=j := rfl
        change ((n-k).choose k : ℤ) * ((-1:ℤ)^i * k.choose i *
          (if i ≤ k then ((n-2*k).choose (k-i) : ℤ) else 0)) =
          (-1:ℤ)^i * ((2*j).choose j : ℤ) * ((u+i+2*j).choose (2*j) : ℤ) *
            ((u+i).choose i : ℤ)
        rw [if_pos hik, en, em, ei, ek]
        have hnat := multinomial_balance u i j
        have hz := congrArg (fun x : ℕ => (x : ℤ)) hnat
        push_cast at hz
        linear_combination ((-1:ℤ)^i)*hz

end Krawtchouk

namespace Krawtchouk.CentralBinomial
open PowerSeries Finset
noncomputable section

theorem close_balance (invCoeff : ∀ d m : ℕ, coeff m (invDenom^(d+1)) =
    ∑ v ∈ range (m/2+1), (-1:ℤ)^v * ((d+(m-v)).choose d : ℤ) * ((m-v).choose v : ℤ))
    (n : ℕ) : coeff n closedForm =
    ∑ p ∈ ((range (n+1) ×ˢ range (n+1)).filter fun p => 3*p.1+2*p.2 ≤ n),
      Krawtchouk.balancedTerm n p.1 p.2 := by
  rw [closedForm_coeff, sum_filter, sum_product]
  apply sum_congr rfl
  intro j hj
  rw [coeff_X_pow_mul']
  by_cases h : 3*j ≤ n
  · rw [if_pos h, invCoeff, mul_sum]
    let m := n - 3*j
    change (∑ v ∈ range (m/2+1), _) = _
    have shrink : (∑ v ∈ range (m/2+1),
        if 3*j+2*v ≤ n then Krawtchouk.balancedTerm n j v else 0) =
        ∑ v ∈ range (n+1), if 3*j+2*v ≤ n then Krawtchouk.balancedTerm n j v else 0 := by
      apply sum_subset (range_mono (by dsimp [m]; omega))
      intro v hv hv'
      simp only [mem_range] at hv hv'
      exact if_neg (by dsimp [m] at hv'; omega)
    rw [← shrink]
    apply sum_congr rfl
    intro v hv
    have hv' : v < m/2+1 := mem_range.mp hv
    have bound : 3*j+2*v ≤ n := by dsimp [m] at hv'; omega
    rw [if_pos bound]
    dsimp only [Krawtchouk.balancedTerm]
    have he : n-(3*j+2*v)+v = m-v := by dsimp [m]; omega
    rw [he, Nat.add_comm (m-v) (2*j)]
    change (((2*j).choose j : ℕ) : ℤ) * _ = _
    ring
  · rw [if_neg h, mul_zero]
    symm
    apply sum_eq_zero
    intro v hv
    exact if_neg (by omega)

end
end Krawtchouk.CentralBinomial

theorem OMA.solution : type_of% @OMA.S_oeis_a099038.main := by
  have gf : PowerSeries.mk OMA.S_oeis_a099038.a = Krawtchouk.CentralBinomial.closedForm := by
    ext n
    rw [PowerSeries.coeff_mk, Krawtchouk.CentralBinomial.close_balance
      Krawtchouk.CentralBinomial.coeff_invDenom_pow]
    exact Krawtchouk.finite_balance n
  apply Krawtchouk.recurrence_of_generating_function OMA.S_oeis_a099038.a
  rw [gf]
  simpa [Krawtchouk.discriminant, Krawtchouk.CentralBinomial.denom] using
    Krawtchouk.CentralBinomial.closedForm_equation
