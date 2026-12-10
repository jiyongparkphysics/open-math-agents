import OMAReductions.R_oeis_a362728_R1

namespace A362728Taylor
export OMA.R_oeis_a362728_R1.Analytic (coeff_mul_bound coeff_pow_bound scalar_tail_bound subst_bound tail_series_bound euler_coeff expand_euler euler_pow euler_unique factor_powers integrated_defect estimate_delta)
end A362728Taylor

/- renewed.QuadraticError -/
section

open PowerSeries

namespace A362728Taylor

/-- The error after the quadratic truncation has cubic precision. -/
lemma quadratic_remainder {p n r : ℕ} [pp : Fact p.Prime] (hp7 : 7≤p) (hn : 0<n) (hr : 0<r)
    (E V F : PowerSeries ℚ)
    (hE : X*derivative ℚ E=E*V) (e0 : constantCoeff E=1)
    (hF : X*derivative ℚ F=V-expand p pp.out.ne_zero V) (f0 : constantCoeff F=0)
    (eint : ∀ k, padicNorm p (coeff k E) ≤ 1) (fint : ∀ k, padicNorm p (coeff k F) ≤ 1)
    :
    let N := n*p^r
    let m := n*p^(r-1)
    let U := expand p pp.out.ne_zero (E^m)
    padicNorm p ((coeff N (E^N) - coeff m (E^m)) -
      coeff N (U*(C (N:ℚ)*F+C ((N:ℚ)^2/2)*F^2))) ≤ (p:ℚ)^(-(3*r:ℕ):ℤ) := by
  let N := n*p^r
  let m := n*p^(r-1)
  let U := expand p pp.out.ne_zero (E^m)
  let T : PowerSeries ℚ := 1 + C (N:ℚ)*X + C ((N:ℚ)^2/2)*X^2
  let D := (rescale (N:ℚ) (exp ℚ)-T).subst F
  have hnpm : N=p*m := by
    obtain ⟨s,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hr.ne'
    dsimp [N,m]; rw [pow_succ]; ring
  have hsubst : HasSubst F := HasSubst.of_constantCoeff_zero f0
  have hT : T.subst F=1+C (N:ℚ)*F+C ((N:ℚ)^2/2)*F^2 := by
    dsimp only [T]
    rw [subst_add hsubst, subst_add hsubst, subst_mul hsubst, subst_mul hsubst, subst_pow hsubst,
      subst_X hsubst]
    simp [← coe_substAlgHom hsubst]
    exact Or.inl rfl
  have hsplit : E^N - U =
      U*(C (N:ℚ)*F+C ((N:ℚ)^2/2)*F^2) + U*D := by
    have h := factor_powers pp.out.ne_zero E V F hE e0 hF f0 m
    rw [← hnpm] at h
    change E^N = U*_ at h
    rw [h]
    dsimp only [D]
    rw [subst_sub hsubst, hT]
    ring
  have hconst : coeff N U = coeff m (E^m) := by
    dsimp only [U]; rw [hnpm, coeff_expand_mul]
  change padicNorm p ((coeff N (E^N) - coeff m (E^m)) -
    coeff N (U*(C (N:ℚ)*F+C ((N:ℚ)^2/2)*F^2))) ≤ _
  rw [← hconst, ← map_sub, hsplit, map_add, add_sub_cancel_left]
  have hp0 : (0:ℚ) ≤ (p:ℚ)^(-(3*r:ℕ):ℤ) := by positivity
  apply coeff_mul_bound hp0 _ _ N
  · intro k
    dsimp only [U]; rw [coeff_expand]
    split_ifs
    · exact coeff_pow_bound eint _ _
    · simp
  · exact subst_bound hsubst hp0 (tail_series_bound hp7 hn hr) fint

end A362728Taylor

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

/- base.Kazandzidis -/
section

/-! The generalized Kazandzidis congruence below is from Daniel Whorlow (@draonbioetl), merged A362730 proof, commit 5bb2ccd096. -/
open scoped BigOperators ArithmeticFunction.Moebius
open Finset PowerSeries ArithmeticFunction
namespace A362728Kaz
namespace KazandzidisHelpers
end KazandzidisHelpers
open KazandzidisHelpers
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

private lemma KazandzidisHelpers.prod_one_add_sub_one {ι : Type*} {p k : ℕ} (hp : p.Prime)
    (s : Finset ι) (f : ι → ℚ) (hf : ∀ i ∈ s, PDiv p k (f i)) :
    PDiv p k ((∏ i ∈ s, (1 + f i)) - 1) := by
  have h1 : ∀ i ∈ s, PDiv p 0 (1 + f i) := fun i hi =>
    (PDiv.intCast p 1).add hp ((hf i hi).mono (Nat.zero_le k))
  have h2 : ∀ i ∈ s, PDiv p 0 (1 : ℚ) := fun _ _ => PDiv.intCast p 1
  have h3 : ∀ i ∈ s, PDiv p k ((1 + f i) - 1) := fun i hi => by simpa using hf i hi
  simpa using PDiv.prod_sub_prod hp s (fun i => 1 + f i) (fun _ => 1) h1 h2 h3

private lemma KazandzidisHelpers.prod_one_add_sub_linear {ι : Type*} {p k : ℕ} (hp : p.Prime)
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

private lemma KazandzidisHelpers.prod_one_add_sub_quad {ι : Type*} {p k : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p)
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

private lemma KazandzidisHelpers.coprime_of_not_dvd {p n : ℕ} (hp : p.Prime) (h : ¬ p ∣ n) : Nat.Coprime n p :=
  (hp.coprime_iff_not_dvd.mpr h).symm

private lemma KazandzidisHelpers.coprime_two_of_ge_five {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) : Nat.Coprime 2 p :=
  coprime_of_not_dvd hp (fun hd => by have := Nat.le_of_dvd (by norm_num) hd; omega)

private lemma KazandzidisHelpers.coprime_three_of_ge_five {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) : Nat.Coprime 3 p :=
  coprime_of_not_dvd hp (fun hd => by have := Nat.le_of_dvd (by norm_num) hd; omega)

-- ============================================================
-- Step 2: Coprime index sets, bijections, and power-sum congruences
-- ============================================================

private def KazandzidisHelpers.USet (p m e : ℕ) : Finset ℕ :=
  (Finset.range (m * p ^ e)).filter (fun t => ¬ p ∣ t)

private lemma KazandzidisHelpers.mem_USet {p m e t : ℕ} : t ∈ USet p m e ↔ t < m * p ^ e ∧ ¬ p ∣ t := by
  simp [USet]

private lemma KazandzidisHelpers.pos_of_mem_USet {p m e t : ℕ} (ht : t ∈ USet p m e) : 1 ≤ t := by
  have h := (mem_USet.mp ht).2
  by_contra h0
  have ht0 : t = 0 := by omega
  subst ht0
  exact h (dvd_zero p)

private lemma KazandzidisHelpers.USet_one_eq_Ico {p : ℕ} (_hp : p.Prime) :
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

private lemma KazandzidisHelpers.sum_USet_split_blocks {R : Type*} [AddCommMonoid R] (p m e : ℕ) (he : 1 ≤ e)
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

private lemma KazandzidisHelpers.sum_USet_inv_pow_odd {p m e d : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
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

private lemma KazandzidisHelpers.sum_USet_inv_pow_zmod {p e d : ℕ} (hp : p.Prime) (he : 1 ≤ e) [NeZero (p ^ e)]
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

private lemma KazandzidisHelpers.sum_USet_inv_sq {p e : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (he : 1 ≤ e) :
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

private def KazandzidisHelpers.E1 (p u : ℕ) : ℚ := ∑ t ∈ USet p u 1, (t : ℚ)⁻¹

private def KazandzidisHelpers.S2 (p e : ℕ) : ℚ := ∑ s ∈ USet p 1 e, ((s : ℚ)⁻¹) ^ 2

private lemma KazandzidisHelpers.sum_USet_inv_sq_blocks {p m e : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (he : 1 ≤ e) :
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

private lemma KazandzidisHelpers.E1_cong_general {p m v : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) :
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

private lemma KazandzidisHelpers.E1_pdiv_bound {p m v : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) :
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

private lemma KazandzidisHelpers.choose_add_eq_prod (n u : ℕ) :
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

private lemma KazandzidisHelpers.Icc_split_dvd_prod {R : Type*} [CommMonoid R] (p u : ℕ) (hp : p.Prime)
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

private lemma KazandzidisHelpers.filter_Icc_p_mul_eq_USet (p b : ℕ) (_hp : p.Prime) :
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

private lemma KazandzidisHelpers.choose_p_mul_eq_choose_mul_prod (p a b : ℕ) (hp : p.Prime) (hba : b ≤ a) :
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

private lemma KazandzidisHelpers.card_USet_one_even (p b : ℕ) (hp : p.Prime) (hp5 : 5 ≤ p) :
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

private lemma KazandzidisHelpers.prod_USet_pos_eq_neg (p a b : ℕ) (hp : p.Prime) (hp5 : 5 ≤ p) (hba : b ≤ a) :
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

private lemma KazandzidisHelpers.prod_one_add_c_div_pdiv {p b x y : ℕ} {c : ℤ}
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

/- base.CubicDivisible -/
section

open A362728Quad A362728Kaz

namespace A362728Cubic
namespace CubicDivisibleHelpers
end CubicDivisibleHelpers
open CubicDivisibleHelpers

private lemma CubicDivisibleHelpers.shifted_nat {N j : ℕ} (hj : 0 < j) :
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

private lemma CubicDivisibleHelpers.qweight {N j : ℕ} (hj : 0 < j) :
    (weight N j : ℚ) = (N.choose j : ℚ)^2 *
      ((j : ℚ) / (N+j:ℕ)) * ((N+j).choose j : ℚ) := by
  have hc := Nat.add_one_mul_choose_eq (N+j-1) (j-1)
  rw [Nat.sub_add_cancel (by omega), Nat.sub_add_cancel (by omega)] at hc
  have hq := congrArg (fun k : ℕ => (k : ℚ)) hc
  rw [weight, if_neg hj.ne', shifted_nat hj, Int.cast_mul, Int.cast_pow]
  push_cast at hq ⊢
  field_simp
  linear_combination (norm := ring) (N.choose j : ℚ)^2 * hq

private lemma CubicDivisibleHelpers.ratio_depth {p d : ℕ} (hp : p.Prime) {A B : ℚ}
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
namespace UnitBlockBinomialHelpers
end UnitBlockBinomialHelpers
open UnitBlockBinomialHelpers

def hWeight (N u : ℕ) : ℤ := ((N-1).choose u : ℤ)^2 * ((N+u).choose u : ℤ)

private noncomputable def UnitBlockBinomialHelpers.prefixSum (f : PowerSeries ℤ) (u : ℕ) : ℤ := ∑ k ∈ range (u+1), coeff k f

private theorem UnitBlockBinomialHelpers.prefix_geom (f : PowerSeries ℤ) (u : ℕ) :
    prefixSum f u = coeff u (f * PowerSeries.mk 1) := by
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp [prefixSum]

private theorem UnitBlockBinomialHelpers.prefix_expand {p : ℕ} (hp : p.Prime) (f : PowerSeries ℤ) (b i : ℕ) (hi : i < p) :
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

private theorem UnitBlockBinomialHelpers.prefix_step {p : ℕ} (hp : p.Prime) (f : PowerSeries ℤ)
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

private theorem UnitBlockBinomialHelpers.coeff_one_sub_pow (n j : ℕ) :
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

private theorem UnitBlockBinomialHelpers.prefix_weight {N : ℕ} (hN : 0 < N) (u : ℕ) :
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
namespace UnitBlockAveragingHelpers
end UnitBlockAveragingHelpers
open UnitBlockAveragingHelpers

/-- Sum on the block starting at b*p^s, of length p^s. -/
def block (p : ℕ) (f : ℕ → ℤ) (s b : ℕ) : ℤ :=
  ∑ i ∈ range (p^s), f (p^s*b+i)

private theorem UnitBlockAveragingHelpers.split_range {R : Type*} [AddCommMonoid R] (f : ℕ → R) (d m : ℕ) :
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
namespace UnitInverseSquaresHelpers
end UnitInverseSquaresHelpers
open UnitInverseSquaresHelpers

/-- A positive exponent that represents inverse squares on all units modulo p^r
and vanishes there on multiples of p. -/
def powerIndex (p r : ℕ) : ℕ := (p^(r+1)).totient * (r+2) - 2

private theorem UnitInverseSquaresHelpers.index_size {p : ℕ} (hp : p.Prime) (r : ℕ) :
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

private theorem UnitInverseSquaresHelpers.range_cast {M : ℕ} [NeZero M] (f : ZMod M → ZMod M) :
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
namespace RawCubicHelpers
end RawCubicHelpers
open RawCubicHelpers

private lemma RawCubicHelpers.unit_slice {p m : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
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

/- cartier.GaussMobius -/
section

/-!
The Möbius and truncated Euler-product arguments adapt Daniel Whorlow's
proof of A362731 to an arbitrary natural-valued source with first-order
Gauss congruences. Source:
https://github.com/lefttosolve2/open-math-agents/blob/4b9ce9668e61442f7acda55ca6fe1bb776e5ba52/proofs/oeis-a362731.lean
-/

namespace A362728Integral
namespace GaussMobiusHelpers
end GaussMobiusHelpers
open GaussMobiusHelpers
open scoped BigOperators ArithmeticFunction.Moebius
open Finset PowerSeries ArithmeticFunction

def OrdinaryGauss (u : ℕ → ℕ) : Prop := ∀ {p : ℕ}, p.Prime → ∀ {m : ℕ}, 0 < m →
    ∀ s : ℕ, 1 ≤ s → ((p : ℤ)^s) ∣ (u (m*p^s) : ℤ) - (u (m*p^(s-1)) : ℤ)

section Mobius
variable (u : ℕ → ℕ) (hg : OrdinaryGauss u)

private def GaussMobiusHelpers.S_mob (k : ℕ) : ℤ :=
  ∑ x ∈ k.divisorsAntidiagonal, (μ x.1 : ℤ) * (u x.2 : ℤ)

include hg

private lemma GaussMobiusHelpers.S_mob_dvd_prime_pow {p k : ℕ} (hp : p.Prime) (hk : 1 ≤ k) :
    ((p : ℤ) ^ (padicValNat p k)) ∣ S_mob u k := by
  have : Fact p.Prime := ⟨hp⟩
  set s := padicValNat p k
  by_cases hs : s = 0
  · rw [hs, pow_zero]; exact one_dvd _
  have hs1 : 1 ≤ s := by omega
  set m0 := k / p ^ s
  have hk_eq : k = m0 * p ^ s := (Nat.div_mul_cancel pow_padicValNat_dvd).symm
  have hm0_pos : 1 ≤ m0 := Nat.div_pos (Nat.le_of_dvd (by omega) pow_padicValNat_dvd) (pow_pos hp.pos s)
  have hm0_ndvd : ¬ p ∣ m0 := by
    intro hd
    have hd1 : p ^ (s + 1) ∣ k := by
      rw [hk_eq, pow_succ, mul_comm (p ^ s) p]
      exact Nat.mul_dvd_mul_right hd (p ^ s)
    have := (padicValNat_dvd_iff_le (by omega : k ≠ 0)).mp hd1
    omega
  -- Split divisorsAntidiagonal of k = m0 * p^s: μ(x.1) = 0 unless p^2 ∤ x.1!
  have hsum_eq : S_mob u k = ∑ y ∈ m0.divisorsAntidiagonal,
      (μ y.1 : ℤ) * ((u (y.2 * p ^ s) : ℤ) -
        (u (y.2 * p ^ (s - 1)) : ℤ)) := by
    simp only [S_mob]
    have hcop_m0 : ∀ a ∈ m0.divisors, Nat.Coprime a p := fun a ha => by
      rw [Nat.coprime_comm, hp.coprime_iff_not_dvd]
      intro hd; exact hm0_ndvd (dvd_trans hd (Nat.dvd_of_mem_divisors ha))
    have hfilter : (∑ x ∈ k.divisorsAntidiagonal, (μ x.1 : ℤ) * (u x.2 : ℤ)) =
        ∑ x ∈ k.divisorsAntidiagonal.filter (fun x => ¬ p ^ 2 ∣ x.1),
          (μ x.1 : ℤ) * (u x.2 : ℤ) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun x _ => ?_
      split_ifs with h
      · have hnsq : ¬ Squarefree x.1 := fun hsq =>
          hp.ne_one (isUnit_iff_eq_one.mp (hsq p (by simpa [sq] using h)))
        rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hnsq, zero_mul]
      · rfl
    rw [hfilter]
    have hpart : k.divisorsAntidiagonal.filter (fun x => ¬ p ^ 2 ∣ x.1) =
        (m0.divisorsAntidiagonal.image (fun y => (y.1, y.2 * p ^ s))) ∪
        (m0.divisorsAntidiagonal.image (fun y => (y.1 * p, y.2 * p ^ (s - 1)))) := by
      ext ⟨a, b⟩
      simp only [Finset.mem_filter, Nat.mem_divisorsAntidiagonal, Finset.mem_union, Finset.mem_image,
        Prod.exists]
      constructor
      · rintro ⟨⟨hab, _⟩, hnp2⟩
        by_cases hpa : p ∣ a
        · rcases hpa with ⟨a0, rfl⟩
          have ha0_ndvd : ¬ p ∣ a0 := fun hd => hnp2 (by rw [sq]; exact Nat.mul_dvd_mul_left p hd)
          have hps_b : p ^ (s - 1) ∣ b := by
            have h1 : p ^ s ∣ p * a0 * b := by rw [hab, hk_eq]; exact dvd_mul_left _ _
            rw [show p ^ s = p * p ^ (s - 1) by rw [← pow_succ', Nat.sub_add_cancel hs1], mul_assoc] at h1
            have h2 := (Nat.mul_dvd_mul_iff_left hp.pos).mp h1
            exact ((hp.coprime_iff_not_dvd.mpr ha0_ndvd).pow_left (s - 1)).dvd_of_dvd_mul_left h2
          rcases hps_b with ⟨b0, rfl⟩
          right
          refine ⟨a0, b0, ⟨?_, by omega⟩, by simp [mul_comm]⟩
          apply Nat.eq_of_mul_eq_mul_right (pow_pos hp.pos s)
          calc a0 * b0 * p ^ s = a0 * b0 * (p * p ^ (s - 1)) := by rw [← pow_succ', Nat.sub_add_cancel hs1]
            _ = p * a0 * (p ^ (s - 1) * b0) := by ring
            _ = k := hab
            _ = m0 * p ^ s := hk_eq
        · have hps_b : p ^ s ∣ b := by
            have h1 : p ^ s ∣ a * b := by rw [hab, hk_eq]; exact dvd_mul_left _ _
            exact ((hp.coprime_iff_not_dvd.mpr hpa).pow_left s).dvd_of_dvd_mul_left h1
          rcases hps_b with ⟨b0, rfl⟩
          left
          refine ⟨a, b0, ⟨?_, by omega⟩, by simp [mul_comm]⟩
          apply Nat.eq_of_mul_eq_mul_right (pow_pos hp.pos s)
          calc a * b0 * p ^ s = a * (p ^ s * b0) := by ring
            _ = k := hab
            _ = m0 * p ^ s := hk_eq
      · rintro (⟨a0, b0, ⟨hab0, _⟩, heq⟩ | ⟨a0, b0, ⟨hab0, _⟩, heq⟩)
        · injection heq with ha hb; subst ha hb
          refine ⟨⟨?_, by omega⟩, ?_⟩
          · rw [hk_eq, ← hab0]; ring
          · intro hd
            have hpa : p ∣ a0 := dvd_trans (dvd_pow_self p (by decide : 2 ≠ 0)) hd
            exact hm0_ndvd (dvd_trans hpa ⟨b0, hab0.symm⟩)
        · injection heq with ha hb; subst ha hb
          refine ⟨⟨?_, by omega⟩, ?_⟩
          · calc a0 * p * (b0 * p ^ (s - 1)) = (a0 * b0) * (p * p ^ (s - 1)) := by ring
              _ = m0 * p ^ s := by rw [hab0, ← pow_succ', Nat.sub_add_cancel hs1]
              _ = k := hk_eq.symm
          · intro hd
            rw [sq] at hd
            have hpa : p ∣ a0 := (Nat.mul_dvd_mul_iff_right hp.pos).mp hd
            exact hm0_ndvd (dvd_trans hpa ⟨b0, hab0.symm⟩)
    have hdisj : Disjoint (m0.divisorsAntidiagonal.image (fun y => (y.1, y.2 * p ^ s)))
        (m0.divisorsAntidiagonal.image (fun y => (y.1 * p, y.2 * p ^ (s - 1)))) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      simp only [Finset.mem_image, Nat.mem_divisorsAntidiagonal, Prod.exists] at hx1 hx2
      rcases hx1 with ⟨a1, b1, ⟨hab1, _⟩, rfl⟩
      rcases hx2 with ⟨a2, b2, ⟨_, _⟩, heq⟩
      have ha : a2 * p = a1 := congrArg Prod.fst heq
      exact hm0_ndvd (dvd_trans ⟨a2, by linarith⟩ ⟨b1, hab1.symm⟩)
    rw [hpart, Finset.sum_union hdisj]
    have hinj1 : Set.InjOn (fun y : ℕ × ℕ => (y.1, y.2 * p ^ s)) m0.divisorsAntidiagonal := by
      intro x _ y _ hxy
      rcases Prod.mk.inj hxy with ⟨h1, h2⟩
      exact Prod.ext h1 (Nat.eq_of_mul_eq_mul_right (pow_pos hp.pos s) h2)
    have hinj2 : Set.InjOn (fun y : ℕ × ℕ => (y.1 * p, y.2 * p ^ (s - 1))) m0.divisorsAntidiagonal := by
      intro x _ y _ hxy
      rcases Prod.mk.inj hxy with ⟨h1, h2⟩
      exact Prod.ext (Nat.eq_of_mul_eq_mul_right hp.pos h1) (Nat.eq_of_mul_eq_mul_right (pow_pos hp.pos _) h2)
    rw [Finset.sum_image hinj1, Finset.sum_image hinj2, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun y hy => ?_
    rw [Nat.mem_divisorsAntidiagonal] at hy
    have hcop_y : Nat.Coprime y.1 p := by
      rw [Nat.coprime_comm, hp.coprime_iff_not_dvd]
      intro hd; exact hm0_ndvd (dvd_trans hd ⟨y.2, hy.1.symm⟩)
    have hmu : (μ (y.1 * p) : ℤ) = -(μ y.1 : ℤ) := by
      rw [ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcop_y,
        ArithmeticFunction.moebius_apply_prime hp]
      ring
    rw [hmu]; ring
  rw [hsum_eq]
  exact Finset.dvd_sum fun y hy => dvd_mul_of_dvd_right
    (hg hp (Nat.pos_of_mem_divisors (Nat.snd_mem_divisors_of_mem_antidiagonal hy)) s hs1) _

private lemma GaussMobiusHelpers.S_mob_dvd_self (k : ℕ) (hk : 1 ≤ k) : (k : ℤ) ∣ S_mob u k := by
  by_cases h0 : S_mob u k = 0
  · rw [h0]; exact dvd_zero _
  have habs : k ∣ (S_mob u k).natAbs := by
    rw [← Nat.factorization_le_iff_dvd (by omega) (Int.natAbs_ne_zero.mpr h0)]
    intro p
    by_cases hp : p.Prime
    · have : Fact p.Prime := ⟨hp⟩
      rw [Nat.factorization_def _ hp, Nat.factorization_def _ hp]
      have hd1 := S_mob_dvd_prime_pow u hg hp hk
      have hd_nat : p ^ padicValNat p k ∣ (S_mob u k).natAbs := by
        rwa [← Int.natCast_dvd, Int.natCast_pow]
      exact (padicValNat_dvd_iff_le (Int.natAbs_ne_zero.mpr h0)).mp hd_nat
    · simp [Nat.factorization_eq_zero_of_not_prime _ hp]
  exact Int.natCast_dvd.mpr habs

private def GaussMobiusHelpers.b (k : ℕ) : ℤ := S_mob u k / (k : ℤ)

private lemma GaussMobiusHelpers.mul_b_eq_S_mob (k : ℕ) (hk : 1 ≤ k) : (k : ℤ) * b u k = S_mob u k :=
  Int.mul_ediv_cancel' (S_mob_dvd_self u hg k hk)

private lemma GaussMobiusHelpers.sum_divisors_mul_b (m : ℕ) (hm : 1 ≤ m) :
    ∑ d ∈ m.divisors, (d : ℤ) * b u d = (u m : ℤ) := by
  have h1 : ∀ n > 0, ∑ d ∈ n.divisors, S_mob u d = (u n : ℤ) :=
    (ArithmeticFunction.sum_eq_iff_sum_mul_moebius_eq (R := ℤ)).mpr (fun n _ => rfl)
  rw [← h1 m (by omega)]
  refine Finset.sum_congr rfl fun d hd => ?_
  exact mul_b_eq_S_mob u hg d (Nat.pos_of_mem_divisors hd)

theorem euler_exponents_of_gauss : ∃ B : ℕ → ℤ, ∀ m : ℕ, 1 ≤ m →
    ∑ d ∈ m.divisors, (d : ℤ)*B d = (u m : ℤ) :=
  ⟨b u, fun m hm => sum_divisors_mul_b u hg m hm⟩
end Mobius
end A362728Integral

end

/- cartier.GaussIntegral -/
section

/-!
The Möbius and truncated Euler-product arguments adapt Daniel Whorlow's
proof of A362731 to an arbitrary natural-valued source with first-order
Gauss congruences. Source:
https://github.com/lefttosolve2/open-math-agents/blob/4b9ce9668e61442f7acda55ca6fe1bb776e5ba52/proofs/oeis-a362731.lean
-/

namespace A362728Integral
namespace GaussIntegralHelpers
end GaussIntegralHelpers
open GaussIntegralHelpers
open scoped BigOperators ArithmeticFunction.Moebius
open Finset PowerSeries ArithmeticFunction

private lemma GaussIntegralHelpers.factorial_mul_ring_choose (r : ℤ) (n : ℕ) :
    (n.factorial : ℤ) * Ring.choose r n = ∏ i ∈ Finset.range n, (r - (i : ℤ)) := by
  have h1 := Ring.descPochhammer_eq_factorial_smul_choose r n
  rw [nsmul_eq_mul] at h1
  rw [← h1]
  clear h1
  induction n with
  | zero => simp
  | succ n ih =>
    rw [descPochhammer_succ_right, Finset.prod_range_succ, ← ih]
    simp only [Polynomial.smeval_mul, Polynomial.smeval_sub, Polynomial.smeval_X,
      Polynomial.smeval_natCast, pow_one, pow_zero, nsmul_eq_mul, mul_one]

private lemma GaussIntegralHelpers.ring_choose_add_sub_one_eq_prod (X : ℤ) (l : ℕ) :
    (l.factorial : ℤ) * Ring.choose (X + (l : ℤ) - 1) l = ∏ t ∈ Finset.range l, (X + (t : ℤ)) := by
  rw [factorial_mul_ring_choose]
  refine Finset.prod_bij (fun i _ => l - 1 - i) ?_ ?_ ?_ ?_
  · intro i hi; rw [Finset.mem_range] at hi ⊢; omega
  · intro a ha b hb hab; rw [Finset.mem_range] at ha hb; omega
  · intro t ht; rw [Finset.mem_range] at ht; exact ⟨l - 1 - t, Finset.mem_range.mpr (by omega), by omega⟩
  · intro i hi; rw [Finset.mem_range] at hi
    have hcast : ((l - 1 - i : ℕ) : ℤ) = (l : ℤ) - 1 - (i : ℤ) := by
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_one]
    rw [hcast]; ring

private noncomputable def GaussIntegralHelpers.negBinomSeries (c : ℤ) (k : ℕ) : PowerSeries ℚ :=
  PowerSeries.mk fun m => if k ∣ m then ((Ring.choose (c + ((m / k : ℕ) : ℤ) - 1) (m / k) : ℤ) : ℚ) else 0

private lemma GaussIntegralHelpers.negBinomSeries_constantCoeff (c : ℤ) (k : ℕ) :
    PowerSeries.constantCoeff (negBinomSeries c k) = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff, negBinomSeries, PowerSeries.coeff_mk]
  simp

private lemma GaussIntegralHelpers.hockey_stick_ring_choose (c : ℤ) (m : ℕ) (hm : 1 ≤ m) :
    ∑ t ∈ Finset.range m, Ring.choose (c + (t : ℤ) - 1) t = Ring.choose (c + (m : ℤ) - 1) (m - 1) := by
  induction m with
  | zero => omega
  | succ m ih =>
    by_cases hm0 : m = 0
    · subst hm0; simp
    · rw [Finset.sum_range_succ, ih (by omega)]
      have h1 := Ring.choose_succ_succ (c + (m : ℤ) - 1) (m - 1)
      rw [show m - 1 + 1 = m by omega] at h1
      have h2 : c + (m : ℤ) - 1 + 1 = c + ((m + 1 : ℕ) : ℤ) - 1 := by push_cast; ring
      rw [h2] at h1
      rw [show m + 1 - 1 = m by omega]
      linarith

private lemma GaussIntegralHelpers.negBinomSeries_logDeriv (c : ℤ) (k : ℕ) (hk : 1 ≤ k) :
    PowerSeries.X * PowerSeries.derivative ℚ (negBinomSeries c k) =
      negBinomSeries c k * PowerSeries.mk (fun m => if m > 0 ∧ k ∣ m then (((k : ℤ) * c : ℤ) : ℚ) else 0) := by
  ext n
  by_cases hn0 : n = 0
  · subst hn0
    rw [PowerSeries.coeff_zero_X_mul, PowerSeries.coeff_zero_eq_constantCoeff, map_mul,
      ← PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.coeff_mk]
    simp
  have hcast_n : ((n - 1 : ℕ) : ℚ) + 1 = (n : ℚ) := by
    exact_mod_cast Nat.sub_add_cancel (by omega : 1 ≤ n)
  rw [show n = (n - 1) + 1 by omega, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_derivative,
    show n - 1 + 1 = n by omega, hcast_n, negBinomSeries, PowerSeries.coeff_mk, PowerSeries.coeff_mul]
  by_cases hkn : k ∣ n
  · rw [if_pos hkn]
    rcases hkn with ⟨m, rfl⟩
    have hm1 : 1 ≤ m := by
      by_contra h0; have : m = 0 := by omega
      rw [this, mul_zero] at hn0; exact hn0 rfl
    rw [Nat.mul_div_cancel_left m (by omega : 0 < k)]
    have hsum : (∑ p ∈ Finset.HasAntidiagonal.antidiagonal (k * m),
          (PowerSeries.coeff p.1) (PowerSeries.mk fun m_1 => if k ∣ m_1 then
              ((Ring.choose (c + ((m_1 / k : ℕ) : ℤ) - 1) (m_1 / k) : ℤ) : ℚ) else 0) *
          (PowerSeries.coeff p.2) (PowerSeries.mk fun m_1 => if m_1 > 0 ∧ k ∣ m_1 then (((k : ℤ) * c : ℤ) : ℚ) else 0)) =
        (((k : ℤ) * c : ℤ) : ℚ) * ∑ t ∈ Finset.range m, ((Ring.choose (c + (t : ℤ) - 1) t : ℤ) : ℚ) := by
      rw [Finset.mul_sum]
      have hfilter : (∑ p ∈ Finset.HasAntidiagonal.antidiagonal (k * m),
            (PowerSeries.coeff p.1) (PowerSeries.mk fun m_1 => if k ∣ m_1 then
                ((Ring.choose (c + ((m_1 / k : ℕ) : ℤ) - 1) (m_1 / k) : ℤ) : ℚ) else 0) *
            (PowerSeries.coeff p.2) (PowerSeries.mk fun m_1 => if m_1 > 0 ∧ k ∣ m_1 then (((k : ℤ) * c : ℤ) : ℚ) else 0)) =
          ∑ p ∈ (Finset.HasAntidiagonal.antidiagonal (k * m)).filter (fun p => p.2 > 0 ∧ k ∣ p.2),
            (PowerSeries.coeff p.1) (PowerSeries.mk fun m_1 => if k ∣ m_1 then
                ((Ring.choose (c + ((m_1 / k : ℕ) : ℤ) - 1) (m_1 / k) : ℤ) : ℚ) else 0) *
            (PowerSeries.coeff p.2) (PowerSeries.mk fun m_1 => if m_1 > 0 ∧ k ∣ m_1 then (((k : ℤ) * c : ℤ) : ℚ) else 0) := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun p _ => ?_
        simp only [PowerSeries.coeff_mk]
        split_ifs <;> simp
      rw [hfilter]
      refine Finset.sum_bij (fun p _ => p.1 / k) ?_ ?_ ?_ ?_
      · intro p hp
        rw [Finset.mem_filter, Finset.HasAntidiagonal.mem_antidiagonal] at hp
        rw [Finset.mem_range]
        rcases hp.2.2 with ⟨j, hj⟩
        have hp1 : p.1 = k * (m - j) := by
          have : k * j ≤ k * m := by omega
          rw [Nat.mul_sub_left_distrib]; omega
        rw [hp1, Nat.mul_div_cancel_left _ (by omega : 0 < k)]
        have hj1 : 1 ≤ j := by
          by_contra h0; have : j = 0 := by omega
          rw [this, mul_zero] at hj; omega
        omega
      · intro a ha b hb hab
        rw [Finset.mem_filter, Finset.HasAntidiagonal.mem_antidiagonal] at ha hb
        have hka : k ∣ a.1 := (Nat.dvd_add_left ha.2.2).mp (ha.1.symm ▸ dvd_mul_right k m)
        have hkb : k ∣ b.1 := (Nat.dvd_add_left hb.2.2).mp (hb.1.symm ▸ dvd_mul_right k m)
        have h1 : a.1 = b.1 := by
          rw [← Nat.mul_div_cancel' hka, ← Nat.mul_div_cancel' hkb, hab]
        exact Prod.ext h1 (by omega)
      · intro t ht
        rw [Finset.mem_range] at ht
        refine ⟨(k * t, k * (m - t)), ?_, Nat.mul_div_cancel_left t (by omega : 0 < k)⟩
        rw [Finset.mem_filter, Finset.HasAntidiagonal.mem_antidiagonal]
        exact ⟨by rw [← mul_add, Nat.add_sub_of_le (by omega)],
          ⟨Nat.mul_pos (by omega) (by omega), dvd_mul_right k (m - t)⟩⟩
      · intro p hp
        rw [Finset.mem_filter, Finset.HasAntidiagonal.mem_antidiagonal] at hp
        have hkp1 : k ∣ p.1 := (Nat.dvd_add_left hp.2.2).mp (hp.1.symm ▸ dvd_mul_right k m)
        simp only [PowerSeries.coeff_mk, if_pos hkp1, if_pos hp.2, mul_comm]
    rw [hsum, ← Int.cast_sum, hockey_stick_ring_choose c m hm1]
    have hmul_z : (m : ℤ) * Ring.choose (c + (m : ℤ) - 1) m =
        c * Ring.choose (c + (m : ℤ) - 1) (m - 1) := by
      have hf0 : ((m - 1).factorial : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      apply mul_left_cancel₀ hf0
      have ha := ring_choose_add_sub_one_eq_prod c m
      have hb := ring_choose_add_sub_one_eq_prod (c + 1) (m - 1)
      rw [show (c + 1) + ((m - 1 : ℕ) : ℤ) - 1 = c + (m : ℤ) - 1 by
        rw [Nat.cast_sub hm1, Nat.cast_one]; ring] at hb
      have hfac : (m.factorial : ℤ) = ((m - 1).factorial : ℤ) * (m : ℤ) := by
        have : m.factorial = m * (m - 1).factorial := by
          conv_lhs => rw [← Nat.sub_add_cancel hm1, Nat.factorial_succ]
          rw [Nat.sub_add_cancel hm1]
        exact_mod_cast this.trans (mul_comm _ _)
      have hprod : (∏ t ∈ Finset.range m, (c + (t : ℤ))) =
          c * ∏ t ∈ Finset.range (m - 1), ((c + 1) + (t : ℤ)) := by
        conv_lhs => rw [← Nat.sub_add_cancel hm1, Finset.prod_range_succ']
        simp only [Nat.cast_zero, add_zero, mul_comm c]
        congr 1
        refine Finset.prod_congr rfl fun t _ => by push_cast; ring
      calc ((m - 1).factorial : ℤ) * ((m : ℤ) * Ring.choose (c + (m : ℤ) - 1) m)
          = (m.factorial : ℤ) * Ring.choose (c + (m : ℤ) - 1) m := by rw [hfac, mul_assoc]
        _ = ∏ t ∈ Finset.range m, (c + (t : ℤ)) := ha
        _ = c * ∏ t ∈ Finset.range (m - 1), ((c + 1) + (t : ℤ)) := hprod
        _ = c * (((m - 1).factorial : ℤ) * Ring.choose (c + (m : ℤ) - 1) (m - 1)) := by rw [← hb]
        _ = ((m - 1).factorial : ℤ) * (c * Ring.choose (c + (m : ℤ) - 1) (m - 1)) := by ring
    have hmul_q : (m : ℚ) * ((Ring.choose (c + (m : ℤ) - 1) m : ℤ) : ℚ) =
        (c : ℚ) * ((Ring.choose (c + (m : ℤ) - 1) (m - 1) : ℤ) : ℚ) := by exact_mod_cast hmul_z
    rw [Nat.cast_mul, Int.cast_mul, Int.cast_natCast]
    linear_combination (k : ℚ) * hmul_q
  · rw [if_neg hkn, zero_mul]
    symm
    refine Finset.sum_eq_zero fun p hp => ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
    simp only [PowerSeries.coeff_mk]
    split_ifs with h1 h2
    · exact absurd (hp.symm ▸ dvd_add h1 h2.2) hkn
    · simp
    · simp
    · simp

private lemma GaussIntegralHelpers.logDeriv_unique_up_to {E₁ E₂ G₁ G₂ : PowerSeries ℚ} (N : ℕ)
    (hc1 : PowerSeries.constantCoeff E₁ = 1) (hc2 : PowerSeries.constantCoeff E₂ = 1)
    (hD1 : PowerSeries.X * PowerSeries.derivative ℚ E₁ = E₁ * G₁)
    (hD2 : PowerSeries.X * PowerSeries.derivative ℚ E₂ = E₂ * G₂)
    (hG0 : PowerSeries.constantCoeff G₁ = 0)
    (hGeq : ∀ m ≤ N, PowerSeries.coeff m G₁ = PowerSeries.coeff m G₂) :
    ∀ m ≤ N, PowerSeries.coeff m E₁ = PowerSeries.coeff m E₂ := by
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
    intro hm
    by_cases hm0 : m = 0
    · subst hm0
      rw [PowerSeries.coeff_zero_eq_constantCoeff, hc1, hc2]
    · have h1 := congrArg (PowerSeries.coeff m) hD1
      have h2 := congrArg (PowerSeries.coeff m) hD2
      have hm_cast : ((m - 1 : ℕ) : ℚ) + 1 = (m : ℚ) := by
        exact_mod_cast Nat.sub_add_cancel (by omega : 1 ≤ m)
      rw [show m = (m - 1) + 1 by omega, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_derivative,
        show m - 1 + 1 = m by omega, hm_cast, PowerSeries.coeff_mul] at h1 h2
      have hm_ne : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hm0
      apply mul_right_cancel₀ hm_ne
      rw [h1, h2]
      refine Finset.sum_congr rfl fun q hq => ?_
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hq
      by_cases hq2 : q.2 = 0
      · have hG1z : PowerSeries.coeff 0 G₁ = 0 := by rw [PowerSeries.coeff_zero_eq_constantCoeff, hG0]
        have hG2z : PowerSeries.coeff 0 G₂ = 0 := by rw [← hGeq 0 (by omega), hG1z]
        rw [hq2, hG1z, hG2z, mul_zero, mul_zero]
      · rw [ih q.1 (by omega) (by omega), hGeq q.2 (by omega)]

private lemma GaussIntegralHelpers.derivative_finset_prod {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (f : ι → PowerSeries ℚ) (g : ι → PowerSeries ℚ)
    (h : ∀ i ∈ s, PowerSeries.X * PowerSeries.derivative ℚ (f i) = f i * g i) :
    PowerSeries.X * PowerSeries.derivative ℚ (∏ i ∈ s, f i) = (∏ i ∈ s, f i) * ∑ i ∈ s, g i := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, Derivation.leibniz]
    simp only [smul_eq_mul]
    have h1 := h a (Finset.mem_insert_self a s)
    have h2 := ih (fun i hi => h i (Finset.mem_insert_of_mem hi))
    have hrew : PowerSeries.X * (f a * PowerSeries.derivative ℚ (∏ i ∈ s, f i) +
          (∏ i ∈ s, f i) * PowerSeries.derivative ℚ (f a)) =
        (PowerSeries.X * PowerSeries.derivative ℚ (f a)) * (∏ i ∈ s, f i) +
        f a * (PowerSeries.X * PowerSeries.derivative ℚ (∏ i ∈ s, f i)) := by ring
    rw [hrew, h1, h2]; ring

theorem coeff_integral_of_exponents (u : ℕ → ℕ) (b : ℕ → ℤ)
    (hexp : ∀ m : ℕ, 1 ≤ m → ∑ d ∈ m.divisors, (d : ℤ)*b d = (u m : ℤ))
    {E : PowerSeries ℚ}
    (hc : PowerSeries.constantCoeff E = 1)
    (hD : PowerSeries.X * PowerSeries.derivative ℚ E =
      E * (PowerSeries.mk fun k => if k=0 then (0 : ℚ) else (u k : ℚ)))
    (N : ℕ) : ∃ z : ℤ, PowerSeries.coeff N E = (z : ℚ) := by
  set E_tr : PowerSeries ℚ := ∏ k ∈ Finset.Icc 1 N, negBinomSeries (b k) k
  have hE_tr_c : PowerSeries.constantCoeff E_tr = 1 := by
    simp only [E_tr, map_prod]
    exact Finset.prod_eq_one fun k _ => negBinomSeries_constantCoeff (b k) k
  have hE_tr_D : PowerSeries.X * PowerSeries.derivative ℚ E_tr =
      E_tr * ∑ k ∈ Finset.Icc 1 N,
        PowerSeries.mk (fun m => if m > 0 ∧ k ∣ m then (((k : ℤ) * b k : ℤ) : ℚ) else 0) :=
    derivative_finset_prod (Finset.Icc 1 N) _ _ fun k hk =>
      negBinomSeries_logDeriv (b k) k (Finset.mem_Icc.mp hk).1
  have hE_agree : ∀ m ≤ N, PowerSeries.coeff m E = PowerSeries.coeff m E_tr := by
    refine logDeriv_unique_up_to N hc hE_tr_c hD hE_tr_D ?_ ?_
    · rw [← PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.coeff_mk]; simp
    · intro m hm
      rw [PowerSeries.coeff_mk, map_sum]
      by_cases hm0 : m = 0
      · subst hm0; simp
      · rw [if_neg hm0]
        have hsum : (∑ k ∈ Finset.Icc 1 N,
              PowerSeries.coeff m (PowerSeries.mk fun j => if j > 0 ∧ k ∣ j then (((k : ℤ) * b k : ℤ) : ℚ) else 0)) =
            ∑ k ∈ m.divisors, (((k : ℤ) * b k : ℤ) : ℚ) := by
          simp only [PowerSeries.coeff_mk]
          have hsub : m.divisors ⊆ Finset.Icc 1 N := by
            intro k hk
            rw [Finset.mem_Icc]
            exact ⟨Nat.pos_of_mem_divisors hk, le_trans (Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_divisors hk)) hm⟩
          rw [← Finset.sum_subset hsub]
          · refine Finset.sum_congr rfl fun k hk => ?_
            rw [if_pos ⟨by omega, Nat.dvd_of_mem_divisors hk⟩]
          · intro k _ hk_not
            rw [if_neg]
            intro ⟨_, hdiv⟩
            exact hk_not (Nat.mem_divisors.mpr ⟨hdiv, hm0⟩)
        rw [hsum, ← Int.cast_sum, hexp m (by omega)]
        simp

  rw [hE_agree N le_rfl, show E_tr = ∏ k ∈ Finset.Icc 1 N, negBinomSeries (b k) k by rfl,
    PowerSeries.coeff_prod]
  refine ⟨∑ l ∈ Finset.finsuppAntidiag (Finset.Icc 1 N) N, ∏ k ∈ Finset.Icc 1 N,
    if k ∣ l k then Ring.choose (b k + ((l k / k : ℕ) : ℤ) - 1) (l k / k) else 0, ?_⟩
  rw [Int.cast_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Int.cast_prod]
  refine Finset.prod_congr rfl fun k _ => ?_
  simp only [negBinomSeries, PowerSeries.coeff_mk]
  split_ifs <;> simp

theorem integral_of_gauss (u : ℕ → ℕ) (hg : OrdinaryGauss u) {E : PowerSeries ℚ}
    (hc : PowerSeries.constantCoeff E = 1)
    (hD : PowerSeries.X * PowerSeries.derivative ℚ E =
      E * (PowerSeries.mk fun k => if k=0 then (0 : ℚ) else (u k : ℚ))) :
    ∃ Z : PowerSeries ℤ, E = PowerSeries.map (Int.castRingHom ℚ) Z := by
  obtain ⟨b, hb⟩ := euler_exponents_of_gauss u hg
  choose z hz using coeff_integral_of_exponents u b hb hc hD
  refine ⟨PowerSeries.mk z, ?_⟩
  ext n
  simpa using hz n

end A362728Integral

end

/- harmonic.SignedCoeffCore -/
section

open Polynomial Finset OMA.S_oeis_a362728

namespace A362728
namespace SignedCoeffCoreHelpers
end SignedCoeffCoreHelpers
open SignedCoeffCoreHelpers

/-- The signed two-variable polynomial whose horizontal coefficient prefixes
reproduce the registered binomial sum. The outer variable is X. -/
noncomputable def rawQ : Polynomial (Polynomial ℤ) :=
  -((1-X) * (1+C X) * (1-X+C X))

private theorem SignedCoeffCoreHelpers.prefix_first_difference {R : Type*} [CommRing R] (f : Polynomial R) (n : ℕ) :
    (∑ j ∈ range (n+1), ((1-X)*f).coeff j) = f.coeff n := by
  rw [sub_mul, one_mul]
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, ih, coeff_sub, coeff_X_mul]
    abel

private theorem SignedCoeffCoreHelpers.coeff_one_sub_X_pow {R : Type*} [CommRing R] (n j : ℕ) :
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

private theorem SignedCoeffCoreHelpers.signed_term (r : Polynomial ℤ) (n a j : ℕ) (h : j ≤ n) :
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
namespace PolynomialGaussHelpers
end PolynomialGaussHelpers
open PolynomialGaussHelpers

noncomputable def expandBoth (p : ℕ) : BiPoly →+* BiPoly :=
  (mapRingHom (expand ℤ p).toRingHom).comp (expand (Polynomial ℤ) p).toRingHom

private theorem PolynomialGaussHelpers.dvd_coeff₂ {m : ℤ} {f : BiPoly} :
    C (C m) ∣ f ↔ ∀ j k, m ∣ (f.coeff j).coeff k := by
  rw [C_dvd_iff_dvd_coeff]
  simp only [C_dvd_iff_dvd_coeff]

private theorem PolynomialGaussHelpers.first_frobenius {p : ℕ} (hp : p.Prime) (f : BiPoly) :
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

private theorem PolynomialGaussHelpers.slice_expand {p : ℕ} (hp : 0 < p) (f : BiPoly) (m : ℕ) :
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

/- cartier.IntegralH1 -/
section

open OMA.S_oeis_a362728

namespace A362728

theorem integral_H1 : ∀ E : PowerSeries ℚ, PowerSeries.constantCoeff E = 1 →
    PowerSeries.X * PowerSeries.derivative ℚ E = E * (PowerSeries.mk fun k => if k=0 then 0 else (OMA.S_oeis_a362728.A108628 (k-1):ℚ)) →
    ∃ Z : PowerSeries ℤ, E = PowerSeries.map (Int.castRingHom ℚ) Z := by
  intro E e0 hE
  apply A362728Integral.integral_of_gauss (fun k => A108628 (k-1)) ?_ e0 hE
  intro p hp m hm s hs
  obtain ⟨r,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : s ≠ 0)
  simpa using a108628_gauss hp hm r

end A362728

end

/- base.H2Audit -/
section

namespace A362728

/-- The registered reduction's ordinary input divisibility follows at every positive index. -/
theorem rawGauss_H2 : ∀ p : ℕ, p.Prime → 7 ≤ p → ∀ k : ℕ, 0 < k → p ∣ k →
    ((p ^ padicValNat p k : ℕ) : ℤ) ∣ (OMA.S_oeis_a362728.A108628 (k-1) : ℤ) - (OMA.S_oeis_a362728.A108628 (k/p-1) : ℤ) := by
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

/- cartier.CubePrecision -/
section

open PowerSeries OMA.S_oeis_a362728

namespace A362728.PrimeIndex

theorem defect_quotient_strict {p l : ℕ} [pp : Fact p.Prime] (hp5 : 5≤p) (hl : 0<l) :
    padicNorm p (coeff (p*l) (defect p pp.out) / (p*l:ℕ)) ≤ (p:ℚ)⁻¹ := by
  let k := p*l
  have hk : 0<k := Nat.mul_pos pp.out.pos hl
  have hpk : p ∣ k := dvd_mul_right _ _
  have hv : padicValNat p k ≠ 0 := (dvd_iff_padicValNat_ne_zero hk.ne').mp hpk
  obtain ⟨r,hr⟩ := Nat.exists_eq_succ_of_ne_zero hv
  obtain ⟨m,hm⟩ := (pow_padicValNat_dvd : p ^ padicValNat p k ∣ k)
  have hkm : k = m * p^(r+1) := by rwa [hr, mul_comm] at hm
  have hmpos : 0 < m := by
    by_contra! h
    have := Nat.eq_zero_of_le_zero h
    simp [this] at hkm
    omega
  have hdiv : k/p = m*p^r := by
    rw [hkm,pow_succ,←mul_assoc,Nat.mul_div_cancel _ pp.out.pos]
  have hdl : k/p=l := Nat.mul_div_cancel_left _ pp.out.pos
  have h3 := A362728Cubic.raw_cubic pp.out hp5 hmpos r
  have hz : ((p^(1+2*padicValNat p k):ℕ):ℤ) ∣
      (A108628 (k-1):ℤ) - (A108628 (l-1):ℤ) := by
    rw [hr, Int.natCast_pow, ← hdl, hdiv, hkm]
    exact dvd_trans (pow_dvd_pow _ (by omega)) h3
  have hnorm := (padicNorm.dvd_iff_norm_le (p:=p)).mp hz
  have hnorm' : padicNorm p ((A108628 (k-1):ℚ)-A108628 (l-1)) ≤
      (p:ℚ)^(-(1+2*padicValNat p k:ℕ):ℤ) := by simpa using hnorm
  have hpq : (p:ℚ) ≠ 0 := by exact_mod_cast pp.out.ne_zero
  have hkq : (k:ℚ) ≠ 0 := by exact_mod_cast hk.ne'
  change padicNorm p (coeff (p*l) (defect p pp.out) / (k:ℚ)) ≤ _
  rw [defect, coeff_mk, map_sub, coeff_expand_mul, source, coeff_mk, coeff_mk,
    if_neg hk.ne', if_neg hl.ne', div_div]
  change padicNorm p (((A108628 (k-1):ℚ)-A108628 (l-1))/((k:ℚ)*(k:ℚ))) ≤ _
  rw [padicNorm.div, padicNorm.mul]
  have hpkn : 0 < padicNorm p (k:ℚ) :=
    lt_of_le_of_ne (padicNorm.nonneg _) (Ne.symm (padicNorm.nonzero hkq))
  apply (div_le_iff₀ (mul_pos hpkn hpkn)).mpr
  rw [padicNorm.eq_zpow_of_nonzero hkq, padicValRat.of_nat, ← zpow_add₀ hpq,
    ← zpow_neg_one, ← zpow_add₀ hpq]
  apply hnorm'.trans_eq
  congr 1
  push_cast
  ring

theorem defect_multiple_strict {p : ℕ} [pp : Fact p.Prime] (hp5 : 5≤p) (l : ℕ) :
    padicNorm p (coeff (p*l) (defect p pp.out)) ≤ (p:ℚ)⁻¹ := by
  by_cases h : l=0
  · simp [h, coeff_zero_eq_constantCoeff_apply, defect_zero]
  have hpl : ((p*l:ℕ):ℚ) ≠ 0 := by exact_mod_cast Nat.mul_ne_zero pp.out.ne_zero h
  rw [← div_mul_cancel₀ (coeff (p*l) (defect p pp.out)) hpl, padicNorm.mul]
  simpa using mul_le_mul (defect_quotient_strict hp5 (Nat.pos_of_ne_zero h))
    (padicNorm.of_nat (p:=p) (p*l)) (padicNorm.nonneg _) (by positivity : 0≤(p:ℚ)⁻¹)

end A362728.PrimeIndex

end

/- harmonic.Block -/
section

open Finset OMA.S_oeis_a362728

namespace A362728.Harmonic
namespace BlockHelpers
end BlockHelpers
open BlockHelpers

/-- The unit-denominator part of the quadratic harmonic kernel. Division by zero
in the residue field makes the multiples of the characteristic contribute zero. -/
def depleted (p : ℕ) [Fact p.Prime] (c : ℕ → ZMod p) (m : ℕ) : ZMod p :=
  ∑ k ∈ range (p*m), c k * c (p*m-k) / (k : ZMod p)^2

private theorem BlockHelpers.split_blocks {R : Type*} [AddCommMonoid R] (f : ℕ → R) (p m : ℕ) :
    (∑ k ∈ range (p*m), f k) =
      ∑ t ∈ range m, ∑ i ∈ range p, f (p*t+i) := by
  induction m with
  | zero => simp
  | succ m ih => rw [Nat.mul_succ, sum_range_add, ih, sum_range_succ]

theorem depleted_factor {p : ℕ} [Fact p.Prime] (c B : ℕ → ZMod p)
    (hc : ∀ t i, 0 < i → i < p → c (p*t+i) = B t * c i) (m : ℕ) :
    depleted p c m = (∑ t ∈ range m, B t * B (m-1-t)) * depleted p c 1 := by
  unfold depleted
  simp only [mul_one]
  rw [split_blocks, sum_mul]
  apply sum_congr rfl
  intro t ht
  have htm : t < m := mem_range.mp ht
  rw [mul_sum]
  apply sum_congr rfl
  intro i hi
  have hip : i < p := mem_range.mp hi
  have hx : ((p*t+i : ℕ) : ZMod p) = (i : ZMod p) := by push_cast; simp
  rw [hx]
  by_cases h0 : i = 0
  · simp [h0]
  have hpos : 0 < i := Nat.pos_of_ne_zero h0
  have ht' : (m-1-t)+1+t = m := by omega
  have htop := congrArg (p * ·) ht'
  rw [Nat.mul_add, Nat.mul_add, Nat.mul_one] at htop
  have hcomp : p*m-(p*t+i) = p*(m-1-t)+(p-i) := by omega
  rw [hcomp, hc t i hpos hip, hc (m-1-t) (p-i) (by omega) (by omega)]
  ring

def raw (p : ℕ) (k : ℕ) : ZMod p := A108628 (k-1)

end A362728.Harmonic

end

/- harmonic.PowerSeries -/
section

open Finset

namespace A362728.Harmonic

/-- The logarithm with multiples of the characteristic omitted. -/
def unitLog (p : ℕ) [Fact p.Prime] (c : ℕ → ZMod p) : PowerSeries (ZMod p) :=
  PowerSeries.mk (fun k => c k / (k : ZMod p))

theorem coeff_unitLog_sq {p : ℕ} [Fact p.Prime] (c : ℕ → ZMod p) (m : ℕ) :
    PowerSeries.coeff (p*m) ((unitLog p c)^2) = - depleted p c m := by
  rw [sq, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    sum_range_succ]
  simp only [unitLog, PowerSeries.coeff_mk, Nat.sub_self, Nat.cast_zero, div_zero,
    mul_zero, add_zero, depleted, ← sum_neg_distrib]
  apply sum_congr rfl
  intro k hk
  have hk' : k ≤ p*m := (mem_range.mp hk).le
  rw [Nat.cast_sub hk', Nat.cast_mul, ZMod.natCast_self, zero_mul, zero_sub]
  simp only [div_neg, mul_neg, neg_inj]
  rw [div_mul_div_comm, sq]

end A362728.Harmonic

end

/- base.AperyBridge -/
section

open Finset OMA.S_oeis_a362728

namespace A362728
namespace AperyBridgeHelpers
end AperyBridgeHelpers
open AperyBridgeHelpers

/-- The Apéry numbers for ζ(2). -/
def aperyZetaTwo (n : ℕ) : ℕ :=
  ∑ j ∈ range (n + 1), n.choose j ^ 2 * (n + j).choose j

private def AperyBridgeHelpers.mixed (m j : ℕ) : ℕ :=
  m.choose j * (m + 1).choose j * (m + j + 1).choose j

private def AperyBridgeHelpers.ordinary (n j : ℕ) : ℕ :=
  n.choose j ^ 2 * (n + j).choose j

private def AperyBridgeHelpers.boundary (m j : ℕ) : ℕ :=
  m.choose j ^ 2 * (m + j + 1).choose j

private theorem AperyBridgeHelpers.bridge_step (m k : ℕ) :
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

private theorem AperyBridgeHelpers.bridge_sum (m N : ℕ) :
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

/- base.BinomialLucas -/
section

open Finset

namespace A362728
namespace BinomialLucasHelpers
end BinomialLucasHelpers
open BinomialLucasHelpers

private theorem BinomialLucasHelpers.choose_digits {p : ℕ} [Fact p.Prime] {a b : ℕ}
    (ha : a < p) (hb : b < p) (s t : ℕ) :
    (a + p * s).choose (b + p * t) ≡ a.choose b * s.choose t [MOD p] := by
  have h := Choose.choose_modEq_choose_mod_mul_choose_div_nat
    (p := p) (n := a + p*s) (k := b + p*t)
  have hp := (Fact.out : p.Prime).pos
  simpa [Nat.add_mul_mod_self_left, Nat.add_mul_div_left, hp, Nat.mod_eq_of_lt ha,
    Nat.mod_eq_of_lt hb, Nat.div_eq_of_lt ha, Nat.div_eq_of_lt hb] using h

private theorem BinomialLucasHelpers.choose_with_carry {p : ℕ} [Fact p.Prime] {a b : ℕ}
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

private theorem BinomialLucasHelpers.kernel_digits {p : ℕ} [Fact p.Prime] {a b j : ℕ}
    (ha : a < p) (hb : b < p) (hj : j < p) (s t k : ℕ) :
    kernel (a + p*s) (b + p*t) (j + p*k) ≡ kernel a b j * kernel s t k [MOD p] := by
  have h := ((choose_digits ha hj s k).mul (choose_digits hb hj t k)).mul
    (choose_with_carry hb hj t k)
  unfold kernel
  rw [show b + p*t + (j + p*k) = b + j + p*(t+k) by ring]
  convert h using 1; ring

private theorem BinomialLucasHelpers.sum_modEq {p : ℕ} (f g : ℕ → ℕ) (n : ℕ)
    (h : ∀ i < n, f i ≡ g i [MOD p]) :
    (∑ i ∈ range n, f i) ≡ (∑ i ∈ range n, g i) [MOD p] := by
  induction n with
  | zero => simp only [sum_range_zero]; rfl
  | succ n ih =>
    simpa only [sum_range_succ] using
      (ih (fun i hi => h i (by omega))).add (h n (by omega))

private theorem BinomialLucasHelpers.sum_by_blocks (f : ℕ → ℕ) (p s : ℕ) :
    (∑ j ∈ range (p*s), f j) = ∑ k ∈ range s, ∑ j ∈ range p, f (j + p*k) := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [Nat.mul_succ, sum_range_add, ih, sum_range_succ]
    simp only [add_comm]

private theorem BinomialLucasHelpers.rowSum_pad {x y n : ℕ} (h : x < n) :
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

/- base.TwistedLucas -/
section

open Finset OMA.S_oeis_a362728

namespace A362728

/-- A nonzero last base-p digit leaves an ordinary Apéry number as the upper-digit factor. -/
theorem a108628_twisted_lucas {p : ℕ} (hp : p.Prime) {i : ℕ} (hi : 1 ≤ i)
    (hip : i < p) (t : ℕ) :
    A108628 (p*t+i-1) ≡ A108628 (i-1) * aperyZetaTwo t [MOD p] := by
  let : Fact p.Prime := ⟨hp⟩
  have h := rowSum_lucas (by omega : i-1 < p) hip t t
  have hc (x : ℕ) : rowSum x (x+1) = A108628 x := by
    unfold rowSum A108628 kernel
    congr 1; funext j; rw [show x + 1 + j = x + j + 1 by omega]
  have hb : rowSum t t = aperyZetaTwo t := by simp [rowSum, kernel, aperyZetaTwo, sq]
  rw [← hc (p*t+i-1), ← hc (i-1), ← hb]
  rw [show p * t + i - 1 + 1 = i + p*t by omega,
    show i - 1 + 1 = i by omega, show p*t + i - 1 = i - 1 + p*t by omega]
  exact h

end A362728

end

/- harmonic.RawBlocks -/
section

open Finset OMA.S_oeis_a362728

namespace A362728.Harmonic

/-- The depleted quadratic convolution of the registered sequence factors at
every positive block through its first block. -/
theorem a108628_depleted_factor {p : ℕ} [Fact p.Prime] (m : ℕ) :
    depleted p (raw p) m = (∑ t ∈ range m,
      (aperyZetaTwo t : ZMod p) * (aperyZetaTwo (m-1-t) : ZMod p)) *
          depleted p (raw p) 1 := by
  apply depleted_factor
  intro t i hi hip
  have h := (ZMod.natCast_eq_natCast_iff _ _ p).mpr
    (a108628_twisted_lucas (Fact.out : p.Prime) hi hip t)
  simpa only [raw, Nat.cast_mul, mul_comm] using h

end A362728.Harmonic

end

/- cartier.CubeResidue -/
section

open PowerSeries Finset OMA.S_oeis_a362728

namespace A362728.PrimeIndex

/-- Reduction of the coefficient of the squared logarithmic defect is a single
finite-field moment of the original binomial input. -/
theorem residue_square_all {p : ℕ} [pp : Fact p.Prime] (hp7 : 7 ≤ p) (m : ℕ) :
    padicNorm p (coeff (p*m) ((defect p pp.out)^2)) ≤ (p:ℚ)⁻¹ ↔
      Harmonic.depleted p (Harmonic.raw p) m = 0 := by
  let F := defect p pp.out
  let g : ℕ → ℤ_[p] := fun k =>
    ⟨((coeff k F : ℚ) : ℚ_[p]), by
      rw [Padic.eq_padicNorm]; exact_mod_cast (defect_int pp.out hp7 k)⟩
  let G : PowerSeries ℤ_[p] := PowerSeries.mk g
  have g_coeff (k : ℕ) : ((coeff k G : ℤ_[p]) : ℚ_[p]) = ((coeff k F : ℚ) : ℚ_[p]) := by
    rw [show coeff k G = g k by exact coeff_mk _ _]
  let L := Harmonic.unitLog p (Harmonic.raw p)
  have liftG : map (PadicInt.Coe.ringHom (p:=p)) G = map (Rat.castHom ℚ_[p]) F := by
    ext k; rw [coeff_map, coeff_map]; exact g_coeff k
  have hsq : ((coeff (p*m) (G^2) : ℤ_[p]) : ℚ_[p]) = ((coeff (p*m) (F^2) : ℚ) : ℚ_[p]) := by
    have h := congrArg (fun T : PowerSeries ℚ_[p] => coeff (p*m) (T^2)) liftG
    simp only [← map_pow, coeff_map] at h
    exact h
  have reduce_all (k : ℕ) : PadicInt.toZMod (coeff k G)=coeff k L := by
    by_cases hnd : p ∣ k
    · obtain ⟨j,rfl⟩ := hnd
      have hnG : ‖coeff (p*j) G‖ = (padicNorm p (coeff (p*j) F) : ℝ) := by
        rw [PadicInt.norm_def, g_coeff, Padic.eq_padicNorm]
      have hsmall : ‖coeff (p*j) G‖ ≤ (p:ℝ)⁻¹ := by
        rw [hnG]
        have h := (Rat.cast_le (K:=ℝ)).mpr (defect_multiple_strict (p:=p) (by omega) j)
        simpa only [F, Rat.cast_inv, Rat.cast_natCast] using h
      have hker := PadicInt.norm_le_pow_iff_mem_span_pow (coeff (p*j) G) 1
      simp only [Nat.cast_one, zpow_neg_one, pow_one, ← PadicInt.maximalIdeal_eq_span_p,
        ← PadicInt.ker_toZMod, RingHom.mem_ker] at hker
      rw [hker.mp hsmall]
      simp [L, Harmonic.unitLog]
    · have hk : 0 < k := Nat.pos_of_ne_zero (fun hk => hnd (by simp [hk]))
      have hkn : (k : ZMod p) ≠ 0 := by
        simpa only [ne_eq, ZMod.natCast_eq_zero_iff] using hnd
      have hF : coeff k F*(k:ℚ) = A108628 (k-1) := by
        rw [show F=defect p pp.out by rfl, defect, coeff_mk, map_sub,
          coeff_expand_of_not_dvd _ _ _ hnd, sub_zero, source, coeff_mk, if_neg hk.ne']
        exact div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr hk.ne')
      have hG : coeff k G*(k:ℤ_[p]) = (A108628 (k-1):ℤ_[p]) := by
        apply PadicInt.ext
        rw [PadicInt.coe_mul, PadicInt.coe_natCast, PadicInt.coe_natCast, g_coeff]
        simpa only [Rat.cast_mul, Rat.cast_natCast] using
          congrArg (fun x : ℚ => (x : ℚ_[p])) hF
      have hL : coeff k L = Harmonic.raw p k / (k : ZMod p) := coeff_mk _ _
      rw [hL]
      apply (eq_div_iff hkn).mpr
      simpa only [map_mul, map_natCast, Harmonic.raw] using congrArg PadicInt.toZMod hG
  have red : map PadicInt.toZMod G = L := by
    ext k; rw [coeff_map]; exact reduce_all k
  have hmod : PadicInt.toZMod (coeff (p*m) (G^2)) = coeff (p*m) (L^2) := by
    rw [← red, ← map_pow, coeff_map]
  have hM := Harmonic.coeff_unitLog_sq (Harmonic.raw p) m
  change coeff (p*m) (L^2) = _ at hM
  have hn : ‖coeff (p*m) (G^2)‖ = (padicNorm p (coeff (p*m) (F^2)) : ℝ) := by
    rw [PadicInt.norm_def, hsq, Padic.eq_padicNorm]
  have hker := PadicInt.norm_le_pow_iff_mem_span_pow (coeff (p*m) (G^2)) 1
  simp only [Nat.cast_one, zpow_neg_one, pow_one, ← PadicInt.maximalIdeal_eq_span_p,
    ← PadicInt.ker_toZMod, RingHom.mem_ker, hn, hmod, hM, neg_eq_zero] at hker
  change padicNorm p (coeff (p*m) (F^2)) ≤ (p:ℚ)⁻¹ ↔ _
  rw [← Rat.cast_le (K:=ℝ), Rat.cast_inv, Rat.cast_natCast]
  exact hker

end A362728.PrimeIndex

end

/- cartier.CubeAll -/
section

open PowerSeries OMA.S_oeis_a362728 A362728Taylor

namespace A362728.PrimeIndex

end A362728.PrimeIndex

end

/- moment.Interior -/
section

open Finset
namespace A362728.Deform
namespace InteriorHelpers
end InteriorHelpers
open InteriorHelpers

variable {R : Type*} [CommRing R]

def down (x t : R) (k : ℕ) : R := ∏ j ∈ range k, ((x-j)^2-t)
def up (x : R) (k : ℕ) : R := ∏ j ∈ range k, (x+j+1)
def term (x t : R) (u : ℕ → R) (k : ℕ) : R := u k * down x t k * up x k

private theorem InteriorHelpers.down_head (x t : R) (k : ℕ) :
    down x t (k+1) = (x^2-t)*down (x-1) t k := by
  unfold down
  rw [prod_range_succ']
  simp only [Nat.cast_add,Nat.cast_one,Nat.cast_zero, sub_zero]
  have h (i : ℕ) : x-(i+1) = x-1-i := by ring
  simp_rw [h]
  ring

private theorem InteriorHelpers.up_head (x : R) (k : ℕ) : up x (k+1) = (x+1)*up (x+1) k := by
  unfold up
  rw [prod_range_succ']
  simp only [Nat.cast_add,Nat.cast_one,Nat.cast_zero,add_zero]
  have h (i : ℕ) : x+((i : R)+1)+1=x+1+i+1 := by ring
  simp_rw [h]
  ring

private theorem InteriorHelpers.down_tail (x t : R) (k : ℕ) :
    down x t (k+1)=down x t k*((x-k)^2-t) := prod_range_succ _ _
private theorem InteriorHelpers.up_tail (x : R) (k : ℕ) : up x (k+1)=up x k*(x+k+1) := prod_range_succ _ _

def ca (x t : R) := x^2*(x+1)*((x+1)^4+4*t^2)
def cb (x t : R) := (11*x*(x+1)+3)*x^2*(x+1)^3+2*t^2*((x+1)^3+x^2*(x+1))
def cc (x t : R) := (x+1)^3*(x^4-t^2)

private def InteriorHelpers.cert (x t k : R) :=
  (x^2+t)*(x+1)^3*k^2+
    x*(6*x^5+21*x^4-7*x^3*t+27*x^3-16*x^2*t+15*x^2+2*x*t^2-11*x*t+3*x-2*t)*k+
    (x+1)*(-11*x^6-31*x^5-31*x^4-13*x^3+x^2*t^2-2*x^2-2*x*t^2-t^2)

private def InteriorHelpers.lhs (x t : R) (u : ℕ → R) (k : ℕ) :=
  ca x t * term (x+1) t u k - cb x t * term x t u k - cc x t * term (x-1) t u k

set_option maxHeartbeats 4000000 in
private theorem InteriorHelpers.step (x t : R) (u : ℕ → R) (j : ℕ)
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
private theorem InteriorHelpers.step_zero (x t : R) (u : ℕ → R) :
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

/- moment.BoundaryCore -/
section

open Finset
namespace A362728.Deform.Boundary
namespace BoundaryCoreHelpers
end BoundaryCoreHelpers
open BoundaryCoreHelpers

variable {R : Type*} [CommRing R]

def prodA (t : R) (k : ℕ) : R := ∏ i ∈ range k, (((i : R)+1)^2-t)
def b (u : ℕ → R) (k : ℕ) : R := u k * up 0 k
def P (t : R) (u : ℕ → R) (k : ℕ) := b u k * prodA t k
private def BoundaryCoreHelpers.H (t : R) (u : ℕ → R) (k : ℕ) := b u (k+1) * prodA t k

private lemma BoundaryCoreHelpers.b_step (t : R) (u : ℕ → R) (k : ℕ)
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

private lemma BoundaryCoreHelpers.sides (t : R) (u : ℕ → R) (k : ℕ)
    (hu : u (k+1)*((k:R)+1)*(((k:R)+1)^2+t)=u k) :
    P t u (k+1)=H t u k*(((k:R)+1)^2-t) ∧
    P t u k=H t u k*(((k:R)+1)^2+t) := by
  dsimp [P,H]
  rw [show prodA t (k+1)=prodA t k*(((k:R)+1)^2-t) from prod_range_succ _ _]
  rw [←b_step t u k hu]
  constructor <;> ring

private lemma BoundaryCoreHelpers.down_zero (t : R) (k : ℕ) : down (0:R) t (k+1)=(-t)*prodA t k := by
  dsimp [down,prodA]
  rw [prod_range_succ']
  simp only [Nat.cast_zero,sub_zero,zero_pow,ne_eq,OfNat.ofNat_ne_zero,
    not_false_eq_true,zero_sub,Nat.cast_add,Nat.cast_one,neg_sq]
  ring

private lemma BoundaryCoreHelpers.down_one (t : R) (k : ℕ) :
    down (1:R) t (k+1+1)=(1-t)*(-t)*prodA t k := by
  calc
    _ = (1-t)*down 0 t (k+1) := by
      dsimp [down]
      rw [prod_range_succ']
      simp only [Nat.cast_zero,sub_zero,one_pow,Nat.cast_add,Nat.cast_one]
      simp_rw [show ∀ i:R, 1-(i+1)=0-i by intro i; ring]
      ring
    _ = _ := by rw [down_zero]; ring

private lemma BoundaryCoreHelpers.up_one (k : ℕ) : up (1:R) k = up (0:R) k * ((k:R)+1) := by
  induction k with
  | zero => simp [up]
  | succ k ih =>
    rw [show up (1:R) (k+1)=up (1:R) k*(1+k+1) from prod_range_succ _ _,
      show up (0:R) (k+1)=up (0:R) k*(0+k+1) from prod_range_succ _ _,ih]
    push_cast
    ring

private lemma BoundaryCoreHelpers.zero_step (t : R) (u : ℕ → R) (k : ℕ)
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

private def BoundaryCoreHelpers.K (t x : R) : R :=
  -2*x^2*t+3*x^2+4*x*t^2-6*x*t+6*t^2+t

private def BoundaryCoreHelpers.D (t : R) : R := 2*(1+4*t^2)

private def BoundaryCoreHelpers.anti (t : R) (u : ℕ → R) (j : ℕ) : R :=
  (1-t)*K t ((j:R)+1)*H t u j

private lemma BoundaryCoreHelpers.one_step (t : R) (u : ℕ → R) (j : ℕ)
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

private lemma BoundaryCoreHelpers.one_start (t : R) (u : ℕ → R) (hu0 : u 0=1)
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

/- moment.DeformedSeries -/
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

/- moment.RatioJets -/
section

open Finset PowerSeries
namespace A362728.Deform
namespace RatioJetsHelpers
end RatioJetsHelpers
open RatioJetsHelpers

private noncomputable def RatioJetsHelpers.hs (p : ℕ) [Fact p.Prime] (k : ℕ) : ZMod p :=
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

private theorem RatioJetsHelpers.coeffs_ratio {p : ℕ} [Fact p.Prime] (k : ℕ) (hk : k < p) :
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

private theorem RatioJetsHelpers.hs_full {p : ℕ} [pp : Fact p.Prime] (hp : 7 ≤ p) : hs p (p-1)=0 := by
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

/- moment.Boundary -/
section

open Finset PowerSeries
namespace A362728.Deform
namespace MomentBoundaryHelpers
end MomentBoundaryHelpers
open MomentBoundaryHelpers

private theorem MomentBoundaryHelpers.product_agrees {p : ℕ} [Fact p.Prime] (j : ℕ) (hj : j < p) :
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

/- moment.UpperRows -/
section

open Finset PowerSeries
namespace A362728.Deform
namespace UpperRowsHelpers
end UpperRowsHelpers
open UpperRowsHelpers

private lemma UpperRowsHelpers.last_cast {p : ℕ} [Fact p.Prime] (hp : 7 ≤ p) :
    ((p-1:ℕ) : PowerSeries (ZMod p)) = -1 := by
  rw [Nat.cast_sub (by omega : 1 ≤ p)]
  simp
  rw [←map_natCast (PowerSeries.C (R:=ZMod p)), ZMod.natCast_self, map_zero]

private lemma UpperRowsHelpers.penultimate_cast {p : ℕ} [Fact p.Prime] (hp : 7 ≤ p) :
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

/- moment.InteriorCoeff -/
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

/- moment.RowValues -/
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

/- moment.RowJet -/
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

/- wz.Reflection -/
section

open Finset Polynomial
namespace A362728.Reflection
namespace ReflectionHelpers
end ReflectionHelpers
open ReflectionHelpers

private abbrev ReflectionHelpers.P2 (R : Type*) [CommRing R] := Polynomial (Polynomial R)

private noncomputable def ReflectionHelpers.diag₂ {R : Type*} [CommRing R] (n : ℕ) (F : P2 R) : R :=
  (F.coeff n).coeff n

private lemma ReflectionHelpers.diag_sep {R : Type*} [CommRing R] (n h m i j : ℕ) (c : R)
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

private lemma ReflectionHelpers.lower_step {R : Type*} [CommRing R] (n k : ℕ) :
    (n.choose (k+1) : R) * ((k:R)+1) = ((n:R)-k) * (n.choose k:R) := by
  by_cases h : k ≤ n
  · have e := congrArg (fun j : ℕ => (j : R)) (Nat.choose_succ_right_eq n k)
    push_cast [Nat.cast_sub h] at e
    simpa only [mul_comm] using e
  · simp [Nat.choose_eq_zero_of_lt (show n<k by omega),
      Nat.choose_eq_zero_of_lt (show n<k+1 by omega)]

private lemma ReflectionHelpers.complement {p : ℕ} [Fact p.Prime] (a b : ℕ) (hab : a+b+1=p)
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

private lemma ReflectionHelpers.sign_sq (R : Type*) [CommRing R] (k : ℕ) : ((-1:R)^k)^2 = 1 := by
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

/- finitefield.MidRec -/
section

open Finset

namespace A362728.MidRec
namespace MidRecHelpers
end MidRecHelpers
open MidRecHelpers

private def MidRecHelpers.f (n k : ℕ) : ℚ :=
  (n.choose k : ℚ)^2 * ((n+k).choose k : ℚ)

private theorem MidRecHelpers.van {n k : ℕ} (h : n<k) : f n k = 0 := by
  simp [f,Nat.choose_eq_zero_of_lt h]

private theorem MidRecHelpers.up (n k : ℕ) :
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

private theorem MidRecHelpers.diagonal (n j : ℕ) :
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

private def MidRecHelpers.sigma (n k : ℚ) := k^2 + 3*(2*n+1)*k - 11*n^2 - 9*n - 2

private theorem MidRecHelpers.step (n j : ℕ) :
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

/- moment.Green -/
section

open Finset

namespace A362728.Green
namespace GreenHelpers
end GreenHelpers
open GreenHelpers

abbrev B (p n : ℕ) : ZMod p := aperyZetaTwo n

/-- The inhomogeneous equation for the first surviving deformation coefficient. -/
def recurrence (p : ℕ) [Fact p.Prime] (v : ℕ → ZMod p) (n : ℕ) : Prop :=
  ((n:ZMod p)+1)^2 * v (n+1) - (11*n*(n+1)+3 : ZMod p)*v n -
    (n:ZMod p)^2 * v (n-1) =
    -(4*B p (n+1) / ((n:ZMod p)+1)^2 -
      2*B p n * (1/((n:ZMod p)+1)^2 + 1/(n:ZMod p)^2) +
      B p (n-1)/(n:ZMod p)^2)

private def GreenHelpers.weight (p : ℕ) [Fact p.Prime] (n : ℕ) : ZMod p :=
  (-1:ZMod p)^(n-1) * (2*B p n - B p (n-1)) *
    (B p n + 2*B p (n-1)) / (n:ZMod p)^2

private def GreenHelpers.boundary (p : ℕ) [Fact p.Prime] (v : ℕ → ZMod p) (n : ℕ) : ZMod p :=
  (-1:ZMod p)^n * (n:ZMod p)^2 * (B p (n-1)*v n-B p n*v (n-1)) -
    (-1:ZMod p)^(n-1) * (4*B p (n-1)*B p n-2*B p (n-1)^2)/(n:ZMod p)^2

/-- A Green identity for one interior index. The second term of the boundary
is the forward-index part of the inhomogeneous equation. -/
private theorem GreenHelpers.green_step {p k : ℕ} [Fact p.Prime] (v : ℕ → ZMod p) (hv : recurrence p v (k+1)) :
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

/- moment.RowInterior -/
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

/- moment.UniversalMoment -/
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

end A362728

end

/- heighttwo.defect.Cartier -/
section

open PowerSeries Finset

namespace A362728.HeightTwo

noncomputable def sectionZero (p : ℕ) (A : PowerSeries ℚ) : PowerSeries ℚ :=
  PowerSeries.mk fun k => coeff (p*k) A

theorem coeff_sectionZero (p k : ℕ) (A : PowerSeries ℚ) :
    coeff k (sectionZero p A) = coeff (p*k) A := coeff_mk _ _

theorem sectionZero_add (p : ℕ) (A B : PowerSeries ℚ) :
    sectionZero p (A+B) = sectionZero p A + sectionZero p B := by
  ext k
  simp only [coeff_sectionZero,map_add]

theorem sectionZero_C_mul (p : ℕ) (a : ℚ) (A : PowerSeries ℚ) :
    sectionZero p (C a * A) = C a * sectionZero p A := by
  ext k
  simp only [coeff_sectionZero,coeff_C_mul]

theorem sectionZero_expand_mul {p : ℕ} (hp : 0 < p) (A B : PowerSeries ℚ) :
    sectionZero p (expand p hp.ne' A * B) = A * sectionZero p B := by
  ext m
  simp only [coeff_sectionZero,coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  symm
  apply sum_of_injOn (fun i => p*i)
  · intro i hi j hj hij
    exact Nat.eq_of_mul_eq_mul_left hp hij
  · intro i hi
    exact mem_range.mpr (Nat.lt_succ_of_le (Nat.mul_le_mul_left p (Nat.le_of_lt_succ (mem_range.mp hi))))
  · intro j hj hnot
    have hnd : ¬ p ∣ j := by
      rintro ⟨i,rfl⟩
      apply hnot
      refine ⟨i,mem_range.mpr (Nat.lt_succ_of_le ?_),rfl⟩
      exact Nat.le_of_mul_le_mul_left (Nat.le_of_lt_succ (mem_range.mp hj)) hp
    rw [coeff_expand_of_not_dvd _ _ _ hnd,zero_mul]
  · intro i hi
    rw [coeff_expand_mul,← Nat.mul_sub]

/-- Every coefficient has p-adic valuation at least t. -/
def bound (p : ℕ) [Fact p.Prime] (t : ℕ) (A : PowerSeries ℚ) : Prop :=
  ∀ k, padicNorm p (coeff k A) ≤ (p:ℚ)^(-(t:ℤ))

theorem bound_add {p t : ℕ} [Fact p.Prime] {A B : PowerSeries ℚ}
    (a : bound p t A) (b : bound p t B) : bound p t (A+B) := by
  intro k
  rw [map_add]
  exact padicNorm.nonarchimedean.trans (max_le (a k) (b k))

theorem bound_mul {p s t : ℕ} [pp : Fact p.Prime] {A B : PowerSeries ℚ}
    (a : bound p s A) (b : bound p t B) : bound p (s+t) (A*B) := by
  intro k
  have hp : (p:ℚ) ≠ 0 := by exact_mod_cast pp.out.ne_zero
  rw [coeff_mul,Nat.cast_add,neg_add,zpow_add₀ hp]
  apply padicNorm.sum_le' _ (by positivity)
  intro i hi
  rw [padicNorm.mul]
  exact mul_le_mul (a i.1) (b i.2) (padicNorm.nonneg _) (by positivity)

theorem bound_weaken {p s t : ℕ} [pp : Fact p.Prime] {A : PowerSeries ℚ}
    (a : bound p s A) (h : t ≤ s) : bound p t A := fun k =>
  (a k).trans (zpow_le_zpow_right₀ (by exact_mod_cast pp.out.one_le) (neg_le_neg (by exact_mod_cast h)))

theorem bound_sectionZero {p t : ℕ} [Fact p.Prime] {A : PowerSeries ℚ}
    (a : bound p t A) : bound p t (sectionZero p A) := by
  intro k
  rw [coeff_sectionZero]
  exact a (p*k)

theorem bound_C_nat_scale {p : ℕ} [pp : Fact p.Prime] (a : ℕ) (s : ℕ)
    (q : ℚ) (hq : padicNorm p q ≤ 1) :
    bound p s (C ((p:ℚ)^s * a * q)) := by
  have hp : 0 < (p:ℚ) := by exact_mod_cast pp.out.pos
  rintro (_|k)
  · rw [coeff_zero_eq_constantCoeff_apply,constantCoeff_C,padicNorm.mul,padicNorm.mul,
      IsAbsoluteValue.abv_pow (padicNorm p),padicNorm.padicNorm_p_of_prime,
      zpow_neg,zpow_natCast,inv_pow]
    simpa using mul_le_mul (mul_le_mul_of_nonneg_left (padicNorm.of_nat a) (by positivity :
      0 ≤ (p:ℚ)⁻¹^s)) hq (padicNorm.nonneg _) (by positivity)
  · simp only [coeff_C,Nat.succ_ne_zero,if_false,padicNorm.zero]
    exact (zpow_pos hp _).le

end A362728.HeightTwo

end

/- heighttwo.defect.RawBounds -/
section

open PowerSeries OMA.S_oeis_a362728 A362728.PrimeIndex

namespace A362728.HeightTwo
namespace RawBoundsHelpers
end RawBoundsHelpers
open RawBoundsHelpers

private theorem RawBoundsHelpers.coeff_defect_multiple {p j : ℕ} [pp : Fact p.Prime] (hp7 : 7≤p) (hj : 0<j) :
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

theorem square_section_bound {p : ℕ} [pp : Fact p.Prime] (hp7 : 7≤p) :
    bound p 1 (sectionZero p (defect p pp.out ^2)) := by
  intro k
  rw [coeff_sectionZero]
  have hm : Harmonic.depleted p (Harmonic.raw p) 1=0 := by
    simpa only [Harmonic.depleted,Harmonic.raw,mul_one] using A362728.first_moment_zero hp7
  simpa only [Nat.cast_one,zpow_neg_one] using (residue_square_all hp7 k).mpr (by
    rw [Harmonic.a108628_depleted_factor,hm,mul_zero])

end A362728.HeightTwo

end

/- heighttwo.defect.FirstOrder -/
section

open PowerSeries A362728Taylor

namespace A362728.HeightTwo

theorem first_order {p n : ℕ} [pp : Fact p.Prime] (hp7 : 7≤p) (hn : 0<n)
    (E V F : PowerSeries ℚ) (hE : X*derivative ℚ E=E*V) (e0 : constantCoeff E=1)
    (hF : X*derivative ℚ F=V-expand p pp.out.ne_zero V) (f0 : constantCoeff F=0)
    (fint : ∀ k, padicNorm p (coeff k F) ≤ 1) :
    ∃ R : PowerSeries ℚ, bound p 2 R ∧
      E^(n*p) = expand p pp.out.ne_zero (E^n) * (1+C ((n:ℚ)*p)*F+R) := by
  let x : ℚ := (n:ℚ)*p
  let U := rescale x (exp ℚ)
  let A : PowerSeries ℚ := U - (1+C x*X)
  let D : PowerSeries ℚ := U - (1+C x*X+C (x^2/2)*X^2)
  have hd : bound p 3 D := by
    intro k
    simpa only [D,U,x,pow_one,mul_one,Nat.cast_mul] using tail_series_bound (p:=p) (n:=n) (r:=1)
      hp7 hn (by decide) k
  have two : padicNorm p (2:ℚ)=1 := (padicNorm.nat_eq_one_iff 2).mpr
    (Nat.not_dvd_of_pos_of_lt (by decide) (by omega))
  have hhalf : padicNorm p (1/2:ℚ) ≤ 1 := by rw [padicNorm.div,padicNorm.one,two]; norm_num
  have hx2 : bound p 2 (C (x^2/2)*X^2) := by
    have h := bound_C_nat_scale (p:=p) (n^2) 2 _ hhalf
    rw [show (p:ℚ)^2*(n^2:ℕ)*(1/2)=x^2/2 by dsimp [x]; push_cast; ring] at h
    have hX : bound p 0 (X^2) := by
      intro k
      rw [coeff_X_pow]
      split_ifs <;> simp [padicNorm.zero]
    exact bound_mul (p:=p) (s:=2) (t:=0) (A:=C (x^2/2)) (B:=X^2) h hX
  have ha : bound p 2 A := by
    rw [show A=D+C (x^2/2)*X^2 by dsimp [A,D]; ring]
    exact bound_add (bound_weaken hd (by decide)) hx2
  have hs : HasSubst F := HasSubst.of_constantCoeff_zero f0
  refine ⟨A.subst F,fun k => subst_bound hs (by positivity) ha fint k, ?_⟩
  have ef := factor_powers pp.out.ne_zero E V F hE e0 hF f0 n
  rw [Nat.mul_comm p n,Nat.cast_mul] at ef
  rw [ef]
  congr 1
  dsimp only [A]
  rw [subst_sub hs,subst_add hs,subst_mul hs,subst_X hs]
  simp [←coe_substAlgHom hs,U,x]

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

def pair (m : ℕ) (f g : ℕ → R) : R := ∑ i ∈ range m, f i*g (m-1-i)

def conv (k : ℕ) (f g : ℕ → R) : R := ∑ i ∈ range k, f i*g (k-i)

def unitPair (p : ℕ) (f g : ℕ → R) : R := pair (p-1) (fun i => f (i+1)) (fun i => g (i+1))

private theorem sum_blocks {S : Type*} [AddCommMonoid S] (f : ℕ → S) (p m : ℕ) :
    ∑ i ∈ range (p*m), f i = ∑ t ∈ range m, ∑ j ∈ range p, f (p*t+j) := by
  induction m with
  | zero => simp
  | succ m ih => rw [Nat.mul_succ,sum_range_add,ih,sum_range_succ]

private theorem pair_comm (m : ℕ) (a b : ℕ → R) : pair m a b=pair m b a := by
  unfold pair
  nth_rw 1 [←sum_range_reflect]
  apply sum_congr rfl
  intro i hi
  have := mem_range.mp hi
  rw [show m-1-(m-1-i)=i by omega,mul_comm]

theorem pair_congr {m : ℕ} {a b f g : ℕ → R}
    (h : ∀ i, i < m → a i = f i) (h' : ∀ i, i < m → b i=g i) : pair m a b = pair m f g := by
  apply sum_congr rfl
  intro i hi
  have hlt := mem_range.mp hi
  rw [h i hlt,h' _ (by omega)]

private theorem pair_scale (m : ℕ) (a b : ℕ → R) (x y : R) :
    pair m (fun i => x*a i) (fun i => y*b i) = x*y*pair m a b := by
  unfold pair
  rw [mul_sum]
  apply sum_congr rfl
  intro i _
  ring

private theorem pair_affine (m : ℕ) (a d : ℕ → R) (x y : R) (hxy : x*y=0) :
    pair m (fun i => a i+x*d i) (fun i => a i+y*d i) =
      pair m a a + (x+y)*pair m a d := by
  calc
    _ = pair m a a + x*pair m d a+y*pair m a d := by
      unfold pair
      rw [mul_sum,mul_sum,←sum_add_distrib,←sum_add_distrib]
      apply sum_congr rfl
      intro i _
      linear_combination d i*d (m-1-i)*hxy
    _ = _ := by rw [pair_comm m d a]; ring

theorem decompose (p m : ℕ) (hp : 0 < p) (f g : ℕ → R) (hf : ∀ t, f (p*t)=0) :
    conv (p*m) f g = ∑ t ∈ range m,
      pair (p-1) (fun i => f (p*t+(i+1))) (fun i => g (p*(m-1-t)+(i+1))) := by
  rw [conv,sum_blocks]
  apply sum_congr rfl
  intro t ht
  have htm := mem_range.mp ht
  unfold pair
  rw [show range p=range (p-1+1) from congrArg range (by omega),sum_range_succ']
  simp only [add_zero,hf,zero_mul,add_zero]
  apply sum_congr rfl
  intro i hi
  have := mem_range.mp hi
  have htop := congrArg (p*·) (show (m-1-t)+1+t=m by omega)
  rw [Nat.mul_add,Nat.mul_add,Nat.mul_one] at htop
  rw [show p*m-(p*t+(i+1))=p*(m-1-t)+(p-1-1-i+1) by omega]

theorem square {p : ℕ} (hp : 0 < p) (m : ℕ) (B f a d : ℕ → R) (e : R)
    (he : e^2=0) (hf0 : ∀ t, f (p*t)=0)
    (hf : ∀ t i, 0 < i → i < p → f (p*t+i)=B t*(a i+e*t*d i)) :
    conv (p*m) f f = pair m B B * (unitPair p a a + e*(m-1:ℕ)*unitPair p a d) := by
  rw [decompose p m hp f f hf0,pair,sum_mul]
  apply sum_congr rfl
  intro t ht
  have htm := mem_range.mp ht
  let v := m-1-t
  let A (i : ℕ) := a (i+1)
  let D (i : ℕ) := d (i+1)
  have hpair := pair_congr (m:=p-1)
    (a:=fun i => f (p*t+(i+1))) (f:=fun i => B t*(A i+e*t*D i))
    (b:=fun i => f (p*v+(i+1))) (g:=fun i => B v*(A i+e*v*D i))
    (fun i hi => hf t (i+1) (by omega) (by omega)) (fun i hi => hf v (i+1) (by omega) (by omega))
  rw [hpair,pair_scale,pair_affine (p-1) A D]
  · have hv : t+v=m-1 := by dsimp [v]; omega
    rw [←mul_add,←Nat.cast_add,hv]
    rfl
  · linear_combination (t:R)*(v:R)*he

/-- The weighted Lucas relation suffices over a ring of characteristic p².
For the second height the weight is p. -/
theorem weighted_lucas {p : ℕ} (m : ℕ) (B : ℕ → R) (e : R)
    (hb : ∀ t i, i < p → e*B (p*t+i)=e*(B t*B i)) :
    e*pair (p*m) B B = e * (pair m B B * pair p B B) := by
  unfold pair
  rw [sum_blocks,sum_mul,mul_sum,mul_sum]
  apply sum_congr rfl
  intro t ht
  rw [mul_sum,mul_sum,mul_sum]
  apply sum_congr rfl
  intro i hi
  have htm := mem_range.mp ht
  have hip := mem_range.mp hi
  have htop := congrArg (p*·) (show (m-1-t)+1+t=m by omega)
  rw [Nat.mul_add,Nat.mul_add,Nat.mul_one] at htop
  have hcomp : p*m-1-(p*t+i)=p*(m-1-t)+(p-1-i) := by omega
  rw [hcomp,←mul_assoc,hb t i hip]
  linear_combination B t*B i*(hb (m-1-t) (p-1-i) (by omega))

/-- At a double multiple the scalar surviving the square is the centered
moment. The multiplier dependence is the same Apéry convolution as in `mixed`. -/
theorem square_double {p m : ℕ} (hp : 0 < p) (hm : 0 < m) (B f a d : ℕ → R) (e q : R)
    (he : e^2=0) (hep : e*(p:R)=0) (hf0 : ∀ t, f (p*t)=0)
    (hf : ∀ t i, 0 < i → i < p → f (p*t+i)=B t*(a i+e*t*d i))
    (hb : ∀ t i, i < p → e*B (p*t+i)=e*(B t*B i)) (hw : unitPair p a a=e*q) :
    conv (p*(p*m)) f f = e * (pair m B B * pair p B B) * (q-unitPair p a d) := by
  have hc : e*((p*m-1:ℕ):R) = -e := by
    rw [Nat.cast_sub (Nat.mul_pos hp hm),Nat.cast_mul,Nat.cast_one,mul_sub,←mul_assoc,hep]
    ring
  rw [square hp (p*m) B f a d e he hf0 hf,hw,hc,←weighted_lucas m B e hb]
  ring

private theorem weighted_pair_congr {m : ℕ} {a b f g : ℕ → R} (e : R)
    (hf : ∀ i, i < m → e*f i=e*a i) (hg : ∀ i, i < m → e*g i=e*b i) :
    e*pair m f g=e*pair m a b := by
  unfold pair
  rw [mul_sum,mul_sum]
  apply sum_congr rfl
  intro i hi
  have hlt := mem_range.mp hi
  rw [←mul_assoc,hf i hlt]
  linear_combination a i*(hg (m-1-i) (by omega))

theorem weighted_mixed {p : ℕ} (hp : 0 < p) (m : ℕ) (B f g a d : ℕ → R) (e : R)
    (hf0 : ∀ t, f (p*t)=0)
    (hf : ∀ t i, 0 < i → i < p → e*f (p*t+i)=e*(B t*a i))
    (hg : ∀ t i, 0 < i → i < p → e*g (p*t+i)=e*(B t*d i)) :
    e*conv (p*m) f g = e*(pair m B B * unitPair p a d) := by
  rw [decompose p m hp f g hf0,pair,sum_mul,mul_sum,mul_sum]
  apply sum_congr rfl
  intro t _
  rw [unitPair,←pair_scale]
  apply weighted_pair_congr
  · intro i hi; exact hf t (i+1) (by omega) (by omega)
  · intro i hi; exact hg (m-1-t) (i+1) (by omega) (by omega)

/-- In Z/p² take e=p, f_i equal to the defect coefficient at i and g_i
equal to the defect coefficient at pi divided by p². This identity factors
twice p times the height-two kernel through a single, multiplier-independent
scalar. Only the reduction of B modulo the annihilator of e enters the
factor and the Lucas hypothesis. -/
theorem combined {p m : ℕ} (hp : 0 < p) (hm : 0 < m) (B f g a d raw : ℕ → R) (e q : R)
    (he : e^2=0) (hep : e*(p:R)=0) (hf0 : ∀ t, f (p*t)=0)
    (hf : ∀ t i, 0 < i → i < p → f (p*t+i)=B t*(a i+e*t*d i))
    (hg : ∀ t i, 0 < i → i < p → e*g (p*t+i)=e*(B t*raw i))
    (hb : ∀ t i, i < p → e*B (p*t+i)=e*(B t*B i)) (hw : unitPair p a a=e*q) :
    2*e*conv (p*m) f g + conv (p*(p*m)) f f =
      e*pair m B B*(2*unitPair p a raw + pair p B B*(q-unitPair p a d)) := by
  have hwf (t i : ℕ) (hi : 0 < i) (hip : i < p) : e*f (p*t+i)=e*(B t*a i) := by
    rw [hf t i hi hip]
    linear_combination B t*(t:R)*d i*he
  rw [mul_assoc,weighted_mixed hp m B f g a raw e hf0 hwf hg,
    square_double hp hm B f a d e q he hep hf0 hf hb hw]
  ring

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

noncomputable def modF {p : ℕ} [Fact p.Prime] (hp7 : 7≤p) (k : ℕ) : ZMod (p^2) :=
  PadicInt.toZModPow 2 (liftF hp7 k)

noncomputable def modG {p : ℕ} [Fact p.Prime] (hp7 : 7≤p) (k : ℕ) : ZMod (p^2) :=
  PadicInt.toZModPow 2 (liftG hp7 k)

private theorem modpow_iff {p : ℕ} [Fact p.Prime] (x : ℤ_[p]) (s : ℕ) :
    PadicInt.toZModPow s x=0 ↔ ‖x‖ ≤ (p:ℝ)^(-(s:ℤ)) := by
  rw [←RingHom.mem_ker,PadicInt.ker_toZModPow,←PadicInt.norm_le_pow_iff_mem_span_pow]

theorem modF_zero {p : ℕ} [pp : Fact p.Prime] (hp7 : 7≤p) (k : ℕ) : modF hp7 (p*k)=0 := by
  apply (modpow_iff _ 2).mpr
  rw [PadicInt.norm_def]
  change ‖((coeff (p*k) (defect p pp.out):ℚ):ℚ_[p])‖≤_
  rw [Padic.eq_padicNorm]
  have h := defect_section_bound hp7 k
  rw [coeff_sectionZero] at h
  simpa only [Rat.cast_zpow,Rat.cast_natCast] using (Rat.cast_le (K:=ℝ)).mpr h

private theorem map_conv {R S : Type*} [CommRing R] [CommRing S] (h : R →+* S)
    (k : ℕ) (a b : ℕ → R) : h (conv k a b)=conv k (fun i => h (a i)) (fun i => h (b i)) := by
  simp only [conv,map_sum,map_mul]

private theorem coeff_conv (A B : PowerSeries ℚ) (k : ℕ) (b0 : coeff 0 B=0) :
    coeff k (A*B)=conv k (fun j => coeff j A) (fun j => coeff j B) := by
  rw [coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,sum_range_succ]
  simp only [Nat.sub_self,b0,mul_zero,add_zero,conv]

private theorem twice_kernel (p m : ℕ) (hp : 0 < p) (F : PowerSeries ℚ) (f0 : coeff 0 F=0) :
    2*(p:ℚ)*coeff m (kernel p F) =
      2*p*conv (p*m) (fun i => coeff i F) (fun j => coeff (p*j) F/(p:ℚ)^2) +
        conv (p*(p*m)) (fun i => coeff i F) (fun j => coeff j F) := by
  have hP : (p:ℚ)≠0 := by exact_mod_cast hp.ne'
  have g0 : coeff 0 (sectionZero p F)=0 := by rw [coeff_sectionZero,mul_zero,f0]
  rw [kernel,map_add,coeff_C_mul,coeff_C_mul,coeff_sectionZero,coeff_sectionZero,coeff_sectionZero,
    coeff_conv _ _ _ g0,pow_two F,coeff_conv _ _ _ f0]
  have hs : conv (p*m) (fun j => coeff j F) (fun j => coeff (p*j) F/(p:ℚ)^2) =
      ((p:ℚ)^2)⁻¹*conv (p*m) (fun j => coeff j F) (fun j => coeff j (sectionZero p F)) := by
    rw [conv,conv,mul_sum]
    apply sum_congr rfl
    intro j _
    rw [coeff_sectionZero,div_eq_mul_inv]
    ring
  rw [hs]
  field_simp

/-- Detect the height-two kernel modulo p by one computation in Z/p². -/
theorem coeff_kernel_mod_iff {p : ℕ} [pp : Fact p.Prime] (hp7 : 7≤p) (m : ℕ) :
    padicNorm p (coeff m (kernel p (defect p pp.out))) ≤ (p:ℚ)⁻¹ ↔
      2*(p:ZMod (p^2))*conv (p*m) (modF hp7) (modG hp7) +
        conv (p*(p*m)) (modF hp7) (modF hp7)=0 := by
  let F := defect p pp.out
  let u (i : ℕ) := coeff i F
  let v (i : ℕ) := coeff (p*i) F/(p:ℚ)^2
  let P : ℚ := p
  let W : ℤ_[p] := 2*p*conv (p*m) (liftF hp7) (liftG hp7)+conv (p*(p*m)) (liftF hp7) (liftF hp7)
  have hw : PadicInt.toZModPow 2 W = 2*(p:ZMod (p^2))*conv (p*m) (modF hp7) (modG hp7)+
      conv (p*(p*m)) (modF hp7) (modF hp7) := by
    simp only [W,map_add,map_mul,map_ofNat,map_natCast,map_conv]
    rfl
  have hq : 2*P*coeff m (kernel p F) = 2*P*conv (p*m) u v + conv (p*(p*m)) u u :=
    twice_kernel p m pp.out.pos F (by rw [coeff_zero_eq_constantCoeff_apply,defect_zero])
  have hcast : (W:ℚ_[p])=((2*P*coeff m (kernel p F):ℚ):ℚ_[p]) := by
    rw [hq]
    change (PadicInt.Coe.ringHom (p:=p)) W = (Rat.castHom ℚ_[p]) _
    simp only [W,P,map_add,map_mul,map_ofNat,map_natCast,map_conv]
    rfl
  rw [←hw,modpow_iff,PadicInt.norm_def,hcast,Padic.eq_padicNorm]
  have h2 : padicNorm p (2:ℚ)=1 := (padicNorm.nat_eq_one_iff 2).mpr
    (Nat.not_dvd_of_pos_of_lt (by decide) (by omega))
  have hpq : (0:ℚ)<p := by exact_mod_cast pp.out.pos
  change _ ↔ (↑(padicNorm p (2*(p:ℚ)*coeff m (kernel p F))):ℝ) ≤ _
  have heq : (p:ℝ)^(-(2:ℕ):ℤ)=(((p:ℚ)⁻¹*(p:ℚ)⁻¹:ℚ):ℝ) := by
    rw [zpow_neg,zpow_natCast,Rat.cast_mul,Rat.cast_inv,Rat.cast_natCast,←inv_pow,pow_two]
  rw [heq,Rat.cast_le,padicNorm.mul,padicNorm.mul,h2,padicNorm.padicNorm_p_of_prime,one_mul]
  exact (mul_le_mul_iff_of_pos_left (inv_pos.mpr hpq)).symm

end A362728.HeightTwo

namespace A362728.HeightTwo.Bridge

abbrev rawC (i : ℕ) : ℕ := A108628 (i-1)
abbrev B (p t : ℕ) : ZMod (p^2) := aperyZetaTwo (p*t)
abbrev a (p i : ℕ) : ZMod (p^2) := (rawC i : ZMod (p^2))*(i:ZMod (p^2))⁻¹
abbrev d (p : ℕ) (jet : ℕ → ZMod (p^2)) (i : ℕ) : ZMod (p^2) :=
  jet i*(i:ZMod (p^2))⁻¹-(rawC i:ZMod (p^2))*((i:ZMod (p^2))⁻¹)^2
abbrev raw (p K i : ℕ) : ZMod (p^2) := -(K:ZMod (p^2))*(i:ZMod (p^2))^2*aperyZetaTwo i

private theorem p_square_zero (p : ℕ) : (p:ZMod (p^2))^2=0 := by rw [←Nat.cast_pow,ZMod.natCast_self]

private theorem unit_index {p j : ℕ} (hp : Nat.Prime p) (hj : ¬ p ∣ j) : IsUnit (j:ZMod (p^2)) :=
  (ZMod.isUnit_natCast_iff_not_dvd_pow hp (by decide : 0 < 2)).mpr hj

private theorem nondiv {p i : ℕ} (hi : 0 < i) (hip : i < p) (t : ℕ) : ¬p ∣ p*t+i := by
  intro h
  exact Nat.not_dvd_of_pos_of_lt hi hip ((Nat.dvd_add_iff_right (dvd_mul_right p t)).mpr h)

theorem coeffF_unit {p j : ℕ} [pp : Fact p.Prime] (hj : ¬p ∣ j) :
    coeff j (defect p pp.out) * (j:ℚ)=rawC j := by
  have hj0 : j≠0 := by rintro rfl; simp at hj
  rw [defect,coeff_mk,map_sub,coeff_expand_of_not_dvd _ _ _ hj,sub_zero,source,coeff_mk,
    if_neg hj0,div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr hj0)]

theorem modF_unit {p j : ℕ} [pp : Fact p.Prime] (hp7 : 7≤p) (hj : ¬p ∣ j) :
    modF hp7 j*(j:ZMod (p^2))=rawC j := by
  have hz : liftF hp7 j*(j:ℤ_[p])=rawC j := by
    apply PadicInt.ext
    rw [PadicInt.coe_mul,PadicInt.coe_natCast,PadicInt.coe_natCast]
    change ((coeff j (defect p pp.out):ℚ):ℚ_[p])*(j:ℚ_[p])=(rawC j:ℚ_[p])
    simpa only [Rat.cast_mul,Rat.cast_natCast] using congrArg (fun q : ℚ => (q:ℚ_[p])) (coeffF_unit hj)
  simpa only [map_mul,map_natCast,modF] using congrArg (PadicInt.toZModPow 2) hz

/-- Dividing a translated raw digit by the full index produces the jet of c/i. -/
theorem f_digit {p : ℕ} [pp : Fact p.Prime] (hp7 : 7≤p) (jet : ℕ → ZMod (p^2))
    (hc : ∀ t i, 0 < i → i < p → (rawC (p*t+i):ZMod (p^2)) =
      B p t * ((rawC i:ZMod (p^2))+(p:ZMod (p^2))*(t:ZMod (p^2))*jet i))
    (t i : ℕ) (hi : 0 < i) (hip : i < p) : modF hp7 (p*t+i)=
      B p t*(a p i+(p:ZMod (p^2))*(t:ZMod (p^2))*d p jet i) := by
  let R := ZMod (p^2)
  have hj := nondiv hi hip t
  apply (unit_index pp.out hj).mul_right_cancel
  rw [modF_unit hp7 hj,hc t i hi hip,Nat.cast_add,Nat.cast_mul]
  have hui := ZMod.mul_inv_of_unit (i:ZMod (p^2)) (unit_index pp.out (Nat.not_dvd_of_pos_of_lt hi hip))
  unfold a d
  calc
    _ = B p t * ((rawC i : R)+(p:R)*(t:R)*jet i) := rfl
    _ = _ := by
      linear_combination (norm := (ring_nf; first | assumption | rfl | skip))
        -B p t*((rawC i:R)+(p:R)*(t:R)*jet i - (rawC i:R)*(p:R)*(t:R)*(i:R)⁻¹)*hui
        + B p t*(t:R)^2*((rawC i:R)*((i:R)⁻¹)^2-jet i*(i:R)⁻¹)*p_square_zero p

theorem apery_lucas {p : ℕ} [pp : Fact p.Prime] (t i : ℕ) (hi : i < p) :
    aperyZetaTwo (p*t+i) ≡ aperyZetaTwo t*aperyZetaTwo i [MOD p] := by
  have hb (k : ℕ) : A362728.rowSum k k = aperyZetaTwo k := by
    simp [A362728.rowSum,A362728.kernel,aperyZetaTwo,sq]
  rw [Nat.add_comm,Nat.mul_comm (aperyZetaTwo t),←hb,←hb,←hb]
  exact A362728.rowSum_lucas hi hi t t

theorem weight_modEq {p a b : ℕ} (h : a ≡ b [MOD p]) :
    (p:ZMod (p^2))*(a:ZMod (p^2))=(p:ZMod (p^2))*(b:ZMod (p^2)) := by
  rw [←Nat.cast_mul,←Nat.cast_mul,ZMod.natCast_eq_natCast_iff]
  simpa only [sq] using h.mul_left' p

theorem B0 {p : ℕ} [pp : Fact p.Prime] (k : ℕ) : aperyZetaTwo (p*k) ≡ aperyZetaTwo k [MOD p] := by
  have h := apery_lucas k 0 pp.out.pos
  simpa [aperyZetaTwo] using h

theorem B_lucas {p : ℕ} [pp : Fact p.Prime] (t i : ℕ) (hi : i < p) :
    (p:ZMod (p^2))*B p (p*t+i)=(p:ZMod (p^2))*(B p t*B p i) := by
  have h := (B0 (p:=p) (p*t+i)).trans ((apery_lucas t i hi).trans ((B0 t).mul (B0 i)).symm)
  simpa only [B,Nat.cast_mul] using weight_modEq h

private theorem liftG_eq {p j : ℕ} [pp : Fact p.Prime] (hp7 : 7≤p) (hj : 0 < j) :
    (p:ℤ_[p])^3*j*liftG hp7 j = (rawC (p*j):ℤ_[p])-rawC j := by
  have hpj := Nat.mul_pos pp.out.pos hj
  have hq : (p:ℚ)^3*j*(coeff (p*j) (defect p pp.out)/(p:ℚ)^2)=
      (rawC (p*j):ℚ)-rawC j := by
    rw [defect,coeff_mk,map_sub,coeff_expand_mul,source,coeff_mk,coeff_mk,
      if_neg hpj.ne',if_neg hj.ne',Nat.cast_mul]
    have hp0 : (p:ℚ)≠0 := Nat.cast_ne_zero.mpr pp.out.ne_zero
    have hj0 : (j:ℚ)≠0 := Nat.cast_ne_zero.mpr hj.ne'
    unfold rawC
    field_simp
  apply PadicInt.ext
  simp only [PadicInt.coe_mul,PadicInt.coe_pow,PadicInt.coe_natCast,PadicInt.coe_sub]
  change (p:ℚ_[p])^3*j*((coeff (p*j) (defect p pp.out)/(p:ℚ)^2:ℚ):ℚ_[p]) = _
  simpa only [Rat.cast_mul,Rat.cast_div,Rat.cast_pow,Rat.cast_natCast,Rat.cast_sub] using
    congrArg (fun v : ℚ => (v:ℚ_[p])) hq

private theorem weighted_g {p j : ℕ} [pp : Fact p.Prime] (hp7 : 7≤p) (hj : 0 < j)
    (hnd : ¬p ∣ j) (K : ℕ)
    (hr : (rawC (p*j):ZMod (p^4))-rawC j=-(p:ZMod (p^4))^3*(K:ZMod (p^4))*
      (j:ZMod (p^4))^3*aperyZetaTwo j) :
    (p:ZMod (p^2))*modG hp7 j=(p:ZMod (p^2))*(-(K:ZMod (p^2))*(j:ZMod (p^2))^2*aperyZetaTwo j) := by
  let z : ℤ := rawC (p*j)- (rawC j:ℤ)+(p:ℤ)^3*K*j^3*aperyZetaTwo j
  have hz0 : (z:ZMod (p^4))=0 := by
    dsimp [z]
    push_cast
    linear_combination hr
  obtain ⟨w,hw⟩ := (CharP.intCast_eq_zero_iff (ZMod (p^4)) (p^4) z).mp hz0
  have hw' : (rawC (p*j):ℤ_[p])-rawC j+(p:ℤ_[p])^3*K*j^3*aperyZetaTwo j=(p:ℤ_[p])^4*w := by
    have hc := congrArg (fun v : ℤ => (v:ℤ_[p])) hw
    dsimp [z] at hc
    push_cast at hc
    exact hc
  have hG := liftG_eq hp7 hj
  have hlow : (j:ℤ_[p])*(liftG hp7 j+(K:ℤ_[p])*j^2*aperyZetaTwo j)=(p:ℤ_[p])*w := by
    apply mul_left_cancel₀ (pow_ne_zero 3 (Nat.cast_ne_zero.mpr pp.out.ne_zero : (p:ℤ_[p])≠0))
    linear_combination hw'+hG
  have hm := congrArg (PadicInt.toZModPow 2) hlow
  simp only [map_add,map_mul,map_natCast,map_intCast,map_pow] at hm
  apply (unit_index pp.out hnd).mul_left_cancel
  change _ * (_ * (PadicInt.toZModPow 2) (liftG hp7 j)) = _
  linear_combination (p:ZMod (p^2))*hm+(w:ZMod (p^2))*p_square_zero p

/-- The first raw error of a cubic lift gives the opposite-digit coefficients
in the mixed term. Its statement uses just an ordinary integer lift of K. -/
theorem g_digit {p : ℕ} [pp : Fact p.Prime] (hp7 : 7≤p) (K : ℕ)
    (hr : ∀ j : ℕ, 0 < j → ¬p ∣ j → (rawC (p*j):ZMod (p^4))-rawC j=
      -(p:ZMod (p^4))^3*(K:ZMod (p^4))*(j:ZMod (p^4))^3*aperyZetaTwo j)
    (t i : ℕ) (hi : 0 < i) (hip : i < p) :
    (p:ZMod (p^2))*modG hp7 (p*t+i)=(p:ZMod (p^2))*(B p t*raw p K i) := by
  have hj := nondiv hi hip t
  have hpos : 0 < p*t+i := by omega
  rw [weighted_g hp7 hpos hj K (hr _ hpos hj)]
  have hB : (p:ZMod (p^2))*(aperyZetaTwo (p*t+i):ZMod (p^2))=
      (p:ZMod (p^2))*(B p t*(aperyZetaTwo i:ZMod (p^2))) := by
    have h := (apery_lucas t i hip).trans ((B0 (p:=p) t).symm.mul_right (aperyZetaTwo i))
    simpa only [B,Nat.cast_mul] using weight_modEq h
  unfold raw
  rw [Nat.cast_add,Nat.cast_mul]
  linear_combination (norm := ring_nf) -(K:ZMod (p^2))*(i:ZMod (p^2))^2*hB -
    (K:ZMod (p^2))*(t:ZMod (p^2))*aperyZetaTwo (p*t+i)*
      ((t:ZMod (p^2))*(p:ZMod (p^2))+2*(i:ZMod (p^2)))*p_square_zero p

theorem q_exists {p : ℕ} [pp : Fact p.Prime] (hp7 : 7≤p) :
    ∃ q : ZMod (p^2), Blocks.unitPair p (a p) (a p)=(p:ZMod (p^2))*q := by
  let F := defect p pp.out
  let W : ℤ_[p] := Blocks.conv p (liftF hp7) (liftF hp7)
  have f0 : coeff 0 F=0 := by rw [coeff_zero_eq_constantCoeff_apply,defect_zero]
  have hcast : (W:ℚ_[p])=((coeff p (F^2):ℚ):ℚ_[p]) := by
    rw [pow_two F,coeff_conv F F p f0]
    change (PadicInt.Coe.ringHom (p:=p)) W=(Rat.castHom ℚ_[p]) _
    simp only [W,map_conv]
    rfl
  have hn : ‖W‖≤(p:ℝ)^(-(1:ℕ):ℤ) := by
    rw [PadicInt.norm_def,hcast,Padic.eq_padicNorm]
    have h := square_section_bound hp7 1
    rw [coeff_sectionZero,mul_one] at h
    simpa only [Rat.cast_zpow,Rat.cast_natCast] using (Rat.cast_le (K:=ℝ)).mpr h
  have hd : (p:ℤ_[p])∣W := by
    simpa only [pow_one,Ideal.mem_span_singleton] using (PadicInt.norm_le_pow_iff_mem_span_pow W 1).mp hn
  obtain ⟨v,hv⟩ := hd
  have hs (i : ℕ) (hi : 0 < i) (hip : i < p) : modF hp7 i=a p i := by
    have hnd := Nat.not_dvd_of_pos_of_lt hi hip
    rw [a,←modF_unit hp7 hnd,mul_assoc,ZMod.mul_inv_of_unit _ (unit_index pp.out hnd),mul_one]
  have hu : Blocks.conv p (modF hp7) (modF hp7)=Blocks.unitPair p (a p) (a p) := by
    have h := Blocks.decompose p 1 pp.out.pos (modF hp7) (modF hp7) (modF_zero hp7)
    simp only [mul_one,Finset.sum_range_one,mul_zero,zero_add,Nat.sub_self,Nat.zero_sub] at h
    rw [h]
    apply Blocks.pair_congr <;> intro i hi <;> exact hs (i+1) (by omega) (by omega)
  refine ⟨PadicInt.toZModPow 2 v,?_⟩
  rw [←hu]
  calc
    _ = PadicInt.toZModPow 2 W := by dsimp only [W]; rw [map_conv]; rfl
    _ = _ := by rw [hv,map_mul,map_natCast]

theorem divide_five {p : ℕ} [pp : Fact p.Prime] (hp7 : 7≤p) (h : ℕ → ZMod (p^2))
    (hc : ∀ t i, 0 < i → i < p → 5*(rawC (p*t+i):ZMod (p^2)) =
      B p t * (5*(rawC i:ZMod (p^2))+((p*t:ℕ):ZMod (p^2))*h i))
    (t i : ℕ) (hi : 0 < i) (hip : i < p) : (rawC (p*t+i):ZMod (p^2))=
      B p t*((rawC i:ZMod (p^2))+(p:ZMod (p^2))*(t:ZMod (p^2))*((5:ZMod (p^2))⁻¹*h i)) := by
  have h5 : IsUnit (5:ZMod (p^2)) := unit_index (j:=5) pp.out (Nat.not_dvd_of_pos_of_lt (by decide) (by omega))
  have hc' := hc t i hi hip
  rw [Nat.cast_mul] at hc'
  apply h5.mul_left_cancel
  linear_combination hc' - B p t*(p:ZMod (p^2))*(t:ZMod (p^2))*h i*(ZMod.mul_inv_of_unit _ h5)

abbrev signedWeight (p i : ℕ) : ZMod (p^2) := (-1:ZMod (p^2))^(i-1)*
  (2*(aperyZetaTwo i:ZMod (p^2))-aperyZetaTwo (i-1))*
  ((aperyZetaTwo i:ZMod (p^2))+2*aperyZetaTwo (i-1))*((i:ZMod (p^2))⁻¹)^2

theorem five_raw {R : Type*} [CommRing R] {i : ℕ} (hi : 0 < i) :
    5*(rawC i:R)=2*(aperyZetaTwo i:R)-aperyZetaTwo (i-1) := by
  have h := congrArg (fun k : ℕ => (k:R)) (five_mul_a108628 (i-1))
  rw [show i-1+1=i by omega] at h
  push_cast at h
  unfold rawC
  linear_combination h

private theorem opposite_inverse {p i : ℕ} [pp : Fact p.Prime] (hi : 0 < i) (hip : i < p) :
    ((p-i:ℕ):ZMod (p^2))⁻¹ = -(i:ZMod (p^2))⁻¹-(p:ZMod (p^2))*((i:ZMod (p^2))⁻¹)^2 := by
  rw [Nat.cast_sub hip.le]
  apply ZMod.inv_eq_of_mul_eq_one
  have hu := ZMod.mul_inv_of_unit (i:ZMod (p^2)) (unit_index pp.out (Nat.not_dvd_of_pos_of_lt hi hip))
  linear_combination (1+(p:ZMod (p^2))*(i:ZMod (p^2))⁻¹)*hu-((i:ZMod (p^2))⁻¹)^2*p_square_zero p

private theorem opposite_digit {p i : ℕ} [pp : Fact p.Prime] (hi : 0 < i) (hip : i < p)
    (jet : ℕ → ZMod (p^2)) :
    a p (p-i)-(p:ZMod (p^2))*d p jet (p-i)=
      -((rawC (p-i):ZMod (p^2))-(p:ZMod (p^2))*jet (p-i))*(i:ZMod (p^2))⁻¹ := by
  unfold a d
  rw [opposite_inverse hi hip]
  have h2 := p_square_zero p
  have h3 : (p:ZMod (p^2))^3=0 := by rw [show (p:ZMod (p^2))^3=(p:ZMod (p^2))^2*p by ring,h2,zero_mul]
  ring_nf
  simp [h2,h3]

/-- The first-order denominator term converts exactly to the reflected
terminating deformation, including its sign. -/
theorem square_signed {p : ℕ} [pp : Fact p.Prime] (jet : ℕ → ZMod (p^2))
    (hrev : ∀ i : ℕ, 0 < i → i < p → 5*((rawC (p-i):ZMod (p^2))-(p:ZMod (p^2))*jet (p-i))=
      (-1:ZMod (p^2))^(i-1)*((aperyZetaTwo i:ZMod (p^2))+2*(aperyZetaTwo (i-1):ZMod (p^2)))) :
    25*(Blocks.unitPair p (a p) (a p)-(p:ZMod (p^2))*Blocks.unitPair p (a p) (d p jet))=
      -(∑ j ∈ Finset.range (p-1),signedWeight p (j+1)) := by
  unfold Blocks.unitPair Blocks.pair
  rw [Finset.mul_sum,←Finset.sum_sub_distrib,Finset.mul_sum,←Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro j hj
  let i := j+1
  have hjp := Finset.mem_range.mp hj
  have hi : 0 < i := Nat.succ_pos j
  have hip : i < p := by dsimp [i]; omega
  dsimp only
  rw [show p-1-1-j+1=p-i by dsimp [i]; omega]
  change 25*(a p i*a p (p-i)-(p:ZMod (p^2))*(a p i*d p jet (p-i)))= -signedWeight p i
  rw [mul_left_comm (p:ZMod (p^2)) (a p i),←mul_sub,opposite_digit hi hip]
  calc
    _ = -((5*(rawC i:ZMod (p^2)))*(5*((rawC (p-i):ZMod (p^2))-(p:ZMod (p^2))*jet (p-i))))*
        ((i:ZMod (p^2))⁻¹)^2 := by unfold a; ring
    _ = _ := by rw [five_raw hi,hrev i hi hip]; unfold signedWeight; ring

theorem square_signed_rows {p : ℕ} [pp : Fact p.Prime] (hp7 : 7≤p) (D : ℕ → ZMod (p^2))
    (hrev : ∀ i : ℕ, 0 < i → i < p →
      2*((aperyZetaTwo (p-i):ZMod (p^2)) + (-(p:ZMod (p^2)))*D (p-i)) -
        ((aperyZetaTwo (p-i-1):ZMod (p^2)) + (-(p:ZMod (p^2)))*D (p-i-1)) =
          (-1:ZMod (p^2))^(i-1)*((aperyZetaTwo i:ZMod (p^2))+2*(aperyZetaTwo (i-1):ZMod (p^2)))) :
    25*(Blocks.unitPair p (a p) (a p)-(p:ZMod (p^2))*
      Blocks.unitPair p (a p) (d p (fun i => (5:ZMod (p^2))⁻¹*(2*D i-D (i-1)))))=
      -(∑ j ∈ Finset.range (p-1),signedWeight p (j+1)) := by
  apply square_signed
  intro i hi hip
  have h5 := ZMod.mul_inv_of_unit (5:ZMod (p^2)) (unit_index (j:=5) pp.out
    (Nat.not_dvd_of_pos_of_lt (by decide) (by omega)))
  linear_combination hrev i hi hip + five_raw (R:=ZMod (p^2)) (show 0 < p-i by omega) -
    (p:ZMod (p^2))*(2*D (p-i)-D (p-i-1))*h5

end A362728.HeightTwo.Bridge

end

/- heighttwo.HarmonicAlgebra -/
section

open Finset
namespace A362728.HeightTwo.HarmonicLift
namespace HarmonicAlgebraHelpers
end HarmonicAlgebraHelpers
open HarmonicAlgebraHelpers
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

private theorem HarmonicAlgebraHelpers.binom_change (u : ℕ → R) (n : ℕ) (hu : ∀ i<n+1, ((i:R)+1)*u i=1) :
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

theorem signed_prefix (z : R) (hz : z^4=0) (u P : ℕ → R) (n : ℕ) (h0 : P 0=1)
    (hr : ∀ i<n, P (i+1)=P i*(1-z*u i)) :
    z*P n = z-z^2*h u n+z^3*e2 u n := by
  induction n with
  | zero => simp [h0,h,e2]
  | succ n ih =>
    rw [hr n (by omega),←mul_assoc,ih (fun i hi => hr i (by omega))]
    rw [show h u (n+1)=h u n+u n from sum_range_succ _ _,
      show e2 u (n+1)=e2 u n+u n*h u n from sum_range_succ _ _]
    linear_combination -u n*e2 u n*hz

theorem expanded_transform (z : R) (hz : z^4=0) (u P : ℕ → R) (n : ℕ)
    (h0 : P 0=1) (hr : ∀ i<n, P (i+1)=P i*(1-z*u i))
    (ht : (∑ i ∈ range n, -P (i+1)*u i)=h u n) :
    2*z*h u n=z^2*(e2 u n+S u 2 n)-z^3*(e3 u n+b u n) := by
  have t (i : ℕ) (hi : i<n) : z*(-P (i+1)*u i) =
      -z*u i + z^2*(u i*h u i+(u i)^2) - z^3*(u i*e2 u i+(u i)^2*h u i) := by
    have e := signed_prefix z hz u P (i+1) h0 (fun j hj => hr j (by omega))
    rw [show h u (i+1)=h u i+u i from sum_range_succ _ _,
      show e2 u (i+1)=e2 u i+u i*h u i from sum_range_succ _ _] at e
    linear_combination -u i*e
  have eqn := sum_congr rfl (fun i hi => t i (mem_range.mp hi))
  rw [←mul_sum,ht,sum_sub_distrib,sum_add_distrib,←mul_sum,←mul_sum,←mul_sum,
    sum_add_distrib,sum_add_distrib] at eqn
  change z*h u n = -z*h u n + z^2*(e2 u n+S u 2 n)-z^3*(e3 u n+b u n) at eqn
  linear_combination eqn

end A362728.HeightTwo.HarmonicLift

end

/- heighttwo.HarmonicLift -/
section

open Finset
namespace A362728.HeightTwo.HarmonicLift
namespace HarmonicLiftHelpers
end HarmonicLiftHelpers
open HarmonicLiftHelpers

abbrev R4 (p : ℕ) := ZMod (p^4)
def U (p i : ℕ) : R4 p := ((i:R4 p)+1)⁻¹

theorem nat_unit {p : ℕ} (hp : p.Prime) {j : ℕ} (hj : 0<j) (hlt : j<p) :
    IsUnit (j:R4 p) := (ZMod.isUnit_natCast_iff_not_dvd_pow hp (by decide : 0<4)).mpr
      (Nat.not_dvd_of_pos_of_lt hj hlt)

theorem U_inv {p : ℕ} (hp : p.Prime) (i : ℕ) (hi : i<p-1) :
    ((i:R4 p)+1)*U p i=1 := by
  have hu := nat_unit hp (Nat.succ_pos i) (show i+1<p by omega)
  simpa only [Nat.cast_succ,U] using ZMod.mul_inv_of_unit _ hu

private theorem HarmonicLiftHelpers.pairing {R : Type*} [CommRing R] (z u v : R) (hz : z^4=0)
    (e : u+v=z*u*v) : z*v = -z*u-z^2*u^2-z^3*u^3 ∧ z^3*v^3 = -z^3*u^3 := by
  constructor
  · linear_combination (z+z^2*u+z^3*u^2)*e + u^3*v*hz
  · linear_combination z^3*(u^2-u*v+v^2)*e + u*v*(u^2-u*v+v^2)*hz

theorem harmonic_data {p : ℕ} [Fact p.Prime] (hp7 : 7≤p) :
    (p:R4 p)^3*S (U p) 3 (p-1)=0 ∧
    3*(p:R4 p)^2*S (U p) 2 (p-1)=2*(p:R4 p)^3*b (U p) (p-1) ∧
    3*(p:R4 p)*h (U p) (p-1) = -(p:R4 p)^3*b (U p) (p-1) ∧
    2*(p:R4 p)^2*e2 (U p) (p-1)= -(p:R4 p)^2*S (U p) 2 (p-1) ∧
    (p:R4 p)^3*e3 (U p) (p-1)=0 := by
  let z : R4 p := p
  let n := p-1
  let u := U p
  have hz : z^4=0 := by dsimp [z]; rw [←Nat.cast_pow]; exact ZMod.natCast_self _
  have hu (i : ℕ) (hi : i<n) := U_inv (Fact.out : p.Prime) i hi
  have hu2 : IsUnit (2:R4 p) := nat_unit (Fact.out : p.Prime) (by decide : 0<2) (by omega : 2<p)
  have hu6 : IsUnit (6:R4 p) := nat_unit (Fact.out : p.Prime) (by decide : 0<6) (by omega : 6<p)
  have pairs (i : ℕ) (hi : i<n) :
      z*u (n-1-i)= -z*u i-z^2*(u i)^2-z^3*(u i)^3 ∧
      z^3*(u (n-1-i))^3= -z^3*(u i)^3 := by
    have a : ((i:R4 p)+1)*u i=1 := hu i hi
    have b' := hu (n-1-i) (by dsimp [n] at *; omega)
    have cx : ((n-1-i:ℕ):R4 p)+1 = z-((i:R4 p)+1) := by
      dsimp only [n,z]; dsimp only [n] at hi
      rw [Nat.cast_sub (by omega : i≤p-1-1),Nat.cast_sub (by omega : 1≤p-1),
        Nat.cast_sub (by omega : 1≤p),Nat.cast_one]
      ring
    rw [cx] at b'
    apply pairing z _ _ hz
    change (z-((i:R4 p)+1))*u (n-1-i)=1 at b'
    linear_combination -u i*b' - u (n-1-i)*a
  have sr := sum_congr rfl (fun i hi => (pairs i (mem_range.mp hi)).2)
  have pr := sum_congr rfl (fun i hi => (pairs i (mem_range.mp hi)).1)
  simp only [←mul_sum, sum_sub_distrib] at sr pr
  rw [sum_range_reflect (fun i => (u i)^3) n] at sr
  rw [sum_range_reflect u n] at pr
  change z^3*S u 3 n= -z^3*S u 3 n at sr
  change z*h u n= -z*h u n-z^2*S u 2 n-z^3*S u 3 n at pr
  have s3 : z^3*S u 3 n=0 := by
    apply hu2.mul_left_cancel
    rw [mul_zero]
    linear_combination sr
  have pr' : 2*z*h u n = -z^2*S u 2 n := by linear_combination pr-s3
  let P (i : ℕ) : R4 p := (-1)^i*(n.choose i:R4 p)
  have step (i : ℕ) (hi : i<n) : P (i+1)=P i*(1-z*u i) := by
    have a := congrArg (fun j : ℕ => (j:R4 p)) (Nat.choose_succ_right_eq n i)
    push_cast [Nat.cast_sub (Nat.le_of_lt hi)] at a
    have hn : (n:R4 p)=z-1 := by simp [n,z,Nat.cast_sub (by omega : 1≤p)]
    rw [hn] at a
    have un : ((i:R4 p)+1)*u i=1 := hu i hi
    simp only [P,pow_succ]
    linear_combination -(-1:R4 p)^i*u i*a + (-1:R4 p)^i*(((n.choose i:R4 p))+((n.choose (i+1):R4 p)))*un
  have tr := harmonic_transform u n (fun i hi => hu i hi)
  have ht : (∑ i ∈ range n, -P (i+1)*u i)=h u n := by
    simpa only [P,pow_succ,mul_neg_one,neg_mul,neg_neg] using tr
  have tx := expanded_transform z hz u P n (by simp [P]) step ht
  obtain ⟨n2,n3⟩ := newton u n
  have prod0 : z^3*h u n*S u 2 n = 0 := by
    apply hu2.mul_left_cancel
    rw [mul_zero]
    linear_combination z^2*S u 2 n*pr' - (S u 2 n)^2*hz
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
    linear_combination -2*tx+2*pr'-en2+2*en3
  refine ⟨s3,res,?_,en2,en3⟩
  change 3*z*h u n = -z^3*b u n
  apply hu2.mul_left_cancel
  linear_combination 3*pr'-res

end A362728.HeightTwo.HarmonicLift

end

/- heighttwo.AdjacentBoundary -/
section

open Finset
namespace A362728.HeightTwo.HarmonicLift
namespace AdjacentBoundaryHelpers
end AdjacentBoundaryHelpers
open AdjacentBoundaryHelpers

private theorem AdjacentBoundaryHelpers.boundary_algebra {R : Type*} [CommRing R] (z : R) (u C V : ℕ → R)
    (n : ℕ) (hz : z^4=0) (hc0 : C 0=1) (hv0 : V 0=1)
    (hc : ∀ i<n, C (i+1)=C i*(1+z*u i))
    (hv : ∀ i<n, V (i+1)=V i*(1-z*u i)^2*(1+z*u i))
    (hend : V n=C n) :
    2*C n-2 + (∑ i ∈ range n, V i*((z*u i)^2*(1+z*u i)+(z*u i)*(1-z*u i)^2)) =
      z*h u n+z^2*e2 u n+z^3*e3 u n - 2*z^2*S u 2 n + 2*z^3*b u n+3*z^3*S u 3 n := by
  have cp (i : ℕ) (hi : i≤n) :
      C i=1+z*h u i+z^2*e2 u i+z^3*e3 u i := by
    induction i with
    | zero => simp [hc0,h,e2,e3]
    | succ i ih =>
      rw [hc i (by omega),ih (by omega),show h u (i+1)=h u i+u i from sum_range_succ _ _,
        show e2 u (i+1)=e2 u i+u i*h u i from sum_range_succ _ _,
        show e3 u (i+1)=e3 u i+u i*e2 u i from sum_range_succ _ _]
      linear_combination u i*e3 u i*hz
  have vp (i : ℕ) (hi : i≤n) : z^2*V i=z^2-z^3*h u i := by
    induction i with
    | zero => simp [hv0,h]
    | succ i ih =>
      have eqn := ih (by omega)
      rw [hv i (by omega),show h u (i+1)=h u i+u i from sum_range_succ _ _]
      linear_combination ((1-z*u i)^2*(1+z*u i))*eqn +
        (-(u i)^2 + h u i*u i + z*(u i)^3 + z*h u i*(u i)^2-z^2*h u i*(u i)^3)*hz
  have row (i : ℕ) (hi : i<n) :
      V i*((z*u i)^2*(1+z*u i)+(z*u i)*(1-z*u i)^2) =
        (V i - V (i+1)) - 2*z^2*(u i)^2 + 2*z^3*((u i)^2*h u i)+3*z^3*(u i)^3 := by
    rw [hv i hi]
    linear_combination (-2*(u i)^2+3*z*(u i)^3)*vp i (by omega) -
      3*(u i)^3*h u i*hz
  have sums := sum_congr rfl (fun i hi => row i (mem_range.mp hi))
  have tel : (∑ i ∈ range n, (V i-V (i+1)))=V 0-V n := by
    have t := sum_range_sub V n
    rw [sum_sub_distrib] at t ⊢
    linear_combination -t
  rw [sums,sum_add_distrib,sum_add_distrib,sum_sub_distrib,tel,hv0,hend,
    ←mul_sum,←mul_sum,←mul_sum,cp n le_rfl]
  unfold S b
  ring

private lemma AdjacentBoundaryHelpers.kup {R : Type*} [CommRing R] (p i : ℕ) (v : R) (hv : ((i:R)+1)*v=1) :
    ((p+(i+1)).choose (i+1) : R)=((p+i).choose i:R)*(1+(p:R)*v) := by
  have a := congrArg (fun n : ℕ => (n:R)) (Nat.add_one_mul_choose_eq (p+i) i)
  push_cast at a
  rw [show p+(i+1)=p+i+1 by omega]
  linear_combination -v*a + (((p+i).choose i:R)-((p+i+1).choose (i+1):R))*hv

theorem sum_adjacent {p : ℕ} [Fact p.Prime] (hp7 : 7≤p) :
    (aperyZetaTwo p:R4 p)+(aperyZetaTwo (p-1):R4 p)=4 := by
  let n := p-1
  let z : R4 p := p
  let u := U p
  let A (i : ℕ) : R4 p := n.choose i
  let C (i : ℕ) : R4 p := (p+i).choose i
  let V (i : ℕ) := (A i)^2*C i
  have nz : n+1=p := by dsimp [n]; omega
  have cz : (n:R4 p)=z-1 := by simp [n,z,Nat.cast_sub (by omega : 1≤p)]
  have hz : z^4=0 := by dsimp [z]; rw [←Nat.cast_pow]; exact ZMod.natCast_self _
  have hu (i : ℕ) (hi : i<n) : ((i:R4 p)+1)*u i=1 := U_inv Fact.out i hi
  have hc (i : ℕ) (hi : i<n) : C (i+1)=C i*(1+z*u i) := kup p i _ (hu i hi)
  have ha (i : ℕ) (hi : i<n) : A (i+1)= A i*(z*u i-1) := by
    have a := congrArg (fun j : ℕ => (j:R4 p)) (Nat.choose_succ_right_eq n i)
    push_cast [Nat.cast_sub (Nat.le_of_lt hi)] at a
    rw [cz] at a
    dsimp only [A]
    linear_combination u i*a - ((n.choose i:R4 p)+ (n.choose (i+1):R4 p))*hu i hi
  have hv (i : ℕ) (hi : i<n) : V (i+1)=V i*(1-z*u i)^2*(1+z*u i) := by
    simp only [V,hc i hi,ha i hi]; ring
  have vz : V n=C n := by simp [V,A]
  have iz : V 0=1 := by simp [V,A,C]
  have terms (i : ℕ) (hi : i<n) :
      (p.choose (i+1):R4 p)^2 * ((p+(i+1)).choose (i+1):R4 p) +
      (n.choose (i+1):R4 p)^2 * ((n+(i+1)).choose (i+1):R4 p) =
      V i*((z*u i)^2*(1+z*u i)+(z*u i)*(1-z*u i)^2) := by
    have s : (p.choose (i+1):R4 p)=z*u i*A i := by
      have eqn := congrArg (fun j : ℕ => (j:R4 p)) (Nat.add_one_mul_choose_eq n i)
      rw [nz] at eqn
      push_cast at eqn
      dsimp only [A,z]
      linear_combination -u i*eqn - (p.choose (i+1):R4 p)*hu i hi
    have t : ((n+(i+1)).choose (i+1):R4 p) = z*u i*C i := by
      have eqn := congrArg (fun j : ℕ => (j:R4 p)) (Nat.choose_succ_right_eq (p+i) i)
      rw [show p+i-i=p by omega] at eqn
      push_cast at eqn
      rw [show n+(i+1)=p+i by omega]
      dsimp only [C,z]
      linear_combination u i*eqn - ((p+i).choose (i+1):R4 p)*hu i hi
    change _^2*C (i+1) + (A (i+1))^2*_ = _
    rw [s,t,hc i hi,ha i hi]
    dsimp [V]; ring
  have last : ((p+p).choose p:R4 p) = 2*C n := by
    have eqn := Nat.choose_succ_succ (p+n) n
    change (p+n+1).choose (n+1)=(p+n).choose n + (p+n).choose (n+1) at eqn
    rw [nz,show p+n+1=p+p by omega] at eqn
    have sym : (p+n).choose p=(p+n).choose n := by
      have e := Nat.choose_symm (Nat.le_add_right p n)
      simpa only [Nat.add_sub_cancel_left] using e.symm
    rw [sym] at eqn
    dsimp [C]
    have v := congrArg (fun r : ℕ => (r:R4 p)) (show (p+p).choose p=2*(p+n).choose n by omega)
    simpa only [Nat.cast_mul,Nat.cast_ofNat] using v
  let F (m i : ℕ) := (m.choose i:R4 p)^2*((m+i).choose i:R4 p)
  have row (m : ℕ) : (aperyZetaTwo m:R4 p)=1+∑ i ∈ range m, F m (i+1) := by
    simp only [aperyZetaTwo,Nat.cast_sum,Nat.cast_mul,Nat.cast_pow]
    rw [sum_range_succ']
    simp [F,add_comm]
  have sum : (aperyZetaTwo p:R4 p)+(aperyZetaTwo n:R4 p) =
      2 + 2*C n + ∑ i ∈ range n, V i*((z*u i)^2*(1+z*u i)+(z*u i)*(1-z*u i)^2) := by
    rw [row,row,show range p=range (n+1) from congrArg range nz.symm,sum_range_succ]
    have v : F p (n+1)=2*C n := by rw [nz]; simp only [F,Nat.choose_self,Nat.cast_one,one_pow,one_mul,last]
    rw [v,←sum_congr rfl (fun i hi => terms i (mem_range.mp hi)),sum_add_distrib]
    dsimp only [F]; ring
  have bound := boundary_algebra z u C V n hz (by simp [C]) iz hc hv vz
  obtain ⟨h3,h2,h1,he2,he3⟩ := harmonic_data hp7
  change z^3*S u 3 n=0 at h3
  change 3*z^2*S u 2 n=2*z^3*b u n at h2
  change 3*z*h u n= -z^3*b u n at h1
  change 2*z^2*e2 u n= -z^2*S u 2 n at he2
  change z^3*e3 u n=0 at he3
  change (aperyZetaTwo p:R4 p)+(aperyZetaTwo n:R4 p)=4
  apply (nat_unit (Fact.out : p.Prime) (by decide : 0<6) (by omega : 6<p) : IsUnit (6:R4 p)).mul_left_cancel
  linear_combination 6*sum + 6*bound + 2*h1 + 3*he2 + 6*he3 - 5*h2 + 18*h3

end A362728.HeightTwo.HarmonicLift

end

/- heighttwo.Endpoint -/
section

open OMA.S_oeis_a362728
namespace A362728.HeightTwo.HarmonicLift

/-- The integer representative gives one common lift to all three moduli. -/
def kappa (p : ℕ) : ℕ := ((3:R4 p)⁻¹*b (U p) (p-1)).val

theorem adjacent_residue {p : ℕ} [Fact p.Prime] (hp : 7≤p)
    (hraw : (A108628 (p-1):R4 p)-1= -(p:R4 p)^3*
      ((3:R4 p)⁻¹*b (U p) (p-1))*3) :
    (p:ℤ)^4 ∣ ((aperyZetaTwo p:ℤ)+2*(aperyZetaTwo (p-1):ℤ)-5) -
      (p:ℤ)^2*(5*p*(kappa p:ℤ)) := by
  have h := hraw
  have hb := congrArg (fun n : ℕ => (n:R4 p)) (five_mul_a108628 (p-1))
  rw [show p-1+1=p by omega] at hb
  push_cast at hb
  have hk : (kappa p:R4 p)=(3:R4 p)⁻¹*b (U p) (p-1) := ZMod.natCast_zmod_val _
  have adj := sum_adjacent (p:=p) hp
  have hh : (aperyZetaTwo p:R4 p)+2*(aperyZetaTwo (p-1):R4 p)-5 =
      (p:R4 p)^2*(5*p*(kappa p:R4 p)) := by
    rw [hk]
    apply (nat_unit (Fact.out : p.Prime) (by decide : 0<3) (by omega : 3<p) :
      IsUnit (3:R4 p)).mul_left_cancel
    linear_combination hb + 5*adj - 5*h
  have hz : ((((aperyZetaTwo p:ℤ)+2*(aperyZetaTwo (p-1):ℤ)-5)-
      (p:ℤ)^2*(5*p*(kappa p:ℤ)):ℤ):R4 p)=0 := by push_cast; exact sub_eq_zero.mpr hh
  have hz' := (ZMod.intCast_zmod_eq_zero_iff_dvd _ (p^4)).mp hz
  exact_mod_cast hz'

theorem prev_two {p : ℕ} [Fact p.Prime] (hp : 7≤p)
    (hraw : (A108628 (p-1):R4 p)-1= -(p:R4 p)^3*
      ((3:R4 p)⁻¹*b (U p) (p-1))*3) : (aperyZetaTwo (p-1):ZMod (p^2))=1 := by
  let f := ZMod.castHom (pow_dvd_pow p (by decide : 2≤4)) (ZMod (p^2))
  have adj := congrArg f (sum_adjacent hp)
  have h := congrArg f hraw
  have z2 : (p:ZMod (p^2))^2=0 := by rw [←Nat.cast_pow,ZMod.natCast_self]
  simp only [map_add,map_natCast,map_ofNat] at adj
  simp only [map_sub,map_one,map_mul,map_neg,map_pow,map_natCast,pow_succ (p:ZMod (p^2)) 2,
    z2,zero_mul,neg_zero] at h
  have hb := congrArg (fun n : ℕ => (n:ZMod (p^2))) (five_mul_a108628 (p-1))
  rw [show p-1+1=p by omega] at hb
  push_cast at hb
  have u3 : IsUnit (3:ZMod (p^2)) := (ZMod.isUnit_natCast_iff_not_dvd_pow (Fact.out : p.Prime)
    (by decide : 0<2)).mpr (Nat.not_dvd_of_pos_of_lt (by decide : 0<3) (by omega : 3<p))
  apply u3.mul_left_cancel
  linear_combination hb + 2*adj - 5*h

end A362728.HeightTwo.HarmonicLift

end

/- heighttwo.RawPairing -/
section

open Finset
namespace A362728.HeightTwo

/-- Pairing the coefficient of the raw cubic error with its opposite digit
leaves the signed square sum of one Apéry block. -/
theorem raw_cubic_pairing {p : ℕ} [Fact p.Prime] (hp : 7 ≤ p) :
    10 * (∑ i ∈ range (p-1), ((i:ZMod p)+1) *
      Harmonic.raw p (i+1) * (aperyZetaTwo (p-1-i):ZMod p)) =
        -∑ i ∈ range p, (-1:ZMod p)^i * (aperyZetaTwo i:ZMod p)^2 := by
  let B (i : ℕ) : ZMod p := aperyZetaTwo i
  let f (i : ℕ) := ((i:ZMod p)+1)*B (i+1)*B (p-1-i)
  let g (i : ℕ) := ((i:ZMod p)+1)*B i*B (p-1-i)
  let h (i : ℕ) := B i*B (p-1-i)
  have fr (i : ℕ) (hi : i<p-1) : f (p-1-1-i) = -f i := by
    have ix : p-1-1-i+1=p-1-i := by omega
    have iy : p-1-(p-1-1-i)=i+1 := by omega
    have ic : ((p-1-1-i:ℕ):ZMod p)+1 = -((i:ZMod p)+1) := by
      rw [Nat.cast_sub (by omega : i ≤ p-1-1), Nat.cast_sub (by omega : 1 ≤ p-1),
        Nat.cast_sub (by omega : 1 ≤ p)]
      simp
      ring
    simp only [f,ix,iy,ic]
    ring
  have sumf : (∑ i ∈ range (p-1), f i) = 0 := by
    have e := Finset.sum_range_reflect f (p-1)
    have v : (∑ i ∈ range (p-1), f (p-1-1-i)) = -∑ i ∈ range (p-1), f i := by
      rw [←Finset.sum_neg_distrib]
      exact sum_congr rfl (fun i hi => fr i (mem_range.mp hi))
    rw [e] at v
    have u : (2:ZMod p) ≠ 0 := by
      change ((2:ℕ):ZMod p) ≠ 0
      exact fun h => Nat.not_dvd_of_pos_of_lt (by decide) (by omega) ((ZMod.natCast_eq_zero_iff _ _).mp h)
    apply (mul_eq_zero.mp (show (2:ZMod p) * (∑ i ∈ range (p-1), f i)=0 by
      linear_combination v)).resolve_left u
  have gr (i : ℕ) (hi : i<p) : g i + g (p-1-i)=h i := by
    have ix : p-1-(p-1-i)=i := by omega
    have ic : ((p-1-i:ℕ):ZMod p)+1 = -(i:ZMod p) := by
      rw [Nat.cast_sub (by omega : i ≤ p-1), Nat.cast_sub (by omega : 1 ≤ p)]
      simp
      ring
    simp only [g,h,ix,ic]
    ring
  have sumg : 2*(∑ i ∈ range (p-1), g i) = ∑ i ∈ range p, h i := by
    have e : (∑ i ∈ range p, (g i + g (p-1-i))) = ∑ i ∈ range p, h i :=
      sum_congr rfl (fun i hi => gr i (mem_range.mp hi))
    rw [sum_add_distrib, Finset.sum_range_reflect] at e
    have ge : (∑ i ∈ range p, g i) = ∑ i ∈ range (p-1), g i := by
      rw [show range p=range (p-1+1) from congrArg range (by omega), sum_range_succ]
      simp [g,Nat.cast_sub (by omega : 1 ≤ p)]
    rw [ge] at e
    linear_combination e
  have raw (i : ℕ) : 5*Harmonic.raw p (i+1)=2*B (i+1)-B i := by
    have e := congrArg (fun k : ℕ => (k:ZMod p)) (five_mul_a108628 i)
    push_cast at e
    dsimp [Harmonic.raw,B]
    linear_combination e
  have sums : 5*(∑ i ∈ range (p-1), ((i:ZMod p)+1)*Harmonic.raw p (i+1)*B (p-1-i)) =
      2*(∑ i ∈ range (p-1), f i) - ∑ i ∈ range (p-1), g i := by
    rw [mul_sum,mul_sum,←sum_sub_distrib]
    apply sum_congr rfl
    intro i _
    dsimp [f,g]
    linear_combination ((i:ZMod p)+1)*B (p-1-i)*raw i
  have reflected : (∑ i ∈ range p, h i) =
      ∑ i ∈ range p, (-1:ZMod p)^i*(aperyZetaTwo i:ZMod p)^2 := by
    apply sum_congr rfl
    intro i hi
    dsimp [h,B]
    rw [Reflection.apery_reflect i (mem_range.mp hi)]
    ring
  rw [←reflected,←sumg]
  change 10*(_ : ZMod p) = _
  rw [sumf] at sums
  linear_combination 2*sums

end A362728.HeightTwo

end

/- heighttwo.Scalar -/
section

open Finset OMA.S_oeis_a362728
namespace A362728.HeightTwo.Scalar

abbrev R (p : ℕ) := ZMod (p^2)
def proj (p : ℕ) : R p →+* ZMod p :=
  ZMod.castHom (dvd_pow_self p (by decide)) (ZMod p)

theorem lift_eq {p : ℕ} (x y : R p) (h : proj p x=proj p y) :
    (p:R p)*x=(p:R p)*y := by
  obtain ⟨a,rfl⟩ := ZMod.intCast_surjective x
  obtain ⟨b,rfl⟩ := ZMod.intCast_surjective y
  simp only [map_intCast] at h
  have hz : ((a-b:ℤ):ZMod p)=0 := by push_cast; exact sub_eq_zero.mpr h
  obtain ⟨v,hv⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hz
  apply sub_eq_zero.mp
  have e : ((p:ℤ)^2 : ℤ) ∣ (p:ℤ)*a-p*b := ⟨v,by linear_combination (p:ℤ)*hv⟩
  have hh := (ZMod.intCast_zmod_eq_zero_iff_dvd _ (p^2)).mpr (by exact_mod_cast e)
  push_cast at hh
  exact hh

def seed (i : ℕ) : ℕ := A108628 (i-1)
def B (p t : ℕ) : R p := aperyZetaTwo (p*t)
def a (p i : ℕ) : R p := (seed i:R p)*(i:R p)⁻¹
def raw (p : ℕ) (kappa : R p) (i : ℕ) : R p :=
  -kappa*(i:R p)^2*(aperyZetaTwo i:R p)
def pairs {S : Type*} [CommRing S] (m : ℕ) (f g : ℕ → S) :=
  ∑ i ∈ range m, f i*g (m-1-i)
def units {S : Type*} [CommRing S] (p : ℕ) (f g : ℕ → S) :=
  pairs (p-1) (fun i => f (i+1)) (fun i => g (i+1))

theorem B_reduce {p : ℕ} [Fact p.Prime] (i : ℕ) :
    proj p (B p i) = (aperyZetaTwo i:ZMod p) := by
  have h := rowSum_lucas (p:=p) (show 0<p from (Fact.out : p.Prime).pos)
    (show 0<p from (Fact.out : p.Prime).pos) i i
  have e (k : ℕ) : rowSum k k=aperyZetaTwo k := by simp [rowSum,A362728.kernel,aperyZetaTwo,sq]
  simp only [zero_add,e] at h
  have e0 : aperyZetaTwo 0=1 := by decide +kernel
  rw [e0,one_mul] at h
  simp only [B,map_natCast]
  exact (ZMod.natCast_eq_natCast_iff _ _ _).mpr h

theorem proj_inv {p : ℕ} [Fact p.Prime] {j : ℕ} (hj : 0<j) (hpj : j<p) :
    proj p (j:R p)⁻¹=(j:ZMod p)⁻¹ := by
  have u : IsUnit (j:R p) := (ZMod.isUnit_natCast_iff_not_dvd_pow (Fact.out : p.Prime)
    (by decide : 0<2)).mpr (Nat.not_dvd_of_pos_of_lt hj hpj)
  have v := congrArg (proj p) (ZMod.mul_inv_of_unit _ u)
  simp only [map_mul,map_natCast,map_one] at v
  exact eq_inv_of_mul_eq_one_left (by simpa only [mul_comm] using v)

/-- The mixed term in the kernel, with the outer-digit correlation retained. -/
theorem mixed {p : ℕ} [Fact p.Prime] (hp : 7≤p) (kappa : R p) :
    (p:R p)*(10*units p (a p) (raw p kappa)) =
      (p:R p)*(kappa*pairs p (B p) (B p)) := by
  apply lift_eq
  simp only [map_mul,map_ofNat]
  have pr := raw_cubic_pairing (p:=p) hp
  have ea : proj p (units p (a p) (raw p kappa)) =
      -(proj p kappa)*(∑ i ∈ range (p-1), ((i:ZMod p)+1)*Harmonic.raw p (i+1)*
          (aperyZetaTwo (p-1-i):ZMod p)) := by
    simp only [units,pairs,map_sum,map_mul,Finset.mul_sum]
    apply sum_congr rfl
    intro i hi
    have h := mem_range.mp hi
    have hi' : i+1<p := by omega
    have hsub : p-1-1-i+1=p-1-i := by omega
    have hcast : ((p-1-i:ℕ):ZMod p)= -((i:ZMod p)+1) := by
      rw [Nat.cast_sub (by omega : i≤p-1),Nat.cast_sub (by omega : 1≤p)]
      simp; ring
    have nz : ((i:ZMod p)+1) ≠ 0 := by
      rw [←Nat.cast_succ]; exact fun h => Nat.not_dvd_of_pos_of_lt (Nat.succ_pos _) hi'
        ((ZMod.natCast_eq_zero_iff _ _).mp h)
    rw [hsub]
    simp only [a,raw,map_mul,map_natCast,map_neg,map_pow]
    rw [proj_inv (Nat.succ_pos i) hi']
    simp only [Nat.cast_succ,hcast]
    change _ = -proj p kappa * (((i:ZMod p)+1)*(seed (i+1):ZMod p)*_)
    field_simp
  have eb : proj p (pairs p (B p) (B p)) =
      ∑ i ∈ range p, (-1:ZMod p)^i*(aperyZetaTwo i:ZMod p)^2 := by
    simp only [pairs,map_sum,map_mul,B_reduce]
    apply sum_congr rfl
    intro i hi
    rw [Reflection.apery_reflect i (mem_range.mp hi)]
    ring
  rw [ea,eb]
  linear_combination -(proj p kappa)*pr

theorem cancel {p : ℕ} [Fact p.Prime] (hp : 7≤p) (kappa q : R p) (d : ℕ → R p)
    (hw : units p (a p) (a p)=(p:R p)*q)
    (hm : 5*(units p (a p) (a p)-(p:R p)*units p (a p) d)= -(p:R p)*kappa) :
    (p:R p)*(2*units p (a p) (raw p kappa)+pairs p (B p) (B p)*(q-units p (a p) d))=0 := by
  have u5 : IsUnit (5:R p) := (ZMod.isUnit_natCast_iff_not_dvd_pow (Fact.out : p.Prime)
    (by decide : 0<2)).mpr (Nat.not_dvd_of_pos_of_lt (by decide : 0<5) (by omega : 5<p))
  apply u5.mul_left_cancel
  rw [mul_zero]
  linear_combination mixed hp kappa + pairs p (B p) (B p)*hm - 5*pairs p (B p) (B p)*hw

end A362728.HeightTwo.Scalar

end

/- heighttwo.lifting.RefinedBinomial -/
section

open Finset
namespace A362728.HeightTwo.Binomial
namespace RefinedBinomialHelpers
end RefinedBinomialHelpers
open RefinedBinomialHelpers

def block (p t : ℕ) : ℕ := ∏ r ∈ Ico 1 p, (p*t+r)
def freeFact (p m : ℕ) : ℕ := ∏ t ∈ range m, block p t

private lemma RefinedBinomialHelpers.fact_split (p m : ℕ) (hp : 0 < p) :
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

abbrev R4 (p : ℕ) := ZMod (p^4)
def harmonic (p s : ℕ) : R4 p := ∑ r ∈ Ico 1 p, (r:R4 p)⁻¹ ^ s

theorem small_unit {p : ℕ} (hp : p.Prime) {r : ℕ} (hr : 0 < r) (hrp : r < p) :
    IsUnit (r : R4 p) := by
  rw [ZMod.isUnit_natCast_iff_not_dvd_pow hp (by decide : 0 < 4)]
  exact Nat.not_dvd_of_pos_of_lt hr hrp

theorem block_formula {p : ℕ} (hp : p.Prime) (h7 : 7 ≤ p) (b : R4 p)
    (h1 : 3*(p:R4 p)*harmonic p 1 = -(p:R4 p)^3*b)
    (h2 : 3*(p:R4 p)^2*harmonic p 2 = 2*(p:R4 p)^3*b)
    (h3 : (p:R4 p)^3*harmonic p 3 = 0) (t : ℕ) :
    (block p t : R4 p) = (block p 0 : R4 p) *
      (1-(3:R4 p)⁻¹*(p:R4 p)^3*b*((t:R4 p)+(t:R4 p)^2)) := by
  let z : R4 p := p
  let v : R4 p := t
  have hz : z^4=0 := by change (p:R4 p)^4=0; rw [←Nat.cast_pow,ZMod.natCast_self]
  have hv : (z*v)^4=0 := by rw [mul_pow,hz,zero_mul]
  have hp3 := small_unit hp (by decide : 0 < 3) (by omega : 3 < p)
  have hp6 := small_unit hp (by decide : 0 < 6) (by omega : 6 < p)
  have hi3 : (3:R4 p)*(3:R4 p)⁻¹=1 := ZMod.mul_inv_of_unit _ hp3
  have h := product_cubic (Ico 1 p) (fun i => (i:R4 p)⁻¹) (z*v) hv
  change 3*z*harmonic p 1 = -z^3*b at h1
  change 3*z^2*harmonic p 2 = 2*z^3*b at h2
  change z^3*harmonic p 3 = 0 at h3
  have h1' : z*harmonic p 1 = -(3:R4 p)⁻¹*z^3*b := by
    linear_combination (3:R4 p)⁻¹*h1 - (z*harmonic p 1)*hi3
  have h2' : z^2*harmonic p 2 = 2*(3:R4 p)⁻¹*z^3*b := by
    linear_combination (3:R4 p)⁻¹*h2 - (z^2*harmonic p 2)*hi3
  have hcalc : (∏ i ∈ Ico 1 p, (1+(z*v)*(i:R4 p)⁻¹)) =
      1-(3:R4 p)⁻¹*z^3*b*(v+v^2) := by
    apply hp6.mul_left_cancel
    change 6*_ = 6*_
    have H (s : ℕ) : (∑ i ∈ Ico 1 p, (i:R4 p)⁻¹ ^ s) = harmonic p s := rfl
    rw [show (∑ i ∈ Ico 1 p, (i:R4 p)⁻¹) = harmonic p 1 by simp [harmonic],H 2,H 3] at h
    rw [h]
    have h11 : z^2*(harmonic p 1)^2=0 := by
      rw [←mul_pow,h1',mul_pow,mul_pow,←pow_mul,show 3*2=4+2 by decide,pow_add,hz]
      ring
    have h111 : z^3*(harmonic p 1)^3=0 := by
      calc _ = (z^2*(harmonic p 1)^2)*(z*harmonic p 1) := by ring
           _ = 0 := by rw [h11,zero_mul]
    have h12 : z^3*harmonic p 1*harmonic p 2=0 := by
      calc _ = (z*harmonic p 1)*(z^2*harmonic p 2) := by ring
           _ = 0 := by
             rw [h1',h2']
             linear_combination -2*(3:R4 p)⁻¹^2*b^2*z^2*hz
    linear_combination 6*v*h1' - 3*v^2*h2' + 3*v^2*h11 + v^3*h111 -
      3*v^3*h12 + 2*v^3*h3
  rw [←hcalc]
  unfold block
  push_cast
  rw [←prod_mul_distrib]
  refine prod_congr rfl fun i hi => ?_
  have hi' := mem_Ico.mp hi
  have hunit := ZMod.mul_inv_of_unit (i:R4 p) (small_unit hp hi'.1 hi'.2)
  dsimp [z,v]
  linear_combination -(p:R4 p)*(t:R4 p)*hunit

private lemma RefinedBinomialHelpers.freed {p : ℕ} (g : R4 p) (hg : g^2=0)
    (h : ∀ t : ℕ, (block p t:R4 p) = (block p 0:R4 p)*
      (1-3*g*((t:R4 p)+(t:R4 p)^2))) (m : ℕ) :
    (freeFact p m:R4 p)=(block p 0:R4 p)^m *
      (1-g*((m:R4 p)^3-(m:R4 p))) := by
  induction m with
  | zero => simp [freeFact]
  | succ m ih =>
    have eqn : freeFact p (m+1) = freeFact p m * block p m := by
      simp only [freeFact,prod_range_succ]
    rw [eqn,Nat.cast_mul,ih,h m,pow_succ (block p 0:R4 p) m,Nat.cast_succ]
    ring_nf
    simp [hg]

private theorem RefinedBinomialHelpers.resolve_cross {p : ℕ} (a b high low : ℕ) (g : R4 p) (hg : g^2=0)
    (hunit : IsUnit (block p 0:R4 p))
    (hfree : ∀ m : ℕ, (freeFact p m:R4 p)=(block p 0:R4 p)^m *
      (1-g*((m:R4 p)^3-(m:R4 p))))
    (hc : high*(freeFact p a*freeFact p b)=low*freeFact p (a+b)) :
    (high:R4 p) = (low:R4 p)*(1-3*g*(a:R4 p)*b*((a:R4 p)+b)) := by
  have h := congrArg (fun n : ℕ => (n:R4 p)) hc
  simp only [Nat.cast_mul,hfree,Nat.cast_add] at h
  have hh : (high:R4 p)*(1-g*((a:R4 p)^3-a))*(1-g*((b:R4 p)^3-b)) =
      (low:R4 p)*(1-g*(((a:R4 p)+(b:R4 p))^3-((a:R4 p)+(b:R4 p)))) := by
    apply (hunit.pow (a+b)).mul_left_cancel
    rw [pow_add] at h ⊢
    linear_combination h
  have hg3 : g^3=0 := by rw [pow_succ,hg,zero_mul]
  linear_combination (norm := (ring_nf; simp [hg,hg3]))
    (1+g*((a:R4 p)^3-a+(b:R4 p)^3-b))*hh

theorem refined_chooses {p : ℕ} (hp : p.Prime) (h7 : 7 ≤ p) (b : R4 p)
    (h1 : 3*(p:R4 p)*harmonic p 1 = -(p:R4 p)^3*b)
    (h2 : 3*(p:R4 p)^2*harmonic p 2 = 2*(p:R4 p)^3*b)
    (h3 : (p:R4 p)^3*harmonic p 3 = 0) (a c : ℕ) :
    let factor := 1-(3:R4 p)⁻¹*(p:R4 p)^3*b*a*c*((a:R4 p)+c)
    ((p*(a+c)).choose (p*c):R4 p) = ((a+c).choose c:R4 p) * factor ∧
    (0 < a+c → ((p*(a+c)-1).choose (p*c):R4 p)=((a+c-1).choose c:R4 p)*factor) := by
  let g := (3:R4 p)⁻¹^2*(p:R4 p)^3*b
  have hi : (3:R4 p)*(3:R4 p)⁻¹=1 :=
    ZMod.mul_inv_of_unit _ (small_unit hp (by decide) (by omega : 3 < p))
  have hz : (p:R4 p)^4=0 := by rw [← Nat.cast_pow,ZMod.natCast_self]
  have hg : g^2=0 := by
    dsimp [g]
    ring_nf
    rw [show (p:R4 p)^6=(p:R4 p)^4*(p:R4 p)^2 by ring,hz]
    ring
  have h3g : 3*g = (3:R4 p)⁻¹*(p:R4 p)^3*b := by
    dsimp [g]
    linear_combination (3:R4 p)⁻¹*(p:R4 p)^3*b*hi
  have hb (t : ℕ) : (block p t:R4 p) = (block p 0:R4 p)*
      (1-3*g*((t:R4 p)+(t:R4 p)^2)) := by
    rw [h3g,block_formula hp h7 b h1 h2 h3 t]
  have hu : IsUnit (block p 0:R4 p) := by
    have ht : block p 0 = (p-1).factorial := by
      simp only [block,Nat.mul_zero,zero_add]
      simpa only [Nat.sub_add_cancel (show 1 ≤ p by omega)] using prod_Ico_id_eq_factorial (p-1)
    rw [ht,ZMod.isUnit_natCast_iff_not_dvd_pow hp (by decide : 0 < 4),hp.dvd_factorial]
    omega
  dsimp only
  rw [←h3g]
  exact ⟨resolve_cross a c _ _ g hg hu (freed g hg hb) (choose_cross p a c hp.pos),
    fun hac => resolve_cross a c _ _ g hg hu (freed g hg hb) (shifted_cross p a c hp.pos hac)⟩

end A362728.HeightTwo.Binomial

end

/- heighttwo.lifting.RawWeights -/
section

open Finset OMA.S_oeis_a362728
namespace A362728.HeightTwo.Weights
namespace RawWeightsHelpers
end RawWeightsHelpers
open RawWeightsHelpers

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

private theorem RawWeightsHelpers.up_right {R : Type*} [CommRing R] (j a : ℕ) :
    ((a:R)+1)*(j.choose (a+1):R)=((j:R)-a)*(j.choose a:R) := by
  by_cases h : a ≤ j
  · have h' := congrArg (fun k : ℕ => (k:R)) (Nat.choose_succ_right_eq j a)
    push_cast [h] at h'
    linear_combination h'
  · simp [Nat.choose_eq_zero_of_lt (show j<a by omega),Nat.choose_eq_zero_of_lt (show j<a+1 by omega)]

private theorem RawWeightsHelpers.low_top {R : Type*} [CommRing R] {j : ℕ} (hj : 0 < j) (a : ℕ) :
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

private def RawWeightsHelpers.cert {R : Type*} [CommRing R] (j a : ℕ) : R :=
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

/- heighttwo.lifting.RawBlocks -/
section

open Finset
open A362728.HeightTwo.Binomial A362728.HeightTwo.Weights
namespace A362728.HeightTwo.RawBlocks
namespace LiftingRawblocksHelpers
end LiftingRawblocksHelpers
open LiftingRawblocksHelpers

def pref (p r : ℕ) : R4 p := ∑ i ∈ Ico 1 r, (i:R4 p)⁻¹
def scale (p : ℕ) (d : R4 p) (a c : ℕ) : R4 p :=
  1-(p:R4 p)^3*d*a*c*((a:R4 p)+c)

structure LiftData (p : ℕ) (d : R4 p) : Prop where
  ordinary (a c : ℕ) :
    ((p*(a+c)).choose (p*c):R4 p)=((a+c).choose c:R4 p)*scale p d a c
  shifted (a c : ℕ) (h : 0 < a+c) :
    ((p*(a+c)-1).choose (p*c):R4 p)=((a+c-1).choose c:R4 p)*scale p d a c
  squares : (p:R4 p)^2*harmonic p 2=2*(p:R4 p)^3*d
  cubes : (p:R4 p)^3*harmonic p 3=0
  doubles : (p:R4 p)^3*(∑ r ∈ Ico 1 p, pref p r*(r:R4 p)⁻¹^2)=3*(p:R4 p)^3*d

private lemma LiftingRawblocksHelpers.nil4 (p : ℕ) : (p:R4 p)^4=0 := by rw [←Nat.cast_pow,ZMod.natCast_self]

private lemma LiftingRawblocksHelpers.nil_ge (p k : ℕ) (h : 4 ≤ k) : (p:R4 p)^k=0 := by
  rw [←Nat.add_sub_of_le h,pow_add,nil4,zero_mul]

private lemma LiftingRawblocksHelpers.base_hat {p : ℕ} (d : R4 p) (h : LiftData p d) {j a : ℕ} (ha : a<j) :
    (p:R4 p)^2*(H (p*j) (p*a):R4 p)=(p:R4 p)^2*(H j a:R4 p) := by
  have hs := h.shifted (j-a) a (by omega)
  rw [Nat.sub_add_cancel (by omega : a≤j)] at hs
  have hu := h.ordinary j a
  unfold H
  simp only [Nat.cast_mul,Nat.cast_pow]
  rw [←Nat.mul_add,hs,hu]
  unfold scale
  ring_nf
  simp [nil_ge p 5 (by decide),nil_ge p 8 (by decide),nil_ge p 11 (by decide)]

private theorem LiftingRawblocksHelpers.block_unit {p : ℕ} (hp : p.Prime) (a r : ℕ) (hr : 0 < r) (hrp : r<p) :
    IsUnit ((p:R4 p)*(a:R4 p)+(r:R4 p)) := by
  rw [← Nat.cast_mul,←Nat.cast_add,ZMod.isUnit_natCast_iff_not_dvd_pow hp (by decide : 0 < 4),
    Nat.dvd_add_right (Nat.dvd_mul_right _ _)]
  exact Nat.not_dvd_of_pos_of_lt hr hrp

private theorem LiftingRawblocksHelpers.prefix_hat {p : ℕ} (hp : p.Prime) (d : R4 p) (h : LiftData p d)
    {j a : ℕ} (ha : a<j) (k : ℕ) (hk : k < p) :
    (p:R4 p)^2*(H (p*j) (p*a+k):R4 p) =
      (p:R4 p)^2*(H j a:R4 p)*(1-(p:R4 p)*j*pref p (k+1)) := by
  induction k with
  | zero => simpa [pref] using base_hat d h ha
  | succ k ih =>
    let s : R4 p := (k:R4 p)+1
    let z : R4 p := p
    let A : R4 p := H j a
    let x : R4 p := j
    let y : R4 p := a
    let V : R4 p := H (p*j) (p*a+k)
    let V' : R4 p := H (p*j) (p*a+(k+1))
    let L : R4 p := pref p (k+1)
    have hsUnit : IsUnit s := by
      change IsUnit ((k:R4 p)+1)
      rw [← Nat.cast_succ]
      exact small_unit hp (by omega) hk
    have hs := ZMod.mul_inv_of_unit s hsUnit
    have hu : IsUnit (z*y+s) := by
      simpa only [s,z,y,Nat.cast_succ] using block_unit hp a (k+1) (by omega) hk
    have hS : (z*y+s)^3*V' = (z*(x-y)-s)^2*(z*(x+y)+s)*V := by
      have hh := H_step (R:=R4 p) (j:=p*j) (Nat.mul_pos hp.pos (by omega)) (p*a+k)
      rw [show p*a+k+1=p*a+(k+1) by omega] at hh
      push_cast at hh
      dsimp [s,z,x,y,V,V']
      linear_combination hh
    have hV : z^2*V=z^2*A*(1-z*x*L) := ih (by omega)
    have hL : pref p (k+1+1)=L+s⁻¹ := by
      simp only [pref,L,s,sum_Ico_succ_top (by omega : 1≤k+1),Nat.cast_succ]
    rw [hL]
    change z^2*V'=z^2*A*(1-z*x*(L+s⁻¹))
    apply (hu.pow 3).mul_left_cancel
    have h4 : z^4=0 := nil4 p
    have h5 : z^5=0 := nil_ge p 5 (by decide)
    have h6 : z^6=0 := nil_ge p 6 (by decide)
    linear_combination (norm := (ring_nf; simp [h4,h5,h6]))
      z^2*hS + (z*(x-y)-s)^2*(z*(x+y)+s)*hV + z^3*A*x*s^2*hs

theorem unit_weight {p : ℕ} (hp : p.Prime) (d : R4 p) (h : LiftData p d)
    {j a r : ℕ} (ha : a<j) (hr : 0 < r) (hrp : r<p) :
    (W (p*j) (p*a+r):R4 p) = (p:R4 p)^2*(j:R4 p)^2*(H j a:R4 p)*(r:R4 p)⁻¹^2*
      (1-(p:R4 p)*((j:R4 p)*pref p r + 2*(a:R4 p)*(r:R4 p)⁻¹)) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hr.ne'
  let s : R4 p := (k:R4 p)+1
  let z : R4 p := p
  let x : R4 p := j
  let y : R4 p := a
  let A : R4 p := H j a
  let V : R4 p := H (p*j) (p*a+k)
  let L : R4 p := pref p (k+1)
  have hu : IsUnit (z*y+s) := by
    simpa only [s,z,y,Nat.cast_succ] using block_unit hp a (k+1) (by omega) hrp
  have hs : s*s⁻¹=1 := by
    apply ZMod.mul_inv_of_unit
    simpa only [s,Nat.cast_succ] using small_unit hp (by omega : 0<k+1) hrp
  have hv : z^2*V=z^2*A*(1-z*x*L) := prefix_hat hp d h ha k (by omega)
  have hW : (z*y+s)^2*(W (p*j) (p*a+k.succ):R4 p)=(z*x)^2*V := by
    have hw := W_next (R:=R4 p) (j:=p*j) (Nat.mul_pos hp.pos (by omega)) (p*a+k)
    rw [show p*a+k+1=p*a+k.succ by omega] at hw
    push_cast at hw
    dsimp [s,z,x,y,V]
    linear_combination hw
  simp only [Nat.cast_succ]
  change _ = z^2*x^2*A*s⁻¹^2*(1-z*(x*L+2*y*s⁻¹))
  apply (hu.pow 2).mul_left_cancel
  have hinv : (z*y+s)*s⁻¹ = 1+z*y*s⁻¹ := by rw [add_mul,hs,add_comm]
  have h4 : z^4=0 := nil4 p
  have h5 : z^5=0 := nil_ge p 5 (by decide)
  calc
    _ = (z*x)^2*V := hW
    _ = z^2*x^2*A*(1-z*x*L) := by linear_combination x^2*hv
    _ = (1+z*y*s⁻¹)^2*z^2*x^2*A*(1-z*(x*L+2*y*s⁻¹)) := by ring_nf; simp [h4,h5]
    _ = _ := by rw [←hinv]; ring

theorem unit_block {p : ℕ} (hp : p.Prime) (d : R4 p) (h : LiftData p d)
    {j a : ℕ} (ha : a<j) :
    (∑ r ∈ Ico 1 p, (W (p*j) (p*a+r):R4 p)) =
      (p:R4 p)^3*d*(j:R4 p)^2*(2-3*(j:R4 p))*(H j a:R4 p) := by
  let z : R4 p := p
  let x : R4 p := j
  let y : R4 p := a
  let A : R4 p := H j a
  calc
    _ = ∑ r ∈ Ico 1 p, (z^2*x^2*A*(r:R4 p)⁻¹^2 -
      z^3*x^3*A*(pref p r*(r:R4 p)⁻¹^2) - 2*z^3*x^2*y*A*(r:R4 p)⁻¹^3) := by
        refine sum_congr rfl fun r hr => ?_
        rw [unit_weight hp d h ha (mem_Ico.mp hr).1 (mem_Ico.mp hr).2]
        dsimp [z,x,y,A]
        ring
    _ = _ := by
      simp only [sum_sub_distrib,←mul_sum]
      change z^2*x^2*A*harmonic p 2 - z^3*x^3*A*(∑ r ∈ Ico 1 p, pref p r*(r:R4 p)⁻¹^2) -
        2*z^3*x^2*y*A*harmonic p 3 = z^3*d*x^2*(2-3*x)*A
      linear_combination x^2*A*h.squares - x^3*A*h.doubles - 2*x^2*y*A*h.cubes

theorem multiple_weight {p : ℕ} (d : R4 p) (h : LiftData p d)
    {j a : ℕ} (hj : 0 < j) (ha : a≤j) :
    (W (p*j) (p*a):R4 p) = (W j a:R4 p) *
      (1-(p:R4 p)^3*d*j*a*(3*(j:R4 p)-a)) := by
  have hf := h.ordinary (j-a) a
  rw [Nat.sub_add_cancel ha] at hf
  have ht := h.shifted a j (by omega)
  rw [Nat.add_comm a j] at ht
  unfold W
  simp only [Nat.cast_mul,Nat.cast_pow]
  rw [←Nat.mul_add,hf,ht]
  unfold scale
  rw [Nat.cast_sub ha]
  ring_nf
  simp [nil_ge p 6 (by decide),nil_ge p 9 (by decide)]

end A362728.HeightTwo.RawBlocks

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

theorem raw_of_data {p : ℕ} (hp : p.Prime) (d : R4 p) (h : LiftData p d)
    {j : ℕ} (hj : 0 < j) :
    (A108628 (p*j-1):R4 p) - (A108628 (j-1):R4 p) =
      -(p:R4 p)^3*d*(j:R4 p)^3*(aperyZetaTwo j:R4 p) := by
  rw [W_sum (Nat.mul_pos hp.pos hj),W_sum hj]
  simp only [Nat.cast_sum]
  rw [split_indices hp.pos j (fun i => (W (p*j) i:R4 p))]
  let z : R4 p := p
  let x : R4 p := j
  let M (a : ℕ) := x*(a:R4 p)*(3*x-a)*(W j a:R4 p)
  let U (a : ℕ) := (3*x-2)*x^2*(H j a:R4 p)
  have hm : (∑ a ∈ range (j+1), (W (p*j) (p*a):R4 p)) =
      (∑ a ∈ range (j+1), (W j a:R4 p)) - z^3*d*∑ a ∈ range (j+1), M a := by
    rw [mul_sum,←sum_sub_distrib]
    refine sum_congr rfl fun a ha => ?_
    rw [multiple_weight d h hj (Nat.le_of_lt_succ (mem_range.mp ha))]
    dsimp [M,x,z]
    ring
  have hU : (∑ a ∈ range j, ∑ r ∈ Ico 1 p, (W (p*j) (p*a+r):R4 p)) =
      -(z^3*d*∑ a ∈ range (j+1), U a) := by
    have hz : U j=0 := by
      simp [U,H,Nat.choose_eq_zero_of_lt (show j-1<j by omega)]
    rw [sum_range_succ U j,hz,add_zero,mul_sum,←sum_neg_distrib]
    refine sum_congr rfl fun a ha => ?_
    rw [unit_block hp d h (mem_range.mp ha)]
    dsimp [U,x,z]
    ring
  have hC : (∑ a ∈ range (j+1), M a)+(∑ a ∈ range (j+1), U a) =
      x^3*(aperyZetaTwo j:R4 p) := by
    rw [←sum_add_distrib]
    exact Weights.correction_sum hj
  rw [hm,hU]
  change _ = -z^3*d*x^3*(aperyZetaTwo j:R4 p)
  linear_combination -z^3*d*hC

theorem raw_digit_mod_four {p : ℕ} (hp : p.Prime) (h7 : 7 ≤ p) (b : R4 p)
    (hb : b=∑ r ∈ Ico 1 p, pref p r*(r:R4 p)⁻¹^2)
    (h1 : 3*(p:R4 p)*harmonic p 1 = -(p:R4 p)^3*b)
    (h2 : 3*(p:R4 p)^2*harmonic p 2 = 2*(p:R4 p)^3*b)
    (h3 : (p:R4 p)^3*harmonic p 3 = 0)
    {j : ℕ} (hj : 0 < j) :
    (A108628 (p*j-1):R4 p) - (A108628 (j-1):R4 p) =
      -(p:R4 p)^3*((3:R4 p)⁻¹*b)*(j:R4 p)^3*(aperyZetaTwo j:R4 p) := by
  let d := (3:R4 p)⁻¹*b
  have hi : (3:R4 p)*(3:R4 p)⁻¹=1 :=
    ZMod.mul_inv_of_unit _ (small_unit hp (by decide) (by omega : 3 < p))
  apply raw_of_data hp d _ hj
  constructor
  · intro a c
    have hx := (refined_chooses hp h7 b h1 h2 h3 a c).1
    dsimp [scale,d] at *
    linear_combination hx
  · intro a c hac
    have hx := (refined_chooses hp h7 b h1 h2 h3 a c).2 hac
    dsimp [scale,d] at *
    linear_combination hx
  · dsimp [d]
    linear_combination (3:R4 p)⁻¹*h2 - (p:R4 p)^2*harmonic p 2*hi
  · exact h3
  · rw [←hb]
    dsimp [d]
    linear_combination -(p:R4 p)^3*b*hi

end A362728.HeightTwo.RawBlocks

end

/- heighttwo.lifting.RawFinal -/
section

open Finset OMA.S_oeis_a362728
namespace A362728.HeightTwo.RawBlocks

theorem raw_digit_mod_four_all {p : ℕ} [Fact p.Prime] (hp7 : 7 ≤ p) {j : ℕ} (hj : 0 < j) :
    (A108628 (p*j-1):ZMod (p^4)) - (A108628 (j-1):ZMod (p^4)) =
      -(p:ZMod (p^4))^3*((3:ZMod (p^4))⁻¹ * HarmonicLift.b (HarmonicLift.U p) (p-1))*
        (j:ZMod (p^4))^3*(aperyZetaTwo j:ZMod (p^4)) := by
  have hS (s : ℕ) : Binomial.harmonic p s = HarmonicLift.S (HarmonicLift.U p) s (p-1) := by
    simp only [Binomial.harmonic,HarmonicLift.S,HarmonicLift.U,sum_Ico_eq_sum_range,
      Nat.cast_add,Nat.cast_one,add_comm (1:ZMod (p^4))]
  have hP (r : ℕ) : pref p (1+r) = HarmonicLift.h (HarmonicLift.U p) r := by
    simp only [pref,HarmonicLift.h,HarmonicLift.U,sum_Ico_eq_sum_range,Nat.add_sub_cancel_left,
      Nat.cast_add,Nat.cast_one,add_comm (1:ZMod (p^4))]
  obtain ⟨h3,h2,h1,_,_⟩ := HarmonicLift.harmonic_data (p:=p) hp7
  apply raw_digit_mod_four Fact.out hp7 _ _ _ _ _ hj
  · rw [sum_Ico_eq_sum_range]
    simp only [hP,HarmonicLift.b,HarmonicLift.U,Nat.cast_add,Nat.cast_one,
      add_comm (1:ZMod (p^4))]
    exact sum_congr rfl fun i _ => mul_comm _ _
  · rw [hS]
    simpa only [HarmonicLift.S,HarmonicLift.h,pow_one] using h1
  · rwa [hS]
  · rwa [hS]

end A362728.HeightTwo.RawBlocks

end

/- heighttwo.lifting.Digits -/
section

open OMA.S_oeis_a362728
namespace A362728.HeightTwo.Digits
namespace DigitsHelpers
end DigitsHelpers
open DigitsHelpers

abbrev B (R : Type*) [NatCast R] (n : ℕ) : R := (aperyZetaTwo n : R)

theorem rec_zero {R : Type*} [CommRing R] (n : ℕ) :
    ((n:R)+1)^2 * B R (n+1) =
      (11*(n:R)*((n:R)+1)+3)*B R n + (n:R)^2*B R (n-1) := by
  cases n with
  | zero => norm_num [B,aperyZetaTwo,Finset.sum_range_succ]
  | succ n =>
    have h := congrArg (fun m : ℕ => (m:R)) (MidRec.apery_recurrence n)
    push_cast at h
    unfold B
    simp only [Nat.add_sub_cancel,Nat.cast_add,Nat.cast_one]
    linear_combination h

theorem jet_equation {R : Type*} [CommRing R] (x e a b c a' b' c' : R) (he : e^2=0)
    (h0 : (x+1)^2*a=(11*x*(x+1)+3)*b+x^2*c)
    (hd : (x+1)^2*a'=(11*x*(x+1)+3)*b' + x^2*c' +
      11*(2*x+1)*b + 2*x*c - 2*(x+1)*a) :
    (x+e+1)^2*(a+e*a') = (11*(x+e)*(x+e+1)+3)*(b+e*b') +
      (x+e)^2*(c+e*c') := by
  have he3 : e^3=0 := by rw [pow_succ,he,zero_mul]
  linear_combination (norm := (ring_nf; simp [he,he3])) h0 + e*hd

private lemma DigitsHelpers.digit_unit {p i : ℕ} (hp : p.Prime) (hi : i+1<p) :
    IsUnit ((i:ZMod (p^2))+1) := by
  rw [← Nat.cast_succ,ZMod.isUnit_natCast_iff_not_dvd_pow hp (by decide : 0<2)]
  exact Nat.not_dvd_of_pos_of_lt (by omega) hi

/-- First formal derivative of the Apéry recurrence with respect to an additive
shift of the index, normalized to have derivative zero in the initial row. -/
def derivative (p : ℕ) : ℕ → ZMod (p^2)
  | 0 => 0
  | k+1 => (((k:ZMod (p^2))+1)⁻¹)^2 *
      ((11*(k:ZMod (p^2))*((k:ZMod (p^2))+1)+3)*derivative p k +
       (k:ZMod (p^2))^2*derivative p (k-1) +
       11*(2*(k:ZMod (p^2))+1)*B (ZMod (p^2)) k +
       2*(k:ZMod (p^2))*B (ZMod (p^2)) (k-1) -
       2*((k:ZMod (p^2))+1)*B (ZMod (p^2)) (k+1))
termination_by k => k

theorem derivative_rec {p k : ℕ} (hp : p.Prime) (hk : k+1<p) :
    ((k:ZMod (p^2))+1)^2 * derivative p (k+1) =
      (11*(k:ZMod (p^2))*((k:ZMod (p^2))+1)+3)*derivative p k +
       (k:ZMod (p^2))^2*derivative p (k-1) +
       11*(2*(k:ZMod (p^2))+1)*B (ZMod (p^2)) k +
       2*(k:ZMod (p^2))*B (ZMod (p^2)) (k-1) -
       2*((k:ZMod (p^2))+1)*B (ZMod (p^2)) (k+1) := by
  obtain ⟨u,hu⟩ := digit_unit hp hk
  rw [derivative,←mul_assoc,←mul_pow,←hu,ZMod.inv_coe_unit]
  simp

private theorem DigitsHelpers.p_nil {p : ℕ} (t : ℕ) : ((p*t:ℕ):ZMod (p^2))^2=0 := by
  rw [Nat.cast_mul,mul_pow,←Nat.cast_pow,ZMod.natCast_self,zero_mul]

theorem apery_digit {p : ℕ} (hp : p.Prime) (t i : ℕ) (hi : i<p) :
    B (ZMod (p^2)) (p*t+i) = B (ZMod (p^2)) (p*t) *
      (B (ZMod (p^2)) i + ((p*t:ℕ):ZMod (p^2))*derivative p i) := by
  let R := ZMod (p^2)
  let e : R := (p*t:ℕ)
  have he : e^2=0 := p_nil t
  induction i using Nat.strong_induction_on with
  | h i ih =>
    cases i with
    | zero => simp [B,aperyZetaTwo,derivative]
    | succ k =>
      have hk := ih k (by omega) (by omega)
      have hbase := rec_zero (R:=R) (p*t+k)
      have hjet := jet_equation (k:R) e (B R (k+1)) (B R k) (B R (k-1))
        (derivative p (k+1)) (derivative p k) (derivative p (k-1))
        he (rec_zero k) (derivative_rec hp hi)
      have u : IsUnit (((k:R)+e+1)^2) := by
        apply IsUnit.pow
        change IsUnit ((k:ZMod (p^2))+((p*t:ℕ):ZMod (p^2))+1)
        rw [←Nat.cast_add,←Nat.cast_succ,ZMod.isUnit_natCast_iff_not_dvd_pow hp (by decide : 0<2)]
        rw [show (k+p*t).succ=p*t+(k+1) by omega,Nat.dvd_add_right (Nat.dvd_mul_right _ _)]
        exact Nat.not_dvd_of_pos_of_lt (by omega) hi
      change B R (p*t+(k+1)) = B R (p*t)*(B R (k+1)+e*derivative p (k+1))
      apply u.mul_left_cancel
      rw [show p*t+k+1=p*t+(k+1) by omega,Nat.cast_add,add_comm ((p*t:ℕ):R),
        hk] at hbase
      change ((k:R)+e+1)^2 * B R (p*t+(k+1)) =
        (11*((k:R)+e)*((k:R)+e+1)+3)*
          (B R (p*t)*(B R k+e*derivative p k)) +
        ((k:R)+e)^2*B R (p*t+k-1) at hbase
      cases k with
      | zero =>
        simp only [Nat.cast_zero,zero_add,he,zero_mul,add_zero] at hbase hjet
        linear_combination hbase - B R (p*t)*hjet
      | succ j =>
        have prev := ih j (by omega) (by omega)
        rw [show p*t+(j+1)-1=p*t+j by omega,prev] at hbase
        simp only [Nat.succ_sub_one] at hjet
        linear_combination hbase - B R (p*t)*hjet

theorem raw_digit {p : ℕ} (hp : p.Prime) (t i : ℕ) (hi : 0 < i) (hip : i<p) :
    5*(A108628 (p*t+i-1) : ZMod (p^2)) = B (ZMod (p^2)) (p*t) *
      (5*(A108628 (i-1) : ZMod (p^2)) + ((p*t:ℕ):ZMod (p^2))*
        (2*derivative p i-derivative p (i-1))) := by
  have big := congrArg (fun m : ℕ => (m:ZMod (p^2))) (five_mul_a108628 (p*t+i-1))
  have small := congrArg (fun m : ℕ => (m:ZMod (p^2))) (five_mul_a108628 (i-1))
  rw [show p*t+i-1+1=p*t+i by omega,show p*t+i-1=p*t+(i-1) by omega] at big
  rw [show i-1+1=i by omega] at small
  push_cast at big small
  change 5*(A108628 (p*t+(i-1)):ZMod (p^2))+ B (ZMod (p^2)) (p*t+(i-1))=
    2*B (ZMod (p^2)) (p*t+i) at big
  rw [apery_digit hp t i hip,apery_digit hp t (i-1) (by omega)] at big
  rw [show p*t+i-1=p*t+(i-1) by omega]
  linear_combination big - B (ZMod (p^2)) (p*t)*small

end A362728.HeightTwo.Digits

end

/- heighttwo.structural.Terminating -/
section

open Finset OMA.S_oeis_a362728

namespace A362728.HeightTwo.Terminating
namespace TerminatingHelpers
end TerminatingHelpers
open TerminatingHelpers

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

private def TerminatingHelpers.wronskian (δ : R) (G d : ℕ → R) (i : ℕ) : R :=
  (-1:R)^i * (i:R)^2 * (B R (i-1)*G i-B R i*G (i-1)) +
    δ*(-1:R)^(i-1)*B R (i-1)*(G i+2*G (i-1))*d i

def adjoint (δ : R) (G d : ℕ → R) (n : ℕ) : Prop :=
  ((n:R)+1)^2*G (n+1) - (11*(n:R)*((n:R)+1)+3)*G n - (n:R)^2*G (n-1) =
    δ*(G (n+1)*d (n+1)+2*G n*(d (n+1)+d n)+4*G (n-1)*d n)

private theorem TerminatingHelpers.green_step (δ : R) (G d : ℕ → R) (k : ℕ)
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
private theorem TerminatingHelpers.endpoint (n q d g h K H P : R)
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

private lemma TerminatingHelpers.up_zero (x : R) {k j : ℕ} (hj : j < k) (hz : x+j+1=0) :
    Deform.up x k=0 := by
  exact prod_eq_zero (mem_range.mpr hj) hz

private lemma TerminatingHelpers.down_zero (x t : R) {k j : ℕ} (hj : j < k) (hz : (x-j)^2-t=0) :
    Deform.down x t k=0 := by
  exact prod_eq_zero (mem_range.mpr hj) hz

private lemma TerminatingHelpers.row_pair (N : ℕ) (hN : 2 ≤ N) (u : ℕ → R) (x : R) (hu : u 0=1)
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

private theorem TerminatingHelpers.normalize (x t a b c d e : R) (hd : x^2*d=1) (he : (x+1)^2*e=1)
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

theorem nilpotent_identity (N : ℕ) (hN : 3 ≤ N) (ho : Odd N) (u d : ℕ → R)
    (hu0 : u 0=1) (hnil : (N:R)^6=0)
    (hu : ∀ k, k < N-1 → u (k+1)*((k:R)+1)*(((k:R)+1)^2+(N:R)^2)=u k)
    (hd : ∀ k, 0 < k → k < N → (k:R)^2*d k=1) :
    (N:R)^4*(∑ j ∈ range (N-1), weighted (B R) d (j+1)) =
      (N:R)^2*(B R N+2*B R (N-1)-5) := by
  let G := mirror N u
  have h1 := hu 0 (by omega)
  simp only [Nat.cast_zero,zero_add,one_pow,mul_one,hu0] at h1
  obtain ⟨g0,g1,_,_⟩ := mirror_endpoints N hN ho u hu0 h1
  have hz8 : (N:R)^8=0 := by rw [show 8=6+2 by decide,pow_add,hnil,zero_mul]
  have hG (j : ℕ) (hj : j < N) : (N:R)^4*G j=(N:R)^4*B R j := by
    induction j using Nat.strong_induction_on with
    | h j ih =>
      obtain _|j := j
      · simp [G,g0,B,aperyZetaTwo]
      obtain _|j := j
      · change (N:R)^4*mirror N u 1=_
        rw [g1]
        have b1 : B R 1=3 := by norm_num [B,aperyZetaTwo,sum_range_succ]
        rw [b1]
        linear_combination 3*(N:R)^4*h1-5*(u 1)*hnil
      have hrec := mirror_adjoint N u d hu hd (j+1) (by omega) hj
      have hb := apery_rec (R:=R) (j+1)
      have hd' := hd (j+2) (by omega) hj
      have hprev := ih j (by omega) (by omega)
      have hcur := ih (j+1) (by omega) (by omega)
      change adjoint ((N:R)^4) G d (j+1) at hrec
      unfold adjoint at hrec
      simp only [Nat.add_sub_cancel,Nat.cast_add,Nat.cast_one] at hrec hb
      rw [show j+2=j+1+1 by omega,Nat.cast_add,Nat.cast_add,Nat.cast_one] at hd'
      have hxy : IsUnit (((j:R)+1+1)^2) := isUnit_iff_exists_inv.mpr ⟨_, hd'⟩
      apply hxy.mul_left_inj.mp
      linear_combination (N:R)^4*(hrec-hb) + (11*((j:R)+1)*((j:R)+1+1)+3)*hcur +
        ((j:R)+1)^2*hprev +
        (G (j+1+1)*d (j+1+1)+2*G (j+1)*(d (j+1+1)+d (j+1))+4*G j*d (j+1))*hz8
  have htot := finite_identity N hN ho u d hu0 hu hd
  rw [←htot,mul_sum,mul_sum]
  apply sum_congr rfl
  intro j hj
  have hj' := mem_range.mp hj
  have a := hG j (by omega)
  have b := hG (j+1) (by omega)
  unfold weighted
  simp only [Nat.add_sub_cancel]
  change _ = (N:R)^4 * ((-1:R)^j*(2*B R (j+1)-B R j)*(G (j+1)+2*G j)*d (j+1))
  linear_combination -((-1:R)^j)*(2*B R (j+1)-B R j)*d (j+1)*(b+2*a)

end A362728.HeightTwo.Terminating

namespace A362728.HeightTwo.Terminating

def primeWeight (e p i : ℕ) : ZMod (p^e) :=
  weighted (B (ZMod (p^e))) (fun j => ((j:ZMod (p^e))⁻¹)^2) i

theorem signed_six {p : ℕ} (hp : p.Prime) (h7 : 7 ≤ p) :
    (p:ZMod (p^6))^4*(∑ j ∈ range (p-1), primeWeight 6 p (j+1)) =
      (p:ZMod (p^6))^2*(B (ZMod (p^6)) p+2*B (ZMod (p^6)) (p-1)-5) := by
  let R := ZMod (p^6)
  have pn : (p:R)^6=0 := by rw [←Nat.cast_pow,ZMod.natCast_self]
  have ni : IsNilpotent ((p:R)^2) := ⟨3,by simpa only [←pow_mul] using pn⟩
  have uk (k : ℕ) (h0 : 0 < k) (hk : k < p) : IsUnit (k:R) :=
    (ZMod.isUnit_natCast_iff_not_dvd_pow hp (by decide : 0 < 6)).mpr
      (Nat.not_dvd_of_pos_of_lt h0 hk)
  let v (k : ℕ) : R := (k:R)*((k:R)^2+(p:R)^2)
  let u (k : ℕ) : R := ∏ j ∈ range k, (v (j+1))⁻¹
  apply nilpotent_identity p (by omega) (hp.odd_of_ne_two (by omega)) u _
    (by simp [u]) pn
  · intro k hk
    have w := uk (k+1) (by omega) (by omega)
    have vunit : IsUnit (v (k+1)) :=
      w.mul (ni.isUnit_add_left_of_commute (w.pow 2) (Commute.all _ _))
    have hv := ZMod.inv_mul_of_unit _ vunit
    have hv' : u (k+1)*v (k+1)=u k := by
      simp only [u,prod_range_succ,mul_assoc,hv,mul_one]
    simpa only [v,Nat.cast_add,Nat.cast_one,mul_assoc] using hv'
  · intro k hk hkp
    rw [←mul_pow,ZMod.mul_inv_of_unit _ (uk k hk hkp),one_pow]

end A362728.HeightTwo.Terminating

namespace A362728.HeightTwo.Terminating
namespace TerminatingHelpers
end TerminatingHelpers
open TerminatingHelpers

def reduceSix (p : ℕ) : ZMod (p^6) →+* ZMod (p^2) :=
  ZMod.castHom (pow_dvd_pow p (by decide : 2 ≤ 6)) _

private theorem TerminatingHelpers.division_four {p : ℕ} (hp : p.Prime) (z : ZMod (p^6))
    (hz : (p:ZMod (p^6))^4*z=0) : reduceSix p z=0 := by
  have : NeZero (p^6) := ⟨pow_ne_zero _ hp.ne_zero⟩
  have ha : p^6 ∣ p^4*z.val := by
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    simpa only [Nat.cast_mul,Nat.cast_pow,ZMod.natCast_zmod_val] using hz
  have hb : p^4*p^2 ∣ p^4*z.val := by calc
    p^4*p^2 = p^6 := by ring
    _ ∣ _ := ha
  have hh := Nat.dvd_of_mul_dvd_mul_left (pow_pos hp.pos 4) hb
  rw [←ZMod.natCast_zmod_val z,map_natCast,ZMod.natCast_eq_zero_iff]
  exact hh

theorem signed_residue {p : ℕ} (hp : p.Prime) (h7 : 7 ≤ p) (z : ZMod (p^6))
    (hz : (p:ZMod (p^6))^2*(B (ZMod (p^6)) p+2*B (ZMod (p^6)) (p-1)-5) =
      (p:ZMod (p^6))^4*z) :
    (∑ j ∈ range (p-1), primeWeight 2 p (j+1)) = reduceSix p z := by
  let f := reduceSix p
  have hzero := division_four hp ((∑ j ∈ range (p-1), primeWeight 6 p (j+1))-z)
    (by rw [mul_sub,signed_six hp h7,hz,sub_self])
  rw [map_sub,sub_eq_zero,map_sum] at hzero
  rw [←hzero]
  refine sum_congr rfl fun j hj => ?_
  have hlt := mem_range.mp hj
  have ku : IsUnit ((j+1:ℕ):ZMod (p^6)) :=
    (ZMod.isUnit_natCast_iff_not_dvd_pow hp (by decide : 0 < 6)).mpr
      (Nat.not_dvd_of_pos_of_lt (by omega) (by omega))
  have inv : (((j+1:ℕ):ZMod (p^2))⁻¹) = f (((j+1:ℕ):ZMod (p^6))⁻¹) := by
    apply ZMod.inv_eq_of_mul_eq_one
    have h := congrArg f (ZMod.mul_inv_of_unit _ ku)
    simpa only [map_mul,map_natCast,map_one] using h
  unfold primeWeight weighted B
  simp only [map_mul,map_sub,map_add,map_pow,map_neg,map_one,map_natCast,map_ofNat]
  rw [inv]

end A362728.HeightTwo.Terminating

namespace A362728.HeightTwo.Terminating

theorem signed_residue_integer {p : ℕ} (hp : p.Prime) (h7 : 7 ≤ p) (z : ℤ)
    (hz : (p:ℤ)^4 ∣ B ℤ p+2*B ℤ (p-1)-5-(p:ℤ)^2*z) :
    (∑ j ∈ range (p-1), primeWeight 2 p (j+1)) = (z:ZMod (p^2)) := by
  obtain ⟨w,hw⟩ := hz
  let S := ZMod (p^6)
  have hw' := congrArg (fun i : ℤ => (i:S)) hw
  dsimp only [S,B] at hw'
  push_cast at hw'
  have hnil : (p:S)^6=0 := by rw [←Nat.cast_pow,ZMod.natCast_self]
  have hz' : (p:S)^2*(B S p+2*B S (p-1)-5)=(p:S)^4*(z:S) := by
    unfold B
    linear_combination (p:S)^2*hw'+(w:S)*hnil
  simpa only [map_intCast] using signed_residue hp h7 (z:S) hz'

end A362728.HeightTwo.Terminating

end

/- heighttwo.structural.Centered -/
section

open Finset

namespace A362728.HeightTwo.Terminating
namespace CenteredHelpers
end CenteredHelpers
open CenteredHelpers

private abbrev CenteredHelpers.R (p : ℕ) := ZMod (p^2)

def shifted (p : ℕ) (s : R p) (i : ℕ) : R p :=
  B (R p) i+s*Digits.derivative p i

def rawJet (p : ℕ) (s : R p) (i : ℕ) : R p :=
  2*shifted p s i-shifted p s (i-1)

private theorem CenteredHelpers.shift_rec {p i : ℕ} (hp : p.Prime) (hi : i+1 < p) (s : R p) (hs : s^2=0) :
    ((i:R p)+s+1)^2*shifted p s (i+1) =
      (11*((i:R p)+s)*((i:R p)+s+1)+3)*shifted p s i+
        ((i:R p)+s)^2*shifted p s (i-1) :=
  Digits.jet_equation _ s _ _ _ _ _ _ hs (Digits.rec_zero i) (Digits.derivative_rec hp hi)

private theorem CenteredHelpers.sign_double {S : Type*} [CommRing S] (i : ℕ) : (-1:S)^i*(-1:S)^i=1 := by
  rw [←mul_pow]; norm_num

/-- The signed reversal of the ordinary Apéry rows is their first-order
translation by minus p. The zero row fixes the normalization. -/
theorem negative_shift {p : ℕ} (hp : p.Prime) (h7 : 7 ≤ p) (hB : B (R p) (p-1)=1)
    (i : ℕ) (hi : i < p) :
    shifted p (-(p:R p)) i = (-1:R p)^i * B (R p) (p-1-i) := by
  have pn : (-(p:R p))^2=0 := by rw [neg_sq,←Nat.cast_pow,ZMod.natCast_self]
  induction i using Nat.strong_induction_on with
  | h i ih =>
    cases i with
    | zero =>
      simp only [shifted,Digits.derivative,mul_zero,add_zero,pow_zero,one_mul,Nat.sub_zero,hB]
      norm_num [B,aperyZetaTwo]
    | succ k =>
      have hs := shift_rec hp hi (-(p:R p)) pn
      have a := ih k (by omega) (by omega)
      rw [a] at hs
      have hb := apery_rec (R:=R p) (p-1-k)
      have hx : ((p-1-k:ℕ):R p)=(p:R p)-1-(k:R p) := by
        rw [Nat.cast_sub (by omega : k ≤ p-1),Nat.cast_sub (by omega : 1 ≤ p),Nat.cast_one]
      rw [hx,show p-1-k-1=p-1-(k+1) by omega] at hb
      have unit : IsUnit (((k:R p)-(p:R p)+1)^2) := by
        have hs' : IsNilpotent (-(p:R p)) := ⟨2,pn⟩
        have hu : IsUnit (((k+1:ℕ):R p)) :=
          (ZMod.isUnit_natCast_iff_not_dvd_pow hp (by decide : 0 < 2)).mpr
            (Nat.not_dvd_of_pos_of_lt (by omega) hi)
        convert (hs'.isUnit_add_left_of_commute hu (Commute.all _ _)).pow 2 using 1
        push_cast
        ring
      apply unit.mul_left_cancel
      rw [pow_succ (-1:R p)]
      cases k with
      | zero =>
        simp only [Nat.cast_zero,zero_add,pn,zero_mul,add_zero,pow_zero,one_mul,
          Nat.sub_zero] at hs hb ⊢
        have hbp : (p:R p)^2=0 := by rw [←Nat.cast_pow,ZMod.natCast_self]
        linear_combination hs-hb+(B (R p) (p-1+1))*hbp
      | succ j =>
        have prev := ih j (by omega) (by omega)
        rw [Nat.succ_sub_one,prev] at hs
        rw [show p-1-(j+1)+1=p-1-j by omega] at hb
        simp only [Nat.cast_add,Nat.cast_one,pow_succ (-1:R p)] at hs hb ⊢
        linear_combination hs+((-1:R p)^j)*hb

theorem reverse_raw {p : ℕ} (hp : p.Prime) (h7 : 7 ≤ p) (hB : B (R p) (p-1)=1)
    {i : ℕ} (hi : 0 < i) (ht : i < p) :
    rawJet p (-(p:R p)) (p-i) = (-1:R p)^(i-1)*(B (R p) i+2*B (R p) (i-1)) := by
  have hs : (-1:R p)^(p-1)=1 :=
    (show Even (p-1) by obtain ⟨k,hk⟩ := hp.odd_of_ne_two (by omega); exact ⟨k,by omega⟩).neg_one_pow
  have hsg : (-1:R p)^(p-i)=(-1:R p)^(i-1) := by
    have hprod : (-1:R p)^(p-i)*(-1:R p)^(i-1)=1 := by rw [←pow_add,show p-i+(i-1)=p-1 by omega,hs]
    linear_combination ((-1:R p)^(i-1))*hprod-((-1:R p)^(p-i))*sign_double (S:=R p) (i-1)
  have hsg' : (-1:R p)^(p-i-1) = -((-1:R p)^(i-1)) := by
    have h := pow_succ (-1:R p) (p-i-1)
    rw [show p-i-1+1=p-i by omega,hsg] at h
    linear_combination h
  unfold rawJet
  rw [negative_shift hp h7 hB _ (by omega),negative_shift hp h7 hB _ (by omega),
    show p-1-(p-i)=i-1 by omega,show p-1-(p-i-1)=i by omega,hsg,hsg']
  ring

end A362728.HeightTwo.Terminating

end

/- heightthree.kernel.Previous -/
section

open Finset PowerSeries A362728Taylor A362728.PrimeIndex OMA.S_oeis_a362728
open A362728.HeightTwo A362728.HeightTwo.Blocks

namespace A362728.HeightThree
namespace PreviousHelpers
end PreviousHelpers
open PreviousHelpers

theorem kernel_two_bound {p : ℕ} [pp : Fact p.Prime] (hp7 : 7≤p) :
    bound p 1 (HeightTwo.kernel p (defect p pp.out)) := by
  have hp : p.Prime := pp.out
  let R := ZMod (p^2)
  let K := HarmonicLift.kappa p
  let J (i : ℕ) : R := 2*Digits.derivative p i-Digits.derivative p (i-1)
  let D := Bridge.d p (fun i => (5:R)⁻¹*J i)
  have h1 := RawBlocks.raw_digit_mod_four_all (p:=p) hp7 (j:=1) (by decide)
  have hc1 : A108628 0=1 := by decide +kernel
  have hb1 : aperyZetaTwo 1=3 := by decide +kernel
  simp only [mul_one,Nat.sub_self,hc1,Nat.cast_one,hb1,Nat.cast_ofNat,one_pow] at h1
  have hpB := HarmonicLift.prev_two hp7 h1
  have hadj := HarmonicLift.adjacent_residue hp7 h1
  have hs := Bridge.square_signed_rows (p:=p) hp7 (Digits.derivative p)
    (fun _ hi hip => Terminating.reverse_raw hp hp7 hpB hi hip)
  have hw := Terminating.signed_residue_integer hp hp7 (5*p*(K:ℤ)) hadj
  change (∑ j ∈ range (p-1), Bridge.signedWeight p (j+1)) =
    ((5*(p:ℤ)*(K:ℤ):ℤ):ZMod (p^2)) at hw
  simp only [Int.cast_mul,Int.cast_ofNat,Int.cast_natCast] at hw
  change 25*(Blocks.unitPair p (Bridge.a p) (Bridge.a p)-(p:R)*Blocks.unitPair p (Bridge.a p) D)=
    -(∑ j ∈ range (p-1), Bridge.signedWeight p (j+1)) at hs
  have h5 : IsUnit (5:R) := (ZMod.isUnit_natCast_iff_not_dvd_pow hp (by decide : 0 < 2)).mpr
    (Nat.not_dvd_of_pos_of_lt (by decide : 0 < 5) (by omega : 5<p))
  have hm : 5*(Blocks.unitPair p (Bridge.a p) (Bridge.a p)-(p:R)*Blocks.unitPair p (Bridge.a p) D)
      = -(p:R)*(K:R) := by
    apply h5.mul_left_cancel
    linear_combination hs-hw
  obtain ⟨q,hq⟩ := Bridge.q_exists hp7
  have hcan := Scalar.cancel hp7 (K:R) q D hq hm
  change (p:R)*(2*Blocks.unitPair p (Bridge.a p) (Bridge.raw p K)+
    Blocks.pair p (Bridge.B p) (Bridge.B p)*(q-Blocks.unitPair p (Bridge.a p) D))=0 at hcan
  have hr (j : ℕ) (hj : 0<j) (_ : ¬ p∣j) :
      (Bridge.rawC (p*j):ZMod (p^4)) - Bridge.rawC j =
      -(p:ZMod (p^4))^3*(K:ZMod (p^4))*(j:ZMod (p^4))^3*aperyZetaTwo j := by
    have hk : (K:ZMod (p^4))=(3:ZMod (p^4))⁻¹*HarmonicLift.b (HarmonicLift.U p) (p-1) :=
      ZMod.natCast_zmod_val _
    rw [hk]
    exact RawBlocks.raw_digit_mod_four_all hp7 hj
  intro m
  simp only [Nat.cast_one,zpow_neg_one]
  rw [coeff_kernel_mod_iff hp7 m]
  rcases m with _|m
  · simp [conv]
  have he : (p:R)^2=0 := by rw [←Nat.cast_pow,ZMod.natCast_self]
  have hep : (p:R)*(p:R)=0 := by rwa [←sq]
  rw [combined hp.pos (Nat.succ_pos m) (Bridge.B p) (modF hp7) (modG hp7) (Bridge.a p) D
    (Bridge.raw p K) (p:R) q he hep (modF_zero hp7)
    (Bridge.f_digit hp7 _ (Bridge.divide_five hp7 J (Digits.raw_digit hp)))
    (Bridge.g_digit hp7 K hr) Bridge.B_lucas hq]
  linear_combination pair (m+1) (Bridge.B p) (Bridge.B p)*hcan

private theorem PreviousHelpers.coeff_defect_multiple {p j : ℕ} [pp : Fact p.Prime] (hp7 : 7≤p) (hj : 0<j) :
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

/- heightthree.kernel.FirstOrderTwo -/
section

open PowerSeries A362728Taylor

open A362728.HeightTwo
namespace A362728.HeightThree

theorem first_order_two {p n : ℕ} [pp : Fact p.Prime] (hp7 : 7≤p) (hn : 0<n)
    (E V F : PowerSeries ℚ) (hE : X*derivative ℚ E=E*V) (e0 : constantCoeff E=1)
    (hF : X*derivative ℚ F=V-expand p pp.out.ne_zero V) (f0 : constantCoeff F=0)
    (fint : ∀ k, padicNorm p (coeff k F) ≤ 1) :
    ∃ R : PowerSeries ℚ, bound p 4 R ∧
      E^(n*p^2) = expand p pp.out.ne_zero (E^(n*p)) * (1+C ((n:ℚ)*p^2)*F+R) := by
  let x : ℚ := (n:ℚ)*p^2
  let U := rescale x (exp ℚ)
  let A : PowerSeries ℚ := U - (1+C x*X)
  let D : PowerSeries ℚ := U - (1+C x*X+C (x^2/2)*X^2)
  have hd : bound p 6 D := by
    intro k
    have ht := tail_series_bound (p:=p) (n:=n) (r:=2) hp7 hn (by decide) k
    norm_num only [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,Int.reduceMul] at ht ⊢
    exact ht
  have two : padicNorm p (2:ℚ)=1 := (padicNorm.nat_eq_one_iff 2).mpr
    (Nat.not_dvd_of_pos_of_lt (by decide) (by omega))
  have hhalf : padicNorm p (1/2:ℚ) ≤ 1 := by rw [padicNorm.div,padicNorm.one,two]; norm_num
  have hx2 : bound p 4 (C (x^2/2)*X^2) := by
    have h := bound_C_nat_scale (p:=p) (n^2) 4 _ hhalf
    rw [show (p:ℚ)^4*(n^2:ℕ)*(1/2)=x^2/2 by dsimp [x]; push_cast; ring] at h
    have hX : bound p 0 (X^2) := by
      intro k
      rw [coeff_X_pow]
      split_ifs <;> simp [padicNorm.zero]
    exact bound_mul (p:=p) (s:=4) (t:=0) (A:=C (x^2/2)) (B:=X^2) h hX
  have ha : bound p 4 A := by
    rw [show A=D+C (x^2/2)*X^2 by dsimp [A,D]; ring]
    exact bound_add (bound_weaken hd (by decide)) hx2
  have hs : HasSubst F := HasSubst.of_constantCoeff_zero f0
  refine ⟨A.subst F,fun k => subst_bound hs (by positivity) ha fint k, ?_⟩
  have ef := factor_powers pp.out.ne_zero E V F hE e0 hF f0 (n*p)
  rw [show p*(n*p)=n*p^2 by ring,Nat.cast_mul,Nat.cast_pow] at ef
  rw [ef]
  congr 1
  dsimp only [A]
  rw [subst_sub hs,subst_add hs,subst_mul hs,subst_X hs]
  simp [←coe_substAlgHom hs,U,x]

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
namespace DigitHelpers
end DigitHelpers
open DigitHelpers

private theorem DigitHelpers.coeff_conv_three (A B : PowerSeries ℚ) (k : ℕ) (b0 : coeff 0 B=0) :
    coeff k (A*B)=conv k (fun j => coeff j A) (fun j => coeff j B) := by
  rw [coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,sum_range_succ]
  simp only [Nat.sub_self,b0,mul_zero,add_zero,conv]

private theorem DigitHelpers.map_conv_three {R S : Type*} [CommRing R] [CommRing S] (h : R →+* S)
    (k : ℕ) (a b : ℕ → R) : h (conv k a b)=conv k (fun i => h (a i)) (fun i => h (b i)) := by
  simp only [conv,map_sum,map_mul]

private theorem DigitHelpers.conv_div (s : ℕ) (p : ℕ) (k : ℕ) (f g : ℕ → ℚ) :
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
    coeff_conv_three _ _ _ f2,coeff_conv_three _ _ _ f1,pow_two F,coeff_conv_three _ _ _ f0,conv_div,conv_div]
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

noncomputable def digitF {p : ℕ} [Fact p.Prime] (hp7 : 7≤p) (j : ℕ) : ZMod (p^3) :=
  PadicInt.toZModPow 3 (liftF hp7 j)

noncomputable def digitG {p : ℕ} [Fact p.Prime] (hp7 : 7≤p) (j : ℕ) : ZMod (p^3) :=
  PadicInt.toZModPow 3 (liftG hp7 j)

noncomputable def digitJ {p : ℕ} [Fact p.Prime] (hp7 : 7≤p) (j : ℕ) : ZMod (p^3) :=
  PadicInt.toZModPow 3 (liftJ hp7 j)

/-- The remaining height-three digit is detected by three finite sums in ℤ/p³ℤ. -/
theorem coeff_kernel_three_mod_iff {p : ℕ} [pp : Fact p.Prime] (hp7 : 7≤p) (m : ℕ) :
    padicNorm p (coeff m (kernelThree p (defect p pp.out))) ≤ (p:ℚ)⁻¹ ↔
      2*(p:ZMod (p^3))^2*conv (p*m) (digitF hp7) (digitJ hp7)+
      2*(p:ZMod (p^3))*conv (p*(p*m)) (digitF hp7) (digitG hp7)+
      conv (p*(p*(p*m))) (digitF hp7) (digitF hp7)=0 := by
  let F := defect p pp.out
  let W : ℤ_[p] := 2*p^2*conv (p*m) (liftF hp7) (liftJ hp7)+
    2*p*conv (p*(p*m)) (liftF hp7) (liftG hp7)+conv (p*(p*(p*m))) (liftF hp7) (liftF hp7)
  have hw : PadicInt.toZModPow 3 W = 2*(p:ZMod (p^3))^2*conv (p*m) (digitF hp7) (digitJ hp7)+
      2*(p:ZMod (p^3))*conv (p*(p*m)) (digitF hp7) (digitG hp7)+
      conv (p*(p*(p*m))) (digitF hp7) (digitF hp7) := by
    simp only [W,map_add,map_mul,map_ofNat,map_natCast,map_pow,map_conv_three]; rfl
  have hq := scaled_kernel_three p m pp.out.pos F (by rw [coeff_zero_eq_constantCoeff_apply,defect_zero])
  have hcast : (W:ℚ_[p])=((2*(p:ℚ)^2*coeff m (kernelThree p F):ℚ):ℚ_[p]) := by
    rw [hq]
    change (PadicInt.Coe.ringHom (p:=p)) W = (Rat.castHom ℚ_[p]) _
    simp only [W,map_add,map_mul,map_ofNat,map_natCast,map_pow,map_conv_three]; rfl
  rw [←hw,←RingHom.mem_ker,PadicInt.ker_toZModPow,←PadicInt.norm_le_pow_iff_mem_span_pow,
    PadicInt.norm_def,hcast,Padic.eq_padicNorm]
  have h2 : padicNorm p (2:ℚ)=1 := (padicNorm.nat_eq_one_iff 2).mpr
    (Nat.not_dvd_of_pos_of_lt (by decide) (by omega))
  have hpq : (0:ℚ)<p := by exact_mod_cast pp.out.pos
  change _ ↔ (↑(padicNorm p (2*(p:ℚ)^2*coeff m (kernelThree p F))):ℝ) ≤ _
  have ex : (p:ℝ)^(-(3:ℕ):ℤ)=((((p:ℚ)⁻¹)^2*(p:ℚ)⁻¹:ℚ):ℝ) := by
    rw [zpow_neg,zpow_natCast,Rat.cast_mul,Rat.cast_pow,Rat.cast_inv,Rat.cast_natCast,←pow_succ,inv_pow]
  rw [ex,Rat.cast_le,padicNorm.mul,padicNorm.mul,h2,IsAbsoluteValue.abv_pow (padicNorm p),
    padicNorm.padicNorm_p_of_prime,one_mul]
  exact (mul_le_mul_iff_of_pos_left (by positivity)).symm

end A362728.HeightThree

end

/- heightthree.kernel.Transport -/
section

open Finset A362728.HeightTwo.Terminating
namespace A362728.HeightThree.Transport
namespace TransportHelpers
end TransportHelpers
open TransportHelpers

variable {R : Type*} [CommRing R]

/-- The second-order Taylor property along multiples of a nilpotent element. -/
def Jet (P : R) (f : R → R) : Prop :=
  ∃ a b c : R, ∀ t, f t = a+(P*t)*b+(P*t)^2*c

private theorem TransportHelpers.const_jet (P a : R) : Jet P (fun _ => a) :=
  ⟨a,0,0,fun _ => by ring⟩

private theorem TransportHelpers.translate_jet (P : R) : Jet P (fun t => P*t) :=
  ⟨0,1,0,fun _ => by ring⟩

private theorem TransportHelpers.add_jet {P : R} {f g : R → R} (hf : Jet P f) (hg : Jet P g) :
    Jet P (fun t => f t+g t) := by
  obtain ⟨a,b,c,h⟩ := hf
  obtain ⟨d,e,k,l⟩ := hg
  exact ⟨a+d,b+e,c+k,fun t => by simp only [h,l]; ring⟩

private theorem TransportHelpers.sub_jet {P : R} {f g : R → R} (hf : Jet P f) (hg : Jet P g) :
    Jet P (fun t => f t-g t) := by
  obtain ⟨a,b,c,h⟩ := hf
  obtain ⟨d,e,k,l⟩ := hg
  exact ⟨a-d,b-e,c-k,fun t => by simp only [h,l]; ring⟩

private theorem TransportHelpers.mul_jet {P : R} (hP : P^3=0) {f g : R → R} (hf : Jet P f) (hg : Jet P g) :
    Jet P (fun t => f t*g t) := by
  obtain ⟨a,b,c,h⟩ := hf
  obtain ⟨d,e,k,l⟩ := hg
  refine ⟨a*d,b*d+a*e,c*d+b*e+a*k,fun t => ?_⟩
  simp only [h,l]
  linear_combination t^3*(b*k+c*e+P*t*c*k)*hP

private theorem TransportHelpers.sq_jet {P : R} (hP : P^3=0) {f : R → R} (hf : Jet P f) :
    Jet P (fun t => (f t)^2) := by simpa only [pow_two] using mul_jet hP hf hf

private theorem TransportHelpers.flip_jet {P : R} {f : R → R} (hf : Jet P f) :
    Jet P (fun t => f (-1-t)) := by
  obtain ⟨a,b,c,h⟩ := hf
  exact ⟨a-P*b+P^2*c,-b+2*P*c,c,fun t => by simp only [h]; ring⟩

private theorem TransportHelpers.sum_jet {α : Type*} (s : Finset α) (P : R) (f : α → R → R)
    (hf : ∀ i ∈ s, Jet P (f i)) : Jet P (fun t => ∑ i ∈ s, f i t) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [sum_empty] using const_jet P 0
  | insert a s ha ih =>
    simp only [sum_insert ha]
    exact add_jet (hf _ (mem_insert_self ..)) (ih (fun i hi => hf _ (mem_insert_of_mem hi)))

private theorem TransportHelpers.prod_jet {α : Type*} (s : Finset α) {P : R} (hP : P^3=0) (f : α → R → R)
    (hf : ∀ i ∈ s, Jet P (f i)) : Jet P (fun t => ∏ i ∈ s, f i t) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [prod_empty] using const_jet P 1
  | insert a s ha ih =>
    simp only [prod_insert ha]
    exact mul_jet hP (hf _ (mem_insert_self ..)) (ih (fun i hi => hf _ (mem_insert_of_mem hi)))

theorem constant_of_samples {P : R} {f : R → R} (hf : Jet P f) (two : IsUnit (2:R))
    (h1 : f 1=f 0) (hm : f (-1)=f 0) (t : R) : f t=f 0 := by
  obtain ⟨a,b,c,h⟩ := hf
  rw [h,h] at h1 hm ⊢
  apply two.mul_left_cancel
  linear_combination (t+t^2)*h1+(t^2-t)*hm

abbrev R3 (p : ℕ) := ZMod (p^3)

def weight {p : ℕ} (s : R3 p) (k : ℕ) : R3 p :=
  ∏ j ∈ range k, ((((j+1:ℕ):R3 p)⁻¹)^3 - s^2*((((j+1:ℕ):R3 p)⁻¹)^5))

def row (p : ℕ) (s : R3 p) (i : ℕ) : R3 p :=
  ∑ k ∈ range p, Deform.term ((i:R3 p)+s) (s^2) (weight s) k

def vrow (p : ℕ) (s : R3 p) (i : ℕ) := 2*row p s i-row p s (i-1)

private theorem TransportHelpers.cube (p : ℕ) : (p:R3 p)^3=0 := by rw [←Nat.cast_pow,ZMod.natCast_self]

theorem row_jet (p i : ℕ) : Jet (p:R3 p) (fun t => row p (p*t) i) := by
  let P : R3 p := p
  have pc : P^3=0 := cube p
  have tr := translate_jet P
  have s2 := sq_jet pc tr
  have x := add_jet (const_jet P (i:R3 p)) tr
  apply sum_jet
  intro k _
  unfold Deform.term Deform.down Deform.up weight
  apply mul_jet pc
  · apply mul_jet pc
    · apply prod_jet _ pc
      intro j _
      exact sub_jet (const_jet P _) (mul_jet pc s2 (const_jet P _))
    · apply prod_jet _ pc
      intro j _
      exact sub_jet (sq_jet pc (sub_jet x (const_jet P _))) s2
  · apply prod_jet _ pc
    intro j _
    exact add_jet (add_jet x (const_jet P _)) (const_jet P 1)

private theorem TransportHelpers.vrow_jet (p i : ℕ) : Jet (p:R3 p) (fun t => vrow p (p*t) i) :=
  sub_jet (mul_jet (cube p) (const_jet _ 2) (row_jet p i)) (row_jet p (i-1))

private theorem TransportHelpers.nat_unit {p i : ℕ} (hp : p.Prime) (hi : 0 < i) (hip : i < p) : IsUnit (i:R3 p) :=
  (ZMod.isUnit_natCast_iff_not_dvd_pow hp (by decide : 0 < 3)).mpr (Nat.not_dvd_of_pos_of_lt hi hip)

private theorem TransportHelpers.shift_unit {p i : ℕ} (hp : p.Prime) (hi : 0 < i) (hip : i < p) (s : R3 p) (hs : s^3=0) :
    IsUnit ((i:R3 p)+s) :=
  (IsNilpotent.isUnit_add_left_of_commute ⟨3,hs⟩ (nat_unit hp hi hip) (Commute.all _ _))

private theorem TransportHelpers.inv_shift_jet {p i : ℕ} (hp : p.Prime) (hi : 0 < i) (hip : i < p) :
    Jet (p:R3 p) (fun t => ((i:R3 p)+(p:R3 p)*t)⁻¹) := by
  let x : R3 p := i
  have hxi : x*x⁻¹=1 := ZMod.mul_inv_of_unit x (nat_unit hp hi hip)
  refine ⟨x⁻¹,-(x⁻¹)^2,(x⁻¹)^3,fun t => ?_⟩
  let s : R3 p := p*t
  have hs : s^3=0 := by rw [show s^3=(p:R3 p)^3*t^3 by dsimp [s]; ring,cube,zero_mul]
  have hu := shift_unit hp hi hip s hs
  apply hu.mul_left_cancel
  rw [ZMod.mul_inv_of_unit _ hu]
  change 1=(x+s)*(x⁻¹+s*(-(x⁻¹)^2)+s^2*(x⁻¹)^3)
  linear_combination -(1-s*x⁻¹+s^2*(x⁻¹)^2)*hxi - (x⁻¹)^3*hs

def moment (p : ℕ) (t : R3 p) : R3 p :=
  ∑ j ∈ range (p-1), vrow p (p*t) (j+1)*vrow p (p*(-1-t)) (p-(j+1))*((((j+1:ℕ):R3 p)+p*t)⁻¹)^2

theorem moment_jet {p : ℕ} (hp : p.Prime) : Jet (p:R3 p) (moment p) := by
  apply sum_jet
  intro j hj
  have hjp : j+1 < p := by have := mem_range.mp hj; omega
  exact mul_jet (cube p) (mul_jet (cube p) (vrow_jet p _) (flip_jet (vrow_jet p _)))
    (sq_jet (cube p) (inv_shift_jet hp (Nat.succ_pos j) hjp))

theorem moment_reflect_zero {p : ℕ} (hp : p.Prime) (h7 : 7≤p) : moment p (-1)=moment p 0 := by
  unfold moment
  rw [←Finset.sum_range_reflect (fun j => vrow p (p*0) (j+1)*vrow p (p*(-1-0)) (p-(j+1))*
    ((((j+1:ℕ):R3 p)+p*0)⁻¹)^2)]
  apply sum_congr rfl
  intro j hj
  have hjp := mem_range.mp hj
  let k := p-(j+1)
  have hk : (p-1)-1-j+1=k := by dsimp [k]; omega
  have hk2 : p-k=j+1 := by dsimp [k]; omega
  have hc : (k:R3 p)=(p:R3 p)-((j+1:ℕ):R3 p) := Nat.cast_sub (by omega)
  have u := nat_unit hp (show 0 < k by dsimp [k]; omega) (show k < p by dsimp [k]; omega)
  have un := u.neg
  have hei : (-(k:R3 p))⁻¹ = -(k:R3 p)⁻¹ := by
    apply un.mul_left_cancel
    rw [ZMod.mul_inv_of_unit _ un,neg_mul_neg,ZMod.mul_inv_of_unit _ u]
  simp only [mul_neg_one,sub_neg_eq_add,neg_add_cancel,mul_zero,sub_zero,add_zero,hk,hk2]
  rw [show (((j+1:ℕ):R3 p)+ -(p:R3 p))= -(k:R3 p) by rw [hc]; ring,hei,neg_sq]
  ring

theorem moment_constant {p : ℕ} (hp : p.Prime) (h7 : 7≤p) (h : moment p 1=moment p 0)
    (t : R3 p) : moment p t=moment p 0 := by
  have two : IsUnit (2:R3 p) := nat_unit hp (i:=2) (by decide) (by omega)
  exact constant_of_samples (moment_jet hp) two h (moment_reflect_zero hp h7) t

theorem weight_step {p j : ℕ} (hp : p.Prime) (hj : j+1 < p) (s : R3 p) (hs : s^3=0) :
    weight s (j+1)*((j:R3 p)+1)*(((j:R3 p)+1)^2+s^2)=weight s j := by
  let x : R3 p := j+1
  have hx : x*x⁻¹=1 := by
    simpa only [Nat.cast_succ,x] using ZMod.mul_inv_of_unit _ (nat_unit hp (Nat.succ_pos j) hj)
  have step : weight s (j+1)=weight s j*(x⁻¹^3-s^2*x⁻¹^5) := by
    simp only [weight,prod_range_succ _ j,Nat.cast_succ,x]
  rw [step]
  let a := weight s j
  change a*(x⁻¹^3-s^2*x⁻¹^5)*x*(x^2+s^2)=a
  linear_combination a*(1+x*x⁻¹+(x*x⁻¹)^2-s^2*x*x⁻¹^3*(x*x⁻¹+1))*hx -
    a*s*x*x⁻¹^5*hs

private theorem TransportHelpers.term_zero {p i k : ℕ} (hik : i < k) (s : R3 p) :
    Deform.term ((i:R3 p)+s) (s^2) (weight s) k=0 := by
  have hz : Deform.down ((i:R3 p)+s) (s^2) k=0 := prod_eq_zero (mem_range.mpr hik) (by ring)
  rw [Deform.term,hz,mul_zero,zero_mul]

theorem row_truncate {p i : ℕ} (hi : i < p) (s : R3 p) :
    row p s i=∑ k ∈ range (i+1), Deform.term ((i:R3 p)+s) (s^2) (weight s) k := by
  unfold row
  have h := sum_range_add (Deform.term ((i:R3 p)+s) (s^2) (weight s)) (i+1) (p-(i+1))
  rw [show i+1+(p-(i+1))=p by omega] at h
  rw [h]
  rw [Finset.sum_eq_zero (f:=fun j => Deform.term ((i:R3 p)+s) (s^2) (weight s) (i+1+j))
      (fun j _ => term_zero (by omega) s),add_zero]

theorem row_initial {p : ℕ} (h7 : 7≤p) (s : R3 p) (hs : s^3=0) :
    row p s 0=1 ∧ row p s 1=3+5*s := by
  rw [row_truncate (by omega : 0 < p),row_truncate (by omega : 1 < p)]
  norm_num [sum_range_succ,Deform.term,Deform.down,Deform.up,weight,prod_range_succ]
  linear_combination -(5+2*s)*hs

theorem row_rec {p i : ℕ} (hp : p.Prime) (hi : 0 < i) (hip : i+1 < p)
    (s : R3 p) (hs : s^3=0) :
    (((i:R3 p)+s)+1)^2*row p s (i+1)=
    (11*((i:R3 p)+s)*(((i:R3 p)+s)+1)+3)*row p s i+
      ((i:R3 p)+s)^2*row p s (i-1) := by
  let x := (i:R3 p)+s
  have wz := Deform.recurrence x (s^2) (weight s) (p-1)
    (fun j hj => weight_step hp (by omega) s hs) (term_zero (by omega : i < p-1) s)
  rw [show p-1+1=p by omega] at wz
  have xm : x-1=((i-1:ℕ):R3 p)+s := by dsimp [x]; rw [Nat.cast_sub (by omega : 1 ≤ i)]; push_cast; ring
  have xp : x+1=((i+1:ℕ):R3 p)+s := by dsimp [x]; push_cast; ring
  simp only [xp,xm] at wz
  change Deform.ca x (s^2)*row p s (i+1)=Deform.cb x (s^2)*row p s i+
    Deform.cc x (s^2)*row p s (i-1) at wz
  have h4 : (s^2)^2=0 := by linear_combination s*hs
  simp only [Deform.ca,Deform.cb,Deform.cc,h4,mul_zero,zero_mul,add_zero,sub_zero] at wz
  have ux := shift_unit hp hi (by omega) s hs
  have uy : IsUnit (x+1) := xp.symm ▸ shift_unit hp (Nat.succ_pos i) hip s hs
  apply ((ux.pow 2).mul (uy.pow 3)).mul_left_cancel
  change (x^2*(x+1)^3)*((x+1)^2*_)=(x^2*(x+1)^3)*((11*x*(x+1)+3)*_+x^2*_)
  linear_combination wz

def second (p : ℕ) : ℕ → R3 p
  | 0 => 0
  | 1 => 1
  | k+2 => ((((k:R3 p)+2)⁻¹)^2)*
      ((11*((k:R3 p)+1)*((k:R3 p)+2)+3)*second p (k+1)+((k:R3 p)+1)^2*second p k)

theorem second_rec {p i : ℕ} (hp : p.Prime) (hi : 0 < i) (hip : i+1 < p) :
    ((i:R3 p)+1)^2*second p (i+1) =
      (11*(i:R3 p)*((i:R3 p)+1)+3)*second p i+(i:R3 p)^2*second p (i-1) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi.ne'
  have u := nat_unit hp (Nat.succ_pos (k+1)) hip
  have hx := ZMod.mul_inv_of_unit _ u
  simp only [Nat.cast_succ] at hx ⊢
  rw [show (k:R3 p)+1+1=(k:R3 p)+2 by ring] at hx ⊢
  rw [second]
  rw [←mul_assoc,←mul_pow,hx,one_pow,one_mul]
  rfl

/-- Any multiple of s² transfers a solution of the unshifted recurrence to
the equation translated by s in a ring where s³ vanishes. -/
private theorem TransportHelpers.translated_correction {x s a b c : R} (hs : s^3=0)
    (hr : (x+1)^2*a=(11*x*(x+1)+3)*b+x^2*c) :
    (x+s+1)^2*(s^2*a) = (11*(x+s)*(x+s+1)+3)*(s^2*b)+(x+s)^2*(s^2*c) := by
  linear_combination s^2*hr+((2*x+s+2)*a-11*(2*x+s+1)*b-(2*x+s)*c)*hs

def boundary (p t : ℕ) : R3 p := B (R3 p) (p*t-1)-2*B (R3 p) (p*t)

theorem block {p : ℕ} (hp : p.Prime) (h7 : 7≤p) (t i : ℕ) (hi : i < p) :
    B (R3 p) (p*t+i)=B (R3 p) (p*t)*row p ((p*t:ℕ):R3 p) i +
      ((p*t:ℕ):R3 p)^2*boundary p t*second p i := by
  let s : R3 p := (p*t:ℕ)
  let b := B (R3 p) (p*t)
  let d := boundary p t
  have hs : s^3=0 := by dsimp [s]; rw [Nat.cast_mul,mul_pow,cube,zero_mul]
  obtain ⟨r0,r1⟩ := row_initial h7 s hs
  change B (R3 p) (p*t+i)=b*row p s i+s^2*d*second p i
  induction i using Nat.twoStepInduction with
  | zero => rw [r0]; simp [second,b]
  | one =>
    have hb := apery_rec (R:=R3 p) (p*t)
    change (s+1)^2*B (R3 p) (p*t+1)=(11*s*(s+1)+3)*b+s^2*B (R3 p) (p*t-1) at hb
    have u : IsUnit (s+1) := by
      have := shift_unit hp (i:=1) (by decide) (by omega) s hs
      simpa only [Nat.cast_one,add_comm] using this
    apply (u.pow 2).mul_left_cancel
    rw [r1,second,mul_one]
    change _=(s+1)^2*(b*(3+5*s)+s^2*(B (R3 p) (p*t-1)-2*b))
    linear_combination hb-(5*b+(s+2)*(B (R3 p) (p*t-1)-2*b))*hs
  | more k prev curr =>
    have hprev := prev (by omega)
    have hcurr := curr (by omega)
    have hb := apery_rec (R:=R3 p) (p*t+(k+1))
    rw [show p*t+(k+1)+1=p*t+(k+2) by omega,
      show p*t+(k+1)-1=p*t+k by omega,hcurr,hprev,Nat.cast_add] at hb
    have hr := row_rec hp (i:=k+1) (by omega) hi s hs
    have hc := translated_correction hs (second_rec hp (i:=k+1) (by omega) hi)
    simp only [Nat.add_sub_cancel] at hr hc
    have u := shift_unit hp (Nat.succ_pos (k+1)) hi s hs
    apply (u.pow 2).mul_left_cancel
    change (((k+2:ℕ):R3 p)+s)^2*B (R3 p) (p*t+(k+2)) =
      (((k+2:ℕ):R3 p)+s)^2*(b*row p s (k+2)+s^2*d*second p (k+2))
    change (s+((k+1:ℕ):R3 p)+1)^2*B (R3 p) (p*t+(k+2)) = _ at hb
    change _=(11*(s+((k+1:ℕ):R3 p))*(s+((k+1:ℕ):R3 p)+1)+3)*
      (b*row p s (k+1)+s^2*d*second p (k+1))+
      (s+((k+1:ℕ):R3 p))^2*(b*row p s k+s^2*d*second p k) at hb
    push_cast at hb hr hc ⊢
    linear_combination hb-b*hr-d*hc

theorem raw_block {p : ℕ} (hp : p.Prime) (h7 : 7≤p) (t i : ℕ) (hi : 0 < i) (hip : i < p) :
    5*(OMA.S_oeis_a362728.A108628 (p*t+i-1):R3 p) =
    B (R3 p) (p*t)*vrow p ((p*t:ℕ):R3 p) i +
    ((p*t:ℕ):R3 p)^2*boundary p t*(2*second p i-second p (i-1)) := by
  have h := congrArg (fun m : ℕ => (m:R3 p)) (five_mul_a108628 (p*t+i-1))
  rw [show p*t+i-1+1=p*t+i by omega] at h
  rw [show p*t+i-1=p*t+(i-1) by omega] at h ⊢
  push_cast at h
  change 5*(OMA.S_oeis_a362728.A108628 (p*t+(i-1)):R3 p)+B (R3 p) (p*t+(i-1))=
    2*B (R3 p) (p*t+i) at h
  rw [block hp h7 t i hip,block hp h7 t (i-1) (by omega)] at h
  unfold vrow
  linear_combination h

end A362728.HeightThree.Transport

end

/- heightthree.MixedMoment -/
section

open Finset OMA.S_oeis_a362728
namespace A362728.HeightThree.Mixed
namespace MixedMomentHelpers
end MixedMomentHelpers
open MixedMomentHelpers
open HeightTwo.Terminating

def solution {R : Type*} [CommRing R] (u : ℕ → R) (k : ℕ) : Prop :=
  ((k:R)+1)^2*u (k+1)=(11*(k:R)*((k:R)+1)+3)*u k+(k:R)^2*u (k-1)

private lemma MixedMomentHelpers.nonzero {p k : ℕ} [Fact p.Prime] (h : 0<k) (hk : k<p) :
    (k:ZMod p) ≠ 0 := fun e => Nat.not_dvd_of_pos_of_lt h hk ((ZMod.natCast_eq_zero_iff _ _).mp e)

private lemma MixedMomentHelpers.casoratian {p : ℕ} [Fact p.Prime] (_hp : 7≤p) (S : ℕ → ZMod p)
    (s0 : S 0=0) (s1 : S 1=1)
    (rec : ∀ k, 0<k → k+1<p → solution S k) (j : ℕ) (hj : j+1<p) :
    ((j:ZMod p)+1)^2*(B (ZMod p) j*S (j+1)-B (ZMod p) (j+1)*S j)=(-1)^j := by
  induction j with
  | zero => norm_num [s0,s1,B,aperyZetaTwo]
  | succ j ih =>
    have h := rec (j+1) (by omega) hj
    have b := apery_rec (R:=ZMod p) (j+1)
    have g := ih (by omega)
    unfold solution at h
    simp only [Nat.cast_succ,Nat.add_sub_cancel] at h b ⊢
    rw [pow_succ (-1:ZMod p)]
    linear_combination B (ZMod p) (j+1)*h - S (j+1)*b - g

private theorem MixedMomentHelpers.reflect_solution {p : ℕ} [Fact p.Prime] (hp : 7≤p) (S : ℕ → ZMod p)
    (s0 : S 0=0) (s1 : S 1=1)
    (rec : ∀ k, 0<k → k+1<p → solution S k) (i : ℕ) (hi : i<p) :
    S (p-1-i)=(-1)^i*(S (p-1)*B (ZMod p) i-S i) := by
  let T (k : ℕ) := S (p-1)*B (ZMod p) k-S k
  change S (p-1-i)=(-1)^i*T i
  induction i using Nat.twoStepInduction with
  | zero => simp [T,s0,B,aperyZetaTwo]
  | one =>
    have wr := casoratian hp S s0 s1 rec (p-2) (by omega)
    have b0 := Reflection.apery_reflect (p:=p) 0 (by omega)
    have b1 := Reflection.apery_reflect (p:=p) 1 (by omega)
    have sg : (-1:ZMod p)^(p-2) = -1 := (show Odd (p-2) by
      obtain ⟨k,hk⟩ := (Fact.out : p.Prime).odd_of_ne_two (by omega)
      exact ⟨k-1,by omega⟩).neg_one_pow
    have eq : p-2+1=p-1 := by omega
    have ix : p-1-1=p-2 := by omega
    have hcast : ((p-2:ℕ):ZMod p) = -2 := by
      rw [Nat.cast_sub (by omega : 2≤p)]; simp
    rw [hcast,eq,sg] at wr
    have bz : aperyZetaTwo 0=1 := by decide +kernel
    have bo : aperyZetaTwo 1=3 := by decide +kernel
    simp only [Nat.sub_zero,pow_zero,one_mul,bz,Nat.cast_one] at b0
    simp only [ix,pow_one,bo,Nat.cast_ofNat,neg_one_mul] at b1
    change S (p-1-1)=(-1:ZMod p)^1*(S (p-1)*(aperyZetaTwo 1:ZMod p)-S 1)
    rw [ix,s1]
    unfold B at wr
    rw [b0,b1] at wr
    rw [bo]
    push_cast
    linear_combination -wr
  | more k a b =>
    have a' := a (by omega)
    have b' := b (by omega)
    have kr := rec (k+1) (by omega) hi
    have br := apery_rec (R:=ZMod p) (k+1)
    have mir := rec (p-2-k) (by omega) (by omega)
    have subc : ((p-2-k:ℕ):ZMod p) = -((k:ZMod p)+2) := by
      rw [Nat.cast_sub (by omega : k≤p-2),Nat.cast_sub (by omega : 2≤p)]
      simp; ring
    unfold solution at kr mir
    have e1 : p-2-k+1=p-1-k := by omega
    have e2 : p-2-k-1=p-1-(k+2) := by omega
    have e3 : p-2-k=p-1-(k+1) := by omega
    rw [subc,e1,e2,e3,a',b'] at mir
    have un := nonzero (p:=p) (k:=k+2) (by omega) (by omega)
    push_cast at un
    apply mul_left_cancel₀ (pow_ne_zero 2 un)
    dsimp only [T] at mir ⊢
    simp only [Nat.cast_succ,Nat.add_sub_cancel,pow_succ (-1:ZMod p)] at br kr mir ⊢
    linear_combination -mir + (-1:ZMod p)^k*(kr-S (p-1)*br)

def V {R : Type*} [CommRing R] (u : ℕ → R) (i : ℕ) := 2*u i-u (i-1)

private theorem MixedMomentHelpers.inv4_zero {p : ℕ} [pp : Fact p.Prime] (hp : 7≤p) :
    (∑ j ∈ range (p-1), (((j:ZMod p)+1)^4)⁻¹)=0 := by
  let f := fun x : ZMod p => (x^4)⁻¹
  have hr : (∑ i ∈ range p, f (i:ZMod p)) = ∑ x : ZMod p, f x := by
    rw [← Fin.sum_univ_eq_sum_range]
    have h (i : Fin p) : (i.val : ZMod p)=ZMod.finEquiv p i := by
      cases p with
      | zero => exact (pp.out.ne_zero rfl).elim
      | succ _ => exact Fin.ext (Nat.mod_eq_of_lt i.isLt)
    simp_rw [h]
    exact (ZMod.finEquiv p).toEquiv.sum_comp f
  let I : ZMod p ≃ ZMod p := ⟨fun x => x⁻¹, fun x => x⁻¹, inv_inv, inv_inv⟩
  have hi : (∑ x : ZMod p, f x)=∑ x : ZMod p, x^4 := by
    calc
      _ = ∑ x : ZMod p, x⁻¹ ^ 4 := sum_congr rfl (fun x _ => (inv_pow x 4).symm)
      _ = _ := I.sum_comp (fun x : ZMod p => x^4)
  have hz := FiniteField.sum_pow_lt_card_sub_one (ZMod p) 4 (by simpa using (show 4 < p-1 by omega))
  have hh : (∑ i ∈ range ((p-1)+1), f (i:ZMod p))=0 := by
    simpa only [show p-1+1=p by omega] using hr.trans (hi.trans hz)
  rw [sum_range_succ'] at hh
  simpa [f] using hh

private lemma MixedMomentHelpers.V_raw {p : ℕ} (j : ℕ) :
    V (B (ZMod p)) (j+1)=5*(A108628 j:ZMod p) := by
  have h := congrArg (fun m : ℕ => (m:ZMod p)) (five_mul_a108628 j)
  push_cast at h
  simp only [V,B,Nat.add_sub_cancel]
  linear_combination -h

private lemma MixedMomentHelpers.baseline {p : ℕ} [Fact p.Prime] (hp : 7≤p) :
    (∑ j ∈ range (p-1), V (B (ZMod p)) (j+1)*V (B (ZMod p)) (p-1-j)/((j:ZMod p)+1)^2)=0 := by
  let f (k : ℕ) := (A108628 (k-1):ZMod p)*(A108628 (p-k-1):ZMod p)/(k:ZMod p)^2
  have h : (∑ k ∈ range ((p-1)+1), f k)=0 := by
    simpa only [show p-1+1=p by omega,f] using first_moment_zero hp
  rw [sum_range_succ'] at h
  have hz : f 0=0 := by simp [f]
  rw [hz,add_zero] at h
  calc
    _ = 25*∑ j ∈ range (p-1), f (j+1) := by
      rw [mul_sum]; apply sum_congr rfl; intro j hj
      have hlt := mem_range.mp hj
      rw [show p-1-j=(p-1-j-1)+1 by omega,V_raw,V_raw]
      simp only [f,Nat.add_sub_cancel,Nat.cast_succ,show p-(j+1)-1=p-1-j-1 by omega]
      ring
    _ = 0 := by rw [h,mul_zero]

/-- Mixed first moment for the second solution of the Apéry recurrence. -/
theorem mixed_zero {p : ℕ} [Fact p.Prime] (hp : 7≤p) (S : ℕ → ZMod p)
    (s0 : S 0=0) (s1 : S 1=1) (rec : ∀ k, 0<k → k+1<p → solution S k) :
    (∑ j ∈ range (p-1), V S (j+1)*V (B (ZMod p)) (p-1-j)/((j:ZMod p)+1)^2)=0 := by
  let b := B (ZMod p)
  let f (j : ℕ) := V S (j+1)*V b (p-1-j)/((j:ZMod p)+1)^2
  let g (j : ℕ) := V b (j+1)*V b (p-1-j)/((j:ZMod p)+1)^2
  have pair (j : ℕ) (hj : j<p-1) : f j+f (p-1-1-j) =
      S (p-1)*g j + 5*(((j:ZMod p)+1)^4)⁻¹ := by
    have ix : p-1-1-j+1=p-1-j := by omega
    have iy : p-1-(p-1-1-j)=j+1 := by omega
    have iz : p-1-j-1=p-1-(j+1) := by omega
    have cx : ((p-1-1-j:ℕ):ZMod p)+1= -((j:ZMod p)+1) := by
      rw [Nat.cast_sub (by omega : j≤p-1-1), Nat.cast_sub (by omega : 1≤p-1),
        Nat.cast_sub (by omega : 1≤p)]; simp; ring
    have a : b (p-1-j)=(-1)^j*b j := Reflection.apery_reflect _ (by omega)
    have a' : b (p-1-(j+1))=(-1)^(j+1)*b (j+1) := Reflection.apery_reflect _ (by omega)
    have c := reflect_solution hp S s0 s1 rec j (by omega)
    have c' := reflect_solution hp S s0 s1 rec (j+1) (by omega)
    have w := casoratian hp S s0 s1 rec j (by omega)
    change ((j:ZMod p)+1)^2*(b j*S (j+1)-b (j+1)*S j)=(-1)^j at w
    change S (p-1-j)=(-1)^j*(S (p-1)*b j-S j) at c
    change S (p-1-(j+1))=(-1)^(j+1)*(S (p-1)*b (j+1)-S (j+1)) at c'
    have sg : (-1:ZMod p)^j*(-1)^j=1 := by rw [←mul_pow]; norm_num
    have hu : (j:ZMod p)+1≠0 := by exact_mod_cast nonzero (p:=p) (k:=j+1) (by omega) (by omega)
    dsimp only [f,g]
    rw [ix,iy,cx,neg_sq]
    simp only [V,Nat.add_sub_cancel,iz,a,a',c,c',pow_succ (-1:ZMod p)]
    field_simp [hu]
    linear_combination 5*(-1:ZMod p)^j*w + 5*sg
  have paired := sum_congr rfl (fun j hj => pair j (mem_range.mp hj))
  rw [sum_add_distrib,sum_range_reflect,sum_add_distrib,←mul_sum,←mul_sum,inv4_zero hp,
    show (∑ j ∈ range (p-1), g j)=0 from baseline hp,mul_zero,mul_zero,add_zero] at paired
  change (∑ j ∈ range (p-1), f j)=0
  have h2 : (2:ZMod p)≠0 := nonzero (p:=p) (k:=2) (by decide) (by omega)
  exact (mul_eq_zero.mp (show 2*(∑ j ∈ range (p-1), f j)=0 by linear_combination paired)).resolve_left h2

end A362728.HeightThree.Mixed

end

/- heightthree.kernel.Square -/
section

open Finset PowerSeries OMA.S_oeis_a362728
open A362728.HeightTwo A362728.HeightTwo.Blocks A362728.HeightTwo.Terminating
open A362728.HeightThree.Transport
namespace A362728.HeightThree.Square
namespace SquareHelpers
end SquareHelpers
open SquareHelpers

def red (p : ℕ) : R3 p →+* ZMod p := ZMod.castHom (dvd_pow_self p (by decide)) _

private theorem SquareHelpers.cubic (p : ℕ) : (p:R3 p)^3=0 := by rw [←Nat.cast_pow,ZMod.natCast_self]

private theorem SquareHelpers.lift_zero {p : ℕ} {a : R3 p} (ha : red p a=0) : (p:R3 p)^2*a=0 := by
  obtain ⟨c,rfl⟩ := ZMod.intCast_surjective a
  rw [map_intCast] at ha
  obtain ⟨k,hk⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp ha
  rw [hk,Int.cast_mul,Int.cast_natCast]
  linear_combination (k:R3 p)*cubic p

private theorem SquareHelpers.red_jet {p : ℕ} {f : R3 p → R3 p} (hf : Jet (p:R3 p) f) (t : R3 p) :
    red p (f t)=red p (f 0) := by
  obtain ⟨a,b,c,h⟩ := hf
  rw [h,h]
  simp

private theorem SquareHelpers.red_row {p i : ℕ} (hp : p.Prime) (h7 : 7≤p) (hi : i < p) (t : R3 p) :
    red p (row p (p*t) i)=B (ZMod p) i := by
  have h := block hp h7 0 i hi
  have b0 : aperyZetaTwo 0=1 := by decide +kernel
  simp only [mul_zero,zero_add,Nat.cast_zero,zero_pow (by decide : 2≠0),zero_mul,
    add_zero,B,b0,Nat.cast_one,one_mul] at h
  rw [red_jet (row_jet p i) t,mul_zero,←h,map_natCast]

private theorem SquareHelpers.red_vrow {p i : ℕ} (hp : p.Prime) (h7 : 7≤p) (hi : i < p) (t : R3 p) :
    red p (vrow p (p*t) i)=Mixed.V (B (ZMod p)) i := by
  simp only [vrow,map_sub,map_mul,map_ofNat,red_row hp h7 hi,red_row hp h7 (by omega : i-1 < p),Mixed.V]

def w (p i : ℕ) : R3 p := 2*second p i-second p (i-1)

def den (p : ℕ) (t : R3 p) (i : ℕ) : R3 p := (((i:R3 p)+p*t)⁻¹)^2

private theorem SquareHelpers.shifted_unit {p i : ℕ} (hp : p.Prime) (hi : 0 < i) (hip : i < p) (t : R3 p) :
    IsUnit ((i:R3 p)+p*t) := by
  have hu := (ZMod.isUnit_natCast_iff_not_dvd_pow hp (by decide : 0 < 3)).mpr
    (Nat.not_dvd_of_pos_of_lt hi hip)
  have hn : IsNilpotent ((p:R3 p)*t) := ⟨3,by rw [mul_pow,cubic,zero_mul]⟩
  exact hn.isUnit_add_left_of_commute hu (Commute.all _ _)

private theorem SquareHelpers.red_den {p i : ℕ} [pp : Fact p.Prime] (hi : 0 < i) (hip : i < p) (t : R3 p) :
    red p (den p t i)=((i:ZMod p)⁻¹)^2 := by
  have h := congrArg (red p) (ZMod.mul_inv_of_unit _ (shifted_unit pp.out hi hip t))
  simp only [map_mul,map_add,map_natCast,map_one,ZMod.natCast_self,zero_mul,add_zero] at h
  have he : red p (((i:R3 p)+p*t)⁻¹)=(i:ZMod p)⁻¹ :=
    eq_inv_of_mul_eq_one_left (by simpa only [mul_comm] using h)
  rw [den,map_pow,he]

def mixLeft (p : ℕ) (t : R3 p) : R3 p :=
  ∑ j ∈ range (p-1), w p (j+1)*vrow p (p*(-1-t)) (p-(j+1))*den p t (j+1)

def mixRight (p : ℕ) (t : R3 p) : R3 p :=
  ∑ j ∈ range (p-1), vrow p (p*t) (j+1)*w p (p-(j+1))*den p t (j+1)

private theorem SquareHelpers.red_second {p : ℕ} [pp : Fact p.Prime] {i : ℕ} (hi : 0 < i) (hip : i+1 < p) :
    Mixed.solution (fun k => red p (second p k)) i := by
  have h := congrArg (red p) (second_rec pp.out hi hip)
  simpa only [Mixed.solution,map_pow,map_mul,map_add,map_natCast,map_ofNat,map_one] using h

private theorem SquareHelpers.left_zero {p : ℕ} [pp : Fact p.Prime] (h7 : 7≤p) (t : R3 p) :
    (p:R3 p)^2*mixLeft p t=0 := by
  apply lift_zero
  have h := Mixed.mixed_zero h7 (fun j => red p (second p j)) (by simp [second]) (by simp [second])
    (fun _ hi hip => red_second hi hip)
  rw [mixLeft,map_sum]
  convert h using 1
  apply sum_congr rfl
  intro j hj
  have hjp := mem_range.mp hj
  rw [show p-(j+1)=p-1-j by omega]
  simp only [map_mul,red_vrow pp.out h7 (by omega : p-1-j < p),red_den (p:=p) (Nat.succ_pos j) (by omega) t,
    w,map_sub,map_ofNat,Mixed.V,Nat.cast_succ,div_eq_mul_inv,inv_pow]

private theorem SquareHelpers.right_zero {p : ℕ} [pp : Fact p.Prime] (h7 : 7≤p) (t : R3 p) :
    (p:R3 p)^2*mixRight p t=0 := by
  apply lift_zero
  have h := Mixed.mixed_zero h7 (fun j => red p (second p j)) (by simp [second]) (by simp [second])
    (fun _ hi hip => red_second hi hip)
  rw [mixRight,map_sum]
  nth_rw 1 [←sum_range_reflect] at h
  convert h using 1
  apply sum_congr rfl
  intro j hj
  have hjp := mem_range.mp hj
  have a : p-1-1-j+1=p-(j+1) := by omega
  have b : p-1-(p-1-1-j)=j+1 := by omega
  have hc : ((p-1-1-j:ℕ):ZMod p)+1= -((j+1:ℕ):ZMod p) := by
    rw [←Nat.cast_succ]
    change ((p-1-1-j+1:ℕ):ZMod p)=_
    rw [a,Nat.cast_sub (by omega : j+1 ≤ p),ZMod.natCast_self,zero_sub]
  rw [a,b,hc,neg_sq]
  simp only [map_mul,red_vrow pp.out h7 (by omega : j+1 < p),red_den (p:=p) (Nat.succ_pos j) (by omega) t,
    w,map_sub,map_ofNat,Mixed.V,div_eq_mul_inv,inv_pow]
  ring

theorem digitF_unit {p j : ℕ} [pp : Fact p.Prime] (hp7 : 7≤p) (hj : ¬p∣j) :
    digitF hp7 j*(j:R3 p)=Bridge.rawC j := by
  have hz : liftF hp7 j*(j:ℤ_[p])=Bridge.rawC j := by
    apply PadicInt.ext
    rw [PadicInt.coe_mul,PadicInt.coe_natCast,PadicInt.coe_natCast]
    change ((coeff j (A362728.PrimeIndex.defect p pp.out):ℚ):ℚ_[p])*(j:ℚ_[p])=(Bridge.rawC j:ℚ_[p])
    simpa only [Rat.cast_mul,Rat.cast_natCast] using congrArg (fun q : ℚ => (q:ℚ_[p])) (Bridge.coeffF_unit hj)
  simpa only [map_mul,map_natCast,digitF] using congrArg (PadicInt.toZModPow 3) hz

theorem digitF_multiple {p : ℕ} [pp : Fact p.Prime] (h7 : 7≤p) (j : ℕ) :
    digitF h7 (p*j)=(p:R3 p)^2*digitG h7 j := by
  have hz : liftF h7 (p*j)=(p:ℤ_[p])^2*liftG h7 j := by
    apply PadicInt.ext
    rw [PadicInt.coe_mul,PadicInt.coe_pow,PadicInt.coe_natCast]
    change ((coeff (p*j) (A362728.PrimeIndex.defect p pp.out):ℚ):ℚ_[p])=
      (p:ℚ_[p])^2*((coeff (p*j) (A362728.PrimeIndex.defect p pp.out)/(p:ℚ)^2:ℚ):ℚ_[p])
    push_cast
    have hp : (p:ℚ_[p])≠0 := Nat.cast_ne_zero.mpr pp.out.ne_zero
    field_simp
  simpa only [map_mul,map_natCast,map_pow,digitF,digitG] using congrArg (PadicInt.toZModPow 3) hz

def d (p t : ℕ) : R3 p := (t:R3 p)^2 * boundary p t

private theorem SquareHelpers.scaledF {p : ℕ} [pp : Fact p.Prime] (h7 : 7≤p) (t i : ℕ) (hi : 0 < i) (hip : i < p) :
    5*digitF h7 (p*t+i)=
    (B (R3 p) (p*t)*vrow p (p*t) i+(p:R3 p)^2*d p t*w p i)*(((i:R3 p)+p*t)⁻¹) := by
  have nd : ¬p∣p*t+i := (Nat.dvd_add_right (dvd_mul_right p t)).not.mpr (Nat.not_dvd_of_pos_of_lt hi hip)
  have hf := digitF_unit h7 nd
  have hr := raw_block pp.out h7 t i hi hip
  simp only [Nat.cast_add,Nat.cast_mul] at hf hr
  have u := shifted_unit pp.out hi hip (t:R3 p)
  apply u.mul_right_cancel
  conv_rhs => rw [mul_assoc,mul_comm (((i:R3 p)+p*t)⁻¹) ((i:R3 p)+p*t),ZMod.mul_inv_of_unit _ u,mul_one]
  unfold w d
  change _=B (R3 p) (p*t)*vrow p (p*t) i+
    (p:R3 p)^2*((t:R3 p)^2*boundary p t)*(2*second p i-second p (i-1))
  linear_combination 5*hf + hr

private theorem SquareHelpers.summand {p : ℕ} [pp : Fact p.Prime] (h7 : 7≤p) (t u i : ℕ) (hi : 0 < i) (hip : i < p)
    (hs : (p:R3 p)*u=p*(-1-(t:R3 p))) :
    25*(digitF h7 (p*t+i)*digitF h7 (p*u+(p-i))) =
    -(B (R3 p) (p*t)*vrow p (p*t) i+(p:R3 p)^2*d p t*w p i)*
     (B (R3 p) (p*u)*vrow p (p*(-1-(t:R3 p))) (p-i)+(p:R3 p)^2*d p u*w p (p-i))*den p t i := by
  have a := scaledF h7 t i hi hip
  have b := scaledF h7 u (p-i) (by omega) (by omega)
  have hc : ((p-i:ℕ):R3 p)+(p:R3 p)*u = -((i:R3 p)+(p:R3 p)*t) := by
    rw [Nat.cast_sub (by omega : i≤p),hs]; ring
  let x := (i:R3 p)+(p:R3 p)*t
  have ux := shifted_unit pp.out hi hip (t:R3 p)
  have hinv : (-x)⁻¹= -x⁻¹ := by
    apply ux.neg.mul_left_cancel
    rw [ZMod.mul_inv_of_unit _ ux.neg,neg_mul_neg,ZMod.mul_inv_of_unit _ ux]
  rw [hc,hs,hinv] at b
  rw [show (25:R3 p)*(digitF h7 (p*t+i)*digitF h7 (p*u+(p-i)))=
      (5*digitF h7 (p*t+i))*(5*digitF h7 (p*u+(p-i))) by ring,a,b]
  dsimp only [den,x]
  ring

private theorem SquareHelpers.block_pair {p : ℕ} [pp : Fact p.Prime] (h7 : 7≤p) (t u : ℕ)
    (hs : (p:R3 p)*u=p*(-1-(t:R3 p))) :
    25*(∑ j ∈ range (p-1), digitF h7 (p*t+(j+1))*digitF h7 (p*u+(p-(j+1)))) =
      -(B (R3 p) (p*t)*B (R3 p) (p*u))*moment p t := by
  let bt := B (R3 p) (p*t)
  let bu := B (R3 p) (p*u)
  let dt := d p t
  let du := d p u
  let P : R3 p := p
  have e : 25*(∑ j ∈ range (p-1), digitF h7 (p*t+(j+1))*digitF h7 (p*u+(p-(j+1)))) =
      -(bt*bu)*moment p t+(-(P^2*dt*bu))*mixLeft p t+(-(P^2*bt*du))*mixRight p t := by
    rw [moment,mixLeft,mixRight,mul_sum,mul_sum,mul_sum,mul_sum,←sum_add_distrib,←sum_add_distrib]
    apply sum_congr rfl
    intro j hj
    have hjp := mem_range.mp hj
    rw [summand h7 t u (j+1) (by omega) (by omega) hs]
    dsimp only [P,dt,du,bt,bu,den]
    linear_combination -((p:R3 p)*d p t*d p u*w p (j+1)*w p (p-(j+1))*
      ((((j+1:ℕ):R3 p)+p*t)⁻¹)^2)*cubic p
  rw [e]
  linear_combination -(dt*bu)*left_zero h7 (t:R3 p)-(bt*du)*right_zero h7 (t:R3 p)

private theorem SquareHelpers.sum_blocks {S : Type*} [AddCommMonoid S] (f : ℕ → S) (p m : ℕ) :
    ∑ i ∈ range (p*m), f i = ∑ t ∈ range m, ∑ j ∈ range p, f (p*t+j) := by
  induction m with
  | zero => simp
  | succ m ih => rw [Nat.mul_succ,sum_range_add,ih,sum_range_succ]

private theorem SquareHelpers.decompose_sq {p : ℕ} [pp : Fact p.Prime] (h7 : 7≤p) (m : ℕ) :
    conv (p*m) (digitF h7) (digitF h7)=
    ∑ t ∈ range m, ∑ j ∈ range (p-1), digitF h7 (p*t+(j+1))*digitF h7 (p*(m-1-t)+(p-(j+1))) := by
  rw [conv,sum_blocks]
  apply sum_congr rfl
  intro t ht
  have htm := mem_range.mp ht
  rw [show range p=range (p-1+1) from congrArg range (by omega),sum_range_succ']
  have zeroTerm : digitF h7 (p*t)*digitF h7 (p*m-p*t)=0 := by
    rw [←Nat.mul_sub,digitF_multiple,digitF_multiple]
    linear_combination (p:R3 p)*digitG h7 t*digitG h7 (m-t)*cubic p
  simp only [add_zero,zeroTerm]
  apply sum_congr rfl
  intro i hi
  have := mem_range.mp hi
  have htop := congrArg (p*·) (show (m-1-t)+1+t=m by omega)
  rw [Nat.mul_add,Nat.mul_add,Nat.mul_one] at htop
  rw [show p*m-(p*t+(i+1))=p*(m-1-t)+(p-(i+1)) by omega]

theorem square_convolution {p : ℕ} [pp : Fact p.Prime] (h7 : 7≤p) (m : ℕ)
    (h : moment p 1=moment p 0) :
    25*conv (p*(p*(p*m))) (digitF h7) (digitF h7)=
      -(moment p 0)*pair (p*(p*m)) (fun t => B (R3 p) (p*t)) (fun t => B (R3 p) (p*t)) := by
  let q := p*(p*m)
  rw [decompose_sq h7 q,pair,mul_sum,mul_sum]
  apply sum_congr rfl
  intro t ht
  have hlt := mem_range.mp ht
  have hsum : q-1-t+1+t=q := by omega
  have c := congrArg (fun v : ℕ => (v:R3 p)) hsum
  push_cast at c
  have z : (p:R3 p)*(q:R3 p)=0 := by
    dsimp [q]; push_cast; linear_combination (m:R3 p)*cubic p
  have hs : (p:R3 p)*(q-1-t:ℕ)=p*(-1-(t:R3 p)) := by linear_combination (p:R3 p)*c+z
  rw [block_pair h7 t (q-1-t) hs,moment_constant pp.out h7 h]
  ring

/-- A single translated moment, its value at the origin, and the ordinary
Apéry boundary congruence evaluate the square for every block length. -/
theorem square_of_scalar {p : ℕ} [pp : Fact p.Prime] (h7 : 7≤p) (m : ℕ) (K : R3 p)
    (h1 : moment p 1=moment p 0) (h0 : moment p 0=5*(p:R3 p)*K)
    (hb : ∀ i, (p:R3 p)*B (R3 p) (p*i)=(p:R3 p)*B (R3 p) i) :
    5*conv (p*(p*(p*m))) (digitF h7) (digitF h7)=
      -(p:R3 p)*K*pair (p*(p*m)) (B (R3 p)) (B (R3 p)) := by
  let q := p*(p*m)
  have h := square_convolution h7 m h1
  rw [h0] at h
  have e : (p:R3 p)*pair q (fun i => B (R3 p) (p*i)) (fun i => B (R3 p) (p*i))=
      (p:R3 p)*pair q (B (R3 p)) (B (R3 p)) := by
    rw [pair,pair,mul_sum,mul_sum]
    apply sum_congr rfl
    intro i _
    linear_combination B (R3 p) (p*(q-1-i))*hb i+B (R3 p) i*hb (q-1-i)
  have u : IsUnit (5:R3 p) := (ZMod.isUnit_natCast_iff_not_dvd_pow pp.out (by decide : 0 < 3)).mpr
    (Nat.not_dvd_of_pos_of_lt (by decide : 0 < 5) (by omega : 5 < p))
  apply u.mul_left_cancel
  dsimp only [q] at e
  linear_combination h-5*K*e

end A362728.HeightThree.Square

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
namespace ShiftHelpers
end ShiftHelpers
open ShiftHelpers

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

private theorem ShiftHelpers.normalizer_step (s : ℚ) (k : ℕ) :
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

/- heightthree.kernel.Sample -/
section

open Finset A362728.HeightThree.Transport
namespace A362728.HeightThree.Sample
namespace SampleHelpers
end SampleHelpers
open SampleHelpers

private theorem SampleHelpers.normalizer_agrees {p : ℕ} (hp : p.Prime) {a : ℚ} {s : R3 p}
    (ha : Residue.agrees a s) (hs : s^3=0) {k : ℕ} (hk : k < p) :
    Residue.agrees (Shift.normalizer a k) (weight s k) := by
  apply Residue.prod
  intro j hj
  have hlt := mem_range.mp hj
  let x : R3 p := j+1
  have hu : IsUnit ((j+1:ℕ):R3 p) :=
    (ZMod.isUnit_natCast_iff_not_dvd_pow hp (by decide : 0 < 3)).mpr
      (Nat.not_dvd_of_pos_of_lt (Nat.succ_pos j) (by omega))
  have hx : x*x⁻¹=1 := by simpa only [x,Nat.cast_succ] using ZMod.mul_inv_of_unit _ hu
  have hr : Residue.agrees ((j:ℚ)+1) x := Residue.add (Residue.nat j) Residue.one
  have h3 := Residue.mul hr (Residue.add (Residue.pow hr 2) (Residue.pow ha 2))
  apply Residue.inverse h3 (by positivity)
  simp only [Nat.cast_succ]
  change x*(x^2+s^2)*(x⁻¹^3-s^2*x⁻¹^5)=1
  linear_combination (1+x*x⁻¹+(x*x⁻¹)^2-s^2*x*x⁻¹^3*(x*x⁻¹+1))*hx-s*x*x⁻¹^5*hs

private theorem SampleHelpers.rows_agree {p i : ℕ} (hp : p.Prime) {a : ℚ} {s : R3 p} (ha : Residue.agrees a s)
    (hs : s^3=0) (hi : i < p) : Residue.agrees (Shift.rows p a (a+i)) (row p s i) := by
  have zero : Deform.term (a+i) (a^2) (Shift.normalizer a) p=0 := by
    have hz : Deform.down (a+i) (a^2) p=0 := prod_eq_zero (mem_range.mpr hi) (by ring)
    simp only [Deform.term,hz,mul_zero,zero_mul]
  rw [Shift.rows,sum_range_succ,zero,add_zero]
  apply Residue.sum
  intro k hk
  have hx : Residue.agrees (a+i) ((i:R3 p)+s) := by rw [add_comm (i:R3 p)]; exact Residue.add ha (Residue.nat i)
  apply Residue.mul
  · apply Residue.mul (normalizer_agrees hp ha hs (mem_range.mp hk))
    apply Residue.prod
    intro j _
    exact Residue.sub (Residue.pow (Residue.sub hx (Residue.nat j)) 2) (Residue.pow ha 2)
  · apply Residue.prod
    intro j _
    exact Residue.add (Residue.add hx (Residue.nat j)) Residue.one

private theorem SampleHelpers.vrow_agrees {p i : ℕ} (hp : p.Prime) {a : ℚ} {s : R3 p}
    (ha : Residue.agrees a s) (hs : s^3=0) (hi : 0 < i) (hip : i < p) :
    Residue.agrees (2*Shift.padded p a (i+1)-Shift.padded p a i) (vrow p s i) := by
  have hi' : ((i-1:ℕ):ℚ)=(i:ℚ)-1 := by rw [Nat.cast_sub (by omega : 1 ≤ i),Nat.cast_one]
  simp only [Shift.padded,Nat.cast_succ,←add_assoc,add_sub_cancel_right]
  rw [show a+i-1=a+((i-1:ℕ):ℚ) by rw [hi']; ring]
  apply Residue.sub (Residue.mul (by simpa using (Residue.nat (R:=R3 p) 2)) (rows_agree hp ha hs hip))
  exact rows_agree hp ha hs (by omega)

theorem moment_agrees {p : ℕ} (hp : p.Prime) (t : ℕ) :
    Residue.agrees (∑ j ∈ range (p-1), Shift.w p ((p:ℚ)*t) (j+1)) (moment p (t:R3 p)) := by
  apply Residue.sum
  intro j hj
  let i := j+1
  have hi : 0 < i := Nat.succ_pos j
  have hi' : i < p := by have := mem_range.mp hj; dsimp [i]; omega
  let s : R3 p := p*t
  let a : ℚ := p*t
  let u : R3 p := p*(-1-(t:R3 p))
  have ha : Residue.agrees a s := Residue.mul (Residue.nat p) (Residue.nat t)
  have hc : (p:R3 p)^3=0 := by rw [←Nat.cast_pow,ZMod.natCast_self]
  have hs : s^3=0 := by dsimp [s]; rw [mul_pow,hc,zero_mul]
  have hu : u^3=0 := by dsimp [u]; rw [mul_pow,hc,zero_mul]
  have hmir : Residue.agrees (-(p:ℚ)-a) u := by
    rw [show u= -(p:R3 p)-s by dsimp [s,u]; ring]
    exact Residue.sub (Residue.neg (Residue.nat p)) ha
  have hm := vrow_agrees hp hmir hu (show 0 < p-i by omega) (show p-i < p by omega)
  have h := vrow_agrees hp ha hs hi hi'
  have huI : IsUnit (i:R3 p) := (ZMod.isUnit_natCast_iff_not_dvd_pow hp (by decide : 0<3)).mpr
    (Nat.not_dvd_of_pos_of_lt hi hi')
  have hnil : IsNilpotent s := ⟨3,hs⟩
  have ui := hnil.isUnit_add_left_of_commute huI (Commute.all _ _)
  have z := ZMod.mul_inv_of_unit _ ui
  have inv := Residue.inverse (Residue.add (Residue.nat i) ha)
    (by dsimp [a]; positivity) z
  rw [Shift.w,show p+1-(j+1)=(p-i)+1 by dsimp [i]; omega,div_eq_mul_inv,←inv_pow]
  change Residue.agrees ((_)*(_)*((a+i)⁻¹)^2) (vrow p s i*vrow p u (p-i)*(((i:R3 p)+s)⁻¹)^2)
  rw [add_comm a (i:ℚ)]
  exact Residue.mul (Residue.mul h hm) (Residue.pow inv 2)

/-- Cancel a common square of the prime in a residue of precision five. -/
theorem cancel_precision {p : ℕ} (hp : p.Prime) {q : ℚ} {x : R3 p}
    (hx : Residue.agrees q x) (h : Residue.agrees ((p:ℚ)^2*q) (0:ZMod (p^5))) : x=0 := by
  obtain ⟨a,b,hab,hb,hxa⟩ := hx
  obtain ⟨c,d,hcd,hd,hc⟩ := h
  have e : (p:ℤ)^2*a*d=c*b := by
    exact_mod_cast (show (p:ℚ)^2*(a:ℚ)*d=c*b by rw [←hab,←hcd]; ring)
  have hcz : (c:ZMod (p^5))=0 := by simpa only [zero_mul] using hc.symm
  have e5 := congrArg (fun i : ℤ => (i:ZMod (p^5))) e
  push_cast at e5
  rw [hcz,zero_mul] at e5
  have ev : (p:ZMod (p^5))^2*(a:ZMod (p^5))=0 := hd.mul_right_cancel (by rwa [zero_mul])
  have dv : (p:ℤ)^5∣(p:ℤ)^2*a := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (by push_cast; exact ev)
  obtain ⟨k,hk⟩ := dv
  have nz : (p:ℤ)≠0 := by exact_mod_cast hp.ne_zero
  have eq : a=(p:ℤ)^3*k := by
    apply mul_left_cancel₀ (pow_ne_zero 2 nz); linear_combination hk
  have a3 : (a:R3 p)=0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr (by exact_mod_cast (show (p:ℤ)^3∣a from ⟨k,eq⟩))
  apply hb.mul_right_cancel
  rw [zero_mul,hxa,a3]

def M (p : ℕ) (s : ℚ) := ∑ j ∈ range (p-1), Shift.w p s (j+1)

theorem value_one {p : ℕ} (hp : p.Prime) (h7 : 7≤p)
    (h : Residue.agrees (15*(p:ℚ)^2*(M p p-M p 0)) (0:ZMod (p^5))) : moment p 1=moment p 0 := by
  have h0 : Residue.agrees (M p 0) (moment p 0) := by simpa only [M,mul_zero,Nat.cast_zero] using moment_agrees hp 0
  have h1 : Residue.agrees (M p p) (moment p 1) := by simpa only [M,mul_one,Nat.cast_one] using moment_agrees hp 1
  have hu : IsUnit (15:R3 p) := by
    have two (i : ℕ) (hi : 0 < i) (hip : i < p) : IsUnit (i:R3 p) :=
      (ZMod.isUnit_natCast_iff_not_dvd_pow hp (by decide : 0 < 3)).mpr (Nat.not_dvd_of_pos_of_lt hi hip)
    rw [show (15:R3 p)=3*5 by norm_num]; exact (two 3 (by decide) (by omega)).mul (two 5 (by decide) (by omega))
  have h15 : Residue.agrees (15:ℚ) (15:R3 p) := by simpa using (Residue.nat (R:=R3 p) 15)
  rw [show 15*(p:ℚ)^2*(M p p-M p 0)=(p:ℚ)^2*(15*(M p p-M p 0)) by ring] at h
  have e := cancel_precision hp (Residue.mul h15 (Residue.sub h1 h0)) h
  exact sub_eq_zero.mp (hu.mul_left_cancel (by simpa only [mul_zero] using e))

theorem value_zero {p : ℕ} (hp : p.Prime) (K : ℕ) (Z : ℤ) (h0 : (p:ℚ)^2*M p 0=Z)
    (hdiv : (p:ℤ)^5 ∣ Z-(p:ℤ)^2*(5*p*(K:ℤ))) : moment p 0=5*(p:R3 p)*K := by
  obtain ⟨k,hk⟩ := hdiv
  have eq : M p 0=((5*(p:ℤ)*K+(p:ℤ)^3*k:ℤ):ℚ) := by
    apply mul_left_cancel₀ (pow_ne_zero 2 (Nat.cast_ne_zero.mpr hp.ne_zero : (p:ℚ)≠0))
    push_cast
    have e := congrArg (fun j : ℤ => (j:ℚ)) hk
    push_cast at e
    linear_combination h0+e
  have h := moment_agrees hp 0
  change Residue.agrees (M p ((p:ℚ)*(0:ℕ))) (moment p ((0:ℕ):R3 p)) at h
  rw [Nat.cast_zero,mul_zero,Nat.cast_zero,eq] at h
  have z := Residue.unique h (Residue.integer _)
  push_cast at z
  have hc : (p:R3 p)^3=0 := by rw [←Nat.cast_pow,ZMod.natCast_self]
  rwa [hc,zero_mul,add_zero] at z

end A362728.HeightThree.Sample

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

/- heightthree.Scale -/
section

open Finset A362728Kaz
namespace A362728.HeightThree
namespace ScaleHelpers
end ScaleHelpers
open ScaleHelpers

private theorem ScaleHelpers.choose_mod_two {p a b : ℕ} (hp : p.Prime) (hp7 : 7≤p) (hb : b≤a) :
    ((p*a).choose (p*b):ZMod (p^2))=(a.choose b:ZMod (p^2)) := by
  have h := kazandzidis_choose_pdiv (x:=0) (y:=0) hp (by omega) hb le_rfl
    (by simp) (by simp) (Or.inl (by simp))
  have ht := (h.mono (by decide : 2 ≤ 2*0+0+3)).mul (PDiv.natCast p (a.choose b))
  have hn : (a.choose b:ℚ)≠0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hb).ne'
  have eqn : ((((p*a).choose (p*b):ℚ)/(a.choose b:ℚ)-1)*(a.choose b:ℚ)) =
      ((((p*a).choose (p*b):ℤ)-(a.choose b:ℤ):ℤ):ℚ) := by push_cast; field_simp
  rw [eqn] at ht
  have hd := PDiv.int_dvd_of_pdiv hp ht
  apply sub_eq_zero.mp
  have v := (ZMod.intCast_zmod_eq_zero_iff_dvd _ (p^2)).mpr (by exact_mod_cast hd)
  simpa using v

theorem apery_scale_two {p : ℕ} (hp : p.Prime) (hp7 : 7≤p) (t : ℕ) :
    (aperyZetaTwo (p*t):ZMod (p^2))=(aperyZetaTwo t:ZMod (p^2)) := by
  let : Fact p.Prime := ⟨hp⟩
  simp only [aperyZetaTwo,Nat.cast_sum,Nat.cast_mul,Nat.cast_pow]
  symm
  apply sum_of_injOn (fun k => p*k)
  · intro i _ j _ h; exact Nat.eq_of_mul_eq_mul_left hp.pos h
  · intro i hi
    exact mem_range.mpr (Nat.lt_succ_of_le (Nat.mul_le_mul_left p (Nat.le_of_lt_succ (mem_range.mp hi))))
  · intro k hk hnot
    have hle := Nat.le_of_lt_succ (mem_range.mp hk)
    have hnd : ¬p∣k := by
      rintro ⟨i,rfl⟩
      exact hnot ⟨i,mem_range.mpr (Nat.lt_succ_of_le (Nat.le_of_mul_le_mul_left hle hp.pos)),rfl⟩
    have hv := A362728Quad.choose_dvd_height (r:=1) hp (show p^1∣p*t by simp) (by
      by_contra! hh; exact hnd (by simp [Nat.eq_zero_of_le_zero hh])) hle
    rw [padicValNat.eq_zero_of_not_dvd hnd] at hv
    obtain ⟨q,hq⟩ : p ∣ (p*t).choose k := by simpa using hv
    rw [hq,Nat.cast_mul,mul_pow,←Nat.cast_pow,ZMod.natCast_self,zero_mul,zero_mul]
  · intro i hi
    rw [←Nat.mul_add,choose_mod_two hp hp7 (Nat.le_of_lt_succ (mem_range.mp hi)),
      choose_mod_two hp hp7 (by omega : i≤t+i)]

theorem apery_scale_weighted {p : ℕ} (hp : p.Prime) (hp7 : 7≤p) (t : ℕ) :
    (p:ZMod (p^3))*(aperyZetaTwo (p*t):ZMod (p^3))=(p:ZMod (p^3))*aperyZetaTwo t := by
  have h := (ZMod.natCast_eq_natCast_iff _ _ _).mp (apery_scale_two hp hp7 t)
  rw [←Nat.cast_mul,←Nat.cast_mul,ZMod.natCast_eq_natCast_iff]
  simpa only [show p^3=p*(p^2) by ring] using h.mul_left' p

end A362728.HeightThree

end

/- heightthree.Lift -/
section

open PowerSeries OMA.S_oeis_a362728 A362728.PrimeIndex
open A362728.HeightTwo A362728.HeightTwo.Bridge

namespace A362728.HeightThree.Lift
namespace LiftHelpers
end LiftHelpers
open LiftHelpers
private abbrev LiftHelpers.R (p : ℕ) := ZMod (p^3)

private lemma LiftHelpers.defect_at {p : ℕ} [pp : Fact p.Prime] (a : ℕ) (ha : 0<a) :
    ((p*a:ℕ):ℚ)*coeff (p*a) (defect p pp.out)=(rawC (p*a):ℚ)-rawC a := by
  have hpa : 0<p*a := Nat.mul_pos pp.out.pos ha
  rw [defect,coeff_mk,map_sub,coeff_expand_mul,source,coeff_mk,coeff_mk,
    if_neg hpa.ne',if_neg ha.ne']
  unfold rawC
  exact mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hpa.ne')

theorem f_weight {p : ℕ} [pp : Fact p.Prime] (hp : 7≤p) (i : ℕ) :
    (i:R p)*digitF hp i=(rawC i:R p)-(if p∣i then (rawC (i/p):R p) else 0) := by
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
      simpa only [digitF,map_mul,map_sub,map_natCast] using congrArg (PadicInt.toZModPow 3) hpz
    · rw [if_neg hd,sub_zero]
      have h := Bridge.coeffF_unit hd
      have hpz : liftF hp (i+1)*((i+1:ℕ):ℤ_[p])=rawC (i+1) := by
        apply PadicInt.ext
        rw [PadicInt.coe_mul,PadicInt.coe_natCast,PadicInt.coe_natCast]
        change ((coeff (i+1) (defect p pp.out):ℚ):ℚ_[p])*((i+1:ℕ):ℚ_[p])=_
        simpa only [Rat.cast_natCast,Rat.cast_mul] using congrArg (fun x : ℚ => (x:ℚ_[p])) h
      have v := congrArg (PadicInt.toZModPow 3) hpz
      simpa only [digitF,map_mul,map_natCast,mul_comm] using v

theorem f_multiple {p : ℕ} [pp : Fact p.Prime] (hp : 7≤p) (a : ℕ) :
    (p:R p)*digitF hp (p*a)=0 := by
  have h : liftF hp (p*a)=(p:ℤ_[p])^2*liftG hp a := by
    apply PadicInt.ext
    have hq : coeff (p*a) (defect p pp.out)=(p:ℚ)^2*(coeff (p*a) (defect p pp.out)/(p:ℚ)^2) := by
      have hp0 : (p:ℚ)≠0 := Nat.cast_ne_zero.mpr pp.out.ne_zero
      field_simp
    rw [PadicInt.coe_mul,PadicInt.coe_pow,PadicInt.coe_natCast]
    change ((coeff (p*a) (defect p pp.out):ℚ):ℚ_[p])=(p:ℚ_[p])^2*
      ((coeff (p*a) (defect p pp.out)/(p:ℚ)^2:ℚ):ℚ_[p])
    simpa only [Rat.cast_mul,Rat.cast_pow,Rat.cast_natCast] using congrArg (fun x : ℚ => (x:ℚ_[p])) hq
  have v := congrArg (PadicInt.toZModPow 3) h
  simp only [map_mul,map_pow,map_natCast] at v
  have hn : (p:R p)^3=0 := by rw [←Nat.cast_pow,ZMod.natCast_self]
  unfold digitF
  rw [v]; linear_combination PadicInt.toZModPow 3 (liftG hp a)*hn

private lemma LiftHelpers.normalize_unit {p : ℕ} [pp : Fact p.Prime] (j a s e : ℕ) (unit : ¬p∣j)
    (he : s+e=3) (x : ℤ_[p]) (D K : ℤ)
    (hx : (p:ℤ_[p])^a*j*x=D)
    (hd : (p:ℤ)^(a+s) ∣ D+(p:ℤ)^a*j*K) :
    (p:R p)^e * (PadicInt.toZModPow 3 x) = -(p:R p)^e*(K:R p) := by
  obtain ⟨w,hw⟩ := hd
  have hw' := congrArg (fun i : ℤ => (i:ℤ_[p])) hw
  push_cast at hw'
  rw [pow_add] at hw'
  have h : (j:ℤ_[p])*(x+K)=(p:ℤ_[p])^s*w := by
    apply mul_left_cancel₀ (pow_ne_zero a (Nat.cast_ne_zero.mpr pp.out.ne_zero : (p:ℤ_[p])≠0))
    linear_combination hx+hw'
  have v := congrArg (PadicInt.toZModPow 3) h
  simp only [map_mul,map_natCast,map_add,map_intCast,map_pow] at v
  have u := (ZMod.isUnit_natCast_iff_not_dvd_pow pp.out (by decide : 0<3)).mpr unit
  apply u.mul_left_cancel
  have hn : (p:R p)^s*(p:R p)^e=0 := by rw [←pow_add,he,←Nat.cast_pow,ZMod.natCast_self]
  linear_combination (p:R p)^e*v + (w:R p)*hn

private theorem LiftHelpers.normalized_equation {p : ℕ} [pp : Fact p.Prime] {j a v : ℕ} (hj : 0<j)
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

theorem g_unit {p : ℕ} [pp : Fact p.Prime] (hp : 7≤p) (K j : ℕ) (hj : ¬p∣j)
    (hd : (p:ℤ)^5 ∣ (rawC (p*j):ℤ)-rawC j+(p:ℤ)^3*K*j^3*aperyZetaTwo j) :
    (p:R p)*digitG hp j= -(p:R p)*(K:R p)*(j:R p)^2*aperyZetaTwo j := by
  have hpos : 0<j := by by_contra! h; exact hj (by simp [Nat.eq_zero_of_le_zero h])
  have hX := normalized_equation (v:=1) (a:=j) (p:=p) hpos (by simp) (by simp) (by decide) (liftG hp j) rfl
  have d : (p:ℤ)^(3+2)∣(rawC (p*j):ℤ)-rawC j+(p:ℤ)^3*j*((K:ℤ)*j^2*aperyZetaTwo j) := by
    convert hd using 1; ring
  have h := normalize_unit j 3 2 1 hj (by decide) (liftG hp j) _ _ hX d
  push_cast at h
  unfold digitG; linear_combination h

theorem j_unit {p : ℕ} [pp : Fact p.Prime] (hp : 7≤p) (K j : ℕ) (hj : ¬p∣j)
    (hd : (p:ℤ)^7 ∣ (rawC (p*(p*j)):ℤ)-rawC (p*j)+(p:ℤ)^6*K*j^3*aperyZetaTwo (p*j)) :
    (p:R p)^2*digitJ hp j= -(p:R p)^2*(K:R p)*(j:R p)^2*aperyZetaTwo (p*j) := by
  have hpos : 0<j := by by_contra! h; exact hj (by simp [Nat.eq_zero_of_le_zero h])
  have hX := normalized_equation (v:=2) (a:=p*j) (p:=p) hpos (by ring) (by simp) (by decide) (liftJ hp j) rfl
  have d : (p:ℤ)^(6+1)∣(rawC (p*(p*j)):ℤ)-rawC (p*j)+(p:ℤ)^6*j*((K:ℤ)*j^2*aperyZetaTwo (p*j)) := by
    convert hd using 1; ring
  have h := normalize_unit j 6 1 2 hj (by decide) (liftJ hp j) _ _ hX d
  push_cast at h
  unfold digitJ; linear_combination h

end A362728.HeightThree.Lift

end

/- heightthree.Combined -/
section

open Finset A362728.HeightTwo A362728.HeightTwo.Terminating A362728.HeightTwo.Blocks
open OMA.S_oeis_a362728
namespace A362728.HeightThree
namespace CombinedHelpers
end CombinedHelpers
open CombinedHelpers

private abbrev CombinedHelpers.R3 (p : ℕ) := ZMod (p^3)

private theorem CombinedHelpers.single_mixed {p : ℕ} [pp : Fact p.Prime] (hp : 7≤p) (m : ℕ)
    (K z : R3 p) (d : ℕ → R3 p) (hM : z*(p:R3 p)*m=0)
    (hzero : ∀ a, z*digitF hp (p*a)=0)
    (hD : ∀ j : ℕ, ¬p∣j → z*d j= -z*K*(j:R3 p)^2*B (R3 p) j) :
    10*z*conv (p*m) (digitF hp) d = z*K*Pair.U (R3 p) (p*m) - z*p*K*Pair.U (R3 p) m := by
  let f := digitF hp
  let M := p*m
  have hb (j : ℕ) : z*(p:R3 p)*B (R3 p) (p*j)=z*(p:R3 p)*B (R3 p) j := by
    linear_combination z*apery_scale_weighted pp.out hp j
  have q := Pair.depleted_pair p m pp.out.pos z f hM hb (Lift.f_weight hp)
  have row (i : ℕ) (hi : i<M) :
      z*(f i*d (M-i)) = -K*(z*(f i*((M-i:ℕ):R3 p)^2*B (R3 p) (M-i))) := by
    by_cases h : p∣M-i
    · have hpi : p∣i := by
        have h' := Nat.dvd_sub (dvd_mul_right p m) h
        rwa [show p*m-(M-i)=i by dsimp [M] at *; omega] at h'
      obtain ⟨a,ha⟩ := hpi
      have hf : z*f i=0 := by rw [ha]; exact hzero a
      linear_combination (d (M-i)+K*((M-i:ℕ):R3 p)^2*B (R3 p) (M-i))*hf
    · linear_combination f i*hD (M-i) h
  have s := sum_congr rfl fun i hi => row i (mem_range.mp hi)
  simp only [←mul_sum] at s
  change 10*z*(∑ i ∈ range M, f i*d (M-i))=_
  change _ = z*K*Pair.U (R3 p) M-z*p*K*Pair.U (R3 p) m
  linear_combination 10*s-K*q

/-- The two depleted linear terms leave the same Apéry convolution as the square. -/
theorem mixed_convolutions {p : ℕ} [pp : Fact p.Prime] (hp : 7≤p) (K m : ℕ)
    (hr5 : ∀ j : ℕ, ¬p∣j → (p:ℤ)^5∣(Bridge.rawC (p*j):ℤ)-Bridge.rawC j+
      (p:ℤ)^3*K*j^3*aperyZetaTwo j)
    (hr7 : ∀ j : ℕ, ¬p∣j → (p:ℤ)^7∣(Bridge.rawC (p*(p*j)):ℤ)-Bridge.rawC (p*j)+
      (p:ℤ)^6*K*j^3*aperyZetaTwo (p*j)) :
    5*(2*(p:R3 p)^2*conv (p*m) (digitF hp) (digitJ hp)+
      2*(p:R3 p)*conv (p*(p*m)) (digitF hp) (digitG hp)) =
      (p:R3 p)*K*pair (p*(p*m)) (B (R3 p)) (B (R3 p)) := by
  have nil : (p:R3 p)^3=0 := by rw [←Nat.cast_pow,ZMod.natCast_self]
  have j := single_mixed hp m (K:R3 p) ((p:R3 p)^2) (digitJ hp)
    (by linear_combination (m:R3 p)*nil)
    (fun a => by linear_combination (p:R3 p)*Lift.f_multiple hp a) (by
      intro j hj
      linear_combination Lift.j_unit hp K j hj (hr7 j hj) -
        (p:R3 p)*K*(j:R3 p)^2*apery_scale_weighted pp.out hp j)
  have g := single_mixed hp (p*m) (K:R3 p) (p:R3 p) (digitG hp)
    (by push_cast; linear_combination (m:R3 p)*nil)
    (Lift.f_multiple hp) (fun j hj => Lift.g_unit hp K j hj (hr5 j hj))
  change _ = (p:R3 p)*K*Pair.U (R3 p) (p*(p*m))
  linear_combination j+g-(K:R3 p)*Pair.U (R3 p) m*nil

end A362728.HeightThree

end

/- heightthree.digits.WeightFour -/
section

open Finset

namespace A362728.HeightThree.Digits
namespace WeightFourHelpers
end WeightFourHelpers
open WeightFourHelpers

variable {R : Type*} [CommRing R]

def recipProd (z : R) (u : ℕ → R) (t : ℕ) : R := ∏ i ∈ range t, (1+z*u i)

def tail (u : ℕ → R) (t n : ℕ) : R := ∏ i ∈ range n, u (t+i)

private theorem WeightFourHelpers.tail_shift (u : ℕ → R) (t n : ℕ) :
    tail u t (n+1)=u t*tail u (t+1) n := by
  unfold tail
  rw [prod_range_succ']
  simp [Nat.add_comm, Nat.add_left_comm, mul_comm]

private theorem WeightFourHelpers.alt_step (v : ℕ → R) (n : ℕ) :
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

private lemma WeightFourHelpers.inverse_factor (z : R) (u : ℕ → R) (n : ℕ)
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

private theorem WeightFourHelpers.prod_coeff (a : R) (u : ℕ → R) (n : ℕ) :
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

theorem shuffle2 (u : ℕ → R) (x y n : ℕ) :
    hxy u x y n + hxy u y x n + S u (x+y) n = S u x n * S u y n := by
  induction n with
  | zero => simp [hxy,S]
  | succ n ih =>
    rw [show hxy u x y (n+1)=hxy u x y n + (u n)^y*S u x n from sum_range_succ _ _,
      show hxy u y x (n+1)=hxy u y x n + (u n)^x*S u y n from sum_range_succ _ _]
    simp_rw [show ∀ d, S u d (n+1)=S u d n+(u n)^d from fun _ => sum_range_succ _ _,pow_add]
    linear_combination ih

private theorem WeightFourHelpers.reflectSeg (u : ℕ → R) (n k x : ℕ) (hk : k≤n) :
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

def hxyz (u : ℕ → R) (x y z n : ℕ) : R := ∑ i ∈ range n, (u i)^z*hxy u x y i

theorem shuffle3 (u : ℕ → R) (x y z n : ℕ) :
    hxyz u x y z n + hxyz u y x z n + hxyz u y z x n +
       hxy u (x+y) z n + hxy u y (x+z) n = S u x n*hxy u y z n := by
  induction n with
  | zero => simp [hxyz,hxy,S]
  | succ n ih =>
    simp_rw [show ∀ x y z, hxyz u x y z (n+1)=hxyz u x y z n+(u n)^z*hxy u x y n from fun _ _ _ => sum_range_succ _ _,
      show ∀ x y, hxy u x y (n+1)=hxy u x y n+(u n)^y*S u x n from fun _ _ => sum_range_succ _ _,
      show ∀ j, S u j (n+1)=S u j n+(u n)^j from fun _ => sum_range_succ _ _,pow_add]
    linear_combination ih+(u n)^z*shuffle2 u x y n

theorem all_triple_vanish {p : ℕ} [Fact p.Prime] (hp : 7≤p) (x y z : ℕ)
    (hx : 0<x) (hy : 0<y) (hz : 0<z) (hs : x+y+z=4) :
    hxyz (unitRecip p) x y z (p-1)=0 := by
  let u := unitRecip p
  let n := p-1
  have a : hxyz u 1 1 2 n=0 := by
    simpa [hxyz,hxy,S,h112,e2,h,u,n] using h112_vanish (p:=p) hp
  have h1 : S u 1 n=0 := sum_powers 1 (by omega) (by omega)
  have h2 : S u 2 n=0 := sum_powers 2 (by omega) (by omega)
  have h13 : hxy u 1 3 n=0 := hxy_even hp _ _ rfl (by decide) (by decide)
  have h22 : hxy u 2 2 n=0 := hxy_even hp _ _ rfl (by decide) (by decide)
  have h31 : hxy u 3 1 n=0 := hxy_even hp _ _ rfl (by decide) (by decide)
  have b1 := shuffle3 u 1 1 2 n
  have b2 := shuffle3 u 2 1 1 n
  have a1 : hxyz u 1 2 1 n=0 := by
    simpa only [Nat.reduceAdd,h1,a,h22,h13,zero_add,add_zero,zero_mul] using b1
  have a2 : hxyz u 2 1 1 n=0 := by
    simpa only [Nat.reduceAdd,h2,a,a1,h31,h13,add_zero,zero_mul] using b2
  rcases show (x=1 ∧ y=1 ∧ z=2) ∨ (x=1 ∧ y=2 ∧ z=1) ∨ (x=2 ∧ y=1 ∧ z=1) by omega with h | h | h
  · obtain ⟨rfl,rfl,rfl⟩ := h; exact a
  · obtain ⟨rfl,rfl,rfl⟩ := h; exact a1
  · obtain ⟨rfl,rfl,rfl⟩ := h; exact a2

end A362728.HeightThree.Digits

end

/- heightthree.digits.HarmonicFive -/
section

open Finset A362728.HeightTwo.HarmonicLift

namespace A362728.HeightThree.Digits
namespace HarmonicFiveHelpers
end HarmonicFiveHelpers
open HarmonicFiveHelpers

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

private theorem HarmonicFiveHelpers.signed4 (z : R) (hz : z^5=0) (u P : ℕ → R) (n : ℕ) (h0 : P 0=1)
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

private theorem HarmonicFiveHelpers.expand4 (z : R) (hz : z^5=0) (u P : ℕ → R) (n : ℕ)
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

private theorem HarmonicFiveHelpers.pair4 (z u v : R) (hz : z^5=0) (eqn : u+v=z*u*v) :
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

/- heightthree.Boundary -/
section

open Finset A362728.HeightTwo.HarmonicLift A362728.HeightThree.Digits

namespace A362728.HeightThree.Boundary
namespace HeightthreeBoundaryHelpers
end HeightthreeBoundaryHelpers
open HeightthreeBoundaryHelpers

theorem unit5 {p : ℕ} (hp : p.Prime) {j : ℕ} (hj : 0<j) (hlt : j<p) :
    IsUnit (j:R5 p) := (ZMod.isUnit_natCast_iff_not_dvd_pow hp (by decide : 0<5)).mpr
      (Nat.not_dvd_of_pos_of_lt hj hlt)

theorem u5_inv {p : ℕ} (hp : p.Prime) (i : ℕ) (hi : i<p-1) :
    ((i:R5 p)+1)*U5 p i=1 := by
  have hu := unit5 hp (Nat.succ_pos i) (show i+1<p by omega)
  simpa only [Nat.cast_succ,U5] using ZMod.mul_inv_of_unit _ hu

private theorem HeightthreeBoundaryHelpers.boundary_algebra {R : Type*} [CommRing R] (z : R) (u C V : ℕ → R)
    (n : ℕ) (hz : z^5=0) (hc0 : C 0=1) (hv0 : V 0=1)
    (hc : ∀ i<n, C (i+1)=C i*(1+z*u i))
    (hv : ∀ i<n, V (i+1)=V i*(1-z*u i)^2*(1+z*u i))
    (hend : V n=C n) :
    2*C n-2 + (∑ i ∈ range n, V i*((z*u i)^2*(1+z*u i)+(z*u i)*(1-z*u i)^2)) =
      z*h u n+z^2*e2 u n+z^3*e3 u n+z^4*e4 u n - 2*z^2*S u 2 n + 2*z^3*b u n+
      3*z^3*S u 3 n + z^4*(-2*h112 u n+2*hxy u 2 2 n-3*hxy u 1 3 n) := by
  have hz6 : z^6=0 := by rw [pow_succ,hz,zero_mul]
  have hz7 : z^7=0 := by rw [pow_succ,hz6,zero_mul]
  have cp (i : ℕ) (hi : i≤n) :
      C i=1+z*h u i+z^2*e2 u i+z^3*e3 u i+z^4*e4 u i := by
    induction i with
    | zero => simp [hc0,h,e2,e3,e4]
    | succ i ih =>
      rw [hc i (by omega),ih (by omega),show h u (i+1)=h u i+u i from sum_range_succ _ _,
        show e2 u (i+1)=e2 u i+u i*h u i from sum_range_succ _ _,
        show e3 u (i+1)=e3 u i+u i*e2 u i from sum_range_succ _ _,
        show e4 u (i+1)=e4 u i+u i*e3 u i from sum_range_succ _ _]
      linear_combination u i*e4 u i*hz
  have vp (i : ℕ) (hi : i≤n) : z^2*V i=z^2-z^3*h u i+z^4*(e2 u i-S u 2 i) := by
    induction i with
    | zero => simp [hv0,h,e2,S]
    | succ i ih =>
      have e := ih (by omega)
      rw [hv i (by omega),show h u (i+1)=h u i+u i from sum_range_succ _ _,
        show e2 u (i+1)=e2 u i+u i*h u i from sum_range_succ _ _,
        show S u 2 (i+1)=S u 2 i+(u i)^2 from sum_range_succ _ _]
      linear_combination (norm := (ring_nf; simp [hz,hz6,hz7])) ((1-z*u i)^2*(1+z*u i))*e
  have row (i : ℕ) (hi : i<n) :
      V i*((z*u i)^2*(1+z*u i)+(z*u i)*(1-z*u i)^2) =
        V i - V (i+1) - 2*z^2*(u i)^2 + 2*z^3*((u i)^2*h u i)+3*z^3*(u i)^3 -
        2*z^4*((u i)^2*e2 u i)+2*z^4*((u i)^2*S u 2 i)-3*z^4*((u i)^3*h u i) := by
    rw [hv i hi]
    linear_combination (norm := (ring_nf; simp [hz])) (-2*(u i)^2+3*z*(u i)^3)*vp i (by omega)
  have sums := sum_congr rfl (fun i hi => row i (mem_range.mp hi))
  have tel : (∑ i ∈ range n, (V i-V (i+1)))=V 0-V n := by
    have t := sum_range_sub V n
    rw [sum_sub_distrib] at t ⊢
    linear_combination -t
  rw [sums]
  simp only [sum_sub_distrib,sum_add_distrib,←mul_sum] at tel ⊢
  rw [tel,hv0,hend,cp n le_rfl]
  simp only [S,b,h112,hxy,pow_one,h]
  ring

private lemma HeightthreeBoundaryHelpers.kup {R : Type*} [CommRing R] (p i : ℕ) (v : R) (hv : ((i:R)+1)*v=1) :
    ((p+(i+1)).choose (i+1) : R)=((p+i).choose i:R)*(1+(p:R)*v) := by
  have a := congrArg (fun n : ℕ => (n:R)) (Nat.add_one_mul_choose_eq (p+i) i)
  push_cast at a
  rw [show p+(i+1)=p+i+1 by omega]
  linear_combination -v*a + (((p+i).choose i:R)-((p+i+1).choose (i+1):R))*hv

theorem adjacent_expansion {p : ℕ} [Fact p.Prime] (hp7 : 7≤p) :
    let z : R5 p := p
    let u := U5 p
    let n := p-1
    (aperyZetaTwo p:R5 p)+(aperyZetaTwo (p-1):R5 p)-4 =
      z*h u n+z^2*e2 u n+z^3*e3 u n+z^4*e4 u n-2*z^2*S u 2 n+2*z^3*b u n+
      3*z^3*S u 3 n+z^4*(-2*h112 u n+2*hxy u 2 2 n-3*hxy u 1 3 n) := by
  let n := p-1
  let z : R5 p := p
  let u := U5 p
  let A (i : ℕ) : R5 p := n.choose i
  let C (i : ℕ) : R5 p := (p+i).choose i
  let V (i : ℕ) := (A i)^2*C i
  have nz : n+1=p := by dsimp [n]; omega
  have cz : (n:R5 p)=z-1 := by simp [n,z,Nat.cast_sub (by omega : 1≤p)]
  have hz : z^5=0 := by dsimp [z]; rw [←Nat.cast_pow]; exact ZMod.natCast_self _
  have hu (i : ℕ) (hi : i<n) : ((i:R5 p)+1)*u i=1 := u5_inv Fact.out i hi
  have hc (i : ℕ) (hi : i<n) : C (i+1)=C i*(1+z*u i) := kup p i _ (hu i hi)
  have ha (i : ℕ) (hi : i<n) : A (i+1)= A i*(z*u i-1) := by
    have a := congrArg (fun j : ℕ => (j:R5 p)) (Nat.choose_succ_right_eq n i)
    push_cast [Nat.cast_sub (Nat.le_of_lt hi)] at a
    rw [cz] at a
    dsimp only [A]
    linear_combination u i*a - ((n.choose i:R5 p)+ (n.choose (i+1):R5 p))*hu i hi
  have hv (i : ℕ) (hi : i<n) : V (i+1)=V i*(1-z*u i)^2*(1+z*u i) := by
    simp only [V,hc i hi,ha i hi]; ring
  have vz : V n=C n := by simp [V,A]
  have iz : V 0=1 := by simp [V,A,C]
  have terms (i : ℕ) (hi : i<n) :
      (p.choose (i+1):R5 p)^2 * ((p+(i+1)).choose (i+1):R5 p) +
      (n.choose (i+1):R5 p)^2 * ((n+(i+1)).choose (i+1):R5 p) =
      V i*((z*u i)^2*(1+z*u i)+(z*u i)*(1-z*u i)^2) := by
    have s : (p.choose (i+1):R5 p)=z*u i*A i := by
      have eqn := congrArg (fun j : ℕ => (j:R5 p)) (Nat.add_one_mul_choose_eq n i)
      rw [nz] at eqn
      push_cast at eqn
      dsimp only [A,z]
      linear_combination -u i*eqn - (p.choose (i+1):R5 p)*hu i hi
    have t : ((n+(i+1)).choose (i+1):R5 p) = z*u i*C i := by
      have eqn := congrArg (fun j : ℕ => (j:R5 p)) (Nat.choose_succ_right_eq (p+i) i)
      rw [show p+i-i=p by omega] at eqn
      push_cast at eqn
      rw [show n+(i+1)=p+i by omega]
      dsimp only [C,z]
      linear_combination u i*eqn - ((p+i).choose (i+1):R5 p)*hu i hi
    change _^2*C (i+1) + (A (i+1))^2*_ = _
    rw [s,t,hc i hi,ha i hi]
    dsimp [V]; ring
  have last : ((p+p).choose p:R5 p) = 2*C n := by
    have eqn := Nat.choose_succ_succ (p+n) n
    change (p+n+1).choose (n+1)=(p+n).choose n + (p+n).choose (n+1) at eqn
    rw [nz,show p+n+1=p+p by omega] at eqn
    have sym : (p+n).choose p=(p+n).choose n := by
      have e := Nat.choose_symm (Nat.le_add_right p n)
      simpa only [Nat.add_sub_cancel_left] using e.symm
    rw [sym] at eqn
    dsimp [C]
    have v := congrArg (fun r : ℕ => (r:R5 p)) (show (p+p).choose p=2*(p+n).choose n by omega)
    simpa only [Nat.cast_mul,Nat.cast_ofNat] using v
  let F (m i : ℕ) := (m.choose i:R5 p)^2*((m+i).choose i:R5 p)
  have row (m : ℕ) : (aperyZetaTwo m:R5 p)=1+∑ i ∈ range m, F m (i+1) := by
    simp only [aperyZetaTwo,Nat.cast_sum,Nat.cast_mul,Nat.cast_pow]
    rw [sum_range_succ']
    simp [F,add_comm]
  have sum : (aperyZetaTwo p:R5 p)+(aperyZetaTwo n:R5 p) =
      2 + 2*C n + ∑ i ∈ range n, V i*((z*u i)^2*(1+z*u i)+(z*u i)*(1-z*u i)^2) := by
    rw [row,row,show range p=range (n+1) from congrArg range nz.symm,sum_range_succ]
    have v : F p (n+1)=2*C n := by rw [nz]; simp only [F,Nat.choose_self,Nat.cast_one,one_pow,one_mul,last]
    rw [v,←sum_congr rfl (fun i hi => terms i (mem_range.mp hi)),sum_add_distrib]
    dsimp only [F]; ring
  have bound := boundary_algebra z u C V n hz (by simp [C]) iz hc hv vz
  change (aperyZetaTwo p:R5 p)+(aperyZetaTwo n:R5 p)-4 = _
  linear_combination sum + bound

theorem sum_adjacent {p : ℕ} [Fact p.Prime] (hp : 7≤p) :
    (aperyZetaTwo p:R5 p)+(aperyZetaTwo (p-1):R5 p)=4 := by
  have eqn := adjacent_expansion hp
  obtain ⟨h3,h2,h1,he2,he3⟩ := harmonic_data5 hp
  obtain ⟨_,he4,h112',hm,_⟩ := fourth_data5 hp
  have h22 := hm 2 2 (by decide) (by decide) (by decide)
  have h13 := hm 1 3 (by decide) (by decide) (by decide)
  change (aperyZetaTwo p:R5 p)+(aperyZetaTwo (p-1):R5 p)-4 = _ at eqn
  apply (unit5 (Fact.out : p.Prime) (by decide : 0<6) (by omega : 6<p)).mul_left_cancel
  linear_combination 6*eqn + 2*h1 + 3*he2 + 6*he3 - 5*h2 + 18*h3 +
    6*he4 - 12*h112' + 12*h22 - 18*h13

theorem endpoint_integer {p : ℕ} [Fact p.Prime] (hp : 7≤p) (K : ℕ)
    (hr : (OMA.S_oeis_a362728.A108628 (p-1):R5 p)-1= -(p:R5 p)^3*(K:R5 p)*3) :
    (p:ℤ)^5 ∣ ((aperyZetaTwo p:ℤ)+2*(aperyZetaTwo (p-1):ℤ)-5) -
      (p:ℤ)^2*(5*p*(K:ℤ)) := by
  have hb := congrArg (fun i : ℕ => (i:R5 p)) (five_mul_a108628 (p-1))
  rw [show p-1+1=p by omega] at hb
  push_cast at hb
  have h : (aperyZetaTwo p:R5 p)+2*(aperyZetaTwo (p-1):R5 p)-5 =
      (p:R5 p)^2*(5*p*(K:R5 p)) := by
    apply (unit5 (Fact.out : p.Prime) (by decide : 0<3) (by omega : 3<p)).mul_left_cancel
    linear_combination hb+5*sum_adjacent hp-5*hr
  have hz : ((((aperyZetaTwo p:ℤ)+2*(aperyZetaTwo (p-1):ℤ)-5)-
      (p:ℤ)^2*(5*p*(K:ℤ)):ℤ):R5 p)=0 := by push_cast; exact sub_eq_zero.mpr h
  exact_mod_cast (ZMod.intCast_zmod_eq_zero_iff_dvd _ (p^5)).mp hz

end A362728.HeightThree.Boundary

end

/- heightthree.ShiftBase -/
section

open Finset
namespace A362728.HeightThree.ShiftBase
namespace ShiftBaseHelpers
end ShiftBaseHelpers
open ShiftBaseHelpers
open HeightTwo.Terminating Shift

private lemma ShiftBaseHelpers.one_row (N : ℕ) (hN : 1≤N) : rows N 0 1=3 := by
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

private lemma ShiftBaseHelpers.mirror_row (N i : ℕ) (hi : i<N) :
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
namespace AperyBoundaryHelpers
end AperyBoundaryHelpers
open AperyBoundaryHelpers

def lrat (y s k : ℚ) := (((1-y/k)^2-(s/k)^2)*(1+y/k))/(1+(s/k)^2)
def frat (y s k : ℚ) := ((y^2-s^2)*(1+y/k))/(k^2+s^2)
def grat (y s k : ℚ) := (y/k)*((1-y/k)^2-(s/k)^2)/(1+(s/k)^2)

def lprefix (y s : ℚ) (k : ℕ) := ∏ j ∈ range k, lrat y s (j+1)

private theorem AperyBoundaryHelpers.step_term (x s : ℚ) (k : ℕ) :
    Deform.term x (s^2) (normalizer s) (k+1) = Deform.term x (s^2) (normalizer s) k *
      ((((x-k)^2-s^2)*(x+k+1))/(((k:ℚ)+1)*(((k:ℚ)+1)^2+s^2))) := by
  simp only [Deform.term,Deform.down,Deform.up,normalizer,prod_range_succ]
  ring

private theorem AperyBoundaryHelpers.upper_step (y s k : ℚ) (hk : 0<k) :
    frat y s k * ((((y-k)^2-s^2)*(y+k+1))/((k+1)*((k+1)^2+s^2))) =
      lrat y s k * frat y s (k+1) := by
  unfold frat lrat
  have ha : 0<k^2+s^2 := by positivity
  have hb : 0<(k+1)^2+s^2 := by positivity
  have hc : 0<1+(s/k)^2 := by positivity
  field_simp; ring

private theorem AperyBoundaryHelpers.lower_step (y s k : ℚ) (hk : 0<k) :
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
namespace ExpansionHelpers
end ExpansionHelpers
open ExpansionHelpers

variable {R : Type*} [CommRing R]

def word (u : ℕ → R) : List ℕ → ℕ → R
  | [], _ => 1
  | d::w,n => ∑ k ∈ range n, (u k)^d*word u w k

theorem word_step (u : ℕ → R) (d : ℕ) (w : List ℕ) (n : ℕ) :
    word u (d::w) (n+1) = word u (d::w) n + (u n)^d*word u w n :=
  sum_range_succ _ _

-- Generated weighted expansions of products of scalar fourth-order polynomials.
def jet (d : ℕ → R) (v : R) := d 1*v+d 2*v^2+d 3*v^3+d 4*v^4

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
  d 4*z^4*word u [4] n

private theorem ExpansionHelpers.expand_step (z : R) (hz : z^5=0) (u l d : ℕ → R) (n : ℕ) :
    evalWords z u l d (n+1) = evalWords z u l d n +
      (1+evalWords z u l l n)*jet d (z*u n) := by
  unfold evalWords jet
  simp only [word_step,show ∀ n, word u [] n=1 from fun _ => rfl]
  ring_nf
  simp only [show z^6=0 by rw [pow_succ,hz,zero_mul],
    show z^7=0 by rw [show 7=5+2 by decide,pow_add,hz,zero_mul],
    show z^8=0 by rw [show 8=5+3 by decide,pow_add,hz,zero_mul],hz,mul_zero,zero_mul,add_zero]

theorem sum_expansion (z : R) (hz : z^5=0) (u l d : ℕ → R) (n : ℕ) :
    (∑ k ∈ range n, (∏ j ∈ range k, (1+jet l (z*u j)))*jet d (z*u k)) =
      evalWords z u l d n := by
  have hprefix (k : ℕ) : (∏ i ∈ range k, (1+jet l (z*u i)))=1+evalWords z u l l k := by
    induction k with
    | zero => simp [evalWords,word]
    | succ k ih => rw [prod_range_succ,ih,expand_step z hz]; ring
  induction n with
  | zero => simp [evalWords,word]
  | succ n ih => rw [sum_range_succ,ih,hprefix,expand_step z hz]

def coeff4 (a b c d : R) : ℕ → R
  | 1 => a
  | 2 => b
  | 3 => c
  | 4 => d
  | _ => 0

def boundaryDifference (z : R) (u : ℕ → R) (n : ℕ) :=
  evalWords z u (coeff4 (-2) (-6) 8 6) (coeff4 (-30) (-180) 240 180) n -
  evalWords z u (coeff4 1 (-9) (-1) 36) (coeff4 30 (-135) (-15) 540) n -
  15*evalWords z u (coeff4 (-1) (-1) 1 0) (coeff4 0 (-5) 5 0) n

theorem difference_coeffs (z : R) (u : ℕ → R) (n : ℕ) : boundaryDifference z u n =
  (-60:R)*z^1*word u [1] n +
  (30:R)*z^2*word u [1,1] n +
  (30:R)*z^2*word u [2] n +
  (-150:R)*z^3*word u [1,1,1] n +
  (420:R)*z^3*word u [2,1] n +
  (450:R)*z^3*word u [1,2] n +
  (180:R)*z^3*word u [3] n +
  (210:R)*z^4*word u [1,1,1,1] n +
  (-510:R)*z^4*word u [2,1,1] n +
  (-90:R)*z^4*word u [1,2,1] n +
  (-390:R)*z^4*word u [3,1] n +
  (-90:R)*z^4*word u [1,1,2] n +
  (-210:R)*z^4*word u [2,2] n +
  (-210:R)*z^4*word u [1,3] n +
  (-360:R)*z^4*word u [4] n := by
  unfold boundaryDifference evalWords
  norm_num [coeff4]; ring

end A362728.HeightThree.Expansion

end

/- heightthree.apery.Profile -/
section

open Finset A362728.HeightThree.Expansion
namespace A362728.HeightThree.Shift
namespace ProfileHelpers
end ProfileHelpers
open ProfileHelpers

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

private theorem ProfileHelpers.lfactor (a b n x : ℚ) : lrat (b*n) (a*n) x =
    (((1-b*(n/x))^2-(a*(n/x))^2)*(1+b*(n/x)))/(1+(a*(n/x))^2) := by
  unfold lrat; ring

private theorem ProfileHelpers.ffactor (a b n x : ℚ) (hx : x≠0) : frat (b*n) (a*n) x =
    (b^2-a^2)*(n/x)^2*(1+b*(n/x))/(1+(a*(n/x))^2) := by
  unfold frat
  have hu : 0<x^2+(a*n)^2 := by have h : 0<x^2 := sq_pos_of_ne_zero hx; positivity
  have hv : 0<1+(a*(n/x))^2 := by positivity
  field_simp

private theorem ProfileHelpers.gfactor (a b n x : ℚ) : grat (b*n) (a*n) x =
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

/- heightthree.apery.Vanishing -/
section

open Finset A362728.HeightTwo.HarmonicLift A362728.HeightThree.Digits
namespace A362728.HeightThree.Expansion

theorem word_map {A B : Type*} [CommRing A] [CommRing B] (φ : A →+* B) (u : ℕ → A)
    (v : ℕ → B) (w : List ℕ) (n : ℕ) (h : ∀ i<n, φ (u i)=v i) :
    φ (word u w n) = word v w n := by
  induction w generalizing n with
  | nil => simp [word]
  | cons d w ih =>
    simp only [word,map_sum,map_pow,map_mul]
    refine sum_congr rfl fun i hi => ?_
    have hii := mem_range.mp hi
    rw [h _ hii,ih _ (fun k hk => h k (by omega))]

theorem boundary_vanish {p : ℕ} [Fact p.Prime] (hp : 7≤p) :
    boundaryDifference (p:R5 p) (U5 p) (p-1)=0 := by
  let z : R5 p := p
  let u := U5 p
  let n := p-1
  have hz : z^5=0 := by dsimp [z]; rw [←Nat.cast_pow,ZMod.natCast_self]
  have tri (a b c : ℕ) (ha : 0<a) (hb : 0<b) (hc : 0<c) (hs : a+b+c=4) :
      z^4*word u [c,b,a] n=0 := by
    apply lift5_zero
    rw [word_map (red5 p) u (unitRecip p) _ n (fun _ hj => red5_inv hj)]
    simpa [word,hxyz,hxy,S,n] using all_triple_vanish (p:=p) hp a b c ha hb hc hs
  obtain ⟨s3,s2,h1,e2',e3'⟩ := harmonic_data5 (p:=p) hp
  obtain ⟨s4,e4',_,xy,_⟩ := fourth_data5 (p:=p) hp
  have x2 (a b : ℕ) (ha : 0<a) (hb : 0<b) (hs : a+b=4) : z^4*word u [b,a] n=0 := by
    simpa [u,n,z,word,hxy,S] using xy a b ha hb hs
  have x4 : z^4*word u [4] n=0 := by simpa [z,u,n,word,S] using s4
  have x1111 : z^4*word u [1,1,1,1] n=0 := by simpa [z,u,n,word,e4,e3,e2,h] using e4'
  have x3 : z^3*word u [3] n=0 := by simpa [z,u,n,word,S] using s3
  have x111 : z^3*word u [1,1,1] n=0 := by simpa [z,u,n,word,e3,e2,h] using e3'
  have x11 : 2*z^2*word u [1,1] n= -z^2*word u [2] n := by
    simpa [z,u,n,word,e2,h,S] using e2'
  have x12 : 3*z^2*word u [2] n=2*z^3*word u [2,1] n := by
    simpa [z,u,n,word,b,S,h] using s2
  have x1 : 3*z*word u [1] n= -z^3*word u [2,1] n := by
    simpa [z,u,n,word,b,h] using h1
  have hs : word u [2,1] n+word u [1,2] n+word u [3] n=word u [1] n*word u [2] n := by
    simpa [word,hxy,S] using shuffle2 u 1 2 n
  have prod0 : z^3*(word u [1] n*word u [2] n)=0 := by
    apply (U5_unit (Fact.out : p.Prime) (by decide : 0<3) (by omega : 3<p)).mul_left_inj.mp
    linear_combination z^2*word u [2] n*x1-(word u [2,1] n*word u [2] n)*hz
  have both : z^3*word u [2,1] n +z^3*word u [1,2] n=0 := by
    linear_combination z^3*hs+prod0-x3
  change boundaryDifference z u n=0
  rw [difference_coeffs]
  linear_combination -20*x1 + 15*x11 + 5*x12 - 150*x111 + 450*both + 180*x3 +
    210*x1111 - 510*tri 1 1 2 (by decide) (by decide) (by decide) rfl -
    90*tri 1 2 1 (by decide) (by decide) (by decide) rfl - 390*x2 1 3 (by decide) (by decide) rfl -
    90*tri 2 1 1 (by decide) (by decide) (by decide) rfl - 210*x2 2 2 (by decide) (by decide) rfl -
    210*x2 3 1 (by decide) (by decide) rfl - 360*x4

end A362728.HeightThree.Expansion

end

/- heightthree.apery.Matching -/
section

open Finset A362728.HeightThree.Expansion A362728.HeightThree.Digits
namespace A362728.HeightThree.Shift
namespace MatchingHelpers
end MatchingHelpers
open MatchingHelpers

private theorem MatchingHelpers.jet_agrees {R : Type*} [CommRing R] (a : ℤ) (d : ℕ → ℚ) (e : ℕ → R)
    (h : ∀ i, Residue.agrees (d i) (e i)) (x : ℚ) (v : R) (hv : v^5=0) (hx : Residue.agrees x v) :
    Residue.agrees (ratJet a d x) (jet e v) := by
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
  have hi : den*inv=1 := by dsimp [den,inv]; linear_combination b^3*v*hv
  have hr : jet e v*den=num := by dsimp [jet,den,num]; linear_combination b*(e 3+v*e 4)*hv
  have hunit : IsUnit den := isUnit_iff_exists_inv.mpr ⟨inv,hi⟩
  have hm : num*inv=jet e v := by
    apply hunit.mul_left_inj.mp
    linear_combination num*hi-hr
  rw [←hm,ratJet,div_eq_mul_inv]
  exact Residue.mul hn (Residue.inverse hd (by positivity) hi)

private theorem MatchingHelpers.coeff_match {R : Type*} [CommRing R] (a b c d : ℤ) (i : ℕ) :
    Residue.agrees (coeff4 (a:ℚ) b c d i) (coeff4 (a:R) b c d i) := by
  rcases i with _|(_|(_|(_|(_|i)))) <;> simp only [coeff4] <;> first | exact Residue.zero | apply Residue.integer

theorem qprofile_agrees {p : ℕ} [Fact p.Prime] (q : Sample) :
    Residue.agrees (qProfile q p) ((q.c:R5 p)+evalWords (p:R5 p) (U5 p) q.l q.k (p-1)) := by
  have hz : (p:R5 p)^5=0 := by rw [←Nat.cast_pow,ZMod.natCast_self]
  have recip (i : ℕ) (hi : i<p-1) : Residue.agrees ((p:ℚ)/(i+1)) ((p:R5 p)*U5 p i) := by
    rw [div_eq_mul_inv]
    exact Residue.mul (Residue.nat p) (Residue.inverse (Residue.add (Residue.nat i) Residue.one) (by positivity) (U5_inv hi))
  have localjet (i : ℕ) (hi : i<p-1) (d : ℕ → ℚ) (e : ℕ → R5 p)
      (he : ∀ h, Residue.agrees (d h) (e h)) : Residue.agrees (ratJet q.a d ((p:ℚ)/(i+1))) (jet e ((p:R5 p)*U5 p i)) :=
    jet_agrees q.a d e he _ _ (by rw [mul_pow,hz,zero_mul]) (recip i hi)
  have l (j : ℕ) : Residue.agrees ((q.l j):ℚ) ((q.l j):R5 p) := by
    cases q with
    | plus => simpa [Sample.l,Sample.k] using coeff_match (R:=R5 p) (-2) (-6) 8 6 j
    | minus => simpa [Sample.l,Sample.k] using coeff_match (R:=R5 p) 1 (-9) (-1) 36 j
    | base => simpa [Sample.l,Sample.k] using coeff_match (R:=R5 p) (-1) (-1) 1 0 j
  have k (j : ℕ) : Residue.agrees ((q.k j):ℚ) ((q.k j):R5 p) := by
    cases q with
    | plus => simpa [Sample.l,Sample.k] using coeff_match (R:=R5 p) (-30) (-180) 240 180 j
    | minus => simpa [Sample.l,Sample.k] using coeff_match (R:=R5 p) 30 (-135) (-15) 540 j
    | base => simpa [Sample.l,Sample.k] using coeff_match (R:=R5 p) 0 (-5) 5 0 j
  rw [←sum_expansion _ hz]
  refine Residue.add (Residue.integer q.c) (Residue.sum _ _ _ fun i hi => ?_)
  have hii := mem_range.mp hi
  refine Residue.mul (Residue.prod _ _ _ fun j hj => Residue.add Residue.one (localjet j (by have := mem_range.mp hj; omega) q.l q.l l))
    (localjet i hii q.k q.k k)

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

theorem sample_difference {p : ℕ} [Fact p.Prime] (hp : 7≤p)
    (hzero : (p:ℚ)^2*(∑ j ∈ range (p-1), w p 0 (j+1))=
      padded p 0 (p+1)+2*padded p 0 p-5) :
    Residue.agrees (15*(p:ℚ)^2*((∑ j ∈ range (p-1), w p p (j+1))-
      (∑ j ∈ range (p-1), w p 0 (j+1)))) (0:R5 p) := by
  have ha := one_flux p (by omega)
  have hb := profile_rep .base p (by omega)
  norm_num [Sample.r,Sample.t,Sample.a] at hb
  have diff : 15*(p:ℚ)^2*((∑ j ∈ range (p-1), w p p (j+1))-(∑ j ∈ range (p-1),w p 0 (j+1)))=
      qProfile .plus p-qProfile .minus p-15*qProfile .base p+75 := by
    linear_combination ha-15*hzero-15*hb
  rw [diff]
  have ht := Residue.add (Residue.sub (Residue.sub (qprofile_agrees (p:=p) .plus) (qprofile_agrees (p:=p) .minus))
    (Residue.mul (Residue.nat (R:=R5 p) 15) (qprofile_agrees (p:=p) .base))) (Residue.nat (R:=R5 p) 75)
  norm_num only [Nat.cast_ofNat,Sample.c,Int.cast_ofNat,Sample.l,Sample.k] at ht
  convert ht using 1
  have hz := boundary_vanish hp
  unfold boundaryDifference at hz
  linear_combination -hz

end A362728.HeightThree.Shift

end

/- heightthree.digits.BinomialFive -/
section

open Finset A362728.HeightTwo.HarmonicLift
open A362728.HeightTwo.Binomial (block freeFact choose_cross shifted_cross)
namespace A362728.HeightThree.Digits
namespace BinomialFiveHelpers
end BinomialFiveHelpers
open BinomialFiveHelpers

private theorem BinomialFiveHelpers.prod5 {R : Type*} [CommRing R] (x : R) (hx : x^5=0) (u : ℕ → R) (n : ℕ) :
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
private lemma BinomialFiveHelpers.freed {p : ℕ} (g : R5 p) (hg : g^2=0)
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

private theorem BinomialFiveHelpers.resolve_cross {p : ℕ} (a b high low : ℕ) (g : R5 p) (hg : g^2=0)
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
namespace RawFiveHelpers
end RawFiveHelpers
open RawFiveHelpers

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

theorem multiple_weight5 {p : ℕ} [Fact p.Prime] (hp : 7≤p)
    {j a : ℕ} (hj : 0 < j) (ha : a≤j) :
    (W (p*j) (p*a):R5 p) = (W j a:R5 p) *
      (1-(p:R5 p)^3*kap5 p*j*a*(3*(j:R5 p)-a)) := by
  have hf := (refined_choose5 hp (j-a) a).1
  rw [Nat.sub_add_cancel ha] at hf
  have ht := (refined_choose5 hp a j).2 (by omega)
  rw [Nat.add_comm a j] at ht
  unfold W
  simp only [Nat.cast_mul,Nat.cast_pow]
  rw [←Nat.mul_add,hf,ht,Nat.cast_sub ha]
  ring_nf
  simp [nil_ge5 p 6 (by decide),nil_ge5 p 9 (by decide)]

def pSum {R : Type*} [CommRing R] (z x y : R) (u : ℕ → R) (k : ℕ) : R :=
  1-z*x*h u k+z^2*(x^2*e2 u k+(x*y-x^2)*S u 2 k)

private theorem RawFiveHelpers.pSum_step {R : Type*} [CommRing R] (z x y : R) (u : ℕ → R) (k : ℕ)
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

private theorem RawFiveHelpers.local_ratio5 {R : Type*} [CommRing R] (z x y s u : R)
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

private theorem RawFiveHelpers.term_local {R : Type*} [CommRing R] (z x y s : R) (u : ℕ → R) (k : ℕ)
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
theorem raw_digit_mod_five {p : ℕ} [Fact p.Prime] (hp : 7≤p)
    {j : ℕ} (hj : 0 < j) :
    (A108628 (p*j-1):R5 p) - (A108628 (j-1):R5 p) =
      -(p:R5 p)^3*kap5 p*(j:R5 p)^3*(aperyZetaTwo j:R5 p) := by
  rw [W_sum (Nat.mul_pos (Fact.out : p.Prime).pos hj),W_sum hj]
  simp only [Nat.cast_sum]
  rw [A362728.HeightTwo.RawBlocks.split_indices (Fact.out : p.Prime).pos j (fun i => (W (p*j) i:R5 p))]
  let z : R5 p := p
  let x : R5 p := j
  let M (a : ℕ) := x*(a:R5 p)*(3*x-a)*(W j a:R5 p)
  let U (a : ℕ) := (3*x-2)*x^2*(H j a:R5 p)
  have hm : (∑ a ∈ range (j+1), (W (p*j) (p*a):R5 p)) =
      (∑ a ∈ range (j+1), (W j a:R5 p)) - z^3*kap5 p*∑ a ∈ range (j+1), M a := by
    rw [mul_sum,←sum_sub_distrib]
    refine sum_congr rfl fun a ha => ?_
    rw [multiple_weight5 hp hj (Nat.le_of_lt_succ (mem_range.mp ha))]
    dsimp [M,x,z]
    ring
  have hU : (∑ a ∈ range j, ∑ r ∈ Ico 1 p, (W (p*j) (p*a+r):R5 p)) =
      -(z^3*kap5 p*∑ a ∈ range (j+1), U a) := by
    have hz : U j=0 := by
      simp [U,H,Nat.choose_eq_zero_of_lt (show j-1<j by omega)]
    rw [sum_range_succ U j,hz,add_zero,mul_sum,←sum_neg_distrib]
    refine sum_congr rfl fun a ha => ?_
    rw [unit_block5 hp (mem_range.mp ha)]
    dsimp [U,x,z]
    ring
  have hC : (∑ a ∈ range (j+1), M a)+(∑ a ∈ range (j+1), U a) =
      x^3*(aperyZetaTwo j:R5 p) := by
    rw [←sum_add_distrib]
    exact A362728.HeightTwo.Weights.correction_sum hj
  rw [hm,hU]
  change _ = -z^3*kap5 p*x^3*(aperyZetaTwo j:R5 p)
  linear_combination -z^3*kap5 p*hC

end A362728.HeightThree.Digits

end

/- heightthree.digits.TransferSeven -/
section

open Finset A362728.HeightTwo.HarmonicLift
namespace A362728.HeightThree.Digits

abbrev R7 (p : ℕ) := ZMod (p^7)
def red75 (p : ℕ) : R7 p →+* R5 p := ZMod.castHom (pow_dvd_pow p (by decide : 5≤7)) _
def kap7 (p : ℕ) : R7 p := ((kap5 p).val: R7 p)

theorem map_kap7 (p : ℕ) [Fact p.Prime] : red75 p (kap7 p)=kap5 p := by
  simp only [kap7,map_natCast]
  exact ZMod.natCast_zmod_val _

theorem lift75 {p : ℕ} {x y : R7 p} (h : red75 p x=red75 p y) :
    (p:R7 p)^2*x=(p:R7 p)^2*y := by
  obtain ⟨a,rfl⟩ := ZMod.intCast_surjective x
  obtain ⟨c,rfl⟩ := ZMod.intCast_surjective y
  simp only [map_intCast] at h
  have hl : ((a-c:ℤ):R5 p)=0 := by push_cast; exact sub_eq_zero.mpr h
  obtain ⟨v,hv⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hl
  have hd : ((p:ℤ)^7) ∣ (p:ℤ)^2*a-(p:ℤ)^2*c := by
    refine ⟨v,?_⟩
    push_cast at hv
    linear_combination (p:ℤ)^2*hv
  have hh := (ZMod.intCast_zmod_eq_zero_iff_dvd _ (p^7)).mpr (by exact_mod_cast hd)
  push_cast at hh
  exact sub_eq_zero.mp hh

theorem nil_ge7 (p k : ℕ) (h : 7≤k) : (p:R7 p)^k=0 := by
  rw [←Nat.add_sub_of_le h,pow_add,←Nat.cast_pow p 7,ZMod.natCast_self,zero_mul]

theorem row_unit {p : ℕ} [Fact p.Prime] {e i : ℕ} (he : 0 < e) (s : ℕ) (hi : i<p-1) :
    IsUnit ((p:ZMod (p^e))*(s:ZMod (p^e))+((i:ZMod (p^e))+1)) := by
  rw [←Nat.cast_succ,←Nat.cast_mul,←Nat.cast_add,ZMod.isUnit_natCast_iff_not_dvd_pow
    (Fact.out : p.Prime) he,Nat.dvd_add_right (Nat.dvd_mul_right _ _)]
  exact Nat.not_dvd_of_pos_of_lt (Nat.succ_pos i) (by omega)

def rowInv (p e s i : ℕ) : ZMod (p^e) := ((p:ZMod (p^e))*s+((i:ZMod (p^e))+1))⁻¹

theorem map_rowInv {p : ℕ} [Fact p.Prime] (s : ℕ) {i : ℕ} (hi : i<p-1) :
    red75 p (rowInv p 7 s i)=rowInv p 5 s i := by
  have u7 := row_unit (p:=p) (e:=7) (by decide) s hi
  have u5 := row_unit (p:=p) (e:=5) (by decide) s hi
  have h := congrArg (red75 p) (ZMod.mul_inv_of_unit _ u7)
  simp only [map_mul,map_add,map_natCast,map_one] at h
  apply u5.mul_left_cancel
  unfold rowInv
  rw [ZMod.mul_inv_of_unit _ u5]
  exact h

theorem row_square5 {p : ℕ} [Fact p.Prime] (hp : 7≤p) (s : ℕ) :
    (p:R5 p)^2* (∑ i ∈ range (p-1),(rowInv p 5 s i)^2) =
       (p:R5 p)^2*S (U5 p) 2 (p-1) := by
  let z : R5 p := p
  let y : R5 p := s
  have th (i : ℕ) (hi : i ∈ range (p-1)) :
      z^2*(rowInv p 5 s i)^2 = z^2*(U5 p i)^2 - 2*z^3*y*(U5 p i)^3 + 3*z^4*y^2*(U5 p i)^4 := by
    let u := U5 p i
    let T := z*y+((i:R5 p)+1)
    have hu := U5_inv (p:=p) (mem_range.mp hi)
    have ut : IsUnit T := row_unit (e:=5) (by decide) s (mem_range.mp hi)
    have ht : T*u=1+z*y*u := by dsimp [T,u]; rw [add_mul,hu,add_comm]
    have hi' : T^2*T⁻¹^2=1 := by rw [←mul_pow,ZMod.mul_inv_of_unit _ ut,one_pow]
    have hz5 : z^5=0 := by dsimp [z]; rw [←Nat.cast_pow,ZMod.natCast_self]
    have hz6 : z^6=0 := by rw [pow_succ,hz5,zero_mul]
    change z^2*T⁻¹^2 = _
    apply (ut.pow 2).mul_left_cancel
    change T^2*(z^2*T⁻¹^2)=T^2*(z^2*u^2-2*z^3*y*u^3+3*z^4*y^2*u^4)
    calc _ = z^2 := by linear_combination z^2*hi'
         _ = (1+z*y*u)^2*(z^2-2*z^3*y*u+3*z^4*y^2*u^2) := by ring_nf; simp [hz5,hz6]
         _ = _ := by rw [←ht]; ring
  have ht := sum_congr rfl th
  rw [←mul_sum,sum_add_distrib,sum_sub_distrib,←mul_sum,←mul_sum,←mul_sum] at ht
  obtain ⟨s3,_,_,_,_⟩ := harmonic_data5 hp
  obtain ⟨s4,_,_,_,_⟩ := fourth_data5 hp
  change z^2*_=z^2*S (U5 p) 2 (p-1)-2*z^3*y*S (U5 p) 3 (p-1)+3*z^4*y^2*S (U5 p) 4 (p-1) at ht
  linear_combination ht - 2*y*s3 + 3*y^2*s4

def sum7 (p d : ℕ) : R7 p := ∑ s ∈ range p, ∑ i ∈ range (p-1),(rowInv p 7 s i)^d

theorem square7 {p : ℕ} [Fact p.Prime] (hp : 7≤p) :
    (p:R7 p)^4*sum7 p 2 = 2*(p:R7 p)^6*kap7 p := by
  let z : R7 p := p
  let H := ∑ i ∈ range (p-1), (rowInv p 7 0 i)^2
  have h0 : (∑ i ∈ range (p-1),(rowInv p 5 0 i)^2) = S (U5 p) 2 (p-1) := by
    simp [S,U5,rowInv]
  have rn (s : ℕ) : red75 p (∑ i ∈ range (p-1), (rowInv p 7 s i)^2) =
        ∑ i ∈ range (p-1), (rowInv p 5 s i)^2 := by
    rw [map_sum]; exact sum_congr rfl fun i hi => by rw [map_pow,map_rowInv s (mem_range.mp hi)]
  have hr (s : ℕ) : z^4 * (∑ i ∈ range (p-1),(rowInv p 7 s i)^2) = z^4*H := by
    have h := lift75 (p:=p) (x:=z^2*(∑ i ∈ range (p-1),(rowInv p 7 s i)^2)) (y:=z^2*H)
      (by simp only [z,H,map_mul,map_pow,map_natCast,rn,h0,row_square5 hp])
    linear_combination h
  have all : z^4*sum7 p 2=z^5*H := by
    unfold sum7
    rw [mul_sum]
    have he := sum_congr (s₁ := range p) rfl (fun i _ => hr i)
    rw [he]; simp; ring
  have kap : 3*kap5 p=b (U5 p) (p-1) := by
    have hi := ZMod.mul_inv_of_unit _ (U5_unit (Fact.out : p.Prime) (by decide : 0 < 3) (by omega : 3<p))
    unfold kap5
    linear_combination b (U5 p) (p-1)*hi
  have h2 := (harmonic_data5 hp).2.1
  have hk : (p:R5 p)^2*S (U5 p) 2 (p-1)=2*(p:R5 p)^3*kap5 p := by
    apply (U5_unit (Fact.out : p.Prime) (by decide : 0 < 3) (by omega : 3<p)).mul_left_cancel
    linear_combination h2-2*(p:R5 p)^3*kap
  have h := lift75 (p:=p) (x:=z^3*H) (y:=2*z^4*kap7 p) (by
    simp only [z,H,map_mul,map_pow,map_natCast,rn,h0,map_ofNat,map_kap7]
    linear_combination (p:R5 p)*hk)
  rw [all]
  linear_combination h

end A362728.HeightThree.Digits

end

/- heightthree.digits.UnitSeven -/
section

open Finset A362728.HeightTwo.Weights

namespace A362728.HeightThree.Digits

theorem norm7_red {p : ℕ} [Fact p.Prime] (j a : ℕ) {k : ℕ} (hk : k<p-1) :
    red75 p (unitNorm (p^7) p j a k) = unitNorm (p^5) p j a k := by
  have h7 : ((p*a+k+1:ℕ):R7 p)⁻¹=rowInv p 7 a k := by unfold rowInv; push_cast; ring_nf
  have h5 : ((p*a+k+1:ℕ):R5 p)⁻¹=rowInv p 5 a k := by unfold rowInv; push_cast; ring_nf
  simp only [unitNorm,h7,h5,map_mul,map_natCast,map_pow,map_rowInv a hk]

theorem unit_block7 {p : ℕ} [Fact p.Prime] (hp : 7≤p)
    {j a : ℕ} (ha : a<j) (hd : p ∣ j) :
    (∑ r ∈ Ico 1 p,(W (p*j) (p*a+r):R7 p)) =
      (p:R7 p)^3*kap7 p*(j:R7 p)^2*(2-3*(j:R7 p))*(H j a:R7 p) := by
  rw [sum_Ico_eq_sum_range]
  have h (k : ℕ) (hk : k∈range (p-1)) :
      (W (p*j) (p*a+(1+k)):R7 p) = ((p:R7 p)*(j:R7 p))^2*unitNorm (p^7) p j a k := by
    rw [show p*a+(1+k)=p*a+k+1 by omega]
    exact unit_weight_exact 7 (by decide) (by omega) k (mem_range.mp hk)
  rw [sum_congr rfl h,←mul_sum]
  let s7 := ∑ k ∈ range (p-1),unitNorm (p^7) p j a k
  have hnorm : red75 p s7= ∑ k ∈ range (p-1),unitNorm (p^5) p j a k := by
    unfold s7
    rw [map_sum]
    exact sum_congr rfl fun _ hi => norm7_red j a (mem_range.mp hi)
  have hh := lift75 (p:=p) (x:=(p:R7 p)^2*s7) (y:=(p:R7 p)^3*kap7 p*(2-3*(j:R7 p))*(H j a:R7 p))
    (by simpa only [map_mul,map_pow,map_natCast,map_kap7,map_sub,map_ofNat,hnorm] using unit_block_normalized5 hp ha)
  obtain ⟨c,hc⟩ := hd
  have he := congrArg (fun s : ℕ => (s:R7 p)) hc
  push_cast at he
  change ((p:R7 p)*(j:R7 p))^2*s7 = _
  rw [he] at hh ⊢
  linear_combination (c:R7 p)^2*hh

end A362728.HeightThree.Digits

end

/- heightthree.digits.BinomialSeven -/
section

open Finset
open A362728.HeightTwo.Binomial (block freeFact choose_cross shifted_cross product_cubic)

namespace A362728.HeightThree.Digits
namespace BinomialSevenHelpers
end BinomialSevenHelpers
open BinomialSevenHelpers

private theorem BinomialSevenHelpers.sum_reflect2 {R : Type*} [AddCommMonoid R] (f : ℕ → ℕ → R) (m n : ℕ) :
    (∑ s ∈ range m, ∑ i ∈ range n, f (m-1-s) (n-1-i)) =
       ∑ s ∈ range m, ∑ i ∈ range n,f s i := by
  simp_rw [sum_range_reflect]
  exact sum_range_reflect (fun s => ∑ i ∈ range n,f s i) m

theorem iter_harmonic7 {p : ℕ} [Fact p.Prime] (hp : 7≤p) :
    (p:R7 p)^6*sum7 p 3=0 ∧ 2*(p:R7 p)^2*sum7 p 1 = -(p:R7 p)^4*sum7 p 2 := by
  let q := (p:R7 p)^2
  have hq : q^4=0 := by dsimp [q]; rw [←pow_mul]; exact nil_ge7 p _ (by decide)
  have pair (s i : ℕ) (hs : s<p) (hi : i<p-1) :
      let u := rowInv p 7 s i
      let v := rowInv p 7 (p-1-s) (p-1-1-i)
      q*v = -q*u-q^2*u^2-q^3*u^3 ∧ q^3*v^3 = -q^3*u^3 := by
    dsimp only
    let r := (p:R7 p)*(s:R7 p)+((i:R7 p)+1)
    have r' : (p:R7 p)*((p-1-s:ℕ):R7 p)+(((p-1-1-i:ℕ):R7 p)+1)=q-r := by
      rw [Nat.cast_sub (by omega : s≤p-1), Nat.cast_sub (by omega : i≤p-1-1),
        Nat.cast_sub (by omega : 1≤p-1),Nat.cast_sub (by omega : 1≤p),Nat.cast_one]
      dsimp [q,r]; ring
    have ur : r*rowInv p 7 s i=1 := ZMod.mul_inv_of_unit _ (row_unit (e:=7) (by decide) s hi)
    have vr := ZMod.mul_inv_of_unit _ (row_unit (p:=p) (e:=7) (i:=p-1-1-i) (by decide) (p-1-s) (by omega))
    change _*rowInv p 7 (p-1-s) (p-1-1-i)=1 at vr
    rw [r'] at vr
    let u := rowInv p 7 s i
    let v := rowInv p 7 (p-1-s) (p-1-1-i)
    have eqn : u+v=q*u*v := by linear_combination -v*ur-u*vr
    change q*v = -q*u-q^2*u^2-q^3*u^3 ∧ q^3*v^3 = -q^3*u^3
    constructor
    · linear_combination (q+q^2*u+q^3*u^2)*eqn + u^3*v*hq
    · linear_combination q^3*(u^2-u*v+v^2)*eqn+u*v*(u^2-u*v+v^2)*hq
  have h1 := sum_congr rfl (fun s hs => sum_congr rfl (fun i hi => (pair s i (mem_range.mp hs) (mem_range.mp hi)).1))
  have h3 := sum_congr rfl (fun s hs => sum_congr rfl (fun i hi => (pair s i (mem_range.mp hs) (mem_range.mp hi)).2))
  simp only [sum_sub_distrib,←mul_sum] at h1 h3
  rw [sum_reflect2 (fun s i => rowInv p 7 s i)] at h1
  rw [sum_reflect2 (fun s i => (rowInv p 7 s i)^3)] at h3
  have s3 : q^3*sum7 p 3=0 := by
    have u2 : IsUnit (2:R7 p) := (ZMod.isUnit_natCast_iff_not_dvd_pow
      (Fact.out : p.Prime) (by decide : 0 < 7)).mpr (Nat.not_dvd_of_pos_of_lt (by decide) (by omega : 2<p))
    apply u2.mul_left_cancel
    change 2*(q^3 * ∑ s ∈ range p, ∑ i ∈ range (p-1),(rowInv p 7 s i)^3)=2*0
    linear_combination h3
  have h1' : 2*q*sum7 p 1 = -q^2*sum7 p 2 := by
    simpa only [sum7,pow_one] using
      (show 2*q*(∑ s ∈ range p, ∑ i ∈ range (p-1),rowInv p 7 s i)= -q^2*sum7 p 2 by
        unfold sum7 at *
        linear_combination h1 - s3)
  constructor
  · simpa only [q,←pow_mul] using s3
  · simpa only [q,←pow_mul] using h1'

def groupedBlock (p t : ℕ) : ℕ := ∏ s ∈ range p, block p (p*t+s)

theorem grouped_block_formula {p : ℕ} [Fact p.Prime] (hp : 7≤p) (t : ℕ) :
    (groupedBlock p t:R7 p)=(groupedBlock p 0:R7 p) *
      (1-(p:R7 p)^6*kap7 p*((t:R7 p)+(t:R7 p)^2)) := by
  let q := (p:R7 p)^2
  let G := (p:R7 p)^6*kap7 p
  let v : R7 p := t
  have hq : q^4=0 := by dsimp [q]; rw [←pow_mul]; exact nil_ge7 p _ (by decide)
  have hg : G^2=0 := by dsimp [G]; rw [mul_pow,←pow_mul,nil_ge7 p _ (by decide),zero_mul]
  have hg2 : q^2*sum7 p 2=2*G := by dsimp [q,G]; linear_combination square7 hp
  have ⟨hc,ha⟩ := iter_harmonic7 hp
  have hq3 : q^3*sum7 p 3=0 := by simpa only [q,←pow_mul] using hc
  have u6 : IsUnit (6:R7 p) := (ZMod.isUnit_natCast_iff_not_dvd_pow
      (Fact.out : p.Prime) (by decide : 0 < 7)).mpr (Nat.not_dvd_of_pos_of_lt (by decide) (by omega : 6<p))
  have u2 : IsUnit (2:R7 p) := (ZMod.isUnit_natCast_iff_not_dvd_pow
      (Fact.out : p.Prime) (by decide : 0 < 7)).mpr (Nat.not_dvd_of_pos_of_lt (by decide) (by omega : 2<p))
  have ha' : 2*q*sum7 p 1 = -q^2*sum7 p 2 := by dsimp [q]; linear_combination ha
  have hg1 : q*sum7 p 1= -G := by apply u2.mul_left_cancel; linear_combination ha'-hg2
  let grid := (range p) ×ˢ (range (p-1))
  let f (b : ℕ × ℕ) := rowInv p 7 b.1 b.2
  have fm (d : ℕ) : (∑ m ∈ grid, (f m)^d)=sum7 p d := by
    simp only [grid,f,sum7,sum_product]
  have fm1 : (∑ m ∈ grid, f m)=sum7 p 1 := by simpa only [pow_one] using fm 1
  have h := product_cubic grid f (q*v) (by rw [mul_pow,hq,zero_mul])
  rw [fm1,fm 2,fm 3] at h
  have h11 : q^2*(sum7 p 1)^2=0 := by rw [←mul_pow,hg1]; simpa using hg
  have h111 : q^3*(sum7 p 1)^3=0 := by
    calc _ = (q^2*(sum7 p 1)^2)*(q*sum7 p 1) := by ring
         _ = 0 := by rw [h11,zero_mul]
  have h12 : q^3*sum7 p 1*sum7 p 2=0 := by
    calc _=(q*sum7 p 1)*(q^2*sum7 p 2) := by ring
         _=0 := by rw [hg1,hg2]; linear_combination -2*hg
  have hv : (∏ m ∈ grid,(1+q*v*f m)) = 1-G*(v+v^2) := by
    apply u6.mul_left_cancel

    linear_combination h+6*v*hg1+3*v^2*h11-3*v^2*hg2+
      v^3*h111-3*v^3*h12+2*v^3*hq3
  rw [←hv]
  simp only [groupedBlock,block,Nat.cast_prod, Nat.cast_add, Nat.cast_mul, Nat.mul_zero, zero_add]
  rw [show (∏ m ∈ grid, (1+q*v*f m)) = ∏ s ∈ range p, ∏ i ∈ range (p-1), (1+q*v*rowInv p 7 s i)
      by simp [grid,f,prod_product],←prod_mul_distrib]
  apply prod_congr rfl
  intro s _
  rw [prod_Ico_eq_prod_range,prod_Ico_eq_prod_range,←prod_mul_distrib]
  apply prod_congr rfl
  intro i hi
  have hu := ZMod.mul_inv_of_unit _ (row_unit (p:=p) (e:=7) (by decide) s (mem_range.mp hi))
  change _*rowInv p 7 s i=1 at hu
  dsimp [q,v]
  push_cast
  linear_combination -(p:R7 p)^2*(t:R7 p)*hu

theorem freeFact_group (p m : ℕ) : freeFact p (p*m)=∏ s ∈ range m,groupedBlock p s := by
  induction m with
  | zero => simp [freeFact]
  | succ m ih =>
    rw [prod_range_succ,←ih,Nat.mul_succ]
    simp [freeFact,groupedBlock,prod_range_add]

private theorem BinomialSevenHelpers.freed7 {p : ℕ} (g : R7 p) (hg : g^2=0)
    (h : ∀ t : ℕ, (groupedBlock p t:R7 p) = (groupedBlock p 0:R7 p)*
      (1-3*g*((t:R7 p)+(t:R7 p)^2))) (m : ℕ) :
    (freeFact p (p*m):R7 p)=(groupedBlock p 0:R7 p)^m *
      (1-g*((m:R7 p)^3-(m:R7 p))) := by
  induction m with
  | zero => simp [freeFact]
  | succ m ih =>
    have eqn : freeFact p (p*(m+1)) = freeFact p (p*m) * groupedBlock p m := by
      rw [freeFact_group p (m+1),freeFact_group p m,prod_range_succ]
    rw [eqn,Nat.cast_mul,ih,h m,pow_succ (groupedBlock p 0:R7 p) m,Nat.cast_succ]
    ring_nf
    simp [hg]

theorem grouped_unit {p : ℕ} [Fact p.Prime] : IsUnit (groupedBlock p 0:R7 p) := by
  simp only [groupedBlock,block,Nat.cast_prod,Nat.mul_zero,Nat.zero_add]
  apply IsUnit.prod_iff.mpr
  intro s _
  rw [prod_Ico_eq_prod_range]
  apply IsUnit.prod_iff.mpr
  intro i hi
  simpa only [Nat.cast_add,Nat.cast_mul,Nat.cast_one,add_comm (1:R7 p)] using
    row_unit (p:=p) (e:=7) (by decide) s (mem_range.mp hi)

private theorem BinomialSevenHelpers.resolve7 {p : ℕ} [Fact p.Prime] (a b high low : ℕ) (g : R7 p) (hg : g^2=0)
    (hfree : ∀ m : ℕ, (freeFact p (p*m):R7 p)=(groupedBlock p 0:R7 p)^m *
      (1-g*((m:R7 p)^3-(m:R7 p))))
    (hc : high*(freeFact p (p*a)*freeFact p (p*b))=low*freeFact p (p*(a+b))) :
    (high:R7 p) = (low:R7 p)*(1-3*g*(a:R7 p)*b*((a:R7 p)+b)) := by
  have h := congrArg (fun n : ℕ => (n:R7 p)) hc
  simp only [Nat.cast_mul,hfree,Nat.cast_add] at h
  have hh : (high:R7 p)*(1-g*((a:R7 p)^3-a))*(1-g*((b:R7 p)^3-b)) =
      (low:R7 p)*(1-g*(((a:R7 p)+(b:R7 p))^3-((a:R7 p)+(b:R7 p)))) := by
    apply ((grouped_unit (p:=p)).pow (a+b)).mul_left_cancel
    rw [pow_add] at h ⊢
    linear_combination h
  have hg3 : g^3=0 := by rw [pow_succ,hg,zero_mul]
  linear_combination (norm := (ring_nf; simp [hg,hg3]))
    (1+g*((a:R7 p)^3-a+(b:R7 p)^3-b))*hh

theorem refined_choose7 {p : ℕ} [Fact p.Prime] (hp : 7≤p) (a c : ℕ) :
    let factor := 1-(p:R7 p)^6*kap7 p*a*c*((a:R7 p)+c)
    ((p*(p*(a+c))).choose (p*(p*c)):R7 p) = ((p*(a+c)).choose (p*c):R7 p)*factor ∧
    (0 < a+c → ((p*(p*(a+c))-1).choose (p*(p*c)):R7 p)=((p*(a+c)-1).choose (p*c):R7 p)*factor) := by
  let G := (p:R7 p)^6*kap7 p
  let g := (3:R7 p)⁻¹ * G
  have hi : (3:R7 p)*(3:R7 p)⁻¹=1 := by
    apply ZMod.mul_inv_of_unit
    exact (ZMod.isUnit_natCast_iff_not_dvd_pow (Fact.out : p.Prime) (by decide : 0<7)).mpr
      (Nat.not_dvd_of_pos_of_lt (by decide) (by omega : 3<p))
  have hg : g^2=0 := by
    dsimp [g,G]
    rw [mul_pow,mul_pow,←pow_mul,nil_ge7 p _ (by decide)]; ring
  have h3g : 3*g=G := by dsimp [g]; linear_combination G*hi
  have hB (t : ℕ) : (groupedBlock p t:R7 p)=(groupedBlock p 0:R7 p)*
      (1-3*g*((t:R7 p)+(t:R7 p)^2)) := by rw [h3g,grouped_block_formula hp t]
  have cross := choose_cross p (p*a) (p*c) (Fact.out : p.Prime).pos
  rw [←Nat.mul_add] at cross
  change _*(freeFact p (p*a)*freeFact p (p*c))=_*freeFact p (p*(a+c)) at cross
  dsimp only
  change _= _*(1-G*a*c*((a:R7 p)+c)) ∧ _
  rw [←h3g]
  refine ⟨resolve7 a c _ _ g hg (freed7 g hg hB) cross,?_⟩
  intro h
  have H := shifted_cross p (p*a) (p*c) (Fact.out : p.Prime).pos
    (by rw [←Nat.mul_add]; exact Nat.mul_pos (Fact.out : p.Prime).pos h)
  rw [←Nat.mul_add] at H
  have hshift := resolve7 a c _ _ g hg (freed7 g hg hB) H
  rw [h3g] at hshift
  exact hshift

end A362728.HeightThree.Digits

end

/- heightthree.digits.MultipleSeven -/
section

open A362728.HeightTwo.Weights
namespace A362728.HeightThree.Digits
namespace MultipleSevenHelpers
end MultipleSevenHelpers
open MultipleSevenHelpers

private def MultipleSevenHelpers.stripped (q j a : ℕ) : ℕ :=
  ((q*j-1).choose (q*(j-a)))^2*(q*(j+a)-1).choose (q*j)

private theorem MultipleSevenHelpers.strip_weight (q j a : ℕ) (hq : 0<q) (hj : 0<j) (ha : a≤j) :
    a^2*W (q*j) (q*a)=j^2*stripped q j a := by
  have hqj := Nat.mul_pos hq hj
  have h := Nat.choose_mul_succ_eq (q*j-1) (q*(j-a))
  rw [show q*j-1+1=q*j by omega,←Nat.mul_sub,Nat.sub_sub_self ha,
    Nat.mul_sub,Nat.choose_symm (Nat.mul_le_mul_left q ha)] at h
  have e : a*(q*j).choose (q*a)=j*(q*j-1).choose (q*(j-a)) := by
    apply Nat.eq_of_mul_eq_mul_left hq
    rw [Nat.mul_sub]
    linear_combination -h
  unfold stripped W
  rw [←Nat.mul_add,show a^2*((q*j).choose (q*a)^2*(q*(j+a)-1).choose (q*j)) =
      (a*(q*j).choose (q*a))^2*(q*(j+a)-1).choose (q*j) by ring,e]
  ring

private theorem MultipleSevenHelpers.stripped_five {p j a : ℕ} [Fact p.Prime] (hp : 7≤p) (hj : 0<j) (ha : a≤j) :
    (stripped p j a:R5 p)=(stripped 1 j a:R5 p)*
      (1-(p:R5 p)^3*kap5 p*j*a*(3*(j:R5 p)-a)) := by
  have hJ : a+(j-a)=j := by omega
  have hf := (refined_choose5 hp a (j-a)).2 (by omega)
  rw [hJ] at hf
  have ht := (refined_choose5 hp a j).2 (by omega)
  rw [Nat.add_comm a j] at ht
  unfold stripped
  simp only [one_mul,Nat.cast_mul,Nat.cast_pow]
  rw [hf,ht,Nat.cast_sub ha]
  ring_nf
  simp [nil_ge5 p 6 (by decide),nil_ge5 p 9 (by decide)]

private theorem MultipleSevenHelpers.multiple_unit7 {p j a : ℕ} [Fact p.Prime] (hp : 7≤p) (hj : 0<j)
    (ha : a≤j) (hd : p∣j) (hu : ¬p∣a) :
    (W (p*j) (p*a):R7 p)=(W j a:R7 p)*
      (1-(p:R7 p)^3*kap7 p*j*a*(3*(j:R7 p)-a)) := by
  let f : R7 p := 1-(p:R7 p)^3*kap7 p*j*a*(3*(j:R7 p)-a)
  have hs := lift75 (p:=p) (x:=(stripped p j a:R7 p)) (y:=(stripped 1 j a:R7 p)*f) (by
    simp only [f,map_sub,map_one,map_mul,map_pow,map_natCast,map_ofNat,map_kap7]
    exact stripped_five hp hj ha)
  have high := congrArg (fun n : ℕ => (n:R7 p)) (strip_weight p j a (Fact.out : p.Prime).pos hj ha)
  have low := congrArg (fun n : ℕ => (n:R7 p)) (strip_weight 1 j a (by decide) hj ha)
  simp only [Nat.cast_mul,Nat.cast_pow,one_mul] at high low
  have hunit : IsUnit (a:R7 p) :=
    (ZMod.isUnit_natCast_iff_not_dvd_pow (Fact.out : p.Prime) (by decide : 0<7)).mpr hu
  change _=(W j a:R7 p)*f
  apply (hunit.pow 2).mul_left_inj.mp
  obtain ⟨k,hk⟩ := hd
  have hpow : (j:R7 p)^2=(p:R7 p)^2*(k:R7 p)^2 := by rw [hk,Nat.cast_mul,mul_pow]
  rw [hpow] at high low
  linear_combination high-f*low+(k:R7 p)^2*hs

/-- The contribution of a multiple of p in the raw Apéry sum, at input pj
where j itself is divisible by p. -/
theorem multiple_weight7 {p : ℕ} [Fact p.Prime] (hp : 7≤p) {j a : ℕ}
    (hj : 0<j) (ha : a≤j) (hd : p∣j) :
    (W (p*j) (p*a):R7 p) = (W j a:R7 p)*
      (1-(p:R7 p)^3*kap7 p*j*a*(3*(j:R7 p)-a)) := by
  by_cases ha' : p∣a
  · obtain ⟨k,rfl⟩ := hd
    obtain ⟨b,rfl⟩ := ha'
    have hbk := Nat.le_of_mul_le_mul_left ha (Fact.out : p.Prime).pos
    have hf := (refined_choose7 hp (k-b) b).1
    rw [Nat.sub_add_cancel hbk] at hf
    have hk : 0<k := Nat.pos_of_mul_pos_left hj
    have ht := (refined_choose7 hp b k).2 (by omega)
    rw [Nat.add_comm b k] at ht
    unfold W
    simp only [Nat.cast_mul,Nat.cast_pow]
    rw [←Nat.mul_add,←Nat.mul_add,hf,ht,Nat.cast_sub hbk]
    ring_nf
    simp [nil_ge7 p 12 (by decide),nil_ge7 p 18 (by decide)]
  · exact multiple_unit7 hp hj ha hd ha'

end A362728.HeightThree.Digits

end

/- heightthree.digits.RawSeven -/
section

open Finset OMA.S_oeis_a362728 A362728.HeightTwo.Weights

namespace A362728.HeightThree.Digits

theorem raw_digit_mod_seven {p : ℕ} [Fact p.Prime] (hp : 7≤p)
    {j : ℕ} (hj : 0 < j) (hd : p ∣ j) :
    (A108628 (p*j-1):R7 p) - (A108628 (j-1):R7 p) =
      -(p:R7 p)^3*kap7 p*(j:R7 p)^3*(aperyZetaTwo j:R7 p) := by
  rw [W_sum (Nat.mul_pos (Fact.out : p.Prime).pos hj),W_sum hj]
  simp only [Nat.cast_sum]
  rw [A362728.HeightTwo.RawBlocks.split_indices (Fact.out : p.Prime).pos j (fun i => (W (p*j) i:R7 p))]
  let z : R7 p := p
  let x : R7 p := j
  let M (a : ℕ) := x*(a:R7 p)*(3*x-a)*(W j a:R7 p)
  let U (a : ℕ) := (3*x-2)*x^2*(H j a:R7 p)
  have hm : (∑ a ∈ range (j+1), (W (p*j) (p*a):R7 p)) =
      (∑ a ∈ range (j+1), (W j a:R7 p)) - z^3*kap7 p*∑ a ∈ range (j+1), M a := by
    rw [mul_sum,←sum_sub_distrib]
    refine sum_congr rfl fun a ha => ?_
    rw [multiple_weight7 hp hj (Nat.le_of_lt_succ (mem_range.mp ha)) hd]
    dsimp [M,x,z]
    ring
  have hU : (∑ a ∈ range j, ∑ r ∈ Ico 1 p, (W (p*j) (p*a+r):R7 p)) =
      -(z^3*kap7 p*∑ a ∈ range (j+1), U a) := by
    have hz : U j=0 := by
      simp [U,H,Nat.choose_eq_zero_of_lt (show j-1<j by omega)]
    rw [sum_range_succ U j,hz,add_zero,mul_sum,←sum_neg_distrib]
    refine sum_congr rfl fun a ha => ?_
    rw [unit_block7 hp (mem_range.mp ha) hd]
    dsimp [U,x,z]
    ring
  have hC : (∑ a ∈ range (j+1), M a)+(∑ a ∈ range (j+1), U a) =
      x^3*(aperyZetaTwo j:R7 p) := by
    rw [←sum_add_distrib]
    exact A362728.HeightTwo.Weights.correction_sum hj
  rw [hm,hU]
  change _ = -z^3*kap7 p*x^3*(aperyZetaTwo j:R7 p)
  linear_combination -z^3*kap7 p*hC

end A362728.HeightThree.Digits

end

/- heightfour.kernel.Previous -/
section

open Finset PowerSeries A362728.PrimeIndex OMA.S_oeis_a362728 A362728.HeightThree
open A362728.HeightTwo A362728.HeightTwo.Terminating A362728.HeightTwo.Blocks
namespace A362728.HeightFour
namespace HeightFourPreviousHelpers
end HeightFourPreviousHelpers
open HeightFourPreviousHelpers

private theorem HeightFourPreviousHelpers.from_raw {p : ℕ} [pp : Fact p.Prime] (hp7 : 7≤p)
    (K : ℕ)
    (hr5 : ∀ j : ℕ, 0 < j → (A108628 (p*j-1):ZMod (p^5))-A108628 (j-1)=
      -(p:ZMod (p^5))^3*K*(j:ZMod (p^5))^3*aperyZetaTwo j)
    (hr7 : ∀ j : ℕ, 0 < j → p∣j → (A108628 (p*j-1):ZMod (p^7))-A108628 (j-1)=
      -(p:ZMod (p^7))^3*K*(j:ZMod (p^7))^3*aperyZetaTwo j)
    (hdiff : Residue.agrees (15*(p:ℚ)^2*(Sample.M p p-Sample.M p 0)) (0:ZMod (p^5)))
    : bound p 1 (kernelThree p (defect p pp.out)) := by
  have hflux := ShiftBase.zero_flux p (by omega) (pp.out.odd_of_ne_two (by omega))
  let Z : ℤ := aperyZetaTwo p+2*(aperyZetaTwo (p-1):ℤ)-5
  have hz : (p:ℚ)^2*Sample.M p 0=Z := by simpa only [Sample.M,Z,Int.cast_add,Int.cast_mul,
    Int.cast_sub,Int.cast_natCast,Int.cast_ofNat,HeightTwo.Terminating.B] using hflux
  have h1raw := hr5 1 (by decide)
  have b1 : aperyZetaTwo 1=3 := by decide +kernel
  have c0 : A108628 0=1 := by decide +kernel
  simp only [mul_one,Nat.sub_self,c0,Nat.cast_one,one_pow,b1,Nat.cast_ofNat] at h1raw
  have h0 := Sample.value_zero pp.out K Z hz (Boundary.endpoint_integer hp7 K h1raw)
  have h1 := Sample.value_one pp.out hp7 hdiff
  have f5 (j : ℕ) (hj : ¬p∣j) : (p:ℤ)^5∣(Bridge.rawC (p*j):ℤ)-Bridge.rawC j+
      (p:ℤ)^3*K*j^3*aperyZetaTwo j := by
    have jp : 0 < j := Nat.pos_of_ne_zero (fun e => hj (by rw [e]; exact dvd_zero _))
    have h := hr5 j jp
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    push_cast
    dsimp only [Bridge.rawC]
    linear_combination h
  have f7 (j : ℕ) (hj : ¬p∣j) : (p:ℤ)^7∣(Bridge.rawC (p*(p*j)):ℤ)-Bridge.rawC (p*j)+
      (p:ℤ)^6*K*j^3*aperyZetaTwo (p*j) := by
    have jp : 0 < j := Nat.pos_of_ne_zero (fun e => hj (by rw [e]; exact dvd_zero _))
    have h := hr7 (p*j) (Nat.mul_pos pp.out.pos jp) (dvd_mul_right p j)
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    push_cast at h ⊢
    dsimp only [Bridge.rawC]
    linear_combination h
  intro m
  simp only [Nat.cast_one,zpow_neg_one]
  rw [coeff_kernel_three_mod_iff hp7 m]
  have sq := Square.square_of_scalar hp7 m (K:ZMod (p^3)) h1 h0 (apery_scale_weighted pp.out hp7)
  have mx := mixed_convolutions hp7 K m f5 f7
  have h5 : IsUnit (5:ZMod (p^3)) := (ZMod.isUnit_natCast_iff_not_dvd_pow pp.out (by decide : 0<3)).mpr
    (Nat.not_dvd_of_pos_of_lt (by decide : 0 < 5) (by omega : 5<p))
  apply h5.mul_left_cancel
  linear_combination mx+sq

theorem kernel_three_bound {p : ℕ} [pp : Fact p.Prime] (hp7 : 7≤p) :
    bound p 1 (kernelThree p (defect p pp.out)) := by
  let K := (Digits.kap5 p).val
  apply from_raw hp7 K
  · intro j hj
    simpa only [K,ZMod.natCast_zmod_val] using Digits.raw_digit_mod_five hp7 hj
  · exact fun _ hj hd => Digits.raw_digit_mod_seven hp7 hj hd
  · exact Shift.sample_difference hp7 (ShiftBase.zero_flux_padded p (by omega) (pp.out.odd_of_ne_two (by omega)))

private theorem HeightFourPreviousHelpers.coeff_defect_multiple {p j : ℕ} [pp : Fact p.Prime] (hp7 : 7≤p) (hj : 0<j) :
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

theorem fourth_section_bound {p : ℕ} [pp : Fact p.Prime] (hp7 : 7≤p) :
    bound p 8 (sectionZero p (sectionZero p (sectionZero p (sectionZero p (defect p pp.out))))) := by
  intro j
  by_cases h : j=0
  · rw [h,coeff_sectionZero,mul_zero,coeff_sectionZero,mul_zero,coeff_sectionZero,mul_zero,coeff_sectionZero,mul_zero,coeff_zero_eq_constantCoeff_apply,defect_zero,padicNorm.zero]
    positivity
  simp only [coeff_sectionZero]
  apply (coeff_defect_multiple hp7 (Nat.mul_pos pp.out.pos (Nat.mul_pos pp.out.pos (Nat.mul_pos pp.out.pos (Nat.pos_of_ne_zero h))))).trans
  simp only [Nat.cast_mul,padicNorm.mul,padicNorm.padicNorm_p_of_prime]
  calc
    _ = ((p:ℚ)⁻¹)^8 * (padicNorm p (j:ℚ))^2 := by ring
    _ ≤ ((p:ℚ)⁻¹)^8 * 1^2 := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (padicNorm.nonneg _) (padicNorm.of_nat j) 2) (by positivity)
    _ = _ := by simp [zpow_neg]

end A362728.HeightFour

end

/- heightfour.kernel.FirstOrderThree -/
section

open PowerSeries A362728Taylor

open A362728.HeightTwo
namespace A362728.HeightFour

theorem first_order_three {p n : ℕ} [pp : Fact p.Prime] (hp7 : 7≤p) (hn : 0<n)
    (E V F : PowerSeries ℚ) (hE : X*derivative ℚ E=E*V) (e0 : constantCoeff E=1)
    (hF : X*derivative ℚ F=V-expand p pp.out.ne_zero V) (f0 : constantCoeff F=0)
    (fint : ∀ k, padicNorm p (coeff k F) ≤ 1) :
    ∃ R : PowerSeries ℚ, bound p 6 R ∧
      E^(n*p^3) = expand p pp.out.ne_zero (E^(n*p^2)) * (1+C ((n:ℚ)*p^3)*F+R) := by
  let x : ℚ := (n:ℚ)*p^3
  let U := rescale x (exp ℚ)
  let A : PowerSeries ℚ := U - (1+C x*X)
  let D : PowerSeries ℚ := U - (1+C x*X+C (x^2/2)*X^2)
  have hd : bound p 9 D := by
    intro k
    have ht := tail_series_bound (p:=p) (n:=n) (r:=3) hp7 hn (by decide) k
    norm_num only [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,Int.reduceMul] at ht ⊢
    exact ht
  have two : padicNorm p (2:ℚ)=1 := (padicNorm.nat_eq_one_iff 2).mpr
    (Nat.not_dvd_of_pos_of_lt (by decide) (by omega))
  have hhalf : padicNorm p (1/2:ℚ) ≤ 1 := by rw [padicNorm.div,padicNorm.one,two]; norm_num
  have hx2 : bound p 6 (C (x^2/2)*X^2) := by
    have h := bound_C_nat_scale (p:=p) (n^2) 6 _ hhalf
    rw [show (p:ℚ)^6*(n^2:ℕ)*(1/2)=x^2/2 by dsimp [x]; push_cast; ring] at h
    have hX : bound p 0 (X^2) := by
      intro k
      rw [coeff_X_pow]
      split_ifs <;> simp [padicNorm.zero]
    exact bound_mul (p:=p) (s:=6) (t:=0) (A:=C (x^2/2)) (B:=X^2) h hX
  have ha : bound p 6 A := by
    rw [show A=D+C (x^2/2)*X^2 by dsimp [A,D]; ring]
    exact bound_add (bound_weaken hd (by decide)) hx2
  have hs : HasSubst F := HasSubst.of_constantCoeff_zero f0
  refine ⟨A.subst F,fun k => subst_bound hs (by positivity) ha fint k, ?_⟩
  have ef := factor_powers pp.out.ne_zero E V F hE e0 hF f0 (n*p^2)
  rw [show p*(n*p^2)=n*p^3 by ring,Nat.cast_mul,Nat.cast_pow] at ef
  rw [ef]
  congr 1
  dsimp only [A]
  rw [subst_sub hs,subst_add hs,subst_mul hs,subst_X hs]
  simp [←coe_substAlgHom hs,U,x]

end A362728.HeightFour

end

/- heightfour.kernel.Residual -/
section

open PowerSeries A362728Taylor A362728.PrimeIndex OMA.S_oeis_a362728
open A362728.HeightTwo A362728.HeightThree
namespace A362728.HeightFour
namespace HeightFourResidualHelpers
end HeightFourResidualHelpers
open HeightFourResidualHelpers

noncomputable def kernelFour (p : ℕ) (F : PowerSeries ℚ) : PowerSeries ℚ :=
  C ((p:ℚ)^6)⁻¹ * sectionZero p (F * sectionZero p (sectionZero p (sectionZero p F))) +
  C (p:ℚ)⁻¹ * sectionZero p (kernelThree p F)

private theorem HeightFourResidualHelpers.project (p : ℕ) (N Q M d a b : ℚ) (F A B R : PowerSeries ℚ)
    (ha : d*a=M*N) (hb : d*b=Q) :
    sectionZero p ((1+C M*F+R)*(C N*A+C Q*B)) =
      (C N*sectionZero p A+C d*(C a*sectionZero p (F*A)+C b*sectionZero p B))+
      sectionZero p (C (M*Q)*(F*B)+R*(C N*A+C Q*B)) := by
  have hm (x y : ℚ) (U : PowerSeries ℚ) : C x*(C y*U)=C (x*y)*U := by rw [←mul_assoc,map_mul]
  have h : (1+C M*F+R)*(C N*A+C Q*B) = C N*A+C (M*N)*(F*A)+C Q*B+
      (C (M*Q)*(F*B)+R*(C N*A+C Q*B)) := by simp only [map_mul]; ring
  rw [h]
  simp only [sectionZero_add,sectionZero_C_mul,mul_add,hm d a,hm d b,ha,hb]
  ring

private theorem HeightFourResidualHelpers.descend {p u v : ℕ} (hp : 0<p) (hu : u=p*v)
    (E U S T W : PowerSeries ℚ) (he : E^u=expand p hp.ne' (E^v)*U)
    (hs : sectionZero p (U*S)=T+W) :
    coeff u (E^u*S)=coeff v (E^v*T)+coeff v (E^v*W) := by
  rw [he,mul_assoc,hu,←coeff_sectionZero,sectionZero_expand_mul hp,hs,mul_add,map_add]

set_option maxHeartbeats 2400000 in
theorem residual_four {p n : ℕ} [pp : Fact p.Prime] (hp7 : 7≤p) (hn : 0 < n)
    (E : PowerSeries ℚ) (e0 : constantCoeff E=1) (hE : X*derivative ℚ E=E*source) :
    padicNorm p ((diag E (n*p^4)-diag E (n*p^3)) -
      (p:ℚ)^11*n^2 * coeff n (E^n * kernelFour p (defect p pp.out))) ≤ (p:ℚ)^(-(12:ℤ)) := by
  let F := defect p pp.out
  let G := sectionZero p F
  let H := sectionZero p (F^2)
  let J := sectionZero p G
  let I := sectionZero p J
  let K := HeightTwo.kernel p F
  let V := kernelThree p F
  let P : ℚ := p
  let L : ℚ := n*P
  let M : ℚ := n*P^2
  let X3 : ℚ := n*P^3
  let N : ℚ := n*P^4
  let S := C N*G + C (N^2/2)*H
  let T := C N*J + C (P^9*n^2)*K
  let U := C N*I + C (P^10*n^2)*V
  have hP : P ≠ 0 := by dsimp [P]; exact_mod_cast pp.out.ne_zero
  have he (k : ℕ) : padicNorm p (coeff k E) ≤ 1 := by
    obtain ⟨Z,hZ⟩ := integral_H1 E e0 hE
    rw [hZ,coeff_map]
    exact padicNorm.of_int _
  have hepow (k : ℕ) : bound p 0 (E^k) := by
    simpa only [bound,Nat.cast_zero,neg_zero,zpow_zero] using coeff_pow_bound he k
  have hFp : ∀ k, padicNorm p (coeff k F) ≤ 1 := defect_int pp.out hp7
  have hf0 : bound p 0 F := by simpa only [bound,Nat.cast_zero,neg_zero,zpow_zero] using hFp
  have hG : bound p 2 G := defect_section_bound hp7
  have hH : bound p 1 H := square_section_bound hp7
  have hJ : bound p 4 J := defect_double_bound hp7
  have hI : bound p 6 I := triple_bound hp7
  have hK : bound p 1 K := kernel_two_bound hp7
  have hV : bound p 1 V := kernel_three_bound hp7
  have hI4 : bound p 8 (sectionZero p I) := fourth_section_bound hp7
  have halfUnit : padicNorm p (1/2:ℚ) ≤ 1 := by
    have two : padicNorm p (2:ℚ)=1 := (padicNorm.nat_eq_one_iff 2).mpr
      (Nat.not_dvd_of_pos_of_lt (by decide) (by omega))
    rw [padicNorm.div,padicNorm.one,two]; norm_num
  have bscale (a b : ℕ) : bound p a (C (P^a*n^b)) := by
    have h := bound_C_nat_scale (p:=p) (n^b) a 1 padicNorm.one.le
    simpa only [P,Nat.cast_pow,mul_one] using h
  have bN : bound p 4 (C N) := by simpa only [N,pow_one,mul_comm] using bscale 4 1
  have bQ : bound p 8 (C (N^2/2)) := by
    have h := bound_C_nat_scale (p:=p) (n^2) 8 _ halfUnit
    rwa [show (p:ℚ)^8*((n^2:ℕ):ℚ)*(1/2)=N^2/2 by dsimp [N,P]; push_cast; ring] at h
  have bXQ : bound p 11 (C (X3*(N^2/2))) := by
    have h := bound_C_nat_scale (p:=p) (n^3) 11 _ halfUnit
    rwa [show (p:ℚ)^11*((n^3:ℕ):ℚ)*(1/2)=X3*(N^2/2) by dsimp [X3,N,P]; push_cast; ring] at h
  have bMK : bound p 11 (C (M*(P^9*n^2))) := by
    rw [show M*(P^9*n^2)=P^11*n^3 by dsimp [M]; ring]; exact bscale 11 3
  have bLV : bound p 11 (C (L*(P^10*n^2))) := by
    rw [show L*(P^10*n^2)=P^11*n^3 by dsimp [L]; ring]; exact bscale 11 3
  have bS : bound p 6 S := bound_add (bound_mul (s:=4) (t:=2) bN hG)
      (bound_weaken (bound_mul (s:=8) (t:=1) bQ hH) (by decide))
  have bT : bound p 8 T := bound_add (bound_mul (s:=4) (t:=4) bN hJ)
      (bound_weaken (bound_mul (s:=9) (t:=1) (bscale 9 2) hK) (by decide))
  have bU : bound p 10 U := bound_add (bound_mul (s:=4) (t:=6) bN hI)
      (bound_weaken (bound_mul (s:=10) (t:=1) (bscale 10 2) hV) (by decide))
  have v0 : constantCoeff source = 0 := by rw [←coeff_zero_eq_constantCoeff_apply]; simp [source]
  obtain ⟨f0,hF⟩ := integrated_defect p pp.out.ne_zero source v0
  obtain ⟨R3,bR3,eR3⟩ := first_order_three hp7 hn E source F hE e0 hF f0 hFp
  obtain ⟨R2,bR2,eR2⟩ := first_order_two hp7 hn E source F hE e0 hF f0 hFp
  obtain ⟨R1,bR1,eR1⟩ := first_order hp7 hn E source F hE e0 hF f0 hFp
  let W0 := C (X3*(N^2/2))*(F*H)+R3*S
  let W1 := C (M*(P^9*n^2))*(F*K)+R2*T
  let W2 := C (L*(P^10*n^2))*(F*V)+R1*U
  let D := C N*sectionZero p I + sectionZero p W2
  have bW0 : bound p 12 W0 := bound_add (bound_mul (s:=11) (t:=1) bXQ (bound_mul hf0 hH))
      (bound_mul (s:=6) (t:=6) bR3 bS)
  have bW1 : bound p 12 W1 := bound_add (bound_mul (s:=11) (t:=1) bMK (bound_mul hf0 hK))
      (bound_mul (s:=4) (t:=8) bR2 bT)
  have bW2 : bound p 12 W2 := bound_add (bound_mul (s:=11) (t:=1) bLV (bound_mul hf0 hV))
      (bound_mul (s:=2) (t:=10) bR1 bU)
  have bD : bound p 12 D := bound_add (bound_mul (s:=4) (t:=8) bN hI4) (bound_sectionZero bW2)
  have red2 : sectionZero p ((1+C X3*F+R3)*S)=T+sectionZero p W0 := by
    apply project p N (N^2/2) X3 (P^9*n^2) (P^2)⁻¹ (1/(2*P)) F G H R3
    · dsimp [X3,N]; field_simp
    · dsimp [N]; field_simp
  have red3 : sectionZero p ((1+C M*F+R2)*T)=U+sectionZero p W1 := by
    apply project p N (P^9*n^2) M (P^10*n^2) (P^4)⁻¹ P⁻¹ F J K R2
    · dsimp [M,N]; field_simp
    · field_simp
  have red4 : sectionZero p ((1+C L*F+R1)*U)=C (P^11*n^2)*kernelFour p F+D := by
    have h := project p N (P^10*n^2) L (P^11*n^2) (P^6)⁻¹ P⁻¹ F I V R1
      (by dsimp [L,N]; field_simp) (by field_simp)
    change _=(C N*sectionZero p I+C (P^11*n^2)*kernelFour p F)+sectionZero p W2 at h
    rw [h]; dsimp only [D]; ring
  have h1 : coeff (n*p^4) (expand p pp.out.ne_zero (E^(n*p^3))*(C N*F+C (N^2/2)*F^2)) =
      coeff (n*p^3) (E^(n*p^3)*S) := by
    rw [show n*p^4=p*(n*p^3) by ring,←coeff_sectionZero,sectionZero_expand_mul pp.out.pos]
    simp only [sectionZero_add,sectionZero_C_mul,S,G,H]
  have h2 := descend pp.out.pos (show n*p^3=p*(n*p^2) by ring) E _ S T _ eR3 red2
  have h3 := descend pp.out.pos (show n*p^2=p*(n*p) by ring) E _ T U _ eR2 red3
  have h4 := descend pp.out.pos (show n*p=p*n by ring) E _ U _ D eR1 red4
  rw [mul_left_comm (E^n),coeff_C_mul] at h4
  have err := quadratic_remainder (p:=p) (n:=n) (r:=4) hp7 hn (by decide) E source F
    hE e0 hF f0 he hFp
  change padicNorm p ((diag E (n*p^4)-diag E (n*p^3)) -
    coeff (n*p^4) (expand p pp.out.ne_zero (E^(n*p^3)) *
      (C ((n*p^4:ℕ):ℚ)*F+C (((n*p^4:ℕ):ℚ)^2/2)*F^2))) ≤ (p:ℚ)^(-(12:ℤ)) at err
  rw [Nat.cast_mul,Nat.cast_pow] at err
  rw [h1,h2,h3,h4] at err
  have ew0 := bound_mul (hepow (n*p^2)) (bound_sectionZero bW0) (n*p^2)
  have ew1 := bound_mul (hepow (n*p)) (bound_sectionZero bW1) (n*p)
  have ed := bound_mul (hepow n) bD n
  have e := padicNorm.nonarchimedean.trans (max_le err ew0)
  have ee := padicNorm.nonarchimedean.trans (max_le e ew1)
  have eee := padicNorm.nonarchimedean.trans (max_le ee ed)
  have cancel (a b c d e : ℚ) : a-(b+c+d+e)+e+d+c=a-b := by ring
  simpa only [cancel] using eee

end A362728.HeightFour

end

/- heightfour.kernel.Criterion -/
section

open PowerSeries A362728.PrimeIndex OMA.S_oeis_a362728

open A362728.HeightTwo A362728.HeightThree
namespace A362728.HeightFour

/-- A zero reduction of the height-four kernel yields the height-four congruence for
every multiplier. -/
theorem height_four_of_kernel {p n : ℕ} [pp : Fact p.Prime] (hp7 : 7≤p) (hn : 0<n)
    (E : PowerSeries ℚ) (e0 : constantCoeff E=1) (hE : X*derivative ℚ E=E*source)
    (hk : bound p 1 (kernelFour p (defect p pp.out))) :
    ∃ z : ℤ, diag E (n*p^4)-diag E (n*p^3)=(p:ℚ)^12*z := by
  obtain ⟨Z,hZ⟩ := integral_H1 E e0 hE
  have he (k : ℕ) : padicNorm p (coeff k E) ≤ 1 := by
    rw [hZ, coeff_map]; exact padicNorm.of_int _
  have hpE : bound p 0 (E^n) := by
    simpa only [bound,Nat.cast_zero,neg_zero,zpow_zero] using A362728Taylor.coeff_pow_bound he n
  have hs : bound p 11 (C ((p:ℚ)^11*n^2)) := by
    have h := bound_C_nat_scale (p:=p) (n^2) 11 1 padicNorm.one.le
    rw [show (p:ℚ)^11* ((n^2:ℕ):ℚ)*1=(p:ℚ)^11*n^2 by push_cast; ring] at h
    exact h
  have hmain := bound_mul hs (bound_mul hpE hk) n
  rw [coeff_C_mul] at hmain
  have herr := residual_four hp7 hn E e0 hE
  have hdiag : padicNorm p (diag E (n*p^4)-diag E (n*p^3)) ≤ (p:ℚ)^(-(12:ℤ)) := by
    have hh := padicNorm.nonarchimedean.trans (max_le herr hmain)
    rwa [sub_add_cancel] at hh
  have hem (j : ℕ) : diag E j = ((coeff j (Z^j):ℤ):ℚ) := by
    rw [OMA.S_oeis_a362728.diag,hZ,←map_pow,coeff_map]; rfl
  rw [hem,hem,←Int.cast_sub] at hdiag
  obtain ⟨z,hz⟩ := (padicNorm.dvd_iff_norm_le (p:=p) (n:=12)).mpr hdiag
  refine ⟨z,?_⟩
  rw [hem,hem,←Int.cast_sub,hz]
  push_cast
  rfl

end A362728.HeightFour

end

open PowerSeries OMA.S_oeis_a362728 A362728.PrimeIndex A362728.HeightTwo A362728.HeightFour

/-- Divisibility of the fourth Cartier kernel implies the fourth-height diagonal congruence. -/
theorem OMA.solution : OMA.R_oeis_a362728_R1.H2 := by
  intro p hp h7
  let : Fact p.Prime := ⟨hp⟩
  change (∀ k, padicNorm p (coeff k (kernelFour p (defect p hp))) ≤ (p:ℚ)⁻¹) →
    ∀ E : PowerSeries ℚ, constantCoeff E=1 → X*derivative ℚ E=E*source →
    ∀ n : ℕ, 0 < n → ∃ z : ℤ, diag E (n*p^4)-diag E (n*p^3)=(p:ℚ)^12*z
  intro hk E e0 he n hn
  apply height_four_of_kernel h7 hn E e0 he
  intro k
  simpa only [Nat.cast_one,zpow_neg_one] using hk k
