import ProductPeriods
import PrimeWeights

namespace A015134
open Function

/-- Cycle lengths, with one entry for each cycle of the indicated finite modulus. -/
def smallCycles : ℕ → List ℕ
  | 1 => [1]
  | 2 => [1,3]
  | 3 => [1,8]
  | 4 => [1,3,6,6]
  | 5 => [1,4,20]
  | 6 => [1,3,8,24]
  | 10 => [1,3,4,12,20,60]
  | _ => []

private def candidate (m : ℕ) (z : ZMod m × ZMod m) : ℕ :=
  ((smallCycles m).find? (fun t => decide ((pairMove m)^[t] z=z))).getD 0

private def certificate (m : ℕ) [NeZero m] : Prop :=
  (∀ z : ZMod m × ZMod m, let t := candidate m z
    0<t ∧ (pairMove m)^[t] z=z ∧ ∀ i : Fin t, i.val≠0 → i.val ∣ t → (pairMove m)^[i.val] z≠z) ∧
  Finset.univ.val.map (candidate m) =
    ((smallCycles m).flatMap (fun t => List.replicate t t) : Multiset ℕ)

private instance (m : ℕ) [NeZero m] : Decidable (certificate m) := by
  unfold certificate
  infer_instance

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem valid_certificate (m : ℕ) [NeZero m] (hm : m ∈ ([1,2,3,4,5,6,10] : List ℕ)) :
    certificate m := by
  have h : certificate 1 ∧ certificate 2 ∧ certificate 3 ∧ certificate 4 ∧
      certificate 5 ∧ certificate 6 ∧ certificate 10 := by decide +kernel
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₁₀⟩ := h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption

private theorem weighted_replicates (ts : List ℕ) (f : ℕ → ℚ) :
    ((ts.flatMap (fun t => List.replicate t t)).map f).sum =
      (ts.map (fun t : ℕ => (t:ℚ)*f t)).sum := by
  induction ts with
  | nil => rfl
  | cons t ts ih => simp [ih, nsmul_eq_mul]

/-- For an arbitrary rational weight, sum over states by their exact period. -/
theorem small_profile (m : ℕ) [NeZero m] (hm : m ∈ ([1,2,3,4,5,6,10] : List ℕ)) (f : ℕ → ℚ) :
    (∑ z : ZMod m × ZMod m, f (minimalPeriod (pairMove m) z)) =
      ((smallCycles m).map (fun t : ℕ => (t:ℚ)*f t)).sum := by
  obtain ⟨good, hist⟩ := valid_certificate m hm
  have hc (z : ZMod m × ZMod m) : minimalPeriod (pairMove m) z = candidate m z := by
    obtain ⟨hpos, hper, hshort⟩ := good z
    have h : IsPeriodicPt (pairMove m) (candidate m z) z := hper
    apply (h.minimalPeriod_le hpos).antisymm
    by_contra! hlt
    exact hshort ⟨_,hlt⟩ (Nat.ne_of_gt (h.minimalPeriod_pos hpos)) h.minimalPeriod_dvd
      (isPeriodicPt_minimalPeriod _ _)
  simp_rw [hc]
  change (Finset.univ.val.map (f ∘ candidate m)).sum = _
  rw [← Multiset.map_map, hist]
  simpa using weighted_replicates (smallCycles m) f

private theorem scaled_lcm (a b : ℕ) (ha : 0<a) (hb : 0<b) :
    (a:ℚ)*(1/(a.lcm b:ℕ)) = (a.gcd b:ℚ)/b := by
  rw [mul_one_div, div_eq_div_iff]
  · exact_mod_cast (Nat.gcd_mul_lcm a b).symm
  · exact_mod_cast (Nat.ne_of_gt (Nat.lcm_pos ha hb))
  · exact_mod_cast (Nat.ne_of_gt hb)

theorem a_mul_small {m n : ℕ} [NeZero m] [NeZero n]
    (hm : m ∈ ([1,2,3,4,5,6,10] : List ℕ)) (h : m.Coprime n) :
    (OMA.S_oeis_a015134.a (m*n) : ℚ) = ∑ w : ZMod n × ZMod n,
      ((smallCycles m).map (fun t =>
        (Nat.gcd t (minimalPeriod (pairMove n) w) : ℚ) / minimalPeriod (pairMove n) w)).sum := by
  rw [a_mul_coprime h, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro w _
  let L := minimalPeriod (pairMove n) w
  have inj : Injective (pairMove n) := by
    intro x y e
    have e₂ : x.2 = y.2 := congrArg Prod.fst e
    have e₁ : x.1+x.2 = y.1+y.2 := congrArg Prod.snd e
    exact Prod.ext (add_right_cancel (e₂ ▸ e₁)) e₂
  have hL : 0<L := minimalPeriod_pos_iff_mem_periodicPts.mpr (by
    rw [injective_iff_periodicPts_eq_univ.mp inj]; trivial)
  have pos : ∀ t ∈ smallCycles m, 0<t := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  change (∑ v : ZMod m × ZMod m, (1:ℚ)/(Nat.lcm (minimalPeriod (pairMove m) v) L : ℕ)) = _
  rw [small_profile m hm (fun r => (1:ℚ)/(Nat.lcm r L : ℕ))]
  congr 1
  exact List.map_congr_left (fun t ht => scaled_lcm t L (pos t ht) hL)

private theorem sum_ratios (ts : List ℕ) (L : ℕ) :
    (ts.map (fun t => (Nat.gcd t L : ℚ)/L)).sum = (gcdWeight ts L : ℚ)/L := by
  induction ts with
  | nil => simp [gcdWeight]
  | cons t ts ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    simp [gcdWeight, add_div]

theorem a_mul_small_weight {m n : ℕ} [NeZero m] [NeZero n]
    (hm : m ∈ ([1,2,3,4,5,6,10] : List ℕ)) (h : m.Coprime n) :
    (OMA.S_oeis_a015134.a (m*n) : ℚ) = ∑ w : ZMod n × ZMod n,
      (gcdWeight (smallCycles m) (minimalPeriod (pairMove n) w) : ℚ) /
        minimalPeriod (pairMove n) w := by
  rw [a_mul_small hm h]
  exact Finset.sum_congr rfl (fun w _ => sum_ratios _ _)

end A015134

