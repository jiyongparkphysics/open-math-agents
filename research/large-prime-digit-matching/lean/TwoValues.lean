import Stabilizer

namespace MatchingPeeling

private theorem digit_cast_inj {p : ℕ} (hp : 23 ≤ p) {d f : ℕ} (hd : d ≤ 10)
    (hf : f ≤ 10) (eq : (d : ZMod p) = (f : ZMod p)) : d = f := by
  have h := congrArg ZMod.val eq
  rwa [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at h

/-- Any multiplicities of two possible coefficients can be matched on an arbitrary digit subset. -/
theorem two_values_match {p : ℕ} [Fact p.Prime] (hp : 23 ≤ p)
    {R : Type*} [DecidableEq R] (I : Finset R) (D : Finset ℕ)
    (digits : D ⊆ Finset.Icc 1 10) (size : I.card = D.card)
    (A : R → ZMod p) {u v : ZMod p} (hu : u ≠ 0) (hv : v ≠ 0)
    (two : ∀ i ∈ I, A i = u ∨ A i = v) :
    Rainbow (fun i (d : ℕ) => A i * (d : ZMod p)) I D := by
  classical
  by_contra bad
  obtain ⟨R',hR,J,hJ,hsize,hequal,hblock,_⟩ := blocked_core size bad
  obtain ⟨r,hr⟩ := Finset.card_pos.mp (show 0 < R'.card by omega)
  have nonempty : J.Nonempty := Finset.card_pos.mp (show 0 < J.card by omega)
  have rangeJ := hJ.trans digits
  let y := if A r = u then v else u
  have hr0 : A r ≠ 0 := by rcases two r (hR hr) with h|h <;> simp_all
  have hy0 : y ≠ 0 := by by_cases h : A r = u <;> simp [y,h,hu,hv]
  have cover (i) (hi : i ∈ R') : A i = A r ∨ A i = y := by
    rcases two r (hR hr) with h|h
    · rw [h]
      simpa [y,h] using two i (hR hi)
    · by_cases h' : A r = u
      · rw [h']
        simpa [y,h'] using two i (hR hi)
      · rw [h]
        simpa [y,h'] using (two i (hR hi)).symm
  have other (e : ℕ) (he : e ∈ J) :
      ∃ f ∈ J, f ≠ e ∧ y * (f : ZMod p) = A r * (e : ZMod p) := by
    obtain ⟨i,j,eq⟩ := hblock r hr e he
    change A i.val * (j.val : ZMod p) = A r * (e : ZMod p) at eq
    obtain ⟨ne,mem⟩ := Finset.mem_erase.mp j.property
    rcases cover i.val (Finset.mem_of_mem_erase i.property) with h|h
    · rw [h] at eq
      exact (ne (digit_cast_inj hp (Finset.mem_Icc.mp (rangeJ mem)).2
        (Finset.mem_Icc.mp (rangeJ he)).2 (mul_left_cancel₀ hr0 eq))).elim
    · exact ⟨j.val,mem,ne,h ▸ eq⟩
  have stable : A r / y = 1 := digit_stabilizer hp nonempty rangeJ (div_ne_zero hr0 hy0) (by
    intro d hd
    obtain ⟨f,hf,_,eq⟩ := other d hd
    refine ⟨f,hf,?_⟩
    field_simp
    linear_combination -eq)
  have same : A r = y := (div_eq_one_iff_eq hy0).mp stable
  obtain ⟨d,hd⟩ := nonempty
  obtain ⟨f,hf,ne,eq⟩ := other d hd
  rw [same] at eq
  exact ne (digit_cast_inj hp (Finset.mem_Icc.mp (rangeJ hf)).2
    (Finset.mem_Icc.mp (rangeJ hd)).2 (mul_left_cancel₀ hy0 eq))

end MatchingPeeling
