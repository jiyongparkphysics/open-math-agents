import Peeling

namespace MatchingPeeling

/-- Among the first `card α + 1` members of an orbit there is an ordered collision. -/
private theorem repeat_along_orbit {α : Type*} [Fintype α] (s : ℕ → α) :
    ∃ i j : ℕ, i < j ∧ j ≤ Fintype.card α ∧ s i = s j := by
  obtain ⟨a,b,hab,heq⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun i : Fin (Fintype.card α + 1) => s i.val) (by simp)
  rcases lt_or_gt_of_ne hab with h | h
  · exact ⟨a,b,h,by omega,heq⟩
  · exact ⟨b,a,h,by omega,heq.symm⟩

variable {R : Type*} [DecidableEq R]

/-- If column `e` has no removable cell, a cycle of distinct-row changes gives a short
multiplicative relation with entries from the other columns. Repeated digit factors are allowed. -/
theorem blocked_digit_product {G : Type*} [CommMonoid G] (A : R → G) (d : ℕ → G)
    {I : Finset R} {E : Finset ℕ} {e : ℕ} (hI : I.Nonempty)
    (hA : ∀ i ∈ I, IsUnit (A i))
    (collision : ∀ r ∈ I, ∃ i : I.erase r, ∃ j : E.erase e, A i.val * d j.val = A r * d e) :
    ∃ l : ℕ, 2 ≤ l ∧ l ≤ I.card ∧ ∃ f : Fin l → E.erase e,
      (d e)^l = ∏ i, d (f i).val := by
  classical
  have existsStep (r : I) : ∃ i : I, ∃ j : E.erase e, i ≠ r ∧ A i.val * d j.val = A r.val * d e := by
    obtain ⟨i,j,h⟩ := collision r r.property
    exact ⟨⟨i.val,Finset.mem_of_mem_erase i.property⟩,j,
      fun hi => Finset.ne_of_mem_erase i.property (congrArg Subtype.val hi),h⟩
  choose next digit separate rel using existsStep
  obtain ⟨x,hx⟩ := hI
  let orbit (i : ℕ) : I := next^[i] ⟨x,hx⟩
  have succ (i : ℕ) : orbit (i+1) = next (orbit i) := Function.iterate_succ_apply' _ _ _
  obtain ⟨i,j,hij,hj,heq⟩ := repeat_along_orbit orbit
  let l := j-i
  have endpt : orbit (i+l) = orbit i := by rw [show i+l=j by dsimp [l]; omega,heq]
  have lower : 2 ≤ l := by
    by_contra! small
    have lone : l = 1 := by dsimp [l] at *; omega
    rw [lone,succ] at endpt
    exact separate (orbit i) endpt
  have telescope (k : ℕ) : A (orbit i).val * (d e)^k =
      A (orbit (i+k)).val * ∏ t ∈ Finset.range k, d (digit (orbit (i+t))).val := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ,← mul_assoc,ih,Finset.prod_range_succ,← Nat.add_assoc,succ]
      rw [mul_right_comm _ _ (d e),← rel (orbit (i+k))]
      ac_rfl
  refine ⟨l,lower,?_,fun t => digit (orbit (i+t.val)),?_⟩
  · simpa [l] using (show l ≤ Fintype.card I by dsimp [l]; omega)
  · rw [Fin.prod_univ_eq_prod_range (fun t => d (digit (orbit (i+t))).val)]
    have h := telescope l
    rw [endpt] at h
    exact (hA _ (orbit i).property).mul_left_cancel h

/-- A failed matching forces a modular product relation at each digit of its blocked core. -/
theorem fullyBlocked_digit_modEq {p : ℕ} {I : Finset R} {E : Finset ℕ}
    (A : R → ZMod p) (hI : I.Nonempty) (hA : ∀ i ∈ I, IsUnit (A i))
    (hb : FullyBlocked (fun i (d : ℕ) => A i * (d : ZMod p)) I E) {e : ℕ} (he : e ∈ E) :
    ∃ l : ℕ, 2 ≤ l ∧ l ≤ I.card ∧ ∃ f : Fin l → E.erase e,
      e^l ≡ (∏ i, (f i).val) [MOD p] := by
  obtain ⟨l,hl,hu,f,h⟩ := blocked_digit_product A (fun d : ℕ => (d : ZMod p)) hI hA
    (fun r hr => hb r hr e he)
  exact ⟨l,hl,hu,f,(ZMod.natCast_eq_natCast_iff _ _ _).mp (by simpa using h)⟩

/-- The largest column of a blocked square forces a strictly positive integer difference
divisible by the modulus. The estimate by `10^8` uses only the digit and row bounds. -/
theorem max_digit_obstruction {p : ℕ} {I : Finset R} {E : Finset ℕ}
    (A : R → ZMod p) (hI : I.Nonempty) (hA : ∀ i ∈ I, IsUnit (A i))
    (hb : FullyBlocked (fun i (d : ℕ) => A i * (d : ZMod p)) I E)
    (hE : E.Nonempty) (hDigits : E ⊆ Finset.Icc 1 10) (hRows : I.card ≤ 8) :
    let e := E.max' hE
    ∃ l : ℕ, 2 ≤ l ∧ l ≤ I.card ∧ ∃ f : Fin l → E.erase e,
      0 < e^l - ∏ t, (f t).val ∧ e^l - ∏ t, (f t).val < 10^8 ∧ p ∣ e^l - ∏ t, (f t).val := by
  classical
  let e := E.max' hE
  have he : e ∈ E := E.max'_mem hE
  obtain ⟨l,hl,hu,f,hmod⟩ := fullyBlocked_digit_modEq A hI hA hb he
  have hpos (t : Fin l) : 0 < (f t).val :=
    (Finset.mem_Icc.mp (hDigits (Finset.mem_of_mem_erase (f t).property))).1
  have hlt (t : Fin l) : (f t).val < e := lt_of_le_of_ne
    (E.le_max' _ (Finset.mem_of_mem_erase (f t).property)) (Finset.ne_of_mem_erase (f t).property)
  have nonempty : (Finset.univ : Finset (Fin l)).Nonempty := ⟨⟨0,by omega⟩,Finset.mem_univ _⟩
  have hprod : (∏ t, (f t).val) < e^l := by
    simpa using Finset.prod_lt_prod_of_nonempty (g := fun _ : Fin l => e)
      (fun t _ => hpos t) (fun t _ => hlt t) nonempty
  have hprodpos : 0 < ∏ t, (f t).val := Finset.prod_pos (fun t _ => hpos t)
  have epow : e^l ≤ 10^8 := calc
    e^l ≤ 10^l := Nat.pow_le_pow_left (Finset.mem_Icc.mp (hDigits he)).2 l
    _ ≤ 10^8 := Nat.pow_le_pow_right (by decide) (hu.trans hRows)
  exact ⟨l,hl,hu,f,Nat.sub_pos_of_lt hprod,
    (Nat.sub_lt (hprodpos.trans hprod) hprodpos).trans_le epow,
    (Nat.modEq_iff_dvd' hprod.le).mp hmod.symm⟩

/-- Every square of at most eight unit rows and distinct decimal digits 1 through 10 has a
rainbow matching over any modulus at least `10^8`. No primality assumption is needed. -/
theorem rainbow_of_large_modulus {p : ℕ} {I : Finset R} {E : Finset ℕ}
    (A : R → ZMod p) (hA : ∀ i ∈ I, IsUnit (A i)) (hp : 10^8 ≤ p)
    (hDigits : E ⊆ Finset.Icc 1 10) (hRows : I.card ≤ 8) (hsize : I.card = E.card) :
    Rainbow (fun i (d : ℕ) => A i * (d : ZMod p)) I E := by
  classical
  by_contra h
  obtain ⟨K,hKI,J,hJE,hK,hcard,hblocked,_⟩ := blocked_core hsize h
  have hKpos : K.Nonempty := Finset.card_pos.mp (by omega)
  have hJpos : J.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨l,_,_,f,hpos,htop,hdvd⟩ := max_digit_obstruction A hKpos (fun i hi => hA i (hKI hi))
    hblocked hJpos (hJE.trans hDigits) ((Finset.card_le_card hKI).trans hRows)
  have := Nat.le_of_dvd hpos hdvd
  omega

end MatchingPeeling
