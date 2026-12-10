import Peeling

namespace MatchingPeeling

private theorem cross_ne {p d e : ℕ} [Fact p.Prime] (hp : 23 ≤ p)
    (hd : d ∈ Finset.Icc 1 10) (he : e ∈ Finset.Icc 1 10) (hne : d ≠ e)
    {a b : ZMod p} (ha : IsUnit a) (h₁ : a * (d : ZMod p) = b * e)
    (h₂ : a * (e : ZMod p) = b * d) : False := by
  obtain ⟨hd₁,hd₂⟩ := Finset.mem_Icc.mp hd
  obtain ⟨he₁,he₂⟩ := Finset.mem_Icc.mp he
  have hpowers : a * ((d : ZMod p)^2 - (e : ZMod p)^2) = 0 := by
    linear_combination (d : ZMod p) * h₁ - (e : ZMod p) * h₂
  have hs := (mul_eq_zero.mp hpowers).resolve_left ha.ne_zero
  have hfact : ((d : ZMod p)-e) * ((d : ZMod p)+e) = 0 := by linear_combination hs
  rcases mul_eq_zero.mp hfact with same | opposite
  · have h := (ZMod.natCast_eq_natCast_iff' d e p).mp (sub_eq_zero.mp same)
    rw [Nat.mod_eq_of_lt (by omega : d < p),Nat.mod_eq_of_lt (by omega : e < p)] at h
    exact hne h
  · have hz : ((d+e : ℕ) : ZMod p) = 0 := by simpa only [Nat.cast_add] using opposite
    have hle := Nat.le_of_dvd (by omega : 0 < d+e) ((ZMod.natCast_eq_zero_iff ..).mp hz)
    omega

/-- No fully blocked two-by-two submatrix on positive digits at most ten for these primes. -/
theorem no_blocked_two {R : Type*} [DecidableEq R] {p : ℕ} [Fact p.Prime]
    (hp : 23 ≤ p) (a : R → ZMod p) (ha : ∀ i, IsUnit (a i))
    {I : Finset R} {J : Finset ℕ} (hI : I.card = 2) (hJ : J.card = 2)
    (hDigits : J ⊆ Finset.Icc 1 10) : ¬ FullyBlocked (fun i (d : ℕ) => a i * (d : ZMod p)) I J := by
  classical
  obtain ⟨i,j,hij,rfl⟩ := Finset.card_eq_two.mp hI
  obtain ⟨d,e,hde,rfl⟩ := Finset.card_eq_two.mp hJ
  intro blocked
  have hi : i ∈ ({i,j} : Finset R) := by simp
  have hd : d ∈ ({d,e} : Finset ℕ) := by simp
  have he : e ∈ ({d,e} : Finset ℕ) := by simp
  have otherRow (r : ({i,j} : Finset R).erase i) : r.val = j := by
    obtain ⟨hr,hrm⟩ := Finset.mem_erase.mp r.property
    simpa [hr] using hrm
  obtain ⟨r,t,hrt⟩ := blocked i hi d hd
  have ht : t.val = e := by
    obtain ⟨ht,htm⟩ := Finset.mem_erase.mp t.property
    simpa [ht] using htm
  obtain ⟨s,u,hsu⟩ := blocked i hi e he
  have hu : u.val = d := by
    obtain ⟨hu,hum⟩ := Finset.mem_erase.mp u.property
    simpa [hu] using hum
  apply cross_ne hp (hDigits hd) (hDigits he) hde (ha i)
    (b := a j) (by simpa only [otherRow r,ht] using hrt.symm)
    (by simpa only [otherRow s,hu] using hsu.symm)

/-- The bad square retained in the large-prime digit problem has order at least three. -/
theorem eight_core_three {p : ℕ} [Fact p.Prime] (hp : 23 ≤ p) (a : Fin 8 → ZMod p)
    (ha : ∀ i, IsUnit (a i)) (E : Finset ℕ) (hE : E.card = 8) (digits : E ⊆ Finset.Icc 1 10)
    (bad : ¬ ∃ f : Fin 8 → E, Function.Injective f ∧
      Function.Injective (fun i => a i * ((f i).val : ZMod p))) :
    ∃ I : Finset (Fin 8), ∃ J ⊆ E, 3 ≤ I.card ∧ I.card = J.card ∧
      FullyBlocked (fun i (d : ℕ) => a i * (d : ZMod p)) I J ∧
      ¬ Rainbow (fun i (d : ℕ) => a i * (d : ZMod p)) I J := by
  obtain ⟨I,J,hJ,hsize,hEq,hblock,hbad⟩ := eight_core a E hE bad
  have hne : I.card ≠ 2 := fun he => no_blocked_two hp a ha he (hEq.symm.trans he)
    (hJ.trans digits) hblock
  exact ⟨I,J,hJ,by omega,hEq,hblock,hbad⟩

end MatchingPeeling
