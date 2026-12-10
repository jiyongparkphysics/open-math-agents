import RationalRecords
import RatRules
import SparseBridge
import Pivot
import Two

namespace RationalSparse
open MatchingArithmetic SparseMatching

/-- Glue an arithmetic prime sieve and simultaneous rational no-blockage certificates. -/
theorem matching_of_cover (rules : List Rule) (certs : List (List ℕ × ℕ))
    (hrs : ∀ r ∈ rules, RuleOK r) (hcert : ∀ b ∈ certs, Refutes b)
    (hcov : ∀ J ∈ (Finset.Icc 1 10).powerset, 3 ≤ J.card → J.card ≤ 8 →
      limit J rules = 1 ∨ ∃ b ∈ certs, J = b.1.toFinset ∧ limit J rules = b.2)
    {p : ℕ} (hp : p.Prime) (big : 3000 < p) (A : Fin 8 → ZMod p) (units : ∀ i, IsUnit (A i))
    (E : Finset ℕ) (hE : E ⊆ Finset.Icc 1 10) (size : E.card = 8) :
    ∃ f : Fin 8 → E, Function.Injective f ∧ Function.Injective (fun i => A i * ((f i).val : ZMod p)) := by
  let : Fact p.Prime := ⟨hp⟩
  have hlarge : 10 < p := by omega
  by_contra bad
  obtain ⟨I,J,hJE,h3,hs,hblock,_⟩ := MatchingPeeling.eight_core_three (by omega) A units E size hE bad
  have hI : I.Nonempty := Finset.card_pos.mp (by omega)
  have hbound : J.card ≤ 8 := (Finset.card_le_card hJE).trans_eq size
  have pivots : AllPivots p J := by
    intro d hd
    obtain ⟨l,hlo,hhi,f,eq⟩ := MatchingPeeling.fullyBlocked_digit_modEq A hI (fun i _ => units i) hblock hd
    exact ⟨l,hlo,hhi.trans_eq hs,f,eq⟩
  have dvd := dvd_limit rules hrs hp big pivots
  obtain h|⟨b,hb,hJ,hl⟩ := hcov J (Finset.mem_powerset.mpr (hJE.trans hE)) (hs ▸ h3) hbound
  · exact hp.not_dvd_one (h ▸ dvd)
  obtain ⟨i,hi⟩ := hI
  have supp := support_of_blocked A _ (cast_digits_injective hlarge (hJE.trans hE)) hblock
  obtain ⟨S,hone,hsc,hblk⟩ := normalize (Finset.mem_image_of_mem A hi) (units i).ne_zero supp
  have mem (d : ℕ) : d ∈ b.1 ↔ d ∈ J := by rw [hJ,List.mem_toFinset]
  have nonzero (d : ℕ) (hd : d ∈ b.1) : (d : ZMod p) ≠ 0 := by
    obtain ⟨lo,up⟩ := Finset.mem_Icc.mp (hE (hJE ((mem d).mp hd)))
    intro eq
    have hdvd := (ZMod.natCast_eq_zero_iff d p).mp eq
    have := Nat.le_of_dvd (by omega : 0 < d) hdvd
    omega
  apply hcert b hb p S (hl ▸ dvd) nonzero _ _ hone
  · intro x hx d hd
    obtain ⟨y,hy,f,hf,hne,eq⟩ := hblk x hx _ (Finset.mem_image_of_mem _ ((mem d).mp hd))
    obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hf
    have hz' := (mem z).mpr hz
    have heq := (eq_div_iff (nonzero z hz')).mpr eq
    exact ⟨z,hz',fun e => hne (by rw [e]),heq ▸ hy⟩
  · calc S.card ≤ (I.image A).card := hsc
         _ ≤ I.card := Finset.card_image_le
         _ = J.card := hs
         _ ≤ b.1.length := hJ ▸ List.toFinset_card_le _

end RationalSparse
