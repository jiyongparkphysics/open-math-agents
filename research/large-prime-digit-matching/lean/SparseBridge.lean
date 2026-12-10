import Sparse
import Peeling

namespace SparseMatching

/-- Passing to the support discards repeated row multipliers; column injectivity keeps the
distinct digit forced by every complementary-submatrix collision. -/
theorem support_of_blocked {A C F : Type*} [DecidableEq A] [DecidableEq C]
    [Field F] [DecidableEq F] (a : A → F) (digit : C → F) {I : Finset A} {J : Finset C}
    (inject : Set.InjOn digit (J : Set C))
    (hb : MatchingPeeling.FullyBlocked (fun r d => a r * digit d) I J) :
    Blocked (J.image digit) (I.image a) := by
  intro r hr d hd
  obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hr
  obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp hd
  obtain ⟨j,f,h⟩ := hb i hi e he
  have hj := Finset.mem_of_mem_erase j.property
  have hf := Finset.mem_of_mem_erase f.property
  exact ⟨a j.val,Finset.mem_image_of_mem _ hj,digit f.val,Finset.mem_image_of_mem _ hf,
    fun eq => Finset.ne_of_mem_erase f.property (inject hf he eq),h⟩

theorem cast_digits_injective {p : ℕ} (hp : 10 < p) {J : Finset ℕ}
    (hJ : J ⊆ Finset.Icc 1 10) : Set.InjOn (fun d : ℕ => (d : ZMod p)) (J : Set ℕ) := by
  intro a ha b hb equal
  have ha' := (Finset.mem_Icc.mp (hJ ha)).2
  have hb' := (Finset.mem_Icc.mp (hJ hb)).2
  simpa only [Nat.mod_eq_of_lt (ha'.trans_lt hp),Nat.mod_eq_of_lt (hb'.trans_lt hp)]
    using (ZMod.natCast_eq_natCast_iff' _ _ _).mp equal

end SparseMatching
