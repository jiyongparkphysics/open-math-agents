import Sparse6841Fast
import SparseClass
import SparseBridge
import Pivot
import Two
namespace SparseMatching
local instance : Fact (Nat.Prime 6841) := ⟨by norm_num⟩
private theorem hard_impossible {J : Finset ℕ} (hJ : J ∈ hard) (R : Finset (ZMod 6841))
    (nz : ∃ r ∈ R, r ≠ 0) (cap : R.card ≤ 8) : ¬ Blocked (J.image (fun d : ℕ => (d : ZMod 6841))) R := by
  simp only [hard,List.mem_cons,List.not_mem_nil,or_false] at hJ
  rcases hJ with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · have heq : (Finset.image (fun d : ℕ => (d : ZMod 6841)) {1,2,3,4,7,8,9,10}) = SparseChecking.digits975 := by decide +kernel
    rw [heq]
    exact SparseChecking.no_blocked_975 R nz cap
  · have heq : (Finset.image (fun d : ℕ => (d : ZMod 6841)) {1,2,3,5,7,8,9,10}) = SparseChecking.digits983 := by decide +kernel
    rw [heq]
    exact SparseChecking.no_blocked_983 R nz cap
  · have heq : (Finset.image (fun d : ℕ => (d : ZMod 6841)) {1,2,4,5,7,8,9,10}) = SparseChecking.digits987 := by decide +kernel
    rw [heq]
    exact SparseChecking.no_blocked_987 R nz cap
  · have heq : (Finset.image (fun d : ℕ => (d : ZMod 6841)) {1,3,4,5,7,8,9,10}) = SparseChecking.digits989 := by decide +kernel
    rw [heq]
    exact SparseChecking.no_blocked_989 R nz cap
  · have heq : (Finset.image (fun d : ℕ => (d : ZMod 6841)) {1,2,3,6,7,8,9,10}) = SparseChecking.digits999 := by decide +kernel
    rw [heq]
    exact SparseChecking.no_blocked_999 R nz cap
  · have heq : (Finset.image (fun d : ℕ => (d : ZMod 6841)) {1,2,4,6,7,8,9,10}) = SparseChecking.digits1003 := by decide +kernel
    rw [heq]
    exact SparseChecking.no_blocked_1003 R nz cap
  · have heq : (Finset.image (fun d : ℕ => (d : ZMod 6841)) {1,3,4,6,7,8,9,10}) = SparseChecking.digits1005 := by decide +kernel
    rw [heq]
    exact SparseChecking.no_blocked_1005 R nz cap
  · have heq : (Finset.image (fun d : ℕ => (d : ZMod 6841)) {1,2,5,6,7,8,9,10}) = SparseChecking.digits1011 := by decide +kernel
    rw [heq]
    exact SparseChecking.no_blocked_1011 R nz cap
  · have heq : (Finset.image (fun d : ℕ => (d : ZMod 6841)) {1,3,5,6,7,8,9,10}) = SparseChecking.digits1013 := by decide +kernel
    rw [heq]
    exact SparseChecking.no_blocked_1013 R nz cap
  · have heq : (Finset.image (fun d : ℕ => (d : ZMod 6841)) {1,4,5,6,7,8,9,10}) = SparseChecking.digits1017 := by decide +kernel
    rw [heq]
    exact SparseChecking.no_blocked_1017 R nz cap
theorem matching_6841 (A : Fin 8 → ZMod 6841) (units : ∀ i, IsUnit (A i))
    (E : Finset ℕ) (hE : E ⊆ Finset.Icc 1 10) (size : E.card = 8) :
    ∃ f : Fin 8 → E, Function.Injective f ∧ Function.Injective (fun i => A i * ((f i).val : ZMod 6841)) := by
  by_contra bad
  obtain ⟨I,J,hJE,h3,hs,hblock,_⟩ := MatchingPeeling.eight_core_three (by decide) A units E size hE bad
  have hI : I.Nonempty := Finset.card_pos.mp (by omega)
  have hbound : J.card ≤ 8 := (Finset.card_le_card hJE).trans_eq size
  have pivots : MatchingArithmetic.AllPivots 6841 J := by
    intro d hd
    obtain ⟨l,hlo,hhi,f,eq⟩ := MatchingPeeling.fullyBlocked_digit_modEq A hI (fun i _ => units i) hblock hd
    exact ⟨l,hlo,hhi.trans_eq hs,f,eq⟩
  have hhard := classify_6841 (hJE.trans hE) (hs ▸ h3) hbound pivots
  have support := support_of_blocked A _ (cast_digits_injective (by decide : 10 < 6841) (hJE.trans hE)) hblock
  obtain ⟨i,hi⟩ := hI
  exact hard_impossible hhard (I.image A) ⟨A i,Finset.mem_image_of_mem A hi,(units i).ne_zero⟩
    (Finset.card_image_le.trans (hs.symm ▸ hbound)) support
end SparseMatching
