import ArithmeticSound

namespace SparseMatching

open MatchingArithmetic

set_option maxHeartbeats 0

set_option maxRecDepth 100000

def ambient0 : List ℕ := [1, 2, 3, 4, 5, 6, 7, 8]

theorem safe0 : ¬ 6841 ∣ column ambient0 ambient0.length 1 := by decide +kernel

def ambient1 : List ℕ := [1, 2, 3, 4, 5, 6, 7, 9]

theorem safe1 : ¬ 6841 ∣ column ambient1 ambient1.length 4 := by decide +kernel

def ambient2 : List ℕ := [1, 2, 3, 4, 5, 6, 7, 10]

theorem safe2 : ¬ 6841 ∣ column ambient2 ambient2.length 3 := by decide +kernel

def ambient3 : List ℕ := [1, 2, 3, 4, 5, 6, 8, 9]

theorem safe3 : ¬ 6841 ∣ column ambient3 ambient3.length 8 := by decide +kernel

def ambient4 : List ℕ := [1, 2, 3, 4, 5, 6, 8, 10]

theorem safe4 : ¬ 6841 ∣ column ambient4 ambient4.length 10 := by decide +kernel

def ambient5 : List ℕ := [1, 2, 3, 4, 5, 6, 9, 10]

theorem safe5 : ¬ 6841 ∣ column ambient5 ambient5.length 9 := by decide +kernel

def ambient6 : List ℕ := [1, 2, 3, 4, 5, 7, 8, 9]

theorem safe6 : ¬ 6841 ∣ column ambient6 ambient6.length 1 := by decide +kernel

def ambient7 : List ℕ := [1, 2, 3, 4, 5, 7, 8, 10]

theorem safe7 : ¬ 6841 ∣ column ambient7 ambient7.length 8 := by decide +kernel

def ambient8 : List ℕ := [1, 2, 3, 4, 5, 7, 9, 10]

theorem safe8 : ¬ 6841 ∣ column ambient8 ambient8.length 1 := by decide +kernel

def ambient9 : List ℕ := [1, 2, 3, 4, 5, 8, 9, 10]

theorem safe9 : ¬ 6841 ∣ column ambient9 ambient9.length 8 := by decide +kernel

def ambient10 : List ℕ := [1, 2, 3, 4, 6, 7, 8, 9]

theorem safe10 : ¬ 6841 ∣ column ambient10 ambient10.length 7 := by decide +kernel

def ambient11 : List ℕ := [1, 2, 3, 4, 6, 7, 8, 10]

theorem safe11 : ¬ 6841 ∣ column ambient11 ambient11.length 6 := by decide +kernel

def ambient12 : List ℕ := [1, 2, 3, 4, 6, 7, 9, 10]

theorem safe12 : ¬ 6841 ∣ column ambient12 ambient12.length 4 := by decide +kernel

def ambient13 : List ℕ := [1, 2, 3, 4, 6, 8, 9, 10]

theorem safe13 : ¬ 6841 ∣ column ambient13 ambient13.length 8 := by decide +kernel

def ambient14 : List ℕ := [1, 2, 3, 5, 6, 7, 8, 9]

theorem safe14 : ¬ 6841 ∣ column ambient14 ambient14.length 1 := by decide +kernel

def ambient15 : List ℕ := [1, 2, 3, 5, 6, 7, 8, 10]

theorem safe15 : ¬ 6841 ∣ column ambient15 ambient15.length 6 := by decide +kernel

def ambient16 : List ℕ := [1, 2, 3, 5, 6, 7, 9, 10]

theorem safe16 : ¬ 6841 ∣ column ambient16 ambient16.length 6 := by decide +kernel

def ambient17 : List ℕ := [1, 2, 3, 5, 6, 8, 9, 10]

theorem safe17 : ¬ 6841 ∣ column ambient17 ambient17.length 5 := by decide +kernel

def ambient18 : List ℕ := [1, 2, 4, 5, 6, 7, 8, 9]

theorem safe18 : ¬ 6841 ∣ column ambient18 ambient18.length 1 := by decide +kernel

def ambient19 : List ℕ := [1, 2, 4, 5, 6, 7, 8, 10]

theorem safe19 : ¬ 6841 ∣ column ambient19 ambient19.length 10 := by decide +kernel

def ambient20 : List ℕ := [1, 2, 4, 5, 6, 7, 9, 10]

theorem safe20 : ¬ 6841 ∣ column ambient20 ambient20.length 4 := by decide +kernel

def ambient21 : List ℕ := [1, 2, 4, 5, 6, 8, 9, 10]

theorem safe21 : ¬ 6841 ∣ column ambient21 ambient21.length 5 := by decide +kernel

def ambient22 : List ℕ := [1, 3, 4, 5, 6, 7, 8, 9]

theorem safe22 : ¬ 6841 ∣ column ambient22 ambient22.length 1 := by decide +kernel

def ambient23 : List ℕ := [1, 3, 4, 5, 6, 7, 8, 10]

theorem safe23 : ¬ 6841 ∣ column ambient23 ambient23.length 6 := by decide +kernel

def ambient24 : List ℕ := [1, 3, 4, 5, 6, 7, 9, 10]

theorem safe24 : ¬ 6841 ∣ column ambient24 ambient24.length 4 := by decide +kernel

def ambient25 : List ℕ := [1, 3, 4, 5, 6, 8, 9, 10]

theorem safe25 : ¬ 6841 ∣ column ambient25 ambient25.length 5 := by decide +kernel

def ambient26 : List ℕ := [2, 3, 4, 5, 6, 7, 8, 9]

theorem safe26 : ¬ 6841 ∣ column ambient26 ambient26.length 2 := by decide +kernel

def ambient27 : List ℕ := [2, 3, 4, 5, 6, 7, 8, 10]

theorem safe27 : ¬ 6841 ∣ column ambient27 ambient27.length 2 := by decide +kernel

def ambient28 : List ℕ := [2, 3, 4, 5, 6, 7, 9, 10]

theorem safe28 : ¬ 6841 ∣ column ambient28 ambient28.length 10 := by decide +kernel

def ambient29 : List ℕ := [2, 3, 4, 5, 6, 8, 9, 10]

theorem safe29 : ¬ 6841 ∣ column ambient29 ambient29.length 3 := by decide +kernel

def ambient30 : List ℕ := [2, 3, 4, 5, 7, 8, 9, 10]

theorem safe30 : ¬ 6841 ∣ column ambient30 ambient30.length 10 := by decide +kernel

def ambient31 : List ℕ := [2, 3, 4, 6, 7, 8, 9, 10]

theorem safe31 : ¬ 6841 ∣ column ambient31 ambient31.length 10 := by decide +kernel

def ambient32 : List ℕ := [2, 3, 5, 6, 7, 8, 9, 10]

theorem safe32 : ¬ 6841 ∣ column ambient32 ambient32.length 3 := by decide +kernel

def ambient33 : List ℕ := [2, 4, 5, 6, 7, 8, 9, 10]

theorem safe33 : ¬ 6841 ∣ column ambient33 ambient33.length 10 := by decide +kernel

def ambient34 : List ℕ := [3, 4, 5, 6, 7, 8, 9, 10]

theorem safe34 : ¬ 6841 ∣ column ambient34 ambient34.length 9 := by decide +kernel

def ambient35 : List ℕ := [1, 2, 3, 7, 8, 9, 10]

theorem safe35 : ¬ 6841 ∣ column ambient35 ambient35.length 1 := by decide +kernel

def ambient36 : List ℕ := [1, 2, 4, 7, 8, 9, 10]

theorem safe36 : ¬ 6841 ∣ column ambient36 ambient36.length 1 := by decide +kernel

def ambient37 : List ℕ := [1, 2, 5, 7, 8, 9, 10]

theorem safe37 : ¬ 6841 ∣ column ambient37 ambient37.length 1 := by decide +kernel

def ambient38 : List ℕ := [1, 2, 6, 7, 8, 9, 10]

theorem safe38 : ¬ 6841 ∣ column ambient38 ambient38.length 1 := by decide +kernel

def ambient39 : List ℕ := [1, 3, 4, 7, 8, 9, 10]

theorem safe39 : ¬ 6841 ∣ column ambient39 ambient39.length 1 := by decide +kernel

def ambient40 : List ℕ := [1, 3, 5, 7, 8, 9, 10]

theorem safe40 : ¬ 6841 ∣ column ambient40 ambient40.length 1 := by decide +kernel

def ambient41 : List ℕ := [1, 3, 6, 7, 8, 9, 10]

theorem safe41 : ¬ 6841 ∣ column ambient41 ambient41.length 1 := by decide +kernel

def ambient42 : List ℕ := [1, 4, 5, 7, 8, 9, 10]

theorem safe42 : ¬ 6841 ∣ column ambient42 ambient42.length 1 := by decide +kernel

def ambient43 : List ℕ := [1, 4, 6, 7, 8, 9, 10]

theorem safe43 : ¬ 6841 ∣ column ambient43 ambient43.length 1 := by decide +kernel

def ambient44 : List ℕ := [1, 5, 6, 7, 8, 9, 10]

theorem safe44 : ¬ 6841 ∣ column ambient44 ambient44.length 1 := by decide +kernel

def ambientBoxes : List (List ℕ × ℕ) := [(ambient0,1), (ambient1,4), (ambient2,3), (ambient3,8), (ambient4,10), (ambient5,9), (ambient6,1), (ambient7,8), (ambient8,1), (ambient9,8), (ambient10,7), (ambient11,6), (ambient12,4), (ambient13,8), (ambient14,1), (ambient15,6), (ambient16,6), (ambient17,5), (ambient18,1), (ambient19,10), (ambient20,4), (ambient21,5), (ambient22,1), (ambient23,6), (ambient24,4), (ambient25,5), (ambient26,2), (ambient27,2), (ambient28,10), (ambient29,3), (ambient30,10), (ambient31,10), (ambient32,3), (ambient33,10), (ambient34,9), (ambient35,1), (ambient36,1), (ambient37,1), (ambient38,1), (ambient39,1), (ambient40,1), (ambient41,1), (ambient42,1), (ambient43,1), (ambient44,1)]

theorem allSafe : ∀ b ∈ ambientBoxes, ¬ 6841 ∣ column b.1 b.1.length b.2 := by
  unfold ambientBoxes
  refine List.forall_mem_cons.mpr ⟨safe0,?_⟩
  refine List.forall_mem_cons.mpr ⟨safe1,?_⟩
  refine List.forall_mem_cons.mpr ⟨safe2,?_⟩
  refine List.forall_mem_cons.mpr ⟨safe3,?_⟩
  refine List.forall_mem_cons.mpr ⟨safe4,?_⟩
  refine List.forall_mem_cons.mpr ⟨safe5,?_⟩
  refine List.forall_mem_cons.mpr ⟨safe6,?_⟩
  refine List.forall_mem_cons.mpr ⟨safe7,?_⟩
  refine List.forall_mem_cons.mpr ⟨safe8,?_⟩
  refine List.forall_mem_cons.mpr ⟨safe9,?_⟩
  refine List.forall_mem_cons.mpr ⟨safe10,?_⟩
  refine List.forall_mem_cons.mpr ⟨safe11,?_⟩
  refine List.forall_mem_cons.mpr ⟨safe12,?_⟩
  refine List.forall_mem_cons.mpr ⟨safe13,?_⟩
  refine List.forall_mem_cons.mpr ⟨safe14,?_⟩
  refine List.forall_mem_cons.mpr ⟨safe15,?_⟩
  refine List.forall_mem_cons.mpr ⟨safe16,?_⟩
  refine List.forall_mem_cons.mpr ⟨safe17,?_⟩
  refine List.forall_mem_cons.mpr ⟨safe18,?_⟩
  refine List.forall_mem_cons.mpr ⟨safe19,?_⟩
  refine List.forall_mem_cons.mpr ⟨safe20,?_⟩
  refine List.forall_mem_cons.mpr ⟨safe21,?_⟩
  refine List.forall_mem_cons.mpr ⟨safe22,?_⟩
  refine List.forall_mem_cons.mpr ⟨safe23,?_⟩
  refine List.forall_mem_cons.mpr ⟨safe24,?_⟩
  refine List.forall_mem_cons.mpr ⟨safe25,?_⟩
  refine List.forall_mem_cons.mpr ⟨safe26,?_⟩
  refine List.forall_mem_cons.mpr ⟨safe27,?_⟩
  refine List.forall_mem_cons.mpr ⟨safe28,?_⟩
  refine List.forall_mem_cons.mpr ⟨safe29,?_⟩
  refine List.forall_mem_cons.mpr ⟨safe30,?_⟩
  refine List.forall_mem_cons.mpr ⟨safe31,?_⟩
  refine List.forall_mem_cons.mpr ⟨safe32,?_⟩
  refine List.forall_mem_cons.mpr ⟨safe33,?_⟩
  refine List.forall_mem_cons.mpr ⟨safe34,?_⟩
  refine List.forall_mem_cons.mpr ⟨safe35,?_⟩
  refine List.forall_mem_cons.mpr ⟨safe36,?_⟩
  refine List.forall_mem_cons.mpr ⟨safe37,?_⟩
  refine List.forall_mem_cons.mpr ⟨safe38,?_⟩
  refine List.forall_mem_cons.mpr ⟨safe39,?_⟩
  refine List.forall_mem_cons.mpr ⟨safe40,?_⟩
  refine List.forall_mem_cons.mpr ⟨safe41,?_⟩
  refine List.forall_mem_cons.mpr ⟨safe42,?_⟩
  refine List.forall_mem_cons.mpr ⟨safe43,?_⟩
  refine List.forall_mem_cons.mpr ⟨safe44,?_⟩
  simp

def hard : List (Finset ℕ) := [{1,2,3,4,7,8,9,10}, {1,2,3,5,7,8,9,10}, {1,2,4,5,7,8,9,10}, {1,3,4,5,7,8,9,10}, {1,2,3,6,7,8,9,10}, {1,2,4,6,7,8,9,10}, {1,3,4,6,7,8,9,10}, {1,2,5,6,7,8,9,10}, {1,3,5,6,7,8,9,10}, {1,4,5,6,7,8,9,10}]

theorem cover : ∀ J ∈ (Finset.Icc 1 10).powerset, 3 ≤ J.card → J.card ≤ 8 → J ∈ hard ∨ ∃ b ∈ ambientBoxes, J ⊆ b.1.toFinset ∧ b.2 ∈ J := by decide +kernel

theorem classify_6841 {J : Finset ℕ} (digits : J ⊆ Finset.Icc 1 10)
    (lo : 3 ≤ J.card) (hi : J.card ≤ 8) (pivots : AllPivots 6841 J) : J ∈ hard := by
  obtain good | ⟨b,hb,hsubset,hmem⟩ := cover J (Finset.mem_powerset.mpr digits) lo hi
  · exact good
  · exact (allSafe b hb (dvd_column hmem hsubset pivots)).elim

end SparseMatching
