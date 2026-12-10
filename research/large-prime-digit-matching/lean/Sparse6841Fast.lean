import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Finset.Disjoint
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.NormNum.Prime

namespace SparseChecking

variable {K C : Type*} [DecidableEq K] [DecidableEq C]

/-- A blocked cell requires at least one neighboring row. -/
def Hits (N : K → C → Finset K) (D : Finset C) (R : Finset K) : Prop :=
  ∀ r ∈ R, ∀ d ∈ D, ∃ x ∈ N r d, x ∈ R

omit [DecidableEq C] in
private theorem hit_count (R T : Finset K) (slots : List (Finset K))
    (inc : T ⊆ R) (dis : (T::slots).Pairwise Disjoint)
    (hits : ∀ s ∈ slots, ∃ x ∈ s, x ∈ R) : T.card + slots.length ≤ R.card := by
  induction slots generalizing T with
  | nil => simpa using Finset.card_le_card inc
  | cons s ss ih =>
    obtain ⟨x,hx,hR⟩ := hits s (by simp)
    obtain ⟨hT,hrest⟩ := List.pairwise_cons.mp dis
    obtain ⟨hS,hss⟩ := List.pairwise_cons.mp hrest
    have hxT : x ∉ T := fun ht => Finset.disjoint_left.mp (hT s (by simp)) ht hx
    have update : ((insert x T)::ss).Pairwise Disjoint := by
      refine List.pairwise_cons.mpr ⟨?_,hss⟩
      intro t ht
      apply Finset.disjoint_left.mpr
      intro y hy hyt
      obtain rfl|hy := Finset.mem_insert.mp hy
      · exact Finset.disjoint_left.mp (hS t ht) hx hyt
      · exact Finset.disjoint_left.mp (hT t (List.mem_cons_of_mem _ ht)) hy hyt
    have bound := ih (insert x T) (Finset.insert_subset hR inc) update
      (fun t ht => hits t (List.mem_cons_of_mem _ ht))
    rw [Finset.card_insert_of_notMem hxT] at bound
    simp only [List.length_cons]
    omega

omit [DecidableEq C] in
theorem cut {N : K → C → Finset K} {D : Finset C} {k : ℕ} {R : Finset K}
    (blocked : Hits N D R) (hcap : R.card ≤ k) (T : Finset K) (cells : List (K × C))
    (valid : ∀ w ∈ cells, w.1 ∈ T ∧ w.2 ∈ D)
    (dis : (T :: cells.map (fun w => N w.1 w.2)).Pairwise Disjoint)
    (enough : k < T.card + cells.length) (inc : T ⊆ R) : False := by
  have hits (s) (hs : s ∈ cells.map (fun w => N w.1 w.2)) : ∃ x ∈ s, x ∈ R := by
    obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hs
    have h := valid w hw
    exact blocked w.1 (inc h.1) w.2 h.2
  have bound := hit_count R T _ inc dis hits
  simp only [List.length_map] at bound
  omega

omit [DecidableEq C] in
theorem fork {N : K → C → Finset K} {D : Finset C} {R : Finset K} (blocked : Hits N D R)
    (T : Finset K) (r : K) (d : C) (children : List K) (row : r ∈ T) (digit : d ∈ D)
    (cover : N r d ⊆ children.toFinset)
    (descend : ∀ x ∈ children, insert x T ⊆ R → False) (inc : T ⊆ R) : False := by
  obtain ⟨x,hx,hR⟩ := blocked r (inc row) d digit
  exact descend x (List.mem_toFinset.mp (cover hx)) (Finset.insert_subset hR inc)

section Field
variable {F : Type*} [Field F] [DecidableEq F]

def neighbors (D : Finset F) (r d : F) : Finset F := (D.erase d).image (fun f => r*d/f)

def Blocked (D R : Finset F) : Prop :=
  ∀ r ∈ R, ∀ d ∈ D, ∃ x ∈ R, ∃ f ∈ D, f ≠ d ∧ x*f = r*d

theorem hits_of_blocked {D R : Finset F} (nz : 0 ∉ D) (hb : Blocked D R) :
    Hits (neighbors D) D R := by
  intro r hr d hd
  obtain ⟨x,hx,f,hf,hne,heq⟩ := hb r hr d hd
  have hf0 : f ≠ 0 := fun h => nz (h ▸ hf)
  exact ⟨x,Finset.mem_image.mpr ⟨f,Finset.mem_erase.mpr ⟨hne,hf⟩,
    (eq_div_iff hf0).mpr heq |>.symm⟩,hx⟩

theorem normalize {D R : Finset F} {r₀ : F} (hr : r₀ ∈ R) (h0 : r₀ ≠ 0) (hb : Blocked D R) :
    ∃ S : Finset F, 1 ∈ S ∧ S.card ≤ R.card ∧ Blocked D S := by
  let S := R.image (fun r => r/r₀)
  refine ⟨S,Finset.mem_image.mpr ⟨r₀,hr,div_self h0⟩,Finset.card_image_le,?_⟩
  intro v hv d hd
  obtain ⟨r,hrow,rfl⟩ := Finset.mem_image.mp hv
  obtain ⟨x,hx,f,hf,hne,heq⟩ := hb r hrow d hd
  refine ⟨x/r₀,Finset.mem_image.mpr ⟨x,hx,rfl⟩,f,hf,hne,?_⟩
  simpa only [div_mul_eq_mul_div] using congrArg (· / r₀) heq

end Field
end SparseChecking



namespace SparseChecking

variable {K C : Type*} [DecidableEq K] [DecidableEq C]

theorem cut_bool {N : K → C → Finset K} {D : Finset C} {k : ℕ} {R : Finset K}
    (blocked : Hits N D R) (hcap : R.card ≤ k) (T : Finset K) (cells : List (K × C))
    (valid : cells.all (fun w => decide (w.1 ∈ T ∧ w.2 ∈ D)) = true)
    (dis : (T :: cells.map (fun w => N w.1 w.2)).Pairwise Disjoint)
    (enough : k < T.card + cells.length) (inc : T ⊆ R) : False :=
  cut blocked hcap T cells (fun w hw => of_decide_eq_true (List.all_eq_true.mp valid w hw)) dis enough inc

end SparseChecking


namespace SparseChecking
local instance : Fact (Nat.Prime 6841) := ⟨by norm_num⟩
def digits975 : Finset (ZMod 6841) := {1, 2, 3, 4, 7, 8, 9, 10}
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem reject975 (R : Finset (ZMod 6841)) (hb : Hits (neighbors digits975) digits975 R) (cap : R.card ≤ 8) (one : 1 ∈ R) : False := by
  have node0 : (insert 49 (insert 7 ({1} : Finset (ZMod 6841)))) ⊆ R → False :=
    cut_bool hb cap (insert 49 (insert 7 ({1} : Finset (ZMod 6841)))) [(49,7), (1,10), (49,10), (49,9), (1,9), (1,1)] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have node1 : (insert 689 (insert 7 ({1} : Finset (ZMod 6841)))) ⊆ R → False :=
    cut_bool hb cap (insert 689 (insert 7 ({1} : Finset (ZMod 6841)))) [(689,7), (1,10), (689,9), (1,9), (1,1), (689,1)] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have node2 : (insert 3445 (insert 7 ({1} : Finset (ZMod 6841)))) ⊆ R → False :=
    cut_bool hb cap (insert 3445 (insert 7 ({1} : Finset (ZMod 6841)))) [(3445,7), (1,10), (3445,10), (3445,9), (1,9), (1,1)] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have node3 : (insert 3806 (insert 7 ({1} : Finset (ZMod 6841)))) ⊆ R → False :=
    cut_bool hb cap (insert 3806 (insert 7 ({1} : Finset (ZMod 6841)))) [(3806,7), (1,10), (3806,10), (7,9), (1,3), (3806,3)] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have node4 : (insert 4577 (insert 7 ({1} : Finset (ZMod 6841)))) ⊆ R → False :=
    cut_bool hb cap (insert 4577 (insert 7 ({1} : Finset (ZMod 6841)))) [(4577,7), (1,10), (4577,10), (4577,9), (1,9), (1,1)] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have node5 : (insert 5143 (insert 7 ({1} : Finset (ZMod 6841)))) ⊆ R → False :=
    cut_bool hb cap (insert 5143 (insert 7 ({1} : Finset (ZMod 6841)))) [(5143,7), (1,10), (5143,10), (5143,9), (1,9), (1,1)] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have node6 : (insert 5992 (insert 7 ({1} : Finset (ZMod 6841)))) ⊆ R → False :=
    cut_bool hb cap (insert 5992 (insert 7 ({1} : Finset (ZMod 6841)))) [(5992,7), (1,10), (5992,10), (5992,9), (1,9), (1,1)] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have node7 : (insert 7 ({1} : Finset (ZMod 6841))) ⊆ R → False :=
    fork hb (insert 7 ({1} : Finset (ZMod 6841))) 7 7 [49, 689, 3445, 3806, 4577, 5143, 5992] (by decide) (by decide) (by decide +kernel) (List.forall_mem_cons.mpr ⟨node0, List.forall_mem_cons.mpr ⟨node1, List.forall_mem_cons.mpr ⟨node2, List.forall_mem_cons.mpr ⟨node3, List.forall_mem_cons.mpr ⟨node4, List.forall_mem_cons.mpr ⟨node5, List.forall_mem_cons.mpr ⟨node6, by simp⟩⟩⟩⟩⟩⟩⟩)
  have node8 : (insert 749 (insert 856 ({1} : Finset (ZMod 6841)))) ⊆ R → False :=
    cut_bool hb cap (insert 749 (insert 856 ({1} : Finset (ZMod 6841)))) [(749,7), (1,10), (749,10), (1,8), (1,9), (749,9)] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have node9 : (insert 1498 (insert 856 ({1} : Finset (ZMod 6841)))) ⊆ R → False :=
    cut_bool hb cap (insert 1498 (insert 856 ({1} : Finset (ZMod 6841)))) [(1498,7), (1,10), (1498,10), (1,8), (1,9), (1498,9)] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have node10 : (insert 2186 (insert 856 ({1} : Finset (ZMod 6841)))) ⊆ R → False :=
    cut_bool hb cap (insert 2186 (insert 856 ({1} : Finset (ZMod 6841)))) [(2186,7), (1,10), (2186,10), (1,8), (1,9), (856,3)] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have node11 : (insert 2996 (insert 856 ({1} : Finset (ZMod 6841)))) ⊆ R → False :=
    cut_bool hb cap (insert 2996 (insert 856 ({1} : Finset (ZMod 6841)))) [(2996,7), (1,10), (2996,10), (1,8), (1,9), (2996,9)] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have node12 : (insert 5992 (insert 856 ({1} : Finset (ZMod 6841)))) ⊆ R → False :=
    cut_bool hb cap (insert 5992 (insert 856 ({1} : Finset (ZMod 6841)))) [(5992,7), (1,10), (5992,10), (1,8), (1,9), (5992,9)] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have node13 : (insert 6072 (insert 856 ({1} : Finset (ZMod 6841)))) ⊆ R → False :=
    cut_bool hb cap (insert 6072 (insert 856 ({1} : Finset (ZMod 6841)))) [(6072,7), (1,10), (1,8), (1,9), (6072,9), (856,3)] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have node14 : (insert 6558 (insert 856 ({1} : Finset (ZMod 6841)))) ⊆ R → False :=
    cut_bool hb cap (insert 6558 (insert 856 ({1} : Finset (ZMod 6841)))) [(6558,7), (1,10), (6558,10), (1,8), (1,9), (6558,9)] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have node15 : (insert 856 ({1} : Finset (ZMod 6841))) ⊆ R → False :=
    fork hb (insert 856 ({1} : Finset (ZMod 6841))) 856 7 [749, 1498, 2186, 2996, 5992, 6072, 6558] (by decide) (by decide) (by decide +kernel) (List.forall_mem_cons.mpr ⟨node8, List.forall_mem_cons.mpr ⟨node9, List.forall_mem_cons.mpr ⟨node10, List.forall_mem_cons.mpr ⟨node11, List.forall_mem_cons.mpr ⟨node12, List.forall_mem_cons.mpr ⟨node13, List.forall_mem_cons.mpr ⟨node14, by simp⟩⟩⟩⟩⟩⟩⟩)
  have node16 : (insert 1183 (insert 1521 ({1} : Finset (ZMod 6841)))) ⊆ R → False :=
    cut_bool hb cap (insert 1183 (insert 1521 ({1} : Finset (ZMod 6841)))) [(1183,7), (1,9), (1,10), (1183,10), (1,8), (1,1)] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have node17 : (insert 1903 (insert 1521 ({1} : Finset (ZMod 6841)))) ⊆ R → False :=
    cut_bool hb cap (insert 1903 (insert 1521 ({1} : Finset (ZMod 6841)))) [(1903,7), (1,9), (1,10), (1903,10), (1903,9), (1521,3)] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have node18 : (insert 2186 (insert 1521 ({1} : Finset (ZMod 6841)))) ⊆ R → False :=
    cut_bool hb cap (insert 2186 (insert 1521 ({1} : Finset (ZMod 6841)))) [(2186,7), (1,9), (1,10), (2186,10), (2186,9), (1521,3)] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have node19 : (insert 3117 (insert 1521 ({1} : Finset (ZMod 6841)))) ⊆ R → False :=
    cut_bool hb cap (insert 3117 (insert 1521 ({1} : Finset (ZMod 6841)))) [(3117,7), (1,9), (1,10), (3117,9), (1521,3), (3117,1)] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have node20 : (insert 3549 (insert 1521 ({1} : Finset (ZMod 6841)))) ⊆ R → False :=
    cut_bool hb cap (insert 3549 (insert 1521 ({1} : Finset (ZMod 6841)))) [(3549,7), (1,9), (1,10), (3549,10), (3549,9), (1,1)] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have node21 : (insert 3806 (insert 1521 ({1} : Finset (ZMod 6841)))) ⊆ R → False :=
    cut_bool hb cap (insert 3806 (insert 1521 ({1} : Finset (ZMod 6841)))) [(3806,7), (1,9), (1,10), (3806,10), (3806,9), (1521,3)] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have node22 : (insert 4372 (insert 1521 ({1} : Finset (ZMod 6841)))) ⊆ R → False :=
    cut_bool hb cap (insert 4372 (insert 1521 ({1} : Finset (ZMod 6841)))) [(4372,7), (1,9), (1,10), (4372,10), (4372,9), (1521,3)] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have node23 : (insert 1521 ({1} : Finset (ZMod 6841))) ⊆ R → False :=
    fork hb (insert 1521 ({1} : Finset (ZMod 6841))) 1521 7 [1183, 1903, 2186, 3117, 3549, 3806, 4372] (by decide) (by decide) (by decide +kernel) (List.forall_mem_cons.mpr ⟨node16, List.forall_mem_cons.mpr ⟨node17, List.forall_mem_cons.mpr ⟨node18, List.forall_mem_cons.mpr ⟨node19, List.forall_mem_cons.mpr ⟨node20, List.forall_mem_cons.mpr ⟨node21, List.forall_mem_cons.mpr ⟨node22, by simp⟩⟩⟩⟩⟩⟩⟩)
  have node24 : (insert 1498 (insert 1712 ({1} : Finset (ZMod 6841)))) ⊆ R → False :=
    cut_bool hb cap (insert 1498 (insert 1712 ({1} : Finset (ZMod 6841)))) [(1498,7), (1,10), (1498,10), (1,9), (1498,9), (1712,3)] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have node25 : (insert 2996 (insert 1712 ({1} : Finset (ZMod 6841)))) ⊆ R → False :=
    cut_bool hb cap (insert 2996 (insert 1712 ({1} : Finset (ZMod 6841)))) [(2996,7), (1,10), (2996,10), (1,9), (2996,9), (1712,3)] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have node26 : (insert 4372 (insert 1712 ({1} : Finset (ZMod 6841)))) ⊆ R → False :=
    cut_bool hb cap (insert 4372 (insert 1712 ({1} : Finset (ZMod 6841)))) [(4372,7), (1,10), (4372,10), (1,9), (1712,3), (4372,1)] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have node27 : (insert 5143 (insert 1712 ({1} : Finset (ZMod 6841)))) ⊆ R → False :=
    cut_bool hb cap (insert 5143 (insert 1712 ({1} : Finset (ZMod 6841)))) [(5143,7), (1,10), (5143,10), (1,9), (5143,9), (1712,3)] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have node28 : (insert 5303 (insert 1712 ({1} : Finset (ZMod 6841)))) ⊆ R → False :=
    cut_bool hb cap (insert 5303 (insert 1712 ({1} : Finset (ZMod 6841)))) [(5303,7), (1,10), (1,9), (5303,9), (1712,3), (5303,1)] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have node29 : (insert 5992 (insert 1712 ({1} : Finset (ZMod 6841)))) ⊆ R → False :=
    cut_bool hb cap (insert 5992 (insert 1712 ({1} : Finset (ZMod 6841)))) [(5992,7), (1,10), (5992,10), (1,9), (5992,9), (1712,3)] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have node30 : (insert 6275 (insert 1712 ({1} : Finset (ZMod 6841)))) ⊆ R → False :=
    cut_bool hb cap (insert 6275 (insert 1712 ({1} : Finset (ZMod 6841)))) [(6275,7), (1,10), (6275,10), (1,9), (6275,9), (1,8)] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have node31 : (insert 1712 ({1} : Finset (ZMod 6841))) ⊆ R → False :=
    fork hb (insert 1712 ({1} : Finset (ZMod 6841))) 1712 7 [1498, 2996, 4372, 5143, 5303, 5992, 6275] (by decide) (by decide) (by decide +kernel) (List.forall_mem_cons.mpr ⟨node24, List.forall_mem_cons.mpr ⟨node25, List.forall_mem_cons.mpr ⟨node26, List.forall_mem_cons.mpr ⟨node27, List.forall_mem_cons.mpr ⟨node28, List.forall_mem_cons.mpr ⟨node29, List.forall_mem_cons.mpr ⟨node30, by simp⟩⟩⟩⟩⟩⟩⟩)
  have node32 : (insert 2053 ({1} : Finset (ZMod 6841))) ⊆ R → False :=
    cut_bool hb cap (insert 2053 ({1} : Finset (ZMod 6841))) [(1,10), (2053,7), (1,9), (2053,3), (1,1), (1,8), (2053,2)] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have node33 : (insert 1903 (insert 3424 ({1} : Finset (ZMod 6841)))) ⊆ R → False :=
    cut_bool hb cap (insert 1903 (insert 3424 ({1} : Finset (ZMod 6841)))) [(1903,7), (1,10), (1903,10), (1,9), (3424,3), (1,1)] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have node34 : (insert 2996 (insert 3424 ({1} : Finset (ZMod 6841)))) ⊆ R → False :=
    cut_bool hb cap (insert 2996 (insert 3424 ({1} : Finset (ZMod 6841)))) [(2996,7), (1,10), (2996,10), (1,9), (2996,9), (3424,3)] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have node35 : (insert 3445 (insert 3424 ({1} : Finset (ZMod 6841)))) ⊆ R → False :=
    cut_bool hb cap (insert 3445 (insert 3424 ({1} : Finset (ZMod 6841)))) [(3445,7), (1,10), (3445,10), (1,9), (3445,9), (3424,3)] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have node36 : (insert 3765 (insert 3424 ({1} : Finset (ZMod 6841)))) ⊆ R → False :=
    cut_bool hb cap (insert 3765 (insert 3424 ({1} : Finset (ZMod 6841)))) [(3765,7), (1,10), (1,9), (3765,9), (3424,3), (1,1)] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have node37 : (insert 5143 (insert 3424 ({1} : Finset (ZMod 6841)))) ⊆ R → False :=
    cut_bool hb cap (insert 5143 (insert 3424 ({1} : Finset (ZMod 6841)))) [(5143,7), (1,10), (5143,10), (1,9), (5143,9), (3424,3)] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have node38 : (insert 5709 (insert 3424 ({1} : Finset (ZMod 6841)))) ⊆ R → False :=
    cut_bool hb cap (insert 5709 (insert 3424 ({1} : Finset (ZMod 6841)))) [(5709,7), (1,10), (5709,10), (1,9), (5709,9), (1,1)] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have node39 : (insert 5992 (insert 3424 ({1} : Finset (ZMod 6841)))) ⊆ R → False :=
    cut_bool hb cap (insert 5992 (insert 3424 ({1} : Finset (ZMod 6841)))) [(5992,7), (1,10), (5992,10), (1,9), (5992,9), (3424,3)] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have node40 : (insert 3424 ({1} : Finset (ZMod 6841))) ⊆ R → False :=
    fork hb (insert 3424 ({1} : Finset (ZMod 6841))) 3424 7 [1903, 2996, 3445, 3765, 5143, 5709, 5992] (by decide) (by decide) (by decide +kernel) (List.forall_mem_cons.mpr ⟨node33, List.forall_mem_cons.mpr ⟨node34, List.forall_mem_cons.mpr ⟨node35, List.forall_mem_cons.mpr ⟨node36, List.forall_mem_cons.mpr ⟨node37, List.forall_mem_cons.mpr ⟨node38, List.forall_mem_cons.mpr ⟨node39, by simp⟩⟩⟩⟩⟩⟩⟩)
  have node41 : (insert 2510 (insert 4563 ({1} : Finset (ZMod 6841)))) ⊆ R → False :=
    cut_bool hb cap (insert 2510 (insert 4563 ({1} : Finset (ZMod 6841)))) [(2510,7), (1,10), (1,9), (2510,9), (1,1), (1,8)] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have node42 : (insert 3549 (insert 4563 ({1} : Finset (ZMod 6841)))) ⊆ R → False :=
    cut_bool hb cap (insert 3549 (insert 4563 ({1} : Finset (ZMod 6841)))) [(3549,7), (1,10), (3549,10), (1,9), (3549,3), (1,1)] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have node43 : (insert 3806 (insert 4563 ({1} : Finset (ZMod 6841)))) ⊆ R → False :=
    cut_bool hb cap (insert 3806 (insert 4563 ({1} : Finset (ZMod 6841)))) [(3806,7), (1,10), (3806,10), (3806,9), (1,9), (1,1)] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have node44 : (insert 4577 (insert 4563 ({1} : Finset (ZMod 6841)))) ⊆ R → False :=
    cut_bool hb cap (insert 4577 (insert 4563 ({1} : Finset (ZMod 6841)))) [(4577,7), (1,10), (4577,10), (1,9), (4577,3), (1,1)] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have node45 : (insert 5709 (insert 4563 ({1} : Finset (ZMod 6841)))) ⊆ R → False :=
    cut_bool hb cap (insert 5709 (insert 4563 ({1} : Finset (ZMod 6841)))) [(5709,7), (1,10), (5709,10), (1,9), (5709,9), (1,1)] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have node46 : (insert 6275 (insert 4563 ({1} : Finset (ZMod 6841)))) ⊆ R → False :=
    cut_bool hb cap (insert 6275 (insert 4563 ({1} : Finset (ZMod 6841)))) [(6275,7), (1,10), (6275,10), (1,9), (6275,9), (1,1)] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have node47 : (insert 6558 (insert 4563 ({1} : Finset (ZMod 6841)))) ⊆ R → False :=
    cut_bool hb cap (insert 6558 (insert 4563 ({1} : Finset (ZMod 6841)))) [(6558,7), (1,10), (6558,10), (1,9), (6558,9), (1,1)] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have node48 : (insert 4563 ({1} : Finset (ZMod 6841))) ⊆ R → False :=
    fork hb (insert 4563 ({1} : Finset (ZMod 6841))) 4563 7 [2510, 3549, 3806, 4577, 5709, 6275, 6558] (by decide) (by decide) (by decide +kernel) (List.forall_mem_cons.mpr ⟨node41, List.forall_mem_cons.mpr ⟨node42, List.forall_mem_cons.mpr ⟨node43, List.forall_mem_cons.mpr ⟨node44, List.forall_mem_cons.mpr ⟨node45, List.forall_mem_cons.mpr ⟨node46, List.forall_mem_cons.mpr ⟨node47, by simp⟩⟩⟩⟩⟩⟩⟩)
  have node49 : ({1} : Finset (ZMod 6841)) ⊆ R → False :=
    fork hb ({1} : Finset (ZMod 6841)) 1 7 [7, 856, 1521, 1712, 2053, 3424, 4563] (by decide) (by decide) (by decide +kernel) (List.forall_mem_cons.mpr ⟨node7, List.forall_mem_cons.mpr ⟨node15, List.forall_mem_cons.mpr ⟨node23, List.forall_mem_cons.mpr ⟨node31, List.forall_mem_cons.mpr ⟨node32, List.forall_mem_cons.mpr ⟨node40, List.forall_mem_cons.mpr ⟨node48, by simp⟩⟩⟩⟩⟩⟩⟩)
  exact node49 (Finset.singleton_subset_iff.mpr one)
theorem no_blocked_975 (R : Finset (ZMod 6841)) (nz : ∃ r ∈ R, r ≠ 0)
    (cap : R.card ≤ 8) : ¬ Blocked digits975 R := by
  intro bad
  obtain ⟨r,hr,ne⟩ := nz
  obtain ⟨S,h1,hc,hs⟩ := normalize hr ne bad
  exact reject975 S (hits_of_blocked (by decide +kernel) hs) (hc.trans cap) h1
def digits983 : Finset (ZMod 6841) := {1, 2, 3, 5, 7, 8, 9, 10}
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem reject983 (R : Finset (ZMod 6841)) (hb : Hits (neighbors digits983) digits983 R) (cap : R.card ≤ 8) (one : 1 ∈ R) : False := by
  have node0 : (insert 7 ({1} : Finset (ZMod 6841))) ⊆ R → False :=
    cut_bool hb cap (insert 7 ({1} : Finset (ZMod 6841))) [(7,7), (1,8), (7,9), (1,3), (1,2), (1,5), (7,10)] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have node1 : (insert 856 ({1} : Finset (ZMod 6841))) ⊆ R → False :=
    cut_bool hb cap (insert 856 ({1} : Finset (ZMod 6841))) [(1,8), (856,7), (1,9), (856,3), (1,1), (1,10), (856,2)] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have node2 : (insert 1521 ({1} : Finset (ZMod 6841))) ⊆ R → False :=
    cut_bool hb cap (insert 1521 ({1} : Finset (ZMod 6841))) [(1521,7), (1,8), (1,9), (1521,3), (1,2), (1,5), (1521,10)] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have node3 : (insert 2053 ({1} : Finset (ZMod 6841))) ⊆ R → False :=
    cut_bool hb cap (insert 2053 ({1} : Finset (ZMod 6841))) [(2053,7), (1,8), (1,9), (2053,3), (1,10), (2053,2), (2053,5)] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have node4 : (insert 3424 ({1} : Finset (ZMod 6841))) ⊆ R → False :=
    cut_bool hb cap (insert 3424 ({1} : Finset (ZMod 6841))) [(3424,7), (1,8), (1,2), (1,3), (3424,9), (3424,1), (3424,10)] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have node5 : (insert 4106 ({1} : Finset (ZMod 6841))) ⊆ R → False :=
    cut_bool hb cap (insert 4106 ({1} : Finset (ZMod 6841))) [(4106,7), (1,8), (1,5), (1,3), (4106,9), (4106,1), (4106,10)] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have node6 : (insert 4563 ({1} : Finset (ZMod 6841))) ⊆ R → False :=
    cut_bool hb cap (insert 4563 ({1} : Finset (ZMod 6841))) [(4563,7), (1,8), (1,9), (1,1), (1,10), (4563,2), (4563,5)] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have node7 : ({1} : Finset (ZMod 6841)) ⊆ R → False :=
    fork hb ({1} : Finset (ZMod 6841)) 1 7 [7, 856, 1521, 2053, 3424, 4106, 4563] (by decide) (by decide) (by decide +kernel) (List.forall_mem_cons.mpr ⟨node0, List.forall_mem_cons.mpr ⟨node1, List.forall_mem_cons.mpr ⟨node2, List.forall_mem_cons.mpr ⟨node3, List.forall_mem_cons.mpr ⟨node4, List.forall_mem_cons.mpr ⟨node5, List.forall_mem_cons.mpr ⟨node6, by simp⟩⟩⟩⟩⟩⟩⟩)
  exact node7 (Finset.singleton_subset_iff.mpr one)
theorem no_blocked_983 (R : Finset (ZMod 6841)) (nz : ∃ r ∈ R, r ≠ 0)
    (cap : R.card ≤ 8) : ¬ Blocked digits983 R := by
  intro bad
  obtain ⟨r,hr,ne⟩ := nz
  obtain ⟨S,h1,hc,hs⟩ := normalize hr ne bad
  exact reject983 S (hits_of_blocked (by decide +kernel) hs) (hc.trans cap) h1
def digits987 : Finset (ZMod 6841) := {1, 2, 4, 5, 7, 8, 9, 10}
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem reject987 (R : Finset (ZMod 6841)) (hb : Hits (neighbors digits987) digits987 R) (cap : R.card ≤ 8) (one : 1 ∈ R) : False := by
  have node0 : (insert 49 (insert 7 ({1} : Finset (ZMod 6841)))) ⊆ R → False :=
    cut_bool hb cap (insert 49 (insert 7 ({1} : Finset (ZMod 6841)))) [(49,7), (1,9), (49,9), (1,1), (1,8), (7,5)] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have node1 : (insert 689 (insert 7 ({1} : Finset (ZMod 6841)))) ⊆ R → False :=
    cut_bool hb cap (insert 689 (insert 7 ({1} : Finset (ZMod 6841)))) [(689,7), (1,9), (689,9), (1,1), (689,1), (689,8)] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have node2 : (insert 1378 (insert 7 ({1} : Finset (ZMod 6841)))) ⊆ R → False :=
    cut_bool hb cap (insert 1378 (insert 7 ({1} : Finset (ZMod 6841)))) [(1378,7), (1,9), (1378,9), (1,1), (1378,1), (1378,8)] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have node3 : (insert 3445 (insert 7 ({1} : Finset (ZMod 6841)))) ⊆ R → False :=
    cut_bool hb cap (insert 3445 (insert 7 ({1} : Finset (ZMod 6841)))) [(3445,7), (1,9), (3445,9), (1,1), (1,8), (3445,8)] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have node4 : (insert 3806 (insert 7 ({1} : Finset (ZMod 6841)))) ⊆ R → False :=
    cut_bool hb cap (insert 3806 (insert 7 ({1} : Finset (ZMod 6841)))) [(3806,7), (1,9), (1,1), (3806,1), (3806,8), (1,8)] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have node5 : (insert 5143 (insert 7 ({1} : Finset (ZMod 6841)))) ⊆ R → False :=
    cut_bool hb cap (insert 5143 (insert 7 ({1} : Finset (ZMod 6841)))) [(5143,7), (1,9), (5143,9), (1,1), (5143,1), (1,8)] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have node6 : (insert 5992 (insert 7 ({1} : Finset (ZMod 6841)))) ⊆ R → False :=
    cut_bool hb cap (insert 5992 (insert 7 ({1} : Finset (ZMod 6841)))) [(5992,7), (1,9), (5992,9), (1,1), (5992,1), (5992,10)] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have node7 : (insert 7 ({1} : Finset (ZMod 6841))) ⊆ R → False :=
    fork hb (insert 7 ({1} : Finset (ZMod 6841))) 7 7 [49, 689, 1378, 3445, 3806, 5143, 5992] (by decide) (by decide) (by decide +kernel) (List.forall_mem_cons.mpr ⟨node0, List.forall_mem_cons.mpr ⟨node1, List.forall_mem_cons.mpr ⟨node2, List.forall_mem_cons.mpr ⟨node3, List.forall_mem_cons.mpr ⟨node4, List.forall_mem_cons.mpr ⟨node5, List.forall_mem_cons.mpr ⟨node6, by simp⟩⟩⟩⟩⟩⟩⟩)
  have node8 : (insert 749 (insert 856 ({1} : Finset (ZMod 6841)))) ⊆ R → False :=
    cut_bool hb cap (insert 749 (insert 856 ({1} : Finset (ZMod 6841)))) [(749,7), (1,9), (749,9), (1,8), (1,1), (856,10)] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have node9 : (insert 1498 (insert 856 ({1} : Finset (ZMod 6841)))) ⊆ R → False :=
    cut_bool hb cap (insert 1498 (insert 856 ({1} : Finset (ZMod 6841)))) [(1498,7), (1,9), (1498,9), (1,8), (1,1), (1498,1)] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have node10 : (insert 2186 (insert 856 ({1} : Finset (ZMod 6841)))) ⊆ R → False :=
    cut_bool hb cap (insert 2186 (insert 856 ({1} : Finset (ZMod 6841)))) [(2186,7), (1,9), (1,8), (2186,8), (2186,1), (1,1)] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have node11 : (insert 2996 (insert 856 ({1} : Finset (ZMod 6841)))) ⊆ R → False :=
    cut_bool hb cap (insert 2996 (insert 856 ({1} : Finset (ZMod 6841)))) [(2996,7), (1,9), (2996,9), (1,8), (2996,8), (1,1)] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have node12 : (insert 5303 (insert 856 ({1} : Finset (ZMod 6841)))) ⊆ R → False :=
    cut_bool hb cap (insert 5303 (insert 856 ({1} : Finset (ZMod 6841)))) [(5303,7), (1,9), (5303,9), (1,8), (5303,8), (5303,1)] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have node13 : (insert 5992 (insert 856 ({1} : Finset (ZMod 6841)))) ⊆ R → False :=
    cut_bool hb cap (insert 5992 (insert 856 ({1} : Finset (ZMod 6841)))) [(5992,7), (1,9), (5992,9), (1,8), (5992,8), (5992,5)] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have node14 : (insert 6072 (insert 856 ({1} : Finset (ZMod 6841)))) ⊆ R → False :=
    cut_bool hb cap (insert 6072 (insert 856 ({1} : Finset (ZMod 6841)))) [(6072,7), (1,9), (6072,9), (1,8), (6072,8), (6072,1)] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have node15 : (insert 856 ({1} : Finset (ZMod 6841))) ⊆ R → False :=
    fork hb (insert 856 ({1} : Finset (ZMod 6841))) 856 7 [749, 1498, 2186, 2996, 5303, 5992, 6072] (by decide) (by decide) (by decide +kernel) (List.forall_mem_cons.mpr ⟨node8, List.forall_mem_cons.mpr ⟨node9, List.forall_mem_cons.mpr ⟨node10, List.forall_mem_cons.mpr ⟨node11, List.forall_mem_cons.mpr ⟨node12, List.forall_mem_cons.mpr ⟨node13, List.forall_mem_cons.mpr ⟨node14, by simp⟩⟩⟩⟩⟩⟩⟩)
  have node16 : (insert 9 (insert 1521 ({1} : Finset (ZMod 6841)))) ⊆ R → False :=
    cut_bool hb cap (insert 9 (insert 1521 ({1} : Finset (ZMod 6841)))) [(9,7), (9,9), (1521,7), (1,1), (1521,5), (1521,8)] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have node17 : (insert 685 (insert 1521 ({1} : Finset (ZMod 6841)))) ⊆ R → False :=
    cut_bool hb cap (insert 685 (insert 1521 ({1} : Finset (ZMod 6841)))) [(685,7), (685,9), (1521,7), (685,1), (685,8), (1,2)] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have node18 : (insert 1370 (insert 1521 ({1} : Finset (ZMod 6841)))) ⊆ R → False :=
    cut_bool hb cap (insert 1370 (insert 1521 ({1} : Finset (ZMod 6841)))) [(1370,7), (1370,9), (1521,7), (1370,1), (1370,8), (1,4)] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have node19 : (insert 3425 (insert 1521 ({1} : Finset (ZMod 6841)))) ⊆ R → False :=
    cut_bool hb cap (insert 3425 (insert 1521 ({1} : Finset (ZMod 6841)))) [(1521,7), (3425,7), (3425,9), (1521,1), (1521,8), (3425,8)] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have node20 : (insert 5133 (insert 1521 ({1} : Finset (ZMod 6841)))) ⊆ R → False :=
    cut_bool hb cap (insert 5133 (insert 1521 ({1} : Finset (ZMod 6841)))) [(1521,7), (5133,7), (5133,9), (1521,1), (1521,8), (5133,1)] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have node21 : (insert 5865 (insert 1521 ({1} : Finset (ZMod 6841)))) ⊆ R → False :=
    cut_bool hb cap (insert 5865 (insert 1521 ({1} : Finset (ZMod 6841)))) [(1521,7), (5865,9), (1521,1), (1521,8), (5865,1), (5865,8)] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have node22 : (insert 5987 (insert 1521 ({1} : Finset (ZMod 6841)))) ⊆ R → False :=
    cut_bool hb cap (insert 5987 (insert 1521 ({1} : Finset (ZMod 6841)))) [(1521,7), (5987,7), (5987,9), (1,8), (1521,10), (1521,1)] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have node23 : (insert 1521 ({1} : Finset (ZMod 6841))) ⊆ R → False :=
    fork hb (insert 1521 ({1} : Finset (ZMod 6841))) 1 9 [9, 685, 1370, 3425, 5133, 5865, 5987] (by decide) (by decide) (by decide +kernel) (List.forall_mem_cons.mpr ⟨node16, List.forall_mem_cons.mpr ⟨node17, List.forall_mem_cons.mpr ⟨node18, List.forall_mem_cons.mpr ⟨node19, List.forall_mem_cons.mpr ⟨node20, List.forall_mem_cons.mpr ⟨node21, List.forall_mem_cons.mpr ⟨node22, by simp⟩⟩⟩⟩⟩⟩⟩)
  have node24 : (insert 1498 (insert 1712 ({1} : Finset (ZMod 6841)))) ⊆ R → False :=
    cut_bool hb cap (insert 1498 (insert 1712 ({1} : Finset (ZMod 6841)))) [(1498,7), (1,9), (1498,9), (1,8), (1,1), (1712,10)] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have node25 : (insert 2996 (insert 1712 ({1} : Finset (ZMod 6841)))) ⊆ R → False :=
    cut_bool hb cap (insert 2996 (insert 1712 ({1} : Finset (ZMod 6841)))) [(2996,7), (1,9), (2996,9), (1,8), (1,1), (2996,1)] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have node26 : (insert 3765 (insert 1712 ({1} : Finset (ZMod 6841)))) ⊆ R → False :=
    cut_bool hb cap (insert 3765 (insert 1712 ({1} : Finset (ZMod 6841)))) [(3765,7), (1,9), (3765,9), (1,8), (1,1), (1712,5)] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have node27 : (insert 4372 (insert 1712 ({1} : Finset (ZMod 6841)))) ⊆ R → False :=
    cut_bool hb cap (insert 4372 (insert 1712 ({1} : Finset (ZMod 6841)))) [(4372,7), (1,9), (1,8), (1,1), (1712,5), (4372,1)] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have node28 : (insert 5143 (insert 1712 ({1} : Finset (ZMod 6841)))) ⊆ R → False :=
    cut_bool hb cap (insert 5143 (insert 1712 ({1} : Finset (ZMod 6841)))) [(5143,7), (1,9), (5143,9), (1,8), (1,1), (1712,5)] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have node29 : (insert 5303 (insert 1712 ({1} : Finset (ZMod 6841)))) ⊆ R → False :=
    cut_bool hb cap (insert 5303 (insert 1712 ({1} : Finset (ZMod 6841)))) [(5303,7), (1,9), (5303,9), (5303,8), (5303,1), (1,8)] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have node30 : (insert 5992 (insert 1712 ({1} : Finset (ZMod 6841)))) ⊆ R → False :=
    cut_bool hb cap (insert 5992 (insert 1712 ({1} : Finset (ZMod 6841)))) [(5992,7), (1,9), (5992,9), (5992,8), (1,8), (1,1)] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have node31 : (insert 1712 ({1} : Finset (ZMod 6841))) ⊆ R → False :=
    fork hb (insert 1712 ({1} : Finset (ZMod 6841))) 1712 7 [1498, 2996, 3765, 4372, 5143, 5303, 5992] (by decide) (by decide) (by decide +kernel) (List.forall_mem_cons.mpr ⟨node24, List.forall_mem_cons.mpr ⟨node25, List.forall_mem_cons.mpr ⟨node26, List.forall_mem_cons.mpr ⟨node27, List.forall_mem_cons.mpr ⟨node28, List.forall_mem_cons.mpr ⟨node29, List.forall_mem_cons.mpr ⟨node30, by simp⟩⟩⟩⟩⟩⟩⟩)
  have node32 : (insert 689 (insert 2053 ({1} : Finset (ZMod 6841)))) ⊆ R → False :=
    cut_bool hb cap (insert 689 (insert 2053 ({1} : Finset (ZMod 6841)))) [(689,7), (1,9), (689,9), (1,8), (1,5), (2053,1)] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have node33 : (insert 753 (insert 2053 ({1} : Finset (ZMod 6841)))) ⊆ R → False :=
    cut_bool hb cap (insert 753 (insert 2053 ({1} : Finset (ZMod 6841)))) [(753,7), (1,9), (753,9), (1,8), (1,5), (753,8)] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have node34 : (insert 1506 (insert 2053 ({1} : Finset (ZMod 6841)))) ⊆ R → False :=
    cut_bool hb cap (insert 1506 (insert 2053 ({1} : Finset (ZMod 6841)))) [(1506,7), (1,9), (1506,9), (1,8), (1,5), (1506,8)] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have node35 : (insert 3117 (insert 2053 ({1} : Finset (ZMod 6841)))) ⊆ R → False :=
    cut_bool hb cap (insert 3117 (insert 2053 ({1} : Finset (ZMod 6841)))) [(3117,7), (1,9), (1,8), (1,5), (2053,1), (3117,5)] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have node36 : (insert 3765 (insert 2053 ({1} : Finset (ZMod 6841)))) ⊆ R → False :=
    cut_bool hb cap (insert 3765 (insert 2053 ({1} : Finset (ZMod 6841)))) [(3765,7), (1,9), (3765,9), (1,8), (1,5), (2053,1)] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have node37 : (insert 5303 (insert 2053 ({1} : Finset (ZMod 6841)))) ⊆ R → False :=
    cut_bool hb cap (insert 5303 (insert 2053 ({1} : Finset (ZMod 6841)))) [(5303,7), (1,9), (5303,9), (1,8), (1,5), (5303,5)] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have node38 : (insert 6072 (insert 2053 ({1} : Finset (ZMod 6841)))) ⊆ R → False :=
    cut_bool hb cap (insert 6072 (insert 2053 ({1} : Finset (ZMod 6841)))) [(6072,7), (1,9), (6072,9), (1,8), (1,5), (2053,4)] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have node39 : (insert 2053 ({1} : Finset (ZMod 6841))) ⊆ R → False :=
    fork hb (insert 2053 ({1} : Finset (ZMod 6841))) 2053 7 [689, 753, 1506, 3117, 3765, 5303, 6072] (by decide) (by decide) (by decide +kernel) (List.forall_mem_cons.mpr ⟨node32, List.forall_mem_cons.mpr ⟨node33, List.forall_mem_cons.mpr ⟨node34, List.forall_mem_cons.mpr ⟨node35, List.forall_mem_cons.mpr ⟨node36, List.forall_mem_cons.mpr ⟨node37, List.forall_mem_cons.mpr ⟨node38, by simp⟩⟩⟩⟩⟩⟩⟩)
  have node40 : (insert 689 (insert 3424 ({1} : Finset (ZMod 6841)))) ⊆ R → False :=
    cut_bool hb cap (insert 689 (insert 3424 ({1} : Finset (ZMod 6841)))) [(689,7), (1,9), (689,9), (689,1), (689,8), (1,1)] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have node41 : (insert 1903 (insert 3424 ({1} : Finset (ZMod 6841)))) ⊆ R → False :=
    cut_bool hb cap (insert 1903 (insert 3424 ({1} : Finset (ZMod 6841)))) [(1903,7), (1,9), (1,1), (1,8), (3424,5), (1903,1)] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have node42 : (insert 2996 (insert 3424 ({1} : Finset (ZMod 6841)))) ⊆ R → False :=
    cut_bool hb cap (insert 2996 (insert 3424 ({1} : Finset (ZMod 6841)))) [(2996,7), (1,9), (2996,9), (1,1), (1,8), (3424,10)] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have node43 : (insert 3445 (insert 3424 ({1} : Finset (ZMod 6841)))) ⊆ R → False :=
    cut_bool hb cap (insert 3445 (insert 3424 ({1} : Finset (ZMod 6841)))) [(3445,7), (1,9), (3445,9), (1,1), (1,8), (3424,5)] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have node44 : (insert 3765 (insert 3424 ({1} : Finset (ZMod 6841)))) ⊆ R → False :=
    cut_bool hb cap (insert 3765 (insert 3424 ({1} : Finset (ZMod 6841)))) [(3765,7), (1,9), (3765,9), (1,1), (1,8), (3424,10)] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have node45 : (insert 5143 (insert 3424 ({1} : Finset (ZMod 6841)))) ⊆ R → False :=
    cut_bool hb cap (insert 5143 (insert 3424 ({1} : Finset (ZMod 6841)))) [(5143,7), (1,9), (5143,9), (1,1), (1,8), (5143,8)] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have node46 : (insert 5992 (insert 3424 ({1} : Finset (ZMod 6841)))) ⊆ R → False :=
    cut_bool hb cap (insert 5992 (insert 3424 ({1} : Finset (ZMod 6841)))) [(5992,7), (1,9), (5992,9), (5992,1), (1,1), (1,8)] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have node47 : (insert 3424 ({1} : Finset (ZMod 6841))) ⊆ R → False :=
    fork hb (insert 3424 ({1} : Finset (ZMod 6841))) 3424 7 [689, 1903, 2996, 3445, 3765, 5143, 5992] (by decide) (by decide) (by decide +kernel) (List.forall_mem_cons.mpr ⟨node40, List.forall_mem_cons.mpr ⟨node41, List.forall_mem_cons.mpr ⟨node42, List.forall_mem_cons.mpr ⟨node43, List.forall_mem_cons.mpr ⟨node44, List.forall_mem_cons.mpr ⟨node45, List.forall_mem_cons.mpr ⟨node46, by simp⟩⟩⟩⟩⟩⟩⟩)
  have node48 : (insert 689 (insert 4106 ({1} : Finset (ZMod 6841)))) ⊆ R → False :=
    cut_bool hb cap (insert 689 (insert 4106 ({1} : Finset (ZMod 6841)))) [(689,7), (1,9), (689,9), (1,1), (1,10), (689,5)] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have node49 : (insert 1378 (insert 4106 ({1} : Finset (ZMod 6841)))) ⊆ R → False :=
    cut_bool hb cap (insert 1378 (insert 4106 ({1} : Finset (ZMod 6841)))) [(1378,7), (1,9), (1378,9), (1,1), (1,10), (1378,5)] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have node50 : (insert 1506 (insert 4106 ({1} : Finset (ZMod 6841)))) ⊆ R → False :=
    cut_bool hb cap (insert 1506 (insert 4106 ({1} : Finset (ZMod 6841)))) [(1506,7), (1,9), (1506,9), (1,1), (1,10), (1506,1)] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have node51 : (insert 3012 (insert 4106 ({1} : Finset (ZMod 6841)))) ⊆ R → False :=
    cut_bool hb cap (insert 3012 (insert 4106 ({1} : Finset (ZMod 6841)))) [(3012,7), (1,9), (3012,9), (1,1), (1,10), (3012,1)] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have node52 : (insert 3765 (insert 4106 ({1} : Finset (ZMod 6841)))) ⊆ R → False :=
    cut_bool hb cap (insert 3765 (insert 4106 ({1} : Finset (ZMod 6841)))) [(3765,7), (1,9), (3765,9), (1,1), (1,10), (3765,1)] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have node53 : (insert 5303 (insert 4106 ({1} : Finset (ZMod 6841)))) ⊆ R → False :=
    cut_bool hb cap (insert 5303 (insert 4106 ({1} : Finset (ZMod 6841)))) [(5303,7), (1,9), (5303,9), (1,1), (1,10), (4106,8)] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have node54 : (insert 6234 (insert 4106 ({1} : Finset (ZMod 6841)))) ⊆ R → False :=
    cut_bool hb cap (insert 6234 (insert 4106 ({1} : Finset (ZMod 6841)))) [(6234,7), (1,9), (1,1), (1,10), (4106,2), (6234,1)] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have node55 : (insert 4106 ({1} : Finset (ZMod 6841))) ⊆ R → False :=
    fork hb (insert 4106 ({1} : Finset (ZMod 6841))) 4106 7 [689, 1378, 1506, 3012, 3765, 5303, 6234] (by decide) (by decide) (by decide +kernel) (List.forall_mem_cons.mpr ⟨node48, List.forall_mem_cons.mpr ⟨node49, List.forall_mem_cons.mpr ⟨node50, List.forall_mem_cons.mpr ⟨node51, List.forall_mem_cons.mpr ⟨node52, List.forall_mem_cons.mpr ⟨node53, List.forall_mem_cons.mpr ⟨node54, by simp⟩⟩⟩⟩⟩⟩⟩)
  have node56 : ({1} : Finset (ZMod 6841)) ⊆ R → False :=
    fork hb ({1} : Finset (ZMod 6841)) 1 7 [7, 856, 1521, 1712, 2053, 3424, 4106] (by decide) (by decide) (by decide +kernel) (List.forall_mem_cons.mpr ⟨node7, List.forall_mem_cons.mpr ⟨node15, List.forall_mem_cons.mpr ⟨node23, List.forall_mem_cons.mpr ⟨node31, List.forall_mem_cons.mpr ⟨node39, List.forall_mem_cons.mpr ⟨node47, List.forall_mem_cons.mpr ⟨node55, by simp⟩⟩⟩⟩⟩⟩⟩)
  exact node56 (Finset.singleton_subset_iff.mpr one)
theorem no_blocked_987 (R : Finset (ZMod 6841)) (nz : ∃ r ∈ R, r ≠ 0)
    (cap : R.card ≤ 8) : ¬ Blocked digits987 R := by
  intro bad
  obtain ⟨r,hr,ne⟩ := nz
  obtain ⟨S,h1,hc,hs⟩ := normalize hr ne bad
  exact reject987 S (hits_of_blocked (by decide +kernel) hs) (hc.trans cap) h1
def digits989 : Finset (ZMod 6841) := {1, 3, 4, 5, 7, 8, 9, 10}
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem reject989 (R : Finset (ZMod 6841)) (hb : Hits (neighbors digits989) digits989 R) (cap : R.card ≤ 8) (one : 1 ∈ R) : False := by
  have node0 : (insert 7 ({1} : Finset (ZMod 6841))) ⊆ R → False :=
    cut_bool hb cap (insert 7 ({1} : Finset (ZMod 6841))) [(7,7), (1,1), (1,9), (1,4), (1,10), (7,5), (7,8)] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have node1 : (insert 856 ({1} : Finset (ZMod 6841))) ⊆ R → False :=
    cut_bool hb cap (insert 856 ({1} : Finset (ZMod 6841))) [(856,7), (1,1), (1,9), (856,3), (1,8), (856,4), (856,10)] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have node2 : (insert 1521 ({1} : Finset (ZMod 6841))) ⊆ R → False :=
    cut_bool hb cap (insert 1521 ({1} : Finset (ZMod 6841))) [(1521,7), (1,9), (1,1), (1,4), (1,10), (1521,5), (1521,8)] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have node3 : (insert 1712 ({1} : Finset (ZMod 6841))) ⊆ R → False :=
    cut_bool hb cap (insert 1712 ({1} : Finset (ZMod 6841))) [(1712,7), (1,1), (1,9), (1712,3), (1,4), (1712,5), (1712,8)] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have node4 : (insert 2053 ({1} : Finset (ZMod 6841))) ⊆ R → False :=
    cut_bool hb cap (insert 2053 ({1} : Finset (ZMod 6841))) [(2053,7), (1,1), (1,9), (2053,3), (1,10), (2053,5), (2053,8)] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have node5 : (insert 4106 ({1} : Finset (ZMod 6841))) ⊆ R → False :=
    cut_bool hb cap (insert 4106 ({1} : Finset (ZMod 6841))) [(4106,7), (1,1), (1,9), (4106,3), (1,5), (4106,4), (4106,10)] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have node6 : (insert 4563 ({1} : Finset (ZMod 6841))) ⊆ R → False :=
    cut_bool hb cap (insert 4563 ({1} : Finset (ZMod 6841))) [(4563,7), (1,1), (1,9), (1,4), (1,10), (4563,5), (4563,8)] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have node7 : ({1} : Finset (ZMod 6841)) ⊆ R → False :=
    fork hb ({1} : Finset (ZMod 6841)) 1 7 [7, 856, 1521, 1712, 2053, 4106, 4563] (by decide) (by decide) (by decide +kernel) (List.forall_mem_cons.mpr ⟨node0, List.forall_mem_cons.mpr ⟨node1, List.forall_mem_cons.mpr ⟨node2, List.forall_mem_cons.mpr ⟨node3, List.forall_mem_cons.mpr ⟨node4, List.forall_mem_cons.mpr ⟨node5, List.forall_mem_cons.mpr ⟨node6, by simp⟩⟩⟩⟩⟩⟩⟩)
  exact node7 (Finset.singleton_subset_iff.mpr one)
theorem no_blocked_989 (R : Finset (ZMod 6841)) (nz : ∃ r ∈ R, r ≠ 0)
    (cap : R.card ≤ 8) : ¬ Blocked digits989 R := by
  intro bad
  obtain ⟨r,hr,ne⟩ := nz
  obtain ⟨S,h1,hc,hs⟩ := normalize hr ne bad
  exact reject989 S (hits_of_blocked (by decide +kernel) hs) (hc.trans cap) h1
def digits999 : Finset (ZMod 6841) := {1, 2, 3, 6, 7, 8, 9, 10}
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem reject999 (R : Finset (ZMod 6841)) (hb : Hits (neighbors digits999) digits999 R) (cap : R.card ≤ 8) (one : 1 ∈ R) : False := by
  have node0 : (insert 49 (insert 7 ({1} : Finset (ZMod 6841)))) ⊆ R → False :=
    cut_bool hb cap (insert 49 (insert 7 ({1} : Finset (ZMod 6841)))) [(49,7), (1,8), (49,8), (1,10), (49,10), (1,1)] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have node1 : (insert 689 (insert 7 ({1} : Finset (ZMod 6841)))) ⊆ R → False :=
    cut_bool hb cap (insert 689 (insert 7 ({1} : Finset (ZMod 6841)))) [(689,7), (1,8), (689,8), (1,10), (1,1), (689,1)] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have node2 : (insert 3445 (insert 7 ({1} : Finset (ZMod 6841)))) ⊆ R → False :=
    cut_bool hb cap (insert 3445 (insert 7 ({1} : Finset (ZMod 6841)))) [(3445,7), (1,8), (3445,8), (1,10), (3445,10), (1,1)] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have node3 : (insert 3806 (insert 7 ({1} : Finset (ZMod 6841)))) ⊆ R → False :=
    cut_bool hb cap (insert 3806 (insert 7 ({1} : Finset (ZMod 6841)))) [(3806,7), (1,8), (3806,8), (1,10), (3806,10), (1,1)] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have node4 : (insert 4577 (insert 7 ({1} : Finset (ZMod 6841)))) ⊆ R → False :=
    cut_bool hb cap (insert 4577 (insert 7 ({1} : Finset (ZMod 6841)))) [(4577,7), (1,8), (4577,8), (1,10), (4577,10), (1,1)] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have node5 : (insert 5709 (insert 7 ({1} : Finset (ZMod 6841)))) ⊆ R → False :=
    cut_bool hb cap (insert 5709 (insert 7 ({1} : Finset (ZMod 6841)))) [(5709,7), (1,8), (5709,8), (1,10), (5709,10), (1,1)] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have node6 : (insert 5992 (insert 7 ({1} : Finset (ZMod 6841)))) ⊆ R → False :=
    cut_bool hb cap (insert 5992 (insert 7 ({1} : Finset (ZMod 6841)))) [(5992,7), (1,8), (1,10), (5992,10), (1,1), (5992,1)] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have node7 : (insert 7 ({1} : Finset (ZMod 6841))) ⊆ R → False :=
    fork hb (insert 7 ({1} : Finset (ZMod 6841))) 7 7 [49, 689, 3445, 3806, 4577, 5709, 5992] (by decide) (by decide) (by decide +kernel) (List.forall_mem_cons.mpr ⟨node0, List.forall_mem_cons.mpr ⟨node1, List.forall_mem_cons.mpr ⟨node2, List.forall_mem_cons.mpr ⟨node3, List.forall_mem_cons.mpr ⟨node4, List.forall_mem_cons.mpr ⟨node5, List.forall_mem_cons.mpr ⟨node6, by simp⟩⟩⟩⟩⟩⟩⟩)
  have node8 : (insert 856 ({1} : Finset (ZMod 6841))) ⊆ R → False :=
    cut_bool hb cap (insert 856 ({1} : Finset (ZMod 6841))) [(1,8), (856,7), (1,10), (1,1), (1,6), (856,2), (856,9)] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have node9 : (insert 1183 (insert 1521 ({1} : Finset (ZMod 6841)))) ⊆ R → False :=
    cut_bool hb cap (insert 1183 (insert 1521 ({1} : Finset (ZMod 6841)))) [(1183,7), (1,8), (1183,8), (1,10), (1183,10), (1,9)] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have node10 : (insert 1903 (insert 1521 ({1} : Finset (ZMod 6841)))) ⊆ R → False :=
    cut_bool hb cap (insert 1903 (insert 1521 ({1} : Finset (ZMod 6841)))) [(1903,7), (1,8), (1903,8), (1,10), (1903,10), (1,9)] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have node11 : (insert 2186 (insert 1521 ({1} : Finset (ZMod 6841)))) ⊆ R → False :=
    cut_bool hb cap (insert 2186 (insert 1521 ({1} : Finset (ZMod 6841)))) [(2186,7), (1,8), (1,10), (2186,10), (1,9), (2186,9)] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have node12 : (insert 3117 (insert 1521 ({1} : Finset (ZMod 6841)))) ⊆ R → False :=
    cut_bool hb cap (insert 3117 (insert 1521 ({1} : Finset (ZMod 6841)))) [(3117,7), (1,8), (3117,8), (1,10), (1,9), (3117,9)] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have node13 : (insert 3549 (insert 1521 ({1} : Finset (ZMod 6841)))) ⊆ R → False :=
    cut_bool hb cap (insert 3549 (insert 1521 ({1} : Finset (ZMod 6841)))) [(3549,7), (1,8), (3549,8), (1,10), (3549,10), (1,9)] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have node14 : (insert 3806 (insert 1521 ({1} : Finset (ZMod 6841)))) ⊆ R → False :=
    cut_bool hb cap (insert 3806 (insert 1521 ({1} : Finset (ZMod 6841)))) [(3806,7), (1,8), (3806,8), (1,10), (3806,10), (1,9)] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have node15 : (insert 5195 (insert 1521 ({1} : Finset (ZMod 6841)))) ⊆ R → False :=
    cut_bool hb cap (insert 5195 (insert 1521 ({1} : Finset (ZMod 6841)))) [(5195,7), (1,8), (5195,8), (1,10), (5195,10), (1,9)] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have node16 : (insert 1521 ({1} : Finset (ZMod 6841))) ⊆ R → False :=
    fork hb (insert 1521 ({1} : Finset (ZMod 6841))) 1521 7 [1183, 1903, 2186, 3117, 3549, 3806, 5195] (by decide) (by decide) (by decide +kernel) (List.forall_mem_cons.mpr ⟨node9, List.forall_mem_cons.mpr ⟨node10, List.forall_mem_cons.mpr ⟨node11, List.forall_mem_cons.mpr ⟨node12, List.forall_mem_cons.mpr ⟨node13, List.forall_mem_cons.mpr ⟨node14, List.forall_mem_cons.mpr ⟨node15, by simp⟩⟩⟩⟩⟩⟩⟩)
  have node17 : (insert 2053 ({1} : Finset (ZMod 6841))) ⊆ R → False :=
    cut_bool hb cap (insert 2053 ({1} : Finset (ZMod 6841))) [(1,10), (2053,7), (1,8), (1,1), (1,6), (2053,2), (2053,9)] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have node18 : (insert 1903 (insert 3424 ({1} : Finset (ZMod 6841)))) ⊆ R → False :=
    cut_bool hb cap (insert 1903 (insert 3424 ({1} : Finset (ZMod 6841)))) [(1903,7), (1,8), (1903,8), (1,10), (1903,10), (1,1)] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have node19 : (insert 2996 (insert 3424 ({1} : Finset (ZMod 6841)))) ⊆ R → False :=
    cut_bool hb cap (insert 2996 (insert 3424 ({1} : Finset (ZMod 6841)))) [(2996,7), (1,8), (1,10), (2996,10), (1,1), (1,6)] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have node20 : (insert 3445 (insert 3424 ({1} : Finset (ZMod 6841)))) ⊆ R → False :=
    cut_bool hb cap (insert 3445 (insert 3424 ({1} : Finset (ZMod 6841)))) [(3445,7), (1,8), (3445,8), (1,10), (3445,10), (1,1)] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have node21 : (insert 3765 (insert 3424 ({1} : Finset (ZMod 6841)))) ⊆ R → False :=
    cut_bool hb cap (insert 3765 (insert 3424 ({1} : Finset (ZMod 6841)))) [(3765,7), (1,8), (3765,8), (1,10), (1,1), (1,6)] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have node22 : (insert 5143 (insert 3424 ({1} : Finset (ZMod 6841)))) ⊆ R → False :=
    cut_bool hb cap (insert 5143 (insert 3424 ({1} : Finset (ZMod 6841)))) [(5143,7), (1,8), (5143,8), (1,10), (5143,10), (1,1)] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have node23 : (insert 5709 (insert 3424 ({1} : Finset (ZMod 6841)))) ⊆ R → False :=
    cut_bool hb cap (insert 5709 (insert 3424 ({1} : Finset (ZMod 6841)))) [(5709,7), (1,8), (5709,8), (1,10), (5709,10), (1,1)] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have node24 : (insert 6275 (insert 3424 ({1} : Finset (ZMod 6841)))) ⊆ R → False :=
    cut_bool hb cap (insert 6275 (insert 3424 ({1} : Finset (ZMod 6841)))) [(6275,7), (1,8), (6275,8), (1,10), (6275,10), (1,1)] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have node25 : (insert 3424 ({1} : Finset (ZMod 6841))) ⊆ R → False :=
    fork hb (insert 3424 ({1} : Finset (ZMod 6841))) 3424 7 [1903, 2996, 3445, 3765, 5143, 5709, 6275] (by decide) (by decide) (by decide +kernel) (List.forall_mem_cons.mpr ⟨node18, List.forall_mem_cons.mpr ⟨node19, List.forall_mem_cons.mpr ⟨node20, List.forall_mem_cons.mpr ⟨node21, List.forall_mem_cons.mpr ⟨node22, List.forall_mem_cons.mpr ⟨node23, List.forall_mem_cons.mpr ⟨node24, by simp⟩⟩⟩⟩⟩⟩⟩)
  have node26 : (insert 1903 (insert 4563 ({1} : Finset (ZMod 6841)))) ⊆ R → False :=
    cut_bool hb cap (insert 1903 (insert 4563 ({1} : Finset (ZMod 6841)))) [(1903,7), (1,8), (1903,8), (1,10), (1903,10), (1903,9)] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have node27 : (insert 2510 (insert 4563 ({1} : Finset (ZMod 6841)))) ⊆ R → False :=
    cut_bool hb cap (insert 2510 (insert 4563 ({1} : Finset (ZMod 6841)))) [(2510,7), (1,8), (2510,8), (1,10), (1,1), (1,9)] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have node28 : (insert 3549 (insert 4563 ({1} : Finset (ZMod 6841)))) ⊆ R → False :=
    cut_bool hb cap (insert 3549 (insert 4563 ({1} : Finset (ZMod 6841)))) [(3549,7), (1,8), (3549,8), (1,10), (3549,10), (1,1)] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have node29 : (insert 3806 (insert 4563 ({1} : Finset (ZMod 6841)))) ⊆ R → False :=
    cut_bool hb cap (insert 3806 (insert 4563 ({1} : Finset (ZMod 6841)))) [(3806,7), (1,8), (3806,8), (1,10), (3806,10), (1,1)] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have node30 : (insert 4577 (insert 4563 ({1} : Finset (ZMod 6841)))) ⊆ R → False :=
    cut_bool hb cap (insert 4577 (insert 4563 ({1} : Finset (ZMod 6841)))) [(4577,7), (1,8), (4577,8), (1,10), (4577,10), (1,1)] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have node31 : (insert 5709 (insert 4563 ({1} : Finset (ZMod 6841)))) ⊆ R → False :=
    cut_bool hb cap (insert 5709 (insert 4563 ({1} : Finset (ZMod 6841)))) [(5709,7), (1,8), (5709,8), (1,10), (5709,10), (5709,1)] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have node32 : (insert 6558 (insert 4563 ({1} : Finset (ZMod 6841)))) ⊆ R → False :=
    cut_bool hb cap (insert 6558 (insert 4563 ({1} : Finset (ZMod 6841)))) [(6558,7), (1,8), (1,10), (6558,10), (1,1), (1,9)] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have node33 : (insert 4563 ({1} : Finset (ZMod 6841))) ⊆ R → False :=
    fork hb (insert 4563 ({1} : Finset (ZMod 6841))) 4563 7 [1903, 2510, 3549, 3806, 4577, 5709, 6558] (by decide) (by decide) (by decide +kernel) (List.forall_mem_cons.mpr ⟨node26, List.forall_mem_cons.mpr ⟨node27, List.forall_mem_cons.mpr ⟨node28, List.forall_mem_cons.mpr ⟨node29, List.forall_mem_cons.mpr ⟨node30, List.forall_mem_cons.mpr ⟨node31, List.forall_mem_cons.mpr ⟨node32, by simp⟩⟩⟩⟩⟩⟩⟩)
  have node34 : (insert 1255 (insert 5702 ({1} : Finset (ZMod 6841)))) ⊆ R → False :=
    cut_bool hb cap (insert 1255 (insert 5702 ({1} : Finset (ZMod 6841)))) [(1255,7), (1,8), (1255,8), (1,10), (1,6), (5702,9)] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have node35 : (insert 1903 (insert 5702 ({1} : Finset (ZMod 6841)))) ⊆ R → False :=
    cut_bool hb cap (insert 1903 (insert 5702 ({1} : Finset (ZMod 6841)))) [(1903,7), (1,8), (1903,8), (1,10), (1903,10), (1,6)] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have node36 : (insert 3279 (insert 5702 ({1} : Finset (ZMod 6841)))) ⊆ R → False :=
    cut_bool hb cap (insert 3279 (insert 5702 ({1} : Finset (ZMod 6841)))) [(3279,7), (1,8), (1,10), (3279,10), (1,6), (5702,9)] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have node37 : (insert 4372 (insert 5702 ({1} : Finset (ZMod 6841)))) ⊆ R → False :=
    cut_bool hb cap (insert 4372 (insert 5702 ({1} : Finset (ZMod 6841)))) [(4372,7), (1,8), (4372,8), (1,10), (4372,10), (1,6)] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have node38 : (insert 5195 (insert 5702 ({1} : Finset (ZMod 6841)))) ⊆ R → False :=
    cut_bool hb cap (insert 5195 (insert 5702 ({1} : Finset (ZMod 6841)))) [(5195,7), (1,8), (5195,8), (1,10), (5195,10), (1,6)] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have node39 : (insert 5709 (insert 5702 ({1} : Finset (ZMod 6841)))) ⊆ R → False :=
    cut_bool hb cap (insert 5709 (insert 5702 ({1} : Finset (ZMod 6841)))) [(5709,7), (1,8), (5709,8), (1,10), (5709,10), (1,6)] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have node40 : (insert 6275 (insert 5702 ({1} : Finset (ZMod 6841)))) ⊆ R → False :=
    cut_bool hb cap (insert 6275 (insert 5702 ({1} : Finset (ZMod 6841)))) [(6275,7), (1,8), (6275,8), (1,10), (6275,10), (1,6)] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have node41 : (insert 5702 ({1} : Finset (ZMod 6841))) ⊆ R → False :=
    fork hb (insert 5702 ({1} : Finset (ZMod 6841))) 5702 7 [1255, 1903, 3279, 4372, 5195, 5709, 6275] (by decide) (by decide) (by decide +kernel) (List.forall_mem_cons.mpr ⟨node34, List.forall_mem_cons.mpr ⟨node35, List.forall_mem_cons.mpr ⟨node36, List.forall_mem_cons.mpr ⟨node37, List.forall_mem_cons.mpr ⟨node38, List.forall_mem_cons.mpr ⟨node39, List.forall_mem_cons.mpr ⟨node40, by simp⟩⟩⟩⟩⟩⟩⟩)
  have node42 : ({1} : Finset (ZMod 6841)) ⊆ R → False :=
    fork hb ({1} : Finset (ZMod 6841)) 1 7 [7, 856, 1521, 2053, 3424, 4563, 5702] (by decide) (by decide) (by decide +kernel) (List.forall_mem_cons.mpr ⟨node7, List.forall_mem_cons.mpr ⟨node8, List.forall_mem_cons.mpr ⟨node16, List.forall_mem_cons.mpr ⟨node17, List.forall_mem_cons.mpr ⟨node25, List.forall_mem_cons.mpr ⟨node33, List.forall_mem_cons.mpr ⟨node41, by simp⟩⟩⟩⟩⟩⟩⟩)
  exact node42 (Finset.singleton_subset_iff.mpr one)
theorem no_blocked_999 (R : Finset (ZMod 6841)) (nz : ∃ r ∈ R, r ≠ 0)
    (cap : R.card ≤ 8) : ¬ Blocked digits999 R := by
  intro bad
  obtain ⟨r,hr,ne⟩ := nz
  obtain ⟨S,h1,hc,hs⟩ := normalize hr ne bad
  exact reject999 S (hits_of_blocked (by decide +kernel) hs) (hc.trans cap) h1
def digits1003 : Finset (ZMod 6841) := {1, 2, 4, 6, 7, 8, 9, 10}
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem reject1003 (R : Finset (ZMod 6841)) (hb : Hits (neighbors digits1003) digits1003 R) (cap : R.card ≤ 8) (one : 1 ∈ R) : False := by
  have node0 : (insert 49 (insert 7 ({1} : Finset (ZMod 6841)))) ⊆ R → False :=
    cut_bool hb cap (insert 49 (insert 7 ({1} : Finset (ZMod 6841)))) [(49,7), (1,10), (49,10), (1,1), (1,6), (7,9)] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have node1 : (insert 689 (insert 7 ({1} : Finset (ZMod 6841)))) ⊆ R → False :=
    cut_bool hb cap (insert 689 (insert 7 ({1} : Finset (ZMod 6841)))) [(689,7), (1,10), (1,1), (1,6), (7,9), (689,6)] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have node2 : (insert 3445 (insert 7 ({1} : Finset (ZMod 6841)))) ⊆ R → False :=
    cut_bool hb cap (insert 3445 (insert 7 ({1} : Finset (ZMod 6841)))) [(3445,7), (1,10), (3445,10), (1,1), (1,6), (7,9)] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have node3 : (insert 3806 (insert 7 ({1} : Finset (ZMod 6841)))) ⊆ R → False :=
    cut_bool hb cap (insert 3806 (insert 7 ({1} : Finset (ZMod 6841)))) [(3806,7), (1,10), (3806,10), (1,1), (1,6), (7,9)] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have node4 : (insert 5143 (insert 7 ({1} : Finset (ZMod 6841)))) ⊆ R → False :=
    cut_bool hb cap (insert 5143 (insert 7 ({1} : Finset (ZMod 6841)))) [(5143,7), (1,10), (5143,10), (1,1), (1,6), (7,9)] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have node5 : (insert 5709 (insert 7 ({1} : Finset (ZMod 6841)))) ⊆ R → False :=
    cut_bool hb cap (insert 5709 (insert 7 ({1} : Finset (ZMod 6841)))) [(5709,7), (1,10), (5709,10), (1,1), (1,6), (7,9)] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have node6 : (insert 5992 (insert 7 ({1} : Finset (ZMod 6841)))) ⊆ R → False :=
    cut_bool hb cap (insert 5992 (insert 7 ({1} : Finset (ZMod 6841)))) [(5992,7), (1,10), (5992,10), (1,1), (1,6), (7,9)] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have node7 : (insert 7 ({1} : Finset (ZMod 6841))) ⊆ R → False :=
    fork hb (insert 7 ({1} : Finset (ZMod 6841))) 7 7 [49, 689, 3445, 3806, 5143, 5709, 5992] (by decide) (by decide) (by decide +kernel) (List.forall_mem_cons.mpr ⟨node0, List.forall_mem_cons.mpr ⟨node1, List.forall_mem_cons.mpr ⟨node2, List.forall_mem_cons.mpr ⟨node3, List.forall_mem_cons.mpr ⟨node4, List.forall_mem_cons.mpr ⟨node5, List.forall_mem_cons.mpr ⟨node6, by simp⟩⟩⟩⟩⟩⟩⟩)
  have node8 : (insert 749 (insert 856 ({1} : Finset (ZMod 6841)))) ⊆ R → False :=
    cut_bool hb cap (insert 749 (insert 856 ({1} : Finset (ZMod 6841)))) [(749,7), (1,10), (749,10), (1,8), (1,6), (856,9)] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have node9 : (insert 1498 (insert 856 ({1} : Finset (ZMod 6841)))) ⊆ R → False :=
    cut_bool hb cap (insert 1498 (insert 856 ({1} : Finset (ZMod 6841)))) [(1498,7), (1,10), (1498,10), (1,8), (1,6), (856,9)] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have node10 : (insert 2186 (insert 856 ({1} : Finset (ZMod 6841)))) ⊆ R → False :=
    cut_bool hb cap (insert 2186 (insert 856 ({1} : Finset (ZMod 6841)))) [(2186,7), (1,10), (2186,10), (1,8), (1,6), (856,9)] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have node11 : (insert 2996 (insert 856 ({1} : Finset (ZMod 6841)))) ⊆ R → False :=
    cut_bool hb cap (insert 2996 (insert 856 ({1} : Finset (ZMod 6841)))) [(2996,7), (1,10), (2996,10), (1,8), (1,6), (856,9)] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have node12 : (insert 3279 (insert 856 ({1} : Finset (ZMod 6841)))) ⊆ R → False :=
    cut_bool hb cap (insert 3279 (insert 856 ({1} : Finset (ZMod 6841)))) [(3279,7), (1,10), (3279,10), (1,8), (1,6), (856,9)] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have node13 : (insert 5992 (insert 856 ({1} : Finset (ZMod 6841)))) ⊆ R → False :=
    cut_bool hb cap (insert 5992 (insert 856 ({1} : Finset (ZMod 6841)))) [(5992,7), (1,10), (5992,10), (1,8), (1,6), (856,9)] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have node14 : (insert 6072 (insert 856 ({1} : Finset (ZMod 6841)))) ⊆ R → False :=
    cut_bool hb cap (insert 6072 (insert 856 ({1} : Finset (ZMod 6841)))) [(6072,7), (1,10), (1,8), (1,6), (856,9), (6072,6)] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have node15 : (insert 856 ({1} : Finset (ZMod 6841))) ⊆ R → False :=
    fork hb (insert 856 ({1} : Finset (ZMod 6841))) 856 7 [749, 1498, 2186, 2996, 3279, 5992, 6072] (by decide) (by decide) (by decide +kernel) (List.forall_mem_cons.mpr ⟨node8, List.forall_mem_cons.mpr ⟨node9, List.forall_mem_cons.mpr ⟨node10, List.forall_mem_cons.mpr ⟨node11, List.forall_mem_cons.mpr ⟨node12, List.forall_mem_cons.mpr ⟨node13, List.forall_mem_cons.mpr ⟨node14, by simp⟩⟩⟩⟩⟩⟩⟩)
  have node16 : (insert 1521 ({1} : Finset (ZMod 6841))) ⊆ R → False :=
    cut_bool hb cap (insert 1521 ({1} : Finset (ZMod 6841))) [(1521,7), (1,9), (1,10), (1521,6), (1,1), (1,8), (1521,2)] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have node17 : (insert 1498 (insert 1712 ({1} : Finset (ZMod 6841)))) ⊆ R → False :=
    cut_bool hb cap (insert 1498 (insert 1712 ({1} : Finset (ZMod 6841)))) [(1498,7), (1,10), (1498,10), (1498,9), (1,9), (1,8)] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have node18 : (insert 2996 (insert 1712 ({1} : Finset (ZMod 6841)))) ⊆ R → False :=
    cut_bool hb cap (insert 2996 (insert 1712 ({1} : Finset (ZMod 6841)))) [(2996,7), (1,10), (2996,10), (2996,9), (1,9), (1,8)] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have node19 : (insert 4372 (insert 1712 ({1} : Finset (ZMod 6841)))) ⊆ R → False :=
    cut_bool hb cap (insert 4372 (insert 1712 ({1} : Finset (ZMod 6841)))) [(4372,7), (1,10), (4372,10), (1712,9), (1,6), (4372,6)] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have node20 : (insert 5143 (insert 1712 ({1} : Finset (ZMod 6841)))) ⊆ R → False :=
    cut_bool hb cap (insert 5143 (insert 1712 ({1} : Finset (ZMod 6841)))) [(5143,7), (1,10), (5143,10), (5143,9), (1,9), (1,8)] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have node21 : (insert 5303 (insert 1712 ({1} : Finset (ZMod 6841)))) ⊆ R → False :=
    cut_bool hb cap (insert 5303 (insert 1712 ({1} : Finset (ZMod 6841)))) [(5303,7), (1,10), (5303,9), (1,9), (1,8), (1,1)] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have node22 : (insert 5992 (insert 1712 ({1} : Finset (ZMod 6841)))) ⊆ R → False :=
    cut_bool hb cap (insert 5992 (insert 1712 ({1} : Finset (ZMod 6841)))) [(5992,7), (1,10), (5992,10), (5992,8), (1,8), (1,1)] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have node23 : (insert 6558 (insert 1712 ({1} : Finset (ZMod 6841)))) ⊆ R → False :=
    cut_bool hb cap (insert 6558 (insert 1712 ({1} : Finset (ZMod 6841)))) [(6558,7), (1,10), (6558,10), (6558,9), (1,9), (1,8)] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have node24 : (insert 1712 ({1} : Finset (ZMod 6841))) ⊆ R → False :=
    fork hb (insert 1712 ({1} : Finset (ZMod 6841))) 1712 7 [1498, 2996, 4372, 5143, 5303, 5992, 6558] (by decide) (by decide) (by decide +kernel) (List.forall_mem_cons.mpr ⟨node17, List.forall_mem_cons.mpr ⟨node18, List.forall_mem_cons.mpr ⟨node19, List.forall_mem_cons.mpr ⟨node20, List.forall_mem_cons.mpr ⟨node21, List.forall_mem_cons.mpr ⟨node22, List.forall_mem_cons.mpr ⟨node23, by simp⟩⟩⟩⟩⟩⟩⟩)
  have node25 : (insert 2053 ({1} : Finset (ZMod 6841))) ⊆ R → False :=
    cut_bool hb cap (insert 2053 ({1} : Finset (ZMod 6841))) [(1,10), (2053,7), (1,9), (2053,6), (2053,1), (2053,8), (1,2)] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have node26 : (insert 1903 (insert 3424 ({1} : Finset (ZMod 6841)))) ⊆ R → False :=
    cut_bool hb cap (insert 1903 (insert 3424 ({1} : Finset (ZMod 6841)))) [(1903,7), (1,10), (1903,10), (1,9), (3424,6), (1,1)] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have node27 : (insert 2996 (insert 3424 ({1} : Finset (ZMod 6841)))) ⊆ R → False :=
    cut_bool hb cap (insert 2996 (insert 3424 ({1} : Finset (ZMod 6841)))) [(2996,7), (1,10), (2996,10), (1,9), (2996,9), (3424,6)] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have node28 : (insert 3445 (insert 3424 ({1} : Finset (ZMod 6841)))) ⊆ R → False :=
    cut_bool hb cap (insert 3445 (insert 3424 ({1} : Finset (ZMod 6841)))) [(3445,7), (1,10), (3445,10), (1,9), (3445,9), (3424,6)] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have node29 : (insert 3765 (insert 3424 ({1} : Finset (ZMod 6841)))) ⊆ R → False :=
    cut_bool hb cap (insert 3765 (insert 3424 ({1} : Finset (ZMod 6841)))) [(3765,7), (1,10), (1,9), (3765,9), (3424,6), (1,1)] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have node30 : (insert 5143 (insert 3424 ({1} : Finset (ZMod 6841)))) ⊆ R → False :=
    cut_bool hb cap (insert 5143 (insert 3424 ({1} : Finset (ZMod 6841)))) [(5143,7), (1,10), (5143,10), (1,9), (5143,9), (3424,6)] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have node31 : (insert 5992 (insert 3424 ({1} : Finset (ZMod 6841)))) ⊆ R → False :=
    cut_bool hb cap (insert 5992 (insert 3424 ({1} : Finset (ZMod 6841)))) [(5992,7), (1,10), (5992,10), (1,9), (5992,9), (3424,6)] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have node32 : (insert 6275 (insert 3424 ({1} : Finset (ZMod 6841)))) ⊆ R → False :=
    cut_bool hb cap (insert 6275 (insert 3424 ({1} : Finset (ZMod 6841)))) [(6275,7), (1,10), (6275,10), (1,9), (6275,9), (1,1)] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have node33 : (insert 3424 ({1} : Finset (ZMod 6841))) ⊆ R → False :=
    fork hb (insert 3424 ({1} : Finset (ZMod 6841))) 3424 7 [1903, 2996, 3445, 3765, 5143, 5992, 6275] (by decide) (by decide) (by decide +kernel) (List.forall_mem_cons.mpr ⟨node26, List.forall_mem_cons.mpr ⟨node27, List.forall_mem_cons.mpr ⟨node28, List.forall_mem_cons.mpr ⟨node29, List.forall_mem_cons.mpr ⟨node30, List.forall_mem_cons.mpr ⟨node31, List.forall_mem_cons.mpr ⟨node32, by simp⟩⟩⟩⟩⟩⟩⟩)
  have node34 : (insert 1255 (insert 5702 ({1} : Finset (ZMod 6841)))) ⊆ R → False :=
    cut_bool hb cap (insert 1255 (insert 5702 ({1} : Finset (ZMod 6841)))) [(1255,7), (1,10), (1,9), (1255,9), (1,1), (1,8)] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have node35 : (insert 3279 (insert 5702 ({1} : Finset (ZMod 6841)))) ⊆ R → False :=
    cut_bool hb cap (insert 3279 (insert 5702 ({1} : Finset (ZMod 6841)))) [(3279,7), (1,10), (3279,10), (1,9), (3279,9), (1,1)] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have node36 : (insert 4372 (insert 5702 ({1} : Finset (ZMod 6841)))) ⊆ R → False :=
    cut_bool hb cap (insert 4372 (insert 5702 ({1} : Finset (ZMod 6841)))) [(4372,7), (1,10), (4372,10), (4372,9), (1,9), (1,1)] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have node37 : (insert 5195 (insert 5702 ({1} : Finset (ZMod 6841)))) ⊆ R → False :=
    cut_bool hb cap (insert 5195 (insert 5702 ({1} : Finset (ZMod 6841)))) [(5195,7), (1,10), (5195,10), (1,9), (5195,6), (5195,1)] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have node38 : (insert 5709 (insert 5702 ({1} : Finset (ZMod 6841)))) ⊆ R → False :=
    cut_bool hb cap (insert 5709 (insert 5702 ({1} : Finset (ZMod 6841)))) [(5709,7), (1,10), (5709,10), (1,9), (5709,9), (1,1)] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have node39 : (insert 6275 (insert 5702 ({1} : Finset (ZMod 6841)))) ⊆ R → False :=
    cut_bool hb cap (insert 6275 (insert 5702 ({1} : Finset (ZMod 6841)))) [(6275,7), (1,10), (6275,10), (1,9), (6275,9), (1,1)] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have node40 : (insert 6558 (insert 5702 ({1} : Finset (ZMod 6841)))) ⊆ R → False :=
    cut_bool hb cap (insert 6558 (insert 5702 ({1} : Finset (ZMod 6841)))) [(6558,7), (1,10), (6558,10), (1,9), (6558,6), (1,1)] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have node41 : (insert 5702 ({1} : Finset (ZMod 6841))) ⊆ R → False :=
    fork hb (insert 5702 ({1} : Finset (ZMod 6841))) 5702 7 [1255, 3279, 4372, 5195, 5709, 6275, 6558] (by decide) (by decide) (by decide +kernel) (List.forall_mem_cons.mpr ⟨node34, List.forall_mem_cons.mpr ⟨node35, List.forall_mem_cons.mpr ⟨node36, List.forall_mem_cons.mpr ⟨node37, List.forall_mem_cons.mpr ⟨node38, List.forall_mem_cons.mpr ⟨node39, List.forall_mem_cons.mpr ⟨node40, by simp⟩⟩⟩⟩⟩⟩⟩)
  have node42 : ({1} : Finset (ZMod 6841)) ⊆ R → False :=
    fork hb ({1} : Finset (ZMod 6841)) 1 7 [7, 856, 1521, 1712, 2053, 3424, 5702] (by decide) (by decide) (by decide +kernel) (List.forall_mem_cons.mpr ⟨node7, List.forall_mem_cons.mpr ⟨node15, List.forall_mem_cons.mpr ⟨node16, List.forall_mem_cons.mpr ⟨node24, List.forall_mem_cons.mpr ⟨node25, List.forall_mem_cons.mpr ⟨node33, List.forall_mem_cons.mpr ⟨node41, by simp⟩⟩⟩⟩⟩⟩⟩)
  exact node42 (Finset.singleton_subset_iff.mpr one)
theorem no_blocked_1003 (R : Finset (ZMod 6841)) (nz : ∃ r ∈ R, r ≠ 0)
    (cap : R.card ≤ 8) : ¬ Blocked digits1003 R := by
  intro bad
  obtain ⟨r,hr,ne⟩ := nz
  obtain ⟨S,h1,hc,hs⟩ := normalize hr ne bad
  exact reject1003 S (hits_of_blocked (by decide +kernel) hs) (hc.trans cap) h1
def digits1005 : Finset (ZMod 6841) := {1, 3, 4, 6, 7, 8, 9, 10}
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem reject1005 (R : Finset (ZMod 6841)) (hb : Hits (neighbors digits1005) digits1005 R) (cap : R.card ≤ 8) (one : 1 ∈ R) : False := by
  have node0 : (insert 49 (insert 7 ({1} : Finset (ZMod 6841)))) ⊆ R → False :=
    cut_bool hb cap (insert 49 (insert 7 ({1} : Finset (ZMod 6841)))) [(49,7), (1,1), (1,10), (49,10), (1,4), (1,9)] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have node1 : (insert 689 (insert 7 ({1} : Finset (ZMod 6841)))) ⊆ R → False :=
    cut_bool hb cap (insert 689 (insert 7 ({1} : Finset (ZMod 6841)))) [(689,7), (1,1), (1,10), (689,1), (689,9), (1,9)] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have node2 : (insert 3806 (insert 7 ({1} : Finset (ZMod 6841)))) ⊆ R → False :=
    cut_bool hb cap (insert 3806 (insert 7 ({1} : Finset (ZMod 6841)))) [(3806,7), (1,1), (1,10), (3806,10), (3806,1), (1,4)] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have node3 : (insert 4577 (insert 7 ({1} : Finset (ZMod 6841)))) ⊆ R → False :=
    cut_bool hb cap (insert 4577 (insert 7 ({1} : Finset (ZMod 6841)))) [(4577,7), (1,1), (1,10), (4577,10), (4577,1), (1,9)] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have node4 : (insert 5143 (insert 7 ({1} : Finset (ZMod 6841)))) ⊆ R → False :=
    cut_bool hb cap (insert 5143 (insert 7 ({1} : Finset (ZMod 6841)))) [(5143,7), (1,1), (1,10), (5143,10), (5143,1), (5143,9)] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have node5 : (insert 5709 (insert 7 ({1} : Finset (ZMod 6841)))) ⊆ R → False :=
    cut_bool hb cap (insert 5709 (insert 7 ({1} : Finset (ZMod 6841)))) [(5709,7), (1,1), (1,10), (5709,10), (5709,1), (5709,9)] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have node6 : (insert 5992 (insert 7 ({1} : Finset (ZMod 6841)))) ⊆ R → False :=
    cut_bool hb cap (insert 5992 (insert 7 ({1} : Finset (ZMod 6841)))) [(5992,7), (1,1), (1,10), (5992,10), (5992,1), (5992,9)] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have node7 : (insert 7 ({1} : Finset (ZMod 6841))) ⊆ R → False :=
    fork hb (insert 7 ({1} : Finset (ZMod 6841))) 7 7 [49, 689, 3806, 4577, 5143, 5709, 5992] (by decide) (by decide) (by decide +kernel) (List.forall_mem_cons.mpr ⟨node0, List.forall_mem_cons.mpr ⟨node1, List.forall_mem_cons.mpr ⟨node2, List.forall_mem_cons.mpr ⟨node3, List.forall_mem_cons.mpr ⟨node4, List.forall_mem_cons.mpr ⟨node5, List.forall_mem_cons.mpr ⟨node6, by simp⟩⟩⟩⟩⟩⟩⟩)
  have node8 : (insert 749 (insert 856 ({1} : Finset (ZMod 6841)))) ⊆ R → False :=
    cut_bool hb cap (insert 749 (insert 856 ({1} : Finset (ZMod 6841)))) [(749,7), (1,10), (749,10), (1,1), (749,1), (1,8)] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have node9 : (insert 1498 (insert 856 ({1} : Finset (ZMod 6841)))) ⊆ R → False :=
    cut_bool hb cap (insert 1498 (insert 856 ({1} : Finset (ZMod 6841)))) [(1498,7), (1,10), (1498,10), (1,1), (1498,1), (1,8)] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have node10 : (insert 2186 (insert 856 ({1} : Finset (ZMod 6841)))) ⊆ R → False :=
    cut_bool hb cap (insert 2186 (insert 856 ({1} : Finset (ZMod 6841)))) [(2186,7), (1,10), (2186,10), (1,1), (2186,1), (1,8)] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have node11 : (insert 3279 (insert 856 ({1} : Finset (ZMod 6841)))) ⊆ R → False :=
    cut_bool hb cap (insert 3279 (insert 856 ({1} : Finset (ZMod 6841)))) [(3279,7), (1,10), (3279,10), (1,1), (3279,1), (1,8)] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have node12 : (insert 5992 (insert 856 ({1} : Finset (ZMod 6841)))) ⊆ R → False :=
    cut_bool hb cap (insert 5992 (insert 856 ({1} : Finset (ZMod 6841)))) [(5992,7), (1,10), (5992,10), (1,1), (1,8), (1,9)] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have node13 : (insert 6072 (insert 856 ({1} : Finset (ZMod 6841)))) ⊆ R → False :=
    cut_bool hb cap (insert 6072 (insert 856 ({1} : Finset (ZMod 6841)))) [(6072,7), (1,10), (1,1), (6072,1), (1,8), (1,9)] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have node14 : (insert 6558 (insert 856 ({1} : Finset (ZMod 6841)))) ⊆ R → False :=
    cut_bool hb cap (insert 6558 (insert 856 ({1} : Finset (ZMod 6841)))) [(6558,7), (1,10), (6558,10), (1,1), (6558,1), (1,8)] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have node15 : (insert 856 ({1} : Finset (ZMod 6841))) ⊆ R → False :=
    fork hb (insert 856 ({1} : Finset (ZMod 6841))) 856 7 [749, 1498, 2186, 3279, 5992, 6072, 6558] (by decide) (by decide) (by decide +kernel) (List.forall_mem_cons.mpr ⟨node8, List.forall_mem_cons.mpr ⟨node9, List.forall_mem_cons.mpr ⟨node10, List.forall_mem_cons.mpr ⟨node11, List.forall_mem_cons.mpr ⟨node12, List.forall_mem_cons.mpr ⟨node13, List.forall_mem_cons.mpr ⟨node14, by simp⟩⟩⟩⟩⟩⟩⟩)
  have node16 : (insert 1183 (insert 1521 ({1} : Finset (ZMod 6841)))) ⊆ R → False :=
    cut_bool hb cap (insert 1183 (insert 1521 ({1} : Finset (ZMod 6841)))) [(1183,7), (1,10), (1183,10), (1,9), (1,1), (1183,1)] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have node17 : (insert 2186 (insert 1521 ({1} : Finset (ZMod 6841)))) ⊆ R → False :=
    cut_bool hb cap (insert 2186 (insert 1521 ({1} : Finset (ZMod 6841)))) [(2186,7), (1,10), (2186,10), (1,9), (1,1), (2186,1)] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have node18 : (insert 3117 (insert 1521 ({1} : Finset (ZMod 6841)))) ⊆ R → False :=
    cut_bool hb cap (insert 3117 (insert 1521 ({1} : Finset (ZMod 6841)))) [(3117,7), (1,10), (1,9), (1,1), (3117,1), (3117,9)] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have node19 : (insert 3549 (insert 1521 ({1} : Finset (ZMod 6841)))) ⊆ R → False :=
    cut_bool hb cap (insert 3549 (insert 1521 ({1} : Finset (ZMod 6841)))) [(3549,7), (1,10), (3549,10), (1,9), (1,1), (3549,1)] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have node20 : (insert 3806 (insert 1521 ({1} : Finset (ZMod 6841)))) ⊆ R → False :=
    cut_bool hb cap (insert 3806 (insert 1521 ({1} : Finset (ZMod 6841)))) [(3806,7), (1,10), (3806,10), (1,9), (1,1), (1,8)] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have node21 : (insert 4372 (insert 1521 ({1} : Finset (ZMod 6841)))) ⊆ R → False :=
    cut_bool hb cap (insert 4372 (insert 1521 ({1} : Finset (ZMod 6841)))) [(4372,7), (1,10), (4372,10), (1,9), (1,1), (4372,1)] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have node22 : (insert 5195 (insert 1521 ({1} : Finset (ZMod 6841)))) ⊆ R → False :=
    cut_bool hb cap (insert 5195 (insert 1521 ({1} : Finset (ZMod 6841)))) [(5195,7), (1,10), (5195,10), (1,9), (1,1), (5195,1)] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have node23 : (insert 1521 ({1} : Finset (ZMod 6841))) ⊆ R → False :=
    fork hb (insert 1521 ({1} : Finset (ZMod 6841))) 1521 7 [1183, 2186, 3117, 3549, 3806, 4372, 5195] (by decide) (by decide) (by decide +kernel) (List.forall_mem_cons.mpr ⟨node16, List.forall_mem_cons.mpr ⟨node17, List.forall_mem_cons.mpr ⟨node18, List.forall_mem_cons.mpr ⟨node19, List.forall_mem_cons.mpr ⟨node20, List.forall_mem_cons.mpr ⟨node21, List.forall_mem_cons.mpr ⟨node22, by simp⟩⟩⟩⟩⟩⟩⟩)
  have node24 : (insert 1712 ({1} : Finset (ZMod 6841))) ⊆ R → False :=
    cut_bool hb cap (insert 1712 ({1} : Finset (ZMod 6841))) [(1712,7), (1,10), (1,1), (1,4), (1712,8), (1,9), (1712,3)] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have node25 : (insert 2053 ({1} : Finset (ZMod 6841))) ⊆ R → False :=
    cut_bool hb cap (insert 2053 ({1} : Finset (ZMod 6841))) [(1,10), (2053,7), (1,1), (1,9), (1,4), (2053,3), (2053,8)] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have node26 : (insert 1903 (insert 4563 ({1} : Finset (ZMod 6841)))) ⊆ R → False :=
    cut_bool hb cap (insert 1903 (insert 4563 ({1} : Finset (ZMod 6841)))) [(1903,7), (1,10), (1903,10), (1,1), (1903,1), (1,9)] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have node27 : (insert 2510 (insert 4563 ({1} : Finset (ZMod 6841)))) ⊆ R → False :=
    cut_bool hb cap (insert 2510 (insert 4563 ({1} : Finset (ZMod 6841)))) [(2510,7), (1,10), (1,1), (2510,1), (1,9), (2510,9)] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have node28 : (insert 3549 (insert 4563 ({1} : Finset (ZMod 6841)))) ⊆ R → False :=
    cut_bool hb cap (insert 3549 (insert 4563 ({1} : Finset (ZMod 6841)))) [(3549,7), (1,10), (3549,10), (1,1), (3549,1), (1,9)] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have node29 : (insert 3806 (insert 4563 ({1} : Finset (ZMod 6841)))) ⊆ R → False :=
    cut_bool hb cap (insert 3806 (insert 4563 ({1} : Finset (ZMod 6841)))) [(3806,7), (1,10), (3806,10), (3806,1), (1,1), (1,9)] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have node30 : (insert 4577 (insert 4563 ({1} : Finset (ZMod 6841)))) ⊆ R → False :=
    cut_bool hb cap (insert 4577 (insert 4563 ({1} : Finset (ZMod 6841)))) [(4577,7), (1,10), (4577,10), (1,1), (1,9), (1,4)] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have node31 : (insert 6275 (insert 4563 ({1} : Finset (ZMod 6841)))) ⊆ R → False :=
    cut_bool hb cap (insert 6275 (insert 4563 ({1} : Finset (ZMod 6841)))) [(6275,7), (1,10), (6275,10), (1,1), (6275,1), (1,9)] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have node32 : (insert 6558 (insert 4563 ({1} : Finset (ZMod 6841)))) ⊆ R → False :=
    cut_bool hb cap (insert 6558 (insert 4563 ({1} : Finset (ZMod 6841)))) [(6558,7), (1,10), (6558,10), (1,1), (6558,1), (1,9)] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have node33 : (insert 4563 ({1} : Finset (ZMod 6841))) ⊆ R → False :=
    fork hb (insert 4563 ({1} : Finset (ZMod 6841))) 4563 7 [1903, 2510, 3549, 3806, 4577, 6275, 6558] (by decide) (by decide) (by decide +kernel) (List.forall_mem_cons.mpr ⟨node26, List.forall_mem_cons.mpr ⟨node27, List.forall_mem_cons.mpr ⟨node28, List.forall_mem_cons.mpr ⟨node29, List.forall_mem_cons.mpr ⟨node30, List.forall_mem_cons.mpr ⟨node31, List.forall_mem_cons.mpr ⟨node32, by simp⟩⟩⟩⟩⟩⟩⟩)
  have node34 : (insert 1255 (insert 5702 ({1} : Finset (ZMod 6841)))) ⊆ R → False :=
    cut_bool hb cap (insert 1255 (insert 5702 ({1} : Finset (ZMod 6841)))) [(1255,7), (1,10), (1,1), (1255,1), (1,9), (1255,9)] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have node35 : (insert 1903 (insert 5702 ({1} : Finset (ZMod 6841)))) ⊆ R → False :=
    cut_bool hb cap (insert 1903 (insert 5702 ({1} : Finset (ZMod 6841)))) [(1903,7), (1,10), (1903,10), (1,1), (1903,1), (1,9)] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have node36 : (insert 3279 (insert 5702 ({1} : Finset (ZMod 6841)))) ⊆ R → False :=
    cut_bool hb cap (insert 3279 (insert 5702 ({1} : Finset (ZMod 6841)))) [(3279,7), (1,10), (3279,10), (1,1), (3279,1), (1,9)] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have node37 : (insert 4372 (insert 5702 ({1} : Finset (ZMod 6841)))) ⊆ R → False :=
    cut_bool hb cap (insert 4372 (insert 5702 ({1} : Finset (ZMod 6841)))) [(4372,7), (1,10), (4372,10), (1,1), (4372,1), (4372,9)] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have node38 : (insert 5195 (insert 5702 ({1} : Finset (ZMod 6841)))) ⊆ R → False :=
    cut_bool hb cap (insert 5195 (insert 5702 ({1} : Finset (ZMod 6841)))) [(5195,7), (1,10), (5195,10), (1,1), (5195,1), (1,9)] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have node39 : (insert 5709 (insert 5702 ({1} : Finset (ZMod 6841)))) ⊆ R → False :=
    cut_bool hb cap (insert 5709 (insert 5702 ({1} : Finset (ZMod 6841)))) [(5709,7), (1,10), (5709,10), (1,1), (1,9), (1,8)] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have node40 : (insert 6558 (insert 5702 ({1} : Finset (ZMod 6841)))) ⊆ R → False :=
    cut_bool hb cap (insert 6558 (insert 5702 ({1} : Finset (ZMod 6841)))) [(6558,7), (1,10), (6558,10), (1,1), (6558,1), (1,9)] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have node41 : (insert 5702 ({1} : Finset (ZMod 6841))) ⊆ R → False :=
    fork hb (insert 5702 ({1} : Finset (ZMod 6841))) 5702 7 [1255, 1903, 3279, 4372, 5195, 5709, 6558] (by decide) (by decide) (by decide +kernel) (List.forall_mem_cons.mpr ⟨node34, List.forall_mem_cons.mpr ⟨node35, List.forall_mem_cons.mpr ⟨node36, List.forall_mem_cons.mpr ⟨node37, List.forall_mem_cons.mpr ⟨node38, List.forall_mem_cons.mpr ⟨node39, List.forall_mem_cons.mpr ⟨node40, by simp⟩⟩⟩⟩⟩⟩⟩)
  have node42 : ({1} : Finset (ZMod 6841)) ⊆ R → False :=
    fork hb ({1} : Finset (ZMod 6841)) 1 7 [7, 856, 1521, 1712, 2053, 4563, 5702] (by decide) (by decide) (by decide +kernel) (List.forall_mem_cons.mpr ⟨node7, List.forall_mem_cons.mpr ⟨node15, List.forall_mem_cons.mpr ⟨node23, List.forall_mem_cons.mpr ⟨node24, List.forall_mem_cons.mpr ⟨node25, List.forall_mem_cons.mpr ⟨node33, List.forall_mem_cons.mpr ⟨node41, by simp⟩⟩⟩⟩⟩⟩⟩)
  exact node42 (Finset.singleton_subset_iff.mpr one)
theorem no_blocked_1005 (R : Finset (ZMod 6841)) (nz : ∃ r ∈ R, r ≠ 0)
    (cap : R.card ≤ 8) : ¬ Blocked digits1005 R := by
  intro bad
  obtain ⟨r,hr,ne⟩ := nz
  obtain ⟨S,h1,hc,hs⟩ := normalize hr ne bad
  exact reject1005 S (hits_of_blocked (by decide +kernel) hs) (hc.trans cap) h1
def digits1011 : Finset (ZMod 6841) := {1, 2, 5, 6, 7, 8, 9, 10}
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem reject1011 (R : Finset (ZMod 6841)) (hb : Hits (neighbors digits1011) digits1011 R) (cap : R.card ≤ 8) (one : 1 ∈ R) : False := by
  have node0 : (insert 7 (insert 3 ({1} : Finset (ZMod 6841)))) ⊆ R → False :=
    cut_bool hb cap (insert 7 (insert 3 ({1} : Finset (ZMod 6841)))) [(7,7), (3,8), (7,8), (3,9), (7,6), (7,9)] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have node1 : (insert 856 (insert 3 ({1} : Finset (ZMod 6841)))) ⊆ R → False :=
    cut_bool hb cap (insert 856 (insert 3 ({1} : Finset (ZMod 6841)))) [(856,7), (1,8), (3,7), (3,9), (856,9), (3,6)] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have node2 : (insert 1521 (insert 3 ({1} : Finset (ZMod 6841)))) ⊆ R → False :=
    cut_bool hb cap (insert 1521 (insert 3 ({1} : Finset (ZMod 6841)))) [(1521,7), (3,7), (3,8), (1521,8), (3,9), (3,6)] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have node3 : (insert 2053 (insert 3 ({1} : Finset (ZMod 6841)))) ⊆ R → False :=
    cut_bool hb cap (insert 2053 (insert 3 ({1} : Finset (ZMod 6841)))) [(2053,7), (3,8), (2053,8), (3,9), (2053,9), (3,6)] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have node4 : (insert 3424 (insert 3 ({1} : Finset (ZMod 6841)))) ⊆ R → False :=
    cut_bool hb cap (insert 3424 (insert 3 ({1} : Finset (ZMod 6841)))) [(3424,7), (1,8), (3,9), (3,6), (1,1), (3,5)] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have node5 : (insert 4106 (insert 3 ({1} : Finset (ZMod 6841)))) ⊆ R → False :=
    cut_bool hb cap (insert 4106 (insert 3 ({1} : Finset (ZMod 6841)))) [(4106,7), (3,8), (4106,8), (3,9), (4106,6), (4106,9)] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have node6 : (insert 5702 (insert 3 ({1} : Finset (ZMod 6841)))) ⊆ R → False :=
    cut_bool hb cap (insert 5702 (insert 3 ({1} : Finset (ZMod 6841)))) [(5702,7), (3,8), (5702,8), (3,9), (3,6), (3,10)] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have node7 : (insert 3 ({1} : Finset (ZMod 6841))) ⊆ R → False :=
    fork hb (insert 3 ({1} : Finset (ZMod 6841))) 1 7 [7, 856, 1521, 2053, 3424, 4106, 5702] (by decide) (by decide) (by decide +kernel) (List.forall_mem_cons.mpr ⟨node0, List.forall_mem_cons.mpr ⟨node1, List.forall_mem_cons.mpr ⟨node2, List.forall_mem_cons.mpr ⟨node3, List.forall_mem_cons.mpr ⟨node4, List.forall_mem_cons.mpr ⟨node5, List.forall_mem_cons.mpr ⟨node6, by simp⟩⟩⟩⟩⟩⟩⟩)
  have node8 : (insert 6 ({1} : Finset (ZMod 6841))) ⊆ R → False :=
    cut_bool hb cap (insert 6 ({1} : Finset (ZMod 6841))) [(1,7), (6,8), (6,6), (6,9), (1,1), (6,2), (6,5)] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have node9 : (insert 1711 ({1} : Finset (ZMod 6841))) ⊆ R → False :=
    cut_bool hb cap (insert 1711 ({1} : Finset (ZMod 6841))) [(1,8), (1,7), (1711,9), (1711,6), (1,2), (1711,1), (1711,10)] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have node10 : (insert 9 (insert 2281 ({1} : Finset (ZMod 6841)))) ⊆ R → False :=
    cut_bool hb cap (insert 9 (insert 2281 ({1} : Finset (ZMod 6841)))) [(9,6), (9,9), (9,7), (2281,7), (9,8), (2281,8)] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have node11 : (insert 685 (insert 2281 ({1} : Finset (ZMod 6841)))) ⊆ R → False :=
    cut_bool hb cap (insert 685 (insert 2281 ({1} : Finset (ZMod 6841)))) [(685,6), (685,9), (685,7), (2281,7), (2281,8), (685,8)] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have node12 : (insert 1370 (insert 2281 ({1} : Finset (ZMod 6841)))) ⊆ R → False :=
    cut_bool hb cap (insert 1370 (insert 2281 ({1} : Finset (ZMod 6841)))) [(1370,6), (1370,9), (1370,7), (2281,7), (1370,8), (2281,8)] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have node13 : (insert 3422 (insert 2281 ({1} : Finset (ZMod 6841)))) ⊆ R → False :=
    cut_bool hb cap (insert 3422 (insert 2281 ({1} : Finset (ZMod 6841)))) [(3422,9), (2281,7), (3422,7), (2281,8), (2281,1), (3422,1)] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have node14 : (insert 3425 (insert 2281 ({1} : Finset (ZMod 6841)))) ⊆ R → False :=
    cut_bool hb cap (insert 3425 (insert 2281 ({1} : Finset (ZMod 6841)))) [(3425,6), (3425,9), (2281,7), (3425,7), (2281,8), (3425,8)] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have node15 : (insert 5865 (insert 2281 ({1} : Finset (ZMod 6841)))) ⊆ R → False :=
    cut_bool hb cap (insert 5865 (insert 2281 ({1} : Finset (ZMod 6841)))) [(5865,6), (5865,9), (1,7), (2281,8), (5865,8), (5865,1)] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have node16 : (insert 5987 (insert 2281 ({1} : Finset (ZMod 6841)))) ⊆ R → False :=
    cut_bool hb cap (insert 5987 (insert 2281 ({1} : Finset (ZMod 6841)))) [(5987,6), (5987,9), (2281,7), (5987,7), (2281,8), (5987,1)] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have node17 : (insert 2281 ({1} : Finset (ZMod 6841))) ⊆ R → False :=
    fork hb (insert 2281 ({1} : Finset (ZMod 6841))) 1 9 [9, 685, 1370, 3422, 3425, 5865, 5987] (by decide) (by decide) (by decide +kernel) (List.forall_mem_cons.mpr ⟨node10, List.forall_mem_cons.mpr ⟨node11, List.forall_mem_cons.mpr ⟨node12, List.forall_mem_cons.mpr ⟨node13, List.forall_mem_cons.mpr ⟨node14, List.forall_mem_cons.mpr ⟨node15, List.forall_mem_cons.mpr ⟨node16, by simp⟩⟩⟩⟩⟩⟩⟩)
  have node18 : (insert 2737 ({1} : Finset (ZMod 6841))) ⊆ R → False :=
    cut_bool hb cap (insert 2737 ({1} : Finset (ZMod 6841))) [(1,7), (1,8), (2737,9), (2737,6), (1,10), (2737,2), (2737,5)] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have node19 : (insert 3910 ({1} : Finset (ZMod 6841))) ⊆ R → False :=
    cut_bool hb cap (insert 3910 ({1} : Finset (ZMod 6841))) [(1,7), (3910,6), (1,8), (1,9), (1,1), (1,10), (3910,2)] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have node20 : (insert 5474 ({1} : Finset (ZMod 6841))) ⊆ R → False :=
    cut_bool hb cap (insert 5474 ({1} : Finset (ZMod 6841))) [(1,7), (5474,8), (5474,6), (5474,9), (1,5), (5474,1), (5474,10)] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have node21 : ({1} : Finset (ZMod 6841)) ⊆ R → False :=
    fork hb ({1} : Finset (ZMod 6841)) 1 6 [3, 6, 1711, 2281, 2737, 3910, 5474] (by decide) (by decide) (by decide +kernel) (List.forall_mem_cons.mpr ⟨node7, List.forall_mem_cons.mpr ⟨node8, List.forall_mem_cons.mpr ⟨node9, List.forall_mem_cons.mpr ⟨node17, List.forall_mem_cons.mpr ⟨node18, List.forall_mem_cons.mpr ⟨node19, List.forall_mem_cons.mpr ⟨node20, by simp⟩⟩⟩⟩⟩⟩⟩)
  exact node21 (Finset.singleton_subset_iff.mpr one)
theorem no_blocked_1011 (R : Finset (ZMod 6841)) (nz : ∃ r ∈ R, r ≠ 0)
    (cap : R.card ≤ 8) : ¬ Blocked digits1011 R := by
  intro bad
  obtain ⟨r,hr,ne⟩ := nz
  obtain ⟨S,h1,hc,hs⟩ := normalize hr ne bad
  exact reject1011 S (hits_of_blocked (by decide +kernel) hs) (hc.trans cap) h1
def digits1013 : Finset (ZMod 6841) := {1, 3, 5, 6, 7, 8, 9, 10}
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem reject1013 (R : Finset (ZMod 6841)) (hb : Hits (neighbors digits1013) digits1013 R) (cap : R.card ≤ 8) (one : 1 ∈ R) : False := by
  have node0 : (insert 7 ({1} : Finset (ZMod 6841))) ⊆ R → False :=
    cut_bool hb cap (insert 7 ({1} : Finset (ZMod 6841))) [(7,7), (1,1), (1,8), (1,5), (1,6), (7,10), (1,9)] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have node1 : (insert 856 ({1} : Finset (ZMod 6841))) ⊆ R → False :=
    cut_bool hb cap (insert 856 ({1} : Finset (ZMod 6841))) [(1,8), (856,7), (1,1), (1,9), (1,5), (1,6), (856,3)] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have node2 : (insert 1521 ({1} : Finset (ZMod 6841))) ⊆ R → False :=
    cut_bool hb cap (insert 1521 ({1} : Finset (ZMod 6841))) [(1521,7), (1,8), (1,9), (1,1), (1,5), (1,6), (1521,10)] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have node3 : (insert 2053 ({1} : Finset (ZMod 6841))) ⊆ R → False :=
    cut_bool hb cap (insert 2053 ({1} : Finset (ZMod 6841))) [(2053,7), (1,8), (1,1), (1,9), (1,5), (1,6), (2053,3)] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have node4 : (insert 4106 ({1} : Finset (ZMod 6841))) ⊆ R → False :=
    cut_bool hb cap (insert 4106 ({1} : Finset (ZMod 6841))) [(4106,7), (1,8), (1,1), (1,5), (1,9), (4106,3), (4106,10)] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have node5 : (insert 4563 ({1} : Finset (ZMod 6841))) ⊆ R → False :=
    cut_bool hb cap (insert 4563 ({1} : Finset (ZMod 6841))) [(4563,7), (1,8), (1,1), (1,9), (1,5), (1,6), (4563,10)] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have node6 : (insert 5702 ({1} : Finset (ZMod 6841))) ⊆ R → False :=
    cut_bool hb cap (insert 5702 ({1} : Finset (ZMod 6841))) [(5702,7), (1,8), (1,1), (1,6), (1,9), (5702,3), (5702,10)] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have node7 : ({1} : Finset (ZMod 6841)) ⊆ R → False :=
    fork hb ({1} : Finset (ZMod 6841)) 1 7 [7, 856, 1521, 2053, 4106, 4563, 5702] (by decide) (by decide) (by decide +kernel) (List.forall_mem_cons.mpr ⟨node0, List.forall_mem_cons.mpr ⟨node1, List.forall_mem_cons.mpr ⟨node2, List.forall_mem_cons.mpr ⟨node3, List.forall_mem_cons.mpr ⟨node4, List.forall_mem_cons.mpr ⟨node5, List.forall_mem_cons.mpr ⟨node6, by simp⟩⟩⟩⟩⟩⟩⟩)
  exact node7 (Finset.singleton_subset_iff.mpr one)
theorem no_blocked_1013 (R : Finset (ZMod 6841)) (nz : ∃ r ∈ R, r ≠ 0)
    (cap : R.card ≤ 8) : ¬ Blocked digits1013 R := by
  intro bad
  obtain ⟨r,hr,ne⟩ := nz
  obtain ⟨S,h1,hc,hs⟩ := normalize hr ne bad
  exact reject1013 S (hits_of_blocked (by decide +kernel) hs) (hc.trans cap) h1
def digits1017 : Finset (ZMod 6841) := {1, 4, 5, 6, 7, 8, 9, 10}
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem reject1017 (R : Finset (ZMod 6841)) (hb : Hits (neighbors digits1017) digits1017 R) (cap : R.card ≤ 8) (one : 1 ∈ R) : False := by
  have node0 : (insert 2932 ({1} : Finset (ZMod 6841))) ⊆ R → False :=
    cut_bool hb cap (insert 2932 ({1} : Finset (ZMod 6841))) [(1,7), (2932,1), (1,9), (2932,6), (1,4), (1,10), (2932,5)] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have node1 : (insert 733 (insert 5131 ({1} : Finset (ZMod 6841)))) ⊆ R → False :=
    cut_bool hb cap (insert 733 (insert 5131 ({1} : Finset (ZMod 6841)))) [(733,1), (1,7), (733,9), (1,9), (733,4), (733,10)] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have node2 : (insert 2993 (insert 5131 ({1} : Finset (ZMod 6841)))) ⊆ R → False :=
    cut_bool hb cap (insert 2993 (insert 5131 ({1} : Finset (ZMod 6841)))) [(2993,1), (1,7), (2993,7), (2993,9), (1,9), (1,8)] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have node3 : (insert 4917 (insert 5131 ({1} : Finset (ZMod 6841)))) ⊆ R → False :=
    cut_bool hb cap (insert 4917 (insert 5131 ({1} : Finset (ZMod 6841)))) [(4917,1), (1,7), (4917,7), (4917,9), (1,9), (4917,4)] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have node4 : (insert 6499 (insert 5131 ({1} : Finset (ZMod 6841)))) ⊆ R → False :=
    cut_bool hb cap (insert 6499 (insert 5131 ({1} : Finset (ZMod 6841)))) [(6499,1), (1,7), (6499,7), (6499,9), (1,9), (6499,4)] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have node5 : (insert 6556 (insert 5131 ({1} : Finset (ZMod 6841)))) ⊆ R → False :=
    cut_bool hb cap (insert 6556 (insert 5131 ({1} : Finset (ZMod 6841)))) [(6556,1), (1,7), (6556,7), (6556,9), (1,9), (6556,4)] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have node6 : (insert 6651 (insert 5131 ({1} : Finset (ZMod 6841)))) ⊆ R → False :=
    cut_bool hb cap (insert 6651 (insert 5131 ({1} : Finset (ZMod 6841)))) [(6651,1), (1,7), (6651,7), (5131,9), (1,6), (6651,6)] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have node7 : (insert 6670 (insert 5131 ({1} : Finset (ZMod 6841)))) ⊆ R → False :=
    cut_bool hb cap (insert 6670 (insert 5131 ({1} : Finset (ZMod 6841)))) [(6670,1), (1,7), (6670,7), (6670,5), (6670,8), (1,8)] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have node8 : (insert 5131 ({1} : Finset (ZMod 6841))) ⊆ R → False :=
    fork hb (insert 5131 ({1} : Finset (ZMod 6841))) 5131 1 [733, 2993, 4917, 6499, 6556, 6651, 6670] (by decide) (by decide) (by decide +kernel) (List.forall_mem_cons.mpr ⟨node1, List.forall_mem_cons.mpr ⟨node2, List.forall_mem_cons.mpr ⟨node3, List.forall_mem_cons.mpr ⟨node4, List.forall_mem_cons.mpr ⟨node5, List.forall_mem_cons.mpr ⟨node6, List.forall_mem_cons.mpr ⟨node7, by simp⟩⟩⟩⟩⟩⟩⟩)
  have node9 : (insert 3831 (insert 5473 ({1} : Finset (ZMod 6841)))) ⊆ R → False :=
    cut_bool hb cap (insert 3831 (insert 5473 ({1} : Finset (ZMod 6841)))) [(3831,1), (1,7), (3831,7), (1,9), (3831,9), (5473,6)] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have node10 : (insert 4691 (insert 5473 ({1} : Finset (ZMod 6841)))) ⊆ R → False :=
    cut_bool hb cap (insert 4691 (insert 5473 ({1} : Finset (ZMod 6841)))) [(4691,1), (1,7), (1,9), (4691,9), (5473,6), (4691,4)] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have node11 : (insert 5336 (insert 5473 ({1} : Finset (ZMod 6841)))) ⊆ R → False :=
    cut_bool hb cap (insert 5336 (insert 5473 ({1} : Finset (ZMod 6841)))) [(5336,1), (1,7), (5336,7), (1,9), (5336,9), (5473,6)] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have node12 : (insert 6499 (insert 5473 ({1} : Finset (ZMod 6841)))) ⊆ R → False :=
    cut_bool hb cap (insert 6499 (insert 5473 ({1} : Finset (ZMod 6841)))) [(6499,1), (1,7), (6499,7), (1,9), (6499,9), (5473,6)] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have node13 : (insert 6613 (insert 5473 ({1} : Finset (ZMod 6841)))) ⊆ R → False :=
    cut_bool hb cap (insert 6613 (insert 5473 ({1} : Finset (ZMod 6841)))) [(6613,1), (1,7), (6613,7), (1,9), (6613,9), (6613,5)] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have node14 : (insert 6670 (insert 5473 ({1} : Finset (ZMod 6841)))) ⊆ R → False :=
    cut_bool hb cap (insert 6670 (insert 5473 ({1} : Finset (ZMod 6841)))) [(6670,1), (1,7), (6670,7), (1,9), (6670,9), (5473,6)] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have node15 : (insert 6689 (insert 5473 ({1} : Finset (ZMod 6841)))) ⊆ R → False :=
    cut_bool hb cap (insert 6689 (insert 5473 ({1} : Finset (ZMod 6841)))) [(6689,1), (1,7), (6689,7), (1,9), (5473,6), (6689,4)] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have node16 : (insert 5473 ({1} : Finset (ZMod 6841))) ⊆ R → False :=
    fork hb (insert 5473 ({1} : Finset (ZMod 6841))) 5473 1 [3831, 4691, 5336, 6499, 6613, 6670, 6689] (by decide) (by decide) (by decide +kernel) (List.forall_mem_cons.mpr ⟨node9, List.forall_mem_cons.mpr ⟨node10, List.forall_mem_cons.mpr ⟨node11, List.forall_mem_cons.mpr ⟨node12, List.forall_mem_cons.mpr ⟨node13, List.forall_mem_cons.mpr ⟨node14, List.forall_mem_cons.mpr ⟨node15, by simp⟩⟩⟩⟩⟩⟩⟩)
  have node17 : (insert 5701 ({1} : Finset (ZMod 6841))) ⊆ R → False :=
    cut_bool hb cap (insert 5701 ({1} : Finset (ZMod 6841))) [(5701,1), (1,7), (1,9), (1,4), (1,10), (5701,5), (5701,8)] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have node18 : (insert 5986 ({1} : Finset (ZMod 6841))) ⊆ R → False :=
    cut_bool hb cap (insert 5986 ({1} : Finset (ZMod 6841))) [(5986,1), (1,7), (1,8), (1,6), (5986,9), (5986,4), (5986,10)] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have node19 : (insert 6081 ({1} : Finset (ZMod 6841))) ⊆ R → False :=
    cut_bool hb cap (insert 6081 ({1} : Finset (ZMod 6841))) [(6081,1), (1,7), (1,9), (6081,6), (1,5), (1,8), (6081,10)] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have node20 : (insert 6157 ({1} : Finset (ZMod 6841))) ⊆ R → False :=
    cut_bool hb cap (insert 6157 ({1} : Finset (ZMod 6841))) [(6157,1), (1,7), (1,9), (6157,6), (1,10), (6157,5), (6157,8)] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have node21 : ({1} : Finset (ZMod 6841)) ⊆ R → False :=
    fork hb ({1} : Finset (ZMod 6841)) 1 1 [2932, 5131, 5473, 5701, 5986, 6081, 6157] (by decide) (by decide) (by decide +kernel) (List.forall_mem_cons.mpr ⟨node0, List.forall_mem_cons.mpr ⟨node8, List.forall_mem_cons.mpr ⟨node16, List.forall_mem_cons.mpr ⟨node17, List.forall_mem_cons.mpr ⟨node18, List.forall_mem_cons.mpr ⟨node19, List.forall_mem_cons.mpr ⟨node20, by simp⟩⟩⟩⟩⟩⟩⟩)
  exact node21 (Finset.singleton_subset_iff.mpr one)
theorem no_blocked_1017 (R : Finset (ZMod 6841)) (nz : ∃ r ∈ R, r ≠ 0)
    (cap : R.card ≤ 8) : ¬ Blocked digits1017 R := by
  intro bad
  obtain ⟨r,hr,ne⟩ := nz
  obtain ⟨S,h1,hc,hs⟩ := normalize hr ne bad
  exact reject1017 S (hits_of_blocked (by decide +kernel) hs) (hc.trans cap) h1
end SparseChecking
