import Mathlib

namespace SparseMatching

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
end SparseMatching
