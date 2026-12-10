import ArithmeticTree

namespace MatchingArithmetic

private theorem split_word (d : ℕ) (ds xs : List ℕ) (h : ∀ a ∈ xs, a ∈ d::ds) :
    ∃ c : ℕ, ∃ ys : List ℕ, xs.length = c + ys.length ∧ xs.prod = d^c * ys.prod ∧
      ∀ a ∈ ys, a ∈ ds := by
  induction xs with
  | nil => exact ⟨0,[],by simp,by simp,by simp⟩
  | cons a as ih =>
    obtain ⟨c,ys,hl,hp,hys⟩ := ih (fun z hz => h z (List.mem_cons_of_mem _ hz))
    by_cases he : a = d
    · subst a
      exact ⟨c+1,ys,by simp [hl]; omega,by simp [hp,pow_succ]; ac_rfl,hys⟩
    · refine ⟨c,a::ys,by simp [hl]; omega,by simp [hp]; ac_rfl,?_⟩
      intro z hz
      obtain rfl | hz := List.mem_cons.mp hz
      · exact (List.mem_cons.mp (h z (by simp))).resolve_left he
      · exact hys z hz

theorem dist_dvd_branch {pivot : ℕ} (ds : List ℕ) (spare used product : ℕ)
    (xs : List ℕ) (h : ∀ a ∈ xs, a ∈ ds) (cap : xs.length ≤ spare)
    (lower : 2 ≤ used + xs.length) :
    Nat.dist (pivot^(used+xs.length)) (product*xs.prod) ∣ branch pivot ds spare used product := by
  induction ds generalizing spare used product xs with
  | nil =>
    have hx : xs=[] := List.eq_nil_iff_forall_not_mem.mpr (fun a ha => by simpa using h a ha)
    subst xs
    simp [branch,show 2 ≤ used by simpa using lower]
  | cons d ds ih =>
    obtain ⟨c,ys,hl,hprod,hys⟩ := split_word d ds xs h
    have atChild := ih (spare-c) (used+c) (product*d^c) ys hys (by omega) (by omega)
    rw [hl,hprod,← Nat.add_assoc,← Nat.mul_assoc]
    apply atChild.trans
    apply List.dvd_prod
    exact List.mem_map.mpr ⟨c,List.mem_range.mpr (by omega),rfl⟩

theorem modEq_dvd_dist {p a b : ℕ} (h : a ≡ b [MOD p]) : p ∣ Nat.dist a b := by
  rcases le_total a b with hab | hba
  · simpa [Nat.dist, Nat.sub_eq_zero_of_le hab] using (Nat.modEq_iff_dvd' hab).mp h
  · simpa [Nat.dist, Nat.sub_eq_zero_of_le hba] using (Nat.modEq_iff_dvd' hba).mp h.symm

def AllPivots (p : ℕ) (J : Finset ℕ) : Prop :=
  ∀ d ∈ J, ∃ l : ℕ, 2 ≤ l ∧ l ≤ J.card ∧ ∃ f : Fin l → J.erase d,
    d^l ≡ (∏ i, (f i).val) [MOD p]

theorem dvd_column {p d : ℕ} {J : Finset ℕ} {ds : List ℕ} (hd : d ∈ J)
    (cover : J ⊆ ds.toFinset) (pivots : AllPivots p J) :
    p ∣ column ds ds.length d := by
  obtain ⟨l,hl,hu,f,hmod⟩ := pivots d hd
  let xs := List.ofFn (fun i => (f i).val)
  have hlen : xs.length = l := List.length_ofFn
  have hprod : xs.prod = ∏ i, (f i).val := by simp [xs,List.prod_ofFn]
  have hcols : J.card ≤ ds.length := (Finset.card_le_card cover).trans (List.toFinset_card_le ds)
  have inhab (a : ℕ) (ha : a ∈ xs) : a ∈ ds.erase d := by
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp ha
    refine (List.mem_erase_of_ne (Finset.ne_of_mem_erase (f i).property)).mpr ?_
    exact List.mem_toFinset.mp (cover (Finset.mem_of_mem_erase (f i).property))
  have hs := dist_dvd_branch (pivot := d) (ds.erase d) ds.length 0 1 xs inhab
    (by omega) (by omega)
  apply (modEq_dvd_dist hmod).trans
  simpa [column,hlen,hprod] using hs

theorem dvd_common {p : ℕ} {J : Finset ℕ} {ds : List ℕ}
    (cover : J ⊆ ds.toFinset) (pivots : AllPivots p J) (chosen : List ℕ)
    (belongs : ∀ d ∈ chosen, d ∈ J) : p ∣ common ds chosen := by
  induction chosen with
  | nil => exact dvd_zero _
  | cons d ts ih =>
    exact Nat.dvd_gcd (dvd_column (belongs d (by simp)) cover pivots)
      (ih (fun z hz => belongs z (List.mem_cons_of_mem d hz)))

abbrev Box := List ℕ × List ℕ

def Fits (J : Finset ℕ) (b : Box) : Prop := J ⊆ b.1.toFinset ∧ b.2.toFinset ⊆ J

instance (J : Finset ℕ) (b : Box) : Decidable (Fits J b) := by unfold Fits; infer_instance

def Certified (b : Box) : Prop := ∀ (p : ℕ) (J : Finset ℕ),
  p.Prime → AllPivots p J → Fits J b → p ≤ 6841

def primePowers (fs : List (ℕ × ℕ)) : ℕ := (fs.map (fun q => q.1^q.2)).prod

private theorem bound_of_factors {p : ℕ} (hp : p.Prime) (fs : List (ℕ × ℕ))
    (bounds : ∀ f ∈ fs, 0 < f.1 ∧ f.1 ≤ 6841) (h : p ∣ primePowers fs) : p ≤ 6841 := by
  induction fs with
  | nil => exact (hp.not_dvd_one (by simpa [primePowers] using h)).elim
  | cons x xs ih =>
    change p ∣ x.1^x.2 * primePowers xs at h
    obtain hl | hr := hp.dvd_mul.mp h
    · have hx := bounds x (by simp)
      exact (Nat.le_of_dvd hx.1 (hp.dvd_of_dvd_pow hl)).trans hx.2
    · exact ih (fun q hq => bounds q (List.mem_cons_of_mem _ hq)) hr

theorem certify (ds ps : List ℕ) (fs : List (ℕ × ℕ))
    (bounds : ∀ f ∈ fs, 0 < f.1 ∧ f.1 ≤ 6841)
    (numeric : common ds ps = primePowers fs) : Certified (ds,ps) := by
  intro p J hp pivots hfit
  apply bound_of_factors hp fs bounds
  rw [← numeric]
  exact dvd_common hfit.1 pivots ps (fun d hd => hfit.2 (List.mem_toFinset.mpr hd))

end MatchingArithmetic
