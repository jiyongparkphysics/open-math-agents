import FiveCountCore
import OMAStatements.S_oeis_a015134

open Function Finset OMA.S_oeis_a015134
namespace FiveCount

private def zstep (n : ℕ) (z : ZMod n × ZMod n) : ZMod n × ZMod n :=
  (z.2, z.1 + z.2)

private def rep (n : ℕ) [NeZero n] : (ZMod n × ZMod n) ↪ (ℕ × ℕ) :=
  ⟨fun z => (z.1.val, z.2.val), fun _ _ h =>
    Prod.ext (ZMod.val_injective n (congrArg Prod.fst h))
      (ZMod.val_injective n (congrArg Prod.snd h))⟩

private theorem rep_iter (n : ℕ) [NeZero n] (x : ZMod n × ZMod n) (i : ℕ) :
    rep n ((zstep n)^[i] x) = (step n)^[i] (rep n x) := by
  have h : Semiconj (rep n) (zstep n) (step n) := fun y => Prod.ext rfl (ZMod.val_add y.1 y.2)
  exact h.iterate_right i x

private theorem zstep_inj (n : ℕ) : Injective (zstep n) := by
  intro x y h
  have h₂ : x.2 = y.2 := congrArg Prod.fst h
  have hs : x.1+x.2=y.1+y.2 := congrArg Prod.snd h
  exact Prod.ext (add_right_cancel (hs.trans (congrArg (y.1+·) h₂.symm))) h₂

private theorem rep_orbit (n : ℕ) [NeZero n] (x : ZMod n × ZMod n) :
    orbit n (rep n x) = (cycleSet (zstep n) x).map (rep n) := by
  classical
  have hper : x ∈ periodicPts (zstep n) := by
    rw [injective_iff_periodicPts_eq_univ.mp (zstep_inj n)]; trivial
  have hpos := minimalPeriod_pos_of_mem_periodicPts hper
  have hle : minimalPeriod (zstep n) x ≤ n*n := by
    simpa using (minimalPeriod_le_card (f := zstep n) (x := x))
  ext y
  constructor
  · rintro hy
    obtain ⟨i,_,rfl⟩ := mem_image.mp hy
    refine mem_map.mpr ⟨(zstep n)^[i] x, ?_, rep_iter n x i⟩
    exact mem_image.mpr ⟨i % minimalPeriod (zstep n) x, mem_range.mpr (Nat.mod_lt _ hpos),
      iterate_mod_minimalPeriod_eq⟩
  · rintro hy
    obtain ⟨_,hz,rfl⟩ := mem_map.mp hy
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hz
    exact mem_image.mpr ⟨i, mem_range.mpr ((mem_range.mp hi).trans_le hle), (rep_iter n x i).symm⟩

theorem a_eq_sum_inverse_period (n : ℕ) [NeZero n] :
    (a n : ℚ) = ∑ z : ZMod n × ZMod n, (1:ℚ) /
      minimalPeriod (fun v : ZMod n × ZMod n => (v.2,v.1+v.2)) z := by
  classical
  have grid : range n ×ˢ range n = univ.map (rep n) := by
    ext ⟨i,j⟩
    simp only [mem_product, mem_range, mem_map, mem_univ, true_and]
    constructor
    · rintro ⟨hi,hj⟩
      refine ⟨((i:ZMod n),(j:ZMod n)), Prod.ext ?_ ?_⟩
      · exact (ZMod.val_natCast n i).trans (Nat.mod_eq_of_lt hi)
      · exact (ZMod.val_natCast n j).trans (Nat.mod_eq_of_lt hj)
    · rintro ⟨x,h⟩
      have hi : x.1.val = i := congrArg Prod.fst h
      have hj : x.2.val = j := congrArg Prod.snd h
      exact ⟨hi ▸ x.1.val_lt, hj ▸ x.2.val_lt⟩
  have img : ((univ.map (rep n)).image (orbit n)) =
      (univ.image (cycleSet (zstep n))).image (fun c => c.map (rep n)) := by
    rw [map_eq_image, image_image, image_image]
    exact image_congr (fun x _ => rep_orbit n x)
  rw [a, grid, img, card_image_of_injective _ (Finset.map_injective _)]
  exact cycleSet_weight _ (zstep_inj n)

end FiveCount