import OMAStatements.S_oeis_a015134

namespace A015134.Wss

open OMA.S_oeis_a015134 Function

def zstep (n : ℕ) (v : ZMod n × ZMod n) : ZMod n × ZMod n :=
  (v.2, v.1 + v.2)

private theorem zstep_inj (n : ℕ) : Injective (zstep n) := by
  rintro ⟨a,b⟩ ⟨c,d⟩ h
  simp only [zstep, Prod.mk.injEq] at h ⊢
  exact ⟨add_right_cancel (h.2.trans (by rw [h.1])), h.1⟩

private theorem zstep_formula (n t : ℕ) (u v : ZMod n) :
    (zstep n)^[t] (u,v) =
    (((Nat.fib (t+1) : ZMod n) - Nat.fib t) * u + Nat.fib t * v,
      Nat.fib t * u + Nat.fib (t+1) * v) := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [iterate_succ_apply', ih, show t.succ+1=t+2 by omega, Nat.fib_add_two, Nat.cast_add]
    apply Prod.ext <;> dsimp [zstep] <;> ring

theorem zperiodic_iff (n t : ℕ) :
    IsPeriodicPt (zstep n) t (0,1) ↔
    Nat.fib t % n = 0 ∧ Nat.fib (t+1) % n = 1 % n := by
  change (zstep n)^[t] (0,1) = _ ↔ _
  rw [zstep_formula]
  simp only [mul_zero, mul_one, zero_add, Prod.mk.injEq]
  simpa only [Nat.cast_zero, Nat.cast_one, Nat.zero_mod] using
    (and_congr (ZMod.natCast_eq_natCast_iff' (Nat.fib t) 0 n)
      (ZMod.natCast_eq_natCast_iff' (Nat.fib (t+1)) 1 n))

theorem pisano_eq_min {n : ℕ} (hn : 0<n) :
    pisano n = minimalPeriod (zstep n) (0,1) := by
  let : NeZero n := ⟨hn.ne'⟩
  have hp := minimalPeriod_pos_of_mem_periodicPts ((zstep_inj n).mem_periodicPts (0,1))
  have h := (zperiodic_iff n _).mp (isPeriodicPt_minimalPeriod (zstep n) (0,1))
  let s := {t : ℕ | 0 < t ∧ Nat.fib t % n = 0 ∧ Nat.fib (t+1) % n = 1 % n}
  have hm : minimalPeriod (zstep n) (0,1) ∈ s := ⟨hp,h⟩
  have hs := Nat.sInf_mem (show s.Nonempty from ⟨_,hm⟩)
  apply Nat.le_antisymm (Nat.sInf_le hm)
  exact IsPeriodicPt.minimalPeriod_le hs.1 ((zperiodic_iff _ _).mpr hs.2)

theorem pisano_bounds {n : ℕ} (hn : 0<n) : 0 < pisano n ∧ pisano n ≤ n*n := by
  let : NeZero n := ⟨hn.ne'⟩
  rw [pisano_eq_min hn]
  exact ⟨minimalPeriod_pos_of_mem_periodicPts ((zstep_inj n).mem_periodicPts (0,1)),
    by simpa using (minimalPeriod_le_card (f := zstep n) (x := (0,1)))⟩

private def castPair (n : ℕ) (v : ℕ × ℕ) : ZMod n × ZMod n := (v.1,v.2)

private theorem iter_cast (n t : ℕ) (v : ℕ × ℕ) :
    castPair n ((step n)^[t] v) = (zstep n)^[t] (castPair n v) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [iterate_succ_apply', iterate_succ_apply', ← ih]
    simp [castPair, zstep, step, ZMod.natCast_mod]

private theorem iter_lt {n : ℕ} (hn : 0<n) (t : ℕ) (v : ℕ × ℕ)
    (h : v.1 < n ∧ v.2 < n) :
    ((step n)^[t] v).1 < n ∧ ((step n)^[t] v).2 < n := by
  induction t with
  | zero => exact h
  | succ t ih =>
    rw [iterate_succ_apply']
    exact ⟨ih.2, Nat.mod_lt _ hn⟩

theorem step_period {n : ℕ} (hn : 0<n) (v : ℕ × ℕ) (hv : v.1<n ∧ v.2<n) :
    IsPeriodicPt (step n) (pisano n) v := by
  have h0 : IsPeriodicPt (zstep n) (pisano n) (0,1) := by
    rw [pisano_eq_min hn]
    exact isPeriodicPt_minimalPeriod _ _
  change (zstep n)^[pisano n] (0,1) = _ at h0
  rw [zstep_formula] at h0
  simp only [mul_zero, mul_one, zero_add, Prod.mk.injEq] at h0
  have hcast : castPair n ((step n)^[pisano n] v) = castPair n v := by
    rw [iter_cast]
    rcases v with ⟨x,y⟩
    simp [castPair, zstep_formula, h0.1, h0.2]
  have hi := iter_lt hn (pisano n) v hv
  change (step n)^[pisano n] v = v
  apply Prod.ext
  · have he := (ZMod.natCast_eq_natCast_iff _ _ n).mp (congrArg Prod.fst hcast)
    simpa [Nat.ModEq, Nat.mod_eq_of_lt hi.1, Nat.mod_eq_of_lt hv.1] using he
  · have he := (ZMod.natCast_eq_natCast_iff _ _ n).mp (congrArg Prod.snd hcast)
    simpa [Nat.ModEq, Nat.mod_eq_of_lt hi.2, Nat.mod_eq_of_lt hv.2] using he

theorem orbit_count_bound {n : ℕ} (hn : 0<n) : n*n ≤ a n * pisano n := by
  let xs := Finset.range n ×ˢ Finset.range n
  let os := xs.image (orbit n)
  have hc : xs ⊆ os.biUnion id := by
    intro v hv
    apply Finset.mem_biUnion.mpr
    refine ⟨orbit n v, Finset.mem_image_of_mem _ hv, ?_⟩
    exact Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (Nat.mul_pos hn hn), rfl⟩
  have ho (s : Finset (ℕ × ℕ)) (hs : s ∈ os) : s.card ≤ pisano n := by
    obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hs
    have hlt : v.1 < n ∧ v.2 < n := by simpa [xs] using hv
    have hper := step_period hn v hlt
    have hsub : orbit n v ⊆ (Finset.range (pisano n)).image (fun k => (step n)^[k] v) := by
      intro x hx
      obtain ⟨k,_,rfl⟩ := Finset.mem_image.mp hx
      exact Finset.mem_image.mpr ⟨k % pisano n, Finset.mem_range.mpr
        (Nat.mod_lt _ (pisano_bounds hn).1), hper.iterate_mod_apply k⟩
    exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans_eq (Finset.card_range _))
  have h := (Finset.card_le_card hc).trans
    (Finset.card_biUnion_le_card_mul os id (pisano n) ho)
  simpa [xs,os,a] using h

theorem bartell2024_excludes_wall_sun_sun (h : Bartell2024) {p : ℕ}
    (hp : p.Prime) (hp3 : 3 ≤ p) (hp5 : p ≠ 5) : pisano (p^2) ≠ pisano p := by
  intro heq
  have hsize := orbit_count_bound (n := p^2) (by positivity)
  rw [heq] at hsize
  have hdb := pisano_bounds hp.pos
  have hd : (0 : ℚ) < pisano p := by exact_mod_cast hdb.1
  have hupper : (pisano p : ℚ) ≤ p*p := by exact_mod_cast hdb.2
  have hlower : ((p : ℚ)^2)^2 ≤ a (p^2) * (pisano p : ℚ) := by
    exact_mod_cast (show (p^2)^2 ≤ a (p^2)*pisano p by simpa [pow_two] using hsize)
  obtain ⟨_,_,_,_,_,_,hregular,hspecial⟩ := h
  have form : (a (p^2) : ℚ) * pisano p ≤
      pisano p + (p+1)*((p : ℚ)^2-1) + 2*(p-1) := by
    by_cases hi : InA053032 p
    · have hc := hspecial p 2 hi
      push_cast at hc
      rw [hc, add_mul, div_mul_cancel₀ _ hd.ne']
      simp [add_assoc]
    · have hc := hregular p 2 hp hi hp5
      rw [hc, add_mul, div_mul_cancel₀ _ hd.ne']
      have : (1 : ℚ) ≤ p := by exact_mod_cast hp.one_le
      linarith
  have h3 : (3 : ℚ) ≤ p := by exact_mod_cast hp3
  nlinarith [mul_nonneg (sub_nonneg.mpr h3) (sq_nonneg (p : ℚ)),
    mul_nonneg (sub_nonneg.mpr h3) (pow_nonneg (show (0:ℚ) ≤ p by positivity) 3)]

end A015134.Wss

