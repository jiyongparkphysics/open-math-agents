import OMAReductions.R_oeis_a383586_R1

/-
If the total exceeds 39, 86, or 204 respectively, some four-vessel state
cannot be emptied within three, four, or five pours. Explicit witnesses
cover the small totals, and affine families handle all larger totals.
For any move budget, a separate construction with widely spaced starting
values gives a uniform upper cutoff for the remaining searches.

Source problem: https://oeis.org/A383586
For the generalized pouring problem see Jäger and Lehtilä, arXiv:2504.03039.
-/

namespace VesselFinite
open OMA.S_oeis_a383586

private theorem reflected
    (separated : ℕ → ℕ → ℕ → ℕ → Bool)
    (escapes : ℕ → ℕ → ℕ → ℕ → ℕ → Bool)
    (sepEq : ∀ w x y z, separated w x y z = decide (0 < w ∧ 0 < x ∧ 0 < y ∧ 0 < z ∧ w ≠ x ∧ w ≠ y ∧ w ≠ z ∧ x ≠ y ∧ x ≠ z ∧ y ≠ z))
    (baseEq : ∀ w x y z, escapes 0 w x y z = separated w x y z)
    (oneEq : ∀ w x y z, escapes 1 w x y z = separated w x y z)
    (stepEq : ∀ d w x y z, escapes (d+2) w x y z =
        (separated w x y z && (
      (if w ≤ x then (escapes (d+1)) (2 * w) (x - w) y z
       else (escapes (d+1)) (w - x) (2 * x) y z) && (
      (if w ≤ y then (escapes (d+1)) (2 * w) x (y - w) z
       else (escapes (d+1)) (w - y) x (2 * y) z) && (
      (if w ≤ z then (escapes (d+1)) (2 * w) x y (z - w)
       else (escapes (d+1)) (w - z) x y (2 * z)) && (
      (if x ≤ y then (escapes (d+1)) w (2 * x) (y - x) z
       else (escapes (d+1)) w (x - y) (2 * y) z) && (
      (if x ≤ z then (escapes (d+1)) w (2 * x) y (z - x)
       else (escapes (d+1)) w (x - z) y (2 * z)) && (
      (if y ≤ z then (escapes (d+1)) w x (2 * y) (z - y)
       else (escapes (d+1)) w x (y - z) (2 * z)))))))))) :
    ∀ d w x y z, escapes d w x y z = true → ¬canEmptyWithin d ![w,x,y,z] := by
  have positive {w x y z : ℕ} (h : separated w x y z = true)
      (i : Fin 4) : 0 < ![w,x,y,z] i := by
    simp only [sepEq, decide_eq_true_eq] at h
    clear sepEq baseEq oneEq stepEq
    fin_cases i <;> simp_all

  have different {w x y z : ℕ} (h : separated w x y z = true) :
      Function.Injective ![w,x,y,z] := by
    simp only [sepEq, decide_eq_true_eq] at h
    clear sepEq baseEq oneEq stepEq
    clear positive
    intro i j he
    fin_cases i <;> fin_cases j <;> simp_all

  intro d
  induction d with
  | zero =>
    intro w x y z ok ⟨i,hi⟩
    rw [baseEq] at ok
    exact (positive ok i).ne' hi
  | succ d ih =>
    cases d with
    | zero =>
      intro w x y z ok h
      rw [oneEq] at ok
      rcases h with ⟨i,hi⟩ | ⟨b, ⟨i,j,hij,hle,rfl⟩, k, hk⟩
      · exact (positive ok i).ne' hi
      · by_cases hkj : k = j
        · subst k
          rw [Function.update_self] at hk
          exact hij (different ok (Nat.le_antisymm hle (Nat.sub_eq_zero_iff_le.mp hk)))
        · rw [Function.update_of_ne hkj] at hk
          by_cases hki : k = i
          · subst k
            rw [Function.update_self] at hk
            have := positive ok i
            omega
          · rw [Function.update_of_ne hki] at hk
            exact (positive ok k).ne' hk
    | succ d =>
      intro w x y z ok h
      simp only [stepEq, Bool.and_eq_true] at ok
      obtain ⟨good,h01,h02,h03,h12,h13,h23⟩ := ok
      rcases h with ⟨i,hi⟩ | ⟨b, ⟨i,j,hij,hle,rfl⟩, hb⟩
      · exact (positive good i).ne' hi
      · fin_cases i <;> fin_cases j
        · exact hij rfl
        · change w ≤ x at hle
          rw [if_pos hle] at h01
          apply ih _ _ _ _ h01
          convert hb using 2
          ext k
          fin_cases k <;> rfl
        · change w ≤ y at hle
          rw [if_pos hle] at h02
          apply ih _ _ _ _ h02
          convert hb using 2
          ext k
          fin_cases k <;> rfl
        · change w ≤ z at hle
          rw [if_pos hle] at h03
          apply ih _ _ _ _ h03
          convert hb using 2
          ext k
          fin_cases k <;> rfl
        · change x ≤ w at hle
          have notLe : ¬ w ≤ x := by
            intro h
            apply hij
            exact different good (Nat.le_antisymm hle h)
          rw [if_neg notLe] at h01
          apply ih _ _ _ _ h01
          convert hb using 2
          ext k
          fin_cases k <;> rfl
        · exact hij rfl
        · change x ≤ y at hle
          rw [if_pos hle] at h12
          apply ih _ _ _ _ h12
          convert hb using 2
          ext k
          fin_cases k <;> rfl
        · change x ≤ z at hle
          rw [if_pos hle] at h13
          apply ih _ _ _ _ h13
          convert hb using 2
          ext k
          fin_cases k <;> rfl
        · change y ≤ w at hle
          have notLe : ¬ w ≤ y := by
            intro h
            apply hij
            exact different good (Nat.le_antisymm hle h)
          rw [if_neg notLe] at h02
          apply ih _ _ _ _ h02
          convert hb using 2
          ext k
          fin_cases k <;> rfl
        · change y ≤ x at hle
          have notLe : ¬ x ≤ y := by
            intro h
            apply hij
            exact different good (Nat.le_antisymm hle h)
          rw [if_neg notLe] at h12
          apply ih _ _ _ _ h12
          convert hb using 2
          ext k
          fin_cases k <;> rfl
        · exact hij rfl
        · change y ≤ z at hle
          rw [if_pos hle] at h23
          apply ih _ _ _ _ h23
          convert hb using 2
          ext k
          fin_cases k <;> rfl
        · change z ≤ w at hle
          have notLe : ¬ w ≤ z := by
            intro h
            apply hij
            exact different good (Nat.le_antisymm hle h)
          rw [if_neg notLe] at h03
          apply ih _ _ _ _ h03
          convert hb using 2
          ext k
          fin_cases k <;> rfl
        · change z ≤ x at hle
          have notLe : ¬ x ≤ z := by
            intro h
            apply hij
            exact different good (Nat.le_antisymm hle h)
          rw [if_neg notLe] at h13
          apply ih _ _ _ _ h13
          convert hb using 2
          ext k
          fin_cases k <;> rfl
        · change z ≤ y at hle
          have notLe : ¬ y ≤ z := by
            intro h
            apply hij
            exact different good (Nat.le_antisymm hle h)
          rw [if_neg notLe] at h23
          apply ih _ _ _ _ h23
          convert hb using 2
          ext k
          fin_cases k <;> rfl
        · exact hij rfl


private theorem states_certified
    (escapes : ℕ → ℕ → ℕ → ℕ → ℕ → Bool)
    (hsound : ∀ d w x y z, escapes d w x y z = true → ¬canEmptyWithin d ![w,x,y,z])
    {d s : ℕ} {t : ℕ × ℕ × ℕ}
    (h : (decide (t.1+t.2.1+t.2.2 ≤ s) &&
      escapes d t.1 t.2.1 t.2.2 (s - (t.1+t.2.1+t.2.2))) = true) :
    ¬ diameterAtMost s d := by
  rcases t with ⟨x,y,z⟩
  simp only [Bool.and_eq_true] at h
  have hle := of_decide_eq_true h.1
  intro hbound
  apply hsound d _ _ _ _ h.2
  apply hbound
  change (∑ i : Fin 4, ![x,y,z,s-(x+y+z)] i) = s
  simp [Fin.sum_univ_four]
  omega

private theorem assemble3 (test : ℕ → Bool)
    (sound : ∀ s, test s = true → ¬ diameterAtMost s 3)
    (block3_40 : ∀ i : Fin 12, test (40+i.val) = true)
    (block3_52 : ∀ i : Fin 12, test (52+i.val) = true)
    (block3_64 : ∀ i : Fin 12, test (64+i.val) = true)
    (block3_76 : ∀ i : Fin 12, test (76+i.val) = true)
    (block3_88 : ∀ i : Fin 12, test (88+i.val) = true)
    (block3_100 : ∀ i : Fin 12, test (100+i.val) = true)
    (block3_112 : ∀ i : Fin 8, test (112+i.val) = true)
    (s : ℕ) (lo : 40 ≤ s) (hi : s ≤ 119) : ¬ diameterAtMost s 3 := by
  apply sound
  by_cases h76 : s < 76
  · by_cases h52 : s < 52
    · have h : s = 40+(s-40) := by omega
      rw [h]
      exact block3_40 ⟨s-40, by omega⟩
    · by_cases h64 : s < 64
      · have h : s = 52+(s-52) := by omega
        rw [h]
        exact block3_52 ⟨s-52, by omega⟩
      · have h : s = 64+(s-64) := by omega
        rw [h]
        exact block3_64 ⟨s-64, by omega⟩
  · by_cases h100 : s < 100
    · by_cases h88 : s < 88
      · have h : s = 76+(s-76) := by omega
        rw [h]
        exact block3_76 ⟨s-76, by omega⟩
      · have h : s = 88+(s-88) := by omega
        rw [h]
        exact block3_88 ⟨s-88, by omega⟩
    · by_cases h112 : s < 112
      · have h : s = 100+(s-100) := by omega
        rw [h]
        exact block3_100 ⟨s-100, by omega⟩
      · have h : s = 112+(s-112) := by omega
        rw [h]
        exact block3_112 ⟨s-112, by omega⟩

private theorem assemble4 (test : ℕ → Bool)
    (sound : ∀ s, test s = true → ¬ diameterAtMost s 4)
    (block4_87 : ∀ i : Fin 12, test (87+i.val) = true)
    (block4_99 : ∀ i : Fin 12, test (99+i.val) = true)
    (block4_111 : ∀ i : Fin 12, test (111+i.val) = true)
    (block4_123 : ∀ i : Fin 12, test (123+i.val) = true)
    (block4_135 : ∀ i : Fin 12, test (135+i.val) = true)
    (block4_147 : ∀ i : Fin 12, test (147+i.val) = true)
    (block4_159 : ∀ i : Fin 12, test (159+i.val) = true)
    (block4_171 : ∀ i : Fin 12, test (171+i.val) = true)
    (block4_183 : ∀ i : Fin 12, test (183+i.val) = true)
    (block4_195 : ∀ i : Fin 12, test (195+i.val) = true)
    (block4_207 : ∀ i : Fin 12, test (207+i.val) = true)
    (block4_219 : ∀ i : Fin 12, test (219+i.val) = true)
    (block4_231 : ∀ i : Fin 12, test (231+i.val) = true)
    (block4_243 : ∀ i : Fin 12, test (243+i.val) = true)
    (block4_255 : ∀ i : Fin 12, test (255+i.val) = true)
    (block4_267 : ∀ i : Fin 12, test (267+i.val) = true)
    (block4_279 : ∀ i : Fin 12, test (279+i.val) = true)
    (block4_291 : ∀ i : Fin 12, test (291+i.val) = true)
    (block4_303 : ∀ i : Fin 12, test (303+i.val) = true)
    (block4_315 : ∀ i : Fin 8, test (315+i.val) = true)
    (s : ℕ) (lo : 87 ≤ s) (hi : s ≤ 322) : ¬ diameterAtMost s 4 := by
  apply sound
  by_cases h207 : s < 207
  · by_cases h147 : s < 147
    · by_cases h111 : s < 111
      · by_cases h99 : s < 99
        · have h : s = 87+(s-87) := by omega
          rw [h]
          exact block4_87 ⟨s-87, by omega⟩
        · have h : s = 99+(s-99) := by omega
          rw [h]
          exact block4_99 ⟨s-99, by omega⟩
      · by_cases h123 : s < 123
        · have h : s = 111+(s-111) := by omega
          rw [h]
          exact block4_111 ⟨s-111, by omega⟩
        · by_cases h135 : s < 135
          · have h : s = 123+(s-123) := by omega
            rw [h]
            exact block4_123 ⟨s-123, by omega⟩
          · have h : s = 135+(s-135) := by omega
            rw [h]
            exact block4_135 ⟨s-135, by omega⟩
    · by_cases h171 : s < 171
      · by_cases h159 : s < 159
        · have h : s = 147+(s-147) := by omega
          rw [h]
          exact block4_147 ⟨s-147, by omega⟩
        · have h : s = 159+(s-159) := by omega
          rw [h]
          exact block4_159 ⟨s-159, by omega⟩
      · by_cases h183 : s < 183
        · have h : s = 171+(s-171) := by omega
          rw [h]
          exact block4_171 ⟨s-171, by omega⟩
        · by_cases h195 : s < 195
          · have h : s = 183+(s-183) := by omega
            rw [h]
            exact block4_183 ⟨s-183, by omega⟩
          · have h : s = 195+(s-195) := by omega
            rw [h]
            exact block4_195 ⟨s-195, by omega⟩
  · by_cases h267 : s < 267
    · by_cases h231 : s < 231
      · by_cases h219 : s < 219
        · have h : s = 207+(s-207) := by omega
          rw [h]
          exact block4_207 ⟨s-207, by omega⟩
        · have h : s = 219+(s-219) := by omega
          rw [h]
          exact block4_219 ⟨s-219, by omega⟩
      · by_cases h243 : s < 243
        · have h : s = 231+(s-231) := by omega
          rw [h]
          exact block4_231 ⟨s-231, by omega⟩
        · by_cases h255 : s < 255
          · have h : s = 243+(s-243) := by omega
            rw [h]
            exact block4_243 ⟨s-243, by omega⟩
          · have h : s = 255+(s-255) := by omega
            rw [h]
            exact block4_255 ⟨s-255, by omega⟩
    · by_cases h291 : s < 291
      · by_cases h279 : s < 279
        · have h : s = 267+(s-267) := by omega
          rw [h]
          exact block4_267 ⟨s-267, by omega⟩
        · have h : s = 279+(s-279) := by omega
          rw [h]
          exact block4_279 ⟨s-279, by omega⟩
      · by_cases h303 : s < 303
        · have h : s = 291+(s-291) := by omega
          rw [h]
          exact block4_291 ⟨s-291, by omega⟩
        · by_cases h315 : s < 315
          · have h : s = 303+(s-303) := by omega
            rw [h]
            exact block4_303 ⟨s-303, by omega⟩
          · have h : s = 315+(s-315) := by omega
            rw [h]
            exact block4_315 ⟨s-315, by omega⟩

/- Explicit four-vessel states whose first 3 and 4 moves cannot empty a vessel. -/
set_option maxRecDepth 8192 in
set_option maxHeartbeats 24000000 in
theorem finite_certificates34 :
    (∀ s : ℕ, 40 ≤ s → s ≤ 119 → ¬ diameterAtMost s 3) ∧
    (∀ s : ℕ, 87 ≤ s → s ≤ 322 → ¬ diameterAtMost s 4) := by
  let separated (w x y z : ℕ) : Bool :=
    decide (0 < w ∧ 0 < x ∧ 0 < y ∧ 0 < z ∧ w ≠ x ∧ w ≠ y ∧ w ≠ z ∧ x ≠ y ∧ x ≠ z ∧ y ≠ z)

  let branches (prev : ℕ → ℕ → ℕ → ℕ → Bool) (w x y z : ℕ) : Bool :=
    separated w x y z && (
      (if w ≤ x then prev (2 * w) (x - w) y z
       else prev (w - x) (2 * x) y z) && (
      (if w ≤ y then prev (2 * w) x (y - w) z
       else prev (w - y) x (2 * y) z) && (
      (if w ≤ z then prev (2 * w) x y (z - w)
       else prev (w - z) x y (2 * z)) && (
      (if x ≤ y then prev w (2 * x) (y - x) z
       else prev w (x - y) (2 * y) z) && (
      (if x ≤ z then prev w (2 * x) y (z - x)
       else prev w (x - z) y (2 * z)) && (
      (if y ≤ z then prev w x (2 * y) (z - y)
       else prev w x (y - z) (2 * z))))))))

  let escapes (d : ℕ) : ℕ → ℕ → ℕ → ℕ → Bool :=
    Nat.rec (motive := fun _ => ℕ → ℕ → ℕ → ℕ → Bool)
      separated (fun _ prev => branches prev) (d-1)
  let certified (d s : ℕ) (t : ℕ × ℕ × ℕ) : Bool :=
    decide (t.1 + t.2.1 + t.2.2 ≤ s) &&
      escapes d t.1 t.2.1 t.2.2 (s - (t.1 + t.2.1 + t.2.2))

  have sound := reflected separated escapes
    (fun _ _ _ _ => rfl) (fun _ _ _ _ => rfl) (fun _ _ _ _ => rfl) (fun _ _ _ _ _ => rfl)
  let profile3 : ℕ → ℕ × ℕ × ℕ := fun
    | 42 | 59 | 61 | 62 | 69 | 70 | 78 | 113 => (5, 9, 11)
    | 43 | 56 | 60 => (1, 9, 13)
    | 44 | 45 | 53 | 58 => (1, 9, 14)
    | 46 | 51 => (1, 11, 15)
    | 47 => (1, 10, 14)
    | _ => (1, 8, 13)
  let profile4 : ℕ → ℕ × ℕ × ℕ := fun
    | 88 | 102 | 103 | 104 | 106 | 112 | 115 | 130 | 139 | 140 | 141 | 142 | 153 | 154 | 160 | 162 | 169 | 170 | 176 | 179 | 180 | 181 | 188 | 198 | 201 | 209 | 217 | 237 | 239 | 248 | 258 | 265 | 277 | 321 => (1, 17, 29)
    | 89 | 109 | 110 | 117 | 123 | 124 | 125 | 128 | 134 | 135 | 146 | 156 | 161 | 163 | 167 | 168 | 195 | 251 => (7, 11, 27)
    | 90 | 91 | 119 | 120 | 121 | 127 | 148 | 159 | 199 => (1, 18, 29)
    | 92 => (1, 22, 30)
    | 93 | 132 | 133 => (1, 22, 31)
    | 95 | 149 => (1, 18, 26)
    | 96 | 97 | 114 | 116 => (1, 19, 31)
    | 98 | 100 | 118 | 122 => (1, 20, 32)
    | 99 | 101 | 108 | 113 => (2, 13, 34)
    | 105 => (1, 20, 35)
    | 107 | 129 => (1, 21, 34)
    | 126 => (1, 16, 36)
    | _ => (7, 19, 29)
  constructor
  · apply assemble3 (fun s => certified 3 s (profile3 s))
    · exact fun s h => states_certified escapes sound (d := 3) (s := s) (t := profile3 s) h
    all_goals decide +kernel
  · apply assemble4 (fun s => certified 4 s (profile4 s))
    · exact fun s h => states_certified escapes sound (d := 4) (s := s) (t := profile4 s) h
    all_goals decide +kernel

end VesselFinite

namespace VesselBands
open OMA.S_oeis_a383586

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem finite5 (s : ℕ) (lower : 205 ≤ s) (upper : s ≤ 900) :
    ¬ diameterAtMost s 5 := by
  let Forms := Fin 4 → ℤ × ℤ
  let gt (x y : ℤ × ℤ) := decide (y.1 < x.1 ∧ y.2 < x.2)
  let val (x : ℤ × ℤ) (t : ℚ) : ℚ := (x.1 : ℚ)*(1-t) + (x.2 : ℚ)*t
  let pos (f : Forms) := gt (f 0) (0,0) && gt (f 1) (0,0) &&
    gt (f 2) (0,0) && gt (f 3) (0,0)
  let dis (x y : ℤ × ℤ) := gt x y || gt y x
  let sep (f : Forms) := dis (f 0) (f 1) && dis (f 0) (f 2) &&
    dis (f 0) (f 3) && dis (f 1) (f 2) && dis (f 1) (f 3) && dis (f 2) (f 3)
  let move (f : Forms) (i j k : Fin 4) : ℤ × ℤ :=
    if k = j then ((f j).1 - (f i).1, (f j).2 - (f i).2)
    else if k = i then (2*(f i).1, 2*(f i).2) else f k
  let pass : ℕ → Forms → Bool := Nat.rec
    (fun f => pos f && sep f)
    (fun _ prev f => pos f &&
      (List.finRange 4).all fun i => (List.finRange 4).all fun j =>
        if i = j ∨ gt (f i) (f j) = true then true else prev (move f i j))
  let family (lo hi w x y : ℕ) : Forms :=
    ![((w:ℤ),(w:ℤ)),((x:ℤ),(x:ℤ)),((y:ℤ),(y:ℤ)),
      ((lo:ℤ)-w-x-y,(hi:ℤ)-w-x-y)]
  -- The same ordered inequalities at both endpoints hold at every convex combination.
  have val_gt {x y : ℤ × ℤ} {t : ℚ} (h : gt x y = true) (t0 : 0 ≤ t) (t1 : t ≤ 1) :
      val y t < val x t := by
    obtain ⟨hl,hh⟩ : y.1 < x.1 ∧ y.2 < x.2 := of_decide_eq_true h
    have hlq : (y.1 : ℚ)+1 ≤ x.1 := by exact_mod_cast (show y.1+1 ≤ x.1 by omega)
    have hhq : (y.2 : ℚ)+1 ≤ x.2 := by exact_mod_cast (show y.2+1 ≤ x.2 by omega)
    dsimp [val]
    nlinarith [mul_nonneg (sub_nonneg.mpr hlq) (sub_nonneg.mpr t1),
      mul_nonneg (sub_nonneg.mpr hhq) t0]
  have positive {f : Forms} (h : pos f = true) (i : Fin 4) : gt (f i) (0,0) = true := by
    simp only [pos, Bool.and_eq_true] at h
    fin_cases i <;> tauto
  have separated {f : Forms} {a : State} {t : ℚ} (h : sep f = true)
      (t0 : 0 ≤ t) (t1 : t ≤ 1) (rep : ∀ i, (a i : ℚ) = val (f i) t) :
      Function.Injective a := by
    have avoid (i j : Fin 4) (ii : i < j) : a i ≠ a j := by
      have cmp : dis (f i) (f j) = true := by
        simp only [sep, Bool.and_eq_true] at h
        fin_cases i <;> fin_cases j
        all_goals try norm_num at ii
        all_goals tauto
      rcases Bool.or_eq_true_iff.mp cmp with first | second
      · have comp := val_gt first t0 t1
        rw [← rep i, ← rep j] at comp
        exact fun e => by simp [e] at comp
      · have comp := val_gt second t0 t1
        rw [← rep i, ← rep j] at comp
        exact fun e => by simp [e] at comp
    intro i j eq
    rcases lt_trichotomy i j with h | h | h
    · exact (avoid i j h eq).elim
    · exact h
    · exact (avoid j i h eq.symm).elim
  have noZero {f : Forms} {a : State} {t : ℚ} (h : pos f = true)
      (t0 : 0 ≤ t) (t1 : t ≤ 1) (rep : ∀ i, (a i : ℚ) = val (f i) t) :
      ¬ hasZero a := by
    rintro ⟨i,hi⟩
    have hh := val_gt (positive h i) t0 t1
    rw [← rep i,hi] at hh
    simp [val] at hh
  have sound {d : ℕ} {f : Forms} {a : State} {t : ℚ}
      (check : pass d f = true) (t0 : 0 ≤ t) (t1 : t ≤ 1)
      (rep : ∀ i, (a i : ℚ) = val (f i) t) : ¬ canEmptyWithin (d+1) a := by
    induction d generalizing f a with
    | zero =>
      obtain ⟨hp,hs⟩ := Bool.and_eq_true_iff.mp check
      rintro (hz | ⟨b, ⟨i,j,hij,hle,rfl⟩, k, hk⟩)
      · exact noZero hp t0 t1 rep hz
      · by_cases hkj : k=j
        · subst k
          rw [Function.update_self] at hk
          exact hij (separated hs t0 t1 rep (Nat.le_antisymm hle (Nat.sub_eq_zero_iff_le.mp hk)))
        · rw [Function.update_of_ne hkj] at hk
          by_cases hki : k=i
          · subst k
            rw [Function.update_self] at hk
            exact noZero hp t0 t1 rep ⟨i,by omega⟩
          · rw [Function.update_of_ne hki] at hk
            exact noZero hp t0 t1 rep ⟨k,hk⟩
    | succ d ih =>
      obtain ⟨hp,hn⟩ := Bool.and_eq_true_iff.mp check
      rintro (hz | ⟨b,⟨i,j,hij,hle,rfl⟩,hb⟩)
      · exact noZero hp t0 t1 rep hz
      · have notGT : gt (f i) (f j) ≠ true := by
          intro g
          have contra := val_gt g t0 t1
          rw [← rep i,← rep j] at contra
          exact (not_lt_of_ge (show (a i:ℚ) ≤ a j by exact_mod_cast hle)) contra
        have node := List.all_eq_true.mp (List.all_eq_true.mp hn i (by simp)) j (by simp)
        change (if i=j ∨ gt (f i) (f j) = true then true else pass d (move f i j)) = true at node
        rw [if_neg (not_or.mpr ⟨hij,notGT⟩)] at node
        apply ih (f:=move f i j) node _ hb
        intro k
        by_cases hj : k=j
        · subst k
          simp only [Function.update_self, Nat.cast_sub hle]
          rw [rep j,rep i]
          simp [move,val]
          ring
        · by_cases hi : k=i
          · subst k
            simp [hij,move,val,rep,Nat.cast_mul]
            ring
          · simpa [Function.update_of_ne hj,Function.update_of_ne hi,move,hj,hi] using rep k
  have band {lo hi w x y : ℕ} (h : pass 4 (family lo hi w x y) = true)
      (fit : w+x+y ≤ lo) (ls : lo ≤ s) (sh : s ≤ hi) : ¬ diameterAtMost s 5 := by
    let t : ℚ := if lo=hi then 0 else ((s:ℚ)-lo) / ((hi:ℚ)-lo)
    have sl : (lo:ℚ) ≤ s := by exact_mod_cast ls
    have hs : (s:ℚ) ≤ hi := by exact_mod_cast sh
    have t0 : 0 ≤ t := by dsimp [t]; split <;> first | positivity | exact div_nonneg (by linarith) (by linarith)
    have hiLo (h : lo≠hi) : (lo:ℚ)<hi := by exact_mod_cast (show lo<hi by omega)
    have t1 : t ≤ 1 := by
      dsimp [t]
      split
      · norm_num
      · rename_i h; exact (div_le_one (by linarith [hiLo h])).2 (by linarith)
    have lerp : (s:ℚ) = (lo:ℚ)*(1-t)+(hi:ℚ)*t := by
      dsimp [t]
      split
      · rename_i h
        have eq : s=lo := by omega
        simp [eq]
      · rename_i h
        field_simp [ne_of_gt (sub_pos.mpr (hiLo h))]
        ring
    let a : State := ![w,x,y,s-(w+x+y)]
    intro bound
    apply sound (d:=4) (f:=family lo hi w x y) (a:=a) h t0 t1
    · intro i
      have fitS : w+x+y ≤ s := by omega
      fin_cases i <;> simp [a,family,val,Nat.cast_sub fitS] <;> nlinarith only [lerp]
    · apply bound
      simp [total,a,Fin.sum_univ_four]
      omega
  by_cases bound0 : s ≤ 205
  · apply band (lo:=205) (hi:=205) (w:=1) (x:=42) (y:=68)
    · clear * - pass family
      decide +kernel +revert
    · decide
    · omega
    · omega
  by_cases bound1 : s ≤ 206
  · apply band (lo:=206) (hi:=206) (w:=1) (x:=34) (y:=59)
    · clear * - pass family
      decide +kernel +revert
    · decide
    · omega
    · omega
  by_cases bound2 : s ≤ 207
  · apply band (lo:=207) (hi:=207) (w:=13) (x:=23) (y:=27)
    · clear * - pass family
      decide +kernel +revert
    · decide
    · omega
    · omega
  by_cases bound3 : s ≤ 208
  · apply band (lo:=208) (hi:=208) (w:=7) (x:=57) (y:=69)
    · clear * - pass family
      decide +kernel +revert
    · decide
    · omega
    · omega
  by_cases bound4 : s ≤ 209
  · apply band (lo:=209) (hi:=209) (w:=1) (x:=34) (y:=59)
    · clear * - pass family
      decide +kernel +revert
    · decide
    · omega
    · omega
  by_cases bound5 : s ≤ 210
  · apply band (lo:=210) (hi:=210) (w:=9) (x:=34) (y:=67)
    · clear * - pass family
      decide +kernel +revert
    · decide
    · omega
    · omega
  by_cases bound6 : s ≤ 211
  · apply band (lo:=211) (hi:=211) (w:=11) (x:=56) (y:=71)
    · clear * - pass family
      decide +kernel +revert
    · decide
    · omega
    · omega
  by_cases bound7 : s ≤ 212
  · apply band (lo:=212) (hi:=212) (w:=21) (x:=23) (y:=68)
    · clear * - pass family
      decide +kernel +revert
    · decide
    · omega
    · omega
  by_cases bound8 : s ≤ 213
  · apply band (lo:=213) (hi:=213) (w:=23) (x:=38) (y:=58)
    · clear * - pass family
      decide +kernel +revert
    · decide
    · omega
    · omega
  by_cases bound9 : s ≤ 214
  · apply band (lo:=214) (hi:=214) (w:=1) (x:=43) (y:=68)
    · clear * - pass family
      decide +kernel +revert
    · decide
    · omega
    · omega
  by_cases bound10 : s ≤ 215
  · apply band (lo:=215) (hi:=215) (w:=1) (x:=37) (y:=58)
    · clear * - pass family
      decide +kernel +revert
    · decide
    · omega
    · omega
  by_cases bound11 : s ≤ 216
  · apply band (lo:=216) (hi:=216) (w:=31) (x:=37) (y:=45)
    · clear * - pass family
      decide +kernel +revert
    · decide
    · omega
    · omega
  by_cases bound12 : s ≤ 217
  · apply band (lo:=217) (hi:=217) (w:=3) (x:=16) (y:=76)
    · clear * - pass family
      decide +kernel +revert
    · decide
    · omega
    · omega
  by_cases bound13 : s ≤ 218
  · apply band (lo:=218) (hi:=218) (w:=1) (x:=37) (y:=58)
    · clear * - pass family
      decide +kernel +revert
    · decide
    · omega
    · omega
  by_cases bound14 : s ≤ 219
  · apply band (lo:=219) (hi:=219) (w:=16) (x:=58) (y:=72)
    · clear * - pass family
      decide +kernel +revert
    · decide
    · omega
    · omega
  by_cases bound15 : s ≤ 220
  · apply band (lo:=220) (hi:=220) (w:=1) (x:=37) (y:=58)
    · clear * - pass family
      decide +kernel +revert
    · decide
    · omega
    · omega
  by_cases bound16 : s ≤ 221
  · apply band (lo:=221) (hi:=221) (w:=13) (x:=23) (y:=27)
    · clear * - pass family
      decide +kernel +revert
    · decide
    · omega
    · omega
  by_cases bound17 : s ≤ 222
  · apply band (lo:=222) (hi:=222) (w:=5) (x:=16) (y:=72)
    · clear * - pass family
      decide +kernel +revert
    · decide
    · omega
    · omega
  by_cases bound18 : s ≤ 223
  · apply band (lo:=223) (hi:=223) (w:=2) (x:=19) (y:=66)
    · clear * - pass family
      decide +kernel +revert
    · decide
    · omega
    · omega
  by_cases bound19 : s ≤ 224
  · apply band (lo:=224) (hi:=224) (w:=3) (x:=16) (y:=76)
    · clear * - pass family
      decide +kernel +revert
    · decide
    · omega
    · omega
  by_cases bound20 : s ≤ 225
  · apply band (lo:=225) (hi:=225) (w:=2) (x:=17) (y:=82)
    · clear * - pass family
      decide +kernel +revert
    · decide
    · omega
    · omega
  by_cases bound21 : s ≤ 226
  · apply band (lo:=226) (hi:=226) (w:=5) (x:=16) (y:=72)
    · clear * - pass family
      decide +kernel +revert
    · decide
    · omega
    · omega
  by_cases bound22 : s ≤ 227
  · apply band (lo:=227) (hi:=227) (w:=1) (x:=32) (y:=76)
    · clear * - pass family
      decide +kernel +revert
    · decide
    · omega
    · omega
  by_cases bound23 : s ≤ 228
  · apply band (lo:=228) (hi:=228) (w:=1) (x:=32) (y:=76)
    · clear * - pass family
      decide +kernel +revert
    · decide
    · omega
    · omega
  by_cases bound24 : s ≤ 229
  · apply band (lo:=229) (hi:=229) (w:=1) (x:=34) (y:=59)
    · clear * - pass family
      decide +kernel +revert
    · decide
    · omega
    · omega
  by_cases bound25 : s ≤ 230
  · apply band (lo:=230) (hi:=230) (w:=13) (x:=23) (y:=27)
    · clear * - pass family
      decide +kernel +revert
    · decide
    · omega
    · omega
  by_cases bound26 : s ≤ 231
  · apply band (lo:=231) (hi:=231) (w:=1) (x:=34) (y:=59)
    · clear * - pass family
      decide +kernel +revert
    · decide
    · omega
    · omega
  by_cases bound27 : s ≤ 232
  · apply band (lo:=232) (hi:=232) (w:=3) (x:=22) (y:=73)
    · clear * - pass family
      decide +kernel +revert
    · decide
    · omega
    · omega
  by_cases bound28 : s ≤ 233
  · apply band (lo:=233) (hi:=233) (w:=1) (x:=34) (y:=59)
    · clear * - pass family
      decide +kernel +revert
    · decide
    · omega
    · omega
  by_cases bound29 : s ≤ 234
  · apply band (lo:=234) (hi:=234) (w:=13) (x:=23) (y:=27)
    · clear * - pass family
      decide +kernel +revert
    · decide
    · omega
    · omega
  by_cases bound30 : s ≤ 235
  · apply band (lo:=235) (hi:=235) (w:=2) (x:=19) (y:=66)
    · clear * - pass family
      decide +kernel +revert
    · decide
    · omega
    · omega
  by_cases bound31 : s ≤ 236
  · apply band (lo:=236) (hi:=236) (w:=5) (x:=73) (y:=77)
    · clear * - pass family
      decide +kernel +revert
    · decide
    · omega
    · omega
  by_cases bound32 : s ≤ 237
  · apply band (lo:=237) (hi:=237) (w:=2) (x:=19) (y:=66)
    · clear * - pass family
      decide +kernel +revert
    · decide
    · omega
    · omega
  by_cases bound33 : s ≤ 238
  · apply band (lo:=238) (hi:=238) (w:=1) (x:=37) (y:=58)
    · clear * - pass family
      decide +kernel +revert
    · decide
    · omega
    · omega
  by_cases bound34 : s ≤ 240
  · apply band (lo:=239) (hi:=240) (w:=2) (x:=19) (y:=66)
    · clear * - pass family
      decide +kernel +revert
    · decide
    · omega
    · omega
  by_cases bound35 : s ≤ 241
  · apply band (lo:=241) (hi:=241) (w:=1) (x:=59) (y:=78)
    · clear * - pass family
      decide +kernel +revert
    · decide
    · omega
    · omega
  by_cases bound36 : s ≤ 242
  · apply band (lo:=242) (hi:=242) (w:=2) (x:=17) (y:=82)
    · clear * - pass family
      decide +kernel +revert
    · decide
    · omega
    · omega
  by_cases bound37 : s ≤ 244
  · apply band (lo:=243) (hi:=244) (w:=13) (x:=23) (y:=27)
    · clear * - pass family
      decide +kernel +revert
    · decide
    · omega
    · omega
  by_cases bound38 : s ≤ 245
  · apply band (lo:=245) (hi:=245) (w:=8) (x:=26) (y:=49)
    · clear * - pass family
      decide +kernel +revert
    · decide
    · omega
    · omega
  by_cases bound39 : s ≤ 246
  · apply band (lo:=246) (hi:=246) (w:=1) (x:=49) (y:=79)
    · clear * - pass family
      decide +kernel +revert
    · decide
    · omega
    · omega
  by_cases bound40 : s ≤ 247
  · apply band (lo:=247) (hi:=247) (w:=13) (x:=23) (y:=27)
    · clear * - pass family
      decide +kernel +revert
    · decide
    · omega
    · omega
  by_cases bound41 : s ≤ 248
  · apply band (lo:=248) (hi:=248) (w:=2) (x:=17) (y:=82)
    · clear * - pass family
      decide +kernel +revert
    · decide
    · omega
    · omega
  by_cases bound42 : s ≤ 249
  · apply band (lo:=249) (hi:=249) (w:=13) (x:=23) (y:=27)
    · clear * - pass family
      decide +kernel +revert
    · decide
    · omega
    · omega
  by_cases bound43 : s ≤ 250
  · apply band (lo:=250) (hi:=250) (w:=2) (x:=17) (y:=82)
    · clear * - pass family
      decide +kernel +revert
    · decide
    · omega
    · omega
  by_cases bound44 : s ≤ 251
  · apply band (lo:=251) (hi:=251) (w:=1) (x:=43) (y:=68)
    · clear * - pass family
      decide +kernel +revert
    · decide
    · omega
    · omega
  by_cases bound45 : s ≤ 253
  · apply band (lo:=252) (hi:=253) (w:=5) (x:=13) (y:=77)
    · clear * - pass family
      decide +kernel +revert
    · decide
    · omega
    · omega
  by_cases bound46 : s ≤ 254
  · apply band (lo:=254) (hi:=254) (w:=13) (x:=23) (y:=27)
    · clear * - pass family
      decide +kernel +revert
    · decide
    · omega
    · omega
  by_cases bound47 : s ≤ 256
  · apply band (lo:=255) (hi:=256) (w:=1) (x:=42) (y:=68)
    · clear * - pass family
      decide +kernel +revert
    · decide
    · omega
    · omega
  by_cases bound48 : s ≤ 258
  · apply band (lo:=257) (hi:=258) (w:=2) (x:=19) (y:=66)
    · clear * - pass family
      decide +kernel +revert
    · decide
    · omega
    · omega
  by_cases bound49 : s ≤ 259
  · apply band (lo:=259) (hi:=259) (w:=1) (x:=53) (y:=71)
    · clear * - pass family
      decide +kernel +revert
    · decide
    · omega
    · omega
  by_cases bound50 : s ≤ 260
  · apply band (lo:=260) (hi:=260) (w:=5) (x:=13) (y:=77)
    · clear * - pass family
      decide +kernel +revert
    · decide
    · omega
    · omega
  by_cases bound51 : s ≤ 261
  · apply band (lo:=261) (hi:=261) (w:=1) (x:=53) (y:=73)
    · clear * - pass family
      decide +kernel +revert
    · decide
    · omega
    · omega
  by_cases bound52 : s ≤ 262
  · apply band (lo:=262) (hi:=262) (w:=11) (x:=16) (y:=62)
    · clear * - pass family
      decide +kernel +revert
    · decide
    · omega
    · omega
  by_cases bound53 : s ≤ 263
  · apply band (lo:=263) (hi:=263) (w:=1) (x:=55) (y:=71)
    · clear * - pass family
      decide +kernel +revert
    · decide
    · omega
    · omega
  by_cases bound54 : s ≤ 265
  · apply band (lo:=264) (hi:=265) (w:=6) (x:=32) (y:=43)
    · clear * - pass family
      decide +kernel +revert
    · decide
    · omega
    · omega
  by_cases bound55 : s ≤ 267
  · apply band (lo:=266) (hi:=267) (w:=4) (x:=9) (y:=74)
    · clear * - pass family
      decide +kernel +revert
    · decide
    · omega
    · omega
  by_cases bound56 : s ≤ 268
  · apply band (lo:=268) (hi:=268) (w:=8) (x:=26) (y:=49)
    · clear * - pass family
      decide +kernel +revert
    · decide
    · omega
    · omega
  by_cases bound57 : s ≤ 271
  · apply band (lo:=269) (hi:=271) (w:=13) (x:=23) (y:=27)
    · clear * - pass family
      decide +kernel +revert
    · decide
    · omega
    · omega
  by_cases bound58 : s ≤ 272
  · apply band (lo:=272) (hi:=272) (w:=1) (x:=55) (y:=71)
    · clear * - pass family
      decide +kernel +revert
    · decide
    · omega
    · omega
  by_cases bound59 : s ≤ 273
  · apply band (lo:=273) (hi:=273) (w:=1) (x:=55) (y:=71)
    · clear * - pass family
      decide +kernel +revert
    · decide
    · omega
    · omega
  by_cases bound60 : s ≤ 274
  · apply band (lo:=274) (hi:=274) (w:=3) (x:=22) (y:=73)
    · clear * - pass family
      decide +kernel +revert
    · decide
    · omega
    · omega
  by_cases bound61 : s ≤ 276
  · apply band (lo:=275) (hi:=276) (w:=2) (x:=17) (y:=82)
    · clear * - pass family
      decide +kernel +revert
    · decide
    · omega
    · omega
  by_cases bound62 : s ≤ 278
  · apply band (lo:=277) (hi:=278) (w:=4) (x:=9) (y:=109)
    · clear * - pass family
      decide +kernel +revert
    · decide
    · omega
    · omega
  by_cases bound63 : s ≤ 280
  · apply band (lo:=279) (hi:=280) (w:=5) (x:=13) (y:=77)
    · clear * - pass family
      decide +kernel +revert
    · decide
    · omega
    · omega
  by_cases bound64 : s ≤ 283
  · apply band (lo:=281) (hi:=283) (w:=6) (x:=32) (y:=43)
    · clear * - pass family
      decide +kernel +revert
    · decide
    · omega
    · omega
  by_cases bound65 : s ≤ 285
  · apply band (lo:=284) (hi:=285) (w:=1) (x:=37) (y:=58)
    · clear * - pass family
      decide +kernel +revert
    · decide
    · omega
    · omega
  by_cases bound66 : s ≤ 288
  · apply band (lo:=286) (hi:=288) (w:=11) (x:=23) (y:=37)
    · clear * - pass family
      decide +kernel +revert
    · decide
    · omega
    · omega
  by_cases bound67 : s ≤ 290
  · apply band (lo:=289) (hi:=290) (w:=13) (x:=23) (y:=27)
    · clear * - pass family
      decide +kernel +revert
    · decide
    · omega
    · omega
  by_cases bound68 : s ≤ 293
  · apply band (lo:=291) (hi:=293) (w:=11) (x:=23) (y:=37)
    · clear * - pass family
      decide +kernel +revert
    · decide
    · omega
    · omega
  by_cases bound69 : s ≤ 295
  · apply band (lo:=294) (hi:=295) (w:=1) (x:=49) (y:=79)
    · clear * - pass family
      decide +kernel +revert
    · decide
    · omega
    · omega
  by_cases bound70 : s ≤ 297
  · apply band (lo:=296) (hi:=297) (w:=1) (x:=49) (y:=79)
    · clear * - pass family
      decide +kernel +revert
    · decide
    · omega
    · omega
  by_cases bound71 : s ≤ 303
  · apply band (lo:=298) (hi:=303) (w:=11) (x:=23) (y:=37)
    · clear * - pass family
      decide +kernel +revert
    · decide
    · omega
    · omega
  by_cases bound72 : s ≤ 305
  · apply band (lo:=304) (hi:=305) (w:=5) (x:=18) (y:=92)
    · clear * - pass family
      decide +kernel +revert
    · decide
    · omega
    · omega
  by_cases bound73 : s ≤ 307
  · apply band (lo:=306) (hi:=307) (w:=1) (x:=43) (y:=103)
    · clear * - pass family
      decide +kernel +revert
    · decide
    · omega
    · omega
  by_cases bound74 : s ≤ 316
  · apply band (lo:=308) (hi:=316) (w:=13) (x:=23) (y:=27)
    · clear * - pass family
      decide +kernel +revert
    · decide
    · omega
    · omega
  by_cases bound75 : s ≤ 318
  · apply band (lo:=317) (hi:=318) (w:=1) (x:=53) (y:=73)
    · clear * - pass family
      decide +kernel +revert
    · decide
    · omega
    · omega
  by_cases bound76 : s ≤ 321
  · apply band (lo:=319) (hi:=321) (w:=8) (x:=26) (y:=49)
    · clear * - pass family
      decide +kernel +revert
    · decide
    · omega
    · omega
  by_cases bound77 : s ≤ 328
  · apply band (lo:=322) (hi:=328) (w:=4) (x:=9) (y:=109)
    · clear * - pass family
      decide +kernel +revert
    · decide
    · omega
    · omega
  by_cases bound78 : s ≤ 345
  · apply band (lo:=329) (hi:=345) (w:=13) (x:=23) (y:=27)
    · clear * - pass family
      decide +kernel +revert
    · decide
    · omega
    · omega
  by_cases bound79 : s ≤ 351
  · apply band (lo:=346) (hi:=351) (w:=11) (x:=16) (y:=62)
    · clear * - pass family
      decide +kernel +revert
    · decide
    · omega
    · omega
  by_cases bound80 : s ≤ 356
  · apply band (lo:=352) (hi:=356) (w:=13) (x:=23) (y:=27)
    · clear * - pass family
      decide +kernel +revert
    · decide
    · omega
    · omega
  by_cases bound81 : s ≤ 359
  · apply band (lo:=357) (hi:=359) (w:=8) (x:=26) (y:=49)
    · clear * - pass family
      decide +kernel +revert
    · decide
    · omega
    · omega
  by_cases bound82 : s ≤ 368
  · apply band (lo:=360) (hi:=368) (w:=13) (x:=23) (y:=27)
    · clear * - pass family
      decide +kernel +revert
    · decide
    · omega
    · omega
  by_cases bound83 : s ≤ 375
  · apply band (lo:=369) (hi:=375) (w:=11) (x:=23) (y:=37)
    · clear * - pass family
      decide +kernel +revert
    · decide
    · omega
    · omega
  by_cases bound84 : s ≤ 390
  · apply band (lo:=376) (hi:=390) (w:=4) (x:=9) (y:=74)
    · clear * - pass family
      decide +kernel +revert
    · decide
    · omega
    · omega
  by_cases bound85 : s ≤ 397
  · apply band (lo:=391) (hi:=397) (w:=9) (x:=34) (y:=67)
    · clear * - pass family
      decide +kernel +revert
    · decide
    · omega
    · omega
  by_cases bound86 : s ≤ 405
  · apply band (lo:=398) (hi:=405) (w:=1) (x:=37) (y:=58)
    · clear * - pass family
      decide +kernel +revert
    · decide
    · omega
    · omega
  by_cases bound87 : s ≤ 410
  · apply band (lo:=406) (hi:=410) (w:=3) (x:=16) (y:=76)
    · clear * - pass family
      decide +kernel +revert
    · decide
    · omega
    · omega
  by_cases bound88 : s ≤ 415
  · apply band (lo:=411) (hi:=415) (w:=13) (x:=22) (y:=38)
    · clear * - pass family
      decide +kernel +revert
    · decide
    · omega
    · omega
  by_cases bound89 : s ≤ 420
  · apply band (lo:=416) (hi:=420) (w:=2) (x:=17) (y:=82)
    · clear * - pass family
      decide +kernel +revert
    · decide
    · omega
    · omega
  by_cases bound90 : s ≤ 486
  · apply band (lo:=421) (hi:=486) (w:=4) (x:=9) (y:=74)
    · clear * - pass family
      decide +kernel +revert
    · decide
    · omega
    · omega
  by_cases bound91 : s ≤ 548
  · apply band (lo:=487) (hi:=548) (w:=11) (x:=23) (y:=37)
    · clear * - pass family
      decide +kernel +revert
    · decide
    · omega
    · omega
  by_cases bound92 : s ≤ 752
  · apply band (lo:=549) (hi:=752) (w:=13) (x:=23) (y:=27)
    · clear * - pass family
      decide +kernel +revert
    · decide
    · omega
    · omega
  by_cases bound93 : s ≤ 893
  · apply band (lo:=753) (hi:=893) (w:=2) (x:=17) (y:=82)
    · clear * - pass family
      decide +kernel +revert
    · decide
    · omega
    · omega
  apply band (lo:=894) (hi:=900) (w:=1) (x:=32) (y:=76)
  · clear * - pass family
    decide +kernel +revert
  · decide
  · omega
  · omega

end VesselBands

namespace VesselTail

open OMA.S_oeis_a383586

/- The three families have a variable fourth coordinate. The linear form
certificates test every legal move for the entire half-line at once. -/
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem largeCases :
    (∀ S, 120 ≤ S → ¬ diameterAtMost S 3) ∧
    (∀ S, 323 ≤ S → ¬ diameterAtMost S 4) ∧
    (∀ S, 901 ≤ S → ¬ diameterAtMost S 5) := by
  let Forms := Fin 4 → ℤ × ℤ

  let val (x : ℤ × ℤ) (t : ℕ) := x.1 + x.2 * (t : ℤ)

  let gt (x y : ℤ × ℤ) : Bool := decide (y.1 < x.1 ∧ y.2 ≤ x.2)

  let move (f : Forms) (i j k : Fin 4) : ℤ × ℤ :=
    if k = j then ((f j).1 - (f i).1, (f j).2 - (f i).2)
    else if k = i then (2*(f i).1, 2*(f i).2) else f k

  /- A certificate checks all directions which can occur for some nonnegative
  parameter. Each coordinate stays positive throughout every retained branch. -/
  let pass : ℕ → Forms → Bool := Nat.rec
    (fun f => decide (∀ i, gt (f i) (0,0) = true))
    (fun _ prev f => decide (∀ i, gt (f i) (0,0) = true) &&
      (List.finRange 4).all fun i => (List.finRange 4).all fun j =>
        if i = j ∨ gt (f i) (f j) = true then true else prev (move f i j))

  let f3 : Forms := ![(3,0),(4,0),(14,0),(99,1)]
  let f4 : Forms := ![(5,0),(13,0),(19,0),(286,1)]
  let f5 : Forms := ![(13,0),(23,0),(27,0),(838,1)]

  have checked : pass 3 f3 = true ∧ pass 4 f4 = true ∧ pass 5 f5 = true := by
    decide +kernel +revert
  obtain ⟨check3, check4, check5⟩ := checked

  have val_gt {x y : ℤ × ℤ} (h : gt x y = true) (t : ℕ) : val y t < val x t := by
    have h' : y.1 < x.1 ∧ y.2 ≤ x.2 := of_decide_eq_true h
    exact add_lt_add_of_lt_of_le h'.1 (mul_le_mul_of_nonneg_right h'.2 (by positivity))

  have not_empty {f : Forms} {a : State} {t : ℕ}
      (h : ∀ i, gt (f i) (0,0) = true)
      (represents : ∀ i, (a i : ℤ) = val (f i) t) : ¬ hasZero a := by
    rintro ⟨i, hi⟩
    have hh := val_gt (h i) t
    rw [← represents i, hi] at hh
    simp [val] at hh

  have sound {d : ℕ} {f : Forms} {a : State} {t : ℕ}
      (h : pass d f = true) (represents : ∀ i, (a i : ℤ) = val (f i) t) :
      ¬ canEmptyWithin d a := by
    induction d generalizing f a with
    | zero => exact not_empty (of_decide_eq_true h) represents
    | succ d ih =>
      obtain ⟨hzero, hnext⟩ := Bool.and_eq_true_iff.mp h
      rintro (hz | ⟨b, ⟨i, j, hij, hle, hb⟩, reaches⟩)
      · exact not_empty (of_decide_eq_true hzero) represents hz
      · have notGT : gt (f i) (f j) ≠ true := by
          intro hh
          have impossible := val_gt hh t
          rw [← represents i, ← represents j] at impossible
          omega
        have node := List.all_eq_true.mp
          (List.all_eq_true.mp hnext i (by simp)) j (by simp)
        change (if i = j ∨ gt (f i) (f j) = true then true else pass d (move f i j)) = true at node
        rw [if_neg (not_or.mpr ⟨hij, notGT⟩)] at node
        have hp : pass d (move f i j) = true := node
        apply ih (f := move f i j) (a := b) hp _ reaches
        intro k
        subst b
        by_cases hj : k = j
        · subst k
          simp only [Function.update_self, Nat.cast_sub hle]
          rw [represents j, represents i]
          simp [move, val]
          ring
        · by_cases hi : k = i
          · subst k
            simp [hij, move, val, represents, Nat.cast_mul]
            ring
          · simpa [Function.update_of_ne hj, Function.update_of_ne hi, move, hj, hi] using represents k

  have large3 (S : ℕ) (h : 120 ≤ S) : ¬ diameterAtMost S 3 := by
    obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le h
    let a : State := ![3,4,14,99+t]
    intro bound
    apply sound (d := 3) (f := f3) (t := t) (a := a) check3
    · intro i
      fin_cases i <;> simp [a, f3, val]
    · apply bound
      simp [total, a, Fin.sum_univ_four]
      omega

  have large4 (S : ℕ) (h : 323 ≤ S) : ¬ diameterAtMost S 4 := by
    obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le h
    let a : State := ![5,13,19,286+t]
    intro bound
    apply sound (d := 4) (f := f4) (t := t) (a := a) check4
    · intro i
      fin_cases i <;> simp [a, f4, val]
    · apply bound
      simp [total, a, Fin.sum_univ_four]
      omega

  have large5 (S : ℕ) (h : 901 ≤ S) : ¬ diameterAtMost S 5 := by
    obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le h
    let a : State := ![13,23,27,838+t]
    intro bound
    apply sound (d := 5) (f := f5) (t := t) (a := a) check5
    · intro i
      fin_cases i <;> simp [a, f5, val]
    · apply bound
      simp [total, a, Fin.sum_univ_four]
      omega
  exact ⟨large3, large4, large5⟩

end VesselTail

namespace VesselUniform

open OMA.S_oeis_a383586

/-- Subtracting a smaller entry from a larger one costs at most one
level of separation. Even after doubling, every smaller entry stays below
the larger one by the required factor. -/
private lemma separated_after_pour {R : ℕ} {a b : State}
    (ha : (∀ i, 0 < a i) ∧ ∀ u v, u < v → (2 * R + 1) * a u < a v)
    (move : pour a b) : (∀ i, 0 < b i) ∧ ∀ u v, u < v → R * b u < b v := by
  obtain ⟨i, j, hij, hle, hb⟩ := move
  have grow (k : Fin 4) : a k ≤ (2 * R + 1) * a k :=
    Nat.le_mul_of_pos_left _ (by omega)
  have mono : StrictMono a := fun u v huv => (grow u).trans_lt (ha.2 u v huv)
  have ij : i < j := lt_of_le_of_ne (mono.le_iff_le.mp hle) hij
  have other (k : Fin 4) (hk : k ≠ j) : a k ≤ b k := by
    rw [hb, Function.update_of_ne hk]
    by_cases hi : k = i
    · subst k; simp; omega
    · simp [Function.update_of_ne hi]
  have upper (k : Fin 4) : b k ≤ 2 * a k := by
    rw [hb]
    by_cases hj : k = j
    · subst k; simp; omega
    · rw [Function.update_of_ne hj]
      by_cases hi : k = i
      · subst k; simp
      · simp [Function.update_of_ne hi]; omega
  have reduced : b j = a j - a i := by simp [hb]
  constructor
  · intro k
    by_cases hj : k = j
    · subst k; rw [reduced]; exact Nat.sub_pos_of_lt (mono ij)
    · exact (ha.1 k).trans_le (other k hj)
  · intro u v huv
    have hscaled : R * b u ≤ (2 * R) * a u := by
      calc R * b u ≤ R * (2 * a u) := Nat.mul_le_mul_left _ (upper u)
           _ = (2 * R) * a u := by ring
    have room (x y : Fin 4) (hxy : x < y) : (2 * R) * a x + a x < a y := by
      simpa only [Nat.add_mul, Nat.one_mul] using ha.2 x y hxy
    by_cases hv : v = j
    · subst v
      rw [reduced]
      by_cases hui : u ≤ i
      · have smaller := Nat.mul_le_mul_left (2 * R) (mono.monotone hui)
        have bigger := room i j ij
        omega
      · have smaller := mono.monotone (le_of_not_ge hui)
        have bigger := room u j huv
        omega
    · have bigger := room u v huv
      have keep := other v hv
      omega

private lemma cannot_empty {d R : ℕ} {a : State} (hR : R + 1 = 2 ^ d)
    (sep : (∀ i, 0 < a i) ∧ ∀ u v, u < v → R * a u < a v) : ¬ canEmptyWithin d a := by
  induction d generalizing R a with
  | zero =>
    rintro ⟨i, hi⟩
    exact (sep.1 i).ne' hi
  | succ d ih =>
    rintro (⟨i, hi⟩ | ⟨b, hmove, hreach⟩)
    · exact (sep.1 i).ne' hi
    · let Q := 2 ^ d - 1
      have hQ : Q + 1 = 2 ^ d := Nat.sub_add_cancel (Nat.one_le_two_pow)
      have hstep : R = 2 * Q + 1 := by rw [pow_succ, ← hQ] at hR; omega
      rw [hstep] at sep
      exact ih hQ (separated_after_pour sep hmove) hreach

/-- An explicit tail in every move budget, independent of the finite checks. -/
theorem diameter_gt_of_large (S d : ℕ) (hs : (2 ^ d) ^ 3 + 2 ^ d + 2 ≤ S) :
    ¬ diameterAtMost S d := by
  let B : ℕ := 2 ^ d
  let C := S - (1 + B + B ^ 2)
  let a : State := ![1, B, B ^ 2, C]
  let R := B - 1
  have gB : R + 1 = B := Nat.sub_add_cancel Nat.one_le_two_pow
  have hS : B ^ 3 + B + 2 ≤ S := hs
  have eq2 : R * B + B = B ^ 2 := by
    calc R * B + B = (R + 1) * B := by ring
         _ = B ^ 2 := by rw [gB]; ring
  have eq3 : R * B ^ 2 + B ^ 2 = B ^ 3 := by
    calc R * B ^ 2 + B ^ 2 = (R + 1) * B ^ 2 := by ring
         _ = B ^ 3 := by rw [gB]; ring
  have big : R * B ^ 2 < C := by dsimp only [C]; omega
  have slope : B ≤ B ^ 2 := by omega
  have lower : R * B < C :=
    (Nat.mul_le_mul_left (R) slope).trans_lt big
  have lowest : R < C := by
    have h := Nat.mul_le_mul_left (R) (show 1 ≤ B by omega)
    simpa only [Nat.mul_one] using h.trans_lt lower
  have sep : (∀ i, 0 < a i) ∧ ∀ u v, u < v → R * a u < a v := by
    constructor
    · intro i; fin_cases i <;> norm_num [a] <;> omega
    · have h01 : R * 1 < B := by simpa only [Nat.mul_one] using (show R < B by omega)
      have h02 : R * 1 < B ^ 2 := h01.trans_le slope
      have h03 : R * 1 < C := by simpa only [Nat.mul_one] using lowest
      have h12 : R * B < B ^ 2 := by omega
      intro i j h
      fin_cases i <;> fin_cases j <;> first
        | exact False.elim ((by decide : ¬ _) h)
        | exact h01
        | exact h02
        | exact h03
        | exact h12
        | exact lower
        | exact big
  have sum : total a = S := by
    simp [total, a, Fin.sum_univ_four, C]
    omega
  exact fun bound => cannot_empty gB sep (bound a sum)

end VesselUniform

namespace VesselShadow

open OMA.S_oeis_a383586

/- The two possible reference shapes have labels (0,0,1,2) and (0,0,2,1).
An upper-to-upper pour swaps the labels 1 and 2. -/
private lemma reference_move {w : State} {i j : Fin 4}
    (shape : w = ![0,0,1,2] ∨ w = ![0,0,2,1]) (ne : i ≠ j) (ord : w i ≤ w j) :
    let w' := Function.update (Function.update w i (2*w i)) j (w j-w i)
    (w' = ![0,0,1,2] ∨ w' = ![0,0,2,1]) ∧ (1 < i.val → j.val < 2 → False) ∧
      (w i = w j → (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0)) := by
  rcases shape with rfl | rfl <;> fin_cases i <;> fin_cases j <;> first
    | exact (ne (by decide)).elim
    | exact False.elim ((by decide : ¬ _) ord)
    | decide

/- A simultaneous pour on two states at sup distance E leaves them at
sup distance at most 2E, even for truncated natural subtraction. -/
private lemma near_move {a w : State} {E K : ℕ} (i j : Fin 4)
    (near : ∀ u, a u ≤ K*w u+E ∧ K*w u ≤ a u+E) :
    let b := Function.update (Function.update a i (2*a i)) j (a j-a i)
    let z := Function.update (Function.update w i (2*w i)) j (w j-w i)
    ∀ u, b u ≤ K*z u+2*E ∧ K*z u ≤ b u+2*E := by
  intro b z u
  have hi := near i
  have hj := near j
  by_cases huv : u = j
  · subst u
    simp only [b,z,Function.update_self,Nat.mul_sub]
    omega
  · simp only [b,z,Function.update_of_ne huv]
    by_cases hui : u = i
    · subst u
      simp only [Function.update_self]
      rw [show K*(2*w i) = 2*(K*w i) by ring]
      omega
    · simp only [Function.update_of_ne hui]
      have h := near u
      omega

private lemma obstruction {P : ℕ → ℕ → ℕ → Prop}
    (step : ∀ k x y, P (k+1) x y → x ≠ y ∧ P k (2*x) y ∧ P k x (2*y) ∧
      (x ≤ y → P k (2*x) (y-x)) ∧ (y ≤ x → P k (x-y) (2*y)))
    {d m E K : ℕ} {a w : State} (budget : d ≤ m) (gap : 2^d*E < K)
    (pair : P m (a 0) (a 1)) (pos : ∀ i, 0 < a i)
    (shape : w = ![0,0,1,2] ∨ w = ![0,0,2,1])
    (near : ∀ u, a u ≤ K*w u+E ∧ K*w u ≤ a u+E) : ¬ canEmptyWithin d a := by
  induction d generalizing m E a w with
  | zero =>
    rintro ⟨i,h⟩
    exact (pos i).ne' h
  | succ d ih =>
    rintro (⟨i,h⟩ | ⟨b,⟨i,j,hij,hle,hb⟩,reach⟩)
    · exact (pos i).ne' h
    · cases m with
      | zero => omega
      | succ m =>
        have nextGap : 2^d*(2*E) < K := by simpa only [pow_succ,Nat.mul_assoc] using gap
        have room : 2*E < K := (Nat.le_mul_of_pos_left _ (pow_pos (by decide) d)).trans_lt nextGap
        have compatible (u v : Fin 4) (hl : a u ≤ a v) : w u ≤ w v := by
          by_contra h
          have scaled := Nat.mul_le_mul_left K (show w v + 1 ≤ w u by omega)
          rw [Nat.mul_add, Nat.mul_one] at scaled
          have hu := near u
          have hv := near v
          omega
        obtain ⟨hne,hx,hy,hxy,hyx⟩ := step m _ _ pair
        obtain ⟨nextShape,low,collision⟩ := reference_move shape hij (compatible i j hle)
        have strict : a i < a j := by
          by_contra h
          have e := le_antisymm (compatible i j hle) (compatible j i (by omega))
          rcases collision e with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> omega
        have nextPos (u : Fin 4) : 0 < b u := by
          rw [hb]
          by_cases hj : u = j
          · subst u; simp only [Function.update_self]; omega
          · rw [Function.update_of_ne hj]
            by_cases hi : u = i
            · subst u; simp only [Function.update_self]; have := pos i; omega
            · rw [Function.update_of_ne hi]; exact pos u
        have opts : P m (b 0) (b 1) ∨ P (m+1) (b 0) (b 1) := by
          subst b
          fin_cases i <;> fin_cases j <;> first
            | exact (hij (by decide)).elim
            | exact (low (by decide) (by decide)).elim
            | exact Or.inl (hxy hle)
            | exact Or.inl (hyx hle)
            | exact Or.inl hx
            | exact Or.inl hy
            | exact Or.inr pair
        have nextNear := near_move i j near
        rw [← hb] at nextNear
        rcases opts with h | h
        · exact ih (by omega : d ≤ m) nextGap h nextPos nextShape nextNear reach
        · exact ih (by omega : d ≤ m+1) nextGap h nextPos nextShape nextNear reach

private lemma from_pair {P : ℕ → ℕ → ℕ → Prop}
    (step : ∀ k x y, P (k+1) x y → x ≠ y ∧ P k (2*x) y ∧ P k x (2*y) ∧
      (x ≤ y → P k (2*x) (y-x)) ∧ (y ≤ x → P k (x-y) (2*y)))
    {d x y S : ℕ} (pair : P d x y) (pos : 0 < x) (xy : x ≤ y) (y2 : 2 ≤ y)
    (hS : x+y+3*(2^d*y+1) ≤ S) : ¬ diameterAtMost S d := by
  let K := (S-(x+y))/3
  let D := S-(x+y+K)
  let a : State := ![x,y,K,D]
  let w : State := ![0,0,1,2]
  have gap : 2^d*y < K := by dsimp only [K]; omega
  have lo : 2*K ≤ D := by dsimp only [K,D]; omega
  have hi : D ≤ 2*K+y := by dsimp only [K,D]; omega
  have near (u : Fin 4) : a u ≤ K*w u+y ∧ K*w u ≤ a u+y := by
    fin_cases u <;> norm_num [a,w] <;> omega
  have positive (u : Fin 4) : 0 < a u := by fin_cases u <;> norm_num [a] <;> omega
  have sum : total a = S := by simp [total,a,Fin.sum_univ_four,D]; dsimp only [K]; omega
  exact fun bound => obstruction step (le_refl d) gap pair positive (Or.inl rfl) near (bound a sum)

/- Two small vessels can double independently, or pour between themselves.
The five concrete pairs are checked by a three-branch recursion. -/
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem largeCases :
    (∀ S, 2134 ≤ S → ¬ diameterAtMost S 6) ∧
    (∀ S, 7330 ≤ S → ¬ diameterAtMost S 7) ∧
    (∀ S, 23866 ≤ S → ¬ diameterAtMost S 8) ∧
    (∀ S, 75349 ≤ S → ¬ diameterAtMost S 9) ∧
    (∀ S, 215164 ≤ S → ¬ diameterAtMost S 10) := by
  let ok : ℕ → ℕ → ℕ → Bool := Nat.rec (fun _ _ => true) (fun _ f x y =>
    decide (x ≠ y) && f (2*x) y && f x (2*y) &&
      if x ≤ y then f (2*x) (y-x) else f (x-y) (2*y))
  have certificates : ok 6 8 11 = true ∧ ok 7 12 19 = true ∧ ok 8 24 31 = true ∧
      ok 9 33 49 = true ∧ ok 10 51 70 = true := by decide +kernel +revert
  obtain ⟨cert6,cert7,cert8,cert9,cert10⟩ := certificates
  have step (k x y : ℕ) (h : ok (k+1) x y = true) :
      x ≠ y ∧ ok k (2*x) y = true ∧ ok k x (2*y) = true ∧
      (x ≤ y → ok k (2*x) (y-x) = true) ∧ (y ≤ x → ok k (x-y) (2*y) = true) := by
    change (decide (x ≠ y) && ok k (2*x) y && ok k x (2*y) &&
        if x ≤ y then ok k (2*x) (y-x) else ok k (x-y) (2*y)) = true at h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨hne,hx⟩,hy⟩,hp⟩ := h
    refine ⟨hne,hx,hy,?_,?_⟩
    · intro hxy; simpa only [if_pos hxy] using hp
    · intro hyx
      have hxy : ¬ x ≤ y := by omega
      simpa only [if_neg hxy] using hp
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro S hS
    exact from_pair (P := fun k x y => ok k x y = true) step cert6
      (by decide) (by decide) (by decide) hS
  · intro S hS
    exact from_pair (P := fun k x y => ok k x y = true) step cert7
      (by decide) (by decide) (by decide) hS
  · intro S hS
    exact from_pair (P := fun k x y => ok k x y = true) step cert8
      (by decide) (by decide) (by decide) hS
  · intro S hS
    exact from_pair (P := fun k x y => ok k x y = true) step cert9
      (by decide) (by decide) (by decide) hS
  · intro S hS
    exact from_pair (P := fun k x y => ok k x y = true) step cert10
      (by decide) (by decide) (by decide) hS
end VesselShadow

namespace OMA.R_oeis_a383586_R1_H2_R1

open OMA.S_oeis_a383586

private lemma join_obstructions {S d lo split : ℕ}
    (early : ∀ n, lo ≤ n → n ≤ split - 1 → ¬ diameterAtMost n d)
    (late : ∀ n, split ≤ n → ¬ diameterAtMost n d) (h : lo ≤ S) :
    ¬ hasDiameter S d := by
  intro hd
  by_cases bound : split ≤ S
  · exact late S bound hd.1
  · exact early S h (by omega) hd.1

private lemma extend_finite {d lo cap : ℕ}
    (large : ∀ n, cap ≤ n → ¬ diameterAtMost n d)
    (finite : ∀ n, lo < n → n < cap → ¬ hasDiameter n d)
    (S : ℕ) (h : lo < S) : ¬ hasDiameter S d := by
  by_cases he : S < cap
  · exact finite S h he
  · exact fun hd => large S (by omega) hd.1

/-- Only a finite interval of sums remains at six pours. -/
def H1 : Prop := ∀ S : ℕ, 472 < S → S < 2134 → ¬ hasDiameter S 6

/-- Only a finite interval of sums remains at seven pours. -/
def H2 : Prop := ∀ S : ℕ, 1180 < S → S < 7330 → ¬ hasDiameter S 7

/-- Only a finite interval of sums remains at eight pours. -/
def H3 : Prop := ∀ S : ℕ, 2876 < S → S < 23866 → ¬ hasDiameter S 8

/-- The last two move budgets have separate finite cutoffs. -/
def H4 : Prop :=
  (∀ S : ℕ, 6880 < S → S < 75349 → ¬ hasDiameter S 9) ∧
  (∀ S : ℕ, 17496 < S → S < 215164 → ¬ hasDiameter S 10)

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a383586_R1.H2 := by
  intro h6 h7 h8 hrest S
  obtain ⟨h9, h10⟩ := hrest
  obtain ⟨large3, large4, large5⟩ := VesselTail.largeCases
  obtain ⟨large6, large7, large8, large9, large10⟩ := VesselShadow.largeCases
  obtain ⟨finite3, finite4⟩ := VesselFinite.finite_certificates34
  have finite5 := VesselBands.finite5
  exact ⟨fun h => join_obstructions (split := 120) finite3 large3 (by omega),
    fun h => join_obstructions (split := 323) finite4 large4 (by omega),
    fun h => join_obstructions (split := 901) finite5 large5 (by omega),
    extend_finite large6 h6 S, extend_finite large7 h7 S,
    extend_finite large8 h8 S, extend_finite large9 h9 S, extend_finite large10 h10 S⟩

end OMA.R_oeis_a383586_R1_H2_R1
