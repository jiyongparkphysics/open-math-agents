import OMAReductions.R_Erdos402_erdos_402_R1_H1_R1
import Mathlib

/- For 11 to 7000 elements, a table of prime intervals proves Graham's
inequality except at nineteen sizes, handled by the cited configuration
arguments. For 7001 to 65535 elements the accepted prime-pair table covers
every size. The upper table is restricted to the blocks needed here.
The result holds for every positive finite set of gcd one in this range.
Source credits accompany the reused proofs below. -/

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/1943f8b44af6c034899e5054659bb24f64c910ad/proofs/Erdos402.erdos_402.R2.H1.lean (via LTS Wiki)
-- Elementary and configuration lemmas adapted from Boris Alexeev's Lean development
-- (formal authors Codex, GPT-5.6 Sol), original blob f64dbcb0cb7d999a5205bdc380a23191b11d241b.
-- https://github.com/plby/lean-proofs/blob/main/src/latest/ErdosProblems/Erdos402.lean
namespace OMA.GrahamFinite
open scoped Pointwise
open Filter Asymptotics
private def quickPrime (n : ℕ) : Bool :=
  decide (2 ≤ n) && (List.range (n.sqrt+1)).all (fun d => decide (d < 2 ∨ ¬d ∣ n))


private lemma quickPrime_spec (n : ℕ) : quickPrime n = true ↔ n.Prime := by
  rw [Nat.prime_def_le_sqrt]
  simp only [quickPrime, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.mem_range]
  constructor
  · rintro ⟨hn,h⟩
    refine ⟨hn,fun d hd hd' => ?_⟩
    exact (h d (by omega)).resolve_left (by omega)
  · rintro ⟨hn,h⟩
    refine ⟨hn,fun d hd => ?_⟩
    by_cases h2 : d < 2
    · exact Or.inl h2
    · exact Or.inr (h d (by omega) (by omega))


private instance (priority := 2000) quickPrimeDecidable (n : ℕ) : Decidable n.Prime :=
  if h : quickPrime n = true then isTrue ((quickPrime_spec n).mp h)
  else isFalse (fun hp => h ((quickPrime_spec n).mpr hp))


set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
def GrahamBound (A : Finset ℕ) : Prop :=
  ∃ a ∈ A, ∃ b ∈ A, A.card * a.gcd b ≤ a


set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private lemma residue_inj_of_div_gcd_lt {p a b : ℕ} (hp : p.Prime)
    (ha0 : a ≠ 0) (hb0 : b ≠ 0) (hpa : ¬p ∣ a)
    (ha : a / a.gcd b < p) (hb : b / a.gcd b < p)
    (hc : (a : ZMod p) = (b : ZMod p)) : a = b := by
  letI : Fact p.Prime := ⟨hp⟩
  let g := a.gcd b
  let x := a / g
  let y := b / g
  have hgpos : 0 < g := Nat.gcd_pos_of_pos_left b (Nat.pos_of_ne_zero ha0)
  have hxlt : x < p := ha
  have hylt : y < p := hb
  have hga : g * x = a := Nat.mul_div_cancel' (Nat.gcd_dvd_left a b)
  have hgb : g * y = b := Nat.mul_div_cancel' (Nat.gcd_dvd_right a b)
  have hpg : ¬p ∣ g := fun h ↦ hpa (h.trans (Nat.gcd_dvd_left a b))
  have hcg0 : (g : ZMod p) ≠ 0 := by
    intro hz
    exact hpg ((ZMod.natCast_eq_zero_iff g p).mp hz)
  have hc' : (g : ZMod p) * x = (g : ZMod p) * y := by
    calc
      (g : ZMod p) * x = ((g * x : ℕ) : ZMod p) := (Nat.cast_mul g x).symm
      _ = (a : ZMod p) := congrArg (fun n : ℕ ↦ (n : ZMod p)) hga
      _ = (b : ZMod p) := hc
      _ = ((g * y : ℕ) : ZMod p) := congrArg (fun n : ℕ ↦ (n : ZMod p)) hgb.symm
      _ = (g : ZMod p) * y := Nat.cast_mul g y
  have hxyZ : (x : ZMod p) = y := mul_left_cancel₀ hcg0 hc'
  have hxy : x = y := by
    have hv := congrArg ZMod.val hxyZ
    simpa [ZMod.val_natCast, Nat.mod_eq_of_lt hxlt, Nat.mod_eq_of_lt hylt] using hv
  rw [← hga, ← hgb, hxy]


set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def foldedResidue (p a : ℕ) : ℕ :=
  min (a % p) (p - a % p)


set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private lemma foldedResidue_pos {p a : ℕ} (hp : 0 < p) (hpa : ¬p ∣ a) :
    0 < foldedResidue p a := by
  have hrlt : a % p < p := Nat.mod_lt a hp
  have hr0 : a % p ≠ 0 := by
    intro h
    exact hpa (Nat.dvd_of_mod_eq_zero h)
  unfold foldedResidue
  omega


set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private lemma foldedResidue_le_div_two {p a : ℕ} (hp : 0 < p) :
    foldedResidue p a ≤ p / 2 := by
  have hrlt : a % p < p := Nat.mod_lt a hp
  unfold foldedResidue
  omega


set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private lemma foldedResidue_eq_iff {p a b : ℕ} (hp : 0 < p)
    (hpa : ¬p ∣ a) (hpb : ¬p ∣ b)
    (h : foldedResidue p a = foldedResidue p b) :
    a % p = b % p ∨ a % p + b % p = p := by
  have halt : a % p < p := Nat.mod_lt a hp
  have hblt : b % p < p := Nat.mod_lt b hp
  have ha0 : a % p ≠ 0 := fun hz ↦ hpa (Nat.dvd_of_mod_eq_zero hz)
  have hb0 : b % p ≠ 0 := fun hz ↦ hpb (Nat.dvd_of_mod_eq_zero hz)
  unfold foldedResidue at h
  simp only [min_def] at h
  split at h <;> split at h <;> omega

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private noncomputable def foldedMin (A : Finset ℕ) (p a : ℕ) : ℕ := by
  classical
  exact if ha : a ∈ A then
    (A.filter fun b ↦ foldedResidue p b = foldedResidue p a).min'
      ⟨a, Finset.mem_filter.mpr ⟨ha, rfl⟩⟩
  else 0


set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private lemma foldedMin_mem {A : Finset ℕ} {p a : ℕ} (ha : a ∈ A) :
    foldedMin A p a ∈ A := by
  classical
  unfold foldedMin
  rw [dif_pos ha]
  exact (Finset.mem_filter.mp (Finset.min'_mem _ _)).1


set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private lemma foldedMin_color {A : Finset ℕ} {p a : ℕ} (ha : a ∈ A) :
    foldedResidue p (foldedMin A p a) = foldedResidue p a := by
  classical
  unfold foldedMin
  rw [dif_pos ha]
  let S := A.filter fun b ↦ foldedResidue p b = foldedResidue p a
  have hS : S.Nonempty := ⟨a, Finset.mem_filter.mpr ⟨ha, rfl⟩⟩
  exact (Finset.mem_filter.mp (S.min'_mem hS)).2


set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private lemma foldedMin_le {A : Finset ℕ} {p a b : ℕ} (ha : a ∈ A) (hb : b ∈ A)
    (hcolor : foldedResidue p b = foldedResidue p a) : foldedMin A p a ≤ b := by
  classical
  unfold foldedMin
  rw [dif_pos ha]
  apply Finset.min'_le
  exact Finset.mem_filter.mpr ⟨hb, hcolor⟩


set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private lemma foldedMin_eq_of_color {A : Finset ℕ} {p a b : ℕ}
    (ha : a ∈ A) (hb : b ∈ A)
    (hcolor : foldedResidue p a = foldedResidue p b) :
    foldedMin A p a = foldedMin A p b := by
  apply Nat.le_antisymm
  · apply foldedMin_le ha (foldedMin_mem hb)
    exact (foldedMin_color hb).trans hcolor.symm
  · apply foldedMin_le hb (foldedMin_mem ha)
    exact (foldedMin_color ha).trans hcolor


set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def representedMultipliers (A : Finset ℕ) (α β : ℕ) : Finset ℕ :=
  (A.image fun a ↦ a / α).filter fun d ↦ 0 < d ∧ α * d ∈ A ∧ β * d ∈ A


set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private lemma mem_representedMultipliers {A : Finset ℕ} {α β d : ℕ} (hα : 0 < α) :
    d ∈ representedMultipliers A α β ↔ 0 < d ∧ α * d ∈ A ∧ β * d ∈ A := by
  classical
  constructor
  · exact fun h ↦ (Finset.mem_filter.mp h).2
  · intro h
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_image.mpr ⟨α * d, h.2.1, ?_⟩, h⟩
    exact Nat.mul_div_cancel_left d hα


set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private lemma representedMultipliers_nonzero {A : Finset ℕ} {α β : ℕ} (hα : 0 < α) :
    0 ∉ representedMultipliers A α β := by
  rw [mem_representedMultipliers hα]
  simp


set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def representationCount (A : Finset ℕ) (p α : ℕ) : ℕ :=
  (representedMultipliers A α (p - α)).card


set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def representationPairs (A : Finset ℕ) (p : ℕ) :
    Finset ((α : ℕ) × ℕ) :=
  (Finset.Icc ((p + 1) / 2) A.card).sigma fun α ↦
    representedMultipliers A α (p - α)


set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private lemma zero_card_le_excess {ι : Type*} [DecidableEq ι]
    (S : Finset ι) (f : ι → ℕ) (h : S.card ≤ S.sum f) :
    (S.filter fun x ↦ f x = 0).card ≤
      (S.filter fun x ↦ 2 ≤ f x).sum fun x ↦ f x - 1 := by
  let Z := S.filter fun x ↦ f x = 0
  let M := S.filter fun x ↦ 2 ≤ f x
  have hZ : Z.card = ∑ x ∈ S, if f x = 0 then 1 else 0 := by
    rw [Finset.card_eq_sum_ones]
    exact Finset.sum_filter (fun x ↦ f x = 0) (fun _ ↦ 1)
  have hM : M.sum (fun x ↦ f x - 1) =
      ∑ x ∈ S, if 2 ≤ f x then f x - 1 else 0 := by
    exact Finset.sum_filter (fun x ↦ 2 ≤ f x) (fun x ↦ f x - 1)
  have hid : S.sum f + Z.card = S.card + M.sum (fun x ↦ f x - 1) := by
    rw [hZ, hM, Finset.card_eq_sum_ones]
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro x hx
    split_ifs <;> omega
  change Z.card ≤ M.sum fun x ↦ f x - 1
  omega


set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def normalize (A : Finset ℕ) : Finset ℕ :=
  A.image fun a ↦ a / A.gcd id


set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private lemma gcd_pos (A : Finset ℕ) (h₀ : 0 ∉ A) (hA : A.Nonempty) :
    0 < A.gcd id := by
  apply Nat.pos_of_ne_zero
  intro hg
  obtain ⟨a, ha⟩ := hA
  have := Finset.gcd_eq_zero_iff.mp hg a ha
  exact h₀ (this ▸ ha)


set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private lemma normalize_mem (A : Finset ℕ) {a : ℕ} (ha : a ∈ A) :
    a / A.gcd id ∈ normalize A := by
  classical
  exact Finset.mem_image.mpr ⟨a, ha, rfl⟩


set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private lemma normalize_gcd (A : Finset ℕ) (h₀ : 0 ∉ A) (hA : A.Nonempty) :
    (normalize A).gcd id = 1 := by
  classical
  unfold normalize
  rw [← Finset.gcd_eq_gcd_image]
  obtain ⟨a, ha⟩ := hA
  exact Finset.gcd_div_id_eq_one ha (fun h ↦ h₀ (h ▸ ha))


set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private lemma div_gcd_lt_card_of_not_grahamBound (A : Finset ℕ)
    (hbad : ¬ GrahamBound A) {a b : ℕ} (ha : a ∈ A) (hb : b ∈ A)
    (ha0 : a ≠ 0) : a / a.gcd b < A.card := by
  have hgpos : 0 < a.gcd b := Nat.gcd_pos_of_pos_left b (Nat.pos_of_ne_zero ha0)
  rw [Nat.div_lt_iff_lt_mul hgpos]
  exact Nat.lt_of_not_ge fun h ↦ hbad ⟨a, ha, b, hb, by simpa [mul_comm] using h⟩


set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private lemma prime_not_dvd_of_card_le (A : Finset ℕ) (h₀ : 0 ∉ A)
    (hgcd : A.gcd id = 1) (hbad : ¬ GrahamBound A) {p : ℕ} (hp : p.Prime)
    (hcard : A.card ≤ p) {a : ℕ} (ha : a ∈ A) : ¬p ∣ a := by
  intro hpa
  have hex : ∃ b ∈ A, ¬p ∣ b := by
    by_contra h
    push Not at h
    have hpgcd : p ∣ A.gcd id := Finset.dvd_gcd fun b hb ↦ h b hb
    rw [hgcd] at hpgcd
    exact hp.not_dvd_one hpgcd
  obtain ⟨b, hb, hpb⟩ := hex
  have ha0 : a ≠ 0 := fun hz ↦ h₀ (hz ▸ ha)
  have hgpos : 0 < a.gcd b := Nat.gcd_pos_of_pos_left b (Nat.pos_of_ne_zero ha0)
  have hpg : ¬p ∣ a.gcd b := fun h ↦ hpb (h.trans (Nat.gcd_dvd_right a b))
  have hpquot : p ∣ a / a.gcd b := by
    have hprod : (a / a.gcd b) * a.gcd b = a :=
      Nat.div_mul_cancel (Nat.gcd_dvd_left a b)
    have hp_prod : p ∣ (a / a.gcd b) * a.gcd b := by
      rw [hprod]
      exact hpa
    exact (hp.dvd_mul.mp hp_prod).resolve_right hpg
  have hqpos : 0 < a / a.gcd b :=
    Nat.div_pos (Nat.gcd_le_left b (Nat.pos_of_ne_zero ha0)) hgpos
  have hple : p ≤ a / a.gcd b := Nat.le_of_dvd hqpos hpquot
  have hlt := div_gcd_lt_card_of_not_grahamBound A hbad ha hb ha0
  omega


set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private lemma prime_not_dvd_of_card_le_two_mul (A : Finset ℕ) (h₀ : 0 ∉ A)
    (hgcd : A.gcd id = 1) (hbad : ¬ GrahamBound A) {q : ℕ} (hq : q.Prime)
    (hlarge : A.card ≤ 2 * q) {a : ℕ} (ha : a ∈ A) : ¬q ∣ a := by
  classical
  by_cases hcard : A.card ≤ q
  · exact prime_not_dvd_of_card_le A h₀ hgcd hbad hq hcard ha
  have hqn : q < A.card := Nat.lt_of_not_ge hcard
  intro hqa
  let C := A.filter fun x ↦ q ∣ x
  let V := A.filter fun x ↦ ¬q ∣ x
  let U := C.image fun x ↦ x / q
  have hCne : C.Nonempty := ⟨a, Finset.mem_filter.mpr ⟨ha, hqa⟩⟩
  have hVne : V.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    have hall : ∀ x ∈ A, q ∣ x := by
      intro x hx
      by_contra hqx
      have : x ∈ V := Finset.mem_filter.mpr ⟨hx, hqx⟩
      simpa [h] using this
    have hqgcd : q ∣ A.gcd id := Finset.dvd_gcd hall
    rw [hgcd] at hqgcd
    exact hq.not_dvd_one hqgcd
  have hUne : U.Nonempty := hCne.image _
  have hUcard : U.card = C.card := by
    dsimp only [U]
    rw [Finset.card_image_of_injOn]
    intro x hx y hy hxy
    have hqx : q ∣ x := (Finset.mem_filter.mp hx).2
    have hqy : q ∣ y := (Finset.mem_filter.mp hy).2
    exact (Nat.div_left_inj hqx hqy).mp hxy
  have hpartition : C.card + V.card = A.card := by
    simpa only [C, V] using
      (Finset.card_filter_add_card_filter_not (s := A) (p := fun x ↦ q ∣ x))
  have hcross : ∀ c ∈ C, ∀ v ∈ V, c / q ∣ v := by
    intro c hc v hv
    have hcA : c ∈ A := (Finset.mem_filter.mp hc).1
    have hqc : q ∣ c := (Finset.mem_filter.mp hc).2
    have hvA : v ∈ A := (Finset.mem_filter.mp hv).1
    have hqv : ¬q ∣ v := (Finset.mem_filter.mp hv).2
    have hc0 : c ≠ 0 := fun hz ↦ h₀ (hz ▸ hcA)
    have hgpos : 0 < c.gcd v := Nat.gcd_pos_of_pos_left v (Nat.pos_of_ne_zero hc0)
    have hqg : ¬q ∣ c.gcd v := fun h ↦ hqv (h.trans (Nat.gcd_dvd_right c v))
    have hqquot : q ∣ c / c.gcd v := by
      have hprod : (c / c.gcd v) * c.gcd v = c :=
        Nat.div_mul_cancel (Nat.gcd_dvd_left c v)
      have : q ∣ (c / c.gcd v) * c.gcd v := by simpa [hprod] using hqc
      exact (hq.dvd_mul.mp this).resolve_right hqg
    have hquotpos : 0 < c / c.gcd v :=
      Nat.div_pos (Nat.gcd_le_left v (Nat.pos_of_ne_zero hc0)) hgpos
    have hquotlt : c / c.gcd v < A.card :=
      div_gcd_lt_card_of_not_grahamBound A hbad hcA hvA hc0
    have hquoteq : c / c.gcd v = q := by
      obtain ⟨k, hk⟩ := hqquot
      have hkpos : 0 < k := by
        exact Nat.pos_of_mul_pos_left (hk ▸ hquotpos)
      have hkle : k = 1 := by
        by_contra hk1
        have hk2 : 2 ≤ k := by omega
        have htwo : 2 * q ≤ c / c.gcd v := by
          calc
            2 * q = q * 2 := Nat.mul_comm 2 q
            _ ≤ q * k := Nat.mul_le_mul_left q hk2
            _ = c / c.gcd v := hk.symm
        omega
      simpa [hkle] using hk
    have hcprod : q * (c / q) = c := by
      simpa [mul_comm] using Nat.mul_div_cancel' hqc
    have hgprod : q * c.gcd v = c := by
      calc
        q * c.gcd v = (c / c.gcd v) * c.gcd v := by rw [hquoteq]
        _ = c := Nat.div_mul_cancel (Nat.gcd_dvd_left c v)
    have hg : c.gcd v = c / q := Nat.mul_left_cancel hq.pos (hgprod.trans hcprod.symm)
    rw [← hg]
    exact Nat.gcd_dvd_right c v
  have hcrossU : ∀ u ∈ U, ∀ v ∈ V, u ∣ v := by
    intro u hu v hv
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hu
    exact hcross c hc v hv
  let u₀ := U.min' hUne
  let v₀ := V.min' hVne
  have hu₀ : u₀ ∈ U := U.min'_mem hUne
  have hv₀ : v₀ ∈ V := V.min'_mem hVne
  have hu₀pos : 0 < u₀ := by
    obtain ⟨c, hc, hcu⟩ := Finset.mem_image.mp hu₀
    have hcA : c ∈ A := (Finset.mem_filter.mp hc).1
    have hc0 : c ≠ 0 := fun h ↦ h₀ (h ▸ hcA)
    have hqc : q ∣ c := (Finset.mem_filter.mp hc).2
    rw [← hcu]
    exact Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hc0) hqc) hq.pos
  have hv₀pos : 0 < v₀ := by
    exact Nat.pos_of_ne_zero fun h ↦ h₀ (h ▸ (Finset.mem_filter.mp hv₀).1)
  let S₁ := U.image fun u ↦ v₀ / u
  let S₂ := (V.erase v₀).image fun v ↦ v / u₀
  have hS₁card : S₁.card = U.card := by
    dsimp only [S₁]
    rw [Finset.card_image_of_injOn]
    intro u hu w hw huw
    have huv : u ∣ v₀ := hcrossU u hu v₀ hv₀
    have hwv : w ∣ v₀ := hcrossU w hw v₀ hv₀
    have hu0 : 0 < u := by
      exact Nat.pos_of_dvd_of_pos huv hv₀pos
    have hquotpos : 0 < v₀ / u := Nat.div_pos (Nat.le_of_dvd hv₀pos huv) hu0
    change v₀ / u = v₀ / w at huw
    apply Nat.mul_left_cancel hquotpos
    calc
      (v₀ / u) * u = v₀ := Nat.div_mul_cancel huv
      _ = (v₀ / w) * w := (Nat.div_mul_cancel hwv).symm
      _ = (v₀ / u) * w := congrArg (fun z ↦ z * w) huw.symm
  have hS₂card : S₂.card = V.card - 1 := by
    dsimp only [S₂]
    rw [Finset.card_image_of_injOn]
    · rw [Finset.card_erase_of_mem hv₀]
    · intro v hv w hw hvw
      have hvV : v ∈ V := Finset.mem_of_mem_erase hv
      have hwV : w ∈ V := Finset.mem_of_mem_erase hw
      have huv : u₀ ∣ v := hcrossU u₀ hu₀ v hvV
      have huw : u₀ ∣ w := hcrossU u₀ hu₀ w hwV
      change v / u₀ = w / u₀ at hvw
      calc
        v = (v / u₀) * u₀ := (Nat.div_mul_cancel huv).symm
        _ = (w / u₀) * u₀ := congrArg (fun z ↦ z * u₀) hvw
        _ = w := Nat.div_mul_cancel huw
  have hSdisj : Disjoint S₁ S₂ := by
    rw [Finset.disjoint_left]
    intro x hx₁ hx₂
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hx₁
    obtain ⟨v, hv, huvEq⟩ := Finset.mem_image.mp hx₂
    have hvV : v ∈ V := Finset.mem_of_mem_erase hv
    have hvne : v ≠ v₀ := (Finset.mem_erase.mp hv).1
    have hv₀lt : v₀ < v := (V.min'_le v hvV).lt_of_ne (Ne.symm hvne)
    have hu₀le : u₀ ≤ u := U.min'_le u hu
    have huv₀ : u ∣ v₀ := hcrossU u hu v₀ hv₀
    have hu₀v : u₀ ∣ v := hcrossU u₀ hu₀ v hvV
    have hvle : v ≤ v₀ := by
      calc
        v = (v / u₀) * u₀ := (Nat.div_mul_cancel hu₀v).symm
        _ = (v₀ / u) * u₀ := by rw [huvEq]
        _ ≤ (v₀ / u) * u := Nat.mul_le_mul_left (v₀ / u) hu₀le
        _ = v₀ := Nat.div_mul_cancel huv₀
    exact (not_le_of_gt hv₀lt) hvle
  let R := S₁ ∪ S₂
  have hRcard : R.card = A.card - 1 := by
    dsimp only [R]
    rw [Finset.card_union_of_disjoint hSdisj, hS₁card, hS₂card, hUcard]
    have hVpos : 0 < V.card := Finset.card_pos.mpr hVne
    omega
  let T := (Finset.Ico 1 A.card).erase q
  have hratio_mem_T : ∀ u ∈ U, ∀ v ∈ V, v / u ∈ T := by
    intro u hu v hv
    have huv : u ∣ v := hcrossU u hu v hv
    have hvA : v ∈ A := (Finset.mem_filter.mp hv).1
    have hv0 : v ≠ 0 := fun h ↦ h₀ (h ▸ hvA)
    have hu0 : 0 < u := Nat.pos_of_dvd_of_pos huv (Nat.pos_of_ne_zero hv0)
    apply Finset.mem_erase.mpr
    refine ⟨?_, Finset.mem_Ico.mpr ⟨?_, ?_⟩⟩
    · intro heq
      have hqratio : q ∣ v / u := heq ▸ dvd_refl q
      have hqv : q ∣ v := by
        rw [← Nat.div_mul_cancel huv]
        exact dvd_mul_of_dvd_left hqratio u
      exact (Finset.mem_filter.mp hv).2 hqv
    · exact Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hv0) huv) hu0
    · obtain ⟨c, hc, hcu⟩ := Finset.mem_image.mp hu
      have hcA : c ∈ A := (Finset.mem_filter.mp hc).1
      have hc0 : c ≠ 0 := fun h ↦ h₀ (h ▸ hcA)
      have hqc : q ∣ c := (Finset.mem_filter.mp hc).2
      have hg : c.gcd v = u := by
        have hgprod : q * c.gcd v = c := by
          have hgpos : 0 < c.gcd v := Nat.gcd_pos_of_pos_left v (Nat.pos_of_ne_zero hc0)
          have hqv : ¬q ∣ v := (Finset.mem_filter.mp hv).2
          have hqg : ¬q ∣ c.gcd v := fun h ↦ hqv (h.trans (Nat.gcd_dvd_right c v))
          have hqquot : q ∣ c / c.gcd v := by
            have hp : q ∣ (c / c.gcd v) * c.gcd v := by
              rw [Nat.div_mul_cancel (Nat.gcd_dvd_left c v)]
              exact hqc
            exact (hq.dvd_mul.mp hp).resolve_right hqg
          have hquotpos : 0 < c / c.gcd v :=
            Nat.div_pos (Nat.gcd_le_left v (Nat.pos_of_ne_zero hc0)) hgpos
          have hquotlt := div_gcd_lt_card_of_not_grahamBound A hbad hcA hvA hc0
          obtain ⟨k, hk⟩ := hqquot
          have hkpos : 0 < k := Nat.pos_of_mul_pos_left (hk ▸ hquotpos)
          have hkone : k = 1 := by
            by_contra hk1
            have hk2 : 2 ≤ k := by omega
            have htwo : 2 * q ≤ c / c.gcd v := by
              calc
                2 * q = q * 2 := Nat.mul_comm 2 q
                _ ≤ q * k := Nat.mul_le_mul_left q hk2
                _ = c / c.gcd v := hk.symm
            omega
          have hquoteq : c / c.gcd v = q := by simpa [hkone] using hk
          calc
            q * c.gcd v = (c / c.gcd v) * c.gcd v := by rw [hquoteq]
            _ = c := Nat.div_mul_cancel (Nat.gcd_dvd_left c v)
        have hcprod : q * (c / q) = c := by
          simpa [mul_comm] using Nat.mul_div_cancel' hqc
        have hgg : c.gcd v = c / q :=
          Nat.mul_left_cancel hq.pos (hgprod.trans hcprod.symm)
        simpa [hcu] using hgg
      have hlt := div_gcd_lt_card_of_not_grahamBound A hbad hvA hcA hv0
      rw [Nat.gcd_comm v c, hg] at hlt
      exact hlt
  have hRsub : R ⊆ T := by
    intro x hx
    rcases Finset.mem_union.mp hx with hx | hx
    · obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hx
      exact hratio_mem_T u hu v₀ hv₀
    · obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hx
      exact hratio_mem_T u₀ hu₀ v (Finset.mem_of_mem_erase hv)
  have hqT : q ∈ Finset.Ico 1 A.card := Finset.mem_Ico.mpr ⟨hq.one_le, hqn⟩
  have hTcard : T.card = A.card - 2 := by
    dsimp only [T]
    rw [Finset.card_erase_of_mem hqT, Nat.card_Ico]
    omega
  have hRupper : R.card ≤ A.card - 2 :=
    (Finset.card_le_card hRsub).trans_eq hTcard
  omega


set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private lemma gcd_mul_cross_of_coprime {a b c d : ℕ} (ha : a ≠ 0) (hb : b ≠ 0)
    (hc : c ≠ 0) (hd : d ≠ 0) (hab : a.Coprime b) (hcd : c.Coprime d) :
    (a * c).gcd (b * d) = a.gcd d * b.gcd c := by
  apply Nat.eq_of_factorization_eq
    (Nat.gcd_pos_of_pos_left _
      (Nat.mul_pos (Nat.pos_of_ne_zero ha) (Nat.pos_of_ne_zero hc))).ne'
    (Nat.mul_ne_zero (Nat.gcd_ne_zero_left ha) (Nat.gcd_ne_zero_left hb))
  intro q
  have habf : min (a.factorization q) (b.factorization q) = 0 := by
    have h := congrArg (fun f ↦ f q) (Nat.factorization_gcd ha hb)
    rw [hab.gcd_eq_one, Nat.factorization_one] at h
    change 0 = min (a.factorization q) (b.factorization q) at h
    exact h.symm
  have hcdf : min (c.factorization q) (d.factorization q) = 0 := by
    have h := congrArg (fun f ↦ f q) (Nat.factorization_gcd hc hd)
    rw [hcd.gcd_eq_one, Nat.factorization_one] at h
    change 0 = min (c.factorization q) (d.factorization q) at h
    exact h.symm
  rw [Nat.factorization_gcd (Nat.mul_ne_zero ha hc) (Nat.mul_ne_zero hb hd),
    Nat.factorization_mul ha hc, Nat.factorization_mul hb hd,
    Nat.factorization_mul (Nat.gcd_ne_zero_left ha) (Nat.gcd_ne_zero_left hb),
    Nat.factorization_gcd ha hd, Nat.factorization_gcd hb hc]
  change min (a.factorization q + c.factorization q)
      (b.factorization q + d.factorization q) =
    min (a.factorization q) (d.factorization q) +
      min (b.factorization q) (c.factorization q)
  omega


set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private lemma div_gcd_mul_right (x y c : ℕ) (hc : 0 < c) :
    (x * c) / (x * c).gcd (y * c) = x / x.gcd y := by
  rw [Nat.gcd_mul_right, Nat.mul_div_mul_right _ _ hc]


set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private lemma coprime_prime_sub {p α : ℕ} (hp : p.Prime) (hα : 0 < α)
    (hαp : α < p) : α.Coprime (p - α) := by
  rw [Nat.coprime_sub_self_right hαp.le]
  exact (hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hα hαp)).symm


set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private lemma factor_closeness {N α β d₁ d₂ : ℕ}
    (hα : 0 < α) (hβ : 0 < β) (hd₁ : 0 < d₁) (hd₂ : 0 < d₂)
    (hαβ : α.Coprime β) (hd : d₁.Coprime d₂)
    (hsq : N * N < 2 * (α * α))
    (hα₁₂ : (α * d₁) / (α * d₁).gcd (β * d₂) < N)
    (hα₂₁ : (α * d₂) / (α * d₂).gcd (β * d₁) < N)
    (hβ₁₂ : (β * d₁) / (β * d₁).gcd (α * d₂) < N)
    (hβ₂₁ : (β * d₂) / (β * d₂).gcd (α * d₁) < N) :
    d₁ = d₁.gcd α * d₁.gcd β ∧
    d₂ = d₂.gcd α * d₂.gcd β ∧
    α * d₁.gcd α < N * d₂.gcd α ∧
    α * d₂.gcd α < N * d₁.gcd α ∧
    β * d₁.gcd β < N * d₂.gcd β ∧
    β * d₂.gcd β < N * d₁.gcd β := by
  let X₁ := d₁.gcd α
  let Y₁ := d₁.gcd β
  let X₂ := d₂.gcd α
  let Y₂ := d₂.gcd β
  have hX₁ : 0 < X₁ := Nat.gcd_pos_of_pos_left α hd₁
  have hY₁ : 0 < Y₁ := Nat.gcd_pos_of_pos_left β hd₁
  have hX₂ : 0 < X₂ := Nat.gcd_pos_of_pos_left α hd₂
  have hY₂ : 0 < Y₂ := Nat.gcd_pos_of_pos_left β hd₂
  have hXY₁ : X₁ * Y₁ ∣ d₁ := by
    apply (hαβ.gcd_both d₁ d₁).mul_dvd_of_dvd_of_dvd
    · exact Nat.gcd_dvd_left d₁ α
    · exact Nat.gcd_dvd_left d₁ β
  have hXY₂ : X₂ * Y₂ ∣ d₂ := by
    apply (hαβ.gcd_both d₂ d₂).mul_dvd_of_dvd_of_dvd
    · exact Nat.gcd_dvd_left d₂ α
    · exact Nat.gcd_dvd_left d₂ β
  let Z₁ := d₁ / (X₁ * Y₁)
  let Z₂ := d₂ / (X₂ * Y₂)
  have hZ₁ : 0 < Z₁ := Nat.div_pos (Nat.le_of_dvd hd₁ hXY₁)
    (Nat.mul_pos hX₁ hY₁)
  have hZ₂ : 0 < Z₂ := Nat.div_pos (Nat.le_of_dvd hd₂ hXY₂)
    (Nat.mul_pos hX₂ hY₂)
  have hd₁eq : d₁ = X₁ * Y₁ * Z₁ := by
    simpa [Z₁, mul_comm] using (Nat.div_mul_cancel hXY₁).symm
  have hd₂eq : d₂ = X₂ * Y₂ * Z₂ := by
    simpa [Z₂, mul_comm] using (Nat.div_mul_cancel hXY₂).symm
  have hgα₁₂ : (α * d₁).gcd (β * d₂) = X₂ * Y₁ := by
    rw [gcd_mul_cross_of_coprime hα.ne' hβ.ne' hd₁.ne' hd₂.ne' hαβ hd]
    simp only [X₂, Y₁, Nat.gcd_comm]
  have hgα₂₁ : (α * d₂).gcd (β * d₁) = X₁ * Y₂ := by
    rw [gcd_mul_cross_of_coprime hα.ne' hβ.ne' hd₂.ne' hd₁.ne' hαβ hd.symm]
    simp only [X₁, Y₂, Nat.gcd_comm]
  have hgβ₁₂ : (β * d₁).gcd (α * d₂) = Y₂ * X₁ := by
    rw [gcd_mul_cross_of_coprime hβ.ne' hα.ne' hd₁.ne' hd₂.ne' hαβ.symm hd]
    simp only [Y₂, X₁, Nat.gcd_comm]
  have hgβ₂₁ : (β * d₂).gcd (α * d₁) = Y₁ * X₂ := by
    rw [gcd_mul_cross_of_coprime hβ.ne' hα.ne' hd₂.ne' hd₁.ne' hαβ.symm hd.symm]
    simp only [Y₁, X₂, Nat.gcd_comm]
  have hiα₁₂ : α * X₁ * Z₁ < N * X₂ := by
    rw [hgα₁₂, Nat.div_lt_iff_lt_mul (Nat.mul_pos hX₂ hY₁)] at hα₁₂
    rw [hd₁eq] at hα₁₂
    apply (Nat.mul_lt_mul_right hY₁).mp
    simpa only [mul_assoc, mul_comm, mul_left_comm] using hα₁₂
  have hiα₂₁ : α * X₂ * Z₂ < N * X₁ := by
    rw [hgα₂₁, Nat.div_lt_iff_lt_mul (Nat.mul_pos hX₁ hY₂)] at hα₂₁
    rw [hd₂eq] at hα₂₁
    apply (Nat.mul_lt_mul_right hY₂).mp
    simpa only [mul_assoc, mul_comm, mul_left_comm] using hα₂₁
  have hprod : α * α * (Z₁ * Z₂) < N * N := by
    have hm := mul_lt_mul hiα₁₂ hiα₂₁.le
      (Nat.mul_pos (Nat.mul_pos hα hX₂) hZ₂) (Nat.zero_le (N * X₂))
    have hm' : (α * α * (Z₁ * Z₂)) * (X₁ * X₂) <
        (N * N) * (X₁ * X₂) := by
      simpa only [mul_assoc, mul_comm, mul_left_comm] using hm
    exact (Nat.mul_lt_mul_right (Nat.mul_pos hX₁ hX₂)).mp hm'
  have hZone : Z₁ * Z₂ = 1 := by
    have hlt : α * α * (Z₁ * Z₂) < α * α * 2 := by
      exact hprod.trans (by simpa only [mul_comm] using hsq)
    have hlt' : Z₁ * Z₂ < 2 :=
      (Nat.mul_lt_mul_left (Nat.mul_pos hα hα)).mp hlt
    have hpos : 0 < Z₁ * Z₂ := Nat.mul_pos hZ₁ hZ₂
    omega
  have hz₁one : Z₁ = 1 := Nat.dvd_one.mp ⟨Z₂, hZone.symm⟩
  have hz₂one : Z₂ = 1 :=
    Nat.dvd_one.mp ⟨Z₁, by simpa [mul_comm] using hZone.symm⟩
  have hd₁fac : d₁ = X₁ * Y₁ := by simpa [hz₁one] using hd₁eq
  have hd₂fac : d₂ = X₂ * Y₂ := by simpa [hz₂one] using hd₂eq
  have hiβ₁₂ : β * Y₁ < N * Y₂ := by
    rw [hgβ₁₂, Nat.div_lt_iff_lt_mul (Nat.mul_pos hY₂ hX₁)] at hβ₁₂
    rw [hd₁fac] at hβ₁₂
    apply (Nat.mul_lt_mul_right hX₁).mp
    simpa only [mul_assoc, mul_comm, mul_left_comm] using hβ₁₂
  have hiβ₂₁ : β * Y₂ < N * Y₁ := by
    rw [hgβ₂₁, Nat.div_lt_iff_lt_mul (Nat.mul_pos hY₁ hX₂)] at hβ₂₁
    rw [hd₂fac] at hβ₂₁
    apply (Nat.mul_lt_mul_right hX₂).mp
    simpa only [mul_assoc, mul_comm, mul_left_comm] using hβ₂₁
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa only [X₁, Y₁] using hd₁fac
  · simpa only [X₂, Y₂] using hd₂fac
  · simpa only [X₁, X₂] using (by simpa [hz₁one] using hiα₁₂)
  · simpa only [X₁, X₂] using (by simpa [hz₂one] using hiα₂₁)
  · simpa only [Y₁, Y₂] using hiβ₁₂
  · simpa only [Y₁, Y₂] using hiβ₂₁


set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private lemma factor_closeness_of_counterexample (A : Finset ℕ)
    (hbad : ¬ GrahamBound A) {α β d₁ d₂ c : ℕ}
    (hα : 0 < α) (hβ : 0 < β) (hd₁ : 0 < d₁) (hd₂ : 0 < d₂) (hc : 0 < c)
    (hαβ : α.Coprime β) (hd : d₁.Coprime d₂)
    (hsq : A.card * A.card < 2 * (α * α))
    (hαd₁ : α * d₁ * c ∈ A) (hβd₁ : β * d₁ * c ∈ A)
    (hαd₂ : α * d₂ * c ∈ A) (hβd₂ : β * d₂ * c ∈ A) :
    d₁ = d₁.gcd α * d₁.gcd β ∧
    d₂ = d₂.gcd α * d₂.gcd β ∧
    α * d₁.gcd α < A.card * d₂.gcd α ∧
    α * d₂.gcd α < A.card * d₁.gcd α ∧
    β * d₁.gcd β < A.card * d₂.gcd β ∧
    β * d₂.gcd β < A.card * d₁.gcd β := by
  apply factor_closeness hα hβ hd₁ hd₂ hαβ hd hsq
  · have h := div_gcd_lt_card_of_not_grahamBound A hbad hαd₁ hβd₂
      (Nat.mul_ne_zero (Nat.mul_ne_zero hα.ne' hd₁.ne') hc.ne')
    simpa only [div_gcd_mul_right (α * d₁) (β * d₂) c hc] using h
  · have h := div_gcd_lt_card_of_not_grahamBound A hbad hαd₂ hβd₁
      (Nat.mul_ne_zero (Nat.mul_ne_zero hα.ne' hd₂.ne') hc.ne')
    simpa only [div_gcd_mul_right (α * d₂) (β * d₁) c hc] using h
  · have h := div_gcd_lt_card_of_not_grahamBound A hbad hβd₁ hαd₂
      (Nat.mul_ne_zero (Nat.mul_ne_zero hβ.ne' hd₁.ne') hc.ne')
    simpa only [div_gcd_mul_right (β * d₁) (α * d₂) c hc] using h
  · have h := div_gcd_lt_card_of_not_grahamBound A hbad hβd₂ hαd₁
      (Nat.mul_ne_zero (Nat.mul_ne_zero hβ.ne' hd₂.ne') hc.ne')
    simpa only [div_gcd_mul_right (β * d₂) (α * d₁) c hc] using h


set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private lemma gcd_quotients_sum_prime_of_folded_eq (A : Finset ℕ)
    (h₀ : 0 ∉ A) (hgcd : A.gcd id = 1) (hbad : ¬ GrahamBound A)
    {p a b : ℕ} (hp : p.Prime) (hlower : A.card < p)
    (ha : a ∈ A) (hb : b ∈ A) (hab : a ≠ b)
    (hfold : foldedResidue p a = foldedResidue p b) :
    a / a.gcd b + b / a.gcd b = p := by
  letI : Fact p.Prime := ⟨hp⟩
  have hpfree {x : ℕ} (hx : x ∈ A) : ¬p ∣ x :=
    prime_not_dvd_of_card_le A h₀ hgcd hbad hp (Nat.le_of_lt hlower) hx
  have ha0 : a ≠ 0 := fun hz ↦ h₀ (hz ▸ ha)
  have hb0 : b ≠ 0 := fun hz ↦ h₀ (hz ▸ hb)
  have hqa : a / a.gcd b < p :=
    (div_gcd_lt_card_of_not_grahamBound A hbad ha hb ha0).trans hlower
  have hqbRaw : b / b.gcd a < p :=
    (div_gcd_lt_card_of_not_grahamBound A hbad hb ha hb0).trans hlower
  have hqb : b / a.gcd b < p := by simpa [Nat.gcd_comm] using hqbRaw
  rcases foldedResidue_eq_iff hp.pos (hpfree ha) (hpfree hb) hfold with hsame | hsum
  · have hcast : (a : ZMod p) = (b : ZMod p) :=
      (ZMod.natCast_eq_natCast_iff' a b p).mpr hsame
    exact (hab (residue_inj_of_div_gcd_lt hp ha0 hb0 (hpfree ha)
      hqa hqb hcast)).elim
  · let g := a.gcd b
    let x := a / g
    let y := b / g
    have hgpos : 0 < g := Nat.gcd_pos_of_pos_left b (Nat.pos_of_ne_zero ha0)
    have hga : g * x = a := Nat.mul_div_cancel' (Nat.gcd_dvd_left a b)
    have hgb : g * y = b := Nat.mul_div_cancel' (Nat.gcd_dvd_right a b)
    have hpg : ¬p ∣ g := fun h ↦ (hpfree ha) (h.trans (Nat.gcd_dvd_left a b))
    have hcg0 : (g : ZMod p) ≠ 0 := by
      intro hz
      exact hpg ((ZMod.natCast_eq_zero_iff g p).mp hz)
    have hpab : p ∣ a + b := by
      apply Nat.dvd_of_mod_eq_zero
      rw [Nat.add_mod, hsum, Nat.mod_self]
    have hcastsum : (a : ZMod p) + (b : ZMod p) = 0 := by
      rw [← Nat.cast_add, ZMod.natCast_eq_zero_iff]
      exact hpab
    have hfactor : (g : ZMod p) * ((x : ZMod p) + (y : ZMod p)) = 0 := by
      rw [mul_add]
      calc
        (g : ZMod p) * x + (g : ZMod p) * y =
            ((g * x : ℕ) : ZMod p) + ((g * y : ℕ) : ZMod p) := by
              rw [Nat.cast_mul, Nat.cast_mul]
        _ = (a : ZMod p) + (b : ZMod p) := by rw [hga, hgb]
        _ = 0 := hcastsum
    have hxycast : (x : ZMod p) + (y : ZMod p) = 0 :=
      (mul_eq_zero.mp hfactor).resolve_left hcg0
    have hpxy : p ∣ x + y := by
      apply (ZMod.natCast_eq_zero_iff (x + y) p).mp
      simpa only [Nat.cast_add] using hxycast
    have hxpos : 0 < x :=
      Nat.div_pos (Nat.gcd_le_left b (Nat.pos_of_ne_zero ha0)) hgpos
    have hypos : 0 < y :=
      Nat.div_pos (Nat.gcd_le_right a (Nat.pos_of_ne_zero hb0)) hgpos
    have hxlt : x < p := by simpa only [x, g] using hqa
    have hylt : y < p := by simpa only [y, g] using hqb
    have hxy : x + y = p :=
      Nat.eq_of_dvd_of_lt_two_mul (by omega) hpxy (by omega)
    simpa only [g, x, y] using hxy


set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private lemma card_J_le_representationPairs (A : Finset ℕ) (h₀ : 0 ∉ A)
    (hgcd : A.gcd id = 1) (hbad : ¬ GrahamBound A) {p : ℕ} (hp : p.Prime)
    (hlower : A.card < p) (hupper : p < 2 * A.card) :
    (Finset.Icc ((p + 1) / 2) A.card).card ≤ (representationPairs A p).card := by
  classical
  have hpfree {a : ℕ} (ha : a ∈ A) : ¬p ∣ a :=
    prime_not_dvd_of_card_le A h₀ hgcd hbad hp (Nat.le_of_lt hlower) ha
  let R := A.filter fun a ↦ foldedMin A p a = a
  let E := A.filter fun a ↦ foldedMin A p a ≠ a
  have hpartition : R.card + E.card = A.card := by
    simpa only [R, E] using
      (Finset.card_filter_add_card_filter_not
        (s := A) (p := fun a ↦ foldedMin A p a = a))
  let color : {a // a ∈ R} → Fin (p / 2) := fun a ↦
    ⟨foldedResidue p a.1 - 1, by
      have haA : a.1 ∈ A := (Finset.mem_filter.mp a.2).1
      have hpos := foldedResidue_pos hp.pos (hpfree haA)
      have hle := foldedResidue_le_div_two (a := a.1) hp.pos
      omega⟩
  have hcolor : Function.Injective color := by
    intro a b hab
    apply Subtype.ext
    have haA : a.1 ∈ A := (Finset.mem_filter.mp a.2).1
    have hbA : b.1 ∈ A := (Finset.mem_filter.mp b.2).1
    have hapos := foldedResidue_pos hp.pos (hpfree haA)
    have hbpos := foldedResidue_pos hp.pos (hpfree hbA)
    have hval := congrArg Fin.val hab
    have hfold : foldedResidue p a.1 = foldedResidue p b.1 := by
      dsimp only [color] at hval
      omega
    have hmins := foldedMin_eq_of_color haA hbA hfold
    have harep : foldedMin A p a.1 = a.1 := (Finset.mem_filter.mp a.2).2
    have hbrep : foldedMin A p b.1 = b.1 := (Finset.mem_filter.mp b.2).2
    exact harep.symm.trans (hmins.trans hbrep)
  have hRcard : R.card ≤ p / 2 := by
    have hle := Fintype.card_le_of_injective color hcolor
    simpa using hle
  have hpne : p ≠ 2 := by
    intro hp2
    rw [hp2] at hlower hupper
    omega
  have hpmod : p % 2 = 1 := Nat.odd_iff.mp (hp.odd_of_ne_two hpne)
  have hJcard : (Finset.Icc ((p + 1) / 2) A.card).card = A.card - p / 2 := by
    rw [Nat.card_Icc]
    omega
  have hJleE : (Finset.Icc ((p + 1) / 2) A.card).card ≤ E.card := by
    rw [hJcard]
    omega
  let collisionMap : ℕ → ((α : ℕ) × ℕ) := fun a ↦
    ⟨a / (foldedMin A p a).gcd a, (foldedMin A p a).gcd a⟩
  have hmaps : Set.MapsTo collisionMap (↑E : Set ℕ) (↑(representationPairs A p)) := by
    intro a haE
    have haE' : a ∈ E := haE
    have haA : a ∈ A := (Finset.mem_filter.mp haE').1
    have hne : foldedMin A p a ≠ a := (Finset.mem_filter.mp haE').2
    let b := foldedMin A p a
    let g := b.gcd a
    have hbA : b ∈ A := foldedMin_mem haA
    have hfold : foldedResidue p b = foldedResidue p a := foldedMin_color haA
    have hble : b ≤ a := foldedMin_le haA haA rfl
    have hblt : b < a := hble.lt_of_ne hne
    have hb0 : b ≠ 0 := fun hz ↦ h₀ (hz ▸ hbA)
    have ha0 : a ≠ 0 := fun hz ↦ h₀ (hz ▸ haA)
    have hgpos : 0 < g := Nat.gcd_pos_of_pos_left a (Nat.pos_of_ne_zero hb0)
    have hgb : (b / g) * g = b := by
      exact Nat.div_mul_cancel (Nat.gcd_dvd_left b a)
    have hga : (a / g) * g = a := by
      exact Nat.div_mul_cancel (Nat.gcd_dvd_right b a)
    have hsum : b / g + a / g = p := by
      simpa only [b, g] using gcd_quotients_sum_prime_of_folded_eq A h₀ hgcd hbad hp
        hlower hbA haA hne hfold
    have hquotorder : b / g < a / g := by
      apply (Nat.mul_lt_mul_right hgpos).mp
      simpa only [hgb, hga] using hblt
    have hαpos : 0 < a / g := by omega
    have hαlower : (p + 1) / 2 ≤ a / g := by omega
    have hαlt : a / g < A.card := by
      have h := div_gcd_lt_card_of_not_grahamBound A hbad haA hbA ha0
      simpa only [g, Nat.gcd_comm] using h
    have hβ : p - a / g = b / g := by omega
    change (⟨a / g, g⟩ : (α : ℕ) × ℕ) ∈ representationPairs A p
    apply Finset.mem_sigma.mpr
    refine ⟨Finset.mem_Icc.mpr ⟨hαlower, hαlt.le⟩, ?_⟩
    rw [mem_representedMultipliers hαpos]
    refine ⟨hgpos, ?_, ?_⟩
    · rw [hga]
      exact haA
    rw [hβ]
    rw [hgb]
    exact hbA
  have hinj : Set.InjOn collisionMap (↑E : Set ℕ) := by
    intro a ha b hb hab
    have hprod := congrArg (fun z : (α : ℕ) × ℕ ↦ z.1 * z.2) hab
    dsimp only [collisionMap] at hprod
    calc
      a = (a / (foldedMin A p a).gcd a) * (foldedMin A p a).gcd a :=
        (Nat.div_mul_cancel (Nat.gcd_dvd_right (foldedMin A p a) a)).symm
      _ = (b / (foldedMin A p b).gcd b) * (foldedMin A p b).gcd b := hprod
      _ = b := Nat.div_mul_cancel (Nat.gcd_dvd_right (foldedMin A p b) b)
  exact hJleE.trans (Finset.card_le_card_of_injOn collisionMap hmaps hinj)


set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private lemma zero_card_le_representation_excess (A : Finset ℕ) (h₀ : 0 ∉ A)
    (hgcd : A.gcd id = 1) (hbad : ¬ GrahamBound A) {p : ℕ} (hp : p.Prime)
    (hlower : A.card < p) (hupper : p < 2 * A.card) :
    ((Finset.Icc ((p + 1) / 2) A.card).filter fun α ↦
        representationCount A p α = 0).card ≤
      ((Finset.Icc ((p + 1) / 2) A.card).filter fun α ↦
        2 ≤ representationCount A p α).sum fun α ↦ representationCount A p α - 1 := by
  apply zero_card_le_excess
  calc
    (Finset.Icc ((p + 1) / 2) A.card).card ≤
        (representationPairs A p).card :=
      card_J_le_representationPairs A h₀ hgcd hbad hp hlower hupper
    _ = (Finset.Icc ((p + 1) / 2) A.card).sum
        (representationCount A p) := by
      rw [representationPairs, Finset.card_sigma]
      rfl


set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private lemma lcm_div_gcd_eq (a : ℕ) (ha : a ≠ 0) (S : Finset ℕ) :
    S.lcm (fun b ↦ a / a.gcd b) = a / a.gcd (S.gcd id) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [Nat.div_self (Nat.pos_of_ne_zero ha)]
  | @insert b S hb ih =>
      rw [Finset.lcm_insert, Finset.gcd_insert, ih]
      change Nat.lcm (a / a.gcd b) (a / a.gcd (S.gcd id)) =
        a / a.gcd (b.gcd (S.gcd id))
      rw [Nat.div_lcm_eq_div_gcd (Nat.gcd_dvd_left a b)
        (Nat.gcd_dvd_left a (S.gcd id))]
      have hden : (a.gcd b).gcd (a.gcd (S.gcd id)) =
          a.gcd (b.gcd (S.gcd id)) := by
        rw [Nat.gcd_assoc, Nat.gcd_left_comm b a (S.gcd id), ← Nat.gcd_assoc,
          Nat.gcd_self]
      rw [hden]


set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private lemma normalize_represented_dvd_product (A : Finset ℕ)
    (hbad : ¬ GrahamBound A) {α β : ℕ}
    (hα : 0 < α) (hβ : 0 < β) (hαβ : α.Coprime β)
    (hsq : A.card * A.card < 2 * (α * α))
    (hD : (representedMultipliers A α β).Nonempty) :
    ∀ d ∈ normalize (representedMultipliers A α β), d ∣ α * β := by
  classical
  let D := representedMultipliers A α β
  let B := normalize D
  let c := D.gcd id
  have hD₀ : 0 ∉ D := representedMultipliers_nonzero hα
  have hc : 0 < c := gcd_pos D hD₀ hD
  have hBgcd : B.gcd id = 1 := normalize_gcd D hD₀ hD
  have hrepresented : ∀ {d}, d ∈ B →
      0 < d ∧ α * d * c ∈ A ∧ β * d * c ∈ A := by
    intro d hd
    change d ∈ D.image (fun e ↦ e / D.gcd id) at hd
    obtain ⟨e, heD, rfl⟩ := Finset.mem_image.mp hd
    have he := (mem_representedMultipliers hα).mp heD
    have hce : D.gcd id ∣ e := Finset.gcd_dvd heD
    have heq : e / D.gcd id * D.gcd id = e := Nat.div_mul_cancel hce
    refine ⟨?_, ?_, ?_⟩
    · exact Nat.div_pos (Nat.le_of_dvd he.1 hce) hc
    · change α * (e / D.gcd id) * D.gcd id ∈ A
      rw [mul_assoc, heq]
      exact he.2.1
    · change β * (e / D.gcd id) * D.gcd id ∈ A
      rw [mul_assoc, heq]
      exact he.2.2
  intro d hdB
  have hdpos := (hrepresented hdB).1
  have hlocal : ∀ e ∈ B, d / d.gcd e ∣ α * β := by
    intro e heB
    have hepos := (hrepresented heB).1
    let g := d.gcd e
    let d' := d / g
    let e' := e / g
    have hg : 0 < g := Nat.gcd_pos_of_pos_left e hdpos
    have hd' : 0 < d' := Nat.div_pos (Nat.gcd_le_left e hdpos) hg
    have he' : 0 < e' := Nat.div_pos (Nat.gcd_le_right d hepos) hg
    have hcop : d'.Coprime e' := Nat.coprime_div_gcd_div_gcd hg
    have hdexpand : d' * (g * c) = d * c := by
      calc
        d' * (g * c) = (d' * g) * c := by simp only [mul_assoc]
        _ = d * c := by rw [Nat.div_mul_cancel (Nat.gcd_dvd_left d e)]
    have heexpand : e' * (g * c) = e * c := by
      calc
        e' * (g * c) = (e' * g) * c := by simp only [mul_assoc]
        _ = e * c := by rw [Nat.div_mul_cancel (Nat.gcd_dvd_right d e)]
    have hfac := factor_closeness_of_counterexample A hbad hα hβ hd' he'
      (Nat.mul_pos hg hc) hαβ hcop hsq
      (by rw [mul_assoc, hdexpand, ← mul_assoc]; exact (hrepresented hdB).2.1)
      (by rw [mul_assoc, hdexpand, ← mul_assoc]; exact (hrepresented hdB).2.2)
      (by rw [mul_assoc, heexpand, ← mul_assoc]; exact (hrepresented heB).2.1)
      (by rw [mul_assoc, heexpand, ← mul_assoc]; exact (hrepresented heB).2.2)
    change d' ∣ α * β
    rw [hfac.1]
    exact Nat.mul_dvd_mul (Nat.gcd_dvd_right d' α) (Nat.gcd_dvd_right d' β)
  have hlcm : B.lcm (fun e ↦ d / d.gcd e) ∣ α * β := Finset.lcm_dvd hlocal
  rw [lcm_div_gcd_eq d hdpos.ne' B, hBgcd, Nat.gcd_one_right, Nat.div_one] at hlcm
  exact hlcm


set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private lemma gcd_div_gcd_eq_component {α β d e : ℕ}
    (hαβ : α.Coprime β) (hd : 0 < d) (he : 0 < e)
    (hdfac : d = d.gcd α * d.gcd β)
    (hefac : e = e.gcd α * e.gcd β) :
    (d / d.gcd e).gcd α = d.gcd α / (d.gcd α).gcd (e.gcd α) := by
  let u := d.gcd α
  let v := d.gcd β
  let x := e.gcd α
  let y := e.gcd β
  have hu : 0 < u := Nat.gcd_pos_of_pos_left α hd
  have hv : 0 < v := Nat.gcd_pos_of_pos_left β hd
  have hx : 0 < x := Nat.gcd_pos_of_pos_left α he
  have hy : 0 < y := Nat.gcd_pos_of_pos_left β he
  have huα : u ∣ α := Nat.gcd_dvd_right d α
  have hvβ : v ∣ β := Nat.gcd_dvd_right d β
  have hxα : x ∣ α := Nat.gcd_dvd_right e α
  have hyβ : y ∣ β := Nat.gcd_dvd_right e β
  have huy : u.Coprime y := Nat.Coprime.of_dvd huα hyβ hαβ
  have hvx : v.Coprime x := Nat.Coprime.of_dvd hvβ hxα hαβ.symm
  have hgde : d.gcd e = u.gcd x * v.gcd y := by
    rw [hdfac, hefac]
    change (u * v).gcd (x * y) = u.gcd x * v.gcd y
    rw [mul_comm x y,
      gcd_mul_cross_of_coprime hu.ne' hy.ne' hv.ne' hx.ne' huy hvx]
    simp only [Nat.gcd_comm y v]
  have hdiv : d / d.gcd e =
      (u / u.gcd x) * (v / v.gcd y) := by
    rw [hgde, hdfac]
    exact (Nat.div_mul_div_comm (Nat.gcd_dvd_left u x)
      (Nat.gcd_dvd_left v y)).symm
  have huv : u / u.gcd x ∣ α :=
    (Nat.div_dvd_of_dvd (Nat.gcd_dvd_left u x)).trans huα
  have hvv : v / v.gcd y ∣ β :=
    (Nat.div_dvd_of_dvd (Nat.gcd_dvd_left v y)).trans hvβ
  have hcop : (v / v.gcd y).Coprime α :=
    Nat.Coprime.of_dvd hvv dvd_rfl hαβ.symm
  rw [hdiv, mul_comm]
  exact Nat.gcd_mul_of_coprime_of_dvd hcop huv


set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private lemma component_eq_of_gap_square_lt {N α x y : ℕ}
    (hα : 0 < α) (hαN : α ≤ N)
    (hx : 0 < x) (hy : 0 < y) (hxα : x ∣ α) (hyα : y ∣ α)
    (hgap : (N - α) * (N - α) < α)
    (hxy : α * (x / x.gcd y) < N * (y / x.gcd y))
    (hyx : α * (y / x.gcd y) < N * (x / x.gcd y)) : x = y := by
  let g := x.gcd y
  let X := x / g
  let Y := y / g
  have hg : 0 < g := Nat.gcd_pos_of_pos_left y hx
  have hX : 0 < X := Nat.div_pos (Nat.gcd_le_left y hx) hg
  have hY : 0 < Y := Nat.div_pos (Nat.gcd_le_right x hy) hg
  have hcop : X.Coprime Y := Nat.coprime_div_gcd_div_gcd hg
  have hXα : X ∣ α := (Nat.div_dvd_of_dvd (Nat.gcd_dvd_left x y)).trans hxα
  have hYα : Y ∣ α := (Nat.div_dvd_of_dvd (Nat.gcd_dvd_right x y)).trans hyα
  have hprod : X * Y ∣ α := hcop.mul_dvd_of_dvd_of_dvd hXα hYα
  have hprodLe : X * Y ≤ α := Nat.le_of_dvd hα hprod
  have hNsplit : N - α + α = N := Nat.sub_add_cancel hαN
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hXY : X < Y :=
      (Nat.div_lt_div_right hg.ne' (Nat.gcd_dvd_left x y)
        (Nat.gcd_dvd_right x y)).mpr hlt
    have hstep : α * (X + 1) < N * X := by
      apply (Nat.mul_le_mul_left α (Nat.succ_le_iff.mpr hXY)).trans_lt
      simpa only [g, X, Y] using hyx
    have hAX : α < (N - α) * X := by
      rw [← hNsplit, add_mul, mul_add] at hstep
      omega
    have hXsq : X * X ≤ α :=
      (Nat.mul_le_mul_left X hXY.le).trans hprodLe
    have hm := mul_lt_mul hgap hXsq
      (Nat.mul_pos hX hX) (Nat.zero_le α)
    have hm' : ((N - α) * X) * ((N - α) * X) < α * α := by
      simpa only [mul_assoc, mul_comm, mul_left_comm] using hm
    exact (Nat.not_lt_of_ge (Nat.mul_self_lt_mul_self hAX).le) hm'
  · have hYX : Y < X :=
      (Nat.div_lt_div_right hg.ne' (Nat.gcd_dvd_right x y)
        (Nat.gcd_dvd_left x y)).mpr hgt
    have hstep : α * (Y + 1) < N * Y := by
      apply (Nat.mul_le_mul_left α (Nat.succ_le_iff.mpr hYX)).trans_lt
      simpa only [g, X, Y] using hxy
    have hAY : α < (N - α) * Y := by
      rw [← hNsplit, add_mul, mul_add] at hstep
      omega
    have hYsq : Y * Y ≤ α :=
      (Nat.mul_le_mul_left Y hYX.le).trans (by
        simpa only [mul_comm X Y] using hprodLe)
    have hm := mul_lt_mul hgap hYsq
      (Nat.mul_pos hY hY) (Nat.zero_le α)
    have hm' : ((N - α) * Y) * ((N - α) * Y) < α * α := by
      simpa only [mul_assoc, mul_comm, mul_left_comm] using hm
    exact (Nat.not_lt_of_ge (Nat.mul_self_lt_mul_self hAY).le) hm'


set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private lemma scaled_component_closeness (A : Finset ℕ)
    (hbad : ¬ GrahamBound A) {α β d e c : ℕ}
    (hα : 0 < α) (hβ : 0 < β) (hd : 0 < d) (he : 0 < e) (hc : 0 < c)
    (hαβ : α.Coprime β)
    (hsq : A.card * A.card < 2 * (α * α))
    (hdfac : d = d.gcd α * d.gcd β)
    (hefac : e = e.gcd α * e.gcd β)
    (hαd : α * d * c ∈ A) (hβd : β * d * c ∈ A)
    (hαe : α * e * c ∈ A) (hβe : β * e * c ∈ A) :
    α * (d.gcd α / (d.gcd α).gcd (e.gcd α)) <
        A.card * (e.gcd α / (d.gcd α).gcd (e.gcd α)) ∧
    α * (e.gcd α / (d.gcd α).gcd (e.gcd α)) <
        A.card * (d.gcd α / (d.gcd α).gcd (e.gcd α)) ∧
    β * (d.gcd β / (d.gcd β).gcd (e.gcd β)) <
        A.card * (e.gcd β / (d.gcd β).gcd (e.gcd β)) ∧
    β * (e.gcd β / (d.gcd β).gcd (e.gcd β)) <
        A.card * (d.gcd β / (d.gcd β).gcd (e.gcd β)) := by
  let g := d.gcd e
  let d' := d / g
  let e' := e / g
  have hg : 0 < g := Nat.gcd_pos_of_pos_left e hd
  have hd' : 0 < d' := Nat.div_pos (Nat.gcd_le_left e hd) hg
  have he' : 0 < e' := Nat.div_pos (Nat.gcd_le_right d he) hg
  have hcop : d'.Coprime e' := Nat.coprime_div_gcd_div_gcd hg
  have hdexpand : d' * (g * c) = d * c := by
    calc
      d' * (g * c) = (d' * g) * c := by rw [mul_assoc]
      _ = d * c := by rw [Nat.div_mul_cancel (Nat.gcd_dvd_left d e)]
  have heexpand : e' * (g * c) = e * c := by
    calc
      e' * (g * c) = (e' * g) * c := by rw [mul_assoc]
      _ = e * c := by rw [Nat.div_mul_cancel (Nat.gcd_dvd_right d e)]
  have hfac := factor_closeness_of_counterexample A hbad hα hβ hd' he'
    (Nat.mul_pos hg hc) hαβ hcop hsq
    (by rw [mul_assoc, hdexpand, ← mul_assoc]; exact hαd)
    (by rw [mul_assoc, hdexpand, ← mul_assoc]; exact hβd)
    (by rw [mul_assoc, heexpand, ← mul_assoc]; exact hαe)
    (by rw [mul_assoc, heexpand, ← mul_assoc]; exact hβe)
  have hdα : d'.gcd α = d.gcd α / (d.gcd α).gcd (e.gcd α) :=
    gcd_div_gcd_eq_component hαβ hd he hdfac hefac
  have heα : e'.gcd α = e.gcd α / (d.gcd α).gcd (e.gcd α) := by
    simpa only [e', g, Nat.gcd_comm e d,
      Nat.gcd_comm (e.gcd α) (d.gcd α)] using
      (gcd_div_gcd_eq_component hαβ he hd hefac hdfac)
  have hdβ : d'.gcd β = d.gcd β / (d.gcd β).gcd (e.gcd β) :=
    gcd_div_gcd_eq_component hαβ.symm hd he
      (by simpa only [mul_comm] using hdfac)
      (by simpa only [mul_comm] using hefac)
  have heβ : e'.gcd β = e.gcd β / (d.gcd β).gcd (e.gcd β) := by
    simpa only [e', g, Nat.gcd_comm e d,
      Nat.gcd_comm (e.gcd β) (d.gcd β)] using
      (gcd_div_gcd_eq_component hαβ.symm he hd
        (by simpa only [mul_comm] using hefac)
        (by simpa only [mul_comm] using hdfac))
  have hα₁ := hfac.2.2.1
  have hα₂ := hfac.2.2.2.1
  have hβ₁ := hfac.2.2.2.2.1
  have hβ₂ := hfac.2.2.2.2.2
  rw [hdα, heα] at hα₁ hα₂
  rw [hdβ, heβ] at hβ₁ hβ₂
  exact ⟨hα₁, hα₂, hβ₁, hβ₂⟩


set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private lemma triple_product_dvd_mul_pairwise_gcds {n x y z : ℕ}
    (hn : 0 < n) (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (hxn : x ∣ n) (hyn : y ∣ n) (hzn : z ∣ n)
    (hxyz : x.gcd (y.gcd z) = 1) :
    x * y * z ∣ n * x.gcd y * x.gcd z * y.gcd z := by
  rw [← Nat.factorization_le_iff_dvd
    (Nat.mul_ne_zero (Nat.mul_ne_zero hx.ne' hy.ne') hz.ne')
    (Nat.mul_ne_zero
      (Nat.mul_ne_zero (Nat.mul_ne_zero hn.ne'
        (Nat.gcd_pos_of_pos_left y hx).ne')
        (Nat.gcd_pos_of_pos_left z hx).ne')
      (Nat.gcd_pos_of_pos_left z hy).ne')]
  intro q
  have hxn' := (Nat.factorization_le_iff_dvd hx.ne' hn.ne').mpr hxn q
  have hyn' := (Nat.factorization_le_iff_dvd hy.ne' hn.ne').mpr hyn q
  have hzn' := (Nat.factorization_le_iff_dvd hz.ne' hn.ne').mpr hzn q
  have hmin := congrArg (fun f : ℕ →₀ ℕ ↦ f q)
    (Nat.factorization_gcd hx.ne'
      (Nat.gcd_pos_of_pos_left z hy).ne')
  rw [hxyz] at hmin
  simp only [Nat.factorization_one, Finsupp.inf_apply,
    Nat.factorization_gcd hy.ne' hz.ne'] at hmin
  rw [Nat.factorization_mul (Nat.mul_ne_zero hx.ne' hy.ne') hz.ne',
    Nat.factorization_mul hx.ne' hy.ne',
    Nat.factorization_mul
      (Nat.mul_ne_zero
        (Nat.mul_ne_zero hn.ne' (Nat.gcd_pos_of_pos_left y hx).ne')
        (Nat.gcd_pos_of_pos_left z hx).ne')
      (Nat.gcd_pos_of_pos_left z hy).ne',
    Nat.factorization_mul
      (Nat.mul_ne_zero hn.ne' (Nat.gcd_pos_of_pos_left y hx).ne')
      (Nat.gcd_pos_of_pos_left z hx).ne',
    Nat.factorization_mul hn.ne' (Nat.gcd_pos_of_pos_left y hx).ne',
    Nat.factorization_gcd hx.ne' hy.ne',
    Nat.factorization_gcd hx.ne' hz.ne',
    Nat.factorization_gcd hy.ne' hz.ne']
  simp only [Finsupp.add_apply, Finsupp.inf_apply]
  omega


set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private lemma reduced_divisors_diff_eq_one {N β y z : ℕ}
    (hβ : 0 < β) (hβN : β ≤ N)
    (hy : 0 < y) (hz : 0 < z) (hyz : y < z)
    (hyβ : y ∣ β) (hzβ : z ∣ β)
    (hgap : (N - β) * (N - β) ≤ 4 * N)
    (hclose : β * (z / y.gcd z) < N * (y / y.gcd z)) :
    z / y.gcd z = y / y.gcd z + 1 := by
  let g := y.gcd z
  let u := y / g
  let v := z / g
  let k := v - u
  have hg : 0 < g := Nat.gcd_pos_of_pos_left z hy
  have hu : 0 < u := Nat.div_pos (Nat.gcd_le_left z hy) hg
  have hv : 0 < v := Nat.div_pos (Nat.gcd_le_right y hz) hg
  have huv : u < v :=
    (Nat.div_lt_div_right hg.ne' (Nat.gcd_dvd_left y z)
      (Nat.gcd_dvd_right y z)).mpr hyz
  have hk : 0 < k := Nat.sub_pos_of_lt huv
  have hvsplit : u + k = v := Nat.add_sub_of_le huv.le
  have hcop : u.Coprime v := Nat.coprime_div_gcd_div_gcd hg
  have huβ : u ∣ β := (Nat.div_dvd_of_dvd (Nat.gcd_dvd_left y z)).trans hyβ
  have hvβ : v ∣ β := (Nat.div_dvd_of_dvd (Nat.gcd_dvd_right y z)).trans hzβ
  have huvβ : u * v ∣ β := hcop.mul_dvd_of_dvd_of_dvd huβ hvβ
  have huvle : u * v ≤ β := Nat.le_of_dvd hβ huvβ
  have hN : 0 < N := hβ.trans_le hβN
  have hNsplit : N - β + β = N := Nat.sub_add_cancel hβN
  have hβk : β * k < (N - β) * u := by
    change β * v < N * u at hclose
    rw [← hvsplit, mul_add, ← hNsplit, add_mul] at hclose
    omega
  have hNk : N * k < (N - β) * v := by
    calc
      N * k = (β + (N - β)) * k := by rw [add_comm, hNsplit]
      _ = β * k + (N - β) * k := by rw [add_mul]
      _ < (N - β) * u + (N - β) * k :=
        Nat.add_lt_add_right hβk _
      _ = (N - β) * v := by rw [← hvsplit, mul_add]
  have hm := mul_lt_mul hβk hNk.le (Nat.mul_pos hN hk)
    (Nat.zero_le ((N - β) * u))
  have hm' : β * N * (k * k) <
      ((N - β) * (N - β)) * (u * v) := by
    simpa only [mul_assoc, mul_comm, mul_left_comm] using hm
  have hright : ((N - β) * (N - β)) * (u * v) ≤
      (4 * N) * β := Nat.mul_le_mul hgap huvle
  have hkk : k * k < 4 := by
    apply (Nat.mul_lt_mul_left (Nat.mul_pos hβ hN)).mp
    simpa only [mul_assoc, mul_comm, mul_left_comm] using hm'.trans_le hright
  have hkone : k = 1 := by
    have hklt : k < 2 := Nat.mul_self_lt_mul_self_iff.mp (by
      simpa only [show 2 * 2 = 4 by norm_num] using hkk)
    omega
  simpa only [u, v, k, hkone] using hvsplit.symm


set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private lemma spacing_polynomial_contradiction {N δ a b c : ℕ}
    (hN : 10 ≤ N) (hδ : 0 < δ) (ha : 0 < a) (hc : 0 < c)
    (hb : a + c = b) (hgap : δ * δ ≤ 4 * N)
    (hmain : (b * N) * (b * N) <
      (a * c * δ) * (δ * δ) + (b * N) * (c * δ)) : False := by
  have hNpos : 0 < N := by omega
  have hbpos : 0 < b := by omega
  let K := 4 * a + b
  have hfirst : (a * c * δ) * (δ * δ) ≤
      (a * c * δ) * (4 * N) := Nat.mul_le_mul_left _ hgap
  have hsmall : b * b * N < c * δ * K := by
    apply (Nat.mul_lt_mul_left hNpos).mp
    have ht := hmain.trans_le (Nat.add_le_add_right hfirst _)
    simpa only [K, mul_assoc, mul_comm, mul_left_comm,
      Nat.mul_add, Nat.add_mul] using ht
  have hsquare := Nat.mul_self_lt_mul_self hsmall
  have hright : (c * δ * K) * (c * δ * K) ≤
      4 * N * (c * c * (K * K)) := by
    have := Nat.mul_le_mul_left (c * c * (K * K)) hgap
    simpa only [mul_assoc, mul_comm, mul_left_comm] using this
  have hcore : b * b * b * b * N < 4 * c * c * (K * K) := by
    apply (Nat.mul_lt_mul_left hNpos).mp
    simpa only [mul_assoc, mul_comm, mul_left_comm] using
      hsquare.trans_le hright
  have hmax : 16 * c * K ≤ 25 * (b * b) := by
    have hs : 0 ≤ (5 * (a : ℤ) - 3 * (c : ℤ)) ^ 2 := sq_nonneg _
    dsimp only [K]
    nlinarith
  have hmaxsq := Nat.mul_le_mul hmax hmax
  have hmaxsq' : 256 * (c * c * (K * K)) ≤
      625 * (b * b * b * b) := by
    calc
      256 * (c * c * (K * K)) = (16 * c * K) * (16 * c * K) := by ring
      _ ≤ (25 * (b * b)) * (25 * (b * b)) := hmaxsq
      _ = 625 * (b * b * b * b) := by ring
  have hscaled := (Nat.mul_lt_mul_left (by norm_num : 0 < 256)).mpr hcore
  have hfinal : 256 * N * (b * b * b * b) <
      2500 * (b * b * b * b) := by
    calc
      256 * N * (b * b * b * b) =
          256 * (b * b * b * b * N) := by
            simp only [mul_assoc, mul_comm, mul_left_comm]
      _ < 256 * (4 * c * c * (K * K)) := hscaled
      _ ≤ 4 * (625 * (b * b * b * b)) := by
        simpa only [mul_assoc, mul_comm, mul_left_comm] using
          Nat.mul_le_mul_left 4 hmaxsq'
      _ = 2500 * (b * b * b * b) := by ring
  have hpowpos : 0 < b * b * b * b := by positivity
  have : 256 * N < 2500 := by
    apply (Nat.mul_lt_mul_right hpowpos).mp
    simpa only [mul_assoc, mul_comm, mul_left_comm] using hfinal
  omega


set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private lemma no_three_close_divisors {N β y₁ y₂ y₃ : ℕ}
    (hN : 10 ≤ N) (hβ : 0 < β) (hβN : β < N)
    (hy₁ : 0 < y₁) (hy₂ : 0 < y₂) (hy₃ : 0 < y₃)
    (h₁₂ : y₁ < y₂) (h₂₃ : y₂ < y₃)
    (hy₁β : y₁ ∣ β) (hy₂β : y₂ ∣ β) (hy₃β : y₃ ∣ β)
    (hgcd : y₁.gcd (y₂.gcd y₃) = 1)
    (hgap : (N - β) * (N - β) ≤ 4 * N)
    (hclose₁₂ : β * (y₂ / y₁.gcd y₂) < N * (y₁ / y₁.gcd y₂))
    (hclose₁₃ : β * (y₃ / y₁.gcd y₃) < N * (y₁ / y₁.gcd y₃))
    (hclose₂₃ : β * (y₃ / y₂.gcd y₃) < N * (y₂ / y₂.gcd y₃)) :
    False := by
  let a := y₁.gcd y₂
  let b := y₁.gcd y₃
  let c := y₂.gcd y₃
  let δ := N - β
  have ha : 0 < a := Nat.gcd_pos_of_pos_left y₂ hy₁
  have hb : 0 < b := Nat.gcd_pos_of_pos_left y₃ hy₁
  have hc : 0 < c := Nat.gcd_pos_of_pos_left y₃ hy₂
  have hδ : 0 < δ := Nat.sub_pos_of_lt hβN
  have hdiff₁₂ : y₂ / a = y₁ / a + 1 := by
    exact reduced_divisors_diff_eq_one hβ hβN.le hy₁ hy₂ h₁₂
      hy₁β hy₂β hgap hclose₁₂
  have hdiff₁₃ : y₃ / b = y₁ / b + 1 := by
    exact reduced_divisors_diff_eq_one hβ hβN.le hy₁ hy₃ (h₁₂.trans h₂₃)
      hy₁β hy₃β hgap hclose₁₃
  have hdiff₂₃ : y₃ / c = y₂ / c + 1 := by
    exact reduced_divisors_diff_eq_one hβ hβN.le hy₂ hy₃ h₂₃
      hy₂β hy₃β hgap hclose₂₃
  have hy₂eq : y₂ = y₁ + a := by
    calc
      y₂ = (y₂ / a) * a := (Nat.div_mul_cancel (Nat.gcd_dvd_right y₁ y₂)).symm
      _ = (y₁ / a + 1) * a := by rw [hdiff₁₂]
      _ = y₁ + a := by rw [add_mul, Nat.div_mul_cancel (Nat.gcd_dvd_left y₁ y₂)]; simp
  have hy₃eq₁ : y₃ = y₁ + b := by
    calc
      y₃ = (y₃ / b) * b := (Nat.div_mul_cancel (Nat.gcd_dvd_right y₁ y₃)).symm
      _ = (y₁ / b + 1) * b := by rw [hdiff₁₃]
      _ = y₁ + b := by rw [add_mul, Nat.div_mul_cancel (Nat.gcd_dvd_left y₁ y₃)]; simp
  have hy₃eq₂ : y₃ = y₂ + c := by
    calc
      y₃ = (y₃ / c) * c := (Nat.div_mul_cancel (Nat.gcd_dvd_right y₂ y₃)).symm
      _ = (y₂ / c + 1) * c := by rw [hdiff₂₃]
      _ = y₂ + c := by rw [add_mul, Nat.div_mul_cancel (Nat.gcd_dvd_left y₂ y₃)]; simp
  have habc : a + c = b := by omega
  have hNsplit : δ + β = N := Nat.sub_add_cancel hβN.le
  have hβb : β * b < δ * y₁ := by
    have hbase : β < δ * (y₁ / b) := by
      change β * (y₃ / b) < N * (y₁ / b) at hclose₁₃
      rw [hdiff₁₃] at hclose₁₃
      rw [← hNsplit, add_mul, mul_add] at hclose₁₃
      omega
    have hm := (Nat.mul_lt_mul_right hb).mpr hbase
    calc
      β * b < (δ * (y₁ / b)) * b := hm
      _ = δ * ((y₁ / b) * b) := by rw [mul_assoc]
      _ = δ * y₁ := by rw [Nat.div_mul_cancel (Nat.gcd_dvd_left y₁ y₃)]
  have hNb : N * b < δ * y₃ := by
    calc
      N * b = (β + δ) * b := by rw [add_comm, hNsplit]
      _ = β * b + δ * b := by rw [add_mul]
      _ < δ * y₁ + δ * b := Nat.add_lt_add_right hβb _
      _ = δ * y₃ := by rw [hy₃eq₁, mul_add]
  have hNbmid : N * b < δ * y₂ + δ * c := by
    simpa only [hy₃eq₂, mul_add] using hNb
  have hprodDvd : y₁ * y₂ * y₃ ∣ β * a * b * c := by
    exact triple_product_dvd_mul_pairwise_gcds hβ hy₁ hy₂ hy₃
      hy₁β hy₂β hy₃β hgcd
  have hprodLe : y₁ * y₂ * y₃ ≤ β * a * b * c :=
    Nat.le_of_dvd (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hβ ha) hb) hc) hprodDvd
  let P := (β * b) * (N * b)
  have hP : 0 < P := by positivity
  have hpair : P < (δ * y₁) * (δ * y₃) := by
    exact mul_lt_mul hβb hNb.le (Nat.mul_pos (by omega) hb)
      (Nat.zero_le (δ * y₁))
  have hpairY₂ : P * (δ * y₂) <
      ((δ * y₁) * (δ * y₃)) * (δ * y₂) := by
    exact (Nat.mul_lt_mul_right (Nat.mul_pos hδ hy₂)).mpr hpair
  have hlarge : P * (N * b) <
      (δ * δ * δ) * (y₁ * y₂ * y₃) + P * (δ * c) := by
    calc
      P * (N * b) < P * (δ * y₂ + δ * c) :=
        (Nat.mul_lt_mul_left hP).mpr hNbmid
      _ = P * (δ * y₂) + P * (δ * c) := by rw [mul_add]
      _ < ((δ * y₁) * (δ * y₃)) * (δ * y₂) + P * (δ * c) :=
        Nat.add_lt_add_right hpairY₂ _
      _ = (δ * δ * δ) * (y₁ * y₂ * y₃) + P * (δ * c) := by
        simp only [mul_assoc, mul_comm, mul_left_comm]
  have hlarge' : P * (N * b) <
      (δ * δ * δ) * (β * a * b * c) + P * (δ * c) :=
    hlarge.trans_le (Nat.add_le_add_right
      (Nat.mul_le_mul_left (δ * δ * δ) hprodLe) _)
  have hmain : (b * N) * (b * N) <
      (a * c * δ) * (δ * δ) + (b * N) * (c * δ) := by
    apply (Nat.mul_lt_mul_left (Nat.mul_pos hβ hb)).mp
    calc
      (β * b) * ((b * N) * (b * N)) = P * (N * b) := by
        simp only [P]
        ring
      _ < (δ * δ * δ) * (β * a * b * c) + P * (δ * c) := hlarge'
      _ = (β * b) *
          ((a * c * δ) * (δ * δ) + (b * N) * (c * δ)) := by
        simp only [P]
        ring
  exact spacing_polynomial_contradiction hN hδ ha hc habc hgap hmain


set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private lemma exists_increasing_permutation {x y z : ℕ}
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    ∃ a b c, a < b ∧ b < c ∧ ({a, b, c} : Finset ℕ) = {x, y, z} := by
  by_cases h₁ : x < y
  · by_cases h₂ : y < z
    · exact ⟨x, y, z, h₁, h₂, rfl⟩
    · by_cases h₃ : x < z
      · refine ⟨x, z, y, h₃, by omega, ?_⟩
        ext w
        simp only [Finset.mem_insert, Finset.mem_singleton]
        tauto
      · refine ⟨z, x, y, by omega, h₁, ?_⟩
        ext w
        simp only [Finset.mem_insert, Finset.mem_singleton]
        tauto
  · by_cases h₂ : x < z
    · refine ⟨y, x, z, by omega, h₂, ?_⟩
      ext w
      simp only [Finset.mem_insert, Finset.mem_singleton]
      tauto
    · by_cases h₃ : y < z
      · refine ⟨y, z, x, h₃, by omega, ?_⟩
        ext w
        simp only [Finset.mem_insert, Finset.mem_singleton]
        tauto
      · refine ⟨z, y, x, by omega, by omega, ?_⟩
        ext w
        simp only [Finset.mem_insert, Finset.mem_singleton]
        tauto


set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private lemma representationCount_le_two_of_gaps (A : Finset ℕ)
    (hbad : ¬ GrahamBound A) {p α : ℕ} (hp : p.Prime)
    (hN : 10 ≤ A.card) (hα : 0 < α) (hαN : α ≤ A.card)
    (hαp : α < p) (hβN : p - α < A.card)
    (hsq : A.card * A.card < 2 * (α * α))
    (hgapα : (A.card - α) * (A.card - α) < α)
    (hgapβ : (A.card - (p - α)) * (A.card - (p - α)) ≤ 4 * A.card) :
    representationCount A p α ≤ 2 := by
  classical
  let β := p - α
  let R := representedMultipliers A α β
  have hβ : 0 < β := Nat.sub_pos_of_lt hαp
  have hαβ : α.Coprime β := coprime_prime_sub hp hα hαp
  change R.card ≤ 2
  by_contra hcard
  have hthree : 2 < R.card := by omega
  obtain ⟨x, hxR, y, hyR, z, hzR, hxy, hxz, hyz⟩ :=
    Finset.two_lt_card.mp hthree
  obtain ⟨e₁, e₂, e₃, he₁₂, he₂₃, hperm⟩ :=
    exists_increasing_permutation hxy hxz hyz
  have hsub : ({e₁, e₂, e₃} : Finset ℕ) ⊆ R := by
    rw [hperm]
    simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff]
    exact ⟨hxR, hyR, hzR⟩
  have he₁R : e₁ ∈ R := hsub (by simp)
  have he₂R : e₂ ∈ R := hsub (by simp)
  have he₃R : e₃ ∈ R := hsub (by simp)
  have he₁data := (mem_representedMultipliers hα).mp he₁R
  have he₂data := (mem_representedMultipliers hα).mp he₂R
  have he₃data := (mem_representedMultipliers hα).mp he₃R
  let S : Finset ℕ := {e₁, e₂, e₃}
  let c := S.gcd id
  have hS₀ : 0 ∉ S := by
    simp only [S, Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨he₁data.1.ne, he₂data.1.ne, he₃data.1.ne⟩
  have hSne : S.Nonempty := ⟨e₁, by simp [S]⟩
  have hc : 0 < c := gcd_pos S hS₀ hSne
  have he₁S : e₁ ∈ S := by simp [S]
  have he₂S : e₂ ∈ S := by simp [S]
  have he₃S : e₃ ∈ S := by simp [S]
  have hce₁ : c ∣ e₁ := Finset.gcd_dvd he₁S
  have hce₂ : c ∣ e₂ := Finset.gcd_dvd he₂S
  have hce₃ : c ∣ e₃ := Finset.gcd_dvd he₃S
  let d₁ := e₁ / c
  let d₂ := e₂ / c
  let d₃ := e₃ / c
  have hd₁ : 0 < d₁ := Nat.div_pos (Nat.le_of_dvd he₁data.1 hce₁) hc
  have hd₂ : 0 < d₂ := Nat.div_pos (Nat.le_of_dvd he₂data.1 hce₂) hc
  have hd₃ : 0 < d₃ := Nat.div_pos (Nat.le_of_dvd he₃data.1 hce₃) hc
  have hd₁₂ : d₁ < d₂ :=
    (Nat.div_lt_div_right hc.ne' hce₁ hce₂).mpr he₁₂
  have hd₂₃ : d₂ < d₃ :=
    (Nat.div_lt_div_right hc.ne' hce₂ hce₃).mpr he₂₃
  have hd₁c : d₁ * c = e₁ := Nat.div_mul_cancel hce₁
  have hd₂c : d₂ * c = e₂ := Nat.div_mul_cancel hce₂
  have hd₃c : d₃ * c = e₃ := Nat.div_mul_cancel hce₃
  have hRne : R.Nonempty := ⟨e₁, he₁R⟩
  have hRgcd_c : R.gcd id ∣ c := by
    apply Finset.dvd_gcd
    intro e heS
    exact Finset.gcd_dvd (hsub heS)
  have hdvd : ∀ i ∈ ({d₁, d₂, d₃} : Finset ℕ), i ∣ α * β := by
    intro i hi
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl | rfl
    · exact (Nat.div_dvd_div_left hce₁ hRgcd_c).trans
        (normalize_represented_dvd_product A hbad hα hβ hαβ hsq hRne
          (e₁ / R.gcd id) (normalize_mem R he₁R))
    · exact (Nat.div_dvd_div_left hce₂ hRgcd_c).trans
        (normalize_represented_dvd_product A hbad hα hβ hαβ hsq hRne
          (e₂ / R.gcd id) (normalize_mem R he₂R))
    · exact (Nat.div_dvd_div_left hce₃ hRgcd_c).trans
        (normalize_represented_dvd_product A hbad hα hβ hαβ hsq hRne
          (e₃ / R.gcd id) (normalize_mem R he₃R))
  have hfac : ∀ i ∈ ({d₁, d₂, d₃} : Finset ℕ),
      i = i.gcd α * i.gcd β := by
    intro i hi
    exact ((Nat.gcd_mul_gcd_eq_iff_dvd_mul_of_coprime hαβ).mpr
      (hdvd i hi)).symm
  have hfac₁ := hfac d₁ (by simp)
  have hfac₂ := hfac d₂ (by simp)
  have hfac₃ := hfac d₃ (by simp)
  have hmemα₁ : α * d₁ * c ∈ A := by rw [mul_assoc, hd₁c]; exact he₁data.2.1
  have hmemβ₁ : β * d₁ * c ∈ A := by rw [mul_assoc, hd₁c]; exact he₁data.2.2
  have hmemα₂ : α * d₂ * c ∈ A := by rw [mul_assoc, hd₂c]; exact he₂data.2.1
  have hmemβ₂ : β * d₂ * c ∈ A := by rw [mul_assoc, hd₂c]; exact he₂data.2.2
  have hmemα₃ : α * d₃ * c ∈ A := by rw [mul_assoc, hd₃c]; exact he₃data.2.1
  have hmemβ₃ : β * d₃ * c ∈ A := by rw [mul_assoc, hd₃c]; exact he₃data.2.2
  have hclose₁₂ := scaled_component_closeness A hbad hα hβ hd₁ hd₂ hc
    hαβ hsq hfac₁ hfac₂ hmemα₁ hmemβ₁ hmemα₂ hmemβ₂
  have hclose₁₃ := scaled_component_closeness A hbad hα hβ hd₁ hd₃ hc
    hαβ hsq hfac₁ hfac₃ hmemα₁ hmemβ₁ hmemα₃ hmemβ₃
  have hclose₂₃ := scaled_component_closeness A hbad hα hβ hd₂ hd₃ hc
    hαβ hsq hfac₂ hfac₃ hmemα₂ hmemβ₂ hmemα₃ hmemβ₃
  have hX₁₂ : d₁.gcd α = d₂.gcd α :=
    component_eq_of_gap_square_lt hα hαN
      (Nat.gcd_pos_of_pos_left α hd₁) (Nat.gcd_pos_of_pos_left α hd₂)
      (Nat.gcd_dvd_right d₁ α) (Nat.gcd_dvd_right d₂ α)
      hgapα hclose₁₂.1 hclose₁₂.2.1
  have hX₁₃ : d₁.gcd α = d₃.gcd α :=
    component_eq_of_gap_square_lt hα hαN
      (Nat.gcd_pos_of_pos_left α hd₁) (Nat.gcd_pos_of_pos_left α hd₃)
      (Nat.gcd_dvd_right d₁ α) (Nat.gcd_dvd_right d₃ α)
      hgapα hclose₁₃.1 hclose₁₃.2.1
  have hgcdNorm : d₁.gcd (d₂.gcd d₃) = 1 := by
    have hg := Finset.gcd_div_id_eq_one he₁S he₁data.1.ne'
    change S.gcd (fun e ↦ e / S.gcd id) = 1 at hg
    simpa only [S, c, d₁, d₂, d₃, Finset.gcd_insert,
      Finset.gcd_singleton, id_eq, normalize_eq, gcd_eq_nat_gcd] using hg
  have hXone : d₁.gcd α = 1 := by
    apply Nat.dvd_one.mp
    rw [← hgcdNorm]
    apply Nat.dvd_gcd (Nat.gcd_dvd_left d₁ α)
    apply Nat.dvd_gcd
    · rw [hX₁₂]
      exact Nat.gcd_dvd_left d₂ α
    · rw [hX₁₃]
      exact Nat.gcd_dvd_left d₃ α
  have hX₂one : d₂.gcd α = 1 := hX₁₂.symm.trans hXone
  have hX₃one : d₃.gcd α = 1 := hX₁₃.symm.trans hXone
  have hY₁ : d₁.gcd β = d₁ := by simpa [hXone] using hfac₁.symm
  have hY₂ : d₂.gcd β = d₂ := by simpa [hX₂one] using hfac₂.symm
  have hY₃ : d₃.gcd β = d₃ := by simpa [hX₃one] using hfac₃.symm
  have hd₁β : d₁ ∣ β := hY₁ ▸ Nat.gcd_dvd_right d₁ β
  have hd₂β : d₂ ∣ β := hY₂ ▸ Nat.gcd_dvd_right d₂ β
  have hd₃β : d₃ ∣ β := hY₃ ▸ Nat.gcd_dvd_right d₃ β
  apply no_three_close_divisors hN hβ hβN hd₁ hd₂ hd₃ hd₁₂ hd₂₃
    hd₁β hd₂β hd₃β hgcdNorm hgapβ
  · simpa only [hY₁, hY₂] using hclose₁₂.2.2.2
  · simpa only [hY₁, hY₃] using hclose₁₃.2.2.2
  · simpa only [hY₂, hY₃] using hclose₂₃.2.2.2


set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private lemma representationCount_le_two_of_window (A : Finset ℕ)
    (hbad : ¬ GrahamBound A) {p α : ℕ} (hp : p.Prime)
    (hN : 10 ≤ A.card) (hpupper : p ≤ 2 * A.card)
    (hpwindow : (2 * A.card - p) * (2 * A.card - p) ≤ 4 * A.card)
    (hαJ : α ∈ Finset.Icc ((p + 1) / 2) A.card) :
    representationCount A p α ≤ 2 := by
  let N := A.card
  let t := 2 * N - p
  obtain ⟨hαlower, hαN⟩ := Finset.mem_Icc.mp hαJ
  have htadd : t + p = 2 * N := Nat.sub_add_cancel hpupper
  have hpN : N < p := by
    nlinarith [sq_nonneg ((t : ℤ) - N)]
  have hpne : p ≠ 2 := by omega
  obtain ⟨k, hk⟩ := hp.odd_of_ne_two hpne
  have hp2α : p < 2 * α := by
    omega
  have hα : 0 < α := by omega
  have hαp : α < p := hαN.trans_lt hpN
  have hβN : p - α < N := by omega
  have hδadd : N - α + α = N := Nat.sub_add_cancel hαN
  have h2δ : 2 * (N - α) < t := by omega
  have hgapα : (N - α) * (N - α) < α := by
    nlinarith
  have hsq : N * N < 2 * (α * α) := by
    nlinarith [sq_nonneg ((N : ℤ) - 3 * (N - α))]
  have hδβle : N - (p - α) ≤ t := by omega
  have hgapβ : (N - (p - α)) * (N - (p - α)) ≤ 4 * N := by
    exact (Nat.mul_self_le_mul_self hδβle).trans hpwindow
  apply representationCount_le_two_of_gaps A hbad hp hN hα hαN hαp hβN
  · simpa only [N] using hsq
  · simpa only [N] using hgapα
  · simpa only [N] using hgapβ


set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def primeFold (p q : ℕ) : ℕ := max q (p - q)


set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private lemma primeFold_injective_on_odd_primes {p q r : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hp2 : 2 < p) (hq2 : 2 < q) (hr2 : 2 < r)
    (hqp : q ≤ p) (hrp : r ≤ p)
    (hfold : primeFold p q = primeFold p r) : q = r := by
  have hor : q = r ∨ q + r = p := by
    dsimp only [primeFold] at hfold
    by_cases hqside : q ≤ p - q
    · rw [max_eq_right hqside] at hfold
      by_cases hrside : r ≤ p - r
      · rw [max_eq_right hrside] at hfold
        left
        omega
      · rw [max_eq_left (Nat.le_of_lt (Nat.lt_of_not_ge hrside))] at hfold
        right
        omega
    · rw [max_eq_left (Nat.le_of_lt (Nat.lt_of_not_ge hqside))] at hfold
      by_cases hrside : r ≤ p - r
      · rw [max_eq_right hrside] at hfold
        right
        omega
      · rw [max_eq_left (Nat.le_of_lt (Nat.lt_of_not_ge hrside))] at hfold
        left
        exact hfold
  rcases hor with h | hsum
  · exact h
  · obtain ⟨kp, hkp⟩ := hp.odd_of_ne_two (by omega)
    obtain ⟨kq, hkq⟩ := hq.odd_of_ne_two (by omega)
    obtain ⟨kr, hkr⟩ := hr.odd_of_ne_two (by omega)
    omega


set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private lemma primeFold_mem_J {N p q : ℕ} (hpN : N < p) (hpupper : p ≤ 2 * N)
    (hq : q ∈ Finset.Icc (p - N) N) :
    primeFold p q ∈ Finset.Icc ((p + 1) / 2) N := by
  obtain ⟨hqlower, hqupper⟩ := Finset.mem_Icc.mp hq
  have hqp : q ≤ p := hqupper.trans hpN.le
  have hsubupper : p - q ≤ N := by omega
  apply Finset.mem_Icc.mpr
  constructor
  · dsimp only [primeFold]
    omega
  · exact max_le hqupper hsubupper


set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private lemma representationCount_primeFold_eq_zero (A : Finset ℕ)
    (h₀ : 0 ∉ A) (hgcd : A.gcd id = 1) (hbad : ¬ GrahamBound A)
    {p q : ℕ} (hq : q.Prime) (hqp : q ≤ p)
    (hlarge : A.card ≤ 2 * q) :
    representationCount A p (primeFold p q) = 0 := by
  rw [representationCount, Finset.card_eq_zero]
  apply Finset.not_nonempty_iff_eq_empty.mp
  rintro ⟨d, hd⟩
  have hαpos : 0 < primeFold p q :=
    lt_max_of_lt_left hq.pos
  have hdata := (mem_representedMultipliers hαpos).mp hd
  by_cases hside : q ≤ p - q
  · have hfold : primeFold p q = p - q := max_eq_right hside
    have hcomp : p - primeFold p q = q := by rw [hfold]; omega
    have hmem : q * d ∈ A := by simpa only [hcomp] using hdata.2.2
    exact (prime_not_dvd_of_card_le_two_mul A h₀ hgcd hbad hq hlarge hmem)
      (dvd_mul_right q d)
  · have hfold : primeFold p q = q :=
      max_eq_left (Nat.le_of_lt (Nat.lt_of_not_ge hside))
    have hmem : q * d ∈ A := by simpa only [hfold] using hdata.2.1
    exact (prime_not_dvd_of_card_le_two_mul A h₀ hgcd hbad hq hlarge hmem)
      (dvd_mul_right q d)


set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private lemma primeInterval_card_le_zeroFibers (A : Finset ℕ)
    (h₀ : 0 ∉ A) (hgcd : A.gcd id = 1) (hbad : ¬ GrahamBound A)
    {p : ℕ} (hp : p.Prime) (hpN : A.card < p) (hpupper : p < 2 * A.card)
    (hlower : ∀ q ∈ (Finset.Icc (p - A.card) A.card).filter Nat.Prime,
      A.card ≤ 2 * q)
    (hq2 : ∀ q ∈ (Finset.Icc (p - A.card) A.card).filter Nat.Prime,
      2 < q) :
    ((Finset.Icc (p - A.card) A.card).filter Nat.Prime).card ≤
      ((Finset.Icc ((p + 1) / 2) A.card).filter fun α ↦
        representationCount A p α = 0).card := by
  classical
  let Q := (Finset.Icc (p - A.card) A.card).filter Nat.Prime
  let Z := (Finset.Icc ((p + 1) / 2) A.card).filter fun α ↦
    representationCount A p α = 0
  apply Finset.card_le_card_of_injOn (primeFold p)
  · intro q hqQ
    have hqI := (Finset.mem_filter.mp hqQ).1
    have hqprime := (Finset.mem_filter.mp hqQ).2
    apply Finset.mem_filter.mpr
    refine ⟨primeFold_mem_J hpN hpupper.le hqI, ?_⟩
    exact representationCount_primeFold_eq_zero A h₀ hgcd hbad hqprime
      ((Finset.mem_Icc.mp hqI).2.trans hpN.le) (hlower q hqQ)
  · intro q hqQ r hrQ hfold
    have hqI := (Finset.mem_filter.mp hqQ).1
    have hrI := (Finset.mem_filter.mp hrQ).1
    exact primeFold_injective_on_odd_primes hp
      (Finset.mem_filter.mp hqQ).2 (Finset.mem_filter.mp hrQ).2
      (by omega) (hq2 q hqQ) (hq2 r hrQ)
      ((Finset.mem_Icc.mp hqI).2.trans hpN.le)
      ((Finset.mem_Icc.mp hrI).2.trans hpN.le) hfold


set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private lemma grahamBound_of_collision_support_lt_primeInterval (A : Finset ℕ)
    (h₀ : 0 ∉ A) (hgcd : A.gcd id = 1) {p : ℕ} (hp : p.Prime)
    (hN : 10 ≤ A.card) (hpN : A.card < p) (hpupper : p < 2 * A.card)
    (hpwindow : (2 * A.card - p) * (2 * A.card - p) ≤ 4 * A.card)
    (hlower : ∀ q ∈ (Finset.Icc (p - A.card) A.card).filter Nat.Prime,
      A.card ≤ 2 * q)
    (hq2 : ∀ q ∈ (Finset.Icc (p - A.card) A.card).filter Nat.Prime,
      2 < q)
    (hsupport : ((Finset.Icc ((p + 1) / 2) A.card).filter fun α ↦
        2 ≤ representationCount A p α).card <
      ((Finset.Icc (p - A.card) A.card).filter Nat.Prime).card) :
    GrahamBound A := by
  by_contra hbad
  let J := Finset.Icc ((p + 1) / 2) A.card
  let M := J.filter fun α ↦ 2 ≤ representationCount A p α
  have hmult : ∀ α ∈ M, representationCount A p α ≤ 2 := by
    intro α hαM
    exact representationCount_le_two_of_window A hbad hp hN hpupper.le hpwindow
      (Finset.mem_filter.mp hαM).1
  have hexcess : M.sum (fun α ↦ representationCount A p α - 1) ≤ M.card := by
    calc
      M.sum (fun α ↦ representationCount A p α - 1) ≤ M.sum (fun _ ↦ 1) := by
        apply Finset.sum_le_sum
        intro α hαM
        have := hmult α hαM
        omega
      _ = M.card := by simp
  have hprimeZero := primeInterval_card_le_zeroFibers A h₀ hgcd hbad hp hpN hpupper
    hlower hq2
  have hzeroExcess := zero_card_le_representation_excess A h₀ hgcd hbad hp hpN hpupper
  change M.card < _ at hsupport
  change _ ≤ (J.filter fun α ↦ 2 ≤ representationCount A p α).sum
    (fun α ↦ representationCount A p α - 1) at hzeroExcess
  change M.sum (fun α ↦ representationCount A p α - 1) ≤ M.card at hexcess
  exact (not_lt_of_ge (hprimeZero.trans (hzeroExcess.trans hexcess))) hsupport


set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private lemma square_lt_twice_of_gap {N α : ℕ} (hN : 10 ≤ N)
    (hα : 0 < α) (hαN : α ≤ N) (hgap : (N - α) * (N - α) < α) :
    N * N < 2 * (α * α) := by
  have hδadd : N - α + α = N := Nat.sub_add_cancel hαN
  nlinarith [sq_nonneg ((N : ℤ) - 3 * (N - α))]


set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private lemma collision_fiber_shape (A : Finset ℕ)
    (hbad : ¬ GrahamBound A) {p α j : ℕ} (hp : p.Prime)
    (hN : 10 ≤ A.card) (hj : j ≤ 3) (hpupper : p ≤ 2 * A.card)
    (hpwindow : (2 * A.card - p) * (2 * A.card - p) ≤ (j + 1) * A.card)
    (hαJ : α ∈ Finset.Icc ((p + 1) / 2) A.card)
    (hr : 2 ≤ representationCount A p α) :
    ∃ ell Y : ℕ, 1 ≤ ell ∧ 1 ≤ Y ∧ ell ≤ j ∧
      p - α = ell * Y * (Y + 1) := by
  classical
  let N := A.card
  let β := p - α
  let t := 2 * N - p
  obtain ⟨hαlower, hαN⟩ := Finset.mem_Icc.mp hαJ
  have hwindow4 : t * t ≤ 4 * N := by
    exact hpwindow.trans (Nat.mul_le_mul_right N (by omega))
  have htadd : t + p = 2 * N := Nat.sub_add_cancel hpupper
  have hpN : N < p := by
    nlinarith [sq_nonneg ((t : ℤ) - N)]
  have hpne : p ≠ 2 := by omega
  obtain ⟨k, hk⟩ := hp.odd_of_ne_two hpne
  have hp2α : p < 2 * α := by omega
  have hα : 0 < α := by omega
  have hαp : α < p := hαN.trans_lt hpN
  have hβ : 0 < β := Nat.sub_pos_of_lt hαp
  have hβN : β < N := by omega
  have hαβ : α.Coprime β := coprime_prime_sub hp hα hαp
  have hδadd : N - α + α = N := Nat.sub_add_cancel hαN
  have h2δ : 2 * (N - α) < t := by omega
  have hgapα : (N - α) * (N - α) < α := by nlinarith
  have hsq : N * N < 2 * (α * α) := by
    exact square_lt_twice_of_gap hN hα hαN hgapα
  have hgapβ : (N - β) * (N - β) ≤ 4 * N := by
    have hle : N - β ≤ t := by omega
    exact (Nat.mul_self_le_mul_self hle).trans hwindow4
  let R := representedMultipliers A α β
  change 2 ≤ R.card at hr
  have hRtwo : 1 < R.card := hr
  obtain ⟨x, hxR, y, hyR, hxy⟩ := Finset.one_lt_card.mp hRtwo
  have hxdata := (mem_representedMultipliers hα).mp hxR
  have hydata := (mem_representedMultipliers hα).mp hyR
  let e₁ := min x y
  let e₂ := max x y
  have he₁R : e₁ ∈ R := by
    change min x y ∈ R
    rcases min_choice x y with h | h <;> rw [h]
    · exact hxR
    · exact hyR
  have he₂R : e₂ ∈ R := by
    change max x y ∈ R
    rcases max_choice x y with h | h <;> rw [h]
    · exact hxR
    · exact hyR
  have he₁data := (mem_representedMultipliers hα).mp he₁R
  have he₂data := (mem_representedMultipliers hα).mp he₂R
  have he₁₂ : e₁ < e₂ := by
    dsimp only [e₁, e₂]
    omega
  let c := e₁.gcd e₂
  let d₁ := e₁ / c
  let d₂ := e₂ / c
  have hc : 0 < c := Nat.gcd_pos_of_pos_left e₂ he₁data.1
  have hd₁ : 0 < d₁ := Nat.div_pos (Nat.gcd_le_left e₂ he₁data.1) hc
  have hd₂ : 0 < d₂ := Nat.div_pos (Nat.gcd_le_right e₁ he₂data.1) hc
  have hd₁₂ : d₁ < d₂ :=
    (Nat.div_lt_div_right hc.ne' (Nat.gcd_dvd_left e₁ e₂)
      (Nat.gcd_dvd_right e₁ e₂)).mpr he₁₂
  have hcop : d₁.Coprime d₂ := Nat.coprime_div_gcd_div_gcd hc
  have hd₁c : d₁ * c = e₁ := Nat.div_mul_cancel (Nat.gcd_dvd_left e₁ e₂)
  have hd₂c : d₂ * c = e₂ := Nat.div_mul_cancel (Nat.gcd_dvd_right e₁ e₂)
  have hmemα₁ : α * d₁ * c ∈ A := by rw [mul_assoc, hd₁c]; exact he₁data.2.1
  have hmemβ₁ : β * d₁ * c ∈ A := by rw [mul_assoc, hd₁c]; exact he₁data.2.2
  have hmemα₂ : α * d₂ * c ∈ A := by rw [mul_assoc, hd₂c]; exact he₂data.2.1
  have hmemβ₂ : β * d₂ * c ∈ A := by rw [mul_assoc, hd₂c]; exact he₂data.2.2
  have hfac := factor_closeness_of_counterexample A hbad hα hβ hd₁ hd₂ hc
    hαβ hcop hsq hmemα₁ hmemβ₁ hmemα₂ hmemβ₂
  have hXcop : (d₁.gcd α).Coprime (d₂.gcd α) :=
    (hcop.of_dvd_left (Nat.gcd_dvd_left d₁ α)).of_dvd_right
      (Nat.gcd_dvd_left d₂ α)
  have hXeq : d₁.gcd α = d₂.gcd α :=
    component_eq_of_gap_square_lt hα hαN
      (Nat.gcd_pos_of_pos_left α hd₁) (Nat.gcd_pos_of_pos_left α hd₂)
      (Nat.gcd_dvd_right d₁ α) (Nat.gcd_dvd_right d₂ α)
      hgapα
      (by simpa only [hXcop.gcd_eq_one, Nat.div_one] using hfac.2.2.1)
      (by simpa only [hXcop.gcd_eq_one, Nat.div_one] using hfac.2.2.2.1)
  have hXone : d₁.gcd α = 1 := by
    apply Nat.dvd_one.mp
    rw [← hcop.gcd_eq_one]
    apply Nat.dvd_gcd (Nat.gcd_dvd_left d₁ α)
    rw [hXeq]
    exact Nat.gcd_dvd_left d₂ α
  have hX₂one : d₂.gcd α = 1 := hXeq.symm.trans hXone
  have hY₁ : d₁.gcd β = d₁ := by simpa [hXone] using hfac.1.symm
  have hY₂ : d₂.gcd β = d₂ := by simpa [hX₂one] using hfac.2.1.symm
  have hd₁β : d₁ ∣ β := hY₁ ▸ Nat.gcd_dvd_right d₁ β
  have hd₂β : d₂ ∣ β := hY₂ ▸ Nat.gcd_dvd_right d₂ β
  have hdiff : d₂ = d₁ + 1 := by
    have h := reduced_divisors_diff_eq_one hβ hβN.le hd₁ hd₂ hd₁₂
      hd₁β hd₂β hgapβ
      (by simpa only [hY₁, hY₂, hcop.gcd_eq_one, Nat.div_one] using
        hfac.2.2.2.2.2)
    simpa only [hcop.gcd_eq_one, Nat.div_one] using h
  have hprodβ : d₁ * d₂ ∣ β := hcop.mul_dvd_of_dvd_of_dvd hd₁β hd₂β
  let ell := β / (d₁ * d₂)
  have hell : 0 < ell := Nat.div_pos (Nat.le_of_dvd hβ hprodβ)
    (Nat.mul_pos hd₁ hd₂)
  have hβeq : β = ell * d₁ * d₂ := by
    rw [← Nat.div_mul_cancel hprodβ]
    dsimp only [ell]
    ac_rfl
  have hcloseβ : β * d₂ < N * d₁ := by
    simpa only [hY₁, hY₂, N] using hfac.2.2.2.2.2
  let δ := N - β
  have hNsplit : δ + β = N := Nat.sub_add_cancel hβN.le
  have hβδ : β < δ * d₁ := by
    rw [hdiff, mul_add, ← hNsplit, add_mul] at hcloseβ
    omega
  have hellδ : ell * d₂ < δ := by
    apply (Nat.mul_lt_mul_right hd₁).mp
    calc
      ell * d₂ * d₁ = β := by rw [hβeq]; ac_rfl
      _ < δ * d₁ := hβδ
  have hδα : 0 < N - α := by
    have halphaClose : α < N := by
      simpa only [hXone, hX₂one, Nat.mul_one, N] using hfac.2.2.1
    exact Nat.sub_pos_of_lt halphaClose
  have htdecomp : t = (N - α) + δ := by omega
  have hellN : ell * N < t * t := by
    have hpart : ell * β < ell * (δ * d₁) := (Nat.mul_lt_mul_left hell).mpr hβδ
    have hδ : 0 < δ := (Nat.mul_pos hell hd₂).trans hellδ
    calc
      ell * N = ell * δ + ell * β := by rw [← hNsplit, mul_add]
      _ < ell * δ + ell * (δ * d₁) := Nat.add_lt_add_left hpart _
      _ = δ * (ell * d₂) := by rw [hdiff]; simp only [Nat.mul_add]; ac_rfl
      _ < δ * δ := (Nat.mul_lt_mul_left hδ).mpr hellδ
      _ < t * t := Nat.mul_self_lt_mul_self (by omega)
  have hellj : ell ≤ j := by
    have : ell * N < (j + 1) * N := hellN.trans_le hpwindow
    exact Nat.lt_succ_iff.mp ((Nat.mul_lt_mul_right (by omega : 0 < N)).mp this)
  refine ⟨ell, d₁, hell, hd₁, hellj, ?_⟩
  simpa only [β, hdiff] using hβeq


set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private def collisionShapes (N p j : ℕ) : Finset ℕ :=
  Finset.Icc ((p + 1) / 2) N ∩
    (Finset.Icc 1 j).biUnion fun ell ↦
      (Finset.Icc 1 p.sqrt).image fun Y ↦ p - ell * Y * (Y + 1)


set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private lemma collision_support_subset_shapes (A : Finset ℕ)
    (hbad : ¬ GrahamBound A) {p j : ℕ} (hp : p.Prime)
    (hN : 10 ≤ A.card) (hj : j ≤ 3) (hpupper : p ≤ 2 * A.card)
    (hpwindow : (2 * A.card - p) * (2 * A.card - p) ≤ (j + 1) * A.card) :
    (Finset.Icc ((p + 1) / 2) A.card).filter
        (fun α ↦ 2 ≤ representationCount A p α) ⊆
      collisionShapes A.card p j := by
  intro α hα
  obtain ⟨hαJ, hr⟩ := Finset.mem_filter.mp hα
  obtain ⟨ell, Y, hell, hY, hellj, hshape⟩ :=
    collision_fiber_shape A hbad hp hN hj hpupper hpwindow hαJ hr
  apply Finset.mem_inter.mpr
  refine ⟨hαJ, Finset.mem_biUnion.mpr ⟨ell,
    Finset.mem_Icc.mpr ⟨hell, hellj⟩, ?_⟩⟩
  apply Finset.mem_image.mpr
  refine ⟨Y, Finset.mem_Icc.mpr ⟨hY, ?_⟩, ?_⟩
  · apply Nat.le_sqrt.mpr
    calc
      Y * Y ≤ Y * (ell * (Y + 1)) := Nat.mul_le_mul_left Y
        ((Nat.le_succ Y).trans (Nat.le_mul_of_pos_left (Y + 1) hell))
      _ = ell * Y * (Y + 1) := by ac_rfl
      _ = p - α := hshape.symm
      _ ≤ p := Nat.sub_le p α
  · have hprod : 0 < ell * Y * (Y + 1) := Nat.mul_pos (Nat.mul_pos hell hY) (by omega)
    omega


set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private lemma grahamBound_of_shape_certificate (A : Finset ℕ)
    (h₀ : 0 ∉ A) (hgcd : A.gcd id = 1) {p j : ℕ} (hp : p.Prime)
    (hN : 10 ≤ A.card) (hpN : A.card < p) (hpupper : p < 2 * A.card)
    (hj : j ≤ 3) (hthree : 3 * A.card ≤ 2 * p)
    (hqmin : 3 < p - A.card)
    (hpwindow : (2 * A.card - p) * (2 * A.card - p) ≤ (j + 1) * A.card)
    (hcert : (collisionShapes A.card p j).card <
      ((Finset.Icc (p - A.card) A.card).filter Nat.Prime).card) :
    GrahamBound A := by
  by_contra hbad
  apply hbad
  apply grahamBound_of_collision_support_lt_primeInterval A h₀ hgcd hp hN hpN hpupper
  · exact hpwindow.trans (Nat.mul_le_mul_right A.card (by omega))
  · intro q hq
    have hqlo := (Finset.mem_Icc.mp (Finset.mem_filter.mp hq).1).1
    omega
  · intro q hq
    have hqlo := (Finset.mem_Icc.mp (Finset.mem_filter.mp hq).1).1
    omega
  · exact (Finset.card_le_card
      (collision_support_subset_shapes A hbad hp hN hj hpupper.le hpwindow)).trans_lt hcert


set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private lemma grahamBound_of_short_prime_pair (A : Finset ℕ)
    (h₀ : 0 ∉ A) (hgcd : A.gcd id = 1) (hN : 10 ≤ A.card)
    {p q : ℕ} (hp : p.Prime) (hpN : A.card < p)
    (hpupper : p < 2 * A.card)
    (hpwindow : (2 * A.card - p) * (2 * A.card - p) ≤ A.card)
    (hq : q.Prime) (hqlower : p - A.card ≤ q) (hqupper : q ≤ A.card) :
    GrahamBound A := by
  apply grahamBound_of_shape_certificate A h₀ hgcd hp hN hpN hpupper
      (j := 0)
  · norm_num
  · have htadd : 2 * A.card - p + p = 2 * A.card :=
      Nat.sub_add_cancel hpupper.le
    have hsplit : p - A.card + (2 * A.card - p) = A.card := by
      omega
    nlinarith
  · have htadd : 2 * A.card - p + p = 2 * A.card :=
      Nat.sub_add_cancel hpupper.le
    have hsplit : p - A.card + (2 * A.card - p) = A.card := by
      omega
    nlinarith
  · simpa using hpwindow
  · have hqmem : q ∈
        (Finset.Icc (p - A.card) A.card).filter Nat.Prime :=
      Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hqlower, hqupper⟩, hq⟩
    have hprimepos : 0 <
        ((Finset.Icc (p - A.card) A.card).filter Nat.Prime).card :=
      Finset.card_pos.mpr ⟨q, hqmem⟩
    have hshapezero : (collisionShapes A.card p 0).card = 0 := by
      simp [collisionShapes]
    omega


set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private lemma pair_block (lo hi p q : ℕ)
    (A : Finset ℕ) (h0 : 0 ∉ A) (hg : A.gcd id=1)
    (hlo : lo ≤ A.card) (hhi : A.card ≤ hi)
    (hlo10 : 10 ≤ lo := by omega) (hp : p.Prime := by norm_num) (hpN : hi < p := by omega)
    (hupper : p < 2*lo := by omega) (hwin : (2*hi-p)*(2*hi-p) ≤ lo := by omega)
    (hq : q.Prime := by norm_num) (hql : p-lo ≤ q := by omega) (hqu : q ≤ lo := by omega) : GrahamBound A := by
  apply grahamBound_of_short_prime_pair A h0 hg (by omega) hp (by omega) (by omega)
  · have hsub : 2*A.card-p ≤ 2*hi-p := Nat.sub_le_sub_right (by omega) p
    exact (Nat.mul_self_le_mul_self hsub).trans (hwin.trans hlo)
  · exact hq
  · omega
  · omega


set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private lemma block_2 (A : Finset ℕ) (h0 : 0 ∉ A) (hg : A.gcd id=1)
    (hlo : 14 ≤ A.card) (hhi : A.card ≤ 14) : GrahamBound A := by
  have hn : A.card = 14 := by omega
  apply grahamBound_of_shape_certificate A h0 hg (p:=23) (j:=1)
  · norm_num
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · rw [hn]; norm_num
  · rw [hn]; decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private lemma block_6 (A : Finset ℕ) (h0 : 0 ∉ A) (hg : A.gcd id=1)
    (hlo : 18 ≤ A.card) (hhi : A.card ≤ 18) : GrahamBound A := by
  have hn : A.card = 18 := by omega
  apply grahamBound_of_shape_certificate A h0 hg (p:=31) (j:=1)
  · norm_num
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · rw [hn]; norm_num
  · rw [hn]; decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private lemma block_27 (A : Finset ℕ) (h0 : 0 ∉ A) (hg : A.gcd id=1)
    (hlo : 48 ≤ A.card) (hhi : A.card ≤ 48) : GrahamBound A := by
  have hn : A.card = 48 := by omega
  apply grahamBound_of_shape_certificate A h0 hg (p:=89) (j:=1)
  · norm_num
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · rw [hn]; norm_num
  · rw [hn]; decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private lemma block_33 (A : Finset ℕ) (h0 : 0 ∉ A) (hg : A.gcd id=1)
    (hlo : 61 ≤ A.card) (hhi : A.card ≤ 61) : GrahamBound A := by
  have hn : A.card = 61 := by omega
  apply grahamBound_of_shape_certificate A h0 hg (p:=113) (j:=1)
  · norm_num
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · rw [hn]; norm_num
  · rw [hn]; decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private lemma block_34 (A : Finset ℕ) (h0 : 0 ∉ A) (hg : A.gcd id=1)
    (hlo : 62 ≤ A.card) (hhi : A.card ≤ 62) : GrahamBound A := by
  have hn : A.card = 62 := by omega
  apply grahamBound_of_shape_certificate A h0 hg (p:=113) (j:=1)
  · norm_num
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · rw [hn]; norm_num
  · rw [hn]; decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private lemma block_35 (A : Finset ℕ) (h0 : 0 ∉ A) (hg : A.gcd id=1)
    (hlo : 63 ≤ A.card) (hhi : A.card ≤ 63) : GrahamBound A := by
  have hn : A.card = 63 := by omega
  apply grahamBound_of_shape_certificate A h0 hg (p:=113) (j:=2)
  · norm_num
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · rw [hn]; norm_num
  · rw [hn]; decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private lemma block_42 (A : Finset ℕ) (h0 : 0 ∉ A) (hg : A.gcd id=1)
    (hlo : 74 ≤ A.card) (hhi : A.card ≤ 74) : GrahamBound A := by
  have hn : A.card = 74 := by omega
  apply grahamBound_of_shape_certificate A h0 hg (p:=139) (j:=1)
  · norm_num
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · rw [hn]; norm_num
  · rw [hn]; decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private lemma block_53 (A : Finset ℕ) (h0 : 0 ∉ A) (hg : A.gcd id=1)
    (hlo : 105 ≤ A.card) (hhi : A.card ≤ 105) : GrahamBound A := by
  have hn : A.card = 105 := by omega
  apply grahamBound_of_shape_certificate A h0 hg (p:=199) (j:=1)
  · norm_num
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · rw [hn]; norm_num
  · rw [hn]; decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private lemma block_56 (A : Finset ℕ) (h0 : 0 ∉ A) (hg : A.gcd id=1)
    (hlo : 111 ≤ A.card) (hhi : A.card ≤ 111) : GrahamBound A := by
  have hn : A.card = 111 := by omega
  apply grahamBound_of_shape_certificate A h0 hg (p:=211) (j:=1)
  · norm_num
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · rw [hn]; norm_num
  · rw [hn]; decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private lemma block_73 (A : Finset ℕ) (h0 : 0 ∉ A) (hg : A.gcd id=1)
    (hlo : 153 ≤ A.card) (hhi : A.card ≤ 153) : GrahamBound A := by
  have hn : A.card = 153 := by omega
  apply grahamBound_of_shape_certificate A h0 hg (p:=293) (j:=1)
  · norm_num
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · rw [hn]; norm_num
  · rw [hn]; decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private lemma block_78 (A : Finset ℕ) (h0 : 0 ∉ A) (hg : A.gcd id=1)
    (hlo : 165 ≤ A.card) (hhi : A.card ≤ 165) : GrahamBound A := by
  have hn : A.card = 165 := by omega
  apply grahamBound_of_shape_certificate A h0 hg (p:=317) (j:=1)
  · norm_num
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · rw [hn]; norm_num
  · rw [hn]; decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private lemma block_103 (A : Finset ℕ) (h0 : 0 ∉ A) (hg : A.gcd id=1)
    (hlo : 270 ≤ A.card) (hhi : A.card ≤ 270) : GrahamBound A := by
  have hn : A.card = 270 := by omega
  apply grahamBound_of_shape_certificate A h0 hg (p:=523) (j:=1)
  · norm_num
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · rw [hn]; norm_num
  · rw [hn]; decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private lemma block_161 (A : Finset ℕ) (h0 : 0 ∉ A) (hg : A.gcd id=1)
    (hlo : 677 ≤ A.card) (hhi : A.card ≤ 677) : GrahamBound A := by
  have hn : A.card = 677 := by omega
  apply grahamBound_of_shape_certificate A h0 hg (p:=1327) (j:=1)
  · norm_num
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · rw [hn]; norm_num
  · rw [hn]; decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private lemma block_162 (A : Finset ℕ) (h0 : 0 ∉ A) (hg : A.gcd id=1)
    (hlo : 678 ≤ A.card) (hhi : A.card ≤ 678) : GrahamBound A := by
  have hn : A.card = 678 := by omega
  apply grahamBound_of_shape_certificate A h0 hg (p:=1327) (j:=1)
  · norm_num
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · rw [hn]; norm_num
  · rw [hn]; decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private lemma block_163 (A : Finset ℕ) (h0 : 0 ∉ A) (hg : A.gcd id=1)
    (hlo : 679 ≤ A.card) (hhi : A.card ≤ 679) : GrahamBound A := by
  have hn : A.card = 679 := by omega
  apply grahamBound_of_shape_certificate A h0 hg (p:=1327) (j:=1)
  · norm_num
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · rw [hn]; norm_num
  · rw [hn]; decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private lemma block_164 (A : Finset ℕ) (h0 : 0 ∉ A) (hg : A.gcd id=1)
    (hlo : 680 ≤ A.card) (hhi : A.card ≤ 680) : GrahamBound A := by
  have hn : A.card = 680 := by omega
  apply grahamBound_of_shape_certificate A h0 hg (p:=1327) (j:=1)
  · norm_num
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · rw [hn]; norm_num
  · rw [hn]; decide +kernel


private theorem exceptional_core (A : Finset ℕ) (h0 : 0 ∉ A) (hg : A.gcd id = 1)
    (hs : A.card ∈ ([11, 14, 18, 26, 29, 48, 61, 62, 63, 74, 105, 111, 153, 165, 270, 677, 678, 679, 680] : List ℕ)) : GrahamBound A := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with hs | hs | hs | hs | hs | hs | hs | hs | hs | hs | hs | hs | hs | hs | hs | hs | hs | hs | hs
  · exact pair_block 11 11 19 11 A h0 hg (by omega) (by omega)
  · exact block_2 A h0 hg (by omega) (by omega)
  · exact block_6 A h0 hg (by omega) (by omega)
  · exact pair_block 26 26 47 23 A h0 hg (by omega) (by omega)
  · exact pair_block 29 29 53 29 A h0 hg (by omega) (by omega)
  · exact block_27 A h0 hg (by omega) (by omega)
  · exact block_33 A h0 hg (by omega) (by omega)
  · exact block_34 A h0 hg (by omega) (by omega)
  · exact block_35 A h0 hg (by omega) (by omega)
  · exact block_42 A h0 hg (by omega) (by omega)
  · exact block_53 A h0 hg (by omega) (by omega)
  · exact block_56 A h0 hg (by omega) (by omega)
  · exact block_73 A h0 hg (by omega) (by omega)
  · exact block_78 A h0 hg (by omega) (by omega)
  · exact block_103 A h0 hg (by omega) (by omega)
  · exact block_161 A h0 hg (by omega) (by omega)
  · exact block_162 A h0 hg (by omega) (by omega)
  · exact block_163 A h0 hg (by omega) (by omega)
  · exact block_164 A h0 hg (by omega) (by omega)


end OMA.GrahamFinite

namespace GrahamMid

theorem exceptional (B : Finset ℕ) (hzero : 0 ∉ B) (hg : B.gcd id = 1)
    (hs : B.card ∈ ([11, 14, 18, 26, 29, 48, 61, 62, 63, 74, 105, 111, 153, 165, 270, 677, 678, 679, 680] : List ℕ)) :
    ∃ x ∈ B, ∃ y ∈ B, Nat.gcd x y * B.card ≤ x := by
  obtain ⟨x, hx, y, hy, hxy⟩ := OMA.GrahamFinite.exceptional_core B hzero hg hs
  exact ⟨x, hx, y, hy, by simpa only [Nat.mul_comm] using hxy⟩

end GrahamMid

namespace GrahamMid

namespace PW

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/9ebf30eb34a1018a6a2849ca56f18848f818e6b8/proofs/Erdos402.erdos_402.R2.H2.R1.H1.R1.H1.lean#L23-L25 (via LTS Wiki)
def fct : ℕ → ℕ
  | 0 => 1
  | n+1 => (n+1) * fct n

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/9ebf30eb34a1018a6a2849ca56f18848f818e6b8/proofs/Erdos402.erdos_402.R2.H2.R1.H1.R1.H1.lean#L27-L34 (via LTS Wiki)
theorem dvd_fct : ∀ (m q : ℕ), 0 < q → q ≤ m → q ∣ fct m
  | 0, q, h0, h => by omega
  | m+1, q, h0, h => by
    rcases Nat.lt_or_ge q (m+1) with h1 | h1
    · exact Dvd.dvd.mul_left (dvd_fct m q h0 (by omega)) _
    · have : q = m+1 := by omega
      subst this
      exact Dvd.intro _ rfl

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/9ebf30eb34a1018a6a2849ca56f18848f818e6b8/proofs/Erdos402.erdos_402.R2.H2.R1.H1.R1.H1.lean#L36-L44 (via LTS Wiki)
theorem le_of_prime_dvd_fct : ∀ (m q : ℕ), q.Prime → q ∣ fct m → q ≤ m
  | 0, q, hq, h => by
    have := Nat.le_of_dvd Nat.one_pos h
    have := hq.two_le
    omega
  | m+1, q, hq, h => by
    rcases (Nat.Prime.dvd_mul hq).mp h with h1 | h1
    · exact Nat.le_of_dvd (Nat.succ_pos m) h1
    · exact (le_of_prime_dvd_fct m q hq h1).trans (Nat.le_succ m)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/9ebf30eb34a1018a6a2849ca56f18848f818e6b8/proofs/Erdos402.erdos_402.R2.H2.R1.H1.R1.H1.lean#L46-L60 (via LTS Wiki)
theorem prime_of_gcd (p B : ℕ) (h1 : 1 < p) (h2 : p < B*B) (h3 : Nat.gcd p (fct (B-1)) = 1) :
    p.Prime := by
  by_contra hnp
  have hq : (p.minFac).Prime := Nat.minFac_prime (by omega)
  have hsq : p.minFac * p.minFac ≤ p := by
    have := Nat.minFac_sq_le_self (by omega : 0 < p) hnp
    nlinarith [this]
  have hlt : p.minFac < B := by
    by_contra hge
    have : B * B ≤ p.minFac * p.minFac := Nat.mul_le_mul (by omega) (by omega)
    omega
  have hd : p.minFac ∣ Nat.gcd p (fct (B-1)) :=
    Nat.dvd_gcd (Nat.minFac_dvd p) (dvd_fct _ _ hq.pos (by omega))
  rw [h3] at hd
  exact hq.one_lt.ne' (Nat.dvd_one.mp hd)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/9ebf30eb34a1018a6a2849ca56f18848f818e6b8/proofs/Erdos402.erdos_402.R2.H2.R1.H1.R1.H1.lean#L62-L63 (via LTS Wiki)
theorem blt_iff (a b : ℕ) : Nat.blt a b = true ↔ a < b := by
  rw [Nat.blt_eq]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/9ebf30eb34a1018a6a2849ca56f18848f818e6b8/proofs/Erdos402.erdos_402.R2.H2.R1.H1.R1.H1.lean#L65-L66 (via LTS Wiki)
theorem beq_iff (a b : ℕ) : Nat.beq a b = true ↔ a = b :=
  ⟨Nat.eq_of_beq_eq_true, fun h => by subst h; exact Nat.beq_refl a⟩

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/9ebf30eb34a1018a6a2849ca56f18848f818e6b8/proofs/Erdos402.erdos_402.R2.H2.R1.H1.R1.H1.lean#L68-L68 (via LTS Wiki)
def g (k j : ℕ) : Bool := Nat.beq (Nat.gcd k (fct j)) 1

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/9ebf30eb34a1018a6a2849ca56f18848f818e6b8/proofs/Erdos402.erdos_402.R2.H2.R1.H1.R1.H1.lean#L70-L80 (via LTS Wiki)
theorem tier (k B : ℕ) (h1 : 1 < k) (hB : B ≤ k) (h : k < B*B) :
    g k (B-1) = true ↔ k.Prime := by
  unfold g
  rw [beq_iff]
  constructor
  · exact prime_of_gcd k B h1 h
  · intro hk
    apply (Nat.Prime.coprime_iff_not_dvd hk).mpr
    intro hd
    have := le_of_prime_dvd_fct _ _ hk hd
    omega

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/9ebf30eb34a1018a6a2849ca56f18848f818e6b8/proofs/Erdos402.erdos_402.R2.H2.R1.H1.R1.H1.lean#L82-L87 (via LTS Wiki)
def isP (k : ℕ) : Bool :=
  bif Nat.blt k 3 then Nat.beq k 2
  else bif Nat.blt k 9 then g k 2
  else bif Nat.blt k 81 then g k 8
  else bif Nat.blt k 5041 then g k 70
  else g k 5040

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/9ebf30eb34a1018a6a2849ca56f18848f818e6b8/proofs/Erdos402.erdos_402.R2.H2.R1.H1.R1.H1.lean#L89-L92 (via LTS Wiki)
theorem blt_false {a b : ℕ} (h : ¬ a < b) : Nat.blt a b = false := by
  cases e : Nat.blt a b with
  | false => rfl
  | true => exact absurd ((blt_iff a b).mp e) h

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/9ebf30eb34a1018a6a2849ca56f18848f818e6b8/proofs/Erdos402.erdos_402.R2.H2.R1.H1.R1.H1.lean#L94-L114 (via LTS Wiki)
theorem isP_iff (k : ℕ) (hk : k < 25000000) : isP k = true ↔ k.Prime := by
  unfold isP
  by_cases h3 : k < 3
  · rw [(blt_iff _ _).mpr h3, cond_true, beq_iff]
    constructor
    · rintro rfl; exact Nat.prime_two
    · intro hp; have := hp.two_le; omega
  rw [blt_false h3, cond_false]
  by_cases h9 : k < 9
  · rw [(blt_iff _ _).mpr h9, cond_true]
    exact tier k 3 (by omega) (by omega) (by omega)
  rw [blt_false h9, cond_false]
  by_cases h81 : k < 81
  · rw [(blt_iff _ _).mpr h81, cond_true]
    exact tier k 9 (by omega) (by omega) (by omega)
  rw [blt_false h81, cond_false]
  by_cases h5041 : k < 5041
  · rw [(blt_iff _ _).mpr h5041, cond_true]
    exact tier k 71 (by omega) (by omega) (by omega)
  rw [blt_false h5041, cond_false]
  exact tier k 5041 (by omega) (by omega) (by omega)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/9ebf30eb34a1018a6a2849ca56f18848f818e6b8/proofs/Erdos402.erdos_402.R2.H2.R1.H1.R1.H1.lean#L116-L117 (via LTS Wiki)
def Good (N : ℕ) : Prop := ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ N < p ∧ p < 2 * N ∧
  3 * N ≤ 2 * p ∧ 3 < p - N ∧ q ∈ Finset.Icc (p - N) N ∧ (2 * N - p) ^ 2 < p - N

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/9ebf30eb34a1018a6a2849ca56f18848f818e6b8/proofs/Erdos402.erdos_402.R2.H2.R1.H1.R1.H1.lean#L119-L122 (via LTS Wiki)
def row (p q n0 n1 : ℕ) : Bool :=
  isP p && (isP q && (decide (p < 25000000) && (decide (n1 + 3 < p) && (decide (p < 2 * n0) &&
    (decide (3 * n1 ≤ 2 * p) && (decide ((2 * n1 - p) ^ 2 < p - n1) && (decide (p ≤ q + n0) &&
      decide (q ≤ n0))))))))

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/9ebf30eb34a1018a6a2849ca56f18848f818e6b8/proofs/Erdos402.erdos_402.R2.H2.R1.H1.R1.H1.lean#L124-L134 (via LTS Wiki)
theorem row_sound {p q n0 n1 : ℕ} (h : row p q n0 n1 = true) (n : ℕ) (h0 : n0 ≤ n)
    (h1 : n ≤ n1) : Good n := by
  simp only [row, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨hp, hq, hpb, hlt, h2, h3, hs, hpq, hqn⟩ := h
  refine ⟨p, q, (isP_iff p hpb).mp hp, (isP_iff q (by omega)).mp hq, by omega, by omega,
    by omega, by omega, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩
  have ha : 2 * n - p ≤ 2 * n1 - p := by omega
  have hb : p - n1 ≤ p - n := by omega
  calc (2 * n - p) ^ 2 ≤ (2 * n1 - p) ^ 2 := Nat.pow_le_pow_left ha 2
    _ < p - n1 := hs
    _ ≤ p - n := hb

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/9ebf30eb34a1018a6a2849ca56f18848f818e6b8/proofs/Erdos402.erdos_402.R2.H2.R1.H1.R1.H1.lean#L136-L140 (via LTS Wiki)
def chkE : List ℕ → ℕ → ℕ → Bool
  | [], n0, e => Nat.blt e n0
  | c :: t, n0, e =>
    row (c / 2048 / 16777216) (c / 2048 % 16777216) n0 (n0 + c % 2048) &&
      chkE t (n0 + c % 2048 + 1) e

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/9ebf30eb34a1018a6a2849ca56f18848f818e6b8/proofs/Erdos402.erdos_402.R2.H2.R1.H1.R1.H1.lean#L142-L151 (via LTS Wiki)
theorem chkE_sound : ∀ (l : List ℕ) (n0 e : ℕ), chkE l n0 e = true →
    ∀ n, n0 ≤ n → n ≤ e → Good n
  | [], n0, e, h, n, h0, h1 => by
    have := (blt_iff _ _).mp h
    omega
  | c :: t, n0, e, h, n, h0, h1 => by
    simp only [chkE, Bool.and_eq_true] at h
    by_cases hn : n ≤ n0 + c % 2048
    · exact row_sound h.1 n h0 hn
    · exact chkE_sound t _ e h.2 n (by omega) h1

-- The initial rows of the accepted table already cover every required cardinality.

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/9ebf30eb34a1018a6a2849ca56f18848f818e6b8/proofs/Erdos402.erdos_402.R2.H2.R1.H1.R1.H1.lean#L153-L154 (via LTS Wiki)
set_option maxRecDepth 10000000 in
def W0 : List ℕ := [481001991751720, 483819490375720, 486499550050342, 489385768159273, 492134547306535, 494402290108448, 496876191361059, 498869056219164, 501411676948517, 504023017138213, 506703076804646, 509589294925865, 511857037744160, 514330938968099, 516461242816542, 519072583006245, 521821362141223, 523676788074523, 526150689294371, 528830748989478, 531442089162789, 533503673530397, 536046294239268, 538863792883752, 541750010992681, 543674156431387, 546560374503465, 549446592612394, 552264091252776, 554600553547809, 557418052155432, 560098111821862, 562846890981415, 565320792229923, 567932132419621, 570612192069670, 572879934867489, 575834872465450, 578721090582569, 581744747649067, 584493526788135, 587311025420328, 589853646137380, 592946022688812, 595832240793641, 598512300476455, 601604677011500, 604078578235427, 607102235322411, 609851014453287, 611843879331868, 614730097473577, 617066559723553, 618921985681434, 621808203778089, 624694421887018, 627718078957611, 630604297070633, 633696673605676, 636445452748839, 638850634508322, 641805572110378, 644485631772710, 647303130409000, 650051909572648, 652869408180264, 655824345782314, 658435685980197, 661734220953647, 664276841691172, 666682023413794, 669636961019946, 672866776512558, 675546836203558, 678639212722221, 681800308758573, 685030124255278, 687985061840938, 691421035784241, 694719570769967, 697399630460966, 700560726460461, 703790541969454, 706539321133096, 709975295060017, 712930232633386, 714991816996893, 718221632514094, 721588886972464, 723856629766176, 726674128386088, 729354188072998, 732652723058736, 735951258040367, 738837476149289, 742204730603568, 745640704550961, 749145397966898, 752237774514220, 755605028964400, 759109722388530, 762408257366064, 765500633897004, 768593010444332, 771273070110758, 774777763547186, 778007579052078, 781374833510448, 783986173736997, 787078550239276, 790377085237295, 793675620218928, 797180313626674, 799860373293094, 803021469337645, 806045126400043, 809755978250293, 813329391142963, 816834084567090, 820476216944693, 823980910352434, 827485603780658, 830852858251312, 834288832182321, 836968891815974, 839855109969961, 843565961816117, 847276813666357, 850850226559028, 854148761561135, 857378577053742, 860951989942323, 864594122324020, 867961376794672, 871259911747631, 874558446733359, 878269298599989, 881567833581616, 884179173746725, 888096184064056, 891669596969011, 895174290393138, 898197947430955, 901977518782518, 905619651164212, 909124344571954, 911873123719207, 915583975585846, 919432266393655, 922524642928684, 926304214263862, 930221224560696, 933863356938292, 937368050337842, 940322987968554, 943415364487212, 946645180000303, 950149873416242, 954066883696696, 956953101821993, 960251636774959, 964031208130614, 967673340508212, 969941083281440, 973033459869740, 976194555869229, 979699249272883, 983341381646388, 987120953002038, 991037963286584, 995092412528698, 999078142298169, 1002995152586808, 1006843443406903, 1010554295244854, 1014677463988283, 1018457035331638, 1022580204042299, 1026703372769339, 1030208066172978, 1034331234920507, 1038042086774837, 1041890377582647, 1045601229441078, 1049793117644860, 1053503969499189, 1057627138226235, 1061475429046327, 1064567805593644, 1068278657447989, 1071783350876210, 1075700361136184, 1078792737658925, 1082915906422843, 1086695477758006, 1090956085438525, 1095147973642300, 1099202422880314, 1102913274759221, 1106830285043768, 1110128819988527, 1114251988748348, 1117962840606773, 1121948570380345, 1126003019606074, 1129988749391929, 1133837040183351, 1137960208926779, 1141533621835827, 1145862948980798, 1149711239792696, 1153834408515643, 1157201662990384, 1161256112240698, 1165585439397950, 1169571169179705, 1173694337886267, 1177611348183096, 1181322200037429, 1184964332402741, 1189087501129787, 1193279389333564, 1197402558085179, 1201938043672641, 1206267370829886, 1210390539552827, 1214238830372919, 1218430718576700, 1222279009400888, 1225852422314035, 1230387907885121, 1234648515582013, 1238221928458291, 1242482536147005, 1246468265932857, 1250316556744759, 1254027408607285, 1258562894186562, 1263098379786305, 1267427706951742, 1271757034108990, 1275536605431862, 1279659774167099, 1283989101328446, 1288524586936385, 1292579036174394, 1296977082820672, 1300894093097016, 1304536225486900, 1308521955285049, 1312438965532728, 1316974451152961, 1321509936756801, 1325220788619317, 1328931640453173, 1333260967630911, 1337727733758016, 1341644744054840, 1345630473812025, 1348654130841643, 1353189616465985, 1357931260508228, 1361710831851574, 1365765281077306, 1370163327731775, 1374011618551864, 1378821982058565, 1383082589751357, 1386793441605685, 1391535085635652, 1395314656954422, 1399781423089728, 1404591786608709, 1409333430642756, 1413662757787711, 1418404401842244, 1422939887441985, 1427612811995203, 1431117505382450, 1435446832597054, 1440051037665346, 1444586523260993, 1449328167290948, 1454207250290759, 1458948894316612, 1462934624081977, 1467470109677633, 1472005595289665, 1476747239336004, 1481488883374148, 1485612052088891, 1488841867630638, 1493171194779711, 1497981558282309, 1502242165979197, 1506777651562561, 1511725454026823, 1516329659123778, 1521208742094918, 1525194471868473, 1529661237991488, 1533853126170685, 1538526050760771, 1543336414259269, 1548284216744007, 1552338665957434, 1556736712628287, 1561272198248513, 1565738964359232, 1570480608401476, 1575084813469763, 1580170054895689, 1585392735287371, 1590134379329604, 1594669864929345, 1599755106351177, 1604290591938625, 1609100955469893, 1613430282618942, 1618103207192644, 1623051009669191, 1627998812129351, 1633221492521035, 1637550819690558, 1642292463720516, 1647446424623178, 1652394227107911, 1657479468533834, 1662427271014471, 1666344281299000, 1670673608468542, 1675621410920519, 1679813299132476, 1684898540562505, 1689708904089669, 1694175670212672, 1698504997349438, 1702834324555839, 1708057004922955, 1712936087902278, 1717746451408965, 1723037851289676, 1727985653778503, 1733139614668874, 1736919185975350, 1741454671620161, 1746196315641925, 1750869240182851, 1754786250500152, 1759802772441160, 1764750574909511, 1770110694258765, 1774577460369472, 1779937579726925, 1784954101688392, 1790245501544525, 1795262023481416, 1800141106501702, 1805363786864715, 1810655186737228, 1815465550264389, 1820413352740935, 1825498594150473, 1830721274546251, 1836081393887310, 1841578952198223, 1847145229977680, 1852574068799566, 1857453151795270, 1862881990617166, 1868379548923983, 1874014546180177, 1878756190210117, 1883910151112778, 1889201550981196, 1893805756053570, 1898684839065670, 1903907519440971, 1908580444018755, 1913734404921418, 1918957085292619, 1924454643599440, 1930020921391184, 1935587199162448, 1940603721099336, 1945895120992332, 1951049081899082, 1956065603844168, 1961838040066131, 1967404317849680, 1972695717722189, 1978124556544078, 1983828273281106, 1989463270533201, 1995166987274322, 2000320948168778, 2005887225968720, 2011522223220817, 2016882342565966, 2021417828198465, 2027121544915026, 2032687822694480, 2036879710943292, 2042583427635282, 2048218424891473, 2053715983190095, 2059144822011982, 2064711099807825, 2070483536029779, 2076255972235347, 2081822250018896, 2086907491448905, 2092542488709201, 2097902608058445, 2101750898886711, 2107729493522518, 2113501929744468, 2119343085439060, 2124703204767821, 2129857165670474, 2135217285056589, 2140989721262163, 2146693437990994, 2152740752128087, 2157825993549897, 2163667149260885, 2169164707571791, 2174937143773267, 2180709579982931, 2186275857778768, 2191910855022673, 2197270974392397, 2203249569036374, 2208747127339088, 2214107246667853, 2220085841340502, 2225239802243146, 2231218396895318, 2236441077270603, 2242557110896728, 2248398266595412, 2254308141766741, 2260080577984596, 2266059172632662, 2271488011462734, 2275954777585728, 2281933372250198, 2287911966885974, 2293546964158545, 2299456839329877, 2304816958691405, 2310589394905172, 2316842867460186, 2322752742631509, 2329006215211098, 2334503773501519, 2340344929216596, 2346117365438547, 2351889801656403, 2357456079439952, 2363159796148307, 2369000951855188, 2374567229630544, 2379858629507148, 2385905943644247, 2391197343529036, 2397175938160726, 2402810935416913, 2409201846949980, 2415386600040538, 2420952877815888, 2427137630918745, 2432429030799436, 2438888661784669, 2444798536951893, 2451258167965789, 2456824445761616, 2462596881971284, 2468712915572824, 2474966388148314, 2481151141242969, 2487061016410197, 2493108330539095, 2499293083641945, 2505202958813269, 2511387711912025, 2517778623424605, 2523825937549399, 2530354288044126, 2536539041138777, 2542586355275863, 2548702388877400, 2555093300406364, 2561552931416157, 2567737684510810, 2574334754469983, 2579832312784975, 2586223224293468, 2591995660511315, 2598592730474591, 2604365166712915, 2610962236655711, 2616940831316054, 2623125584414810, 2629172898539607, 2635288932153432, 2641679843686492, 2647108682459214, 2653018557683797, 2658859713386580, 2665388063848542, 2671366658508886, 2677757570046045, 2683530006247507, 2689783478818906, 2696517987747937, 2702496582391894, 2708887493924956, 2714041454868554, 2719882610534484, 2726685838932066, 2732870592022618, 2738436869843024, 2744415464458326, 2751218692860002, 2757815762815071, 2764206674360412, 2769772952094800, 2775888985725016, 2781867580418134, 2788533369833569, 2793687330715722, 2799047450130509, 2805438361626716, 2811210797824083, 2817601709344860, 2823786462431321, 2830314812942430, 2836980602374240, 2843715111299170, 2850587059173475, 2856565653854294, 2863506321188964, 2870309549594722, 2876563022166106, 2883503689513060, 2890375637395555, 2897178865789027, 2903707216283742, 2910304286238815, 2916145441970260, 2922673792428126, 2928927264970842, 2935661773912161, 2942671160748133, 2949680547584101, 2955934020163675, 2962118773270617, 2969128160082021, 2975519071590492, 2981841263679579, 2988644492048482, 2995516439935075, 3002457107290212, 3009535213602919, 3015651247233112, 3022729353533542, 3029738740369509, 3036679407724644, 3042451843983443, 3049323791816803, 3055233666984021, 3062243053836389, 3068908843272289, 3075643352189025, 3081690666342487, 3087806699952216, 3094197611440220, 3101413156739176, 3108491263051878, 3115706808330344, 3122029000390747, 3127870156105813, 3134879542896741, 3141614051809377, 3148692158150758, 3154670752770134, 3161199103256670, 3168071051163747, 3174874279557218, 3181471349545055, 3188618175314024, 3195490123208803, 3202293351598178, 3209440177387623, 3216312125282403, 3223321512093797, 3230124740487266, 3237340285778024, 3244280953124965, 3251152901023843, 3258574604720235, 3265102955231326, 3272387219961961, 3279396606781541, 3285924957280350, 3292315868817500, 3299119097219170, 3306197203511399, 3313756346181741, 3320628294043747, 3326950486108251, 3334234750867561, 3341175418222692, 3348665841408108, 3355262911363167, 3361859981301855, 3369212965566571, 3376497230321769, 3383300458690658, 3390241126078564, 3397250512898149, 3404672216619115, 3411544164481123, 3418690990282855, 3426112693987436, 3433328239257704, 3440406345590886, 3447759329822826, 3454837436123238, 3462396578797677, 3469887001987180, 3477308705683563, 3484730409392235, 3492358271543407, 3499986133682286, 3507407837403243, 3515035699542126, 3522663561689198, 3528779595319384, 3536063860058217, 3543279405324392, 3550494950606953, 3557916654291051, 3563895248975958, 3570629757904993, 3577639144728677, 3584648531548261, 3592070235248747, 3599560658442348, 3606776203724904, 3613716871067749, 3621413452695663, 3629041314850926, 3636256860125288, 3643266246953061, 3651100267530353, 3657697337522271, 3665119041189995, 3672265867004007, 3679962448623728, 3687590310758510, 3693981222340700, 3701196767570024, 3708343593351271, 3715627858090089, 3723187000780909, 3731021021358193, 3738442725083243, 3745658270361705, 3753079974066283, 3760776555673711, 3768335698331757, 3776238438393970, 3784003739494512, 3791219284777064, 3798228671584357, 3805444216891497, 3813140798503023, 3820493782751338, 3827984205936748, 3835955665467507, 3843858405517426, 3851829865064563, 3859870044076148, 3866948150388838, 3874782170970226, 3882547472087152, 3890450212132978, 3898215513249904, 3906118253303922, 3913883554408560, 3921923733424244, 3929963912444020, 3937660494063728, 3945631953594483, 3953465974179953, 3960956397389932, 3968515540039789, 3976349560608881, 3983427666954342, 3991192968022128, 3999026988628081, 4006105094965351, 4014351432386679, 4022529050364022, 4030637948864629, 4038678127876212, 4046855745849462, 4054140010633321, 4061974031190129, 4069189576468585, 4077435913906295, 4085613531883638, 4093310113511535, 4101144134072433, 4109115593631859, 4116193699919974, 4123752842627181, 4131655582677106, 4137977774733404, 4146224112175223, 4154333010675829, 4160311605319766, 4168557942777975, 4176735560751222, 4184638300825714, 4192609760344179, 4200924817279096, 4209171154741368, 4216592858454123, 4224976634861689, 4233429130745978, 4241950346119291, 4249509488793709, 4257961984673914, 4265864724744306, 4273217709000811, 4281257887987828, 4289710383872122, 4298162879768698, 4306271778248821, 4313899640399982, 4322145977862263, 4329361523107944, 4337332982663283, 4345854198040700, 4354512852367485, 4362553031403636, 4371142966229116, 4379251864729717, 4387841799579772, 4396363014948987, 4404540632914038, 4413061848287356, 4421308185733239, 4429073486850160, 4436770068502639, 4444810247485556, 4452781707020403, 4461302922397819, 4469480540358774, 4477314560981106, 4485560898398327, 4493807235860599, 4502534609668222]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/9ebf30eb34a1018a6a2849ca56f18848f818e6b8/proofs/Erdos402.erdos_402.R2.H2.R1.H1.R1.H1.lean#L156-L157 (via LTS Wiki)
set_option maxRecDepth 10000000 in
set_option maxRecDepth 10000000 in
theorem run0 : chkE W0 7001 65535 = true := by decide +kernel

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/9ebf30eb34a1018a6a2849ca56f18848f818e6b8/proofs/Erdos402.erdos_402.R2.H2.R1.H1.R1.H1.lean#L159-L161 (via LTS Wiki)
set_option maxRecDepth 10000000 in
set_option maxRecDepth 10000000 in
theorem cov0 : ∀ n, 7001 ≤ n → n ≤ 65535 → Good n :=
  chkE_sound W0 7001 65535 run0

end PW

open Finset

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/9ebf30eb34a1018a6a2849ca56f18848f818e6b8/reductions/Erdos402.erdos_402.R2.H2.R1.lean#L15-L32 (via LTS Wiki)
theorem double_gap_iff_endpoint {N p : ℕ} (hpN : N < p) (hp₂ : p < 2 * N) :
    (∀ α ∈ Icc ((p + 1) / 2) N,
      (N - α)^2 < α ∧ p - α ≤ N ∧ (N - (p - α))^2 < p - α) ↔
    (2 * N - p)^2 < p - N := by
  constructor
  · intro hall
    have hN : N ∈ Icc ((p + 1) / 2) N := mem_Icc.mpr ⟨by omega, le_rfl⟩
    have eq : N - (p - N) = 2 * N - p := by omega
    simpa only [eq] using (hall N hN).2.2
  · intro gap α ha
    obtain ⟨alo, ahi⟩ := mem_Icc.mp ha
    have a₁ : p - N ≤ α := by omega
    have a₂ : p - N ≤ p - α := Nat.sub_le_sub_left ahi p
    have b₁ : N - α ≤ 2 * N - p := by omega
    have b₂ : N - (p - α) ≤ 2 * N - p := by omega
    refine ⟨?_, by omega, ?_⟩
    · exact (Nat.pow_le_pow_left b₁ 2).trans_lt (gap.trans_le a₁)
    · exact (Nat.pow_le_pow_left b₂ 2).trans_lt (gap.trans_le a₂)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/9ebf30eb34a1018a6a2849ca56f18848f818e6b8/proofs/Erdos402.erdos_402.R2.H2.R1.H2.lean#L21-L44 (via LTS Wiki)
theorem e402c_close_aux (N α s t : ℕ) (hα : α < N) (hgap : (N - α) ^ 2 < α)
    (hle : s * t ≤ α) (hlt : s < t) (h1 : α * t < N * s) : False := by
  obtain ⟨δ, rfl⟩ : ∃ δ, N = α + δ := ⟨N - α, by omega⟩
  rw [Nat.add_sub_cancel_left] at hgap
  have hα0 : 0 < α := by
    rcases Nat.eq_zero_or_pos α with h | h
    · subst h; simp at hgap
    · exact h
  have ht0 : 0 < t := by omega
  have h6 : α * (s + 1) ≤ α * t := Nat.mul_le_mul_left α hlt
  have h7 : δ * (s + 1) ≤ δ * t := Nat.mul_le_mul_left δ hlt
  have hA : α + δ < δ * t := by nlinarith
  have hB : t * t < α + δ := by
    have h3 : α * t * t < (α + δ) * s * t := Nat.mul_lt_mul_of_pos_right h1 ht0
    have h4 : (α + δ) * s * t ≤ (α + δ) * α := by
      rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left _ hle
    have h5 : α * (t * t) < α * (α + δ) := by nlinarith
    exact Nat.lt_of_mul_lt_mul_left h5
  have hC : (α + δ) * (α + δ) < (δ * t) * (δ * t) := Nat.mul_self_lt_mul_self hA
  have hD : δ * δ ≤ α := by nlinarith
  have hE : δ * δ * (t * t) ≤ α * (t * t) := Nat.mul_le_mul_right _ hD
  have hF : α * (t * t) < α * (α + δ) := Nat.mul_lt_mul_of_pos_left hB hα0
  have hG : α * (α + δ) ≤ (α + δ) * (α + δ) := Nat.mul_le_mul_right _ (by omega)
  nlinarith

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/9ebf30eb34a1018a6a2849ca56f18848f818e6b8/proofs/Erdos402.erdos_402.R2.H2.R1.H2.lean#L46-L61 (via LTS Wiki)
theorem e402c_close (N α s t : ℕ) (hα : α < N) (hgap : (N - α) ^ 2 < α)
    (hs : s ∣ α) (ht : t ∣ α) (hco : Nat.Coprime s t)
    (h1 : α * t < N * s) (h2 : α * s < N * t) : s = 1 ∧ t = 1 := by
  have hα0 : 0 < α := by
    rcases Nat.eq_zero_or_pos α with h | h
    · subst h; simp at hgap
    · exact h
  have hle : s * t ≤ α := Nat.le_of_dvd hα0 (Nat.Coprime.mul_dvd_of_dvd_of_dvd hco hs ht)
  have hEq : s = t := by
    rcases Nat.lt_trichotomy s t with h | h | h
    · exact (e402c_close_aux N α s t hα hgap hle h h1).elim
    · exact h
    · exact (e402c_close_aux N α t s hα hgap (by rwa [Nat.mul_comm]) h h2).elim
  subst hEq
  have h1' : s = 1 := (Nat.coprime_self s).mp hco
  exact ⟨h1', h1'⟩

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/9ebf30eb34a1018a6a2849ca56f18848f818e6b8/proofs/Erdos402.erdos_402.R2.H2.R1.H2.lean#L63-L74 (via LTS Wiki)
theorem e402c_gcd_dvd (u v x y : ℕ) (huv : Nat.Coprime u v) (hxy : Nat.Coprime x y) :
    Nat.gcd (u * x) (v * y) ∣ Nat.gcd u y * Nat.gcd x v := by
  have h := Nat.gcd_mul_right_dvd_mul_gcd (v * y) u x
  have e1 : Nat.gcd (v * y) u = Nat.gcd u y := by
    rw [Nat.gcd_comm]
    exact Nat.Coprime.gcd_mul_left_cancel_right y huv.symm
  have e2 : Nat.gcd (v * y) x = Nat.gcd x v := by
    rw [Nat.gcd_comm]
    exact Nat.Coprime.gcd_mul_right_cancel_right v hxy.symm
  rw [e1, e2] at h
  rw [Nat.gcd_comm (u * x) (v * y)]
  exact h

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/9ebf30eb34a1018a6a2849ca56f18848f818e6b8/proofs/Erdos402.erdos_402.R2.H2.R1.H2.lean#L77-L191 (via LTS Wiki)
theorem e402c_core (N u v x y : ℕ) (hx : 0 < x) (hy : 0 < y)
    (hxy : Nat.Coprime x y) (huv : Nat.Coprime u v)
    (hu : u < N) (hv : v < N) (gu : (N - u) ^ 2 < u) (gv : (N - v) ^ 2 < v)
    (hN : N < 2 * u ∨ N < 2 * v)
    (c1 : u * x < N * Nat.gcd (u * x) (v * y)) (c2 : v * y < N * Nat.gcd (u * x) (v * y))
    (c3 : v * x < N * Nat.gcd (v * x) (u * y)) (c4 : u * y < N * Nat.gcd (v * x) (u * y)) :
    x = 1 ∧ y = 1 := by
  have hu0 : 0 < u := by
    rcases Nat.eq_zero_or_pos u with h | h
    · subst h; simp at gu
    · exact h
  have hv0 : 0 < v := by
    rcases Nat.eq_zero_or_pos v with h | h
    · subst h; simp at gv
    · exact h
  have hs0 : 0 < Nat.gcd u y := Nat.gcd_pos_of_pos_left y hu0
  have hs'0 : 0 < Nat.gcd v y := Nat.gcd_pos_of_pos_left y hv0
  have ht0 : 0 < Nat.gcd x v := Nat.gcd_pos_of_pos_left v hx
  have ht'0 : 0 < Nat.gcd x u := Nat.gcd_pos_of_pos_left u hx
  have hG1 : Nat.gcd (u * x) (v * y) ≤ Nat.gcd u y * Nat.gcd x v :=
    Nat.le_of_dvd (Nat.mul_pos hs0 ht0) (e402c_gcd_dvd u v x y huv hxy)
  have hG2 : Nat.gcd (v * x) (u * y) ≤ Nat.gcd v y * Nat.gcd x u :=
    Nat.le_of_dvd (Nat.mul_pos hs'0 ht'0) (e402c_gcd_dvd v u x y huv.symm hxy)
  have hcx : Nat.Coprime (Nat.gcd x v) (Nat.gcd x u) :=
    Nat.Coprime.coprime_dvd_left (Nat.gcd_dvd_right x v)
      (Nat.Coprime.coprime_dvd_right (Nat.gcd_dvd_right x u) huv.symm)
  have hxle : Nat.gcd x v * Nat.gcd x u ≤ x :=
    Nat.le_of_dvd hx
      (Nat.Coprime.mul_dvd_of_dvd_of_dvd hcx (Nat.gcd_dvd_left x v) (Nat.gcd_dvd_left x u))
  have hcy : Nat.Coprime (Nat.gcd u y) (Nat.gcd v y) :=
    Nat.Coprime.coprime_dvd_left (Nat.gcd_dvd_left u y)
      (Nat.Coprime.coprime_dvd_right (Nat.gcd_dvd_left v y) huv)
  have hyle : Nat.gcd u y * Nat.gcd v y ≤ y :=
    Nat.le_of_dvd hy
      (Nat.Coprime.mul_dvd_of_dvd_of_dvd hcy (Nat.gcd_dvd_right u y) (Nat.gcd_dvd_right v y))
  have hco1 : Nat.Coprime (Nat.gcd u y) (Nat.gcd x u) :=
    Nat.Coprime.coprime_dvd_left (Nat.gcd_dvd_right u y)
      (Nat.Coprime.coprime_dvd_right (Nat.gcd_dvd_left x u) hxy.symm)
  have hco2 : Nat.Coprime (Nat.gcd v y) (Nat.gcd x v) :=
    Nat.Coprime.coprime_dvd_left (Nat.gcd_dvd_right v y)
      (Nat.Coprime.coprime_dvd_right (Nat.gcd_dvd_left x v) hxy.symm)
  have hsu : Nat.gcd u y ∣ u := Nat.gcd_dvd_left u y
  have ht'u : Nat.gcd x u ∣ u := Nat.gcd_dvd_right x u
  have hs'v : Nat.gcd v y ∣ v := Nat.gcd_dvd_left v y
  have htv : Nat.gcd x v ∣ v := Nat.gcd_dvd_right x v
  generalize Nat.gcd (u * x) (v * y) = G1 at c1 c2 hG1
  generalize Nat.gcd (v * x) (u * y) = G2 at c3 c4 hG2
  generalize Nat.gcd u y = s at hG1 hyle hco1 hsu hs0 hcy
  generalize Nat.gcd x u = t' at hG2 hxle hco1 ht'u ht'0 hcx
  generalize Nat.gcd v y = s' at hG2 hyle hco2 hs'v hs'0 hcy
  generalize Nat.gcd x v = t at hG1 hxle hco2 htv ht0 hcx
  have i : u * t' < N * s := by
    have a1 : u * (t * t') ≤ u * x := Nat.mul_le_mul_left u hxle
    have a2 : N * G1 ≤ N * (s * t) := Nat.mul_le_mul_left N hG1
    have a3 : (u * t') * t < (N * s) * t :=
      calc (u * t') * t = u * (t * t') := by ring
        _ ≤ u * x := a1
        _ < N * G1 := c1
        _ ≤ N * (s * t) := a2
        _ = (N * s) * t := by ring
    exact Nat.lt_of_mul_lt_mul_right a3
  have ii' : u * s < N * t' := by
    have a1 : u * (s * s') ≤ u * y := Nat.mul_le_mul_left u hyle
    have a2 : N * G2 ≤ N * (s' * t') := Nat.mul_le_mul_left N hG2
    have a3 : (u * s) * s' < (N * t') * s' :=
      calc (u * s) * s' = u * (s * s') := by ring
        _ ≤ u * y := a1
        _ < N * G2 := c4
        _ ≤ N * (s' * t') := a2
        _ = (N * t') * s' := by ring
    exact Nat.lt_of_mul_lt_mul_right a3
  obtain ⟨hs1, ht'1⟩ := e402c_close N u s t' hu gu hsu ht'u hco1 i ii'
  have i' : v * s' < N * t := by
    have a1 : v * (s * s') ≤ v * y := Nat.mul_le_mul_left v hyle
    have a2 : N * G1 ≤ N * (s * t) := Nat.mul_le_mul_left N hG1
    have a3 : (v * s') * s < (N * t) * s :=
      calc (v * s') * s = v * (s * s') := by ring
        _ ≤ v * y := a1
        _ < N * G1 := c2
        _ ≤ N * (s * t) := a2
        _ = (N * t) * s := by ring
    exact Nat.lt_of_mul_lt_mul_right a3
  have ii : v * t < N * s' := by
    have a1 : v * (t * t') ≤ v * x := Nat.mul_le_mul_left v hxle
    have a2 : N * G2 ≤ N * (s' * t') := Nat.mul_le_mul_left N hG2
    have a3 : (v * t) * t' < (N * s') * t' :=
      calc (v * t) * t' = v * (t * t') := by ring
        _ ≤ v * x := a1
        _ < N * G2 := c3
        _ ≤ N * (s' * t') := a2
        _ = (N * s') * t' := by ring
    exact Nat.lt_of_mul_lt_mul_right a3
  obtain ⟨hs'1, ht1⟩ := e402c_close N v s' t hv gv hs'v htv hco2 ii i'
  subst hs1 ht'1 hs'1 ht1
  have hG1' : G1 ≤ 1 := by simpa using hG1
  have hG2' : G2 ≤ 1 := by simpa using hG2
  have b1 : N * G1 ≤ N * 1 := Nat.mul_le_mul_left N hG1'
  have b2 : N * G2 ≤ N * 1 := Nat.mul_le_mul_left N hG2'
  have hx2 : x < 2 := by
    by_contra h
    have h2 : 2 ≤ x := by omega
    rcases hN with hN | hN
    · have := Nat.mul_le_mul_left u h2
      omega
    · have := Nat.mul_le_mul_left v h2
      omega
  have hy2 : y < 2 := by
    by_contra h
    have h2 : 2 ≤ y := by omega
    rcases hN with hN | hN
    · have := Nat.mul_le_mul_left u h2
      omega
    · have := Nat.mul_le_mul_left v h2
      omega
  exact ⟨by omega, by omega⟩

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/9ebf30eb34a1018a6a2849ca56f18848f818e6b8/proofs/Erdos402.erdos_402.R2.H2.R1.H2.lean#L194-L235 (via LTS Wiki)
theorem e402c_mult (N u v d d' : ℕ) (hd : 0 < d) (hd' : 0 < d') (huv : Nat.Coprime u v)
    (hu : u < N) (hv : v < N) (gu : (N - u) ^ 2 < u) (gv : (N - v) ^ 2 < v)
    (hN : N < 2 * u ∨ N < 2 * v)
    (c1 : u * d < N * Nat.gcd (u * d) (v * d')) (c2 : v * d' < N * Nat.gcd (u * d) (v * d'))
    (c3 : v * d < N * Nat.gcd (v * d) (u * d')) (c4 : u * d' < N * Nat.gcd (v * d) (u * d')) :
    d = d' := by
  obtain ⟨x, y, hxy, hdx, hdy⟩ := Nat.exists_coprime d d'
  have hg : 0 < Nat.gcd d d' := Nat.gcd_pos_of_pos_left d' hd
  generalize Nat.gcd d d' = g at hdx hdy hg
  subst hdx hdy
  have hx : 0 < x := by
    rcases Nat.eq_zero_or_pos x with h | h
    · subst h; simp at hd
    · exact h
  have hy : 0 < y := by
    rcases Nat.eq_zero_or_pos y with h | h
    · subst h; simp at hd'
    · exact h
  have e1 : Nat.gcd (u * (x * g)) (v * (y * g)) = Nat.gcd (u * x) (v * y) * g := by
    rw [← Nat.mul_assoc, ← Nat.mul_assoc, Nat.gcd_mul_right]
  have e2 : Nat.gcd (v * (x * g)) (u * (y * g)) = Nat.gcd (v * x) (u * y) * g := by
    rw [← Nat.mul_assoc, ← Nat.mul_assoc, Nat.gcd_mul_right]
  rw [e1] at c1 c2
  rw [e2] at c3 c4
  have c1' : u * x < N * Nat.gcd (u * x) (v * y) := by
    have h : (u * x) * g < (N * Nat.gcd (u * x) (v * y)) * g := by
      rw [Nat.mul_assoc, Nat.mul_assoc]; exact c1
    exact Nat.lt_of_mul_lt_mul_right h
  have c2' : v * y < N * Nat.gcd (u * x) (v * y) := by
    have h : (v * y) * g < (N * Nat.gcd (u * x) (v * y)) * g := by
      rw [Nat.mul_assoc, Nat.mul_assoc]; exact c2
    exact Nat.lt_of_mul_lt_mul_right h
  have c3' : v * x < N * Nat.gcd (v * x) (u * y) := by
    have h : (v * x) * g < (N * Nat.gcd (v * x) (u * y)) * g := by
      rw [Nat.mul_assoc, Nat.mul_assoc]; exact c3
    exact Nat.lt_of_mul_lt_mul_right h
  have c4' : u * y < N * Nat.gcd (v * x) (u * y) := by
    have h : (u * y) * g < (N * Nat.gcd (v * x) (u * y)) * g := by
      rw [Nat.mul_assoc, Nat.mul_assoc]; exact c4
    exact Nat.lt_of_mul_lt_mul_right h
  obtain ⟨rfl, rfl⟩ := e402c_core N u v x y hx hy hxy huv hu hv gu gv hN c1' c2' c3' c4'
  rfl

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/9ebf30eb34a1018a6a2849ca56f18848f818e6b8/proofs/Erdos402.erdos_402.R2.H2.R1.H2.lean#L238-L250 (via LTS Wiki)
theorem e402c_pair (A : Finset ℕ) (h0 : 0 ∉ A)
    (hlt : ∀ a ∈ A, ∀ b ∈ A, a < A.card * a.gcd b) (a b : ℕ) (ha : a ∈ A) (hb : b ∈ A) :
    ∃ g u v, 0 < g ∧ a = u * g ∧ b = v * g ∧ Nat.Coprime u v ∧ u < A.card ∧ v < A.card ∧
      Nat.gcd a b = g := by
  have ha0 : 0 < a := Nat.pos_of_ne_zero (fun h => h0 (h ▸ ha))
  obtain ⟨u, v, huv, hau, hbv⟩ := Nat.exists_coprime a b
  have h1 := hlt a ha b hb
  have h2 := hlt b hb a ha
  rw [Nat.gcd_comm b a] at h2
  have hg0 : 0 < Nat.gcd a b := Nat.gcd_pos_of_pos_left b ha0
  refine ⟨Nat.gcd a b, u, v, hg0, hau, hbv, huv, ?_, ?_, rfl⟩
  · exact Nat.lt_of_mul_lt_mul_right (lt_of_eq_of_lt hau.symm h1)
  · exact Nat.lt_of_mul_lt_mul_right (lt_of_eq_of_lt hbv.symm h2)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/9ebf30eb34a1018a6a2849ca56f18848f818e6b8/proofs/Erdos402.erdos_402.R2.H2.R1.H2.lean#L253-L277 (via LTS Wiki)
theorem e402c_notdvd (A : Finset ℕ) (p : ℕ) (h0 : 0 ∉ A) (hg : A.gcd id = 1)
    (hp : p.Prime) (hNp : A.card < p)
    (hlt : ∀ a ∈ A, ∀ b ∈ A, a < A.card * a.gcd b) (a : ℕ) (ha : a ∈ A) : ¬ p ∣ a := by
  intro hpa
  have hex : ∃ b ∈ A, ¬ p ∣ b := by
    by_contra hall
    have hall' : ∀ b ∈ A, p ∣ id b := by
      intro b hb
      by_contra hnb
      exact hall ⟨b, hb, hnb⟩
    have h1 : p ∣ A.gcd id := Finset.dvd_gcd hall'
    rw [hg] at h1
    exact hp.one_lt.ne' (Nat.dvd_one.mp h1)
  obtain ⟨b, hb, hpb⟩ := hex
  obtain ⟨g, u, v, hg0, hau, hbv, huv, hu, hv, -⟩ := e402c_pair A h0 hlt a b ha hb
  have hpg : ¬ p ∣ g := fun h => hpb (by rw [hbv]; exact Dvd.dvd.mul_left h v)
  rw [hau] at hpa
  have hpu : p ∣ u := (hp.dvd_mul.mp hpa).resolve_right hpg
  have hu0 : 0 < u := by
    rcases Nat.eq_zero_or_pos u with h | h
    · rw [h, Nat.zero_mul] at hau
      exact absurd (hau ▸ ha) h0
    · exact h
  have := Nat.le_of_dvd hu0 hpu
  omega

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/9ebf30eb34a1018a6a2849ca56f18848f818e6b8/proofs/Erdos402.erdos_402.R2.H2.R1.H2.lean#L280-L307 (via LTS Wiki)
theorem e402c_sum (A : Finset ℕ) (p : ℕ) (h0 : 0 ∉ A) (hp : p.Prime) (hNp : A.card < p)
    (hlt : ∀ a ∈ A, ∀ b ∈ A, a < A.card * a.gcd b) (hnd : ∀ a ∈ A, ¬ p ∣ a)
    (a b : ℕ) (ha : a ∈ A) (hb : b ∈ A) (hab : p ∣ a + b) :
    ∃ g u v, 0 < g ∧ a = u * g ∧ b = v * g ∧ Nat.Coprime u v ∧ u < A.card ∧ v < A.card ∧
      u + v = p ∧ Nat.gcd a b = g := by
  obtain ⟨g, u, v, hg0, hau, hbv, huv, hu, hv, hgab⟩ := e402c_pair A h0 hlt a b ha hb
  refine ⟨g, u, v, hg0, hau, hbv, huv, hu, hv, ?_, hgab⟩
  have hpg : ¬ p ∣ g := fun h => hnd a ha (by rw [hau]; exact Dvd.dvd.mul_left h u)
  have h1 : p ∣ (u + v) * g := by
    rw [Nat.add_mul, ← hau, ← hbv]; exact hab
  have h2 : p ∣ u + v := (hp.dvd_mul.mp h1).resolve_right hpg
  have hu0 : 0 < u := by
    rcases Nat.eq_zero_or_pos u with h | h
    · rw [h, Nat.zero_mul] at hau
      exact absurd (hau ▸ ha) h0
    · exact h
  obtain ⟨k, hk⟩ := h2
  have hk1 : k = 1 := by
    have hkpos : 0 < k := by
      rcases Nat.eq_zero_or_pos k with h | h
      · subst h; omega
      · exact h
    by_contra hne
    have h2k : 2 ≤ k := by omega
    have := Nat.mul_le_mul_left p h2k
    omega
  subst hk1
  omega

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/9ebf30eb34a1018a6a2849ca56f18848f818e6b8/proofs/Erdos402.erdos_402.R2.H2.R1.H2.lean#L310-L324 (via LTS Wiki)
theorem e402c_inj_le (A : Finset ℕ) (p : ℕ) (h0 : 0 ∉ A) (hp : p.Prime) (hNp : A.card < p)
    (hlt : ∀ a ∈ A, ∀ b ∈ A, a < A.card * a.gcd b) (hnd : ∀ a ∈ A, ¬ p ∣ a)
    (a b : ℕ) (ha : a ∈ A) (hb : b ∈ A) (hba : b ≤ a) (hmod : a % p = b % p) : a = b := by
  obtain ⟨g, u, v, hg0, hau, hbv, huv, hu, hv, -⟩ := e402c_pair A h0 hlt a b ha hb
  have hpg : ¬ p ∣ g := fun h => hnd a ha (by rw [hau]; exact Dvd.dvd.mul_left h u)
  have h1 : p ∣ a - b := (Nat.modEq_iff_dvd' hba).mp hmod.symm
  have h2 : a - b = (u - v) * g := by rw [hau, hbv, Nat.sub_mul]
  rw [h2] at h1
  have h3 : p ∣ u - v := (hp.dvd_mul.mp h1).resolve_right hpg
  have h4 : u - v = 0 := Nat.eq_zero_of_dvd_of_lt h3 (by omega)
  have h5 : v ≤ u := by
    rw [hau, hbv] at hba
    exact Nat.le_of_mul_le_mul_right hba hg0
  have h6 : u = v := by omega
  rw [hau, hbv, h6]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/9ebf30eb34a1018a6a2849ca56f18848f818e6b8/proofs/Erdos402.erdos_402.R2.H2.R1.H2.lean#L326-L331 (via LTS Wiki)
theorem e402c_inj (A : Finset ℕ) (p : ℕ) (h0 : 0 ∉ A) (hp : p.Prime) (hNp : A.card < p)
    (hlt : ∀ a ∈ A, ∀ b ∈ A, a < A.card * a.gcd b) (hnd : ∀ a ∈ A, ¬ p ∣ a)
    (a b : ℕ) (ha : a ∈ A) (hb : b ∈ A) (hmod : a % p = b % p) : a = b := by
  rcases le_total b a with h | h
  · exact e402c_inj_le A p h0 hp hNp hlt hnd a b ha hb h hmod
  · exact (e402c_inj_le A p h0 hp hNp hlt hnd b a hb ha h hmod.symm).symm

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/9ebf30eb34a1018a6a2849ca56f18848f818e6b8/proofs/Erdos402.erdos_402.R2.H2.R1.H2.lean#L334-L471 (via LTS Wiki)
theorem e402c_main (A : Finset ℕ) (p : ℕ) (h0 : 0 ∉ A) (hg : A.gcd id = 1)
    (hp : p.Prime) (hNp : A.card < p) (hp2 : p < 2 * A.card)
    (hgap : ∀ α ∈ Finset.Icc ((p + 1) / 2) A.card,
        (A.card - α) ^ 2 < α ∧ p - α ≤ A.card ∧ (A.card - (p - α)) ^ 2 < p - α)
    (hlt : ∀ a ∈ A, ∀ b ∈ A, a < A.card * a.gcd b) : False := by
  classical
  have hnd : ∀ a ∈ A, ¬ p ∣ a := fun a ha => e402c_notdvd A p h0 hg hp hNp hlt a ha
  have hinj : ∀ a ∈ A, ∀ b ∈ A, a % p = b % p → a = b :=
    fun a ha b hb h => e402c_inj A p h0 hp hNp hlt hnd a b ha hb h
  have hmodpos : ∀ a ∈ A, 0 < a % p :=
    fun a ha => Nat.pos_of_ne_zero (fun h => hnd a ha (Nat.dvd_of_mod_eq_zero h))
  have hmodlt : ∀ a : ℕ, a % p < p := fun a => Nat.mod_lt a hp.pos
  obtain ⟨U, hU⟩ : ∃ U : Finset ℕ, U = A.filter (fun a => ¬ ∃ b ∈ A, p ∣ a + b) := ⟨_, rfl⟩
  obtain ⟨M, hM⟩ : ∃ M : Finset ℕ, M = A.filter (fun a => ∃ b ∈ A, p ∣ a + b) := ⟨_, rfl⟩
  have hMU : M.card + U.card = A.card := by
    rw [hM, hU]; exact Finset.card_filter_add_card_filter_not _
  have hUmem : ∀ a ∈ U, a ∈ A ∧ ¬ ∃ b ∈ A, p ∣ a + b := by
    intro a ha; rw [hU] at ha; exact Finset.mem_filter.mp ha
  have hMmem : ∀ a ∈ M, a ∈ A ∧ ∃ b ∈ A, p ∣ a + b := by
    intro a ha; rw [hM] at ha; exact Finset.mem_filter.mp ha
  -- residues of A, and negated residues of the elements without a partner
  have hR : (A.image (fun a => a % p)).card = A.card := by
    apply Finset.card_image_of_injOn
    intro a ha b hb h
    have ha' : a ∈ A := ha
    have hb' : b ∈ A := hb
    exact hinj a ha' b hb' h
  have hR' : (U.image (fun a => p - a % p)).card = U.card := by
    apply Finset.card_image_of_injOn
    intro a ha b hb h
    have ha' : a ∈ U := ha
    have hb' : b ∈ U := hb
    have h' : p - a % p = p - b % p := h
    have h1 := hmodlt a
    have h2 := hmodlt b
    have h3 : a % p = b % p := by omega
    exact hinj a (hUmem a ha').1 b (hUmem b hb').1 h3
  have hdisj : Disjoint (A.image (fun a => a % p)) (U.image (fun a => p - a % p)) := by
    rw [Finset.disjoint_left]
    intro x hx hx'
    obtain ⟨a, ha, hax⟩ := Finset.mem_image.mp hx
    obtain ⟨b, hb, hbx⟩ := Finset.mem_image.mp hx'
    have hax' : a % p = x := hax
    have hbx' : p - b % p = x := hbx
    apply (hUmem b hb).2
    refine ⟨a, ha, ?_⟩
    have h1 := hmodlt b
    have h2 : b % p + a % p = p := by omega
    exact Nat.dvd_of_mod_eq_zero (by rw [Nat.add_mod, h2, Nat.mod_self])
  have hsub : A.image (fun a => a % p) ∪ U.image (fun a => p - a % p) ⊆ Finset.Ico 1 p := by
    intro x hx
    rw [Finset.mem_Ico]
    rcases Finset.mem_union.mp hx with hx | hx
    · obtain ⟨a, ha, hax⟩ := Finset.mem_image.mp hx
      have hax' : a % p = x := hax
      have h1 := hmodpos a ha
      have h2 := hmodlt a
      constructor <;> omega
    · obtain ⟨b, hb, hbx⟩ := Finset.mem_image.mp hx
      have hbx' : p - b % p = x := hbx
      have h1 := hmodpos b (hUmem b hb).1
      have h2 := hmodlt b
      constructor <;> omega
  have hcount : A.card + U.card ≤ p - 1 := by
    have h := Finset.card_le_card hsub
    rw [Finset.card_union_of_disjoint hdisj, hR, hR', Nat.card_Ico] at h
    exact h
  -- the pairs with p | a + b
  obtain ⟨P, hP⟩ : ∃ P : Finset (ℕ × ℕ),
      P = (A ×ˢ A).filter (fun ab => p ∣ ab.1 + ab.2) := ⟨_, rfl⟩
  have hPmem : ∀ ab : ℕ × ℕ, ab ∈ P ↔ (ab.1 ∈ A ∧ ab.2 ∈ A) ∧ p ∣ ab.1 + ab.2 := by
    intro ab; rw [hP, Finset.mem_filter, Finset.mem_product]
  have hMP : M.card ≤ P.card := by
    apply Finset.card_le_card_of_surjOn Prod.fst
    intro a ha
    have ha' : a ∈ M := ha
    obtain ⟨haA, b, hb, hab⟩ := hMmem a ha'
    have hmem : (a, b) ∈ P := (hPmem (a, b)).mpr ⟨⟨haA, hb⟩, hab⟩
    exact ⟨(a, b), hmem, rfl⟩
  have hdata : ∀ ab ∈ P, ∃ g u v, 0 < g ∧ ab.1 = u * g ∧ ab.2 = v * g ∧ Nat.Coprime u v ∧
      u < A.card ∧ v < A.card ∧ u + v = p ∧ ab.1 / Nat.gcd ab.1 ab.2 = u := by
    intro ab hab
    obtain ⟨⟨ha, hb⟩, hdvd⟩ := (hPmem ab).mp hab
    obtain ⟨g, u, v, hg0, hau, hbv, huv, hu, hv, hsum, hgab⟩ :=
      e402c_sum A p h0 hp hNp hlt hnd ab.1 ab.2 ha hb hdvd
    refine ⟨g, u, v, hg0, hau, hbv, huv, hu, hv, hsum, ?_⟩
    rw [hgab]
    exact Nat.div_eq_of_eq_mul_left hg0 hau
  have hPI : P.card ≤ (Finset.Icc (p - A.card + 1) (A.card - 1)).card := by
    apply Finset.card_le_card_of_injOn (fun ab : ℕ × ℕ => ab.1 / Nat.gcd ab.1 ab.2)
    · intro ab hab
      have hab' : ab ∈ P := hab
      obtain ⟨g, u, v, hg0, hau, hbv, huv, hu, hv, hsum, hq⟩ := hdata ab hab'
      show ab.1 / Nat.gcd ab.1 ab.2 ∈ Finset.Icc (p - A.card + 1) (A.card - 1)
      rw [hq, Finset.mem_Icc]
      omega
    · intro ab hab ab' hab' heq
      have habP : ab ∈ P := hab
      have habP' : ab' ∈ P := hab'
      have hab1 := (hPmem ab).mp habP
      have hab2 := (hPmem ab').mp habP'
      obtain ⟨g, u, v, hg0, hau, hbv, huv, hu, hv, hsum, hq⟩ := hdata ab habP
      obtain ⟨g', u', v', hg0', hau', hbv', huv', hu', hv', hsum', hq'⟩ := hdata ab' habP'
      have heq' : u = u' := by
        have h : ab.1 / Nat.gcd ab.1 ab.2 = ab'.1 / Nat.gcd ab'.1 ab'.2 := heq
        rw [hq, hq'] at h
        exact h
      subst heq'
      have hvv : v = v' := by omega
      subst hvv
      have hgaps : (A.card - u) ^ 2 < u ∧ (A.card - v) ^ 2 < v := by
        rcases le_total v u with hvu | hvu
        · have hmem : u ∈ Finset.Icc ((p + 1) / 2) A.card := by
            rw [Finset.mem_Icc]; omega
          obtain ⟨g1, -, g2⟩ := hgap u hmem
          have hpv : p - u = v := by omega
          rw [hpv] at g2
          exact ⟨g1, g2⟩
        · have hmem : v ∈ Finset.Icc ((p + 1) / 2) A.card := by
            rw [Finset.mem_Icc]; omega
          obtain ⟨g1, -, g2⟩ := hgap v hmem
          have hpu : p - v = u := by omega
          rw [hpu] at g2
          exact ⟨g2, g1⟩
      have c1 := hlt ab.1 hab1.1.1 ab'.2 hab2.1.2
      have c2 := hlt ab'.2 hab2.1.2 ab.1 hab1.1.1
      have c3 := hlt ab.2 hab1.1.2 ab'.1 hab2.1.1
      have c4 := hlt ab'.1 hab2.1.1 ab.2 hab1.1.2
      rw [Nat.gcd_comm] at c2 c4
      rw [hau, hbv'] at c1 c2
      rw [hbv, hau'] at c3 c4
      have hgg : g = g' :=
        e402c_mult A.card u v g g' hg0 hg0' huv hu hv hgaps.1 hgaps.2 (by omega) c1 c2 c3 c4
      apply Prod.ext
      · rw [hau, hau', hgg]
      · rw [hbv, hbv', hgg]
  rw [Nat.card_Icc] at hPI
  omega

theorem medium (B : Finset ℕ) (h0 : 0 ∉ B) (hg : B.gcd id = 1)
    (lo : 7001 ≤ B.card) (hi : B.card ≤ 65535) :
    ∃ a ∈ B, ∃ b ∈ B, B.card * a.gcd b ≤ a := by
  obtain ⟨p, _, hp, _, hNp, hpN, _, _, _, hgap⟩ := PW.cov0 B.card lo hi
  by_contra hbad
  apply e402c_main B p h0 hg hp hNp hpN ((double_gap_iff_endpoint hNp hpN).2 hgap)
  intro a ha b hb
  exact lt_of_not_ge (fun h => hbad ⟨a, ha, b, hb, h⟩)

end GrahamMid

namespace GrahamMid

private def lowExceptions : List ℕ := [11, 14, 18, 26, 29, 48, 61, 62, 63, 74, 105, 111, 153, 165, 270, 677, 678, 679, 680]

private def lowPass (last : ℕ) : List (ℕ × ℕ) → ℕ → Bool
  | [], left => decide (last < left)
  | (p, right) :: rest, left =>
    (if p = 0 then decide (left = right ∧ left ∈ lowExceptions)
     else PW.isP p && decide (p < 25000000 ∧ right < p ∧ p < 2 * left ∧ (2 * right - p)^2 < p - right)) &&
    lowPass last rest (right + 1)

private theorem lowPass_sound {rows : List (ℕ × ℕ)} {left last n : ℕ}
    (check : lowPass last rows left = true) (nlo : left ≤ n) (nhi : n ≤ last) :
    n ∈ lowExceptions ∨ ∃ p : ℕ, p.Prime ∧ n < p ∧ p < 2*n ∧ (2*n-p)^2 < p-n := by
  induction rows generalizing left with
  | nil =>
    change decide (last < left) = true at check
    have := of_decide_eq_true check
    omega
  | cons row rows ih =>
    obtain ⟨p, right⟩ := row
    change ((if p = 0 then decide (left = right ∧ left ∈ lowExceptions)
      else PW.isP p && decide (p < 25000000 ∧ right < p ∧ p < 2*left ∧ (2*right-p)^2 < p-right)) &&
      lowPass last rows (right+1)) = true at check
    obtain ⟨hrow, htail⟩ := Bool.and_eq_true_iff.mp check
    by_cases hr : n ≤ right
    · by_cases hp : p = 0
      · rw [if_pos hp] at hrow
        obtain ⟨same, member⟩ := of_decide_eq_true hrow
        have en : n = left := by omega
        exact Or.inl (en ▸ member)
      · rw [if_neg hp] at hrow
        obtain ⟨tested, bounds⟩ := Bool.and_eq_true_iff.mp hrow
        obtain ⟨size, above, below, gap⟩ := of_decide_eq_true bounds
        have prime := (PW.isP_iff p size).mp tested
        have reduce : 2*n-p ≤ 2*right-p := by omega
        exact Or.inr ⟨p, prime, lt_of_le_of_lt hr above, by omega,
          (Nat.pow_le_pow_left reduce 2).trans_lt (gap.trans_le (by omega))⟩
    · exact ih htail (by omega)

private theorem lowBlock11 : lowPass 85 [
    (0, 11), (23, 13), (0, 14), (29, 16), (31, 17), (0, 18), (37, 20),
    (41, 22), (43, 23), (47, 25), (0, 26), (53, 28), (0, 29), (59, 32),
    (61, 33), (67, 36), (73, 39), (79, 42), (83, 44), (89, 47), (0, 48),
    (97, 51), (103, 54), (109, 58), (113, 60), (0, 61), (0, 62), (0, 63),
    (127, 67), (131, 69), (139, 73), (0, 74), (149, 78), (157, 82), (163, 85)] 11 = true := by decide +kernel

private theorem lowBlock86 : lowPass 253 [
    (167, 87), (173, 91), (181, 95), (191, 100), (199, 104), (0, 105), (211, 110),
    (0, 111), (223, 116), (233, 121), (241, 125), (251, 130), (257, 134), (269, 140),
    (281, 146), (293, 152), (0, 153), (307, 159), (317, 164), (0, 165), (331, 171),
    (337, 174), (349, 180), (359, 186), (373, 193), (383, 198), (397, 205), (409, 211),
    (421, 217), (433, 223), (443, 228), (457, 235), (467, 241), (479, 247), (491, 253)] 86 = true := by decide +kernel

private theorem lowBlock254 : lowPass 520 [
    (503, 259), (509, 262), (523, 269), (0, 270), (541, 278), (557, 286), (571, 293),
    (587, 301), (601, 309), (619, 318), (631, 324), (647, 332), (661, 339), (677, 347),
    (691, 354), (709, 363), (727, 372), (743, 381), (761, 390), (773, 396), (787, 403),
    (797, 408), (811, 415), (829, 424), (839, 429), (859, 439), (877, 448), (887, 453),
    (907, 464), (929, 475), (947, 484), (967, 494), (983, 502), (997, 509), (1019, 520)] 254 = true := by decide +kernel

private theorem lowBlock521 : lowPass 862 [
    (1039, 530), (1061, 541), (1069, 545), (1091, 557), (1109, 566), (1129, 576), (1153, 588),
    (1171, 597), (1193, 608), (1217, 620), (1237, 630), (1259, 641), (1283, 654), (1307, 666),
    (1327, 676), (0, 677), (0, 678), (0, 679), (0, 680), (1361, 693), (1381, 703),
    (1399, 712), (1423, 724), (1447, 736), (1471, 748), (1493, 760), (1511, 769), (1531, 779),
    (1559, 793), (1583, 805), (1609, 818), (1637, 832), (1663, 845), (1669, 848), (1697, 862)] 521 = true := by decide +kernel

private theorem lowBlock863 : lowPass 1346 [
    (1723, 876), (1753, 891), (1783, 906), (1811, 920), (1831, 930), (1861, 945), (1889, 959),
    (1913, 971), (1933, 981), (1951, 990), (1979, 1005), (2011, 1021), (2039, 1035), (2069, 1050),
    (2099, 1065), (2131, 1081), (2161, 1096), (2179, 1105), (2207, 1119), (2239, 1136), (2273, 1153),
    (2297, 1165), (2311, 1172), (2341, 1187), (2371, 1202), (2399, 1216), (2423, 1228), (2447, 1240),
    (2477, 1255), (2503, 1269), (2539, 1287), (2557, 1296), (2593, 1314), (2621, 1328), (2657, 1346)] 863 = true := by decide +kernel

private theorem lowBlock1347 : lowPass 1945 [
    (2693, 1364), (2729, 1382), (2753, 1394), (2789, 1413), (2819, 1428), (2857, 1447), (2887, 1462),
    (2917, 1477), (2953, 1495), (2971, 1504), (3001, 1519), (3037, 1537), (3067, 1552), (3089, 1564),
    (3121, 1580), (3137, 1588), (3169, 1604), (3209, 1624), (3229, 1634), (3259, 1649), (3299, 1669),
    (3331, 1685), (3371, 1705), (3407, 1724), (3449, 1745), (3491, 1766), (3533, 1787), (3571, 1806),
    (3613, 1827), (3643, 1842), (3677, 1859), (3719, 1880), (3761, 1902), (3803, 1923), (3847, 1945)] 1347 = true := by decide +kernel

private theorem lowBlock1946 : lowPass 2666 [
    (3889, 1966), (3931, 1987), (3967, 2005), (4007, 2025), (4051, 2047), (4093, 2068), (4133, 2089),
    (4177, 2111), (4219, 2132), (4261, 2153), (4297, 2171), (4339, 2192), (4373, 2209), (4409, 2227),
    (4451, 2248), (4493, 2270), (4523, 2285), (4567, 2307), (4603, 2325), (4651, 2349), (4691, 2369),
    (4733, 2390), (4759, 2403), (4801, 2424), (4831, 2439), (4877, 2463), (4919, 2484), (4969, 2509),
    (5011, 2530), (5059, 2554), (5107, 2578), (5153, 2601), (5197, 2623), (5237, 2643), (5281, 2666)] 1946 = true := by decide +kernel

private theorem lowBlock2667 : lowPass 3558 [
    (5333, 2692), (5381, 2716), (5431, 2741), (5483, 2767), (5531, 2791), (5581, 2816), (5623, 2837),
    (5669, 2860), (5717, 2885), (5749, 2901), (5801, 2927), (5851, 2952), (5903, 2978), (5953, 3003),
    (6007, 3030), (6053, 3053), (6101, 3077), (6151, 3103), (6203, 3129), (6257, 3156), (6311, 3183),
    (6367, 3211), (6421, 3238), (6473, 3264), (6529, 3292), (6581, 3319), (6637, 3347), (6691, 3374),
    (6737, 3397), (6793, 3425), (6841, 3449), (6899, 3478), (6949, 3503), (7001, 3529), (7057, 3558)] 2667 = true := by decide +kernel

private theorem lowBlock3559 : lowPass 4563 [
    (7109, 3584), (7159, 3609), (7219, 3639), (7253, 3656), (7309, 3684), (7369, 3714), (7417, 3738),
    (7477, 3768), (7537, 3799), (7591, 3826), (7649, 3855), (7703, 3882), (7759, 3910), (7817, 3939),
    (7879, 3970), (7937, 3999), (7993, 4027), (8053, 4058), (8117, 4090), (8179, 4121), (8243, 4153),
    (8297, 4180), (8353, 4208), (8389, 4226), (8447, 4255), (8501, 4282), (8563, 4314), (8629, 4347),
    (8693, 4379), (8753, 4409), (8819, 4442), (8867, 4466), (8933, 4499), (8999, 4532), (9059, 4563)] 3559 = true := by decide +kernel

private theorem lowBlock4564 : lowPass 5702 [
    (9127, 4597), (9187, 4627), (9241, 4654), (9293, 4680), (9349, 4708), (9413, 4740), (9479, 4773),
    (9547, 4807), (9613, 4841), (9679, 4874), (9749, 4909), (9817, 4943), (9887, 4978), (9949, 5009),
    (10009, 5039), (10079, 5074), (10141, 5105), (10211, 5141), (10273, 5172), (10343, 5207), (10399, 5235),
    (10463, 5267), (10531, 5301), (10601, 5336), (10667, 5369), (10739, 5406), (10799, 5436), (10867, 5470),
    (10939, 5506), (11003, 5538), (11071, 5572), (11131, 5602), (11197, 5635), (11261, 5667), (11329, 5702)] 4564 = true := by decide +kernel

private theorem lowBlock5703 : lowPass 6983 [
    (11399, 5737), (11471, 5773), (11527, 5801), (11597, 5836), (11657, 5866), (11731, 5903), (11807, 5941),
    (11867, 5971), (11941, 6009), (12011, 6044), (12073, 6075), (12149, 6113), (12227, 6152), (12301, 6189),
    (12379, 6228), (12457, 6267), (12527, 6302), (12601, 6340), (12671, 6375), (12743, 6411), (12823, 6451),
    (12899, 6489), (12979, 6529), (13049, 6564), (13127, 6603), (13187, 6633), (13267, 6674), (13339, 6710),
    (13421, 6751), (13499, 6790), (13577, 6829), (13649, 6865), (13729, 6905), (13807, 6944), (13883, 6983)] 5703 = true := by decide +kernel

private theorem lowBlock6984 : lowPass 7000 [
    (13967, 7000)] 6984 = true := by decide +kernel

private theorem lowCoverage (n : ℕ) (lower : 11 ≤ n) (upper : n ≤ 7000) :
    n ∈ lowExceptions ∨ ∃ p : ℕ, p.Prime ∧ n < p ∧ p < 2*n ∧ (2*n-p)^2 < p-n := by
  by_cases bound11 : n ≤ 85
  · exact lowPass_sound lowBlock11 (by omega) bound11
  by_cases bound86 : n ≤ 253
  · exact lowPass_sound lowBlock86 (by omega) bound86
  by_cases bound254 : n ≤ 520
  · exact lowPass_sound lowBlock254 (by omega) bound254
  by_cases bound521 : n ≤ 862
  · exact lowPass_sound lowBlock521 (by omega) bound521
  by_cases bound863 : n ≤ 1346
  · exact lowPass_sound lowBlock863 (by omega) bound863
  by_cases bound1347 : n ≤ 1945
  · exact lowPass_sound lowBlock1347 (by omega) bound1347
  by_cases bound1946 : n ≤ 2666
  · exact lowPass_sound lowBlock1946 (by omega) bound1946
  by_cases bound2667 : n ≤ 3558
  · exact lowPass_sound lowBlock2667 (by omega) bound2667
  by_cases bound3559 : n ≤ 4563
  · exact lowPass_sound lowBlock3559 (by omega) bound3559
  by_cases bound4564 : n ≤ 5702
  · exact lowPass_sound lowBlock4564 (by omega) bound4564
  by_cases bound5703 : n ≤ 6983
  · exact lowPass_sound lowBlock5703 (by omega) bound5703
  exact lowPass_sound lowBlock6984 (by omega) upper

theorem lowGap (B : Finset ℕ) (h0 : 0 ∉ B) (hg : B.gcd id = 1)
    (lower : 11 ≤ B.card) (upper : B.card ≤ 7000)
    (remaining : B.card ∉ [11, 14, 18, 26, 29, 48, 61, 62, 63, 74, 105, 111, 153, 165, 270, 677, 678, 679, 680]) :
    ∃ a ∈ B, ∃ b ∈ B, B.card * a.gcd b ≤ a := by
  obtain miss | ⟨p, hp, np, pn, gap⟩ := lowCoverage B.card lower upper
  · exact (remaining miss).elim
  by_contra hbad
  apply e402c_main B p h0 hg hp np pn ((double_gap_iff_endpoint np pn).2 gap)
  intro a ha b hb
  exact lt_of_not_ge (fun h => hbad ⟨a, ha, b, hb, h⟩)

end GrahamMid

theorem OMA.solution : OMA.R_Erdos402_erdos_402_R1_H1_R1.H2 := by
  intro B h0 hg lo hi _hsq _hprime _hsmooth
  by_cases exceptional : B.card ∈ ([11,14,18,26,29,48,61,62,63,74,105,111,153,165,270,677,678,679,680] : List ℕ)
  · exact GrahamMid.exceptional B h0 hg exceptional
  have pair : ∃ x ∈ B, ∃ y ∈ B, B.card * x.gcd y ≤ x := by
    by_cases lower : B.card ≤ 7000
    · exact GrahamMid.lowGap B h0 hg lo lower exceptional
    · exact GrahamMid.medium B h0 hg (by omega) (by omega)
  obtain ⟨x, hx, y, hy, bound⟩ := pair
  exact ⟨x, hx, y, hy, by simpa only [Nat.mul_comm] using bound⟩
