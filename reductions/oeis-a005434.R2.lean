import OMAStatements.S_oeis_a005434
import Mathlib

/-!
# Removing binary-word spectra with at most two proper borders from A005434

Every positive-length autocorrelation contains period zero. Hence cardinality
at least four means at least three distinct positive proper borders. We count
all smaller spectra by constructing words realizing each eligible pair. Their
contribution to the length-twelve comparison is 3 at odd starts and 0 at even
starts. The hypotheses retain just the remaining spectra.
-/

namespace OMA.R_oeis_a005434_R2

open OMA.S_oeis_a005434 (a autocorrelation)

/-- The loss from spectra with at least three positive proper borders
at an odd starting length is at most two. -/
def H1 : Prop :=
  let tail (n : ℕ) :=
    ((Finset.univ.image (@autocorrelation n)).filter fun S => 4 ≤ S.card).card
  let delta (n : ℕ) : ℤ := (tail (n+1) : ℤ) - tail n
  ∀ k : ℕ, -2 ≤ delta (2*k+13) - delta (2*k+1)

/-- Spectra with at least three positive proper borders have strictly increasing
first differences across twelve positions at even starting lengths. -/
def H2 : Prop :=
  let tail (n : ℕ) :=
    ((Finset.univ.image (@autocorrelation n)).filter fun S => 4 ≤ S.card).card
  let delta (n : ℕ) : ℤ := (tail (n+1) : ℤ) - tail n
  ∀ k : ℕ, delta (2*k+2) < delta (2*k+14)

/-- The length-twelve comparison cancels the half-length floor term. -/
theorem half_gap (n : ℕ) :
    (((n+13)/2 : ℕ) : ℤ) - ((n+12)/2 : ℕ) = (((n+1)/2 : ℕ) : ℤ) - (n/2 : ℕ) := by omega

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
theorem main : H1 → H2 → type_of% @OMA.S_oeis_a005434.main := by

  /- Arithmetic criterion for an ordered pair of positive border lengths b < c. -/
  let eligible (n b c : ℕ) : Prop :=
    0 < b ∧ 2*b ≤ c ∧ (2*c < n ∨ (2*c = n ∧ c ≠ 2*b) ∨ n = 2*c-b)

  let _decidableEligible (n b c : ℕ) : Decidable (eligible n b c) := by unfold eligible; infer_instance

  let choices (n c : ℕ) : Finset ℕ := (Finset.range (c+1)).filter (fun b => eligible n b c)

  let pairCount (n : ℕ) := ∑ c ∈ Finset.range (n+1), (choices n c).card

  /- For a fixed longer border c the smaller border b is either free in an interval,
     free with the square endpoint excluded, or uniquely forced by an overlap. -/
  have choices_card (n c : ℕ) :
      (choices n c).card =
      (if 2*c < n then c/2 else 0) +
      (if 2*c=n then (c-1)/2 else 0) +
      (if n/2 < c ∧ c ≤ 2*n/3 then 1 else 0) := by
    by_cases hlt : 2*c < n
    · have H : choices n c = Finset.Icc 1 (c/2) := by
        apply Finset.ext; intro b
        unfold choices
        rw [Finset.mem_filter,Finset.mem_range]
        simp only [eligible,Finset.mem_Icc]
        omega
      rw [H,Nat.card_Icc]
      split_ifs <;> omega
    by_cases heq : 2*c=n
    · have H : choices n c = Finset.Icc 1 ((c-1)/2) := by
        apply Finset.ext; intro b
        unfold choices
        rw [Finset.mem_filter,Finset.mem_range]
        simp only [eligible,Finset.mem_Icc]
        omega
      rw [H,Nat.card_Icc]
      split_ifs <;> omega
    by_cases hc : n/2 < c ∧ c ≤ 2*n/3
    · have H : choices n c = {2*c-n} := by
        apply Finset.ext; intro b
        unfold choices
        rw [Finset.mem_filter,Finset.mem_range]
        simp only [eligible,Finset.mem_singleton]
        omega
      rw [H,Finset.card_singleton]
      simp [hlt,heq,hc]
    · have H : choices n c = ∅ := by
        apply Finset.ext; intro b
        unfold choices
        rw [Finset.mem_filter,Finset.mem_range]
        simp only [eligible,Finset.notMem_empty,iff_false]
        omega
      simp [H,hlt,heq,hc]

  have tail_sum (n : ℕ) :
      (∑ c ∈ Finset.range (n+1), (if n/2 < c ∧ c ≤ 2*n/3 then 1 else 0 : ℕ)) =
        2*n/3 - n/2 := by
    rw [←Finset.sum_filter]
    have H : (Finset.range (n+1)).filter (fun c => n/2 < c ∧ c ≤ 2*n/3) =
        Finset.Ioc (n/2) (2*n/3) := by ext c; simp; omega
    rw [H]
    simp

  have head_sum (n t : ℕ) (h : n=2*t+1 ∨ n=2*t+2) :
      (∑ c ∈ Finset.range (n+1), (if 2*c < n then c/2 else 0)) =
      ∑ c ∈ Finset.range (t+1), c/2 := by
    rw [←Finset.sum_filter]
    have H : (Finset.range (n+1)).filter (fun c => 2*c < n) = Finset.range (t+1) := by
      ext c; simp; omega
    rw [H]

  have even_sum (k : ℕ) :
      (∑ c ∈ Finset.range (2*k+2+1), (if 2*c=2*k+2 then (c-1)/2 else 0)) = k/2 := by
    rw [←Finset.sum_filter]
    have H : (Finset.range (2*k+2+1)).filter (fun c => 2*c=2*k+2) = {k+1} := by
      ext c; simp; omega
    simp [H]

  have odd_delta (k : ℕ) :
      (pairCount (2*k+2) : ℤ)-pairCount (2*k+1) =
      (k/2 : ℕ) + (((4*k+4)/3 : ℕ) : ℤ) - ((4*k+2)/3 : ℕ) - 1 := by
    have hz : (∑ c ∈ Finset.range (2*k+1+1), (if 2*c=2*k+1 then (c-1)/2 else 0)) = 0 := by
      apply Finset.sum_eq_zero
      intro c _
      simp [show 2*c ≠ 2*k+1 by omega]
    simp only [pairCount,choices_card,Finset.sum_add_distrib,tail_sum,
      head_sum (2*k+2) k (Or.inr rfl),head_sum (2*k+1) k (Or.inl rfl),even_sum,hz]
    rw [show 2*(2*k+2)=4*k+4 by omega,show 2*(2*k+1)=4*k+2 by omega,
        show (2*k+2)/2=k+1 by omega,show (2*k+1)/2=k by omega]
    have h1 : k+1 ≤ (4*k+4)/3 := by omega
    have h2 : k ≤ (4*k+2)/3 := by omega
    omega

  have odd_twelve_gap (k : ℕ) :
      ((pairCount (2*k+14) : ℤ)-pairCount (2*k+13)) -
      ((pairCount (2*k+2) : ℤ)-pairCount (2*k+1)) = 3 := by
    rw [show 2*k+14=2*(k+6)+2 by omega,show 2*k+13=2*(k+6)+1 by omega,odd_delta,odd_delta]
    rw [show 4*(k+6)+4=(4*k+4)+3*8 by omega,show 4*(k+6)+2=(4*k+2)+3*8 by omega,
      show (k+6)/2=k/2+3 by omega]
    simp only [Nat.add_mul_div_left _ _ (by decide : 0 < 3)]
    omega

  have even_delta (k : ℕ) :
      (pairCount (2*k+3) : ℤ)-pairCount (2*k+2) =
      ((k+1)/2 : ℕ) - ((k/2 : ℕ) : ℤ) + ((4*k+6)/3 : ℕ) - ((4*k+4)/3 : ℕ) := by
    have hz : (∑ c ∈ Finset.range (2*k+3+1), (if 2*c=2*k+3 then (c-1)/2 else 0)) = 0 := by
      apply Finset.sum_eq_zero
      intro c _
      simp [show 2*c ≠ 2*k+3 by omega]
    simp only [pairCount,choices_card,Finset.sum_add_distrib,tail_sum,
      head_sum (2*k+3) (k+1) (Or.inl (by omega)),head_sum (2*k+2) k (Or.inr rfl),even_sum,hz]
    rw [Finset.sum_range_succ (n:=k+1),show 2*(2*k+3)=4*k+6 by omega,show 2*(2*k+2)=4*k+4 by omega,
        show (2*k+3)/2=k+1 by omega,show (2*k+2)/2=k+1 by omega]
    have h1 : k+1 ≤ (4*k+6)/3 := by omega
    have h2 : k+1 ≤ (4*k+4)/3 := by omega
    omega

  have even_twelve_gap (k : ℕ) :
      ((pairCount (2*k+15) : ℤ)-pairCount (2*k+14)) -
      ((pairCount (2*k+3) : ℤ)-pairCount (2*k+2)) = 0 := by
    rw [show 2*k+15=2*(k+6)+3 by omega,show 2*k+14=2*(k+6)+2 by omega,even_delta,even_delta]
    rw [show 4*(k+6)+6=(4*k+6)+3*8 by omega,show 4*(k+6)+4=(4*k+4)+3*8 by omega,
      show (k+6)/2=k/2+3 by omega,show (k+6+1)/2=(k+1)/2+3 by omega]
    simp only [Nat.add_mul_div_left _ _ (by decide : 0 < 3)]
    omega

  /- Prefix of length s equals the suffix of length s, excluding the empty and full borders. -/
  let border (f : ℕ → Bool) (n s : ℕ) : Prop :=
    0 < s ∧ s < n ∧ ∀ j, j < s → f j = f (j+(n-s))

  have border_inside {f : ℕ → Bool} {n b c : ℕ}
      (hc : border f n c) (hb : 0 < b) (hbc : b < c) :
      border f n b ↔ border f c b := by
    obtain ⟨_,hn,h⟩ := hc
    have he (j : ℕ) (hj : j < b) : f (j+(c-b)) = f (j+(n-b)) := by
      have t := h (j+(c-b)) (by omega)
      rwa [show j+(c-b)+(n-c)=j+(n-b) by omega] at t
    exact ⟨fun h' => ⟨hb,hbc,fun j hj => (h'.2.2 j hj).trans (he j hj).symm⟩,
      fun h' => ⟨hb,by omega,fun j hj => (h'.2.2 j hj).trans (he j hj)⟩⟩

  have border_overlap {f : ℕ → Bool} {n c : ℕ} (hc : border f n c)
      (hov : n < 2*c) : border f n (2*c-n) := by
    obtain ⟨_,hlt,h⟩ := hc
    refine ⟨by omega,by omega, fun j hj => ?_⟩
    have ha := h j (by omega)
    have hb := h (j+(n-c)) (by omega)
    exact ha.trans (by simpa only [show j+(n-c)+(n-c)=j+(n-(2*c-n)) by omega] using hb)

  have eligible_of_borders {n b c : ℕ} {f : ℕ → Bool} (hbc : b < c)
      (hs : ∀ s, border f n s ↔ s=b ∨ s=c) : eligible n b c := by
    have hb := (hs b).mpr (Or.inl rfl)
    have hc := (hs c).mpr (Or.inr rfl)
    have bpos := hb.1
    have csmall := hc.2.1
    have inner := (border_inside hc bpos hbc).mp hb
    have hspace : 2*b ≤ c := by
      by_contra! h
      have inducedBorder := border_overlap inner h
      have actual := (border_inside hc inducedBorder.1 inducedBorder.2.1).mpr inducedBorder
      have alt := (hs _).mp actual
      omega
    refine ⟨bpos,hspace,?_⟩
    rcases lt_trichotomy (2*c) n with h | h | h
    · exact Or.inl h
    · refine Or.inr (Or.inl ⟨h,?_⟩)
      intro he
      have hlong : border f n (3*b) := by
        refine ⟨by omega,by omega,fun j hj => ?_⟩
        by_cases small : j < b
        · have r := inner.2.2 j small
          rwa [show c-b=n-3*b by omega] at r
        by_cases middle : j < 2*b
        · have r := inner.2.2 (j-b) (by omega)
          have t := hc.2.2 (j-b) (by omega)
          rw [show j-b+(c-b)=j by omega] at r
          rw [show j-b+(n-c)=j+(n-3*b) by omega] at t
          exact r.symm.trans t
        · have u := hc.2.2 (j-2*b) (by omega)
          have v := inner.2.2 (j-2*b) (by omega)
          have w := hc.2.2 (j-b) (by omega)
          rw [show j-2*b+(n-c)=j by omega] at u
          rw [show j-2*b+(c-b)=j-b by omega] at v
          rw [show j-b+(n-c)=j+(n-3*b) by omega] at w
          exact u.symm.trans (v.trans w)
      have alt := (hs _).mp hlong
      omega
    · have inducedBorder := border_overlap hc h
      have alt := (hs _).mp inducedBorder
      omega

  /- Let c=d+b and p=n-c. Two prefix copies with ones in positions 0 and d
     give exactly the requested borders, unless p=2d creates another match. -/
  have witnesses_spaced {p d b : ℕ} (hb : 0 < b) (hd : b ≤ d)
      (hsep : d+b ≤ p) (hdiff : p ≠ 2*d) :
      ∃ f : ℕ → Bool, ∀ s, border f (p+d+b) s ↔ s=b ∨ s=d+b := by
    let f (j : ℕ) := decide (j=0 ∨ j=d ∨ j=p ∨ j=p+d)
    refine ⟨f,fun s => ⟨?_,?_⟩⟩
    · rintro ⟨hpos,hsmall,h⟩
      have h0 := h 0 hpos
      simp [f] at h0
      by_contra! bad
      have ht : p+d+b-s=d := by omega
      have hh := h d (by omega)
      simp [f,ht] at hh
      omega
    · rintro (rfl|rfl)
      · refine ⟨hb,by omega,fun j hj => ?_⟩
        simp only [f, decide_eq_decide]; omega
      · refine ⟨by omega,by omega,fun j hj => ?_⟩
        simp only [f, decide_eq_decide]; omega

  /- When p=2d, filling the gap through p with ones breaks the extra match. -/
  have witnesses_gap {d b : ℕ} (hb : 0 < b) (hd : b < d) :
      ∃ f : ℕ → Bool, ∀ s, border f (3*d+b) s ↔ s=b ∨ s=d+b := by
    let f (j : ℕ) := decide (j=0 ∨ j=d ∨ (d+b ≤ j ∧ j ≤ 2*d) ∨ j=3*d)
    refine ⟨f,fun s => ⟨?_,?_⟩⟩
    · rintro ⟨hpos,hsmall,h⟩
      have h0 := h 0 hpos
      simp [f] at h0
      by_contra! bad
      by_cases atd : 3*d+b-s=d
      · have hh := h b (by omega)
        simp only [f, decide_eq_decide, atd] at hh
        omega
      · have gap : d+b ≤ 3*d+b-s ∧ 3*d+b-s < 2*d := by omega
        have hh := h 1 (by omega)
        simp only [f, decide_eq_decide] at hh
        omega
    · rintro (rfl|rfl)
      · refine ⟨hb,by omega,fun j hj => ?_⟩
        simp only [f, decide_eq_decide]; omega
      · refine ⟨by omega,by omega,fun j hj => ?_⟩
        simp only [f, decide_eq_decide]; omega

  /- The overlapping copies at n=2c-b have ones at precisely 0, d and 2d. -/
  have witnesses_overlap {d b : ℕ} (hb : 0 < b) (hd : b ≤ d) :
      ∃ f : ℕ → Bool, ∀ s, border f (2*d+b) s ↔ s=b ∨ s=d+b := by
    let f (j : ℕ) := decide (j=0 ∨ j=d ∨ j=2*d)
    refine ⟨f,fun s => ⟨?_,?_⟩⟩
    · rintro ⟨hpos,hsmall,h⟩
      have h0 := h 0 hpos
      simp [f] at h0
      omega
    · rintro (rfl|rfl)
      · refine ⟨hb,by omega,fun j hj => ?_⟩
        simp only [f, decide_eq_decide]; omega
      · refine ⟨by omega,by omega,fun j hj => ?_⟩
        simp only [f, decide_eq_decide]; omega

  have realizes_iff {n b c : ℕ} (hbc : b < c) :
      (∃ f : ℕ → Bool, ∀ s, border f n s ↔ s=b ∨ s=c) ↔ eligible n b c := by
    constructor
    · rintro ⟨f,hf⟩
      exact eligible_of_borders hbc hf
    · rintro ⟨hb,hd,hcase⟩
      let d := c-b
      have dc : d+b=c := by dsimp [d]; omega
      have db : b ≤ d := by omega
      rcases hcase with hl | ⟨he,ne⟩ | he
      · let p := n-c
        have pc : p+d+b=n := by dsimp [p]; omega
        by_cases hit : p=2*d
        · have w := witnesses_gap hb (by omega : b < d)
          simpa only [show 3*d+b=n by omega,dc] using w
        · have w := witnesses_spaced hb db (by omega : d+b ≤ p) hit
          simpa only [pc,dc] using w
      · have w := witnesses_spaced hb db (p:=c) (by omega) (by omega)
        simpa only [show c+d+b=n by omega,dc] using w
      · have w := witnesses_overlap hb db
        simpa only [show 2*d+b=n by omega,dc] using w

  let allSpectra (n : ℕ) := Finset.univ.image (@autocorrelation n)

  let twoBorderCount (n : ℕ) := ((allSpectra n).filter (fun S => S.card = 3)).card

  let sig (n : ℕ) (f : ℕ → Bool) := autocorrelation (fun i : Fin n => f i)

  have mem_sig {n q : ℕ} {f : ℕ → Bool} :
      q ∈ sig n f ↔ q < n ∧ ∀ j, j+q < n → f j = f (j+q) := by
    simp only [sig, autocorrelation, Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro ⟨h,hs⟩
      exact ⟨h,fun j hj => hs ⟨j,by omega⟩ hj⟩
    · rintro ⟨h,hs⟩
      exact ⟨h,fun j hj => hs j hj⟩

  have mem_all {n : ℕ} {S : Finset ℕ} :
      S ∈ allSpectra n ↔ ∃ f : ℕ → Bool, sig n f = S := by
    constructor
    · rintro h
      obtain ⟨w,_,rfl⟩ := Finset.mem_image.mp h
      use fun j => if h : j < n then w ⟨j,h⟩ else false
      simp [sig]
    · rintro ⟨f,rfl⟩
      exact Finset.mem_image.mpr ⟨_,Finset.mem_univ _,rfl⟩

  have period_iff {n q : ℕ} {f : ℕ → Bool} (hq : 0 < q) (hn : q < n) :
      q ∈ sig n f ↔ border f n (n-q) := by
    rw [mem_sig]
    constructor
    · rintro ⟨_,h⟩
      refine ⟨by omega,by omega,fun j hj => ?_⟩
      rw [show n-(n-q)=q by omega]
      exact h j (by omega)
    · rintro ⟨_,_,h⟩
      refine ⟨hn, fun j hj => ?_⟩
      have e := h j (by omega)
      rwa [show n-(n-q)=q by omega] at e

  let triple (n b c : ℕ) : Finset ℕ := {0,n-c,n-b}

  have sig_iff {n b c : ℕ} {f : ℕ → Bool} (hb : 0 < b) (hbc : b < c) (hc : c < n) :
      sig n f = triple n b c ↔ ∀ s, border f n s ↔ s=b ∨ s=c := by
    constructor
    · intro he s
      by_cases hs : 0 < s ∧ s < n
      · have h := period_iff (f:=f) (by omega : 0 < n-s) (by omega : n-s < n)
        rw [he,show n-(n-s)=s by omega] at h
        simp only [triple,Finset.mem_insert,Finset.mem_singleton] at h
        rw [←h]
        omega
      · simp only [border]
        omega
    · intro he
      ext q
      simp only [triple,Finset.mem_insert,Finset.mem_singleton]
      by_cases hz : q=0
      · subst q
        simp only [mem_sig]
        simp [show 0 < n by omega]
      by_cases hl : q < n
      · rw [period_iff (by omega) hl,he]
        omega
      · rw [mem_sig]
        omega

  let pairs (n : ℕ) : Finset (Σ _ : ℕ, ℕ) :=
    (Finset.range (n+1)).sigma (choices n)

  have mem_pairs {n b c : ℕ} : ⟨c,b⟩ ∈ pairs n ↔ eligible n b c := by
    dsimp only [pairs]
    rw [Finset.mem_sigma]
    change c ∈ Finset.range (n+1) ∧ b ∈ choices n c ↔ _
    unfold choices
    rw [Finset.mem_filter,Finset.mem_range,Finset.mem_range]
    unfold eligible
    omega

  have triple_card {n b c : ℕ} (_hb : 0 < b) (hbc : b < c) (hc : c < n) :
      (triple n b c).card = 3 := by
    simp [triple, show 0 ≠ n-c by omega,show 0 ≠ n-b by omega,show n-c ≠ n-b by omega]

  /- Encode b < c as the sorted positive shifts n-c < n-b. Every cardinality-three
     autocorrelation occurs once in this image. -/
  have pair_image {n : ℕ} (hn : 0 < n) :
      (allSpectra n).filter (fun S => S.card = 3) =
        (pairs n).image (fun x => triple n x.2 x.1) := by
    ext S
    rw [Finset.mem_filter]
    conv_rhs => rw [Finset.mem_image]
    constructor
    · rintro ⟨hS,h3⟩
      obtain ⟨f,hf⟩ := mem_all.mp hS
      have hz : 0 ∈ S := by rw [←hf,mem_sig]; simp [hn]
      have h2 : (S.erase 0).card = 2 := by simp [Finset.card_erase_of_mem hz,h3]
      obtain ⟨x,y,hxy,hpair⟩ := Finset.card_eq_two.mp h2
      have htr : S = {0,x,y} := by rw [←hpair,Finset.insert_erase hz]
      have nx : x ∈ S.erase 0 := by simp [hpair]
      have ny : y ∈ S.erase 0 := by simp [hpair]
      have xzero := (Finset.mem_erase.mp nx).1
      have yzero := (Finset.mem_erase.mp ny).1
      have xl := (mem_sig.mp (hf ▸ (Finset.mem_erase.mp nx).2 : x ∈ sig n f)).1
      have yl := (mem_sig.mp (hf ▸ (Finset.mem_erase.mp ny).2 : y ∈ sig n f)).1
      have sorted {i j : ℕ} (hij : i < j) (hi : 0 < i) (hj : j < n) (hS' : S={0,i,j}) :
          ∃ x ∈ pairs n, triple n x.2 x.1 = S := by
        have he : triple n (n-j) (n-i)=S := by
          simp only [triple, show n-(n-i)=i by omega,show n-(n-j)=j by omega,hS']
        have h := (sig_iff (f:=f) (by omega : 0 < n-j) (by omega : n-j < n-i) (by omega : n-i < n)).mp
          (hf.trans he.symm)
        exact ⟨⟨n-i,n-j⟩,mem_pairs.mpr ((realizes_iff (by omega)).mp ⟨f,h⟩),he⟩
      rcases lt_or_gt_of_ne hxy with h | h
      · exact sorted h (by omega) yl htr
      · exact sorted h (by omega) xl (by rw [htr,Finset.pair_comm x y])
    · rintro ⟨⟨c,b⟩,hpair,rfl⟩
      have he := mem_pairs.mp hpair
      obtain ⟨hb,hd,hcases⟩ := he
      have hbc : b < c := by omega
      have hc : c < n := by omega
      obtain ⟨f,hf⟩ := (realizes_iff hbc).mpr ⟨hb,hd,hcases⟩
      exact ⟨mem_all.mpr ⟨f,(sig_iff hb hbc hc).mpr hf⟩,triple_card hb hbc hc⟩

  have twoBorderCount_eq {n : ℕ} (hn : 0 < n) : twoBorderCount n = pairCount n := by
    dsimp only [twoBorderCount]
    rw [pair_image hn]
    have hinj : Set.InjOn (fun x : (Σ _ : ℕ, ℕ) => triple n x.2 x.1) (pairs n) := by
      rintro ⟨c,b⟩ h ⟨e,d⟩ h' hEq
      obtain ⟨hb,hd,hcases⟩ := mem_pairs.mp h
      obtain ⟨hd',he',hcases'⟩ := mem_pairs.mp h'
      change triple n b c = triple n d e at hEq
      have point {q : ℕ} : q=0 ∨ q=n-c ∨ q=n-b ↔ q=0 ∨ q=n-e ∨ q=n-d := by
        simpa only [triple,Finset.mem_insert,Finset.mem_singleton] using Finset.ext_iff.mp hEq q
      have a := (point (q:=n-c)).mp (Or.inr (Or.inl rfl))
      have a' := (point (q:=n-b)).mp (Or.inr (Or.inr rfl))
      have he : c=e := by omega
      have he' : b=d := by omega
      subst e; subst d; rfl
    rw [Finset.card_image_iff.mpr hinj]
    simp only [pairs,Finset.card_sigma,pairCount]

  /- A word with at most one positive proper border has either no such border
     or one of lengths 1 through floor(n/2); all these possibilities occur. -/
  let fewCode (n b : ℕ) : Finset ℕ := if b=0 then {0} else {0,n-b}

  have fewCode_mem {n b : ℕ} (hn : 0 < n) (hb : 2*b ≤ n) :
      fewCode n b ∈ allSpectra n := by
    apply mem_all.mpr
    let f (j : ℕ) := decide (j=0 ∨ (0 < b ∧ j=n-b))
    refine ⟨f, Finset.ext fun q => ?_⟩
    rw [mem_sig]
    by_cases hz : q=0
    · subst q
      by_cases h : b=0 <;> simp [fewCode,h,hn]
    by_cases h : b=0
    · simp only [fewCode,if_pos h,Finset.mem_singleton]
      constructor
      · rintro ⟨hq,hh⟩
        have he := hh 0 (by omega)
        simp only [f,decide_eq_decide] at he
        have := he.mp (Or.inl trivial)
        omega
      · omega
    · simp only [fewCode,if_neg h,Finset.mem_insert,Finset.mem_singleton]
      constructor
      · rintro ⟨hq,hh⟩
        have he := hh 0 (by omega)
        simp only [f,decide_eq_decide] at he
        have := he.mp (Or.inl trivial)
        omega
      · rintro (he|rfl)
        · omega
        refine ⟨by omega,fun j hj => ?_⟩
        simp only [f,decide_eq_decide]
        omega

  have few_image {n : ℕ} (hn : 0 < n) :
      (allSpectra n).filter (fun S => S.card ≤ 2) =
        (Finset.range (n/2+1)).image (fewCode n) := by
    ext S
    rw [Finset.mem_filter]
    conv_rhs => rw [Finset.mem_image]
    constructor
    · rintro ⟨hS,hl⟩
      obtain ⟨f,hf⟩ := mem_all.mp hS
      have hz : 0 ∈ S := by rw [←hf,mem_sig]; simp [hn]
      have hs := Finset.card_erase_of_mem hz
      by_cases hempty : (S.erase 0).card=0
      · have e := Finset.card_eq_zero.mp hempty
        refine ⟨0,by simp,?_⟩
        rw [← Finset.insert_erase hz,e]
        simp [fewCode]
      have hone : (S.erase 0).card=1 := by omega
      obtain ⟨q,hq⟩ := Finset.card_eq_one.mp hone
      have hmem : q ∈ S.erase 0 := by simp [hq]
      have hpos := (Finset.mem_erase.mp hmem).1
      have per := mem_sig.mp (hf ▸ (Finset.mem_erase.mp hmem).2 : q ∈ sig n f)
      have hdouble : n ≤ 2*q := by
        by_contra! ho
        have hd : 2*q ∈ sig n f := by
          refine mem_sig.mpr ⟨ho,fun j hj => ?_⟩
          have ht := per.2 (j+q) (by omega)
          rw [show j+q+q=j+2*q by omega] at ht
          exact (per.2 j (by omega)).trans ht
        have hdx : 2*q ∈ S.erase 0 := Finset.mem_erase.mpr ⟨by omega,hf ▸ hd⟩
        rw [hq,Finset.mem_singleton] at hdx
        omega
      refine ⟨n-q,Finset.mem_range.mpr (by omega),?_⟩
      rw [← Finset.insert_erase hz,hq]
      simp [fewCode,show n-q ≠ 0 by omega,show n-(n-q)=q by omega]
    · rintro ⟨b,hb,rfl⟩
      have hbound := Finset.mem_range.mp hb
      refine ⟨fewCode_mem hn (by omega),?_⟩
      by_cases h : b=0
      · simp [fewCode,h]
      · simp [fewCode,h,show 0 ≠ n-b by omega]

  have few_count {n : ℕ} (hn : 0 < n) :
      ((allSpectra n).filter (fun S => S.card ≤ 2)).card = n/2+1 := by
    rw [few_image hn]
    have hinj : Set.InjOn (fewCode n) (Finset.range (n/2+1)) := by
      intro i hi j hj he
      have hbi := Finset.mem_range.mp hi
      have hbj := Finset.mem_range.mp hj
      have mem_key {b : ℕ} (h : b ≠ 0) : n-b ∈ fewCode n b := by simp [fewCode,h]
      by_cases hzi : i=0
      · by_cases hzj : j=0
        · omega
        · have pt := (Finset.ext_iff.mp he (n-j)).mpr (mem_key hzj)
          simp only [fewCode,if_pos hzi,Finset.mem_singleton] at pt
          omega
      · have pt := (Finset.ext_iff.mp he (n-i)).mp (mem_key hzi)
        by_cases hzj : j=0
        · simp only [fewCode,if_pos hzj,Finset.mem_singleton] at pt
          omega
        · simp only [fewCode,if_neg hzj,Finset.mem_insert,Finset.mem_singleton] at pt
          omega
    rw [Finset.card_image_iff.mpr hinj,Finset.card_range]

  let tail (n : ℕ) := ((allSpectra n).filter (fun S => 4 ≤ S.card)).card
  have splitCount {n : ℕ} (hn : 0 < n) : a n = n/2+1 + pairCount n + tail n := by
    let spec := allSpectra n
    let large := spec.filter (fun S => ¬ S.card ≤ 2)
    have cut := spec.card_filter_add_card_filter_not (fun S => S.card ≤ 2)
    have cut' := large.card_filter_add_card_filter_not (fun S => S.card=3)
    have A : large.filter (fun S => S.card=3) = spec.filter (fun S => S.card=3) := by
      ext S
      simp only [large,Finset.mem_filter]
      constructor
      · rintro ⟨⟨hs,hl⟩,hr⟩
        exact ⟨hs,by omega⟩
      · rintro ⟨hs,hr⟩
        exact ⟨⟨hs,by omega⟩,by omega⟩
    have B : large.filter (fun S => ¬ S.card=3) = spec.filter (fun S => 4 ≤ S.card) := by
      ext S
      simp only [large,Finset.mem_filter]
      constructor
      · rintro ⟨⟨hs,hl⟩,hr⟩
        exact ⟨hs,by omega⟩
      · rintro ⟨hs,hr⟩
        exact ⟨⟨hs,by omega⟩,by omega⟩
    rw [A,B] at cut'
    change ((allSpectra n).filter fun S => S.card ≤ 2).card + large.card = a n at cut
    change twoBorderCount n + tail n = large.card at cut'
    rw [few_count hn] at cut
    rw [twoBorderCount_eq hn] at cut'
    omega
  intro h1 h2 n hn
  have odd (k : ℕ) : -2 ≤ ((tail (2*k+14) : ℤ)-tail (2*k+13)) -
      ((tail (2*k+2) : ℤ)-tail (2*k+1)) := h1 k
  have even (k : ℕ) : (tail (2*k+3) : ℤ)-tail (2*k+2) <
      (tail (2*k+15) : ℤ)-tail (2*k+14) := h2 k
  rw [splitCount (by omega : 0 < n+1),splitCount (by omega : 0 < n),splitCount (by omega : 0 < n+13),
    splitCount (by omega : 0 < n+12)]
  simp only [Nat.cast_add,Nat.cast_one]
  have floorGap := half_gap n
  by_cases hpar : n%2=1
  · let k := n/2
    have h : n=2*k+1 := by dsimp [k]; omega
    have hodd := odd k
    have hpair := odd_twelve_gap k
    rw [h,show 2*k+1+1=2*k+2 by omega,show 2*k+1+12=2*k+13 by omega,show 2*k+1+13=2*k+14 by omega] at floorGap ⊢
    omega
  · let k := (n-2)/2
    have h : n=2*k+2 := by dsimp [k]; omega
    have heven := even k
    have hpair := even_twelve_gap k
    rw [h,show 2*k+2+1=2*k+3 by omega,show 2*k+2+12=2*k+14 by omega,show 2*k+2+13=2*k+15 by omega] at floorGap ⊢
    omega

end OMA.R_oeis_a005434_R2
