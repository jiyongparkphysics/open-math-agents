import OMAReductions.R_oeis_a350034_R1_H2_R1_H2_R1

/-!
On the 912 lifts of the 38 residues congruent to 23 modulo 48 remaining in
PR 243744, 510 have uniform strict descent. Of these 510, the exact affine
steps alone certify 471. A common divisor of the slope, intercept, and 6
certifies an extra terminal division even if the exact gcd varies.
The two lists below contain exactly the remaining lifts, classified at the
first affine expression whose slope is not divisible by 6. In H1 the slope
is odd, so parity varies with the parameter. In H2 the slope is even and
its residue modulo 3 varies.
-/
namespace OMA.R_oeis_a350034_R1_H2_R1_H2_R1_H1_R1

open OMA.S_oeis_a350034 Function

private def twoResidues : List ℕ := [119, 599, 1031, 1607, 2423, 2711, 2759, 3575, 5015, 5783,
    5879, 6215, 6743, 7031, 8183, 8519, 9335, 10247, 10775, 11927,
    12695, 12791, 13079, 15383, 16247, 16535, 16583, 17159, 17399, 19463,
    20567, 21767, 23159, 23447, 24311, 25463, 26615, 27479, 27767, 28487,
    28679, 28919, 29975, 30359, 30983, 31223, 32375, 33431, 33815, 34679,
    35543, 35831, 36167, 36983, 37271, 37895, 40055, 40199, 40343, 40439,
    40727, 41015, 42071, 42311, 42743, 43079, 43895, 44183, 44759, 45047,
    45911, 47111, 47351, 48215, 49367, 49415, 49655, 49991, 50423, 50807,
    52679, 52823, 53879, 54167, 54263, 54839, 55127, 56327, 56855, 56903,
    57335, 57719, 58055, 58631, 58871, 59591, 61175, 62327, 63191, 63479,
    63815, 64055, 64631, 65543, 67703, 67991, 68087, 69239, 69959, 71831,
    71879, 72455, 72695, 73175, 74759, 74903, 76151, 77063, 77303, 78743,
    78935, 79607, 80087, 81095, 81911, 82199, 82247, 82487, 82775, 83063,
    83543, 83783, 83975, 84215, 84551, 85655, 86519, 87959, 88727, 89159,
    89687, 89975, 90887, 91127, 91463, 92279, 92567, 93191, 93719, 94871,
    95639, 95735, 96023, 96311, 96599, 98039, 98327, 99191, 99479, 99527,
    100343, 102407, 103511, 104663, 104711, 105287, 106103, 106391, 108407, 109175,
    109559, 110423, 110711, 111623, 112919, 113015, 113303, 113351, 113927, 114167,
    115319, 116375, 116471, 116759, 117623, 118487, 118775, 119111, 119927, 120839,
    122999, 123143, 123287, 123383, 123671, 125015, 125255, 126023, 126839, 127127,
    127703, 127751, 127991, 128855, 130055, 131159, 131447, 132359, 132599, 133367,
    133751, 134903, 135623, 135767, 137207, 137783, 138071, 139079, 139271, 139511,
    139799, 139847, 140279, 140951, 141575, 141815, 142535, 145271, 146135, 146183,
    146423, 146759, 146999, 147575, 147863, 148487, 150647, 150935, 151031, 151607,
    151895, 152183, 152903, 153335, 154775, 154823, 155639, 156119, 157703, 157847,
    157943, 159959, 160007, 160247, 161399, 161687, 161879, 163031, 164039, 164471,
    164759, 164855, 165143, 165191, 165431, 165719]

def H1 : Prop := ∀ n : ℕ, 100 < n → n % 165888 ∈ twoResidues →
  ∃ k : ℕ, (a^[k]) n < n

private def threeResidues : List ℕ := [407, 1559, 6167, 6359, 7319, 7511, 8471, 10967, 11351, 13271,
    13943, 14423, 15431, 15863, 18119, 19607, 19991, 20039, 21143, 21335,
    22295, 25751, 26903, 27095, 28055, 28247, 29207, 34007, 34391, 35159,
    36119, 37463, 38615, 41591, 41879, 43031, 46199, 47255, 47639, 47687,
    47831, 48791, 48983, 49943, 52247, 53399, 54551, 54743, 55895, 58007,
    61463, 62039, 62615, 62807, 63767, 66647, 68567, 69527, 69719, 70679,
    70727, 71159, 73415, 73847, 75287, 75479, 76631, 77591, 78455, 83351,
    84503, 89111, 89303, 90263, 90455, 91415, 93911, 94295, 96215, 96887,
    97367, 98375, 98807, 101063, 102551, 102935, 102983, 104087, 104279, 105239,
    108695, 109847, 110039, 110999, 111191, 112151, 116951, 117335, 118103, 119063,
    120407, 121559, 124535, 124823, 125975, 129143, 130199, 130583, 130631, 130775,
    131735, 131927, 132887, 135191, 136343, 137495, 137687, 138839, 144407, 144983,
    145559, 145751, 146711, 149591, 151511, 152471, 152663, 153623, 153671, 154103,
    156359, 156791, 158231, 158423, 159575, 160535]

def H2 : Prop := ∀ n : ℕ, 100 < n → n % 165888 ∈ threeResidues →
  ∃ k : ℕ, (a^[k]) n < n

private theorem commonDivisorDescent {c b M r d : ℕ} (u : ℕ)
    (hd : 1 < d) (hdc : d ∣ c) (hdb : d ∣ b) (hd6 : d ∣ 6)
    (hc : c ≤ M * d) (hb : b < r * d) : a (c*u+b) < M*u+r := by
  have hdg : d ∣ (c*u+b).gcd 6 := Nat.dvd_gcd
    (Nat.dvd_add (Nat.dvd_mul_right_of_dvd hdc u) hdb) hd6
  have hg : 0 < (c*u+b).gcd 6 := Nat.gcd_pos_of_pos_right _ (by decide)
  have hle : d ≤ (c*u+b).gcd 6 := Nat.le_of_dvd hg hdg
  rw [a, if_pos (lt_of_lt_of_le hd hle)]
  apply (Nat.div_lt_iff_lt_mul hg).2
  calc
    c*u+b < M*d*u+r*d := Nat.add_lt_add_of_le_of_lt (Nat.mul_le_mul_right u hc) hb
    _ = (M*u+r)*d := by ring
    _ ≤ (M*u+r)*((c*u+b).gcd 6) := Nat.mul_le_mul_left _ hle

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 10000 in
theorem main : H1 → H2 → OMA.R_oeis_a350034_R1_H2_R1_H2_R1.H1 := by
  intro hTwo hThree n hn hseed
  let seeds : List ℕ := [119, 407, 599, 839, 983, 1031, 1175, 1271, 1559, 1607,
    1847, 2039, 2327, 2423, 2711, 2759, 2903, 3287, 3335, 3575,
    3863, 4055, 4151, 4295, 4439, 4631, 4727, 5015, 5063, 5495,
    5639, 5783, 5879, 6167, 6215, 6359, 6455, 6743]
  change n % 6912 ∈ seeds at hseed
  -- Source: https://github.com/lefttosolve2/open-math-agents/pull/243744 (via LTS Wiki), @TheBeems
  let evalAffine (p : ℕ × ℕ) (u : ℕ) : ℕ := p.1 * u + p.2
  let advance (p : ℕ × ℕ) : Option (ℕ × ℕ) :=
    if p.1 % 6 = 0 then
      let d := p.2.gcd 6
      if 1 < d then some (p.1 / d, p.2 / d) else some (5 * p.1, 5 * p.2 + 1)
    else none
  have advance_sound {p q : ℕ × ℕ} (h : advance p = some q) (u : ℕ) :
      a (evalAffine p u) = evalAffine q u := by
    rcases p with ⟨c, b⟩
    have hc : c % 6 = 0 := by
      by_contra hc
      simp [advance, hc] at h
    have hd6 : 6 ∣ c := Nat.dvd_of_mod_eq_zero hc
    have hg : (c*u+b).gcd 6 = b.gcd 6 := by
      obtain ⟨j, hj⟩ := hd6
      rw [hj, Nat.mul_assoc, Nat.gcd_mul_left_add_left]
    simp only [advance, if_pos hc] at h
    by_cases hd : 1 < b.gcd 6
    · rw [if_pos hd] at h
      injection h with hq
      subst q
      change (if 1 < (c*u+b).gcd 6 then (c*u+b) / (c*u+b).gcd 6 else
        5*(c*u+b)+1) = c / b.gcd 6 * u + b / b.gcd 6
      rw [hg, if_pos hd]
      let d := b.gcd 6
      have hdc : d ∣ c := Nat.dvd_trans (Nat.gcd_dvd_right b 6) hd6
      have hdb : d ∣ b := Nat.gcd_dvd_left b 6
      have hdcb : d ∣ c*u+b := Nat.dvd_add (Nat.dvd_mul_right_of_dvd hdc u) hdb
      change (c*u+b) / d = c / d * u + b / d
      apply Nat.eq_of_mul_eq_mul_left (show 0 < d from lt_trans Nat.zero_lt_one hd)
      calc
        d * ((c*u+b) / d) = c*u+b := Nat.mul_div_cancel' hdcb
        _ = d * (c / d * u + b / d) := by
          rw [Nat.mul_add, ← Nat.mul_assoc, Nat.mul_div_cancel' hdc, Nat.mul_div_cancel' hdb]
    · rw [if_neg hd] at h
      injection h with hq
      subst q
      change (if 1 < (c*u+b).gcd 6 then (c*u+b) / (c*u+b).gcd 6 else
        5*(c*u+b)+1) = 5*c*u+(5*b+1)
      rw [hg, if_neg hd]
      ring


  let dCommon (p : ℕ × ℕ) := (p.1.gcd p.2).gcd 6
  let direct (r : ℕ) (p : ℕ × ℕ) : Prop := p.1 ≤ 165888 ∧ p.2 < r
  let forced (r : ℕ) (p : ℕ × ℕ) : Prop :=
    1 < dCommon p ∧ p.1 ≤ 165888 * dCommon p ∧ p.2 < r * dCommon p
  let search (r fuel : ℕ) : (ℕ × ℕ) → Bool :=
    Nat.rec (fun _ => false) (fun _ prev p =>
      if direct r p then true else if forced r p then true else
      match advance p with
      | none => false
      | some q => prev q) fuel
  have sound (r u fuel : ℕ) (p : ℕ × ℕ) (hs : search r fuel p = true) :
      ∃ k : ℕ, (a^[k]) (evalAffine p u) < 165888*u+r := by
    induction fuel generalizing p with
    | zero => simp [search] at hs
    | succ f ih =>
      by_cases h1 : direct r p
      · exact ⟨0, Nat.add_lt_add_of_le_of_lt (Nat.mul_le_mul_right u h1.1) h1.2⟩
      by_cases h2 : forced r p
      · have hdg : dCommon p ∣ p.1.gcd p.2 := Nat.gcd_dvd_left _ _
        exact ⟨1, commonDivisorDescent u h2.1
          (hdg.trans (Nat.gcd_dvd_left _ _)) (hdg.trans (Nat.gcd_dvd_right _ _))
          (Nat.gcd_dvd_right _ _) h2.2.1 h2.2.2⟩
      cases ha : advance p with
      | none => simp [search, h1, h2, ha] at hs
      | some q =>
        obtain ⟨k,hk⟩ := ih q (by simpa [search, h1, h2, ha] using hs)
        exact ⟨k+1, by rw [Function.iterate_succ_apply, advance_sound ha]; exact hk⟩
  have table : ∀ i : Fin 38, ∀ j : Fin 24,
      let r := 6912*j.val+seeds[i.val]'(by change i.val < 38; exact i.isLt)
      search r 24 (165888,r) = true ∨ r ∈ twoResidues ∨ r ∈ threeResidues := by
    decide +kernel
  obtain ⟨i, hi, hri⟩ := List.getElem_of_mem hseed
  let j : Fin 24 := ⟨n / 6912 % 24, Nat.mod_lt _ (by decide)⟩
  have hr : 6912 * j.val + seeds[i]'hi = n % 165888 := by
    rw [hri]
    change 6912 * (n / 6912 % 24) + n % 6912 = n % 165888
    omega
  have cover := table ⟨i,hi⟩ j
  dsimp only at cover
  rw [hr] at cover
  rcases cover with ok | residual | residual
  · obtain ⟨k, hk⟩ := sound (n%165888) (n/165888) 24 (165888,n%165888) ok
    change (a^[k]) (165888*(n/165888)+n%165888) < 165888*(n/165888)+n%165888 at hk
    have eqn : 165888*(n/165888)+n%165888 = n := by omega
    exact ⟨k, by simpa only [eqn] using hk⟩
  · exact hTwo n hn residual
  · exact hThree n hn residual

end OMA.R_oeis_a350034_R1_H2_R1_H2_R1_H1_R1