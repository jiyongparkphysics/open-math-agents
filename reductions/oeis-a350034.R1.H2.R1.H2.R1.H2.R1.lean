import OMAReductions.R_oeis_a350034_R1_H2_R1_H2_R1

/-!
For the 36 outstanding families equal to 47 modulo 48, write
n = 2654208*u + 6912*j + s with 0 ≤ j < 384.
Each row (s, mask) records exactly those lifts j whose uniform descent is
still outstanding: bit j of mask is set precisely for these lifts.
The three hypotheses group the rows by s modulo 144. The remaining counts
are 1243, 1485, and 376.
Of the 13824 lifts, 10720 admit strict descent within 43 steps for every u.
The proof uses division along the actual orbit by common factors of 6^12,
including powers which cannot be removed in a single iterate.
-/
namespace OMA.R_oeis_a350034_R1_H2_R1_H2_R1_H2_R1

open OMA.S_oeis_a350034 Function

private theorem gcdSixPowerStep (x e : ℕ) :
    x.gcd (6^(e+1)) = x.gcd 6 * (x / x.gcd 6).gcd (6^e) := by
  let g := x.gcd 6
  have hpos : 0 < g := Nat.gcd_pos_of_pos_right _ (by decide)
  have hc : Nat.Coprime (6/g) (x/g) := (Nat.coprime_div_gcd_div_gcd hpos).symm
  have hx : g * (x/g) = x := Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
  have h6 : g * (6/g) = 6 := Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)
  calc
    x.gcd (6^(e+1)) = (g*(x/g)).gcd (g*((6/g)*6^e)) := by
      rw [hx, ← Nat.mul_assoc, h6, Nat.pow_succ, Nat.mul_comm 6 (6^e)]
    _ = g * (x/g).gcd (6^e) := by rw [Nat.gcd_mul_left, hc.gcd_mul_left_cancel_right]

/-- The orbit removes exactly the common factor with the e-th power of six
within e steps, including when it finishes the division phase early. -/
theorem reachesSixPowerQuotient (x e : ℕ) :
    ∃ t ≤ e, (a^[t]) x = x / x.gcd (6^e) := by
  induction e generalizing x with
  | zero => exact ⟨0, by decide, by simp⟩
  | succ e ih =>
    by_cases h : 1 < x.gcd 6
    · obtain ⟨t, ht, he⟩ := ih (x / x.gcd 6)
      refine ⟨t+1, Nat.succ_le_succ ht, ?_⟩
      rw [Function.iterate_succ_apply, show a x = x / x.gcd 6 from if_pos h,
        he, Nat.div_div_eq_div_mul, gcdSixPowerStep]
    · have hg : 0 < x.gcd 6 := Nat.gcd_pos_of_pos_right _ (by decide)
      have hc : Nat.Coprime x 6 := (show x.gcd 6 = 1 by omega)
      exact ⟨0, Nat.zero_le _, by simp [(hc.pow_right (e+1)).gcd_eq_one]⟩

theorem smoothDivisorTimeBound {x d e : ℕ} (hdx : d ∣ x) (hd6 : d ∣ 6 ^ e) :
    ∃ t ≤ e, (a^[t]) x ≤ x / d := by
  obtain ⟨t, ht, he⟩ := reachesSixPowerQuotient x e
  have hp : 0 < x.gcd (6^e) := Nat.gcd_pos_of_pos_right _ (Nat.pow_pos (by decide))
  refine ⟨t, ht, ?_⟩
  rw [he]
  exact Nat.div_le_div_left (Nat.le_of_dvd hp (Nat.dvd_gcd hdx hd6))
    (Nat.pos_of_dvd_of_pos hd6 (Nat.pow_pos (by decide)))

private theorem smoothDivisorTimeDescent {c b M r d e : ℕ} (u : ℕ)
    (hdc : d ∣ c) (hdb : d ∣ b) (hd6 : d ∣ 6 ^ e)
    (hc : c ≤ M * d) (hb : b < r * d) :
    ∃ t ≤ e, (a^[t]) (c*u+b) < M*u+r := by
  obtain ⟨t, ht, hval⟩ := smoothDivisorTimeBound
    (Nat.dvd_add (Nat.dvd_mul_right_of_dvd hdc u) hdb) hd6
  have hd : 0 < d := Nat.pos_of_dvd_of_pos hd6 (Nat.pow_pos (by decide))
  refine ⟨t, ht, lt_of_le_of_lt hval ((Nat.div_lt_iff_lt_mul hd).2 ?_)⟩
  calc
    c*u+b < M*d*u + r*d := Nat.add_lt_add_of_le_of_lt (Nat.mul_le_mul_right u hc) hb
    _ = (M*u+r)*d := by rw [Nat.add_mul, Nat.mul_right_comm M d u]

/-- Remaining lifts in the family 47 modulo 144. -/
def H1 : Prop := ∀ (n s mask : ℕ), 100 < n →
  (s, mask) ∈ ([(479, 0xb951d995d81199d9d915d9d5b999d999f81199c1d899f9ddb911d915f81199d9d91599d5b111d89df81199d1d89971d5),
    (767, 0x2280a0002282a2802282a000228282002282a0002082a0802282a000228280002282a0002282a2800282a000228280),
    (1631, 0x10150410100514000014140510150400100414000014100010150404100514000014140500150400100114000014140),
    (1919, 0x4d0830151d30641459083c101d2810150c083c3559183411550830141d385015490834215d2830151d083c34592c1411),
    (2207, 0x81408549000c80cd8000850d808c05498404814d8008858581448549808c818d8000850c808c85c98104814d8008858d),
    (3071, 0x145044501040045054101450105004501450405010400450545054501050045054404450104004501450545010500410),
    (3935, 0x20020020000020020000000020000020000020020000000020020020000020000000000020000020000020020),
    (4223, 0xaa80828a8aa0828a22a0828e88aa828aaa80828a8aa8a08a8aa082068aa2828aaa80828a8aa0a28aaaa0828e8aaaa28a),
    (4511, 0x1000910011900000800800000010800811800000911800001000910001800000910800001010800811801000811),
    (5087, 0x160101141121161161141121140101141121141161101121160101141121161161101121160101141121101161101121),
    (5375, 0x88028a80020202000202008002028a0202028a80020282008a02080002008a020202828002028a008202088002028202),
    (6527, 0x11c0d1705060d1515140d11051d1445051e0d15051e0d1515140d13051f1d55151e0d15051d1d1115160d10051e0d551),
    (6815, 0x311133170011321131153317221122172011331302113216201131172011321331043217001132132011331322111217)] : List (ℕ × ℕ)) →
  n % 6912 = s → mask.testBit (n / 6912 % 384) = true →
  ∃ k : ℕ, (a^[k]) n < n

/-- Remaining lifts in the family 95 modulo 144. -/
def H2 : Prop := ∀ (n s mask : ℕ), 100 < n →
  (s, mask) ∈ ([(95, 0x1d55151e0d15051d1d1115160d10051e0d55111c0d1705060d1515140d11051d1445051e0d15051e0d1515140d13051f),
    (383, 0x132133104321700113213201133132211121731113317001132113115331722112217201133130211321620113117201),
    (671, 0x54100040045000005050004054104040145000005050144054100040105000005040004054101040145000005050140),
    (1247, 0xd5b951d995d81199d9d915d9d5b999d999f81199c1d899f9ddb911d915f81199d9d91599d5b111d89df81199d1d89971),
    (1535, 0x100141411141411010014051100141511001414110414110100141511140414110014101100141100001415111014151),
    (2399, 0xc280aa4841a10ae94180a8e841e1a2c960a08a684180a8e98320a2c841e080e94080a86041e1aac8c1a08aa84180a0e9),
    (2687, 0x640c6c0004286404642e4c08240a6c00442c6c0a042a480064066c0004286c04602a4c20240a6c00442c2c0a242a4c04),
    (2975, 0x8000008000008008000000008008008000008008000000008000008000008008000000008008008000008000000),
    (3551, 0xbebaaa3abfac2e38afbc2a2ab63c2f2abfacaa3aabbc2a2abebea83abfac3a322fbc2a2a9ebc2f3abfae2a3aaebc2a2a),
    (3839, 0x2a8028282a20282a288028282202282a2a8028282a22202a280028282200282a2a8028280a20282a2880282822020828),
    (4703, 0x141455540414545505145555041474555514555404145455041451150414744554145554041454554504545504103455),
    (4991, 0x8000c00000488400000808400408c00800408800000800488008c80000400400000008400408c00000488c0000080048),
    (5279, 0x0),
    (5855, 0x211601011411211611611411211401011411211411611011211601011411211611611011211601011411211011611011),
    (6143, 0x50400050505440505040405050500050504000505054401050404050505040505040005050544050504040505050404)] : List (ℕ × ℕ)) →
  n % 6912 = s → mask.testBit (n / 6912 % 384) = true →
  ∃ k : ℕ, (a^[k]) n < n

/-- Remaining lifts in the family 143 modulo 144. -/
def H3 : Prop := ∀ (n s mask : ℕ), 100 < n →
  (s, mask) ∈ ([(1151, 0x280000282000202a0808200a28000028280a002a08002002280000282800202a0820200a28000028280a202a08002008),
    (2303, 0x60822000a0800000a0820000a0820000e082a000a0800000a0820000a0020000e082a000a0800000a0828000a08200),
    (3167, 0x114112116116110112116010114112110116110112116010114112116116114112114010114112114116110112116010),
    (3455, 0x400000400400000000400400400000400000000000400000400000400400000000400400400000400400000000400000),
    (4607, 0x40c084004080804040c080004000800040c0840000808040404080004000800040c004004080804040c0800040008),
    (5759, 0x0),
    (6623, 0x820208028a00000a0a02800a820008008a00000a0a00080a820808028a00000a0a02880a820008020a00000a0800080a),
    (6911, 0x80000182808a0001810a01018088800181020100808a000180080183000280018000010080880001810a0081808a8001)] : List (ℕ × ℕ)) →
  n % 6912 = s → mask.testBit (n / 6912 % 384) = true →
  ∃ k : ℕ, (a^[k]) n < n


set_option maxHeartbeats 32000000 in
set_option maxRecDepth 20000 in
theorem main : H1 → H2 → H3 → OMA.R_oeis_a350034_R1_H2_R1_H2_R1.H2 := by
  intro h47 h95 h143 n hn hseed
  let seeds : List ℕ := [95, 383, 479, 671, 767, 1151, 1247, 1535, 1631, 1919, 2207, 2303, 2399, 2687, 2975, 3071, 3167, 3455, 3551, 3839, 3935, 4223, 4511, 4607, 4703, 4991, 5087, 5279, 5375, 5759, 5855, 6143, 6527, 6623, 6815, 6911]
  change n % 6912 ∈ seeds at hseed
  let rows47 : List (ℕ × ℕ) := [(479, 0xb951d995d81199d9d915d9d5b999d999f81199c1d899f9ddb911d915f81199d9d91599d5b111d89df81199d1d89971d5),
    (767, 0x2280a0002282a2802282a000228282002282a0002082a0802282a000228280002282a0002282a2800282a000228280),
    (1631, 0x10150410100514000014140510150400100414000014100010150404100514000014140500150400100114000014140),
    (1919, 0x4d0830151d30641459083c101d2810150c083c3559183411550830141d385015490834215d2830151d083c34592c1411),
    (2207, 0x81408549000c80cd8000850d808c05498404814d8008858581448549808c818d8000850c808c85c98104814d8008858d),
    (3071, 0x145044501040045054101450105004501450405010400450545054501050045054404450104004501450545010500410),
    (3935, 0x20020020000020020000000020000020000020020000000020020020000020000000000020000020000020020),
    (4223, 0xaa80828a8aa0828a22a0828e88aa828aaa80828a8aa8a08a8aa082068aa2828aaa80828a8aa0a28aaaa0828e8aaaa28a),
    (4511, 0x1000910011900000800800000010800811800000911800001000910001800000910800001010800811801000811),
    (5087, 0x160101141121161161141121140101141121141161101121160101141121161161101121160101141121101161101121),
    (5375, 0x88028a80020202000202008002028a0202028a80020282008a02080002008a020202828002028a008202088002028202),
    (6527, 0x11c0d1705060d1515140d11051d1445051e0d15051e0d1515140d13051f1d55151e0d15051d1d1115160d10051e0d551),
    (6815, 0x311133170011321131153317221122172011331302113216201131172011321331043217001132132011331322111217)]
  let rows95 : List (ℕ × ℕ) := [(95, 0x1d55151e0d15051d1d1115160d10051e0d55111c0d1705060d1515140d11051d1445051e0d15051e0d1515140d13051f),
    (383, 0x132133104321700113213201133132211121731113317001132113115331722112217201133130211321620113117201),
    (671, 0x54100040045000005050004054104040145000005050144054100040105000005040004054101040145000005050140),
    (1247, 0xd5b951d995d81199d9d915d9d5b999d999f81199c1d899f9ddb911d915f81199d9d91599d5b111d89df81199d1d89971),
    (1535, 0x100141411141411010014051100141511001414110414110100141511140414110014101100141100001415111014151),
    (2399, 0xc280aa4841a10ae94180a8e841e1a2c960a08a684180a8e98320a2c841e080e94080a86041e1aac8c1a08aa84180a0e9),
    (2687, 0x640c6c0004286404642e4c08240a6c00442c6c0a042a480064066c0004286c04602a4c20240a6c00442c2c0a242a4c04),
    (2975, 0x8000008000008008000000008008008000008008000000008000008000008008000000008008008000008000000),
    (3551, 0xbebaaa3abfac2e38afbc2a2ab63c2f2abfacaa3aabbc2a2abebea83abfac3a322fbc2a2a9ebc2f3abfae2a3aaebc2a2a),
    (3839, 0x2a8028282a20282a288028282202282a2a8028282a22202a280028282200282a2a8028280a20282a2880282822020828),
    (4703, 0x141455540414545505145555041474555514555404145455041451150414744554145554041454554504545504103455),
    (4991, 0x8000c00000488400000808400408c00800408800000800488008c80000400400000008400408c00000488c0000080048),
    (5279, 0x0),
    (5855, 0x211601011411211611611411211401011411211411611011211601011411211611611011211601011411211011611011),
    (6143, 0x50400050505440505040405050500050504000505054401050404050505040505040005050544050504040505050404)]
  let rows143 : List (ℕ × ℕ) := [(1151, 0x280000282000202a0808200a28000028280a002a08002002280000282800202a0820200a28000028280a202a08002008),
    (2303, 0x60822000a0800000a0820000a0820000e082a000a0800000a0820000a0020000e082a000a0800000a0828000a08200),
    (3167, 0x114112116116110112116010114112110116110112116010114112116116114112114010114112114116110112116010),
    (3455, 0x400000400400000000400400400000400000000000400000400000400400000000400400400000400400000000400000),
    (4607, 0x40c084004080804040c080004000800040c0840000808040404080004000800040c004004080804040c0800040008),
    (5759, 0x0),
    (6623, 0x820208028a00000a0a02800a820008008a00000a0a00080a820808028a00000a0a02880a820008020a00000a0800080a),
    (6911, 0x80000182808a0001810a01018088800181020100808a000180080183000280018000010080880001810a0081808a8001)]
  let rows := (rows47 ++ rows95) ++ rows143
  have mapped : ∀ i : Fin 36, seeds[i.val]'(by exact i.isLt) ∈ rows.map Prod.fst := by
    decide +kernel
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


  let smooth (p : ℕ × ℕ) := (p.1.gcd p.2).gcd (6^12)
  let descends (r : ℕ) (p : ℕ × ℕ) : Prop :=
    p.1 ≤ 2654208*smooth p ∧ p.2 < r*smooth p
  let search (r fuel : ℕ) : (ℕ × ℕ) → Bool :=
    Nat.rec (fun _ => false) (fun _ prev p =>
      if descends r p then true else
      match advance p with
      | none => false
      | some q => prev q) fuel
  have sound (r u fuel : ℕ) (p : ℕ × ℕ) (hs : search r fuel p = true) :
      ∃ k < fuel+12, (a^[k]) (evalAffine p u) < 2654208*u+r := by
    induction fuel generalizing p with
    | zero => simp [search] at hs
    | succ f ih =>
      by_cases hlow : descends r p
      · have hd : smooth p ∣ p.1.gcd p.2 := Nat.gcd_dvd_left _ _
        obtain ⟨k,hk,ht⟩ := smoothDivisorTimeDescent u (hd.trans (Nat.gcd_dvd_left _ _))
          (hd.trans (Nat.gcd_dvd_right _ _)) (Nat.gcd_dvd_right _ _) hlow.1 hlow.2
        exact ⟨k, by omega, ht⟩
      cases ha : advance p with
      | none => simp [search, hlow, ha] at hs
      | some q =>
        obtain ⟨k, bound, hk⟩ := ih q (by simpa [search, hlow, ha] using hs)
        exact ⟨k+1, by omega, by rw [Function.iterate_succ_apply, advance_sound ha]; exact hk⟩

  have table : ∀ i : Fin 36, ∀ j : Fin 384,
      let row := rows[i.val]'(by exact i.isLt)
      let r := 6912*j.val + row.1
      search r 32 (2654208,r) = !(row.2.testBit j.val) := by
    decide +kernel
  obtain ⟨i, hi, he⟩ := List.getElem_of_mem hseed
  have hm := mapped ⟨i,hi⟩
  change seeds[i]'hi ∈ rows.map Prod.fst at hm
  rw [he] at hm
  obtain ⟨row, hrow, hbase⟩ := List.mem_map.mp hm
  obtain ⟨l, hl, hget⟩ := List.getElem_of_mem hrow
  let j : Fin 384 := ⟨n/6912%384, Nat.mod_lt _ (by decide)⟩
  have hr : 6912*j.val+row.1 = n%2654208 := by
    rw [hbase]
    change 6912*(n/6912%384)+n%6912 = n%2654208
    omega
  have htab := table ⟨l,hl⟩ j
  change search (6912*j.val+(rows[l]'hl).1) 32 (2654208,6912*j.val+(rows[l]'hl).1) =
    !((rows[l]'hl).2.testBit j.val) at htab
  rw [hget, hr] at htab
  cases hbit : row.2.testBit j.val with
  | false =>
    rw [hbit] at htab
    obtain ⟨k,_,hk⟩ := sound (n%2654208) (n/2654208) 32 (2654208,n%2654208) htab
    change (a^[k]) (2654208*(n/2654208)+n%2654208) < 2654208*(n/2654208)+n%2654208 at hk
    exact ⟨k, by simpa only [Nat.div_add_mod] using hk⟩
  | true =>
    change row ∈ (rows47 ++ rows95) ++ rows143 at hrow
    rcases List.mem_append.mp hrow with hab | hc
    · rcases List.mem_append.mp hab with ha | hb
      · exact h47 n row.1 row.2 hn ha hbase.symm hbit
      · exact h95 n row.1 row.2 hn hb hbase.symm hbit
    · exact h143 n row.1 row.2 hn hc hbase.symm hbit

end OMA.R_oeis_a350034_R1_H2_R1_H2_R1_H2_R1
