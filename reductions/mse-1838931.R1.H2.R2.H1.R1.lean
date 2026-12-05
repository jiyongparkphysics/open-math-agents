import OMAReductions.R_mse_1838931_R1_H2_R2
import Mathlib

/-!
Put h=(p-1)/2. For k=h-d in the upper half of the offset range, multiplying by
the product of the first d odd integers transports k! to the midpoint h!.
Because (h!)²=-1 modulo p, the two linear congruences below yield respectively
a direct factorial witness and a reflected witness at the same offset k.
The finite range uses direct witnesses only. Beyond that range the remaining
search has offsets at most half the size of the original midpoint.
-/

namespace OMA.R_mse_1838931_R1_H2_R2_H1_R1

private theorem centerLower {p h : ℕ} (hpform : p = 2*h+1) (d : ℕ) (hd : d ≤ h) :
    (∏ i ∈ Finset.range d, (2*(i : ZMod p)+1)) * ((h-d).factorial : ZMod p) =
      (-2 : ZMod p)^d * (h.factorial : ZMod p) := by
  induction d with
  | zero => simp
  | succ d ih =>
    let t := h-(d+1)
    have ht : h-d = t+1 := by dsimp [t]; omega
    have hn : h = t+1+d := by dsimp [t]; omega
    have hz : 2*(h : ZMod p)+1 = 0 := by
      calc
        _ = ((2*h+1 : ℕ) : ZMod p) := by push_cast; ring
        _ = 0 := by simpa only [← hpform] using ZMod.natCast_self p
    rw [hn] at hz
    push_cast at hz
    have ha : 2*(d : ZMod p)+1 = -2*((t : ZMod p)+1) := by linear_combination hz
    rw [Finset.prod_range_succ, ha]
    calc
      _ = -2 * ((∏ i ∈ Finset.range d, (2*(i : ZMod p)+1)) *
          ((h-d).factorial : ZMod p)) := by
        rw [ht, Nat.factorial_succ]
        change _ * _ * (t.factorial : ZMod p) = _
        push_cast
        ring
      _ = _ := by rw [ih (by omega), pow_succ]; ring

private theorem centerWitness {p h d q : ℕ} (hp : p.Prime) (hpform : p = 2*h+1)
    (hd1 : 1 ≤ d) (hdb : d ≤ h/2) (hlo : 16 < h-d) (he : Even h)
    (hroot : (h.factorial : ZMod p)^2 = -1) (hq : q.Prime) (hqp : q < p)
    (hc : ((∏ i ∈ Finset.range d, (2*i+1) : ℕ) : ZMod p) * q =
        (-2 : ZMod p)^d * h.factorial ∨
      (2 : ZMod p)^d * q =
        ((∏ i ∈ Finset.range d, (2*i+1) : ℕ) : ZMod p) * h.factorial) :
    ∃ witness offset : ℕ, witness.Prime ∧ witness < p ∧ 16 < offset ∧ offset < h ∧
      (witness ≡ offset.factorial [MOD p] ∨
        (witness : ZMod p) * offset.factorial = (-1 : ZMod p)^(offset+1)) := by
  let _ : Fact p.Prime := ⟨hp⟩
  let O : ZMod p := ∏ i ∈ Finset.range d, (2*(i : ZMod p)+1)
  have hnz (x : ℕ) (hx : 0 < x) (hxp : x < p) : (x : ZMod p) ≠ 0 := by
    intro h0
    have hdiv := (ZMod.natCast_eq_zero_iff x p).1 h0
    exact hxp.not_ge (Nat.le_of_dvd hx hdiv)
  have hO : O ≠ 0 := by
    apply Finset.prod_ne_zero_iff.2
    intro i hi
    have hi' := Finset.mem_range.mp hi
    have hval := hnz (2*i+1) (by omega) (by omega)
    push_cast at hval
    exact hval
  have h₂ : (2 : ZMod p) ≠ 0 := by
    simpa using hnz 2 (by decide) (by omega)
  have hlower := centerLower hpform d (by omega)
  change O * ((h-d).factorial : ZMod p) = _ at hlower
  push_cast at hc
  change O * (q : ZMod p) = _ ∨ _ = O * (h.factorial : ZMod p) at hc
  refine ⟨q, h-d, hq, hqp, hlo, by omega, ?_⟩
  rcases hc with hc | hc
  · apply Or.inl
    exact (ZMod.natCast_eq_natCast_iff _ _ _).mp (mul_left_cancel₀ hO (hc.trans hlower.symm))
  · right
    have hs : (-1 : ZMod p)^(h-d+1) = -((-1 : ZMod p)^d) := by
      calc
        _ = (-1 : ZMod p)^(d+1) := by
          rw [neg_one_pow_eq_pow_mod_two (h-d+1), neg_one_pow_eq_pow_mod_two (d+1)]
          congr 1
          rcases he with ⟨a, ha⟩
          omega
        _ = _ := by rw [pow_succ]; ring
    apply mul_left_cancel₀ (pow_ne_zero d h₂)
    calc
      (2 : ZMod p)^d * ((q : ZMod p) * ((h-d).factorial : ZMod p)) =
          (2^d * (q : ZMod p)) * ((h-d).factorial : ZMod p) := by ring
      _ = (O * ((h-d).factorial : ZMod p)) * (h.factorial : ZMod p) := by rw [hc]; ring
      _ = (-1 : ZMod p)^d * 2^d * (h.factorial : ZMod p)^2 := by
        rw [hlower, show (-2 : ZMod p) = (-1)*2 by ring, mul_pow]; ring
      _ = _ := by rw [hroot, hs]; ring

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
/-- Every prime congruent to one modulo four between 257 and 4096 admits a
direct factorial witness with offset at least 17. -/
theorem finiteCertificate (p : ℕ) (hlo : 256 < p) (hhi : p ≤ 4096) (hp : p.Prime)
    (h4 : p % 4 = 1) :
    ∃ witness offset : ℕ, witness.Prime ∧ witness < p ∧ 16 < offset ∧
      offset < (p-1)/2 ∧ witness ≡ offset.factorial [MOD p] := by
  -- The five-bit field for j stores a witness offset minus 17 for p=257+4*j.
  let block : ℕ → ℕ := fun b =>
    match b with
    | 0 => 0x8000000300020000008c000000000c6000003
    | 1 => 0x1000000000000004940000004000600040028040
    | 2 => 0x1140000090000201400300000000000c00
    | 3 => 0xc2000000380000006018000001080002040000
    | 4 => 0x9380000086000000600a000400100000002b
    | 5 => 0x6818200080000070000000800184000000000000
    | 6 => 0x4000002001820000000818001c0002000
    | 7 => 0x3001008800030000008001000000003
    | 8 => 0x60180010000000000008000005200c00
    | 9 => 0x165000000000048000014c000007
    | 10 => 0x280000180000a00040048000000000000018000
    | 11 => 0x5000000280020020024006000b1000000000
    | 12 => 0x2000100001000e000000000000000001000
    | 13 => 0x80020000049000002e0000000000018000
    | 14 => 0x170080011806000040000003c0600020001c0
    | 15 => 0xc0000001200000000008000100c00000000000
    | 16 => 0xe0000000ce02240000040001c008000000a0
    | 17 => 0x380400000000c000000000000590000000000460
    | 18 => 0x1e000002000000040002402000010000000000
    | 19 => 0x118040000000000018160020000000000000
    | 20 => 0x407800b00000000002a0000004000000
    | 21 => 0x1c003800280000000000c00000000340010400
    | 22 => 0x10006000000000100003001a00000700000
    | 23 => 0x20000000000000060000002800100400
    | 24 => 0x3400000c00000000000300030000000006
    | 25 => 0x3000000000000402080030000000000000060022
    | 26 => 0x30047000006000000000000000000f2000002000
    | 27 => 0x48001800000114000000101100000000c000000
    | 28 => 0x8002800000000070000000030000
    | 29 => 0x1800000c0001c0800000000e030001000e000000
    | _ => 0
  let offset (j : ℕ) := 17 + ((block (j / 32) >>> (5 * (j % 32))) % 32)
  let isPrime (n : ℕ) :=
    decide (2 ≤ n) && (List.range 63).all (fun i => decide (n = i+2 ∨ n % (i+2) ≠ 0))
  have isPrime_spec (n : ℕ) (hn : n ≤ 4096) : isPrime n = true ↔ n.Prime := by
    simp only [isPrime, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range]
    constructor
    · rintro ⟨h2, h⟩
      refine Nat.prime_def_le_sqrt.mpr ⟨h2, fun m hm hs hdvd => ?_⟩
      have hs64 : n.sqrt < 65 := Nat.sqrt_lt.mpr (by omega)
      have hsmall := Nat.sqrt_lt_self (by omega : 1 < n)
      have ht := h (m-2) (by omega)
      rw [show m - 2 + 2 = m by omega] at ht
      exact ht.elim (by omega) (fun hz => hz (Nat.mod_eq_zero_of_dvd hdvd))
    · intro h
      refine ⟨h.two_le, fun i _ => ?_⟩
      by_cases he : n = i+2
      · exact Or.inl he
      · exact Or.inr fun hz =>
          Nat.not_prime_of_dvd_of_ne (Nat.dvd_of_mod_eq_zero hz) (by omega) (Ne.symm he) h
  let checkEntry (j : ℕ) :=
    let p := 257 + 4*j
    !isPrime p || isPrime ((offset j).factorial % p)
  have checkTable : (List.range 960).all checkEntry = true := by
    dsimp only [checkEntry, offset, block, isPrime]
    decide +kernel
  let j := (p-257)/4
  have hj : j < 960 := by dsimp [j]; omega
  have hjp : 257 + 4*j = p := by dsimp [j]; omega
  have hc := List.all_eq_true.mp checkTable j (List.mem_range.mpr hj)
  have ht := (isPrime_spec p hhi).mpr hp
  change (!isPrime (257 + 4*j) || isPrime ((offset j).factorial % (257 + 4*j))) = true at hc
  rw [hjp, ht] at hc
  have hr : (offset j).factorial % p < p := Nat.mod_lt _ (by omega)
  have hprime := (isPrime_spec _ (by omega : (offset j).factorial % p ≤ 4096)).mp
    (by simpa only [Bool.not_true, Bool.false_or] using hc)
  have hk : 17 ≤ offset j ∧ offset j ≤ 48 := by dsimp only [offset]; omega
  exact ⟨(offset j).factorial % p, offset j, hprime, hr, by omega,
    by omega, by simp [Nat.ModEq]⟩

/-- A direct factorial-residue certificate suffices throughout the finite range. -/
def H1 : Prop :=
  ∀ p : ℕ, 256 < p → p ≤ 4096 → p.Prime → p % 4 = 1 →
    ∃ q k : ℕ, q.Prime ∧ q < p ∧ 16 < k ∧ k < (p-1)/2 ∧ q ≡ k.factorial [MOD p]

/-- Outside the finite range, only the lower half of the allowed offsets remains
once both linear tests from the midpoint have failed throughout the upper half. -/
def H2 : Prop :=
  ∀ p : ℕ, 4096 < p → p.Prime → p % 4 = 1 →
    (∀ i : ℕ, i.Prime → 2 < i → ¬ p ∣ i.factorial + 1) →
    let h := (p-1)/2
    ¬ (h.factorial % p).Prime →
    (¬ ∃ q k : ℕ, q.Prime ∧ q < p ∧ 2 < k ∧ k ≤ 16 ∧
      (q ≡ k.factorial [MOD p] ∨ (q : ZMod p) * k.factorial = (-1 : ZMod p)^(k+1))) →
    (¬ ∃ q d : ℕ, q.Prime ∧ q < p ∧ 1 ≤ d ∧ d ≤ h/2 ∧
      (((∏ i ∈ Finset.range d, (2*i+1) : ℕ) : ZMod p) * q = (-2 : ZMod p)^d * h.factorial ∨
       (2 : ZMod p)^d * q = ((∏ i ∈ Finset.range d, (2*i+1) : ℕ) : ZMod p) * h.factorial)) →
    ∃ q k : ℕ, q.Prime ∧ q < p ∧ 16 < k ∧ k ≤ h/2 ∧
      (q ≡ k.factorial [MOD p] ∨ (q : ZMod p) * k.factorial = (-1 : ZMod p)^(k+1))

theorem main : H1 → H2 → OMA.R_mse_1838931_R1_H2_R2.H1 := by
  intro finite tail p hp large h4 excludes
  dsimp only
  intro _ hres hroot hshort
  by_cases small : p ≤ 4096
  · obtain ⟨q,k,hq,hqp,hk,hkh,hw⟩ := finite p large small hp h4
    exact ⟨q,k,hq,hqp,hk,hkh,Or.inl hw⟩
  let h := (p-1)/2
  have form : p = 2*h+1 := by dsimp [h]; omega
  have evenH : Even h := ⟨h/2, by dsimp [h]; omega⟩
  by_cases middle : ∃ q d : ℕ, q.Prime ∧ q < p ∧ 1 ≤ d ∧ d ≤ h/2 ∧
      (((∏ i ∈ Finset.range d, (2*i+1) : ℕ) : ZMod p) * q = (-2 : ZMod p)^d * h.factorial ∨
       (2 : ZMod p)^d * q = ((∏ i ∈ Finset.range d, (2*i+1) : ℕ) : ZMod p) * h.factorial)
  · obtain ⟨q,d,hq,hqp,hd,hbound,hc⟩ := middle
    exact centerWitness hp form hd hbound (by omega) evenH hroot hq hqp hc
  · obtain ⟨q,k,hq,hqp,hk,hkh,hw⟩ := tail p (by omega) hp h4 excludes hres hshort middle
    exact ⟨q,k,hq,hqp,hk,by change k < h; change k ≤ h/2 at hkh; omega,hw⟩

end OMA.R_mse_1838931_R1_H2_R2_H1_R1
