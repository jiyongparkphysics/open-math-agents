import OMAReductions.R_oeis_a352305_R2_H1_R1

-- Source: https://github.com/lefttosolve2/open-math-agents/pull/183381

/- The odd-index sieve stores 2k+1 at position k. Each translation by (p+1)/2 detects representations with smaller prime p. Six threshold masks certify the required multiplicity. -/

-- The spacing and six-threshold soundness lemmas are from @PEIWEIWU-AYS's A352305 proof.
namespace SixOdd

/-- The first 2^k multiples of d have set bits. -/
private def spacing : ℕ → ℕ → ℕ
  | 0, _ => 1
  | k+1, d =>
    let prev := spacing k d
    prev ||| (prev <<< (2^k*d))

private theorem spacing_hits {k d j : ℕ} (hdiv : d ∣ j) (bound : j < 2^k*d) :
    (spacing k d).testBit j = true := by
  induction k generalizing j with
  | zero =>
    simp only [pow_zero, one_mul] at bound
    have hz : j = 0 := by
      by_contra h
      have := Nat.le_of_dvd (Nat.zero_lt_of_ne_zero h) hdiv
      omega
    simp [spacing, hz]
  | succ k ih =>
    simp only [spacing, Nat.testBit_or, Bool.or_eq_true]
    by_cases h : j < 2^k*d
    · exact Or.inl (ih hdiv h)
    · apply Or.inr
      have hle : 2^k*d ≤ j := by omega
      simp only [Nat.testBit_shiftLeft, hle, decide_true, Bool.true_and]
      apply ih (Nat.dvd_sub hdiv (dvd_mul_left ..))
      rw [pow_succ, Nat.mul_right_comm] at bound
      omega

private def wipeLow (x l : ℕ) : ℕ := (x >>> l) <<< l

private theorem wipeLow_bit (x l j : ℕ) :
    (wipeLow x l).testBit j = (decide (l ≤ j) && x.testBit j) := by
  by_cases h : l ≤ j
  · simp [wipeLow,h,Nat.add_sub_of_le h]
  · simp [wipeLow,h]



-- Index j represents the odd number 2 * (base + j) + 1.
def mark (w base d : ℕ) : ℕ :=
  if d % 2 = 0 then 0 else
    let period := spacing ((Nat.log2 ((w+10000)/d)).succ) d
    period >>> ((base + (d+1)/2) % d)

private theorem mark_hits {w base d j : ℕ} (hd : 2 ≤ d) (hdmax : d ≤ 10000)
    (hj : j < w) (hdiv : d ∣ 2*(base+j)+1) : (mark w base d).testBit j = true := by
  have oddAll : Odd (2*(base+j)+1) := ⟨base+j, by omega⟩
  have od := oddAll.of_dvd_nat hdiv
  obtain ⟨t,ht⟩ := od
  have dp : 0 < d := by omega
  have nonEven : d % 2 ≠ 0 := by omega
  have divides : d ∣ base + (d+1)/2 + j := by
    have cop : d.Coprime 2 := Nat.coprime_two_right.mpr ⟨t,ht⟩
    apply cop.dvd_of_dvd_mul_left
    have eq : 2*(base+(d+1)/2+j) = (2*(base+j)+1) + d := by omega
    rw [eq]
    exact dvd_add hdiv dvd_rfl
  simp only [mark, if_neg nonEven, Nat.testBit_shiftRight]
  apply spacing_hits
  · apply Nat.modEq_zero_iff_dvd.mp
    exact ((Nat.mod_modEq (base+(d+1)/2) d).add_right j).trans
      (Nat.modEq_zero_iff_dvd.mpr divides)
  · rw [Nat.log2_eq_log_two]
    have powBound := Nat.lt_pow_succ_log_self (by decide : 1 < 2) ((w+10000)/d)
    have long := (Nat.div_lt_iff_lt_mul dp).mp powBound
    have rem := Nat.mod_lt (base+(d+1)/2) dp
    omega

def compositeBits (w base : ℕ) : List ℕ → ℕ
  | [] => 0
  | d::ds => mark w base d ||| compositeBits w base ds

private theorem composite_member {w base j d : ℕ} {ds : List ℕ} (h : d ∈ ds)
    (hit : (mark w base d).testBit j = true) : (compositeBits w base ds).testBit j = true := by
  induction ds with
  | nil => contradiction
  | cons t ts ih =>
    simp only [List.mem_cons] at h
    simp only [compositeBits, Nat.testBit_or, Bool.or_eq_true]
    rcases h with rfl | h
    · exact Or.inl hit
    · exact Or.inr (ih h)

def primeMask (w base : ℕ) (ds : List ℕ) : ℕ :=
  let allOnes := 2^w-1
  allOnes ^^^ ((compositeBits w base ds) &&& allOnes)

theorem primeMask_sound {w base j : ℕ} {ds : List ℕ}
    (hc : ∀ d : ℕ, 2 ≤ d → d ≤ 10000 → ∃ p ∈ ds, 2 ≤ p ∧ p ∣ d)
    (h2 : 2 ≤ 2*(base+j)+1) (htop : 2*(base+j)+1 < 100000000) (hw : j < w)
    (bit : (primeMask w base ds).testBit j = true) : (2*(base+j)+1).Prime := by
  apply Nat.prime_def_le_sqrt.mpr
  refine ⟨h2, ?_⟩
  intro d hd bound dv
  have small : (2*(base+j)+1).sqrt < 10000 := Nat.sqrt_lt.mpr htop
  obtain ⟨p,hp,h2p,hpd⟩ := hc d hd (by omega)
  have pd : p ≤ d := Nat.le_of_dvd (by omega) hpd
  have notPrime := composite_member hp (mark_hits h2p (by omega) hw (hpd.trans dv))
  simp [primeMask, Nat.testBit_xor, hw, notPrime] at bit

private structure Layers where
  b1 : ℕ
  b2 : ℕ
  b3 : ℕ
  b4 : ℕ
  b5 : ℕ
  b6 : ℕ

private def layer (v : Layers) : ℕ → ℕ
  | 1 => v.b1
  | 2 => v.b2
  | 3 => v.b3
  | 4 => v.b4
  | 5 => v.b5
  | 6 => v.b6
  | _ => 0

private def insertRow (x : ℕ) (v : Layers) : Layers :=
  ⟨v.b1 ||| x, v.b2 ||| (x &&& v.b1), v.b3 ||| (x &&& v.b2), v.b4 ||| (x &&& v.b3),
    v.b5 ||| (x &&& v.b4), v.b6 ||| (x &&& v.b5)⟩

private def layers (row : ℕ → ℕ) : List ℕ → Layers
  | [] => ⟨0,0,0,0,0,0⟩
  | p :: ps => insertRow (row p) (layers row ps)

private theorem succ_layer (v : Layers) (x k : ℕ) (hl : 1 ≤ k) (hh : k ≤ 5) :
    layer (insertRow x v) (k+1) = layer v (k+1) ||| (x &&& layer v k) := by
  interval_cases k <;> rfl

private theorem layers_sound (row : ℕ → ℕ) (ps : List ℕ) (j k : ℕ) (hk : 1 ≤ k) (hk6 : k ≤ 6)
    (h : (layer (layers row ps) k).testBit j = true) :
    k ≤ ps.countP (fun p => (row p).testBit j) := by
  induction ps generalizing k with
  | nil => interval_cases k <;> simp [layer,layers] at h
  | cons p ps ih =>
    cases k with
    | zero => omega
    | succ k =>
      by_cases h0 : k=0
      · subst k
        change ((layer (layers row ps) 1) ||| row p).testBit j = true at h
        simp only [Nat.testBit_or, Bool.or_eq_true] at h
        rw [List.countP_cons]
        rcases h with hl | hr
        · have := ih 1 (by decide) (by decide) hl
          split <;> omega
        · simp [hr]
      · rw [layers, succ_layer _ _ k (by omega) (by omega)] at h
        simp only [Nat.testBit_or, Nat.testBit_and, Bool.or_eq_true, Bool.and_eq_true] at h
        rw [List.countP_cons]
        rcases h with hl | ⟨hr,hl⟩
        · have := ih (k+1) (by omega) hk6 hl
          split <;> omega
        · have := ih k (by omega) (by omega) hl
          simp [hr]
          omega



def forceNat {α : Type} (v : ℕ) (k : ℕ → α) : α :=
  match v with | 0 => k 0 | n+1 => k (n+1)

private theorem forceNat_eq {α : Type} (v : ℕ) (k : ℕ → α) : forceNat v k = k v := by
  cases v <;> rfl

def window (lo hi : ℕ) := wipeLow (2^hi-1) lo

def tileCheck (w base lo hi : ℕ) (ds ps : List ℕ) : Bool :=
  forceNat (primeMask w base ds) fun bits =>
    let output := (layers (fun p => bits <<< ((p+1)/2)) ps).b6
    let wanted := window lo hi
    decide (output &&& wanted = wanted)

theorem tile_sound {w base lo hi j : ℕ} {ds ps : List ℕ}
    (divs_ok : ∀ d : ℕ, 2 ≤ d → d ≤ 10000 → ∃ p ∈ ds, 2 ≤ p ∧ p ∣ d)
    (primes_ok : ∀ p ∈ ps, 3 ≤ p ∧ p ≤ 2137 ∧ p.Prime) (nodup : ps.Nodup)
    (chk : tileCheck w base lo hi ds ps = true) (hlo : lo ≤ j) (hhi : j < hi)
    (hw : j < w) (hb : 2137 ≤ base) (htop : 2*(base+j) < 100000000) :
    6 ≤ ((Finset.Icc 3 2137).filter
      (fun p => p < 2*(base+j)-p ∧ p.Prime ∧ (2*(base+j)-p).Prime)).card := by
  let bits := primeMask w base ds
  let f := fun (p : ℕ) => bits <<< ((p+1)/2)
  let has := fun p => (f p).testBit j
  rw [tileCheck, forceNat_eq] at chk
  have whole := congrArg (fun v : ℕ => v.testBit j) (of_decide_eq_true chk)
  change ((layers f ps).b6 &&& window lo hi).testBit j = (window lo hi).testBit j at whole
  have inwin : (window lo hi).testBit j = true := by simp [window,wipeLow_bit,hlo,hhi]
  simp only [Nat.testBit_and,inwin,Bool.and_true] at whole
  have count : 6 ≤ ps.countP has := layers_sound f ps j 6 (by decide) (by decide) whole
  rw [List.countP_eq_length_filter, ← List.toFinset_card_of_nodup (nodup.filter has)] at count
  apply count.trans (Finset.card_le_card ?_)
  intro p hp
  obtain ⟨hmem, hit⟩ := List.mem_filter.mp (List.mem_toFinset.mp hp)
  obtain ⟨h3,hmax,prime⟩ := primes_ok p hmem
  have oddP : Odd p := prime.odd_of_ne_two (by omega)
  obtain ⟨u,hu⟩ := oddP
  change (bits <<< ((p+1)/2)).testBit j = true at hit
  simp only [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq] at hit
  obtain ⟨hshift, primeBit⟩ := hit
  have eq : 2*(base+j)-p = 2*(base+(j-(p+1)/2))+1 := by omega
  refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨h3,hmax⟩,by omega,prime,?_⟩
  rw [eq]
  apply primeMask_sound divs_ok (by omega) (by omega) (by omega) primeBit

end SixOdd




namespace SixGoldbachData





set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
private def divisors0 : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
private def divisors1 : List ℕ := [313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599, 601, 607, 613, 617, 619, 631, 641, 643, 647, 653, 659, 661, 673, 677, 683, 691, 701, 709, 719]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
private def divisors2 : List ℕ := [727, 733, 739, 743, 751, 757, 761, 769, 773, 787, 797, 809, 811, 821, 823, 827, 829, 839, 853, 857, 859, 863, 877, 881, 883, 887, 907, 911, 919, 929, 937, 941, 947, 953, 967, 971, 977, 983, 991, 997, 1009, 1013, 1019, 1021, 1031, 1033, 1039, 1049, 1051, 1061, 1063, 1069, 1087, 1091, 1093, 1097, 1103, 1109, 1117, 1123, 1129, 1151, 1153, 1163]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
private def divisors3 : List ℕ := [1171, 1181, 1187, 1193, 1201, 1213, 1217, 1223, 1229, 1231, 1237, 1249, 1259, 1277, 1279, 1283, 1289, 1291, 1297, 1301, 1303, 1307, 1319, 1321, 1327, 1361, 1367, 1373, 1381, 1399, 1409, 1423, 1427, 1429, 1433, 1439, 1447, 1451, 1453, 1459, 1471, 1481, 1483, 1487, 1489, 1493, 1499, 1511, 1523, 1531, 1543, 1549, 1553, 1559, 1567, 1571, 1579, 1583, 1597, 1601, 1607, 1609, 1613, 1619]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
private def divisors4 : List ℕ := [1621, 1627, 1637, 1657, 1663, 1667, 1669, 1693, 1697, 1699, 1709, 1721, 1723, 1733, 1741, 1747, 1753, 1759, 1777, 1783, 1787, 1789, 1801, 1811, 1823, 1831, 1847, 1861, 1867, 1871, 1873, 1877, 1879, 1889, 1901, 1907, 1913, 1931, 1933, 1949, 1951, 1973, 1979, 1987, 1993, 1997, 1999, 2003, 2011, 2017, 2027, 2029, 2039, 2053, 2063, 2069, 2081, 2083, 2087, 2089, 2099, 2111, 2113, 2129]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
private def divisors5 : List ℕ := [2131, 2137, 2141, 2143, 2153, 2161, 2179, 2203, 2207, 2213, 2221, 2237, 2239, 2243, 2251, 2267, 2269, 2273, 2281, 2287, 2293, 2297, 2309, 2311, 2333, 2339, 2341, 2347, 2351, 2357, 2371, 2377, 2381, 2383, 2389, 2393, 2399, 2411, 2417, 2423, 2437, 2441, 2447, 2459, 2467, 2473, 2477, 2503, 2521, 2531, 2539, 2543, 2549, 2551, 2557, 2579, 2591, 2593, 2609, 2617, 2621, 2633, 2647, 2657]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
private def divisors6 : List ℕ := [2659, 2663, 2671, 2677, 2683, 2687, 2689, 2693, 2699, 2707, 2711, 2713, 2719, 2729, 2731, 2741, 2749, 2753, 2767, 2777, 2789, 2791, 2797, 2801, 2803, 2819, 2833, 2837, 2843, 2851, 2857, 2861, 2879, 2887, 2897, 2903, 2909, 2917, 2927, 2939, 2953, 2957, 2963, 2969, 2971, 2999, 3001, 3011, 3019, 3023, 3037, 3041, 3049, 3061, 3067, 3079, 3083, 3089, 3109, 3119, 3121, 3137, 3163, 3167]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
private def divisors7 : List ℕ := [3169, 3181, 3187, 3191, 3203, 3209, 3217, 3221, 3229, 3251, 3253, 3257, 3259, 3271, 3299, 3301, 3307, 3313, 3319, 3323, 3329, 3331, 3343, 3347, 3359, 3361, 3371, 3373, 3389, 3391, 3407, 3413, 3433, 3449, 3457, 3461, 3463, 3467, 3469, 3491, 3499, 3511, 3517, 3527, 3529, 3533, 3539, 3541, 3547, 3557, 3559, 3571, 3581, 3583, 3593, 3607, 3613, 3617, 3623, 3631, 3637, 3643, 3659, 3671]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
private def divisors8 : List ℕ := [3673, 3677, 3691, 3697, 3701, 3709, 3719, 3727, 3733, 3739, 3761, 3767, 3769, 3779, 3793, 3797, 3803, 3821, 3823, 3833, 3847, 3851, 3853, 3863, 3877, 3881, 3889, 3907, 3911, 3917, 3919, 3923, 3929, 3931, 3943, 3947, 3967, 3989, 4001, 4003, 4007, 4013, 4019, 4021, 4027, 4049, 4051, 4057, 4073, 4079, 4091, 4093, 4099, 4111, 4127, 4129, 4133, 4139, 4153, 4157, 4159, 4177, 4201, 4211]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
private def divisors9 : List ℕ := [4217, 4219, 4229, 4231, 4241, 4243, 4253, 4259, 4261, 4271, 4273, 4283, 4289, 4297, 4327, 4337, 4339, 4349, 4357, 4363, 4373, 4391, 4397, 4409, 4421, 4423, 4441, 4447, 4451, 4457, 4463, 4481, 4483, 4493, 4507, 4513, 4517, 4519, 4523, 4547, 4549, 4561, 4567, 4583, 4591, 4597, 4603, 4621, 4637, 4639, 4643, 4649, 4651, 4657, 4663, 4673, 4679, 4691, 4703, 4721, 4723, 4729, 4733, 4751]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
private def divisors10 : List ℕ := [4759, 4783, 4787, 4789, 4793, 4799, 4801, 4813, 4817, 4831, 4861, 4871, 4877, 4889, 4903, 4909, 4919, 4931, 4933, 4937, 4943, 4951, 4957, 4967, 4969, 4973, 4987, 4993, 4999, 5003, 5009, 5011, 5021, 5023, 5039, 5051, 5059, 5077, 5081, 5087, 5099, 5101, 5107, 5113, 5119, 5147, 5153, 5167, 5171, 5179, 5189, 5197, 5209, 5227, 5231, 5233, 5237, 5261, 5273, 5279, 5281, 5297, 5303, 5309]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
private def divisors11 : List ℕ := [5323, 5333, 5347, 5351, 5381, 5387, 5393, 5399, 5407, 5413, 5417, 5419, 5431, 5437, 5441, 5443, 5449, 5471, 5477, 5479, 5483, 5501, 5503, 5507, 5519, 5521, 5527, 5531, 5557, 5563, 5569, 5573, 5581, 5591, 5623, 5639, 5641, 5647, 5651, 5653, 5657, 5659, 5669, 5683, 5689, 5693, 5701, 5711, 5717, 5737, 5741, 5743, 5749, 5779, 5783, 5791, 5801, 5807, 5813, 5821, 5827, 5839, 5843, 5849]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
private def divisors12 : List ℕ := [5851, 5857, 5861, 5867, 5869, 5879, 5881, 5897, 5903, 5923, 5927, 5939, 5953, 5981, 5987, 6007, 6011, 6029, 6037, 6043, 6047, 6053, 6067, 6073, 6079, 6089, 6091, 6101, 6113, 6121, 6131, 6133, 6143, 6151, 6163, 6173, 6197, 6199, 6203, 6211, 6217, 6221, 6229, 6247, 6257, 6263, 6269, 6271, 6277, 6287, 6299, 6301, 6311, 6317, 6323, 6329, 6337, 6343, 6353, 6359, 6361, 6367, 6373, 6379]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
private def divisors13 : List ℕ := [6389, 6397, 6421, 6427, 6449, 6451, 6469, 6473, 6481, 6491, 6521, 6529, 6547, 6551, 6553, 6563, 6569, 6571, 6577, 6581, 6599, 6607, 6619, 6637, 6653, 6659, 6661, 6673, 6679, 6689, 6691, 6701, 6703, 6709, 6719, 6733, 6737, 6761, 6763, 6779, 6781, 6791, 6793, 6803, 6823, 6827, 6829, 6833, 6841, 6857, 6863, 6869, 6871, 6883, 6899, 6907, 6911, 6917, 6947, 6949, 6959, 6961, 6967, 6971]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
private def divisors14 : List ℕ := [6977, 6983, 6991, 6997, 7001, 7013, 7019, 7027, 7039, 7043, 7057, 7069, 7079, 7103, 7109, 7121, 7127, 7129, 7151, 7159, 7177, 7187, 7193, 7207, 7211, 7213, 7219, 7229, 7237, 7243, 7247, 7253, 7283, 7297, 7307, 7309, 7321, 7331, 7333, 7349, 7351, 7369, 7393, 7411, 7417, 7433, 7451, 7457, 7459, 7477, 7481, 7487, 7489, 7499, 7507, 7517, 7523, 7529, 7537, 7541, 7547, 7549, 7559, 7561]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
private def divisors15 : List ℕ := [7573, 7577, 7583, 7589, 7591, 7603, 7607, 7621, 7639, 7643, 7649, 7669, 7673, 7681, 7687, 7691, 7699, 7703, 7717, 7723, 7727, 7741, 7753, 7757, 7759, 7789, 7793, 7817, 7823, 7829, 7841, 7853, 7867, 7873, 7877, 7879, 7883, 7901, 7907, 7919, 7927, 7933, 7937, 7949, 7951, 7963, 7993, 8009, 8011, 8017, 8039, 8053, 8059, 8069, 8081, 8087, 8089, 8093, 8101, 8111, 8117, 8123, 8147, 8161]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
private def divisors16 : List ℕ := [8167, 8171, 8179, 8191, 8209, 8219, 8221, 8231, 8233, 8237, 8243, 8263, 8269, 8273, 8287, 8291, 8293, 8297, 8311, 8317, 8329, 8353, 8363, 8369, 8377, 8387, 8389, 8419, 8423, 8429, 8431, 8443, 8447, 8461, 8467, 8501, 8513, 8521, 8527, 8537, 8539, 8543, 8563, 8573, 8581, 8597, 8599, 8609, 8623, 8627, 8629, 8641, 8647, 8663, 8669, 8677, 8681, 8689, 8693, 8699, 8707, 8713, 8719, 8731]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
private def divisors17 : List ℕ := [8737, 8741, 8747, 8753, 8761, 8779, 8783, 8803, 8807, 8819, 8821, 8831, 8837, 8839, 8849, 8861, 8863, 8867, 8887, 8893, 8923, 8929, 8933, 8941, 8951, 8963, 8969, 8971, 8999, 9001, 9007, 9011, 9013, 9029, 9041, 9043, 9049, 9059, 9067, 9091, 9103, 9109, 9127, 9133, 9137, 9151, 9157, 9161, 9173, 9181, 9187, 9199, 9203, 9209, 9221, 9227, 9239, 9241, 9257, 9277, 9281, 9283, 9293, 9311]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
private def divisors18 : List ℕ := [9319, 9323, 9337, 9341, 9343, 9349, 9371, 9377, 9391, 9397, 9403, 9413, 9419, 9421, 9431, 9433, 9437, 9439, 9461, 9463, 9467, 9473, 9479, 9491, 9497, 9511, 9521, 9533, 9539, 9547, 9551, 9587, 9601, 9613, 9619, 9623, 9629, 9631, 9643, 9649, 9661, 9677, 9679, 9689, 9697, 9719, 9721, 9733, 9739, 9743, 9749, 9767, 9769, 9781, 9787, 9791, 9803, 9811, 9817, 9829, 9833, 9839, 9851, 9857]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
private def divisors19 : List ℕ := [9859, 9871, 9883, 9887, 9901, 9907, 9923, 9929, 9931, 9941, 9949, 9967, 9973]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
def divisors : List ℕ := divisors0 ++ divisors1 ++ divisors2 ++ divisors3 ++ divisors4 ++ divisors5 ++ divisors6 ++ divisors7 ++ divisors8 ++ divisors9 ++ divisors10 ++ divisors11 ++ divisors12 ++ divisors13 ++ divisors14 ++ divisors15 ++ divisors16 ++ divisors17 ++ divisors18 ++ divisors19

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
private def small0 : List ℕ := [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
private def small1 : List ℕ := [317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599, 601, 607, 613, 617, 619, 631, 641, 643, 647, 653, 659, 661, 673, 677, 683, 691, 701, 709, 719, 727]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
private def small2 : List ℕ := [733, 739, 743, 751, 757, 761, 769, 773, 787, 797, 809, 811, 821, 823, 827, 829, 839, 853, 857, 859, 863, 877, 881, 883, 887, 907, 911, 919, 929, 937, 941, 947, 953, 967, 971, 977, 983, 991, 997, 1009, 1013, 1019, 1021, 1031, 1033, 1039, 1049, 1051, 1061, 1063, 1069, 1087, 1091, 1093, 1097, 1103, 1109, 1117, 1123, 1129, 1151, 1153, 1163, 1171]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
private def small3 : List ℕ := [1181, 1187, 1193, 1201, 1213, 1217, 1223, 1229, 1231, 1237, 1249, 1259, 1277, 1279, 1283, 1289, 1291, 1297, 1301, 1303, 1307, 1319, 1321, 1327, 1361, 1367, 1373, 1381, 1399, 1409, 1423, 1427, 1429, 1433, 1439, 1447, 1451, 1453, 1459, 1471, 1481, 1483, 1487, 1489, 1493, 1499, 1511, 1523, 1531, 1543, 1549, 1553, 1559, 1567, 1571, 1579, 1583, 1597, 1601, 1607, 1609, 1613, 1619, 1621]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
private def small4 : List ℕ := [1627, 1637, 1657, 1663, 1667, 1669, 1693, 1697, 1699, 1709, 1721, 1723, 1733, 1741, 1747, 1753, 1759, 1777, 1783, 1787, 1789, 1801, 1811, 1823, 1831, 1847, 1861, 1867, 1871, 1873, 1877, 1879, 1889, 1901, 1907, 1913, 1931, 1933, 1949, 1951, 1973, 1979, 1987, 1993, 1997, 1999, 2003, 2011, 2017, 2027, 2029, 2039, 2053, 2063, 2069, 2081, 2083, 2087, 2089, 2099, 2111, 2113, 2129, 2131]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
private def small5 : List ℕ := [2137]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
def small : List ℕ := small0 ++ small1 ++ small2 ++ small3 ++ small4 ++ small5

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
private def productValue : ℕ := 0x1dcf29f2b1860c4bea4dfa821fc7e38f0beed4d59b3408ff58c66bb21b2c758c7f7e2075a5011bd8244e7e056f5a74c244cbbd11a995980395503d3b2f143911e6c9573e8c385322a64ba44059905202ab85661ec426b084b4353d3f9cd3f69d5039256a9e18dd4ee79144d354c0f3552577defab15b11ab1b1b1b2e354d97d433ef6b5b658a6f67093fe0d07594b978c0a3feb900816da9117b72fcf798114365311acba13bd5e3b4b0727bb0b1af41cae11777e2dd1999fda0e9963a42a43566e4e51988673942a699a1d28f910c105b2e8554da9a54a07bc691fc5a5a073dee773d30645958644cc509ba78c6f3ecc4214e6871728f26ba5f9815d57acac2ea80c90ddcb85a7623dcfb9de3f86f52a254fcc35bc590b60d7b7c042fc18d706124b19e9ce36350140758df8781b499fa96fb415fa9bb07d3bb3f9f403bf615a9b872b25648d19cdea9fc929d9f4a56914496d5c8629c969b468e8ac6d196fcfe1286f8877afd579d6aa3a4f8cf056a8158753578a21a49a4af92df820233831b6fe2b14e765c863c0de31f7f9343bc80c8c4a2f0b81c8d1a0f300c3b2cb1e60771d93a6066a3e953afe74c13e2bce8c81a90e26f8c02fd62e97cb6d6aee8368a0160cc430d4f06ad38f72d213b2d0571f6b6d0536de7c96906784213ccc29fd7f66c09518def64216d08aa9233495148ec6aa35d6be8e03dae39a7cbc3fdf18dad8254f0e30c3c6bd950e1348ca870d0892f3307a1ebd0bf5203f1408327e7ac7ef60e9eafb6b06c4049f76028af618d0996c27d24bff070059ea2601751ef26219e6692754d23f8a2689bfc16b49ac73b5cdbc3a7e5b75f0b035b187541f960b0362196b2d4087b8d2dad1210b042abdc00c098274ef91e3061c78af54081c6d619515c68e0f1db37ecdaba44b6a8381014f7b9dd2215c907a2428e85fe558f8a88a4bd8a89ca70398cc1192326717eb51056b18c4e6b1136a5e439e1e160e8138326d57608edae1d3625d80a4f66848b71a7f54c626efd2a725aaa977fb6d597c563901bcb577bca18f7521f96cf30343e46cd0e98f561d17981117223dd110136530b3c1676cf144ad6e70dcf14cc1c5ff8b89978b54d394d77e42d8301415c650c53d7d897488d5364dfdae96a73907dcaa3650b36e75f6932f9b674202ea6a6ab3cc40e883aea56d4dcd31d5ee368da9bca70b27d1b94ede3971c446950bf80e6504a9de7dd826f6d2be7c121910724fbc8ece9633bb916252089ce7201db5ba954623ecdab08ddf5e9950544514254918dc2a49c567b42db698ea7c2494e1b321851eac1618642d5d02d54729393824355f2b44193ff173ebd181ebae4646d033a00ce65fcadaefee0d621ea9af6d0ee374bed57d3c2924b8887008a4d4b04890079044cb932dce5b079845f2d6e9a3ecdc42602d5a25ce9268b32c8541fa322a8d8bf5a76795a72f29b8dd9d34b0c0cee332ac9115831264b59dbbd32a087df61f085f4cfad765341410e11d5bce76a4430a6a789facc1bfb46dc5412e1fad589c491e0ba4be2f295685af2afcd6d8d49f804aa8bb585dc3d34da2f9d5857134567438d0ab4e62f254c40eab21274931344e6d31c608a4060ef2b6da6e0966ff163b5d26f1f69bea023ac2c1607879baddb116e92ea6cd4ff9376b42ff09c3110f8f7893eb5def1e9cfa8e688070c78178fdb719774d00287afb693ac06596162b41a5bec947ebb13fe1f54fa2c8212d73b46ec39987fa5269a2ce5132fc10a42a75c799499c9590503c00939c305f3fa0e744071dfad63e01c66ee82921f91dd0abaa60bb95507ce8b777053578f392b02d4f8bea970907ab229152dc98112840808c16a27140cb2dc9544ea2fc015c6e99c3fe31b76a218932958fff4e35df3590fb4086ce054c212a4c4f521428fc79b877268490dd1b5f833561ecd9b623723d4f30b488bd1908e81cf571484d7e9c28c472c15d8144efe1332c5beb3f5e10d573e8c0fd15ea1fde15f728ff39f92af4c6e56520f5d45cff480f07b430574813a8cab73d8608a962a8b48e71bc6a0059cff41f1438524da8beb07b0ed4e07ab32e3b00f362d2991f6b7db8c6029f07bb62728391310bb906e2feff20b67612c444f1ec641f42477d4f12a3f87042f00262ef637a96c465c1d32951cf44349a794f66395ebcbc46ec40381f8f3a8605741f3c7849d469e51983a9d09e9dca379d7f4105abb2906342d3fbb7b3a68fa4d6db0ff83efac965af7720b7949c3eb52dd2654165f1430955a0f540dc7b79d3dc2112af74004a7a856ee3d854446f3a4d594ec22486745cd1fbc9f4e36827b491bd9452971d780dc37a8590f2efb03619f7df79497aeb8ef8d1d7af0f576758004d9aa573a5d6571a57097741d4e552c46dec2a4ef0660b7471957fc4da8a780ab3e401eeac9e79a4ef2f72098f16129affdd72db08e38af3a2ee0fcca56242b11d5cf8a76bc1b9ac4c518dde57fb8c53680e0099eb459196197104a4d2649ecf35166

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
private theorem product_cert : divisors.prod = productValue := by decide +kernel


set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
private def checkPrime (p : ℕ) : Bool :=
  if p ≤ 10 then decide (p = 2 ∨ p = 3 ∨ p = 5 ∨ p = 7)
  else if p ≤ 100 then decide (p.gcd 3628800 = 1)
  else decide (p ≤ 10000 ∧ p.gcd 93326215443944152681699238856266700490715968264381621468592963895217599993229915608941463976156518286253697920827223758251185210916864000000000000000000000000 = 1)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
private theorem by_trial {p b : ℕ} (h : 2 ≤ p) (top : p < (b+1)^2)
    (cop : p.gcd (Nat.factorial b) = 1) : p.Prime := by
  refine Nat.prime_def_le_sqrt.mpr ⟨h, ?_⟩
  intro d hd hs hdp
  have hsqrt : p.sqrt < b+1 := Nat.sqrt_lt.mpr (by simpa [pow_two] using top)
  have hf : d ∣ Nat.factorial b := Nat.dvd_factorial (by omega) (by omega)
  have hone : d ∣ 1 := cop ▸ Nat.dvd_gcd hdp hf
  have := Nat.le_of_dvd (by decide : 0 < 1) hone
  omega

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
private theorem checkPrime_sound {p : ℕ} (h : checkPrime p = true) : p.Prime := by
  unfold checkPrime at h
  split at h
  · simp only [decide_eq_true_eq] at h
    rcases h with rfl | rfl | rfl | rfl <;> decide
  · split at h
    · exact by_trial (b:=10) (by omega) (by norm_num; omega) (of_decide_eq_true h)
    · obtain ⟨hp,g⟩ := of_decide_eq_true h
      exact by_trial (b:=100) (by omega) (by norm_num; omega) g

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
private theorem allDivisors : divisors.all checkPrime = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
private theorem smallCertified : small.all (fun p => decide (3 ≤ p ∧ p ≤ 2137) && checkPrime p) = true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem small_sound (p : ℕ) (hp : p ∈ small) : 3 ≤ p ∧ p ≤ 2137 ∧ p.Prime := by
  have hc := List.all_eq_true.mp smallCertified p hp
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
  exact ⟨hc.1.1,hc.1.2,checkPrime_sound hc.2⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem small_nodup : small.Nodup := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
private def hit (n : ℕ) : Bool := decide (n < 2 ∨ 10000 < n ∨ n.gcd productValue ≠ 1)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
private def tile (base : ℕ) : Bool := (List.range 256).all (fun i => hit (base*256+i))


set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
private theorem hit0 : tile 0 = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
private theorem hit1 : tile 1 = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
private theorem hit2 : tile 2 = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
private theorem hit3 : tile 3 = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
private theorem hit4 : tile 4 = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
private theorem hit5 : tile 5 = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
private theorem hit6 : tile 6 = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
private theorem hit7 : tile 7 = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
private theorem hit8 : tile 8 = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
private theorem hit9 : tile 9 = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
private theorem hit10 : tile 10 = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
private theorem hit11 : tile 11 = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
private theorem hit12 : tile 12 = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
private theorem hit13 : tile 13 = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
private theorem hit14 : tile 14 = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
private theorem hit15 : tile 15 = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
private theorem hit16 : tile 16 = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
private theorem hit17 : tile 17 = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
private theorem hit18 : tile 18 = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
private theorem hit19 : tile 19 = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
private theorem hit20 : tile 20 = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
private theorem hit21 : tile 21 = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
private theorem hit22 : tile 22 = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
private theorem hit23 : tile 23 = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
private theorem hit24 : tile 24 = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
private theorem hit25 : tile 25 = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
private theorem hit26 : tile 26 = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
private theorem hit27 : tile 27 = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
private theorem hit28 : tile 28 = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
private theorem hit29 : tile 29 = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
private theorem hit30 : tile 30 = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
private theorem hit31 : tile 31 = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
private theorem hit32 : tile 32 = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
private theorem hit33 : tile 33 = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
private theorem hit34 : tile 34 = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
private theorem hit35 : tile 35 = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
private theorem hit36 : tile 36 = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
private theorem hit37 : tile 37 = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
private theorem hit38 : tile 38 = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
private theorem hit39 : tile 39 = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
private theorem tile_all {b : ℕ} (hb : b < 40) : tile b = true := by
  interval_cases b
  · exact hit0
  · exact hit1
  · exact hit2
  · exact hit3
  · exact hit4
  · exact hit5
  · exact hit6
  · exact hit7
  · exact hit8
  · exact hit9
  · exact hit10
  · exact hit11
  · exact hit12
  · exact hit13
  · exact hit14
  · exact hit15
  · exact hit16
  · exact hit17
  · exact hit18
  · exact hit19
  · exact hit20
  · exact hit21
  · exact hit22
  · exact hit23
  · exact hit24
  · exact hit25
  · exact hit26
  · exact hit27
  · exact hit28
  · exact hit29
  · exact hit30
  · exact hit31
  · exact hit32
  · exact hit33
  · exact hit34
  · exact hit35
  · exact hit36
  · exact hit37
  · exact hit38
  · exact hit39


set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
private theorem divisor_in_product (q : ℕ) (hq : q.Prime) (xs : List ℕ) (h : q ∣ xs.prod) :
    ∃ p ∈ xs, q ∣ p := by
  induction xs with
  | nil => exact False.elim (hq.not_dvd_one (by simpa using h))
  | cons p ps ih =>
    rcases hq.dvd_mul.mp (by simpa using h) with h1 | h2
    · exact ⟨p, by simp, h1⟩
    · obtain ⟨a,ha,hd⟩ := ih h2
      exact ⟨a, by simp [ha], hd⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem divs_ok (d : ℕ) (hd : 2 ≤ d) (ht : d ≤ 10000) :
    ∃ p ∈ divisors, 2 ≤ p ∧ p ∣ d := by
  let q := d.minFac
  have hq : q.Prime := Nat.minFac_prime (by omega)
  have hle : q ≤ d := Nat.minFac_le (by omega)
  have hblock := tile_all (b:=q/256) (by omega)
  have h := List.all_eq_true.mp hblock (q%256) (List.mem_range.mpr (Nat.mod_lt _ (by decide)))
  change hit (q/256*256+q%256) = true at h
  rw [show q/256*256+q%256=q by omega] at h
  have hn := ((of_decide_eq_true h).resolve_left (by have := hq.two_le; omega)).resolve_left (by omega)
  have hdiv : q ∣ divisors.prod := by
    rw [product_cert]
    exact Classical.byContradiction (fun hh => hn ((hq.coprime_iff_not_dvd).mpr hh))
  obtain ⟨p,hp,hqp⟩ := divisor_in_product q hq divisors hdiv
  have hh := checkPrime_sound (List.all_eq_true.mp allDivisors p hp)
  have he : q = p := (Nat.dvd_prime hh).mp hqp |>.resolve_left hq.ne_one
  exact ⟨p, hp, hh.two_le, he ▸ Nat.minFac_dvd d⟩

end SixGoldbachData



namespace HighGoldbachRange
def blockBase (b : ℕ) := 48901 + b * 262144
def blockHigh (b : ℕ) := min 263244 (50000000 - blockBase b)
def blockTest (ds ps : List ℕ) (b : ℕ) :=
  SixOdd.tileCheck 263244 (blockBase b) 1100 (blockHigh b) ds ps

theorem sufficient {ds ps : List ℕ}
    (divs_ok : ∀ d : ℕ, 2 ≤ d → d ≤ 10000 → ∃ p ∈ ds, 2 ≤ p ∧ p ∣ d)
    (primes_ok : ∀ p ∈ ps, 3 ≤ p ∧ p ≤ 2137 ∧ p.Prime) (nodup : ps.Nodup)
    (blocks : ∀ b < 191, blockTest ds ps b = true) :
    OMA.R_oeis_a352305_R2_H1_R1.H2 := by
  intro n lo hi he
  obtain ⟨k, hk⟩ := he
  let b := (k-50001)/262144
  let j := k-blockBase b
  have hwhole : n = 2*(blockBase b+j) := by dsimp [j,b,blockBase]; omega
  have hcount : b < 191 := by dsimp [b]; omega
  have hlow : 1100 ≤ j := by dsimp [j,b,blockBase]; omega
  have hwidth : j < 263244 := by dsimp [j,b,blockBase]; omega
  have hhigh : j < blockHigh b := by dsimp [j,b,blockBase,blockHigh]; omega
  have hbase : 2137 ≤ blockBase b := by dsimp [blockBase]; omega
  have htop : 2*(blockBase b+j) < 100000000 := hwhole ▸ hi
  have hpairs := SixOdd.tile_sound divs_ok primes_ok nodup (blocks b hcount)
    hlow hhigh hwidth hbase htop
  rw [← hwhole] at hpairs
  apply hpairs.trans (Finset.card_le_card ?_)
  intro p hp
  obtain ⟨hm,hw⟩ := Finset.mem_filter.mp hp
  obtain ⟨hl,hh⟩ := Finset.mem_Icc.mp hm
  exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hl, by omega⟩,hw⟩
end HighGoldbachRange


namespace GoldbachCertificate

open HighGoldbachRange SixGoldbachData

set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
private theorem tile0 : blockTest divisors small 0 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
private theorem tile1 : blockTest divisors small 1 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
private theorem tile2 : blockTest divisors small 2 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
private theorem tile3 : blockTest divisors small 3 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
private theorem tile4 : blockTest divisors small 4 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
private theorem tile5 : blockTest divisors small 5 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
private theorem tile6 : blockTest divisors small 6 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
private theorem tile7 : blockTest divisors small 7 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
private theorem tile8 : blockTest divisors small 8 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
private theorem tile9 : blockTest divisors small 9 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
private theorem tile10 : blockTest divisors small 10 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
private theorem tile11 : blockTest divisors small 11 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
private theorem tile12 : blockTest divisors small 12 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
private theorem tile13 : blockTest divisors small 13 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
private theorem tile14 : blockTest divisors small 14 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
private theorem tile15 : blockTest divisors small 15 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
private theorem tile16 : blockTest divisors small 16 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
private theorem tile17 : blockTest divisors small 17 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
private theorem tile18 : blockTest divisors small 18 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
private theorem tile19 : blockTest divisors small 19 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
private theorem tile20 : blockTest divisors small 20 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
private theorem tile21 : blockTest divisors small 21 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
private theorem tile22 : blockTest divisors small 22 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
private theorem tile23 : blockTest divisors small 23 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
private theorem tile24 : blockTest divisors small 24 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
private theorem tile25 : blockTest divisors small 25 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
private theorem tile26 : blockTest divisors small 26 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
private theorem tile27 : blockTest divisors small 27 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
private theorem tile28 : blockTest divisors small 28 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
private theorem tile29 : blockTest divisors small 29 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
private theorem tile30 : blockTest divisors small 30 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
private theorem tile31 : blockTest divisors small 31 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
private theorem tile32 : blockTest divisors small 32 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
private theorem tile33 : blockTest divisors small 33 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
private theorem tile34 : blockTest divisors small 34 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
private theorem tile35 : blockTest divisors small 35 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
private theorem tile36 : blockTest divisors small 36 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
private theorem tile37 : blockTest divisors small 37 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
private theorem tile38 : blockTest divisors small 38 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
private theorem tile39 : blockTest divisors small 39 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
private theorem tile40 : blockTest divisors small 40 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
private theorem tile41 : blockTest divisors small 41 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
private theorem tile42 : blockTest divisors small 42 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
private theorem tile43 : blockTest divisors small 43 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
private theorem tile44 : blockTest divisors small 44 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
private theorem tile45 : blockTest divisors small 45 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
private theorem tile46 : blockTest divisors small 46 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
private theorem tile47 : blockTest divisors small 47 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
private theorem tile48 : blockTest divisors small 48 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
private theorem tile49 : blockTest divisors small 49 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
private theorem tile50 : blockTest divisors small 50 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
private theorem tile51 : blockTest divisors small 51 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
private theorem tile52 : blockTest divisors small 52 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
private theorem tile53 : blockTest divisors small 53 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
private theorem tile54 : blockTest divisors small 54 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
private theorem tile55 : blockTest divisors small 55 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
private theorem tile56 : blockTest divisors small 56 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
private theorem tile57 : blockTest divisors small 57 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
private theorem tile58 : blockTest divisors small 58 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
private theorem tile59 : blockTest divisors small 59 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
private theorem tile60 : blockTest divisors small 60 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
private theorem tile61 : blockTest divisors small 61 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
private theorem tile62 : blockTest divisors small 62 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
private theorem tile63 : blockTest divisors small 63 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
private theorem tile64 : blockTest divisors small 64 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
private theorem tile65 : blockTest divisors small 65 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
private theorem tile66 : blockTest divisors small 66 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
private theorem tile67 : blockTest divisors small 67 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
private theorem tile68 : blockTest divisors small 68 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
private theorem tile69 : blockTest divisors small 69 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
private theorem tile70 : blockTest divisors small 70 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
private theorem tile71 : blockTest divisors small 71 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
private theorem tile72 : blockTest divisors small 72 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
private theorem tile73 : blockTest divisors small 73 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
private theorem tile74 : blockTest divisors small 74 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
private theorem tile75 : blockTest divisors small 75 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
private theorem tile76 : blockTest divisors small 76 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
private theorem tile77 : blockTest divisors small 77 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
private theorem tile78 : blockTest divisors small 78 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
private theorem tile79 : blockTest divisors small 79 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
private theorem tile80 : blockTest divisors small 80 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
private theorem tile81 : blockTest divisors small 81 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
private theorem tile82 : blockTest divisors small 82 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
private theorem tile83 : blockTest divisors small 83 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
private theorem tile84 : blockTest divisors small 84 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
private theorem tile85 : blockTest divisors small 85 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
private theorem tile86 : blockTest divisors small 86 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
private theorem tile87 : blockTest divisors small 87 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
private theorem tile88 : blockTest divisors small 88 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
private theorem tile89 : blockTest divisors small 89 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
private theorem tile90 : blockTest divisors small 90 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
private theorem tile91 : blockTest divisors small 91 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
private theorem tile92 : blockTest divisors small 92 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
private theorem tile93 : blockTest divisors small 93 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
private theorem tile94 : blockTest divisors small 94 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
private theorem tile95 : blockTest divisors small 95 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
private theorem tile96 : blockTest divisors small 96 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
private theorem tile97 : blockTest divisors small 97 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
private theorem tile98 : blockTest divisors small 98 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
private theorem tile99 : blockTest divisors small 99 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
private theorem tile100 : blockTest divisors small 100 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
private theorem tile101 : blockTest divisors small 101 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
private theorem tile102 : blockTest divisors small 102 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
private theorem tile103 : blockTest divisors small 103 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
private theorem tile104 : blockTest divisors small 104 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
private theorem tile105 : blockTest divisors small 105 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
private theorem tile106 : blockTest divisors small 106 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
private theorem tile107 : blockTest divisors small 107 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
private theorem tile108 : blockTest divisors small 108 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
private theorem tile109 : blockTest divisors small 109 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
private theorem tile110 : blockTest divisors small 110 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
private theorem tile111 : blockTest divisors small 111 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
private theorem tile112 : blockTest divisors small 112 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
private theorem tile113 : blockTest divisors small 113 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
private theorem tile114 : blockTest divisors small 114 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
private theorem tile115 : blockTest divisors small 115 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
private theorem tile116 : blockTest divisors small 116 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
private theorem tile117 : blockTest divisors small 117 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
private theorem tile118 : blockTest divisors small 118 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
private theorem tile119 : blockTest divisors small 119 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
private theorem tile120 : blockTest divisors small 120 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
private theorem tile121 : blockTest divisors small 121 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
private theorem tile122 : blockTest divisors small 122 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
private theorem tile123 : blockTest divisors small 123 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
private theorem tile124 : blockTest divisors small 124 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
private theorem tile125 : blockTest divisors small 125 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
private theorem tile126 : blockTest divisors small 126 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
private theorem tile127 : blockTest divisors small 127 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
private theorem tile128 : blockTest divisors small 128 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
private theorem tile129 : blockTest divisors small 129 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
private theorem tile130 : blockTest divisors small 130 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
private theorem tile131 : blockTest divisors small 131 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
private theorem tile132 : blockTest divisors small 132 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
private theorem tile133 : blockTest divisors small 133 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
private theorem tile134 : blockTest divisors small 134 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
private theorem tile135 : blockTest divisors small 135 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
private theorem tile136 : blockTest divisors small 136 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
private theorem tile137 : blockTest divisors small 137 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
private theorem tile138 : blockTest divisors small 138 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
private theorem tile139 : blockTest divisors small 139 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
private theorem tile140 : blockTest divisors small 140 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
private theorem tile141 : blockTest divisors small 141 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
private theorem tile142 : blockTest divisors small 142 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
private theorem tile143 : blockTest divisors small 143 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
private theorem tile144 : blockTest divisors small 144 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
private theorem tile145 : blockTest divisors small 145 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
private theorem tile146 : blockTest divisors small 146 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
private theorem tile147 : blockTest divisors small 147 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
private theorem tile148 : blockTest divisors small 148 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
private theorem tile149 : blockTest divisors small 149 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
private theorem tile150 : blockTest divisors small 150 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
private theorem tile151 : blockTest divisors small 151 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
private theorem tile152 : blockTest divisors small 152 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
private theorem tile153 : blockTest divisors small 153 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
private theorem tile154 : blockTest divisors small 154 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
private theorem tile155 : blockTest divisors small 155 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
private theorem tile156 : blockTest divisors small 156 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
private theorem tile157 : blockTest divisors small 157 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
private theorem tile158 : blockTest divisors small 158 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
private theorem tile159 : blockTest divisors small 159 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
private theorem tile160 : blockTest divisors small 160 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
private theorem tile161 : blockTest divisors small 161 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
private theorem tile162 : blockTest divisors small 162 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
private theorem tile163 : blockTest divisors small 163 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
private theorem tile164 : blockTest divisors small 164 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
private theorem tile165 : blockTest divisors small 165 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
private theorem tile166 : blockTest divisors small 166 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
private theorem tile167 : blockTest divisors small 167 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
private theorem tile168 : blockTest divisors small 168 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
private theorem tile169 : blockTest divisors small 169 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
private theorem tile170 : blockTest divisors small 170 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
private theorem tile171 : blockTest divisors small 171 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
private theorem tile172 : blockTest divisors small 172 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
private theorem tile173 : blockTest divisors small 173 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
private theorem tile174 : blockTest divisors small 174 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
private theorem tile175 : blockTest divisors small 175 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
private theorem tile176 : blockTest divisors small 176 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
private theorem tile177 : blockTest divisors small 177 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
private theorem tile178 : blockTest divisors small 178 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
private theorem tile179 : blockTest divisors small 179 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
private theorem tile180 : blockTest divisors small 180 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
private theorem tile181 : blockTest divisors small 181 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
private theorem tile182 : blockTest divisors small 182 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
private theorem tile183 : blockTest divisors small 183 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
private theorem tile184 : blockTest divisors small 184 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
private theorem tile185 : blockTest divisors small 185 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
private theorem tile186 : blockTest divisors small 186 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
private theorem tile187 : blockTest divisors small 187 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
private theorem tile188 : blockTest divisors small 188 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
private theorem tile189 : blockTest divisors small 189 = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
private theorem tile190 : blockTest divisors small 190 = true := by decide +kernel

private theorem band0 (b : ℕ) (hl : 0 ≤ b) (hu : b < 16) : blockTest divisors small b = true := by
  interval_cases b
  · exact tile0
  · exact tile1
  · exact tile2
  · exact tile3
  · exact tile4
  · exact tile5
  · exact tile6
  · exact tile7
  · exact tile8
  · exact tile9
  · exact tile10
  · exact tile11
  · exact tile12
  · exact tile13
  · exact tile14
  · exact tile15

private theorem band16 (b : ℕ) (hl : 16 ≤ b) (hu : b < 32) : blockTest divisors small b = true := by
  interval_cases b
  · exact tile16
  · exact tile17
  · exact tile18
  · exact tile19
  · exact tile20
  · exact tile21
  · exact tile22
  · exact tile23
  · exact tile24
  · exact tile25
  · exact tile26
  · exact tile27
  · exact tile28
  · exact tile29
  · exact tile30
  · exact tile31

private theorem band32 (b : ℕ) (hl : 32 ≤ b) (hu : b < 48) : blockTest divisors small b = true := by
  interval_cases b
  · exact tile32
  · exact tile33
  · exact tile34
  · exact tile35
  · exact tile36
  · exact tile37
  · exact tile38
  · exact tile39
  · exact tile40
  · exact tile41
  · exact tile42
  · exact tile43
  · exact tile44
  · exact tile45
  · exact tile46
  · exact tile47

private theorem band48 (b : ℕ) (hl : 48 ≤ b) (hu : b < 64) : blockTest divisors small b = true := by
  interval_cases b
  · exact tile48
  · exact tile49
  · exact tile50
  · exact tile51
  · exact tile52
  · exact tile53
  · exact tile54
  · exact tile55
  · exact tile56
  · exact tile57
  · exact tile58
  · exact tile59
  · exact tile60
  · exact tile61
  · exact tile62
  · exact tile63

private theorem band64 (b : ℕ) (hl : 64 ≤ b) (hu : b < 80) : blockTest divisors small b = true := by
  interval_cases b
  · exact tile64
  · exact tile65
  · exact tile66
  · exact tile67
  · exact tile68
  · exact tile69
  · exact tile70
  · exact tile71
  · exact tile72
  · exact tile73
  · exact tile74
  · exact tile75
  · exact tile76
  · exact tile77
  · exact tile78
  · exact tile79

private theorem band80 (b : ℕ) (hl : 80 ≤ b) (hu : b < 96) : blockTest divisors small b = true := by
  interval_cases b
  · exact tile80
  · exact tile81
  · exact tile82
  · exact tile83
  · exact tile84
  · exact tile85
  · exact tile86
  · exact tile87
  · exact tile88
  · exact tile89
  · exact tile90
  · exact tile91
  · exact tile92
  · exact tile93
  · exact tile94
  · exact tile95

private theorem band96 (b : ℕ) (hl : 96 ≤ b) (hu : b < 112) : blockTest divisors small b = true := by
  interval_cases b
  · exact tile96
  · exact tile97
  · exact tile98
  · exact tile99
  · exact tile100
  · exact tile101
  · exact tile102
  · exact tile103
  · exact tile104
  · exact tile105
  · exact tile106
  · exact tile107
  · exact tile108
  · exact tile109
  · exact tile110
  · exact tile111

private theorem band112 (b : ℕ) (hl : 112 ≤ b) (hu : b < 128) : blockTest divisors small b = true := by
  interval_cases b
  · exact tile112
  · exact tile113
  · exact tile114
  · exact tile115
  · exact tile116
  · exact tile117
  · exact tile118
  · exact tile119
  · exact tile120
  · exact tile121
  · exact tile122
  · exact tile123
  · exact tile124
  · exact tile125
  · exact tile126
  · exact tile127

private theorem band128 (b : ℕ) (hl : 128 ≤ b) (hu : b < 144) : blockTest divisors small b = true := by
  interval_cases b
  · exact tile128
  · exact tile129
  · exact tile130
  · exact tile131
  · exact tile132
  · exact tile133
  · exact tile134
  · exact tile135
  · exact tile136
  · exact tile137
  · exact tile138
  · exact tile139
  · exact tile140
  · exact tile141
  · exact tile142
  · exact tile143

private theorem band144 (b : ℕ) (hl : 144 ≤ b) (hu : b < 160) : blockTest divisors small b = true := by
  interval_cases b
  · exact tile144
  · exact tile145
  · exact tile146
  · exact tile147
  · exact tile148
  · exact tile149
  · exact tile150
  · exact tile151
  · exact tile152
  · exact tile153
  · exact tile154
  · exact tile155
  · exact tile156
  · exact tile157
  · exact tile158
  · exact tile159

private theorem band160 (b : ℕ) (hl : 160 ≤ b) (hu : b < 176) : blockTest divisors small b = true := by
  interval_cases b
  · exact tile160
  · exact tile161
  · exact tile162
  · exact tile163
  · exact tile164
  · exact tile165
  · exact tile166
  · exact tile167
  · exact tile168
  · exact tile169
  · exact tile170
  · exact tile171
  · exact tile172
  · exact tile173
  · exact tile174
  · exact tile175

private theorem band176 (b : ℕ) (hl : 176 ≤ b) (hu : b < 191) : blockTest divisors small b = true := by
  interval_cases b
  · exact tile176
  · exact tile177
  · exact tile178
  · exact tile179
  · exact tile180
  · exact tile181
  · exact tile182
  · exact tile183
  · exact tile184
  · exact tile185
  · exact tile186
  · exact tile187
  · exact tile188
  · exact tile189
  · exact tile190

private theorem certified (b : ℕ) (h : b < 191) : blockTest divisors small b = true := by
  by_cases hi16 : b < 16
  · exact band0 b (by omega) hi16
  by_cases hi32 : b < 32
  · exact band16 b (by omega) hi32
  by_cases hi48 : b < 48
  · exact band32 b (by omega) hi48
  by_cases hi64 : b < 64
  · exact band48 b (by omega) hi64
  by_cases hi80 : b < 80
  · exact band64 b (by omega) hi80
  by_cases hi96 : b < 96
  · exact band80 b (by omega) hi96
  by_cases hi112 : b < 112
  · exact band96 b (by omega) hi112
  by_cases hi128 : b < 128
  · exact band112 b (by omega) hi128
  by_cases hi144 : b < 144
  · exact band128 b (by omega) hi144
  by_cases hi160 : b < 160
  · exact band144 b (by omega) hi160
  by_cases hi176 : b < 176
  · exact band160 b (by omega) hi176
  exact band176 b (by omega) h

theorem bound : OMA.R_oeis_a352305_R2_H1_R1.H2 :=
  sufficient divs_ok small_sound small_nodup certified

end GoldbachCertificate

theorem OMA.solution : OMA.R_oeis_a352305_R2_H1_R1.H2 := GoldbachCertificate.bound
