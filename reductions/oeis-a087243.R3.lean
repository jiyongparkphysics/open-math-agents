import OMAStatements.S_oeis_a087243

/-!
# Even differences of two primes

Every positive even shift through 100,000,000 has a prime translate by an
odd prime at most 1,117. The finite certificate sieves odd numbers and checks
the union of their shifted prime masks. The least translating primes at shifts
55,076,404 and 916,861,118 are exactly 1,117 and 1,481 respectively.
The odd-index sieve adapts the earlier
A352305 certificate from
https://github.com/lefttosolve2/open-math-agents/pull/249589
and its predecessor https://github.com/lefttosolve2/open-math-agents/pull/183381.

For any odd q and positive modulus m, there are arbitrarily large even n in
the residue class t with q+n prime exactly when q+t is coprime to m. Each
class with even representative admits arbitrarily large primes q of this kind.
Within each such class the least translating prime is unbounded among the
represented shifts. For any B a fixed prime q>B works for arbitrarily large
even n in the class while n+2 through n+B are all composite.
In particular every positive even shift has a
representable odd multiple. Descent among those multiples suffices after
the remaining finite band through a billion.
-/

namespace MailletProgressions

/-- For an odd offset `q`, coprimality exactly characterizes the arithmetic
progressions containing arbitrarily large even `n` with `q + n` prime. -/
theorem fixed_prime_criterion (q m t : ℕ) (hq : Odd q) (hm : 0 < m) :
    (∀ L : ℕ, ∃ n : ℕ, L < n ∧ Even n ∧ n ≡ t [MOD m] ∧ (q+n).Prime) ↔
    (q+t).Coprime m := by
  constructor
  · intro h
    obtain ⟨n, hn, _, hnt, hprime⟩ := h m
    have hc := Nat.coprime_of_lt_prime (by omega : m ≠ 0) (by omega : m < q+n) hprime
    have he : (q+n)%m = (q+t)%m := hnt.add_left q
    change (q+t).gcd m = 1
    rw [Nat.gcd_comm (q+t) m, Nat.gcd_rec m (q+t), ← he, ← Nat.gcd_rec m (q+n), Nat.gcd_comm m (q+n)]
    exact hc
  · intro hc L
    obtain ⟨p, hl, hp, hpt⟩ := Nat.forall_exists_prime_gt_and_modEq (q+L+2) (by omega : m≠0) hc
    let n := p-q
    have eq : q+n=p := by dsimp [n]; omega
    have ho : Odd p := hp.odd_of_ne_two (by omega)
    have en : Even n := by rcases hq with ⟨i,hi⟩; rcases ho with ⟨j,hj⟩; exact ⟨j-i, by omega⟩
    refine ⟨n, by dsimp [n]; omega, en, Nat.ModEq.add_left_cancel' q ?_, eq ▸ hp⟩
    rwa [eq]

end MailletProgressions

namespace MailletProgressions

/-- An even displacement leaves two simultaneously admissible residue classes
modulo any positive modulus. -/
private theorem compatible (M t : ℕ) (hM : M ≠ 0) (ht : Even t) :
    ∃ a, a.Coprime M ∧ (a+t).Coprime M := by
  classical
  let factors := M.primeFactors.filter (fun p => ¬ p ∣ t)
  let B := ∏ r ∈ factors, r
  have criterion {p : ℕ} (hp : p.Prime) (pd : p∣M) : p∣B ↔ ¬p∣t := by
    constructor
    · intro hd
      obtain ⟨r,hr,hpr⟩ := (hp.prime.dvd_finsetProd_iff id).mp hd
      obtain ⟨hrM,hrt⟩ := Finset.mem_filter.mp hr
      have eq := (Nat.prime_dvd_prime_iff_eq hp (Nat.prime_of_mem_primeFactors hrM)).mp hpr
      simpa [eq] using hrt
    · intro hpt
      have mem : p ∈ factors := Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hp,pd,hM⟩,hpt⟩
      exact Finset.dvd_prod_of_mem (fun r : ℕ => r) mem
  use t+B
  constructor
  · apply Nat.coprime_of_dvd
    intro p hp hd hM'
    by_cases hpt : p∣t
    · exact (criterion hp hM').mp ((Nat.dvd_add_right hpt).mp hd) hpt
    · exact hpt ((Nat.dvd_add_left ((criterion hp hM').mpr hpt)).mp hd)
  · apply Nat.coprime_of_dvd
    intro p hp hd hM'
    have hsum : p ∣ (2*t)+B := by convert hd using 1; ring
    by_cases hpt : p∣t
    · exact (criterion hp hM').mp ((Nat.dvd_add_right (dvd_mul_of_dvd_right hpt 2)).mp hsum) hpt
    · have h2t := (Nat.dvd_add_left ((criterion hp hM').mpr hpt)).mp hsum
      have h2 := (hp.dvd_mul.mp h2t).resolve_right hpt
      have e := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h2
      exact hpt (e ▸ even_iff_two_dvd.mp ht)

/-- Each progression with even representative admits arbitrarily large choices
for the smaller prime, each working for arbitrarily large differences. -/
theorem arbitrarily_large_prime_translates (m t B : ℕ) (hm : 0 < m) (ht : Even t) :
    ∃ q : ℕ, B < q ∧ q.Prime ∧ ∀ L : ℕ, ∃ n : ℕ,
      L < n ∧ Even n ∧ n ≡ t [MOD m] ∧ (q+n).Prime := by
  obtain ⟨a,ha,hat⟩ := compatible m t (by omega) ht
  obtain ⟨q,hB,hq,hqa⟩ := Nat.forall_exists_prime_gt_and_modEq (B+2) (by omega : m≠0) ha
  have he : (q+t)%m = (a+t)%m := hqa.add_right t
  apply Exists.intro q
  refine ⟨by omega,hq,(fixed_prime_criterion q m t (hq.odd_of_ne_two (by omega)) hm).mpr ?_⟩
  change (q+t).gcd m = 1
  rw [Nat.gcd_comm (q+t) m, Nat.gcd_rec m (q+t), he, ← Nat.gcd_rec m (a+t), Nat.gcd_comm m (a+t)]
  exact hat

theorem arbitrarily_large_differences (m t : ℕ) (hm : 0 < m) (ht : Even t) :
    ∃ q : ℕ, q.Prime ∧ ∀ L : ℕ, ∃ n : ℕ,
      L < n ∧ Even n ∧ n ≡ t [MOD m] ∧ (q+n).Prime := by
  obtain ⟨q,_,hq,hn⟩ := arbitrarily_large_prime_translates m t 0 hm ht
  exact ⟨q,hq,hn⟩

end MailletProgressions

namespace MailletProgressions

/-- In every progression with even representative, the least translating
prime is unbounded even among shifts that are known to be prime differences.
One fixed larger prime works for infinitely many shifts avoiding the entire
prescribed initial interval of offsets. -/
theorem unbounded_least_translate (m t B : ℕ) (hm : 0 < m) (ht : Even t) :
    ∃ q : ℕ, B < q ∧ q.Prime ∧ ∀ L : ℕ, ∃ n : ℕ,
      L < n ∧ Even n ∧ n ≡ t [MOD m] ∧ (n+q).Prime ∧
      ∀ p : ℕ, 2 ≤ p → p ≤ B → ¬ (n+p).Prime := by
  let M := m*(t+B).factorial
  have hM : 0 < M := Nat.mul_pos hm (Nat.factorial_pos _)
  obtain ⟨q,hB,hq,inf⟩ := arbitrarily_large_prime_translates M t B hM ht
  refine ⟨q,hB,hq,?_⟩
  intro L
  obtain ⟨n,hn,en,con,hprime⟩ := inf (max L t)
  refine ⟨n,by omega,en,con.of_dvd (dvd_mul_right m _),by simpa [Nat.add_comm] using hprime,?_⟩
  intro p hp hs pr
  have factor : t+p ∣ (t+B).factorial := Nat.dvd_factorial (by omega) (by omega)
  have inM : t+p ∣ M := factor.trans (dvd_mul_left _ m)
  have eq := (con.of_dvd inM).add_right p
  have divides : t+p ∣ n+p := Nat.modEq_zero_iff_dvd.mp (eq.trans (Nat.modEq_zero_iff_dvd.mpr dvd_rfl))
  exact (Nat.prime_def_lt'.mp pr).2 (t+p) (by omega) (by omega) divides

end MailletProgressions

namespace MailletFinite

private theorem binary_power {M : Type*} [Monoid M] (a : M) (k : ℕ) :
    a^k = npowBinRec k a := by
  induction k with
  | zero => simp [npowBinRec_zero]
  | succ k ih => rw [pow_succ, npowBinRec_succ, ih]

set_option maxRecDepth 65536 in
theorem prime_first_extremum : Nat.Prime 55077521 := by
  apply lucas_primality 55077521 (3 : ZMod 55077521)
  · rw [binary_power]; decide +kernel
  · intro q hq hd
    have mem := hq.mem_primeFactors hd (by decide)
    have factors : (55077521-1 : ℕ).primeFactors = {2,5,727,947} := by decide +kernel
    rw [factors] at mem
    simp only [Finset.mem_insert, Finset.mem_singleton] at mem
    rcases mem with rfl|rfl|rfl|rfl <;> rw [binary_power] <;> decide +kernel

set_option maxRecDepth 65536 in
theorem prime_second_extremum : Nat.Prime 916862599 := by
  apply lucas_primality 916862599 (7 : ZMod 916862599)
  · rw [binary_power]; decide +kernel
  · intro q hq hd
    have mem := hq.mem_primeFactors hd (by decide)
    have factors : (916862599-1 : ℕ).primeFactors = {2,3,17,43,23227} := by decide +kernel
    rw [factors] at mem
    simp only [Finset.mem_insert, Finset.mem_singleton] at mem
    rcases mem with rfl|rfl|rfl|rfl|rfl <;> rw [binary_power] <;> decide +kernel

end MailletFinite

namespace MailletFinite

private theorem least_of_divisors (n P divisors : ℕ)
    (hp : P.Prime) (hs : (n+P).Prime) (ht : ¬ (n+2).Prime)
    (checked : (List.range (P/2)).all (fun i =>
      let a := 2*i+1
      let d := (divisors >>> (16*i)) &&& 65535
      decide (a=1 ∨ (2≤d ∧ d<a ∧ a%d=0) ∨ (2≤d ∧ d<n+a ∧ (n+a)%d=0))) = true) :
    IsLeast {p : ℕ | p.Prime ∧ (n+p).Prime} P := by
  refine ⟨⟨hp,hs⟩,?_⟩
  intro p member
  obtain ⟨hpp,hpn⟩ := member
  by_contra! lt
  by_cases two : p=2
  · exact ht (two ▸ hpn)
  obtain ⟨i,hi⟩ := hpp.odd_of_ne_two two
  have e : 2*i+1=p := by omega
  have ix : i ∈ List.range (P/2) := List.mem_range.mpr (by omega)
  have hit := of_decide_eq_true (List.all_eq_true.mp checked i ix)
  rw [e] at hit
  rcases hit with one|⟨hd,hl,hr⟩|⟨hd,hl,hr⟩
  · have := hpp.two_le; omega
  · exact (Nat.prime_def_lt'.mp hpp).2 _ hd hl (Nat.dvd_of_mod_eq_zero hr)
  · exact (Nat.prime_def_lt'.mp hpn).2 _ hd hl (Nat.dvd_of_mod_eq_zero hr)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 30000000 in
theorem mailletSharp : IsLeast {p : ℕ | p.Prime ∧ (55076404+p).Prime} 1117 := by
  apply least_of_divisors 55076404 1117 0x50003000b000300030005000300030007000300030025000300030007000500030017000d00030005001d0003000b000b0003001100030003000700050003000500030003000500070003007100110003026500030003000d00050003000500030003000500030003010100130003001100070003009700050003000500170003000500030003000b00030003000700030003001300050003001f00070003000500030003000d00030003001700030003000b000500030007000300030005000d0003000700070003000b0003000300ef000500030011001d0003000500130003000700030003006b00030003000700050003000d000b0003000500030003001100030003001300170003000700050003001d00030003000500070003007f000300030029000300030013000500030005000300030005000b0003001100030003000d00070003000d00050003000b00130003000500030003001f000d0003000700030003001100050003000500070003000500030003000b000b000305cb0011000301a3000500030007000300030005001700030007000700030013000300030011000500030005000d0003000500030003000700030003000b000b0003001700050003000500030003000500030003000b0003000300b300030003000700050003000500110003000500070003002b000300030035000d0003000b00050003000500030003000500030003001300030003000b00070003002900050003000500030003000500030003000d0003000300070013000300bf000500030005000700030005000d0003001700110003001700030003000b00050003000700030003000500030003000700070003001100030003005300050003000d000300030005000b00030007000300031b5900030003000700050003000b00030003000500030003011900130003110500030003000700050003000500030003000500070003000b000b0003000d00030003000d0005000300110003000300050003000300e3000d0003000700070003001d000500030013000300030005000300030011000300030007000b0003011500050003000500070003000500110003000b00030003003d000300030647000500030007000d0003000500030003001100070003001300030003000b00050003000500030003000500030003000700030003000b00030003000d0005000300050003000300050003000300c700030003074f000d00030007000500030005000b0003000500070003008900030003001d00030003000b00050003000500030003000500030003000d0003000300070007000300e5000500030005000300030005000b00030cb500030003000700030003013d00050003000b00070003000500030003001700030003002b00030003006d00050003000700030003000500030003000700070003036d00030003007f00050003000500030003000500030003000700030003001100030003000700050003000500030003000500030003001d00030003000b00030003000d000300290000 (by norm_num1) prime_first_extremum (by norm_num1)
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 30000000 in
theorem billionBandSharp : IsLeast {p : ℕ | p.Prime ∧ (916861118+p).Prime} 1481 := by
  apply least_of_divisors 916861118 1481 0x30007000500030003000d00030005000700030003001f0003000300070003000300050003000b000d00030005000b0003000300050003000300070003000d000500030011000700030005001700030003000b00030007000d0003001300050003000300070003000507ed0003002500050003001d000d0003001700050003000700130003000500110003000d00070003001f000b00030003000500030003015d00030005000d00030007000500030003000b00030003000500030003004900030005000700030003000500030013001f0003000700050003000d001100030005000700030003001d0003000b00110003000300050003000300130003000504cf00030017000500030003000700030011000500030003000b000300051f490003001d00050003000703df0003000b000500030003000700030005028d00030013000d00030003003d0003001f000500030007001100030005000b0003000300070003000300130003000300050003000b28df00030005000b00030007000500030003008b00030003000500030017000d00030005001d00030003000b00030003001700030007000500030003000d0003000500070003000300110003000300070003000d00050003000303e50003000500290003000300130003001100070003000300050003000300170003000501f30003000b000500030007000b0003000300050003001f00070003000500110003000d00050003001702830003000300050003000700df00030005000d0003000300070003000b046900030003000500030011001d00030005001300030007000500030003001d0003000300050003000d000b0003000500070003000300050003000300170003000700050003001d000b00030005000700030003000500030003000700030013000500030003160700030005000b0003001100050003000d00070003000300050003000b001300030005000b00030003000d000300071b730003000300050003000300070003000501f700030003000b0003000300110003000300050003000700470003000500170003000300070003001304bd00030011000500030003000d000300056a8d00030007000500030003000b00030017000500030003000d0003000500070003000b000500030003000b00030007000500030003001100030005000700030003000500030003000d00030003000500030003034700030005003b0003001300050003000b00070003000300050003000300070003000500350003000d000500030007001300030003000500030003000700030005000d0003001700110003000300290003000b000500030007000b00030005000d00030003000700030011002b0003000300050003000d004f00030005000b00030007000500030003733d0003000300050003000b004300030005000700030003001300030003001300030007000500030003003d00030005000700030003000b0003000d0007000300030005000300111f0d00030005651100030003000d0003000300070003000300050003001300070003000500a300030003000500030007000b0003000300050003000300070003000500110003000b000500030003000b00030003000500030007000d0003000500470003001100070003000300e300030003000500030003000d00030005035b0003000700050003000b00250003000d000500030003001100030005000700030003000500030003000d00030007000500030003000b0003000500070003000300050003000300070003000b000500030003000b0003000500e90003000d000500030003000700030003000500030003000700030005000b0003000300050003000702ab0003000300050003000b000700030005000b0003000300050003000300950003000300050003000700130003000505e7000300030007000300030bdd00030003000500030003001f00030005003d00030007000500030003263500030003000500030003002500030005000700030003000500030003001d00030003004f000b0000 (by norm_num1) prime_second_extremum (by norm_num1)
  decide +kernel

end MailletFinite

-- The power-of-two spacing argument builds on the A352305 sieve of PEIWEIWU-AYS.
namespace MailletFinite

private theorem zeroPast {x i m : ℕ} (small : x < 2^m) (hi : m ≤ i) : x.testBit i = false :=
  Nat.testBit_lt_two_pow (small.trans_le (Nat.pow_le_pow_right (by decide : 0 < 2) hi))

private theorem foldBits (l : List ℕ) (f : ℕ → ℕ) (j : ℕ) :
    (l.foldr (fun i x => f i ||| x) 0).testBit j = true ↔
    ∃ i ∈ l, (f i).testBit j = true := by
  induction l with
  | nil => simp
  | cons a l ih => simp [List.foldr,Nat.testBit_or,ih]


private theorem takeRow {f g : ℕ → Bool} (eqn : f = g) {is : List ℕ}
    (rows : is.all g = true) {i : ℕ} (mem : i ∈ is) : f i = true :=
  (congrFun eqn i).trans (List.all_eq_true.mp rows i mem)

private theorem takeRange {f g : ℕ → Bool} (eqn : f = g) {is : List ℕ}
    (rows : is.all g = true) (start len : ℕ) (table : List.range' start len = is)
    {i : ℕ} (lo : start ≤ i) (hi : i < start+len) : f i = true := by
  apply takeRow eqn rows
  rw [← table]
  exact List.mem_range'.mpr ⟨i-start,by omega,by simp; omega⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 30000000 in
private theorem closed0 :
  ([0, 1, 2, 3, 4, 5, 6, 7] : List ℕ).all (
    let seed : ℕ := 0x48044320240a08320941220a41804a4180110c04120ca41020000a2410812092c00d86424812004d02880434010182412824414814804820022130406980032084520004802c10c860a00a0112520922514480906810c044200b09104000240a0ca0006112100104816814802586100822902002484590424080130100020c14882402d20410490014000d040a40a29140128040a0c94186512422194032010120100100c061061020004a44268121008801904800841028224148929860004a2020c90116802186030014084c309064040208805321a0110002114030024004424990912486084c90804522c004208861104309204a44028024001020a00901865328244908a0004d00484520436980800084524002982c02c801348348924000a04204901904005a0104422812000926094022080c32920584896084810484000814196800880530082090932c04024880906002d20430092900c10480424430800112186430c32100100d025808260901300264b0400802832ca0114086810c02502190024884520582024894810c20c26584822006d10100480c061828329260008360045120a41a00101840128241140a2180032502084490880522502034c108144309a25a48b0810510182004ca2100800522094092094d204a6400c14916022c044a0020110d301821b0484086122d22400c06012410da40808821069009244304340069004265940a28948220825b0826896810804490000982d32c02104c94112422180124496804c309865048928125108a00b40b4086c304205148a48844225064b08349921324240304a2882d129861144a48961205a0434c92196820d864a4c32816d129a64b4cb6e
    let ds := ((List.range 5000).filter seed.testBit).map (fun i => 2*i+1)
    let taps := (List.range 559).filter seed.testBit
    let spacing := fun (k d : ℕ) => Nat.rec (motive := fun _ => ℕ) 1 (fun i v => v ||| (v <<< (2^i*d))) k
    let width : ℕ := 131630
    let mark := fun (b d : ℕ) =>
      if d*d ≤ 2*(b+width)+1 then
        spacing ((Nat.log2 ((width+10000)/d)).succ) d >>> ((b+(d+1)/2)%d)
      else 0
    let marks := fun (b : ℕ) => ds.foldr (fun d v => mark b d ||| v) 0
    let bits := fun (b : ℕ) =>
      let ones := (1 <<< width)-1
      (ones ^^^ (marks b &&& ones)) ||| (seed >>> b)
    let force := fun (v : ℕ) (k : ℕ → Bool) => match v with | 0 => k 0 | a+1 => k (a+1)
    let collect := fun (v : ℕ) => taps.foldr (fun i acc => (v >>> i) ||| acc) 0
    let base := fun (b : ℕ) => 1+131072*b
    let high := fun (b : ℕ) => min 131072 (50000001-base b)
    let test := fun (b : ℕ) => force (bits (base b)) fun v =>
      let goal := (1 <<< high b)-1
      decide ((collect v &&& goal) = goal)
    test
  ) = true := by
  apply List.all_eq_true.mpr
  intro i mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 30000000 in
private theorem closed8 :
  ([8, 9, 10, 11, 12, 13, 14, 15] : List ℕ).all (
    let seed : ℕ := 0x48044320240a08320941220a41804a4180110c04120ca41020000a2410812092c00d86424812004d02880434010182412824414814804820022130406980032084520004802c10c860a00a0112520922514480906810c044200b09104000240a0ca0006112100104816814802586100822902002484590424080130100020c14882402d20410490014000d040a40a29140128040a0c94186512422194032010120100100c061061020004a44268121008801904800841028224148929860004a2020c90116802186030014084c309064040208805321a0110002114030024004424990912486084c90804522c004208861104309204a44028024001020a00901865328244908a0004d00484520436980800084524002982c02c801348348924000a04204901904005a0104422812000926094022080c32920584896084810484000814196800880530082090932c04024880906002d20430092900c10480424430800112186430c32100100d025808260901300264b0400802832ca0114086810c02502190024884520582024894810c20c26584822006d10100480c061828329260008360045120a41a00101840128241140a2180032502084490880522502034c108144309a25a48b0810510182004ca2100800522094092094d204a6400c14916022c044a0020110d301821b0484086122d22400c06012410da40808821069009244304340069004265940a28948220825b0826896810804490000982d32c02104c94112422180124496804c309865048928125108a00b40b4086c304205148a48844225064b08349921324240304a2882d129861144a48961205a0434c92196820d864a4c32816d129a64b4cb6e
    let ds := ((List.range 5000).filter seed.testBit).map (fun i => 2*i+1)
    let taps := (List.range 559).filter seed.testBit
    let spacing := fun (k d : ℕ) => Nat.rec (motive := fun _ => ℕ) 1 (fun i v => v ||| (v <<< (2^i*d))) k
    let width : ℕ := 131630
    let mark := fun (b d : ℕ) =>
      if d*d ≤ 2*(b+width)+1 then
        spacing ((Nat.log2 ((width+10000)/d)).succ) d >>> ((b+(d+1)/2)%d)
      else 0
    let marks := fun (b : ℕ) => ds.foldr (fun d v => mark b d ||| v) 0
    let bits := fun (b : ℕ) =>
      let ones := (1 <<< width)-1
      (ones ^^^ (marks b &&& ones)) ||| (seed >>> b)
    let force := fun (v : ℕ) (k : ℕ → Bool) => match v with | 0 => k 0 | a+1 => k (a+1)
    let collect := fun (v : ℕ) => taps.foldr (fun i acc => (v >>> i) ||| acc) 0
    let base := fun (b : ℕ) => 1+131072*b
    let high := fun (b : ℕ) => min 131072 (50000001-base b)
    let test := fun (b : ℕ) => force (bits (base b)) fun v =>
      let goal := (1 <<< high b)-1
      decide ((collect v &&& goal) = goal)
    test
  ) = true := by
  apply List.all_eq_true.mpr
  intro i mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 30000000 in
private theorem closed16 :
  ([16, 17, 18, 19, 20, 21, 22, 23] : List ℕ).all (
    let seed : ℕ := 0x48044320240a08320941220a41804a4180110c04120ca41020000a2410812092c00d86424812004d02880434010182412824414814804820022130406980032084520004802c10c860a00a0112520922514480906810c044200b09104000240a0ca0006112100104816814802586100822902002484590424080130100020c14882402d20410490014000d040a40a29140128040a0c94186512422194032010120100100c061061020004a44268121008801904800841028224148929860004a2020c90116802186030014084c309064040208805321a0110002114030024004424990912486084c90804522c004208861104309204a44028024001020a00901865328244908a0004d00484520436980800084524002982c02c801348348924000a04204901904005a0104422812000926094022080c32920584896084810484000814196800880530082090932c04024880906002d20430092900c10480424430800112186430c32100100d025808260901300264b0400802832ca0114086810c02502190024884520582024894810c20c26584822006d10100480c061828329260008360045120a41a00101840128241140a2180032502084490880522502034c108144309a25a48b0810510182004ca2100800522094092094d204a6400c14916022c044a0020110d301821b0484086122d22400c06012410da40808821069009244304340069004265940a28948220825b0826896810804490000982d32c02104c94112422180124496804c309865048928125108a00b40b4086c304205148a48844225064b08349921324240304a2882d129861144a48961205a0434c92196820d864a4c32816d129a64b4cb6e
    let ds := ((List.range 5000).filter seed.testBit).map (fun i => 2*i+1)
    let taps := (List.range 559).filter seed.testBit
    let spacing := fun (k d : ℕ) => Nat.rec (motive := fun _ => ℕ) 1 (fun i v => v ||| (v <<< (2^i*d))) k
    let width : ℕ := 131630
    let mark := fun (b d : ℕ) =>
      if d*d ≤ 2*(b+width)+1 then
        spacing ((Nat.log2 ((width+10000)/d)).succ) d >>> ((b+(d+1)/2)%d)
      else 0
    let marks := fun (b : ℕ) => ds.foldr (fun d v => mark b d ||| v) 0
    let bits := fun (b : ℕ) =>
      let ones := (1 <<< width)-1
      (ones ^^^ (marks b &&& ones)) ||| (seed >>> b)
    let force := fun (v : ℕ) (k : ℕ → Bool) => match v with | 0 => k 0 | a+1 => k (a+1)
    let collect := fun (v : ℕ) => taps.foldr (fun i acc => (v >>> i) ||| acc) 0
    let base := fun (b : ℕ) => 1+131072*b
    let high := fun (b : ℕ) => min 131072 (50000001-base b)
    let test := fun (b : ℕ) => force (bits (base b)) fun v =>
      let goal := (1 <<< high b)-1
      decide ((collect v &&& goal) = goal)
    test
  ) = true := by
  apply List.all_eq_true.mpr
  intro i mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 30000000 in
private theorem closed24 :
  ([24, 25, 26, 27, 28, 29, 30, 31] : List ℕ).all (
    let seed : ℕ := 0x48044320240a08320941220a41804a4180110c04120ca41020000a2410812092c00d86424812004d02880434010182412824414814804820022130406980032084520004802c10c860a00a0112520922514480906810c044200b09104000240a0ca0006112100104816814802586100822902002484590424080130100020c14882402d20410490014000d040a40a29140128040a0c94186512422194032010120100100c061061020004a44268121008801904800841028224148929860004a2020c90116802186030014084c309064040208805321a0110002114030024004424990912486084c90804522c004208861104309204a44028024001020a00901865328244908a0004d00484520436980800084524002982c02c801348348924000a04204901904005a0104422812000926094022080c32920584896084810484000814196800880530082090932c04024880906002d20430092900c10480424430800112186430c32100100d025808260901300264b0400802832ca0114086810c02502190024884520582024894810c20c26584822006d10100480c061828329260008360045120a41a00101840128241140a2180032502084490880522502034c108144309a25a48b0810510182004ca2100800522094092094d204a6400c14916022c044a0020110d301821b0484086122d22400c06012410da40808821069009244304340069004265940a28948220825b0826896810804490000982d32c02104c94112422180124496804c309865048928125108a00b40b4086c304205148a48844225064b08349921324240304a2882d129861144a48961205a0434c92196820d864a4c32816d129a64b4cb6e
    let ds := ((List.range 5000).filter seed.testBit).map (fun i => 2*i+1)
    let taps := (List.range 559).filter seed.testBit
    let spacing := fun (k d : ℕ) => Nat.rec (motive := fun _ => ℕ) 1 (fun i v => v ||| (v <<< (2^i*d))) k
    let width : ℕ := 131630
    let mark := fun (b d : ℕ) =>
      if d*d ≤ 2*(b+width)+1 then
        spacing ((Nat.log2 ((width+10000)/d)).succ) d >>> ((b+(d+1)/2)%d)
      else 0
    let marks := fun (b : ℕ) => ds.foldr (fun d v => mark b d ||| v) 0
    let bits := fun (b : ℕ) =>
      let ones := (1 <<< width)-1
      (ones ^^^ (marks b &&& ones)) ||| (seed >>> b)
    let force := fun (v : ℕ) (k : ℕ → Bool) => match v with | 0 => k 0 | a+1 => k (a+1)
    let collect := fun (v : ℕ) => taps.foldr (fun i acc => (v >>> i) ||| acc) 0
    let base := fun (b : ℕ) => 1+131072*b
    let high := fun (b : ℕ) => min 131072 (50000001-base b)
    let test := fun (b : ℕ) => force (bits (base b)) fun v =>
      let goal := (1 <<< high b)-1
      decide ((collect v &&& goal) = goal)
    test
  ) = true := by
  apply List.all_eq_true.mpr
  intro i mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 30000000 in
private theorem closed32 :
  ([32, 33, 34, 35, 36, 37, 38, 39] : List ℕ).all (
    let seed : ℕ := 0x48044320240a08320941220a41804a4180110c04120ca41020000a2410812092c00d86424812004d02880434010182412824414814804820022130406980032084520004802c10c860a00a0112520922514480906810c044200b09104000240a0ca0006112100104816814802586100822902002484590424080130100020c14882402d20410490014000d040a40a29140128040a0c94186512422194032010120100100c061061020004a44268121008801904800841028224148929860004a2020c90116802186030014084c309064040208805321a0110002114030024004424990912486084c90804522c004208861104309204a44028024001020a00901865328244908a0004d00484520436980800084524002982c02c801348348924000a04204901904005a0104422812000926094022080c32920584896084810484000814196800880530082090932c04024880906002d20430092900c10480424430800112186430c32100100d025808260901300264b0400802832ca0114086810c02502190024884520582024894810c20c26584822006d10100480c061828329260008360045120a41a00101840128241140a2180032502084490880522502034c108144309a25a48b0810510182004ca2100800522094092094d204a6400c14916022c044a0020110d301821b0484086122d22400c06012410da40808821069009244304340069004265940a28948220825b0826896810804490000982d32c02104c94112422180124496804c309865048928125108a00b40b4086c304205148a48844225064b08349921324240304a2882d129861144a48961205a0434c92196820d864a4c32816d129a64b4cb6e
    let ds := ((List.range 5000).filter seed.testBit).map (fun i => 2*i+1)
    let taps := (List.range 559).filter seed.testBit
    let spacing := fun (k d : ℕ) => Nat.rec (motive := fun _ => ℕ) 1 (fun i v => v ||| (v <<< (2^i*d))) k
    let width : ℕ := 131630
    let mark := fun (b d : ℕ) =>
      if d*d ≤ 2*(b+width)+1 then
        spacing ((Nat.log2 ((width+10000)/d)).succ) d >>> ((b+(d+1)/2)%d)
      else 0
    let marks := fun (b : ℕ) => ds.foldr (fun d v => mark b d ||| v) 0
    let bits := fun (b : ℕ) =>
      let ones := (1 <<< width)-1
      (ones ^^^ (marks b &&& ones)) ||| (seed >>> b)
    let force := fun (v : ℕ) (k : ℕ → Bool) => match v with | 0 => k 0 | a+1 => k (a+1)
    let collect := fun (v : ℕ) => taps.foldr (fun i acc => (v >>> i) ||| acc) 0
    let base := fun (b : ℕ) => 1+131072*b
    let high := fun (b : ℕ) => min 131072 (50000001-base b)
    let test := fun (b : ℕ) => force (bits (base b)) fun v =>
      let goal := (1 <<< high b)-1
      decide ((collect v &&& goal) = goal)
    test
  ) = true := by
  apply List.all_eq_true.mpr
  intro i mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 30000000 in
private theorem closed40 :
  ([40, 41, 42, 43, 44, 45, 46, 47] : List ℕ).all (
    let seed : ℕ := 0x48044320240a08320941220a41804a4180110c04120ca41020000a2410812092c00d86424812004d02880434010182412824414814804820022130406980032084520004802c10c860a00a0112520922514480906810c044200b09104000240a0ca0006112100104816814802586100822902002484590424080130100020c14882402d20410490014000d040a40a29140128040a0c94186512422194032010120100100c061061020004a44268121008801904800841028224148929860004a2020c90116802186030014084c309064040208805321a0110002114030024004424990912486084c90804522c004208861104309204a44028024001020a00901865328244908a0004d00484520436980800084524002982c02c801348348924000a04204901904005a0104422812000926094022080c32920584896084810484000814196800880530082090932c04024880906002d20430092900c10480424430800112186430c32100100d025808260901300264b0400802832ca0114086810c02502190024884520582024894810c20c26584822006d10100480c061828329260008360045120a41a00101840128241140a2180032502084490880522502034c108144309a25a48b0810510182004ca2100800522094092094d204a6400c14916022c044a0020110d301821b0484086122d22400c06012410da40808821069009244304340069004265940a28948220825b0826896810804490000982d32c02104c94112422180124496804c309865048928125108a00b40b4086c304205148a48844225064b08349921324240304a2882d129861144a48961205a0434c92196820d864a4c32816d129a64b4cb6e
    let ds := ((List.range 5000).filter seed.testBit).map (fun i => 2*i+1)
    let taps := (List.range 559).filter seed.testBit
    let spacing := fun (k d : ℕ) => Nat.rec (motive := fun _ => ℕ) 1 (fun i v => v ||| (v <<< (2^i*d))) k
    let width : ℕ := 131630
    let mark := fun (b d : ℕ) =>
      if d*d ≤ 2*(b+width)+1 then
        spacing ((Nat.log2 ((width+10000)/d)).succ) d >>> ((b+(d+1)/2)%d)
      else 0
    let marks := fun (b : ℕ) => ds.foldr (fun d v => mark b d ||| v) 0
    let bits := fun (b : ℕ) =>
      let ones := (1 <<< width)-1
      (ones ^^^ (marks b &&& ones)) ||| (seed >>> b)
    let force := fun (v : ℕ) (k : ℕ → Bool) => match v with | 0 => k 0 | a+1 => k (a+1)
    let collect := fun (v : ℕ) => taps.foldr (fun i acc => (v >>> i) ||| acc) 0
    let base := fun (b : ℕ) => 1+131072*b
    let high := fun (b : ℕ) => min 131072 (50000001-base b)
    let test := fun (b : ℕ) => force (bits (base b)) fun v =>
      let goal := (1 <<< high b)-1
      decide ((collect v &&& goal) = goal)
    test
  ) = true := by
  apply List.all_eq_true.mpr
  intro i mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 30000000 in
private theorem closed48 :
  ([48, 49, 50, 51, 52, 53, 54, 55] : List ℕ).all (
    let seed : ℕ := 0x48044320240a08320941220a41804a4180110c04120ca41020000a2410812092c00d86424812004d02880434010182412824414814804820022130406980032084520004802c10c860a00a0112520922514480906810c044200b09104000240a0ca0006112100104816814802586100822902002484590424080130100020c14882402d20410490014000d040a40a29140128040a0c94186512422194032010120100100c061061020004a44268121008801904800841028224148929860004a2020c90116802186030014084c309064040208805321a0110002114030024004424990912486084c90804522c004208861104309204a44028024001020a00901865328244908a0004d00484520436980800084524002982c02c801348348924000a04204901904005a0104422812000926094022080c32920584896084810484000814196800880530082090932c04024880906002d20430092900c10480424430800112186430c32100100d025808260901300264b0400802832ca0114086810c02502190024884520582024894810c20c26584822006d10100480c061828329260008360045120a41a00101840128241140a2180032502084490880522502034c108144309a25a48b0810510182004ca2100800522094092094d204a6400c14916022c044a0020110d301821b0484086122d22400c06012410da40808821069009244304340069004265940a28948220825b0826896810804490000982d32c02104c94112422180124496804c309865048928125108a00b40b4086c304205148a48844225064b08349921324240304a2882d129861144a48961205a0434c92196820d864a4c32816d129a64b4cb6e
    let ds := ((List.range 5000).filter seed.testBit).map (fun i => 2*i+1)
    let taps := (List.range 559).filter seed.testBit
    let spacing := fun (k d : ℕ) => Nat.rec (motive := fun _ => ℕ) 1 (fun i v => v ||| (v <<< (2^i*d))) k
    let width : ℕ := 131630
    let mark := fun (b d : ℕ) =>
      if d*d ≤ 2*(b+width)+1 then
        spacing ((Nat.log2 ((width+10000)/d)).succ) d >>> ((b+(d+1)/2)%d)
      else 0
    let marks := fun (b : ℕ) => ds.foldr (fun d v => mark b d ||| v) 0
    let bits := fun (b : ℕ) =>
      let ones := (1 <<< width)-1
      (ones ^^^ (marks b &&& ones)) ||| (seed >>> b)
    let force := fun (v : ℕ) (k : ℕ → Bool) => match v with | 0 => k 0 | a+1 => k (a+1)
    let collect := fun (v : ℕ) => taps.foldr (fun i acc => (v >>> i) ||| acc) 0
    let base := fun (b : ℕ) => 1+131072*b
    let high := fun (b : ℕ) => min 131072 (50000001-base b)
    let test := fun (b : ℕ) => force (bits (base b)) fun v =>
      let goal := (1 <<< high b)-1
      decide ((collect v &&& goal) = goal)
    test
  ) = true := by
  apply List.all_eq_true.mpr
  intro i mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 30000000 in
private theorem closed56 :
  ([56, 57, 58, 59, 60, 61, 62, 63] : List ℕ).all (
    let seed : ℕ := 0x48044320240a08320941220a41804a4180110c04120ca41020000a2410812092c00d86424812004d02880434010182412824414814804820022130406980032084520004802c10c860a00a0112520922514480906810c044200b09104000240a0ca0006112100104816814802586100822902002484590424080130100020c14882402d20410490014000d040a40a29140128040a0c94186512422194032010120100100c061061020004a44268121008801904800841028224148929860004a2020c90116802186030014084c309064040208805321a0110002114030024004424990912486084c90804522c004208861104309204a44028024001020a00901865328244908a0004d00484520436980800084524002982c02c801348348924000a04204901904005a0104422812000926094022080c32920584896084810484000814196800880530082090932c04024880906002d20430092900c10480424430800112186430c32100100d025808260901300264b0400802832ca0114086810c02502190024884520582024894810c20c26584822006d10100480c061828329260008360045120a41a00101840128241140a2180032502084490880522502034c108144309a25a48b0810510182004ca2100800522094092094d204a6400c14916022c044a0020110d301821b0484086122d22400c06012410da40808821069009244304340069004265940a28948220825b0826896810804490000982d32c02104c94112422180124496804c309865048928125108a00b40b4086c304205148a48844225064b08349921324240304a2882d129861144a48961205a0434c92196820d864a4c32816d129a64b4cb6e
    let ds := ((List.range 5000).filter seed.testBit).map (fun i => 2*i+1)
    let taps := (List.range 559).filter seed.testBit
    let spacing := fun (k d : ℕ) => Nat.rec (motive := fun _ => ℕ) 1 (fun i v => v ||| (v <<< (2^i*d))) k
    let width : ℕ := 131630
    let mark := fun (b d : ℕ) =>
      if d*d ≤ 2*(b+width)+1 then
        spacing ((Nat.log2 ((width+10000)/d)).succ) d >>> ((b+(d+1)/2)%d)
      else 0
    let marks := fun (b : ℕ) => ds.foldr (fun d v => mark b d ||| v) 0
    let bits := fun (b : ℕ) =>
      let ones := (1 <<< width)-1
      (ones ^^^ (marks b &&& ones)) ||| (seed >>> b)
    let force := fun (v : ℕ) (k : ℕ → Bool) => match v with | 0 => k 0 | a+1 => k (a+1)
    let collect := fun (v : ℕ) => taps.foldr (fun i acc => (v >>> i) ||| acc) 0
    let base := fun (b : ℕ) => 1+131072*b
    let high := fun (b : ℕ) => min 131072 (50000001-base b)
    let test := fun (b : ℕ) => force (bits (base b)) fun v =>
      let goal := (1 <<< high b)-1
      decide ((collect v &&& goal) = goal)
    test
  ) = true := by
  apply List.all_eq_true.mpr
  intro i mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 30000000 in
private theorem closed64 :
  ([64, 65, 66, 67, 68, 69, 70, 71] : List ℕ).all (
    let seed : ℕ := 0x48044320240a08320941220a41804a4180110c04120ca41020000a2410812092c00d86424812004d02880434010182412824414814804820022130406980032084520004802c10c860a00a0112520922514480906810c044200b09104000240a0ca0006112100104816814802586100822902002484590424080130100020c14882402d20410490014000d040a40a29140128040a0c94186512422194032010120100100c061061020004a44268121008801904800841028224148929860004a2020c90116802186030014084c309064040208805321a0110002114030024004424990912486084c90804522c004208861104309204a44028024001020a00901865328244908a0004d00484520436980800084524002982c02c801348348924000a04204901904005a0104422812000926094022080c32920584896084810484000814196800880530082090932c04024880906002d20430092900c10480424430800112186430c32100100d025808260901300264b0400802832ca0114086810c02502190024884520582024894810c20c26584822006d10100480c061828329260008360045120a41a00101840128241140a2180032502084490880522502034c108144309a25a48b0810510182004ca2100800522094092094d204a6400c14916022c044a0020110d301821b0484086122d22400c06012410da40808821069009244304340069004265940a28948220825b0826896810804490000982d32c02104c94112422180124496804c309865048928125108a00b40b4086c304205148a48844225064b08349921324240304a2882d129861144a48961205a0434c92196820d864a4c32816d129a64b4cb6e
    let ds := ((List.range 5000).filter seed.testBit).map (fun i => 2*i+1)
    let taps := (List.range 559).filter seed.testBit
    let spacing := fun (k d : ℕ) => Nat.rec (motive := fun _ => ℕ) 1 (fun i v => v ||| (v <<< (2^i*d))) k
    let width : ℕ := 131630
    let mark := fun (b d : ℕ) =>
      if d*d ≤ 2*(b+width)+1 then
        spacing ((Nat.log2 ((width+10000)/d)).succ) d >>> ((b+(d+1)/2)%d)
      else 0
    let marks := fun (b : ℕ) => ds.foldr (fun d v => mark b d ||| v) 0
    let bits := fun (b : ℕ) =>
      let ones := (1 <<< width)-1
      (ones ^^^ (marks b &&& ones)) ||| (seed >>> b)
    let force := fun (v : ℕ) (k : ℕ → Bool) => match v with | 0 => k 0 | a+1 => k (a+1)
    let collect := fun (v : ℕ) => taps.foldr (fun i acc => (v >>> i) ||| acc) 0
    let base := fun (b : ℕ) => 1+131072*b
    let high := fun (b : ℕ) => min 131072 (50000001-base b)
    let test := fun (b : ℕ) => force (bits (base b)) fun v =>
      let goal := (1 <<< high b)-1
      decide ((collect v &&& goal) = goal)
    test
  ) = true := by
  apply List.all_eq_true.mpr
  intro i mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 30000000 in
private theorem closed72 :
  ([72, 73, 74, 75, 76, 77, 78, 79] : List ℕ).all (
    let seed : ℕ := 0x48044320240a08320941220a41804a4180110c04120ca41020000a2410812092c00d86424812004d02880434010182412824414814804820022130406980032084520004802c10c860a00a0112520922514480906810c044200b09104000240a0ca0006112100104816814802586100822902002484590424080130100020c14882402d20410490014000d040a40a29140128040a0c94186512422194032010120100100c061061020004a44268121008801904800841028224148929860004a2020c90116802186030014084c309064040208805321a0110002114030024004424990912486084c90804522c004208861104309204a44028024001020a00901865328244908a0004d00484520436980800084524002982c02c801348348924000a04204901904005a0104422812000926094022080c32920584896084810484000814196800880530082090932c04024880906002d20430092900c10480424430800112186430c32100100d025808260901300264b0400802832ca0114086810c02502190024884520582024894810c20c26584822006d10100480c061828329260008360045120a41a00101840128241140a2180032502084490880522502034c108144309a25a48b0810510182004ca2100800522094092094d204a6400c14916022c044a0020110d301821b0484086122d22400c06012410da40808821069009244304340069004265940a28948220825b0826896810804490000982d32c02104c94112422180124496804c309865048928125108a00b40b4086c304205148a48844225064b08349921324240304a2882d129861144a48961205a0434c92196820d864a4c32816d129a64b4cb6e
    let ds := ((List.range 5000).filter seed.testBit).map (fun i => 2*i+1)
    let taps := (List.range 559).filter seed.testBit
    let spacing := fun (k d : ℕ) => Nat.rec (motive := fun _ => ℕ) 1 (fun i v => v ||| (v <<< (2^i*d))) k
    let width : ℕ := 131630
    let mark := fun (b d : ℕ) =>
      if d*d ≤ 2*(b+width)+1 then
        spacing ((Nat.log2 ((width+10000)/d)).succ) d >>> ((b+(d+1)/2)%d)
      else 0
    let marks := fun (b : ℕ) => ds.foldr (fun d v => mark b d ||| v) 0
    let bits := fun (b : ℕ) =>
      let ones := (1 <<< width)-1
      (ones ^^^ (marks b &&& ones)) ||| (seed >>> b)
    let force := fun (v : ℕ) (k : ℕ → Bool) => match v with | 0 => k 0 | a+1 => k (a+1)
    let collect := fun (v : ℕ) => taps.foldr (fun i acc => (v >>> i) ||| acc) 0
    let base := fun (b : ℕ) => 1+131072*b
    let high := fun (b : ℕ) => min 131072 (50000001-base b)
    let test := fun (b : ℕ) => force (bits (base b)) fun v =>
      let goal := (1 <<< high b)-1
      decide ((collect v &&& goal) = goal)
    test
  ) = true := by
  apply List.all_eq_true.mpr
  intro i mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 30000000 in
private theorem closed80 :
  ([80, 81, 82, 83, 84, 85, 86, 87] : List ℕ).all (
    let seed : ℕ := 0x48044320240a08320941220a41804a4180110c04120ca41020000a2410812092c00d86424812004d02880434010182412824414814804820022130406980032084520004802c10c860a00a0112520922514480906810c044200b09104000240a0ca0006112100104816814802586100822902002484590424080130100020c14882402d20410490014000d040a40a29140128040a0c94186512422194032010120100100c061061020004a44268121008801904800841028224148929860004a2020c90116802186030014084c309064040208805321a0110002114030024004424990912486084c90804522c004208861104309204a44028024001020a00901865328244908a0004d00484520436980800084524002982c02c801348348924000a04204901904005a0104422812000926094022080c32920584896084810484000814196800880530082090932c04024880906002d20430092900c10480424430800112186430c32100100d025808260901300264b0400802832ca0114086810c02502190024884520582024894810c20c26584822006d10100480c061828329260008360045120a41a00101840128241140a2180032502084490880522502034c108144309a25a48b0810510182004ca2100800522094092094d204a6400c14916022c044a0020110d301821b0484086122d22400c06012410da40808821069009244304340069004265940a28948220825b0826896810804490000982d32c02104c94112422180124496804c309865048928125108a00b40b4086c304205148a48844225064b08349921324240304a2882d129861144a48961205a0434c92196820d864a4c32816d129a64b4cb6e
    let ds := ((List.range 5000).filter seed.testBit).map (fun i => 2*i+1)
    let taps := (List.range 559).filter seed.testBit
    let spacing := fun (k d : ℕ) => Nat.rec (motive := fun _ => ℕ) 1 (fun i v => v ||| (v <<< (2^i*d))) k
    let width : ℕ := 131630
    let mark := fun (b d : ℕ) =>
      if d*d ≤ 2*(b+width)+1 then
        spacing ((Nat.log2 ((width+10000)/d)).succ) d >>> ((b+(d+1)/2)%d)
      else 0
    let marks := fun (b : ℕ) => ds.foldr (fun d v => mark b d ||| v) 0
    let bits := fun (b : ℕ) =>
      let ones := (1 <<< width)-1
      (ones ^^^ (marks b &&& ones)) ||| (seed >>> b)
    let force := fun (v : ℕ) (k : ℕ → Bool) => match v with | 0 => k 0 | a+1 => k (a+1)
    let collect := fun (v : ℕ) => taps.foldr (fun i acc => (v >>> i) ||| acc) 0
    let base := fun (b : ℕ) => 1+131072*b
    let high := fun (b : ℕ) => min 131072 (50000001-base b)
    let test := fun (b : ℕ) => force (bits (base b)) fun v =>
      let goal := (1 <<< high b)-1
      decide ((collect v &&& goal) = goal)
    test
  ) = true := by
  apply List.all_eq_true.mpr
  intro i mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 30000000 in
private theorem closed88 :
  ([88, 89, 90, 91, 92, 93, 94, 95] : List ℕ).all (
    let seed : ℕ := 0x48044320240a08320941220a41804a4180110c04120ca41020000a2410812092c00d86424812004d02880434010182412824414814804820022130406980032084520004802c10c860a00a0112520922514480906810c044200b09104000240a0ca0006112100104816814802586100822902002484590424080130100020c14882402d20410490014000d040a40a29140128040a0c94186512422194032010120100100c061061020004a44268121008801904800841028224148929860004a2020c90116802186030014084c309064040208805321a0110002114030024004424990912486084c90804522c004208861104309204a44028024001020a00901865328244908a0004d00484520436980800084524002982c02c801348348924000a04204901904005a0104422812000926094022080c32920584896084810484000814196800880530082090932c04024880906002d20430092900c10480424430800112186430c32100100d025808260901300264b0400802832ca0114086810c02502190024884520582024894810c20c26584822006d10100480c061828329260008360045120a41a00101840128241140a2180032502084490880522502034c108144309a25a48b0810510182004ca2100800522094092094d204a6400c14916022c044a0020110d301821b0484086122d22400c06012410da40808821069009244304340069004265940a28948220825b0826896810804490000982d32c02104c94112422180124496804c309865048928125108a00b40b4086c304205148a48844225064b08349921324240304a2882d129861144a48961205a0434c92196820d864a4c32816d129a64b4cb6e
    let ds := ((List.range 5000).filter seed.testBit).map (fun i => 2*i+1)
    let taps := (List.range 559).filter seed.testBit
    let spacing := fun (k d : ℕ) => Nat.rec (motive := fun _ => ℕ) 1 (fun i v => v ||| (v <<< (2^i*d))) k
    let width : ℕ := 131630
    let mark := fun (b d : ℕ) =>
      if d*d ≤ 2*(b+width)+1 then
        spacing ((Nat.log2 ((width+10000)/d)).succ) d >>> ((b+(d+1)/2)%d)
      else 0
    let marks := fun (b : ℕ) => ds.foldr (fun d v => mark b d ||| v) 0
    let bits := fun (b : ℕ) =>
      let ones := (1 <<< width)-1
      (ones ^^^ (marks b &&& ones)) ||| (seed >>> b)
    let force := fun (v : ℕ) (k : ℕ → Bool) => match v with | 0 => k 0 | a+1 => k (a+1)
    let collect := fun (v : ℕ) => taps.foldr (fun i acc => (v >>> i) ||| acc) 0
    let base := fun (b : ℕ) => 1+131072*b
    let high := fun (b : ℕ) => min 131072 (50000001-base b)
    let test := fun (b : ℕ) => force (bits (base b)) fun v =>
      let goal := (1 <<< high b)-1
      decide ((collect v &&& goal) = goal)
    test
  ) = true := by
  apply List.all_eq_true.mpr
  intro i mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 30000000 in
private theorem closed96 :
  ([96, 97, 98, 99, 100, 101, 102, 103] : List ℕ).all (
    let seed : ℕ := 0x48044320240a08320941220a41804a4180110c04120ca41020000a2410812092c00d86424812004d02880434010182412824414814804820022130406980032084520004802c10c860a00a0112520922514480906810c044200b09104000240a0ca0006112100104816814802586100822902002484590424080130100020c14882402d20410490014000d040a40a29140128040a0c94186512422194032010120100100c061061020004a44268121008801904800841028224148929860004a2020c90116802186030014084c309064040208805321a0110002114030024004424990912486084c90804522c004208861104309204a44028024001020a00901865328244908a0004d00484520436980800084524002982c02c801348348924000a04204901904005a0104422812000926094022080c32920584896084810484000814196800880530082090932c04024880906002d20430092900c10480424430800112186430c32100100d025808260901300264b0400802832ca0114086810c02502190024884520582024894810c20c26584822006d10100480c061828329260008360045120a41a00101840128241140a2180032502084490880522502034c108144309a25a48b0810510182004ca2100800522094092094d204a6400c14916022c044a0020110d301821b0484086122d22400c06012410da40808821069009244304340069004265940a28948220825b0826896810804490000982d32c02104c94112422180124496804c309865048928125108a00b40b4086c304205148a48844225064b08349921324240304a2882d129861144a48961205a0434c92196820d864a4c32816d129a64b4cb6e
    let ds := ((List.range 5000).filter seed.testBit).map (fun i => 2*i+1)
    let taps := (List.range 559).filter seed.testBit
    let spacing := fun (k d : ℕ) => Nat.rec (motive := fun _ => ℕ) 1 (fun i v => v ||| (v <<< (2^i*d))) k
    let width : ℕ := 131630
    let mark := fun (b d : ℕ) =>
      if d*d ≤ 2*(b+width)+1 then
        spacing ((Nat.log2 ((width+10000)/d)).succ) d >>> ((b+(d+1)/2)%d)
      else 0
    let marks := fun (b : ℕ) => ds.foldr (fun d v => mark b d ||| v) 0
    let bits := fun (b : ℕ) =>
      let ones := (1 <<< width)-1
      (ones ^^^ (marks b &&& ones)) ||| (seed >>> b)
    let force := fun (v : ℕ) (k : ℕ → Bool) => match v with | 0 => k 0 | a+1 => k (a+1)
    let collect := fun (v : ℕ) => taps.foldr (fun i acc => (v >>> i) ||| acc) 0
    let base := fun (b : ℕ) => 1+131072*b
    let high := fun (b : ℕ) => min 131072 (50000001-base b)
    let test := fun (b : ℕ) => force (bits (base b)) fun v =>
      let goal := (1 <<< high b)-1
      decide ((collect v &&& goal) = goal)
    test
  ) = true := by
  apply List.all_eq_true.mpr
  intro i mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 30000000 in
private theorem closed104 :
  ([104, 105, 106, 107, 108, 109, 110, 111] : List ℕ).all (
    let seed : ℕ := 0x48044320240a08320941220a41804a4180110c04120ca41020000a2410812092c00d86424812004d02880434010182412824414814804820022130406980032084520004802c10c860a00a0112520922514480906810c044200b09104000240a0ca0006112100104816814802586100822902002484590424080130100020c14882402d20410490014000d040a40a29140128040a0c94186512422194032010120100100c061061020004a44268121008801904800841028224148929860004a2020c90116802186030014084c309064040208805321a0110002114030024004424990912486084c90804522c004208861104309204a44028024001020a00901865328244908a0004d00484520436980800084524002982c02c801348348924000a04204901904005a0104422812000926094022080c32920584896084810484000814196800880530082090932c04024880906002d20430092900c10480424430800112186430c32100100d025808260901300264b0400802832ca0114086810c02502190024884520582024894810c20c26584822006d10100480c061828329260008360045120a41a00101840128241140a2180032502084490880522502034c108144309a25a48b0810510182004ca2100800522094092094d204a6400c14916022c044a0020110d301821b0484086122d22400c06012410da40808821069009244304340069004265940a28948220825b0826896810804490000982d32c02104c94112422180124496804c309865048928125108a00b40b4086c304205148a48844225064b08349921324240304a2882d129861144a48961205a0434c92196820d864a4c32816d129a64b4cb6e
    let ds := ((List.range 5000).filter seed.testBit).map (fun i => 2*i+1)
    let taps := (List.range 559).filter seed.testBit
    let spacing := fun (k d : ℕ) => Nat.rec (motive := fun _ => ℕ) 1 (fun i v => v ||| (v <<< (2^i*d))) k
    let width : ℕ := 131630
    let mark := fun (b d : ℕ) =>
      if d*d ≤ 2*(b+width)+1 then
        spacing ((Nat.log2 ((width+10000)/d)).succ) d >>> ((b+(d+1)/2)%d)
      else 0
    let marks := fun (b : ℕ) => ds.foldr (fun d v => mark b d ||| v) 0
    let bits := fun (b : ℕ) =>
      let ones := (1 <<< width)-1
      (ones ^^^ (marks b &&& ones)) ||| (seed >>> b)
    let force := fun (v : ℕ) (k : ℕ → Bool) => match v with | 0 => k 0 | a+1 => k (a+1)
    let collect := fun (v : ℕ) => taps.foldr (fun i acc => (v >>> i) ||| acc) 0
    let base := fun (b : ℕ) => 1+131072*b
    let high := fun (b : ℕ) => min 131072 (50000001-base b)
    let test := fun (b : ℕ) => force (bits (base b)) fun v =>
      let goal := (1 <<< high b)-1
      decide ((collect v &&& goal) = goal)
    test
  ) = true := by
  apply List.all_eq_true.mpr
  intro i mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 30000000 in
private theorem closed112 :
  ([112, 113, 114, 115, 116, 117, 118, 119] : List ℕ).all (
    let seed : ℕ := 0x48044320240a08320941220a41804a4180110c04120ca41020000a2410812092c00d86424812004d02880434010182412824414814804820022130406980032084520004802c10c860a00a0112520922514480906810c044200b09104000240a0ca0006112100104816814802586100822902002484590424080130100020c14882402d20410490014000d040a40a29140128040a0c94186512422194032010120100100c061061020004a44268121008801904800841028224148929860004a2020c90116802186030014084c309064040208805321a0110002114030024004424990912486084c90804522c004208861104309204a44028024001020a00901865328244908a0004d00484520436980800084524002982c02c801348348924000a04204901904005a0104422812000926094022080c32920584896084810484000814196800880530082090932c04024880906002d20430092900c10480424430800112186430c32100100d025808260901300264b0400802832ca0114086810c02502190024884520582024894810c20c26584822006d10100480c061828329260008360045120a41a00101840128241140a2180032502084490880522502034c108144309a25a48b0810510182004ca2100800522094092094d204a6400c14916022c044a0020110d301821b0484086122d22400c06012410da40808821069009244304340069004265940a28948220825b0826896810804490000982d32c02104c94112422180124496804c309865048928125108a00b40b4086c304205148a48844225064b08349921324240304a2882d129861144a48961205a0434c92196820d864a4c32816d129a64b4cb6e
    let ds := ((List.range 5000).filter seed.testBit).map (fun i => 2*i+1)
    let taps := (List.range 559).filter seed.testBit
    let spacing := fun (k d : ℕ) => Nat.rec (motive := fun _ => ℕ) 1 (fun i v => v ||| (v <<< (2^i*d))) k
    let width : ℕ := 131630
    let mark := fun (b d : ℕ) =>
      if d*d ≤ 2*(b+width)+1 then
        spacing ((Nat.log2 ((width+10000)/d)).succ) d >>> ((b+(d+1)/2)%d)
      else 0
    let marks := fun (b : ℕ) => ds.foldr (fun d v => mark b d ||| v) 0
    let bits := fun (b : ℕ) =>
      let ones := (1 <<< width)-1
      (ones ^^^ (marks b &&& ones)) ||| (seed >>> b)
    let force := fun (v : ℕ) (k : ℕ → Bool) => match v with | 0 => k 0 | a+1 => k (a+1)
    let collect := fun (v : ℕ) => taps.foldr (fun i acc => (v >>> i) ||| acc) 0
    let base := fun (b : ℕ) => 1+131072*b
    let high := fun (b : ℕ) => min 131072 (50000001-base b)
    let test := fun (b : ℕ) => force (bits (base b)) fun v =>
      let goal := (1 <<< high b)-1
      decide ((collect v &&& goal) = goal)
    test
  ) = true := by
  apply List.all_eq_true.mpr
  intro i mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 30000000 in
private theorem closed120 :
  ([120, 121, 122, 123, 124, 125, 126, 127] : List ℕ).all (
    let seed : ℕ := 0x48044320240a08320941220a41804a4180110c04120ca41020000a2410812092c00d86424812004d02880434010182412824414814804820022130406980032084520004802c10c860a00a0112520922514480906810c044200b09104000240a0ca0006112100104816814802586100822902002484590424080130100020c14882402d20410490014000d040a40a29140128040a0c94186512422194032010120100100c061061020004a44268121008801904800841028224148929860004a2020c90116802186030014084c309064040208805321a0110002114030024004424990912486084c90804522c004208861104309204a44028024001020a00901865328244908a0004d00484520436980800084524002982c02c801348348924000a04204901904005a0104422812000926094022080c32920584896084810484000814196800880530082090932c04024880906002d20430092900c10480424430800112186430c32100100d025808260901300264b0400802832ca0114086810c02502190024884520582024894810c20c26584822006d10100480c061828329260008360045120a41a00101840128241140a2180032502084490880522502034c108144309a25a48b0810510182004ca2100800522094092094d204a6400c14916022c044a0020110d301821b0484086122d22400c06012410da40808821069009244304340069004265940a28948220825b0826896810804490000982d32c02104c94112422180124496804c309865048928125108a00b40b4086c304205148a48844225064b08349921324240304a2882d129861144a48961205a0434c92196820d864a4c32816d129a64b4cb6e
    let ds := ((List.range 5000).filter seed.testBit).map (fun i => 2*i+1)
    let taps := (List.range 559).filter seed.testBit
    let spacing := fun (k d : ℕ) => Nat.rec (motive := fun _ => ℕ) 1 (fun i v => v ||| (v <<< (2^i*d))) k
    let width : ℕ := 131630
    let mark := fun (b d : ℕ) =>
      if d*d ≤ 2*(b+width)+1 then
        spacing ((Nat.log2 ((width+10000)/d)).succ) d >>> ((b+(d+1)/2)%d)
      else 0
    let marks := fun (b : ℕ) => ds.foldr (fun d v => mark b d ||| v) 0
    let bits := fun (b : ℕ) =>
      let ones := (1 <<< width)-1
      (ones ^^^ (marks b &&& ones)) ||| (seed >>> b)
    let force := fun (v : ℕ) (k : ℕ → Bool) => match v with | 0 => k 0 | a+1 => k (a+1)
    let collect := fun (v : ℕ) => taps.foldr (fun i acc => (v >>> i) ||| acc) 0
    let base := fun (b : ℕ) => 1+131072*b
    let high := fun (b : ℕ) => min 131072 (50000001-base b)
    let test := fun (b : ℕ) => force (bits (base b)) fun v =>
      let goal := (1 <<< high b)-1
      decide ((collect v &&& goal) = goal)
    test
  ) = true := by
  apply List.all_eq_true.mpr
  intro i mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 30000000 in
private theorem closed128 :
  ([128, 129, 130, 131, 132, 133, 134, 135] : List ℕ).all (
    let seed : ℕ := 0x48044320240a08320941220a41804a4180110c04120ca41020000a2410812092c00d86424812004d02880434010182412824414814804820022130406980032084520004802c10c860a00a0112520922514480906810c044200b09104000240a0ca0006112100104816814802586100822902002484590424080130100020c14882402d20410490014000d040a40a29140128040a0c94186512422194032010120100100c061061020004a44268121008801904800841028224148929860004a2020c90116802186030014084c309064040208805321a0110002114030024004424990912486084c90804522c004208861104309204a44028024001020a00901865328244908a0004d00484520436980800084524002982c02c801348348924000a04204901904005a0104422812000926094022080c32920584896084810484000814196800880530082090932c04024880906002d20430092900c10480424430800112186430c32100100d025808260901300264b0400802832ca0114086810c02502190024884520582024894810c20c26584822006d10100480c061828329260008360045120a41a00101840128241140a2180032502084490880522502034c108144309a25a48b0810510182004ca2100800522094092094d204a6400c14916022c044a0020110d301821b0484086122d22400c06012410da40808821069009244304340069004265940a28948220825b0826896810804490000982d32c02104c94112422180124496804c309865048928125108a00b40b4086c304205148a48844225064b08349921324240304a2882d129861144a48961205a0434c92196820d864a4c32816d129a64b4cb6e
    let ds := ((List.range 5000).filter seed.testBit).map (fun i => 2*i+1)
    let taps := (List.range 559).filter seed.testBit
    let spacing := fun (k d : ℕ) => Nat.rec (motive := fun _ => ℕ) 1 (fun i v => v ||| (v <<< (2^i*d))) k
    let width : ℕ := 131630
    let mark := fun (b d : ℕ) =>
      if d*d ≤ 2*(b+width)+1 then
        spacing ((Nat.log2 ((width+10000)/d)).succ) d >>> ((b+(d+1)/2)%d)
      else 0
    let marks := fun (b : ℕ) => ds.foldr (fun d v => mark b d ||| v) 0
    let bits := fun (b : ℕ) =>
      let ones := (1 <<< width)-1
      (ones ^^^ (marks b &&& ones)) ||| (seed >>> b)
    let force := fun (v : ℕ) (k : ℕ → Bool) => match v with | 0 => k 0 | a+1 => k (a+1)
    let collect := fun (v : ℕ) => taps.foldr (fun i acc => (v >>> i) ||| acc) 0
    let base := fun (b : ℕ) => 1+131072*b
    let high := fun (b : ℕ) => min 131072 (50000001-base b)
    let test := fun (b : ℕ) => force (bits (base b)) fun v =>
      let goal := (1 <<< high b)-1
      decide ((collect v &&& goal) = goal)
    test
  ) = true := by
  apply List.all_eq_true.mpr
  intro i mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 30000000 in
private theorem closed136 :
  ([136, 137, 138, 139, 140, 141, 142, 143] : List ℕ).all (
    let seed : ℕ := 0x48044320240a08320941220a41804a4180110c04120ca41020000a2410812092c00d86424812004d02880434010182412824414814804820022130406980032084520004802c10c860a00a0112520922514480906810c044200b09104000240a0ca0006112100104816814802586100822902002484590424080130100020c14882402d20410490014000d040a40a29140128040a0c94186512422194032010120100100c061061020004a44268121008801904800841028224148929860004a2020c90116802186030014084c309064040208805321a0110002114030024004424990912486084c90804522c004208861104309204a44028024001020a00901865328244908a0004d00484520436980800084524002982c02c801348348924000a04204901904005a0104422812000926094022080c32920584896084810484000814196800880530082090932c04024880906002d20430092900c10480424430800112186430c32100100d025808260901300264b0400802832ca0114086810c02502190024884520582024894810c20c26584822006d10100480c061828329260008360045120a41a00101840128241140a2180032502084490880522502034c108144309a25a48b0810510182004ca2100800522094092094d204a6400c14916022c044a0020110d301821b0484086122d22400c06012410da40808821069009244304340069004265940a28948220825b0826896810804490000982d32c02104c94112422180124496804c309865048928125108a00b40b4086c304205148a48844225064b08349921324240304a2882d129861144a48961205a0434c92196820d864a4c32816d129a64b4cb6e
    let ds := ((List.range 5000).filter seed.testBit).map (fun i => 2*i+1)
    let taps := (List.range 559).filter seed.testBit
    let spacing := fun (k d : ℕ) => Nat.rec (motive := fun _ => ℕ) 1 (fun i v => v ||| (v <<< (2^i*d))) k
    let width : ℕ := 131630
    let mark := fun (b d : ℕ) =>
      if d*d ≤ 2*(b+width)+1 then
        spacing ((Nat.log2 ((width+10000)/d)).succ) d >>> ((b+(d+1)/2)%d)
      else 0
    let marks := fun (b : ℕ) => ds.foldr (fun d v => mark b d ||| v) 0
    let bits := fun (b : ℕ) =>
      let ones := (1 <<< width)-1
      (ones ^^^ (marks b &&& ones)) ||| (seed >>> b)
    let force := fun (v : ℕ) (k : ℕ → Bool) => match v with | 0 => k 0 | a+1 => k (a+1)
    let collect := fun (v : ℕ) => taps.foldr (fun i acc => (v >>> i) ||| acc) 0
    let base := fun (b : ℕ) => 1+131072*b
    let high := fun (b : ℕ) => min 131072 (50000001-base b)
    let test := fun (b : ℕ) => force (bits (base b)) fun v =>
      let goal := (1 <<< high b)-1
      decide ((collect v &&& goal) = goal)
    test
  ) = true := by
  apply List.all_eq_true.mpr
  intro i mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 30000000 in
private theorem closed144 :
  ([144, 145, 146, 147, 148, 149, 150, 151] : List ℕ).all (
    let seed : ℕ := 0x48044320240a08320941220a41804a4180110c04120ca41020000a2410812092c00d86424812004d02880434010182412824414814804820022130406980032084520004802c10c860a00a0112520922514480906810c044200b09104000240a0ca0006112100104816814802586100822902002484590424080130100020c14882402d20410490014000d040a40a29140128040a0c94186512422194032010120100100c061061020004a44268121008801904800841028224148929860004a2020c90116802186030014084c309064040208805321a0110002114030024004424990912486084c90804522c004208861104309204a44028024001020a00901865328244908a0004d00484520436980800084524002982c02c801348348924000a04204901904005a0104422812000926094022080c32920584896084810484000814196800880530082090932c04024880906002d20430092900c10480424430800112186430c32100100d025808260901300264b0400802832ca0114086810c02502190024884520582024894810c20c26584822006d10100480c061828329260008360045120a41a00101840128241140a2180032502084490880522502034c108144309a25a48b0810510182004ca2100800522094092094d204a6400c14916022c044a0020110d301821b0484086122d22400c06012410da40808821069009244304340069004265940a28948220825b0826896810804490000982d32c02104c94112422180124496804c309865048928125108a00b40b4086c304205148a48844225064b08349921324240304a2882d129861144a48961205a0434c92196820d864a4c32816d129a64b4cb6e
    let ds := ((List.range 5000).filter seed.testBit).map (fun i => 2*i+1)
    let taps := (List.range 559).filter seed.testBit
    let spacing := fun (k d : ℕ) => Nat.rec (motive := fun _ => ℕ) 1 (fun i v => v ||| (v <<< (2^i*d))) k
    let width : ℕ := 131630
    let mark := fun (b d : ℕ) =>
      if d*d ≤ 2*(b+width)+1 then
        spacing ((Nat.log2 ((width+10000)/d)).succ) d >>> ((b+(d+1)/2)%d)
      else 0
    let marks := fun (b : ℕ) => ds.foldr (fun d v => mark b d ||| v) 0
    let bits := fun (b : ℕ) =>
      let ones := (1 <<< width)-1
      (ones ^^^ (marks b &&& ones)) ||| (seed >>> b)
    let force := fun (v : ℕ) (k : ℕ → Bool) => match v with | 0 => k 0 | a+1 => k (a+1)
    let collect := fun (v : ℕ) => taps.foldr (fun i acc => (v >>> i) ||| acc) 0
    let base := fun (b : ℕ) => 1+131072*b
    let high := fun (b : ℕ) => min 131072 (50000001-base b)
    let test := fun (b : ℕ) => force (bits (base b)) fun v =>
      let goal := (1 <<< high b)-1
      decide ((collect v &&& goal) = goal)
    test
  ) = true := by
  apply List.all_eq_true.mpr
  intro i mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 30000000 in
private theorem closed152 :
  ([152, 153, 154, 155, 156, 157, 158, 159] : List ℕ).all (
    let seed : ℕ := 0x48044320240a08320941220a41804a4180110c04120ca41020000a2410812092c00d86424812004d02880434010182412824414814804820022130406980032084520004802c10c860a00a0112520922514480906810c044200b09104000240a0ca0006112100104816814802586100822902002484590424080130100020c14882402d20410490014000d040a40a29140128040a0c94186512422194032010120100100c061061020004a44268121008801904800841028224148929860004a2020c90116802186030014084c309064040208805321a0110002114030024004424990912486084c90804522c004208861104309204a44028024001020a00901865328244908a0004d00484520436980800084524002982c02c801348348924000a04204901904005a0104422812000926094022080c32920584896084810484000814196800880530082090932c04024880906002d20430092900c10480424430800112186430c32100100d025808260901300264b0400802832ca0114086810c02502190024884520582024894810c20c26584822006d10100480c061828329260008360045120a41a00101840128241140a2180032502084490880522502034c108144309a25a48b0810510182004ca2100800522094092094d204a6400c14916022c044a0020110d301821b0484086122d22400c06012410da40808821069009244304340069004265940a28948220825b0826896810804490000982d32c02104c94112422180124496804c309865048928125108a00b40b4086c304205148a48844225064b08349921324240304a2882d129861144a48961205a0434c92196820d864a4c32816d129a64b4cb6e
    let ds := ((List.range 5000).filter seed.testBit).map (fun i => 2*i+1)
    let taps := (List.range 559).filter seed.testBit
    let spacing := fun (k d : ℕ) => Nat.rec (motive := fun _ => ℕ) 1 (fun i v => v ||| (v <<< (2^i*d))) k
    let width : ℕ := 131630
    let mark := fun (b d : ℕ) =>
      if d*d ≤ 2*(b+width)+1 then
        spacing ((Nat.log2 ((width+10000)/d)).succ) d >>> ((b+(d+1)/2)%d)
      else 0
    let marks := fun (b : ℕ) => ds.foldr (fun d v => mark b d ||| v) 0
    let bits := fun (b : ℕ) =>
      let ones := (1 <<< width)-1
      (ones ^^^ (marks b &&& ones)) ||| (seed >>> b)
    let force := fun (v : ℕ) (k : ℕ → Bool) => match v with | 0 => k 0 | a+1 => k (a+1)
    let collect := fun (v : ℕ) => taps.foldr (fun i acc => (v >>> i) ||| acc) 0
    let base := fun (b : ℕ) => 1+131072*b
    let high := fun (b : ℕ) => min 131072 (50000001-base b)
    let test := fun (b : ℕ) => force (bits (base b)) fun v =>
      let goal := (1 <<< high b)-1
      decide ((collect v &&& goal) = goal)
    test
  ) = true := by
  apply List.all_eq_true.mpr
  intro i mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 30000000 in
private theorem closed160 :
  ([160, 161, 162, 163, 164, 165, 166, 167] : List ℕ).all (
    let seed : ℕ := 0x48044320240a08320941220a41804a4180110c04120ca41020000a2410812092c00d86424812004d02880434010182412824414814804820022130406980032084520004802c10c860a00a0112520922514480906810c044200b09104000240a0ca0006112100104816814802586100822902002484590424080130100020c14882402d20410490014000d040a40a29140128040a0c94186512422194032010120100100c061061020004a44268121008801904800841028224148929860004a2020c90116802186030014084c309064040208805321a0110002114030024004424990912486084c90804522c004208861104309204a44028024001020a00901865328244908a0004d00484520436980800084524002982c02c801348348924000a04204901904005a0104422812000926094022080c32920584896084810484000814196800880530082090932c04024880906002d20430092900c10480424430800112186430c32100100d025808260901300264b0400802832ca0114086810c02502190024884520582024894810c20c26584822006d10100480c061828329260008360045120a41a00101840128241140a2180032502084490880522502034c108144309a25a48b0810510182004ca2100800522094092094d204a6400c14916022c044a0020110d301821b0484086122d22400c06012410da40808821069009244304340069004265940a28948220825b0826896810804490000982d32c02104c94112422180124496804c309865048928125108a00b40b4086c304205148a48844225064b08349921324240304a2882d129861144a48961205a0434c92196820d864a4c32816d129a64b4cb6e
    let ds := ((List.range 5000).filter seed.testBit).map (fun i => 2*i+1)
    let taps := (List.range 559).filter seed.testBit
    let spacing := fun (k d : ℕ) => Nat.rec (motive := fun _ => ℕ) 1 (fun i v => v ||| (v <<< (2^i*d))) k
    let width : ℕ := 131630
    let mark := fun (b d : ℕ) =>
      if d*d ≤ 2*(b+width)+1 then
        spacing ((Nat.log2 ((width+10000)/d)).succ) d >>> ((b+(d+1)/2)%d)
      else 0
    let marks := fun (b : ℕ) => ds.foldr (fun d v => mark b d ||| v) 0
    let bits := fun (b : ℕ) =>
      let ones := (1 <<< width)-1
      (ones ^^^ (marks b &&& ones)) ||| (seed >>> b)
    let force := fun (v : ℕ) (k : ℕ → Bool) => match v with | 0 => k 0 | a+1 => k (a+1)
    let collect := fun (v : ℕ) => taps.foldr (fun i acc => (v >>> i) ||| acc) 0
    let base := fun (b : ℕ) => 1+131072*b
    let high := fun (b : ℕ) => min 131072 (50000001-base b)
    let test := fun (b : ℕ) => force (bits (base b)) fun v =>
      let goal := (1 <<< high b)-1
      decide ((collect v &&& goal) = goal)
    test
  ) = true := by
  apply List.all_eq_true.mpr
  intro i mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 30000000 in
private theorem closed168 :
  ([168, 169, 170, 171, 172, 173, 174, 175] : List ℕ).all (
    let seed : ℕ := 0x48044320240a08320941220a41804a4180110c04120ca41020000a2410812092c00d86424812004d02880434010182412824414814804820022130406980032084520004802c10c860a00a0112520922514480906810c044200b09104000240a0ca0006112100104816814802586100822902002484590424080130100020c14882402d20410490014000d040a40a29140128040a0c94186512422194032010120100100c061061020004a44268121008801904800841028224148929860004a2020c90116802186030014084c309064040208805321a0110002114030024004424990912486084c90804522c004208861104309204a44028024001020a00901865328244908a0004d00484520436980800084524002982c02c801348348924000a04204901904005a0104422812000926094022080c32920584896084810484000814196800880530082090932c04024880906002d20430092900c10480424430800112186430c32100100d025808260901300264b0400802832ca0114086810c02502190024884520582024894810c20c26584822006d10100480c061828329260008360045120a41a00101840128241140a2180032502084490880522502034c108144309a25a48b0810510182004ca2100800522094092094d204a6400c14916022c044a0020110d301821b0484086122d22400c06012410da40808821069009244304340069004265940a28948220825b0826896810804490000982d32c02104c94112422180124496804c309865048928125108a00b40b4086c304205148a48844225064b08349921324240304a2882d129861144a48961205a0434c92196820d864a4c32816d129a64b4cb6e
    let ds := ((List.range 5000).filter seed.testBit).map (fun i => 2*i+1)
    let taps := (List.range 559).filter seed.testBit
    let spacing := fun (k d : ℕ) => Nat.rec (motive := fun _ => ℕ) 1 (fun i v => v ||| (v <<< (2^i*d))) k
    let width : ℕ := 131630
    let mark := fun (b d : ℕ) =>
      if d*d ≤ 2*(b+width)+1 then
        spacing ((Nat.log2 ((width+10000)/d)).succ) d >>> ((b+(d+1)/2)%d)
      else 0
    let marks := fun (b : ℕ) => ds.foldr (fun d v => mark b d ||| v) 0
    let bits := fun (b : ℕ) =>
      let ones := (1 <<< width)-1
      (ones ^^^ (marks b &&& ones)) ||| (seed >>> b)
    let force := fun (v : ℕ) (k : ℕ → Bool) => match v with | 0 => k 0 | a+1 => k (a+1)
    let collect := fun (v : ℕ) => taps.foldr (fun i acc => (v >>> i) ||| acc) 0
    let base := fun (b : ℕ) => 1+131072*b
    let high := fun (b : ℕ) => min 131072 (50000001-base b)
    let test := fun (b : ℕ) => force (bits (base b)) fun v =>
      let goal := (1 <<< high b)-1
      decide ((collect v &&& goal) = goal)
    test
  ) = true := by
  apply List.all_eq_true.mpr
  intro i mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 30000000 in
private theorem closed176 :
  ([176, 177, 178, 179, 180, 181, 182, 183] : List ℕ).all (
    let seed : ℕ := 0x48044320240a08320941220a41804a4180110c04120ca41020000a2410812092c00d86424812004d02880434010182412824414814804820022130406980032084520004802c10c860a00a0112520922514480906810c044200b09104000240a0ca0006112100104816814802586100822902002484590424080130100020c14882402d20410490014000d040a40a29140128040a0c94186512422194032010120100100c061061020004a44268121008801904800841028224148929860004a2020c90116802186030014084c309064040208805321a0110002114030024004424990912486084c90804522c004208861104309204a44028024001020a00901865328244908a0004d00484520436980800084524002982c02c801348348924000a04204901904005a0104422812000926094022080c32920584896084810484000814196800880530082090932c04024880906002d20430092900c10480424430800112186430c32100100d025808260901300264b0400802832ca0114086810c02502190024884520582024894810c20c26584822006d10100480c061828329260008360045120a41a00101840128241140a2180032502084490880522502034c108144309a25a48b0810510182004ca2100800522094092094d204a6400c14916022c044a0020110d301821b0484086122d22400c06012410da40808821069009244304340069004265940a28948220825b0826896810804490000982d32c02104c94112422180124496804c309865048928125108a00b40b4086c304205148a48844225064b08349921324240304a2882d129861144a48961205a0434c92196820d864a4c32816d129a64b4cb6e
    let ds := ((List.range 5000).filter seed.testBit).map (fun i => 2*i+1)
    let taps := (List.range 559).filter seed.testBit
    let spacing := fun (k d : ℕ) => Nat.rec (motive := fun _ => ℕ) 1 (fun i v => v ||| (v <<< (2^i*d))) k
    let width : ℕ := 131630
    let mark := fun (b d : ℕ) =>
      if d*d ≤ 2*(b+width)+1 then
        spacing ((Nat.log2 ((width+10000)/d)).succ) d >>> ((b+(d+1)/2)%d)
      else 0
    let marks := fun (b : ℕ) => ds.foldr (fun d v => mark b d ||| v) 0
    let bits := fun (b : ℕ) =>
      let ones := (1 <<< width)-1
      (ones ^^^ (marks b &&& ones)) ||| (seed >>> b)
    let force := fun (v : ℕ) (k : ℕ → Bool) => match v with | 0 => k 0 | a+1 => k (a+1)
    let collect := fun (v : ℕ) => taps.foldr (fun i acc => (v >>> i) ||| acc) 0
    let base := fun (b : ℕ) => 1+131072*b
    let high := fun (b : ℕ) => min 131072 (50000001-base b)
    let test := fun (b : ℕ) => force (bits (base b)) fun v =>
      let goal := (1 <<< high b)-1
      decide ((collect v &&& goal) = goal)
    test
  ) = true := by
  apply List.all_eq_true.mpr
  intro i mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 30000000 in
private theorem closed184 :
  ([184, 185, 186, 187, 188, 189, 190, 191] : List ℕ).all (
    let seed : ℕ := 0x48044320240a08320941220a41804a4180110c04120ca41020000a2410812092c00d86424812004d02880434010182412824414814804820022130406980032084520004802c10c860a00a0112520922514480906810c044200b09104000240a0ca0006112100104816814802586100822902002484590424080130100020c14882402d20410490014000d040a40a29140128040a0c94186512422194032010120100100c061061020004a44268121008801904800841028224148929860004a2020c90116802186030014084c309064040208805321a0110002114030024004424990912486084c90804522c004208861104309204a44028024001020a00901865328244908a0004d00484520436980800084524002982c02c801348348924000a04204901904005a0104422812000926094022080c32920584896084810484000814196800880530082090932c04024880906002d20430092900c10480424430800112186430c32100100d025808260901300264b0400802832ca0114086810c02502190024884520582024894810c20c26584822006d10100480c061828329260008360045120a41a00101840128241140a2180032502084490880522502034c108144309a25a48b0810510182004ca2100800522094092094d204a6400c14916022c044a0020110d301821b0484086122d22400c06012410da40808821069009244304340069004265940a28948220825b0826896810804490000982d32c02104c94112422180124496804c309865048928125108a00b40b4086c304205148a48844225064b08349921324240304a2882d129861144a48961205a0434c92196820d864a4c32816d129a64b4cb6e
    let ds := ((List.range 5000).filter seed.testBit).map (fun i => 2*i+1)
    let taps := (List.range 559).filter seed.testBit
    let spacing := fun (k d : ℕ) => Nat.rec (motive := fun _ => ℕ) 1 (fun i v => v ||| (v <<< (2^i*d))) k
    let width : ℕ := 131630
    let mark := fun (b d : ℕ) =>
      if d*d ≤ 2*(b+width)+1 then
        spacing ((Nat.log2 ((width+10000)/d)).succ) d >>> ((b+(d+1)/2)%d)
      else 0
    let marks := fun (b : ℕ) => ds.foldr (fun d v => mark b d ||| v) 0
    let bits := fun (b : ℕ) =>
      let ones := (1 <<< width)-1
      (ones ^^^ (marks b &&& ones)) ||| (seed >>> b)
    let force := fun (v : ℕ) (k : ℕ → Bool) => match v with | 0 => k 0 | a+1 => k (a+1)
    let collect := fun (v : ℕ) => taps.foldr (fun i acc => (v >>> i) ||| acc) 0
    let base := fun (b : ℕ) => 1+131072*b
    let high := fun (b : ℕ) => min 131072 (50000001-base b)
    let test := fun (b : ℕ) => force (bits (base b)) fun v =>
      let goal := (1 <<< high b)-1
      decide ((collect v &&& goal) = goal)
    test
  ) = true := by
  apply List.all_eq_true.mpr
  intro i mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 30000000 in
private theorem closed192 :
  ([192, 193, 194, 195, 196, 197, 198, 199] : List ℕ).all (
    let seed : ℕ := 0x48044320240a08320941220a41804a4180110c04120ca41020000a2410812092c00d86424812004d02880434010182412824414814804820022130406980032084520004802c10c860a00a0112520922514480906810c044200b09104000240a0ca0006112100104816814802586100822902002484590424080130100020c14882402d20410490014000d040a40a29140128040a0c94186512422194032010120100100c061061020004a44268121008801904800841028224148929860004a2020c90116802186030014084c309064040208805321a0110002114030024004424990912486084c90804522c004208861104309204a44028024001020a00901865328244908a0004d00484520436980800084524002982c02c801348348924000a04204901904005a0104422812000926094022080c32920584896084810484000814196800880530082090932c04024880906002d20430092900c10480424430800112186430c32100100d025808260901300264b0400802832ca0114086810c02502190024884520582024894810c20c26584822006d10100480c061828329260008360045120a41a00101840128241140a2180032502084490880522502034c108144309a25a48b0810510182004ca2100800522094092094d204a6400c14916022c044a0020110d301821b0484086122d22400c06012410da40808821069009244304340069004265940a28948220825b0826896810804490000982d32c02104c94112422180124496804c309865048928125108a00b40b4086c304205148a48844225064b08349921324240304a2882d129861144a48961205a0434c92196820d864a4c32816d129a64b4cb6e
    let ds := ((List.range 5000).filter seed.testBit).map (fun i => 2*i+1)
    let taps := (List.range 559).filter seed.testBit
    let spacing := fun (k d : ℕ) => Nat.rec (motive := fun _ => ℕ) 1 (fun i v => v ||| (v <<< (2^i*d))) k
    let width : ℕ := 131630
    let mark := fun (b d : ℕ) =>
      if d*d ≤ 2*(b+width)+1 then
        spacing ((Nat.log2 ((width+10000)/d)).succ) d >>> ((b+(d+1)/2)%d)
      else 0
    let marks := fun (b : ℕ) => ds.foldr (fun d v => mark b d ||| v) 0
    let bits := fun (b : ℕ) =>
      let ones := (1 <<< width)-1
      (ones ^^^ (marks b &&& ones)) ||| (seed >>> b)
    let force := fun (v : ℕ) (k : ℕ → Bool) => match v with | 0 => k 0 | a+1 => k (a+1)
    let collect := fun (v : ℕ) => taps.foldr (fun i acc => (v >>> i) ||| acc) 0
    let base := fun (b : ℕ) => 1+131072*b
    let high := fun (b : ℕ) => min 131072 (50000001-base b)
    let test := fun (b : ℕ) => force (bits (base b)) fun v =>
      let goal := (1 <<< high b)-1
      decide ((collect v &&& goal) = goal)
    test
  ) = true := by
  apply List.all_eq_true.mpr
  intro i mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 30000000 in
private theorem closed200 :
  ([200, 201, 202, 203, 204, 205, 206, 207] : List ℕ).all (
    let seed : ℕ := 0x48044320240a08320941220a41804a4180110c04120ca41020000a2410812092c00d86424812004d02880434010182412824414814804820022130406980032084520004802c10c860a00a0112520922514480906810c044200b09104000240a0ca0006112100104816814802586100822902002484590424080130100020c14882402d20410490014000d040a40a29140128040a0c94186512422194032010120100100c061061020004a44268121008801904800841028224148929860004a2020c90116802186030014084c309064040208805321a0110002114030024004424990912486084c90804522c004208861104309204a44028024001020a00901865328244908a0004d00484520436980800084524002982c02c801348348924000a04204901904005a0104422812000926094022080c32920584896084810484000814196800880530082090932c04024880906002d20430092900c10480424430800112186430c32100100d025808260901300264b0400802832ca0114086810c02502190024884520582024894810c20c26584822006d10100480c061828329260008360045120a41a00101840128241140a2180032502084490880522502034c108144309a25a48b0810510182004ca2100800522094092094d204a6400c14916022c044a0020110d301821b0484086122d22400c06012410da40808821069009244304340069004265940a28948220825b0826896810804490000982d32c02104c94112422180124496804c309865048928125108a00b40b4086c304205148a48844225064b08349921324240304a2882d129861144a48961205a0434c92196820d864a4c32816d129a64b4cb6e
    let ds := ((List.range 5000).filter seed.testBit).map (fun i => 2*i+1)
    let taps := (List.range 559).filter seed.testBit
    let spacing := fun (k d : ℕ) => Nat.rec (motive := fun _ => ℕ) 1 (fun i v => v ||| (v <<< (2^i*d))) k
    let width : ℕ := 131630
    let mark := fun (b d : ℕ) =>
      if d*d ≤ 2*(b+width)+1 then
        spacing ((Nat.log2 ((width+10000)/d)).succ) d >>> ((b+(d+1)/2)%d)
      else 0
    let marks := fun (b : ℕ) => ds.foldr (fun d v => mark b d ||| v) 0
    let bits := fun (b : ℕ) =>
      let ones := (1 <<< width)-1
      (ones ^^^ (marks b &&& ones)) ||| (seed >>> b)
    let force := fun (v : ℕ) (k : ℕ → Bool) => match v with | 0 => k 0 | a+1 => k (a+1)
    let collect := fun (v : ℕ) => taps.foldr (fun i acc => (v >>> i) ||| acc) 0
    let base := fun (b : ℕ) => 1+131072*b
    let high := fun (b : ℕ) => min 131072 (50000001-base b)
    let test := fun (b : ℕ) => force (bits (base b)) fun v =>
      let goal := (1 <<< high b)-1
      decide ((collect v &&& goal) = goal)
    test
  ) = true := by
  apply List.all_eq_true.mpr
  intro i mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 30000000 in
private theorem closed208 :
  ([208, 209, 210, 211, 212, 213, 214, 215] : List ℕ).all (
    let seed : ℕ := 0x48044320240a08320941220a41804a4180110c04120ca41020000a2410812092c00d86424812004d02880434010182412824414814804820022130406980032084520004802c10c860a00a0112520922514480906810c044200b09104000240a0ca0006112100104816814802586100822902002484590424080130100020c14882402d20410490014000d040a40a29140128040a0c94186512422194032010120100100c061061020004a44268121008801904800841028224148929860004a2020c90116802186030014084c309064040208805321a0110002114030024004424990912486084c90804522c004208861104309204a44028024001020a00901865328244908a0004d00484520436980800084524002982c02c801348348924000a04204901904005a0104422812000926094022080c32920584896084810484000814196800880530082090932c04024880906002d20430092900c10480424430800112186430c32100100d025808260901300264b0400802832ca0114086810c02502190024884520582024894810c20c26584822006d10100480c061828329260008360045120a41a00101840128241140a2180032502084490880522502034c108144309a25a48b0810510182004ca2100800522094092094d204a6400c14916022c044a0020110d301821b0484086122d22400c06012410da40808821069009244304340069004265940a28948220825b0826896810804490000982d32c02104c94112422180124496804c309865048928125108a00b40b4086c304205148a48844225064b08349921324240304a2882d129861144a48961205a0434c92196820d864a4c32816d129a64b4cb6e
    let ds := ((List.range 5000).filter seed.testBit).map (fun i => 2*i+1)
    let taps := (List.range 559).filter seed.testBit
    let spacing := fun (k d : ℕ) => Nat.rec (motive := fun _ => ℕ) 1 (fun i v => v ||| (v <<< (2^i*d))) k
    let width : ℕ := 131630
    let mark := fun (b d : ℕ) =>
      if d*d ≤ 2*(b+width)+1 then
        spacing ((Nat.log2 ((width+10000)/d)).succ) d >>> ((b+(d+1)/2)%d)
      else 0
    let marks := fun (b : ℕ) => ds.foldr (fun d v => mark b d ||| v) 0
    let bits := fun (b : ℕ) =>
      let ones := (1 <<< width)-1
      (ones ^^^ (marks b &&& ones)) ||| (seed >>> b)
    let force := fun (v : ℕ) (k : ℕ → Bool) => match v with | 0 => k 0 | a+1 => k (a+1)
    let collect := fun (v : ℕ) => taps.foldr (fun i acc => (v >>> i) ||| acc) 0
    let base := fun (b : ℕ) => 1+131072*b
    let high := fun (b : ℕ) => min 131072 (50000001-base b)
    let test := fun (b : ℕ) => force (bits (base b)) fun v =>
      let goal := (1 <<< high b)-1
      decide ((collect v &&& goal) = goal)
    test
  ) = true := by
  apply List.all_eq_true.mpr
  intro i mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 30000000 in
private theorem closed216 :
  ([216, 217, 218, 219, 220, 221, 222, 223] : List ℕ).all (
    let seed : ℕ := 0x48044320240a08320941220a41804a4180110c04120ca41020000a2410812092c00d86424812004d02880434010182412824414814804820022130406980032084520004802c10c860a00a0112520922514480906810c044200b09104000240a0ca0006112100104816814802586100822902002484590424080130100020c14882402d20410490014000d040a40a29140128040a0c94186512422194032010120100100c061061020004a44268121008801904800841028224148929860004a2020c90116802186030014084c309064040208805321a0110002114030024004424990912486084c90804522c004208861104309204a44028024001020a00901865328244908a0004d00484520436980800084524002982c02c801348348924000a04204901904005a0104422812000926094022080c32920584896084810484000814196800880530082090932c04024880906002d20430092900c10480424430800112186430c32100100d025808260901300264b0400802832ca0114086810c02502190024884520582024894810c20c26584822006d10100480c061828329260008360045120a41a00101840128241140a2180032502084490880522502034c108144309a25a48b0810510182004ca2100800522094092094d204a6400c14916022c044a0020110d301821b0484086122d22400c06012410da40808821069009244304340069004265940a28948220825b0826896810804490000982d32c02104c94112422180124496804c309865048928125108a00b40b4086c304205148a48844225064b08349921324240304a2882d129861144a48961205a0434c92196820d864a4c32816d129a64b4cb6e
    let ds := ((List.range 5000).filter seed.testBit).map (fun i => 2*i+1)
    let taps := (List.range 559).filter seed.testBit
    let spacing := fun (k d : ℕ) => Nat.rec (motive := fun _ => ℕ) 1 (fun i v => v ||| (v <<< (2^i*d))) k
    let width : ℕ := 131630
    let mark := fun (b d : ℕ) =>
      if d*d ≤ 2*(b+width)+1 then
        spacing ((Nat.log2 ((width+10000)/d)).succ) d >>> ((b+(d+1)/2)%d)
      else 0
    let marks := fun (b : ℕ) => ds.foldr (fun d v => mark b d ||| v) 0
    let bits := fun (b : ℕ) =>
      let ones := (1 <<< width)-1
      (ones ^^^ (marks b &&& ones)) ||| (seed >>> b)
    let force := fun (v : ℕ) (k : ℕ → Bool) => match v with | 0 => k 0 | a+1 => k (a+1)
    let collect := fun (v : ℕ) => taps.foldr (fun i acc => (v >>> i) ||| acc) 0
    let base := fun (b : ℕ) => 1+131072*b
    let high := fun (b : ℕ) => min 131072 (50000001-base b)
    let test := fun (b : ℕ) => force (bits (base b)) fun v =>
      let goal := (1 <<< high b)-1
      decide ((collect v &&& goal) = goal)
    test
  ) = true := by
  apply List.all_eq_true.mpr
  intro i mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 30000000 in
private theorem closed224 :
  ([224, 225, 226, 227, 228, 229, 230, 231] : List ℕ).all (
    let seed : ℕ := 0x48044320240a08320941220a41804a4180110c04120ca41020000a2410812092c00d86424812004d02880434010182412824414814804820022130406980032084520004802c10c860a00a0112520922514480906810c044200b09104000240a0ca0006112100104816814802586100822902002484590424080130100020c14882402d20410490014000d040a40a29140128040a0c94186512422194032010120100100c061061020004a44268121008801904800841028224148929860004a2020c90116802186030014084c309064040208805321a0110002114030024004424990912486084c90804522c004208861104309204a44028024001020a00901865328244908a0004d00484520436980800084524002982c02c801348348924000a04204901904005a0104422812000926094022080c32920584896084810484000814196800880530082090932c04024880906002d20430092900c10480424430800112186430c32100100d025808260901300264b0400802832ca0114086810c02502190024884520582024894810c20c26584822006d10100480c061828329260008360045120a41a00101840128241140a2180032502084490880522502034c108144309a25a48b0810510182004ca2100800522094092094d204a6400c14916022c044a0020110d301821b0484086122d22400c06012410da40808821069009244304340069004265940a28948220825b0826896810804490000982d32c02104c94112422180124496804c309865048928125108a00b40b4086c304205148a48844225064b08349921324240304a2882d129861144a48961205a0434c92196820d864a4c32816d129a64b4cb6e
    let ds := ((List.range 5000).filter seed.testBit).map (fun i => 2*i+1)
    let taps := (List.range 559).filter seed.testBit
    let spacing := fun (k d : ℕ) => Nat.rec (motive := fun _ => ℕ) 1 (fun i v => v ||| (v <<< (2^i*d))) k
    let width : ℕ := 131630
    let mark := fun (b d : ℕ) =>
      if d*d ≤ 2*(b+width)+1 then
        spacing ((Nat.log2 ((width+10000)/d)).succ) d >>> ((b+(d+1)/2)%d)
      else 0
    let marks := fun (b : ℕ) => ds.foldr (fun d v => mark b d ||| v) 0
    let bits := fun (b : ℕ) =>
      let ones := (1 <<< width)-1
      (ones ^^^ (marks b &&& ones)) ||| (seed >>> b)
    let force := fun (v : ℕ) (k : ℕ → Bool) => match v with | 0 => k 0 | a+1 => k (a+1)
    let collect := fun (v : ℕ) => taps.foldr (fun i acc => (v >>> i) ||| acc) 0
    let base := fun (b : ℕ) => 1+131072*b
    let high := fun (b : ℕ) => min 131072 (50000001-base b)
    let test := fun (b : ℕ) => force (bits (base b)) fun v =>
      let goal := (1 <<< high b)-1
      decide ((collect v &&& goal) = goal)
    test
  ) = true := by
  apply List.all_eq_true.mpr
  intro i mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 30000000 in
private theorem closed232 :
  ([232, 233, 234, 235, 236, 237, 238, 239] : List ℕ).all (
    let seed : ℕ := 0x48044320240a08320941220a41804a4180110c04120ca41020000a2410812092c00d86424812004d02880434010182412824414814804820022130406980032084520004802c10c860a00a0112520922514480906810c044200b09104000240a0ca0006112100104816814802586100822902002484590424080130100020c14882402d20410490014000d040a40a29140128040a0c94186512422194032010120100100c061061020004a44268121008801904800841028224148929860004a2020c90116802186030014084c309064040208805321a0110002114030024004424990912486084c90804522c004208861104309204a44028024001020a00901865328244908a0004d00484520436980800084524002982c02c801348348924000a04204901904005a0104422812000926094022080c32920584896084810484000814196800880530082090932c04024880906002d20430092900c10480424430800112186430c32100100d025808260901300264b0400802832ca0114086810c02502190024884520582024894810c20c26584822006d10100480c061828329260008360045120a41a00101840128241140a2180032502084490880522502034c108144309a25a48b0810510182004ca2100800522094092094d204a6400c14916022c044a0020110d301821b0484086122d22400c06012410da40808821069009244304340069004265940a28948220825b0826896810804490000982d32c02104c94112422180124496804c309865048928125108a00b40b4086c304205148a48844225064b08349921324240304a2882d129861144a48961205a0434c92196820d864a4c32816d129a64b4cb6e
    let ds := ((List.range 5000).filter seed.testBit).map (fun i => 2*i+1)
    let taps := (List.range 559).filter seed.testBit
    let spacing := fun (k d : ℕ) => Nat.rec (motive := fun _ => ℕ) 1 (fun i v => v ||| (v <<< (2^i*d))) k
    let width : ℕ := 131630
    let mark := fun (b d : ℕ) =>
      if d*d ≤ 2*(b+width)+1 then
        spacing ((Nat.log2 ((width+10000)/d)).succ) d >>> ((b+(d+1)/2)%d)
      else 0
    let marks := fun (b : ℕ) => ds.foldr (fun d v => mark b d ||| v) 0
    let bits := fun (b : ℕ) =>
      let ones := (1 <<< width)-1
      (ones ^^^ (marks b &&& ones)) ||| (seed >>> b)
    let force := fun (v : ℕ) (k : ℕ → Bool) => match v with | 0 => k 0 | a+1 => k (a+1)
    let collect := fun (v : ℕ) => taps.foldr (fun i acc => (v >>> i) ||| acc) 0
    let base := fun (b : ℕ) => 1+131072*b
    let high := fun (b : ℕ) => min 131072 (50000001-base b)
    let test := fun (b : ℕ) => force (bits (base b)) fun v =>
      let goal := (1 <<< high b)-1
      decide ((collect v &&& goal) = goal)
    test
  ) = true := by
  apply List.all_eq_true.mpr
  intro i mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 30000000 in
private theorem closed240 :
  ([240, 241, 242, 243, 244, 245, 246, 247] : List ℕ).all (
    let seed : ℕ := 0x48044320240a08320941220a41804a4180110c04120ca41020000a2410812092c00d86424812004d02880434010182412824414814804820022130406980032084520004802c10c860a00a0112520922514480906810c044200b09104000240a0ca0006112100104816814802586100822902002484590424080130100020c14882402d20410490014000d040a40a29140128040a0c94186512422194032010120100100c061061020004a44268121008801904800841028224148929860004a2020c90116802186030014084c309064040208805321a0110002114030024004424990912486084c90804522c004208861104309204a44028024001020a00901865328244908a0004d00484520436980800084524002982c02c801348348924000a04204901904005a0104422812000926094022080c32920584896084810484000814196800880530082090932c04024880906002d20430092900c10480424430800112186430c32100100d025808260901300264b0400802832ca0114086810c02502190024884520582024894810c20c26584822006d10100480c061828329260008360045120a41a00101840128241140a2180032502084490880522502034c108144309a25a48b0810510182004ca2100800522094092094d204a6400c14916022c044a0020110d301821b0484086122d22400c06012410da40808821069009244304340069004265940a28948220825b0826896810804490000982d32c02104c94112422180124496804c309865048928125108a00b40b4086c304205148a48844225064b08349921324240304a2882d129861144a48961205a0434c92196820d864a4c32816d129a64b4cb6e
    let ds := ((List.range 5000).filter seed.testBit).map (fun i => 2*i+1)
    let taps := (List.range 559).filter seed.testBit
    let spacing := fun (k d : ℕ) => Nat.rec (motive := fun _ => ℕ) 1 (fun i v => v ||| (v <<< (2^i*d))) k
    let width : ℕ := 131630
    let mark := fun (b d : ℕ) =>
      if d*d ≤ 2*(b+width)+1 then
        spacing ((Nat.log2 ((width+10000)/d)).succ) d >>> ((b+(d+1)/2)%d)
      else 0
    let marks := fun (b : ℕ) => ds.foldr (fun d v => mark b d ||| v) 0
    let bits := fun (b : ℕ) =>
      let ones := (1 <<< width)-1
      (ones ^^^ (marks b &&& ones)) ||| (seed >>> b)
    let force := fun (v : ℕ) (k : ℕ → Bool) => match v with | 0 => k 0 | a+1 => k (a+1)
    let collect := fun (v : ℕ) => taps.foldr (fun i acc => (v >>> i) ||| acc) 0
    let base := fun (b : ℕ) => 1+131072*b
    let high := fun (b : ℕ) => min 131072 (50000001-base b)
    let test := fun (b : ℕ) => force (bits (base b)) fun v =>
      let goal := (1 <<< high b)-1
      decide ((collect v &&& goal) = goal)
    test
  ) = true := by
  apply List.all_eq_true.mpr
  intro i mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 30000000 in
private theorem closed248 :
  ([248, 249, 250, 251, 252, 253, 254, 255] : List ℕ).all (
    let seed : ℕ := 0x48044320240a08320941220a41804a4180110c04120ca41020000a2410812092c00d86424812004d02880434010182412824414814804820022130406980032084520004802c10c860a00a0112520922514480906810c044200b09104000240a0ca0006112100104816814802586100822902002484590424080130100020c14882402d20410490014000d040a40a29140128040a0c94186512422194032010120100100c061061020004a44268121008801904800841028224148929860004a2020c90116802186030014084c309064040208805321a0110002114030024004424990912486084c90804522c004208861104309204a44028024001020a00901865328244908a0004d00484520436980800084524002982c02c801348348924000a04204901904005a0104422812000926094022080c32920584896084810484000814196800880530082090932c04024880906002d20430092900c10480424430800112186430c32100100d025808260901300264b0400802832ca0114086810c02502190024884520582024894810c20c26584822006d10100480c061828329260008360045120a41a00101840128241140a2180032502084490880522502034c108144309a25a48b0810510182004ca2100800522094092094d204a6400c14916022c044a0020110d301821b0484086122d22400c06012410da40808821069009244304340069004265940a28948220825b0826896810804490000982d32c02104c94112422180124496804c309865048928125108a00b40b4086c304205148a48844225064b08349921324240304a2882d129861144a48961205a0434c92196820d864a4c32816d129a64b4cb6e
    let ds := ((List.range 5000).filter seed.testBit).map (fun i => 2*i+1)
    let taps := (List.range 559).filter seed.testBit
    let spacing := fun (k d : ℕ) => Nat.rec (motive := fun _ => ℕ) 1 (fun i v => v ||| (v <<< (2^i*d))) k
    let width : ℕ := 131630
    let mark := fun (b d : ℕ) =>
      if d*d ≤ 2*(b+width)+1 then
        spacing ((Nat.log2 ((width+10000)/d)).succ) d >>> ((b+(d+1)/2)%d)
      else 0
    let marks := fun (b : ℕ) => ds.foldr (fun d v => mark b d ||| v) 0
    let bits := fun (b : ℕ) =>
      let ones := (1 <<< width)-1
      (ones ^^^ (marks b &&& ones)) ||| (seed >>> b)
    let force := fun (v : ℕ) (k : ℕ → Bool) => match v with | 0 => k 0 | a+1 => k (a+1)
    let collect := fun (v : ℕ) => taps.foldr (fun i acc => (v >>> i) ||| acc) 0
    let base := fun (b : ℕ) => 1+131072*b
    let high := fun (b : ℕ) => min 131072 (50000001-base b)
    let test := fun (b : ℕ) => force (bits (base b)) fun v =>
      let goal := (1 <<< high b)-1
      decide ((collect v &&& goal) = goal)
    test
  ) = true := by
  apply List.all_eq_true.mpr
  intro i mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 30000000 in
private theorem closed256 :
  ([256, 257, 258, 259, 260, 261, 262, 263] : List ℕ).all (
    let seed : ℕ := 0x48044320240a08320941220a41804a4180110c04120ca41020000a2410812092c00d86424812004d02880434010182412824414814804820022130406980032084520004802c10c860a00a0112520922514480906810c044200b09104000240a0ca0006112100104816814802586100822902002484590424080130100020c14882402d20410490014000d040a40a29140128040a0c94186512422194032010120100100c061061020004a44268121008801904800841028224148929860004a2020c90116802186030014084c309064040208805321a0110002114030024004424990912486084c90804522c004208861104309204a44028024001020a00901865328244908a0004d00484520436980800084524002982c02c801348348924000a04204901904005a0104422812000926094022080c32920584896084810484000814196800880530082090932c04024880906002d20430092900c10480424430800112186430c32100100d025808260901300264b0400802832ca0114086810c02502190024884520582024894810c20c26584822006d10100480c061828329260008360045120a41a00101840128241140a2180032502084490880522502034c108144309a25a48b0810510182004ca2100800522094092094d204a6400c14916022c044a0020110d301821b0484086122d22400c06012410da40808821069009244304340069004265940a28948220825b0826896810804490000982d32c02104c94112422180124496804c309865048928125108a00b40b4086c304205148a48844225064b08349921324240304a2882d129861144a48961205a0434c92196820d864a4c32816d129a64b4cb6e
    let ds := ((List.range 5000).filter seed.testBit).map (fun i => 2*i+1)
    let taps := (List.range 559).filter seed.testBit
    let spacing := fun (k d : ℕ) => Nat.rec (motive := fun _ => ℕ) 1 (fun i v => v ||| (v <<< (2^i*d))) k
    let width : ℕ := 131630
    let mark := fun (b d : ℕ) =>
      if d*d ≤ 2*(b+width)+1 then
        spacing ((Nat.log2 ((width+10000)/d)).succ) d >>> ((b+(d+1)/2)%d)
      else 0
    let marks := fun (b : ℕ) => ds.foldr (fun d v => mark b d ||| v) 0
    let bits := fun (b : ℕ) =>
      let ones := (1 <<< width)-1
      (ones ^^^ (marks b &&& ones)) ||| (seed >>> b)
    let force := fun (v : ℕ) (k : ℕ → Bool) => match v with | 0 => k 0 | a+1 => k (a+1)
    let collect := fun (v : ℕ) => taps.foldr (fun i acc => (v >>> i) ||| acc) 0
    let base := fun (b : ℕ) => 1+131072*b
    let high := fun (b : ℕ) => min 131072 (50000001-base b)
    let test := fun (b : ℕ) => force (bits (base b)) fun v =>
      let goal := (1 <<< high b)-1
      decide ((collect v &&& goal) = goal)
    test
  ) = true := by
  apply List.all_eq_true.mpr
  intro i mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 30000000 in
private theorem closed264 :
  ([264, 265, 266, 267, 268, 269, 270, 271] : List ℕ).all (
    let seed : ℕ := 0x48044320240a08320941220a41804a4180110c04120ca41020000a2410812092c00d86424812004d02880434010182412824414814804820022130406980032084520004802c10c860a00a0112520922514480906810c044200b09104000240a0ca0006112100104816814802586100822902002484590424080130100020c14882402d20410490014000d040a40a29140128040a0c94186512422194032010120100100c061061020004a44268121008801904800841028224148929860004a2020c90116802186030014084c309064040208805321a0110002114030024004424990912486084c90804522c004208861104309204a44028024001020a00901865328244908a0004d00484520436980800084524002982c02c801348348924000a04204901904005a0104422812000926094022080c32920584896084810484000814196800880530082090932c04024880906002d20430092900c10480424430800112186430c32100100d025808260901300264b0400802832ca0114086810c02502190024884520582024894810c20c26584822006d10100480c061828329260008360045120a41a00101840128241140a2180032502084490880522502034c108144309a25a48b0810510182004ca2100800522094092094d204a6400c14916022c044a0020110d301821b0484086122d22400c06012410da40808821069009244304340069004265940a28948220825b0826896810804490000982d32c02104c94112422180124496804c309865048928125108a00b40b4086c304205148a48844225064b08349921324240304a2882d129861144a48961205a0434c92196820d864a4c32816d129a64b4cb6e
    let ds := ((List.range 5000).filter seed.testBit).map (fun i => 2*i+1)
    let taps := (List.range 559).filter seed.testBit
    let spacing := fun (k d : ℕ) => Nat.rec (motive := fun _ => ℕ) 1 (fun i v => v ||| (v <<< (2^i*d))) k
    let width : ℕ := 131630
    let mark := fun (b d : ℕ) =>
      if d*d ≤ 2*(b+width)+1 then
        spacing ((Nat.log2 ((width+10000)/d)).succ) d >>> ((b+(d+1)/2)%d)
      else 0
    let marks := fun (b : ℕ) => ds.foldr (fun d v => mark b d ||| v) 0
    let bits := fun (b : ℕ) =>
      let ones := (1 <<< width)-1
      (ones ^^^ (marks b &&& ones)) ||| (seed >>> b)
    let force := fun (v : ℕ) (k : ℕ → Bool) => match v with | 0 => k 0 | a+1 => k (a+1)
    let collect := fun (v : ℕ) => taps.foldr (fun i acc => (v >>> i) ||| acc) 0
    let base := fun (b : ℕ) => 1+131072*b
    let high := fun (b : ℕ) => min 131072 (50000001-base b)
    let test := fun (b : ℕ) => force (bits (base b)) fun v =>
      let goal := (1 <<< high b)-1
      decide ((collect v &&& goal) = goal)
    test
  ) = true := by
  apply List.all_eq_true.mpr
  intro i mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 30000000 in
private theorem closed272 :
  ([272, 273, 274, 275, 276, 277, 278, 279] : List ℕ).all (
    let seed : ℕ := 0x48044320240a08320941220a41804a4180110c04120ca41020000a2410812092c00d86424812004d02880434010182412824414814804820022130406980032084520004802c10c860a00a0112520922514480906810c044200b09104000240a0ca0006112100104816814802586100822902002484590424080130100020c14882402d20410490014000d040a40a29140128040a0c94186512422194032010120100100c061061020004a44268121008801904800841028224148929860004a2020c90116802186030014084c309064040208805321a0110002114030024004424990912486084c90804522c004208861104309204a44028024001020a00901865328244908a0004d00484520436980800084524002982c02c801348348924000a04204901904005a0104422812000926094022080c32920584896084810484000814196800880530082090932c04024880906002d20430092900c10480424430800112186430c32100100d025808260901300264b0400802832ca0114086810c02502190024884520582024894810c20c26584822006d10100480c061828329260008360045120a41a00101840128241140a2180032502084490880522502034c108144309a25a48b0810510182004ca2100800522094092094d204a6400c14916022c044a0020110d301821b0484086122d22400c06012410da40808821069009244304340069004265940a28948220825b0826896810804490000982d32c02104c94112422180124496804c309865048928125108a00b40b4086c304205148a48844225064b08349921324240304a2882d129861144a48961205a0434c92196820d864a4c32816d129a64b4cb6e
    let ds := ((List.range 5000).filter seed.testBit).map (fun i => 2*i+1)
    let taps := (List.range 559).filter seed.testBit
    let spacing := fun (k d : ℕ) => Nat.rec (motive := fun _ => ℕ) 1 (fun i v => v ||| (v <<< (2^i*d))) k
    let width : ℕ := 131630
    let mark := fun (b d : ℕ) =>
      if d*d ≤ 2*(b+width)+1 then
        spacing ((Nat.log2 ((width+10000)/d)).succ) d >>> ((b+(d+1)/2)%d)
      else 0
    let marks := fun (b : ℕ) => ds.foldr (fun d v => mark b d ||| v) 0
    let bits := fun (b : ℕ) =>
      let ones := (1 <<< width)-1
      (ones ^^^ (marks b &&& ones)) ||| (seed >>> b)
    let force := fun (v : ℕ) (k : ℕ → Bool) => match v with | 0 => k 0 | a+1 => k (a+1)
    let collect := fun (v : ℕ) => taps.foldr (fun i acc => (v >>> i) ||| acc) 0
    let base := fun (b : ℕ) => 1+131072*b
    let high := fun (b : ℕ) => min 131072 (50000001-base b)
    let test := fun (b : ℕ) => force (bits (base b)) fun v =>
      let goal := (1 <<< high b)-1
      decide ((collect v &&& goal) = goal)
    test
  ) = true := by
  apply List.all_eq_true.mpr
  intro i mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 30000000 in
private theorem closed280 :
  ([280, 281, 282, 283, 284, 285, 286, 287] : List ℕ).all (
    let seed : ℕ := 0x48044320240a08320941220a41804a4180110c04120ca41020000a2410812092c00d86424812004d02880434010182412824414814804820022130406980032084520004802c10c860a00a0112520922514480906810c044200b09104000240a0ca0006112100104816814802586100822902002484590424080130100020c14882402d20410490014000d040a40a29140128040a0c94186512422194032010120100100c061061020004a44268121008801904800841028224148929860004a2020c90116802186030014084c309064040208805321a0110002114030024004424990912486084c90804522c004208861104309204a44028024001020a00901865328244908a0004d00484520436980800084524002982c02c801348348924000a04204901904005a0104422812000926094022080c32920584896084810484000814196800880530082090932c04024880906002d20430092900c10480424430800112186430c32100100d025808260901300264b0400802832ca0114086810c02502190024884520582024894810c20c26584822006d10100480c061828329260008360045120a41a00101840128241140a2180032502084490880522502034c108144309a25a48b0810510182004ca2100800522094092094d204a6400c14916022c044a0020110d301821b0484086122d22400c06012410da40808821069009244304340069004265940a28948220825b0826896810804490000982d32c02104c94112422180124496804c309865048928125108a00b40b4086c304205148a48844225064b08349921324240304a2882d129861144a48961205a0434c92196820d864a4c32816d129a64b4cb6e
    let ds := ((List.range 5000).filter seed.testBit).map (fun i => 2*i+1)
    let taps := (List.range 559).filter seed.testBit
    let spacing := fun (k d : ℕ) => Nat.rec (motive := fun _ => ℕ) 1 (fun i v => v ||| (v <<< (2^i*d))) k
    let width : ℕ := 131630
    let mark := fun (b d : ℕ) =>
      if d*d ≤ 2*(b+width)+1 then
        spacing ((Nat.log2 ((width+10000)/d)).succ) d >>> ((b+(d+1)/2)%d)
      else 0
    let marks := fun (b : ℕ) => ds.foldr (fun d v => mark b d ||| v) 0
    let bits := fun (b : ℕ) =>
      let ones := (1 <<< width)-1
      (ones ^^^ (marks b &&& ones)) ||| (seed >>> b)
    let force := fun (v : ℕ) (k : ℕ → Bool) => match v with | 0 => k 0 | a+1 => k (a+1)
    let collect := fun (v : ℕ) => taps.foldr (fun i acc => (v >>> i) ||| acc) 0
    let base := fun (b : ℕ) => 1+131072*b
    let high := fun (b : ℕ) => min 131072 (50000001-base b)
    let test := fun (b : ℕ) => force (bits (base b)) fun v =>
      let goal := (1 <<< high b)-1
      decide ((collect v &&& goal) = goal)
    test
  ) = true := by
  apply List.all_eq_true.mpr
  intro i mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 30000000 in
private theorem closed288 :
  ([288, 289, 290, 291, 292, 293, 294, 295] : List ℕ).all (
    let seed : ℕ := 0x48044320240a08320941220a41804a4180110c04120ca41020000a2410812092c00d86424812004d02880434010182412824414814804820022130406980032084520004802c10c860a00a0112520922514480906810c044200b09104000240a0ca0006112100104816814802586100822902002484590424080130100020c14882402d20410490014000d040a40a29140128040a0c94186512422194032010120100100c061061020004a44268121008801904800841028224148929860004a2020c90116802186030014084c309064040208805321a0110002114030024004424990912486084c90804522c004208861104309204a44028024001020a00901865328244908a0004d00484520436980800084524002982c02c801348348924000a04204901904005a0104422812000926094022080c32920584896084810484000814196800880530082090932c04024880906002d20430092900c10480424430800112186430c32100100d025808260901300264b0400802832ca0114086810c02502190024884520582024894810c20c26584822006d10100480c061828329260008360045120a41a00101840128241140a2180032502084490880522502034c108144309a25a48b0810510182004ca2100800522094092094d204a6400c14916022c044a0020110d301821b0484086122d22400c06012410da40808821069009244304340069004265940a28948220825b0826896810804490000982d32c02104c94112422180124496804c309865048928125108a00b40b4086c304205148a48844225064b08349921324240304a2882d129861144a48961205a0434c92196820d864a4c32816d129a64b4cb6e
    let ds := ((List.range 5000).filter seed.testBit).map (fun i => 2*i+1)
    let taps := (List.range 559).filter seed.testBit
    let spacing := fun (k d : ℕ) => Nat.rec (motive := fun _ => ℕ) 1 (fun i v => v ||| (v <<< (2^i*d))) k
    let width : ℕ := 131630
    let mark := fun (b d : ℕ) =>
      if d*d ≤ 2*(b+width)+1 then
        spacing ((Nat.log2 ((width+10000)/d)).succ) d >>> ((b+(d+1)/2)%d)
      else 0
    let marks := fun (b : ℕ) => ds.foldr (fun d v => mark b d ||| v) 0
    let bits := fun (b : ℕ) =>
      let ones := (1 <<< width)-1
      (ones ^^^ (marks b &&& ones)) ||| (seed >>> b)
    let force := fun (v : ℕ) (k : ℕ → Bool) => match v with | 0 => k 0 | a+1 => k (a+1)
    let collect := fun (v : ℕ) => taps.foldr (fun i acc => (v >>> i) ||| acc) 0
    let base := fun (b : ℕ) => 1+131072*b
    let high := fun (b : ℕ) => min 131072 (50000001-base b)
    let test := fun (b : ℕ) => force (bits (base b)) fun v =>
      let goal := (1 <<< high b)-1
      decide ((collect v &&& goal) = goal)
    test
  ) = true := by
  apply List.all_eq_true.mpr
  intro i mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 30000000 in
private theorem closed296 :
  ([296, 297, 298, 299, 300, 301, 302, 303] : List ℕ).all (
    let seed : ℕ := 0x48044320240a08320941220a41804a4180110c04120ca41020000a2410812092c00d86424812004d02880434010182412824414814804820022130406980032084520004802c10c860a00a0112520922514480906810c044200b09104000240a0ca0006112100104816814802586100822902002484590424080130100020c14882402d20410490014000d040a40a29140128040a0c94186512422194032010120100100c061061020004a44268121008801904800841028224148929860004a2020c90116802186030014084c309064040208805321a0110002114030024004424990912486084c90804522c004208861104309204a44028024001020a00901865328244908a0004d00484520436980800084524002982c02c801348348924000a04204901904005a0104422812000926094022080c32920584896084810484000814196800880530082090932c04024880906002d20430092900c10480424430800112186430c32100100d025808260901300264b0400802832ca0114086810c02502190024884520582024894810c20c26584822006d10100480c061828329260008360045120a41a00101840128241140a2180032502084490880522502034c108144309a25a48b0810510182004ca2100800522094092094d204a6400c14916022c044a0020110d301821b0484086122d22400c06012410da40808821069009244304340069004265940a28948220825b0826896810804490000982d32c02104c94112422180124496804c309865048928125108a00b40b4086c304205148a48844225064b08349921324240304a2882d129861144a48961205a0434c92196820d864a4c32816d129a64b4cb6e
    let ds := ((List.range 5000).filter seed.testBit).map (fun i => 2*i+1)
    let taps := (List.range 559).filter seed.testBit
    let spacing := fun (k d : ℕ) => Nat.rec (motive := fun _ => ℕ) 1 (fun i v => v ||| (v <<< (2^i*d))) k
    let width : ℕ := 131630
    let mark := fun (b d : ℕ) =>
      if d*d ≤ 2*(b+width)+1 then
        spacing ((Nat.log2 ((width+10000)/d)).succ) d >>> ((b+(d+1)/2)%d)
      else 0
    let marks := fun (b : ℕ) => ds.foldr (fun d v => mark b d ||| v) 0
    let bits := fun (b : ℕ) =>
      let ones := (1 <<< width)-1
      (ones ^^^ (marks b &&& ones)) ||| (seed >>> b)
    let force := fun (v : ℕ) (k : ℕ → Bool) => match v with | 0 => k 0 | a+1 => k (a+1)
    let collect := fun (v : ℕ) => taps.foldr (fun i acc => (v >>> i) ||| acc) 0
    let base := fun (b : ℕ) => 1+131072*b
    let high := fun (b : ℕ) => min 131072 (50000001-base b)
    let test := fun (b : ℕ) => force (bits (base b)) fun v =>
      let goal := (1 <<< high b)-1
      decide ((collect v &&& goal) = goal)
    test
  ) = true := by
  apply List.all_eq_true.mpr
  intro i mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 30000000 in
private theorem closed304 :
  ([304, 305, 306, 307, 308, 309, 310, 311] : List ℕ).all (
    let seed : ℕ := 0x48044320240a08320941220a41804a4180110c04120ca41020000a2410812092c00d86424812004d02880434010182412824414814804820022130406980032084520004802c10c860a00a0112520922514480906810c044200b09104000240a0ca0006112100104816814802586100822902002484590424080130100020c14882402d20410490014000d040a40a29140128040a0c94186512422194032010120100100c061061020004a44268121008801904800841028224148929860004a2020c90116802186030014084c309064040208805321a0110002114030024004424990912486084c90804522c004208861104309204a44028024001020a00901865328244908a0004d00484520436980800084524002982c02c801348348924000a04204901904005a0104422812000926094022080c32920584896084810484000814196800880530082090932c04024880906002d20430092900c10480424430800112186430c32100100d025808260901300264b0400802832ca0114086810c02502190024884520582024894810c20c26584822006d10100480c061828329260008360045120a41a00101840128241140a2180032502084490880522502034c108144309a25a48b0810510182004ca2100800522094092094d204a6400c14916022c044a0020110d301821b0484086122d22400c06012410da40808821069009244304340069004265940a28948220825b0826896810804490000982d32c02104c94112422180124496804c309865048928125108a00b40b4086c304205148a48844225064b08349921324240304a2882d129861144a48961205a0434c92196820d864a4c32816d129a64b4cb6e
    let ds := ((List.range 5000).filter seed.testBit).map (fun i => 2*i+1)
    let taps := (List.range 559).filter seed.testBit
    let spacing := fun (k d : ℕ) => Nat.rec (motive := fun _ => ℕ) 1 (fun i v => v ||| (v <<< (2^i*d))) k
    let width : ℕ := 131630
    let mark := fun (b d : ℕ) =>
      if d*d ≤ 2*(b+width)+1 then
        spacing ((Nat.log2 ((width+10000)/d)).succ) d >>> ((b+(d+1)/2)%d)
      else 0
    let marks := fun (b : ℕ) => ds.foldr (fun d v => mark b d ||| v) 0
    let bits := fun (b : ℕ) =>
      let ones := (1 <<< width)-1
      (ones ^^^ (marks b &&& ones)) ||| (seed >>> b)
    let force := fun (v : ℕ) (k : ℕ → Bool) => match v with | 0 => k 0 | a+1 => k (a+1)
    let collect := fun (v : ℕ) => taps.foldr (fun i acc => (v >>> i) ||| acc) 0
    let base := fun (b : ℕ) => 1+131072*b
    let high := fun (b : ℕ) => min 131072 (50000001-base b)
    let test := fun (b : ℕ) => force (bits (base b)) fun v =>
      let goal := (1 <<< high b)-1
      decide ((collect v &&& goal) = goal)
    test
  ) = true := by
  apply List.all_eq_true.mpr
  intro i mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 30000000 in
private theorem closed312 :
  ([312, 313, 314, 315, 316, 317, 318, 319] : List ℕ).all (
    let seed : ℕ := 0x48044320240a08320941220a41804a4180110c04120ca41020000a2410812092c00d86424812004d02880434010182412824414814804820022130406980032084520004802c10c860a00a0112520922514480906810c044200b09104000240a0ca0006112100104816814802586100822902002484590424080130100020c14882402d20410490014000d040a40a29140128040a0c94186512422194032010120100100c061061020004a44268121008801904800841028224148929860004a2020c90116802186030014084c309064040208805321a0110002114030024004424990912486084c90804522c004208861104309204a44028024001020a00901865328244908a0004d00484520436980800084524002982c02c801348348924000a04204901904005a0104422812000926094022080c32920584896084810484000814196800880530082090932c04024880906002d20430092900c10480424430800112186430c32100100d025808260901300264b0400802832ca0114086810c02502190024884520582024894810c20c26584822006d10100480c061828329260008360045120a41a00101840128241140a2180032502084490880522502034c108144309a25a48b0810510182004ca2100800522094092094d204a6400c14916022c044a0020110d301821b0484086122d22400c06012410da40808821069009244304340069004265940a28948220825b0826896810804490000982d32c02104c94112422180124496804c309865048928125108a00b40b4086c304205148a48844225064b08349921324240304a2882d129861144a48961205a0434c92196820d864a4c32816d129a64b4cb6e
    let ds := ((List.range 5000).filter seed.testBit).map (fun i => 2*i+1)
    let taps := (List.range 559).filter seed.testBit
    let spacing := fun (k d : ℕ) => Nat.rec (motive := fun _ => ℕ) 1 (fun i v => v ||| (v <<< (2^i*d))) k
    let width : ℕ := 131630
    let mark := fun (b d : ℕ) =>
      if d*d ≤ 2*(b+width)+1 then
        spacing ((Nat.log2 ((width+10000)/d)).succ) d >>> ((b+(d+1)/2)%d)
      else 0
    let marks := fun (b : ℕ) => ds.foldr (fun d v => mark b d ||| v) 0
    let bits := fun (b : ℕ) =>
      let ones := (1 <<< width)-1
      (ones ^^^ (marks b &&& ones)) ||| (seed >>> b)
    let force := fun (v : ℕ) (k : ℕ → Bool) => match v with | 0 => k 0 | a+1 => k (a+1)
    let collect := fun (v : ℕ) => taps.foldr (fun i acc => (v >>> i) ||| acc) 0
    let base := fun (b : ℕ) => 1+131072*b
    let high := fun (b : ℕ) => min 131072 (50000001-base b)
    let test := fun (b : ℕ) => force (bits (base b)) fun v =>
      let goal := (1 <<< high b)-1
      decide ((collect v &&& goal) = goal)
    test
  ) = true := by
  apply List.all_eq_true.mpr
  intro i mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 30000000 in
private theorem closed320 :
  ([320, 321, 322, 323, 324, 325, 326, 327] : List ℕ).all (
    let seed : ℕ := 0x48044320240a08320941220a41804a4180110c04120ca41020000a2410812092c00d86424812004d02880434010182412824414814804820022130406980032084520004802c10c860a00a0112520922514480906810c044200b09104000240a0ca0006112100104816814802586100822902002484590424080130100020c14882402d20410490014000d040a40a29140128040a0c94186512422194032010120100100c061061020004a44268121008801904800841028224148929860004a2020c90116802186030014084c309064040208805321a0110002114030024004424990912486084c90804522c004208861104309204a44028024001020a00901865328244908a0004d00484520436980800084524002982c02c801348348924000a04204901904005a0104422812000926094022080c32920584896084810484000814196800880530082090932c04024880906002d20430092900c10480424430800112186430c32100100d025808260901300264b0400802832ca0114086810c02502190024884520582024894810c20c26584822006d10100480c061828329260008360045120a41a00101840128241140a2180032502084490880522502034c108144309a25a48b0810510182004ca2100800522094092094d204a6400c14916022c044a0020110d301821b0484086122d22400c06012410da40808821069009244304340069004265940a28948220825b0826896810804490000982d32c02104c94112422180124496804c309865048928125108a00b40b4086c304205148a48844225064b08349921324240304a2882d129861144a48961205a0434c92196820d864a4c32816d129a64b4cb6e
    let ds := ((List.range 5000).filter seed.testBit).map (fun i => 2*i+1)
    let taps := (List.range 559).filter seed.testBit
    let spacing := fun (k d : ℕ) => Nat.rec (motive := fun _ => ℕ) 1 (fun i v => v ||| (v <<< (2^i*d))) k
    let width : ℕ := 131630
    let mark := fun (b d : ℕ) =>
      if d*d ≤ 2*(b+width)+1 then
        spacing ((Nat.log2 ((width+10000)/d)).succ) d >>> ((b+(d+1)/2)%d)
      else 0
    let marks := fun (b : ℕ) => ds.foldr (fun d v => mark b d ||| v) 0
    let bits := fun (b : ℕ) =>
      let ones := (1 <<< width)-1
      (ones ^^^ (marks b &&& ones)) ||| (seed >>> b)
    let force := fun (v : ℕ) (k : ℕ → Bool) => match v with | 0 => k 0 | a+1 => k (a+1)
    let collect := fun (v : ℕ) => taps.foldr (fun i acc => (v >>> i) ||| acc) 0
    let base := fun (b : ℕ) => 1+131072*b
    let high := fun (b : ℕ) => min 131072 (50000001-base b)
    let test := fun (b : ℕ) => force (bits (base b)) fun v =>
      let goal := (1 <<< high b)-1
      decide ((collect v &&& goal) = goal)
    test
  ) = true := by
  apply List.all_eq_true.mpr
  intro i mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 30000000 in
private theorem closed328 :
  ([328, 329, 330, 331, 332, 333, 334, 335] : List ℕ).all (
    let seed : ℕ := 0x48044320240a08320941220a41804a4180110c04120ca41020000a2410812092c00d86424812004d02880434010182412824414814804820022130406980032084520004802c10c860a00a0112520922514480906810c044200b09104000240a0ca0006112100104816814802586100822902002484590424080130100020c14882402d20410490014000d040a40a29140128040a0c94186512422194032010120100100c061061020004a44268121008801904800841028224148929860004a2020c90116802186030014084c309064040208805321a0110002114030024004424990912486084c90804522c004208861104309204a44028024001020a00901865328244908a0004d00484520436980800084524002982c02c801348348924000a04204901904005a0104422812000926094022080c32920584896084810484000814196800880530082090932c04024880906002d20430092900c10480424430800112186430c32100100d025808260901300264b0400802832ca0114086810c02502190024884520582024894810c20c26584822006d10100480c061828329260008360045120a41a00101840128241140a2180032502084490880522502034c108144309a25a48b0810510182004ca2100800522094092094d204a6400c14916022c044a0020110d301821b0484086122d22400c06012410da40808821069009244304340069004265940a28948220825b0826896810804490000982d32c02104c94112422180124496804c309865048928125108a00b40b4086c304205148a48844225064b08349921324240304a2882d129861144a48961205a0434c92196820d864a4c32816d129a64b4cb6e
    let ds := ((List.range 5000).filter seed.testBit).map (fun i => 2*i+1)
    let taps := (List.range 559).filter seed.testBit
    let spacing := fun (k d : ℕ) => Nat.rec (motive := fun _ => ℕ) 1 (fun i v => v ||| (v <<< (2^i*d))) k
    let width : ℕ := 131630
    let mark := fun (b d : ℕ) =>
      if d*d ≤ 2*(b+width)+1 then
        spacing ((Nat.log2 ((width+10000)/d)).succ) d >>> ((b+(d+1)/2)%d)
      else 0
    let marks := fun (b : ℕ) => ds.foldr (fun d v => mark b d ||| v) 0
    let bits := fun (b : ℕ) =>
      let ones := (1 <<< width)-1
      (ones ^^^ (marks b &&& ones)) ||| (seed >>> b)
    let force := fun (v : ℕ) (k : ℕ → Bool) => match v with | 0 => k 0 | a+1 => k (a+1)
    let collect := fun (v : ℕ) => taps.foldr (fun i acc => (v >>> i) ||| acc) 0
    let base := fun (b : ℕ) => 1+131072*b
    let high := fun (b : ℕ) => min 131072 (50000001-base b)
    let test := fun (b : ℕ) => force (bits (base b)) fun v =>
      let goal := (1 <<< high b)-1
      decide ((collect v &&& goal) = goal)
    test
  ) = true := by
  apply List.all_eq_true.mpr
  intro i mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 30000000 in
private theorem closed336 :
  ([336, 337, 338, 339, 340, 341, 342, 343] : List ℕ).all (
    let seed : ℕ := 0x48044320240a08320941220a41804a4180110c04120ca41020000a2410812092c00d86424812004d02880434010182412824414814804820022130406980032084520004802c10c860a00a0112520922514480906810c044200b09104000240a0ca0006112100104816814802586100822902002484590424080130100020c14882402d20410490014000d040a40a29140128040a0c94186512422194032010120100100c061061020004a44268121008801904800841028224148929860004a2020c90116802186030014084c309064040208805321a0110002114030024004424990912486084c90804522c004208861104309204a44028024001020a00901865328244908a0004d00484520436980800084524002982c02c801348348924000a04204901904005a0104422812000926094022080c32920584896084810484000814196800880530082090932c04024880906002d20430092900c10480424430800112186430c32100100d025808260901300264b0400802832ca0114086810c02502190024884520582024894810c20c26584822006d10100480c061828329260008360045120a41a00101840128241140a2180032502084490880522502034c108144309a25a48b0810510182004ca2100800522094092094d204a6400c14916022c044a0020110d301821b0484086122d22400c06012410da40808821069009244304340069004265940a28948220825b0826896810804490000982d32c02104c94112422180124496804c309865048928125108a00b40b4086c304205148a48844225064b08349921324240304a2882d129861144a48961205a0434c92196820d864a4c32816d129a64b4cb6e
    let ds := ((List.range 5000).filter seed.testBit).map (fun i => 2*i+1)
    let taps := (List.range 559).filter seed.testBit
    let spacing := fun (k d : ℕ) => Nat.rec (motive := fun _ => ℕ) 1 (fun i v => v ||| (v <<< (2^i*d))) k
    let width : ℕ := 131630
    let mark := fun (b d : ℕ) =>
      if d*d ≤ 2*(b+width)+1 then
        spacing ((Nat.log2 ((width+10000)/d)).succ) d >>> ((b+(d+1)/2)%d)
      else 0
    let marks := fun (b : ℕ) => ds.foldr (fun d v => mark b d ||| v) 0
    let bits := fun (b : ℕ) =>
      let ones := (1 <<< width)-1
      (ones ^^^ (marks b &&& ones)) ||| (seed >>> b)
    let force := fun (v : ℕ) (k : ℕ → Bool) => match v with | 0 => k 0 | a+1 => k (a+1)
    let collect := fun (v : ℕ) => taps.foldr (fun i acc => (v >>> i) ||| acc) 0
    let base := fun (b : ℕ) => 1+131072*b
    let high := fun (b : ℕ) => min 131072 (50000001-base b)
    let test := fun (b : ℕ) => force (bits (base b)) fun v =>
      let goal := (1 <<< high b)-1
      decide ((collect v &&& goal) = goal)
    test
  ) = true := by
  apply List.all_eq_true.mpr
  intro i mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 30000000 in
private theorem closed344 :
  ([344, 345, 346, 347, 348, 349, 350, 351] : List ℕ).all (
    let seed : ℕ := 0x48044320240a08320941220a41804a4180110c04120ca41020000a2410812092c00d86424812004d02880434010182412824414814804820022130406980032084520004802c10c860a00a0112520922514480906810c044200b09104000240a0ca0006112100104816814802586100822902002484590424080130100020c14882402d20410490014000d040a40a29140128040a0c94186512422194032010120100100c061061020004a44268121008801904800841028224148929860004a2020c90116802186030014084c309064040208805321a0110002114030024004424990912486084c90804522c004208861104309204a44028024001020a00901865328244908a0004d00484520436980800084524002982c02c801348348924000a04204901904005a0104422812000926094022080c32920584896084810484000814196800880530082090932c04024880906002d20430092900c10480424430800112186430c32100100d025808260901300264b0400802832ca0114086810c02502190024884520582024894810c20c26584822006d10100480c061828329260008360045120a41a00101840128241140a2180032502084490880522502034c108144309a25a48b0810510182004ca2100800522094092094d204a6400c14916022c044a0020110d301821b0484086122d22400c06012410da40808821069009244304340069004265940a28948220825b0826896810804490000982d32c02104c94112422180124496804c309865048928125108a00b40b4086c304205148a48844225064b08349921324240304a2882d129861144a48961205a0434c92196820d864a4c32816d129a64b4cb6e
    let ds := ((List.range 5000).filter seed.testBit).map (fun i => 2*i+1)
    let taps := (List.range 559).filter seed.testBit
    let spacing := fun (k d : ℕ) => Nat.rec (motive := fun _ => ℕ) 1 (fun i v => v ||| (v <<< (2^i*d))) k
    let width : ℕ := 131630
    let mark := fun (b d : ℕ) =>
      if d*d ≤ 2*(b+width)+1 then
        spacing ((Nat.log2 ((width+10000)/d)).succ) d >>> ((b+(d+1)/2)%d)
      else 0
    let marks := fun (b : ℕ) => ds.foldr (fun d v => mark b d ||| v) 0
    let bits := fun (b : ℕ) =>
      let ones := (1 <<< width)-1
      (ones ^^^ (marks b &&& ones)) ||| (seed >>> b)
    let force := fun (v : ℕ) (k : ℕ → Bool) => match v with | 0 => k 0 | a+1 => k (a+1)
    let collect := fun (v : ℕ) => taps.foldr (fun i acc => (v >>> i) ||| acc) 0
    let base := fun (b : ℕ) => 1+131072*b
    let high := fun (b : ℕ) => min 131072 (50000001-base b)
    let test := fun (b : ℕ) => force (bits (base b)) fun v =>
      let goal := (1 <<< high b)-1
      decide ((collect v &&& goal) = goal)
    test
  ) = true := by
  apply List.all_eq_true.mpr
  intro i mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 30000000 in
private theorem closed352 :
  ([352, 353, 354, 355, 356, 357, 358, 359] : List ℕ).all (
    let seed : ℕ := 0x48044320240a08320941220a41804a4180110c04120ca41020000a2410812092c00d86424812004d02880434010182412824414814804820022130406980032084520004802c10c860a00a0112520922514480906810c044200b09104000240a0ca0006112100104816814802586100822902002484590424080130100020c14882402d20410490014000d040a40a29140128040a0c94186512422194032010120100100c061061020004a44268121008801904800841028224148929860004a2020c90116802186030014084c309064040208805321a0110002114030024004424990912486084c90804522c004208861104309204a44028024001020a00901865328244908a0004d00484520436980800084524002982c02c801348348924000a04204901904005a0104422812000926094022080c32920584896084810484000814196800880530082090932c04024880906002d20430092900c10480424430800112186430c32100100d025808260901300264b0400802832ca0114086810c02502190024884520582024894810c20c26584822006d10100480c061828329260008360045120a41a00101840128241140a2180032502084490880522502034c108144309a25a48b0810510182004ca2100800522094092094d204a6400c14916022c044a0020110d301821b0484086122d22400c06012410da40808821069009244304340069004265940a28948220825b0826896810804490000982d32c02104c94112422180124496804c309865048928125108a00b40b4086c304205148a48844225064b08349921324240304a2882d129861144a48961205a0434c92196820d864a4c32816d129a64b4cb6e
    let ds := ((List.range 5000).filter seed.testBit).map (fun i => 2*i+1)
    let taps := (List.range 559).filter seed.testBit
    let spacing := fun (k d : ℕ) => Nat.rec (motive := fun _ => ℕ) 1 (fun i v => v ||| (v <<< (2^i*d))) k
    let width : ℕ := 131630
    let mark := fun (b d : ℕ) =>
      if d*d ≤ 2*(b+width)+1 then
        spacing ((Nat.log2 ((width+10000)/d)).succ) d >>> ((b+(d+1)/2)%d)
      else 0
    let marks := fun (b : ℕ) => ds.foldr (fun d v => mark b d ||| v) 0
    let bits := fun (b : ℕ) =>
      let ones := (1 <<< width)-1
      (ones ^^^ (marks b &&& ones)) ||| (seed >>> b)
    let force := fun (v : ℕ) (k : ℕ → Bool) => match v with | 0 => k 0 | a+1 => k (a+1)
    let collect := fun (v : ℕ) => taps.foldr (fun i acc => (v >>> i) ||| acc) 0
    let base := fun (b : ℕ) => 1+131072*b
    let high := fun (b : ℕ) => min 131072 (50000001-base b)
    let test := fun (b : ℕ) => force (bits (base b)) fun v =>
      let goal := (1 <<< high b)-1
      decide ((collect v &&& goal) = goal)
    test
  ) = true := by
  apply List.all_eq_true.mpr
  intro i mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 30000000 in
private theorem closed360 :
  ([360, 361, 362, 363, 364, 365, 366, 367] : List ℕ).all (
    let seed : ℕ := 0x48044320240a08320941220a41804a4180110c04120ca41020000a2410812092c00d86424812004d02880434010182412824414814804820022130406980032084520004802c10c860a00a0112520922514480906810c044200b09104000240a0ca0006112100104816814802586100822902002484590424080130100020c14882402d20410490014000d040a40a29140128040a0c94186512422194032010120100100c061061020004a44268121008801904800841028224148929860004a2020c90116802186030014084c309064040208805321a0110002114030024004424990912486084c90804522c004208861104309204a44028024001020a00901865328244908a0004d00484520436980800084524002982c02c801348348924000a04204901904005a0104422812000926094022080c32920584896084810484000814196800880530082090932c04024880906002d20430092900c10480424430800112186430c32100100d025808260901300264b0400802832ca0114086810c02502190024884520582024894810c20c26584822006d10100480c061828329260008360045120a41a00101840128241140a2180032502084490880522502034c108144309a25a48b0810510182004ca2100800522094092094d204a6400c14916022c044a0020110d301821b0484086122d22400c06012410da40808821069009244304340069004265940a28948220825b0826896810804490000982d32c02104c94112422180124496804c309865048928125108a00b40b4086c304205148a48844225064b08349921324240304a2882d129861144a48961205a0434c92196820d864a4c32816d129a64b4cb6e
    let ds := ((List.range 5000).filter seed.testBit).map (fun i => 2*i+1)
    let taps := (List.range 559).filter seed.testBit
    let spacing := fun (k d : ℕ) => Nat.rec (motive := fun _ => ℕ) 1 (fun i v => v ||| (v <<< (2^i*d))) k
    let width : ℕ := 131630
    let mark := fun (b d : ℕ) =>
      if d*d ≤ 2*(b+width)+1 then
        spacing ((Nat.log2 ((width+10000)/d)).succ) d >>> ((b+(d+1)/2)%d)
      else 0
    let marks := fun (b : ℕ) => ds.foldr (fun d v => mark b d ||| v) 0
    let bits := fun (b : ℕ) =>
      let ones := (1 <<< width)-1
      (ones ^^^ (marks b &&& ones)) ||| (seed >>> b)
    let force := fun (v : ℕ) (k : ℕ → Bool) => match v with | 0 => k 0 | a+1 => k (a+1)
    let collect := fun (v : ℕ) => taps.foldr (fun i acc => (v >>> i) ||| acc) 0
    let base := fun (b : ℕ) => 1+131072*b
    let high := fun (b : ℕ) => min 131072 (50000001-base b)
    let test := fun (b : ℕ) => force (bits (base b)) fun v =>
      let goal := (1 <<< high b)-1
      decide ((collect v &&& goal) = goal)
    test
  ) = true := by
  apply List.all_eq_true.mpr
  intro i mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 30000000 in
private theorem closed368 :
  ([368, 369, 370, 371, 372, 373, 374, 375] : List ℕ).all (
    let seed : ℕ := 0x48044320240a08320941220a41804a4180110c04120ca41020000a2410812092c00d86424812004d02880434010182412824414814804820022130406980032084520004802c10c860a00a0112520922514480906810c044200b09104000240a0ca0006112100104816814802586100822902002484590424080130100020c14882402d20410490014000d040a40a29140128040a0c94186512422194032010120100100c061061020004a44268121008801904800841028224148929860004a2020c90116802186030014084c309064040208805321a0110002114030024004424990912486084c90804522c004208861104309204a44028024001020a00901865328244908a0004d00484520436980800084524002982c02c801348348924000a04204901904005a0104422812000926094022080c32920584896084810484000814196800880530082090932c04024880906002d20430092900c10480424430800112186430c32100100d025808260901300264b0400802832ca0114086810c02502190024884520582024894810c20c26584822006d10100480c061828329260008360045120a41a00101840128241140a2180032502084490880522502034c108144309a25a48b0810510182004ca2100800522094092094d204a6400c14916022c044a0020110d301821b0484086122d22400c06012410da40808821069009244304340069004265940a28948220825b0826896810804490000982d32c02104c94112422180124496804c309865048928125108a00b40b4086c304205148a48844225064b08349921324240304a2882d129861144a48961205a0434c92196820d864a4c32816d129a64b4cb6e
    let ds := ((List.range 5000).filter seed.testBit).map (fun i => 2*i+1)
    let taps := (List.range 559).filter seed.testBit
    let spacing := fun (k d : ℕ) => Nat.rec (motive := fun _ => ℕ) 1 (fun i v => v ||| (v <<< (2^i*d))) k
    let width : ℕ := 131630
    let mark := fun (b d : ℕ) =>
      if d*d ≤ 2*(b+width)+1 then
        spacing ((Nat.log2 ((width+10000)/d)).succ) d >>> ((b+(d+1)/2)%d)
      else 0
    let marks := fun (b : ℕ) => ds.foldr (fun d v => mark b d ||| v) 0
    let bits := fun (b : ℕ) =>
      let ones := (1 <<< width)-1
      (ones ^^^ (marks b &&& ones)) ||| (seed >>> b)
    let force := fun (v : ℕ) (k : ℕ → Bool) => match v with | 0 => k 0 | a+1 => k (a+1)
    let collect := fun (v : ℕ) => taps.foldr (fun i acc => (v >>> i) ||| acc) 0
    let base := fun (b : ℕ) => 1+131072*b
    let high := fun (b : ℕ) => min 131072 (50000001-base b)
    let test := fun (b : ℕ) => force (bits (base b)) fun v =>
      let goal := (1 <<< high b)-1
      decide ((collect v &&& goal) = goal)
    test
  ) = true := by
  apply List.all_eq_true.mpr
  intro i mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 30000000 in
private theorem closed376 :
  ([376, 377, 378, 379, 380, 381] : List ℕ).all (
    let seed : ℕ := 0x48044320240a08320941220a41804a4180110c04120ca41020000a2410812092c00d86424812004d02880434010182412824414814804820022130406980032084520004802c10c860a00a0112520922514480906810c044200b09104000240a0ca0006112100104816814802586100822902002484590424080130100020c14882402d20410490014000d040a40a29140128040a0c94186512422194032010120100100c061061020004a44268121008801904800841028224148929860004a2020c90116802186030014084c309064040208805321a0110002114030024004424990912486084c90804522c004208861104309204a44028024001020a00901865328244908a0004d00484520436980800084524002982c02c801348348924000a04204901904005a0104422812000926094022080c32920584896084810484000814196800880530082090932c04024880906002d20430092900c10480424430800112186430c32100100d025808260901300264b0400802832ca0114086810c02502190024884520582024894810c20c26584822006d10100480c061828329260008360045120a41a00101840128241140a2180032502084490880522502034c108144309a25a48b0810510182004ca2100800522094092094d204a6400c14916022c044a0020110d301821b0484086122d22400c06012410da40808821069009244304340069004265940a28948220825b0826896810804490000982d32c02104c94112422180124496804c309865048928125108a00b40b4086c304205148a48844225064b08349921324240304a2882d129861144a48961205a0434c92196820d864a4c32816d129a64b4cb6e
    let ds := ((List.range 5000).filter seed.testBit).map (fun i => 2*i+1)
    let taps := (List.range 559).filter seed.testBit
    let spacing := fun (k d : ℕ) => Nat.rec (motive := fun _ => ℕ) 1 (fun i v => v ||| (v <<< (2^i*d))) k
    let width : ℕ := 131630
    let mark := fun (b d : ℕ) =>
      if d*d ≤ 2*(b+width)+1 then
        spacing ((Nat.log2 ((width+10000)/d)).succ) d >>> ((b+(d+1)/2)%d)
      else 0
    let marks := fun (b : ℕ) => ds.foldr (fun d v => mark b d ||| v) 0
    let bits := fun (b : ℕ) =>
      let ones := (1 <<< width)-1
      (ones ^^^ (marks b &&& ones)) ||| (seed >>> b)
    let force := fun (v : ℕ) (k : ℕ → Bool) => match v with | 0 => k 0 | a+1 => k (a+1)
    let collect := fun (v : ℕ) => taps.foldr (fun i acc => (v >>> i) ||| acc) 0
    let base := fun (b : ℕ) => 1+131072*b
    let high := fun (b : ℕ) => min 131072 (50000001-base b)
    let test := fun (b : ℕ) => force (bits (base b)) fun v =>
      let goal := (1 <<< high b)-1
      decide ((collect v &&& goal) = goal)
    test
  ) = true := by
  apply List.all_eq_true.mpr
  intro i mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

section
variable (f : ℕ → Bool) (eqn : f =
  (
    let seed : ℕ := 0x48044320240a08320941220a41804a4180110c04120ca41020000a2410812092c00d86424812004d02880434010182412824414814804820022130406980032084520004802c10c860a00a0112520922514480906810c044200b09104000240a0ca0006112100104816814802586100822902002484590424080130100020c14882402d20410490014000d040a40a29140128040a0c94186512422194032010120100100c061061020004a44268121008801904800841028224148929860004a2020c90116802186030014084c309064040208805321a0110002114030024004424990912486084c90804522c004208861104309204a44028024001020a00901865328244908a0004d00484520436980800084524002982c02c801348348924000a04204901904005a0104422812000926094022080c32920584896084810484000814196800880530082090932c04024880906002d20430092900c10480424430800112186430c32100100d025808260901300264b0400802832ca0114086810c02502190024884520582024894810c20c26584822006d10100480c061828329260008360045120a41a00101840128241140a2180032502084490880522502034c108144309a25a48b0810510182004ca2100800522094092094d204a6400c14916022c044a0020110d301821b0484086122d22400c06012410da40808821069009244304340069004265940a28948220825b0826896810804490000982d32c02104c94112422180124496804c309865048928125108a00b40b4086c304205148a48844225064b08349921324240304a2882d129861144a48961205a0434c92196820d864a4c32816d129a64b4cb6e
    let ds := ((List.range 5000).filter seed.testBit).map (fun i => 2*i+1)
    let taps := (List.range 559).filter seed.testBit
    let spacing := fun (k d : ℕ) => Nat.rec (motive := fun _ => ℕ) 1 (fun i v => v ||| (v <<< (2^i*d))) k
    let width : ℕ := 131630
    let mark := fun (b d : ℕ) =>
      if d*d ≤ 2*(b+width)+1 then
        spacing ((Nat.log2 ((width+10000)/d)).succ) d >>> ((b+(d+1)/2)%d)
      else 0
    let marks := fun (b : ℕ) => ds.foldr (fun d v => mark b d ||| v) 0
    let bits := fun (b : ℕ) =>
      let ones := (1 <<< width)-1
      (ones ^^^ (marks b &&& ones)) ||| (seed >>> b)
    let force := fun (v : ℕ) (k : ℕ → Bool) => match v with | 0 => k 0 | a+1 => k (a+1)
    let collect := fun (v : ℕ) => taps.foldr (fun i acc => (v >>> i) ||| acc) 0
    let base := fun (b : ℕ) => 1+131072*b
    let high := fun (b : ℕ) => min 131072 (50000001-base b)
    let test := fun (b : ℕ) => force (bits (base b)) fun v =>
      let goal := (1 <<< high b)-1
      decide ((collect v &&& goal) = goal)
    test
  ))
include eqn


set_option maxRecDepth 65536 in
set_option maxHeartbeats 30000000 in
private theorem band0 (b : ℕ) (lo : 0 ≤ b) (hi : b < 16) : f b = true := by
  by_cases top8 : b < 8
  · exact takeRange eqn closed0 0 8 (by decide) (by omega) (by omega)
  exact takeRange eqn closed8 8 8 (by decide) (by omega) (by omega)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 30000000 in
private theorem band16 (b : ℕ) (lo : 16 ≤ b) (hi : b < 32) : f b = true := by
  by_cases top24 : b < 24
  · exact takeRange eqn closed16 16 8 (by decide) (by omega) (by omega)
  exact takeRange eqn closed24 24 8 (by decide) (by omega) (by omega)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 30000000 in
private theorem band32 (b : ℕ) (lo : 32 ≤ b) (hi : b < 48) : f b = true := by
  by_cases top40 : b < 40
  · exact takeRange eqn closed32 32 8 (by decide) (by omega) (by omega)
  exact takeRange eqn closed40 40 8 (by decide) (by omega) (by omega)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 30000000 in
private theorem band48 (b : ℕ) (lo : 48 ≤ b) (hi : b < 64) : f b = true := by
  by_cases top56 : b < 56
  · exact takeRange eqn closed48 48 8 (by decide) (by omega) (by omega)
  exact takeRange eqn closed56 56 8 (by decide) (by omega) (by omega)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 30000000 in
private theorem band64 (b : ℕ) (lo : 64 ≤ b) (hi : b < 80) : f b = true := by
  by_cases top72 : b < 72
  · exact takeRange eqn closed64 64 8 (by decide) (by omega) (by omega)
  exact takeRange eqn closed72 72 8 (by decide) (by omega) (by omega)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 30000000 in
private theorem band80 (b : ℕ) (lo : 80 ≤ b) (hi : b < 96) : f b = true := by
  by_cases top88 : b < 88
  · exact takeRange eqn closed80 80 8 (by decide) (by omega) (by omega)
  exact takeRange eqn closed88 88 8 (by decide) (by omega) (by omega)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 30000000 in
private theorem band96 (b : ℕ) (lo : 96 ≤ b) (hi : b < 112) : f b = true := by
  by_cases top104 : b < 104
  · exact takeRange eqn closed96 96 8 (by decide) (by omega) (by omega)
  exact takeRange eqn closed104 104 8 (by decide) (by omega) (by omega)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 30000000 in
private theorem band112 (b : ℕ) (lo : 112 ≤ b) (hi : b < 128) : f b = true := by
  by_cases top120 : b < 120
  · exact takeRange eqn closed112 112 8 (by decide) (by omega) (by omega)
  exact takeRange eqn closed120 120 8 (by decide) (by omega) (by omega)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 30000000 in
private theorem band128 (b : ℕ) (lo : 128 ≤ b) (hi : b < 144) : f b = true := by
  by_cases top136 : b < 136
  · exact takeRange eqn closed128 128 8 (by decide) (by omega) (by omega)
  exact takeRange eqn closed136 136 8 (by decide) (by omega) (by omega)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 30000000 in
private theorem band144 (b : ℕ) (lo : 144 ≤ b) (hi : b < 160) : f b = true := by
  by_cases top152 : b < 152
  · exact takeRange eqn closed144 144 8 (by decide) (by omega) (by omega)
  exact takeRange eqn closed152 152 8 (by decide) (by omega) (by omega)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 30000000 in
private theorem band160 (b : ℕ) (lo : 160 ≤ b) (hi : b < 176) : f b = true := by
  by_cases top168 : b < 168
  · exact takeRange eqn closed160 160 8 (by decide) (by omega) (by omega)
  exact takeRange eqn closed168 168 8 (by decide) (by omega) (by omega)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 30000000 in
private theorem band176 (b : ℕ) (lo : 176 ≤ b) (hi : b < 192) : f b = true := by
  by_cases top184 : b < 184
  · exact takeRange eqn closed176 176 8 (by decide) (by omega) (by omega)
  exact takeRange eqn closed184 184 8 (by decide) (by omega) (by omega)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 30000000 in
private theorem band192 (b : ℕ) (lo : 192 ≤ b) (hi : b < 208) : f b = true := by
  by_cases top200 : b < 200
  · exact takeRange eqn closed192 192 8 (by decide) (by omega) (by omega)
  exact takeRange eqn closed200 200 8 (by decide) (by omega) (by omega)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 30000000 in
private theorem band208 (b : ℕ) (lo : 208 ≤ b) (hi : b < 224) : f b = true := by
  by_cases top216 : b < 216
  · exact takeRange eqn closed208 208 8 (by decide) (by omega) (by omega)
  exact takeRange eqn closed216 216 8 (by decide) (by omega) (by omega)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 30000000 in
private theorem band224 (b : ℕ) (lo : 224 ≤ b) (hi : b < 240) : f b = true := by
  by_cases top232 : b < 232
  · exact takeRange eqn closed224 224 8 (by decide) (by omega) (by omega)
  exact takeRange eqn closed232 232 8 (by decide) (by omega) (by omega)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 30000000 in
private theorem band240 (b : ℕ) (lo : 240 ≤ b) (hi : b < 256) : f b = true := by
  by_cases top248 : b < 248
  · exact takeRange eqn closed240 240 8 (by decide) (by omega) (by omega)
  exact takeRange eqn closed248 248 8 (by decide) (by omega) (by omega)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 30000000 in
private theorem band256 (b : ℕ) (lo : 256 ≤ b) (hi : b < 272) : f b = true := by
  by_cases top264 : b < 264
  · exact takeRange eqn closed256 256 8 (by decide) (by omega) (by omega)
  exact takeRange eqn closed264 264 8 (by decide) (by omega) (by omega)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 30000000 in
private theorem band272 (b : ℕ) (lo : 272 ≤ b) (hi : b < 288) : f b = true := by
  by_cases top280 : b < 280
  · exact takeRange eqn closed272 272 8 (by decide) (by omega) (by omega)
  exact takeRange eqn closed280 280 8 (by decide) (by omega) (by omega)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 30000000 in
private theorem band288 (b : ℕ) (lo : 288 ≤ b) (hi : b < 304) : f b = true := by
  by_cases top296 : b < 296
  · exact takeRange eqn closed288 288 8 (by decide) (by omega) (by omega)
  exact takeRange eqn closed296 296 8 (by decide) (by omega) (by omega)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 30000000 in
private theorem band304 (b : ℕ) (lo : 304 ≤ b) (hi : b < 320) : f b = true := by
  by_cases top312 : b < 312
  · exact takeRange eqn closed304 304 8 (by decide) (by omega) (by omega)
  exact takeRange eqn closed312 312 8 (by decide) (by omega) (by omega)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 30000000 in
private theorem band320 (b : ℕ) (lo : 320 ≤ b) (hi : b < 336) : f b = true := by
  by_cases top328 : b < 328
  · exact takeRange eqn closed320 320 8 (by decide) (by omega) (by omega)
  exact takeRange eqn closed328 328 8 (by decide) (by omega) (by omega)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 30000000 in
private theorem band336 (b : ℕ) (lo : 336 ≤ b) (hi : b < 352) : f b = true := by
  by_cases top344 : b < 344
  · exact takeRange eqn closed336 336 8 (by decide) (by omega) (by omega)
  exact takeRange eqn closed344 344 8 (by decide) (by omega) (by omega)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 30000000 in
private theorem band352 (b : ℕ) (lo : 352 ≤ b) (hi : b < 368) : f b = true := by
  by_cases top360 : b < 360
  · exact takeRange eqn closed352 352 8 (by decide) (by omega) (by omega)
  exact takeRange eqn closed360 360 8 (by decide) (by omega) (by omega)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 30000000 in
private theorem band368 (b : ℕ) (lo : 368 ≤ b) (hi : b < 382) : f b = true := by
  by_cases top376 : b < 376
  · exact takeRange eqn closed368 368 8 (by decide) (by omega) (by omega)
  exact takeRange eqn closed376 376 6 (by decide) (by omega) (by omega)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 30000000 in
private theorem allCells (b : ℕ) (h : b < 382) : f b = true := by
  by_cases h16 : b < 16
  · exact band0 f eqn b (by omega) h16
  by_cases h32 : b < 32
  · exact band16 f eqn b (by omega) h32
  by_cases h48 : b < 48
  · exact band32 f eqn b (by omega) h48
  by_cases h64 : b < 64
  · exact band48 f eqn b (by omega) h64
  by_cases h80 : b < 80
  · exact band64 f eqn b (by omega) h80
  by_cases h96 : b < 96
  · exact band80 f eqn b (by omega) h96
  by_cases h112 : b < 112
  · exact band96 f eqn b (by omega) h112
  by_cases h128 : b < 128
  · exact band112 f eqn b (by omega) h128
  by_cases h144 : b < 144
  · exact band128 f eqn b (by omega) h144
  by_cases h160 : b < 160
  · exact band144 f eqn b (by omega) h160
  by_cases h176 : b < 176
  · exact band160 f eqn b (by omega) h176
  by_cases h192 : b < 192
  · exact band176 f eqn b (by omega) h192
  by_cases h208 : b < 208
  · exact band192 f eqn b (by omega) h208
  by_cases h224 : b < 224
  · exact band208 f eqn b (by omega) h224
  by_cases h240 : b < 240
  · exact band224 f eqn b (by omega) h240
  by_cases h256 : b < 256
  · exact band240 f eqn b (by omega) h256
  by_cases h272 : b < 272
  · exact band256 f eqn b (by omega) h272
  by_cases h288 : b < 288
  · exact band272 f eqn b (by omega) h288
  by_cases h304 : b < 304
  · exact band288 f eqn b (by omega) h304
  by_cases h320 : b < 320
  · exact band304 f eqn b (by omega) h320
  by_cases h336 : b < 336
  · exact band320 f eqn b (by omega) h336
  by_cases h352 : b < 352
  · exact band336 f eqn b (by omega) h352
  by_cases h368 : b < 368
  · exact band352 f eqn b (by omega) h368
  exact band368 f eqn b (by omega) h
end

private theorem trialPrime {p b : ℕ} (hp : 2 ≤ p) (lower : b < p)
    (top : p < (b+1)^2) : p.Prime ↔ p.gcd (Nat.factorial b) = 1 := by
  constructor
  · intro isprime
    exact isprime.coprime_iff_not_dvd.mpr (fun h => (Nat.not_le.mpr lower) (isprime.dvd_factorial.mp h))
  · intro cop
    refine Nat.prime_def_le_sqrt.mpr ⟨hp,?_⟩
    intro d hd hs hdv
    have root : p.sqrt < b+1 := Nat.sqrt_lt.mpr (by simpa [pow_two] using top)
    have hf : d ∣ Nat.factorial b := Nat.dvd_factorial (by omega) (by omega)
    have one : d ∣ 1 := cop ▸ Nat.dvd_gcd hdv hf
    have := Nat.le_of_dvd (by decide : 0 < 1) one
    omega

section
variable (g : ℕ → Bool) (spec : g = fun i =>
  let recCheck := fun (p : ℕ) =>
    if p ≤ 10 then decide (p=2 ∨ p=3 ∨ p=5 ∨ p=7)
    else if p ≤ 100 then decide (p.gcd 3628800 = 1)
    else decide (p.gcd 93326215443944152681699238856266700490715968264381621468592963895217599993229915608941463976156518286253697920827223758251185210916864000000000000000000000000 = 1)
  (0x48044320240a08320941220a41804a4180110c04120ca41020000a2410812092c00d86424812004d02880434010182412824414814804820022130406980032084520004802c10c860a00a0112520922514480906810c044200b09104000240a0ca0006112100104816814802586100822902002484590424080130100020c14882402d20410490014000d040a40a29140128040a0c94186512422194032010120100100c061061020004a44268121008801904800841028224148929860004a2020c90116802186030014084c309064040208805321a0110002114030024004424990912486084c90804522c004208861104309204a44028024001020a00901865328244908a0004d00484520436980800084524002982c02c801348348924000a04204901904005a0104422812000926094022080c32920584896084810484000814196800880530082090932c04024880906002d20430092900c10480424430800112186430c32100100d025808260901300264b0400802832ca0114086810c02502190024884520582024894810c20c26584822006d10100480c061828329260008360045120a41a00101840128241140a2180032502084490880522502034c108144309a25a48b0810510182004ca2100800522094092094d204a6400c14916022c044a0020110d301821b0484086122d22400c06012410da40808821069009244304340069004265940a28948220825b0826896810804490000982d32c02104c94112422180124496804c309865048928125108a00b40b4086c304205148a48844225064b08349921324240304a2882d129861144a48961205a0434c92196820d864a4c32816d129a64b4cb6e : ℕ).testBit i == recCheck (2*i+1))
include spec

set_option maxRecDepth 65536 in
set_option maxHeartbeats 30000000 in
private theorem seedCell0 : (List.range 250).all (fun j => g (0*250+j)) = true := by
  rw [spec]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 30000000 in
private theorem seedCell1 : (List.range 250).all (fun j => g (1*250+j)) = true := by
  rw [spec]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 30000000 in
private theorem seedCell2 : (List.range 250).all (fun j => g (2*250+j)) = true := by
  rw [spec]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 30000000 in
private theorem seedCell3 : (List.range 250).all (fun j => g (3*250+j)) = true := by
  rw [spec]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 30000000 in
private theorem seedCell4 : (List.range 250).all (fun j => g (4*250+j)) = true := by
  rw [spec]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 30000000 in
private theorem seedCell5 : (List.range 250).all (fun j => g (5*250+j)) = true := by
  rw [spec]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 30000000 in
private theorem seedCell6 : (List.range 250).all (fun j => g (6*250+j)) = true := by
  rw [spec]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 30000000 in
private theorem seedCell7 : (List.range 250).all (fun j => g (7*250+j)) = true := by
  rw [spec]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 30000000 in
private theorem seedCell8 : (List.range 250).all (fun j => g (8*250+j)) = true := by
  rw [spec]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 30000000 in
private theorem seedCell9 : (List.range 250).all (fun j => g (9*250+j)) = true := by
  rw [spec]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 30000000 in
private theorem seedCell10 : (List.range 250).all (fun j => g (10*250+j)) = true := by
  rw [spec]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 30000000 in
private theorem seedCell11 : (List.range 250).all (fun j => g (11*250+j)) = true := by
  rw [spec]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 30000000 in
private theorem seedCell12 : (List.range 250).all (fun j => g (12*250+j)) = true := by
  rw [spec]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 30000000 in
private theorem seedCell13 : (List.range 250).all (fun j => g (13*250+j)) = true := by
  rw [spec]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 30000000 in
private theorem seedCell14 : (List.range 250).all (fun j => g (14*250+j)) = true := by
  rw [spec]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 30000000 in
private theorem seedCell15 : (List.range 250).all (fun j => g (15*250+j)) = true := by
  rw [spec]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 30000000 in
private theorem seedCell16 : (List.range 250).all (fun j => g (16*250+j)) = true := by
  rw [spec]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 30000000 in
private theorem seedCell17 : (List.range 250).all (fun j => g (17*250+j)) = true := by
  rw [spec]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 30000000 in
private theorem seedCell18 : (List.range 250).all (fun j => g (18*250+j)) = true := by
  rw [spec]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 30000000 in
private theorem seedCell19 : (List.range 250).all (fun j => g (19*250+j)) = true := by
  rw [spec]
  decide +kernel

private theorem seedCellEvery (b : ℕ) (hb : b < 20) :
    (List.range 250).all (fun j => g (b*250+j)) = true := by
  interval_cases b
  · exact seedCell0 g spec
  · exact seedCell1 g spec
  · exact seedCell2 g spec
  · exact seedCell3 g spec
  · exact seedCell4 g spec
  · exact seedCell5 g spec
  · exact seedCell6 g spec
  · exact seedCell7 g spec
  · exact seedCell8 g spec
  · exact seedCell9 g spec
  · exact seedCell10 g spec
  · exact seedCell11 g spec
  · exact seedCell12 g spec
  · exact seedCell13 g spec
  · exact seedCell14 g spec
  · exact seedCell15 g spec
  · exact seedCell16 g spec
  · exact seedCell17 g spec
  · exact seedCell18 g spec
  · exact seedCell19 g spec

private theorem seedChecked (i : ℕ) (hi : i < 5000) : g i = true := by
  have c := seedCellEvery g spec (i/250) (by omega)
  have r := List.all_eq_true.mp c (i%250) (List.mem_range.mpr (Nat.mod_lt _ (by decide)))
  have eq : i/250*250+i%250 = i := by omega
  simpa only [eq] using r
end

set_option maxRecDepth 65536 in
set_option maxHeartbeats 30000000 in
private theorem semanticWidth (w : ℕ) (hw : w = 131630)
    (checks : ∀ (f : ℕ → Bool), f =
  (
    let seed : ℕ := 0x48044320240a08320941220a41804a4180110c04120ca41020000a2410812092c00d86424812004d02880434010182412824414814804820022130406980032084520004802c10c860a00a0112520922514480906810c044200b09104000240a0ca0006112100104816814802586100822902002484590424080130100020c14882402d20410490014000d040a40a29140128040a0c94186512422194032010120100100c061061020004a44268121008801904800841028224148929860004a2020c90116802186030014084c309064040208805321a0110002114030024004424990912486084c90804522c004208861104309204a44028024001020a00901865328244908a0004d00484520436980800084524002982c02c801348348924000a04204901904005a0104422812000926094022080c32920584896084810484000814196800880530082090932c04024880906002d20430092900c10480424430800112186430c32100100d025808260901300264b0400802832ca0114086810c02502190024884520582024894810c20c26584822006d10100480c061828329260008360045120a41a00101840128241140a2180032502084490880522502034c108144309a25a48b0810510182004ca2100800522094092094d204a6400c14916022c044a0020110d301821b0484086122d22400c06012410da40808821069009244304340069004265940a28948220825b0826896810804490000982d32c02104c94112422180124496804c309865048928125108a00b40b4086c304205148a48844225064b08349921324240304a2882d129861144a48961205a0434c92196820d864a4c32816d129a64b4cb6e
    let ds := ((List.range 5000).filter seed.testBit).map (fun i => 2*i+1)
    let taps := (List.range 559).filter seed.testBit
    let spacing := fun (k d : ℕ) => Nat.rec (motive := fun _ => ℕ) 1 (fun i v => v ||| (v <<< (2^i*d))) k
    let width : ℕ := w
    let mark := fun (b d : ℕ) =>
      if d*d ≤ 2*(b+width)+1 then
        spacing ((Nat.log2 ((width+10000)/d)).succ) d >>> ((b+(d+1)/2)%d)
      else 0
    let marks := fun (b : ℕ) => ds.foldr (fun d v => mark b d ||| v) 0
    let bits := fun (b : ℕ) =>
      let ones := (1 <<< width)-1
      (ones ^^^ (marks b &&& ones)) ||| (seed >>> b)
    let force := fun (v : ℕ) (k : ℕ → Bool) => match v with | 0 => k 0 | a+1 => k (a+1)
    let collect := fun (v : ℕ) => taps.foldr (fun i acc => (v >>> i) ||| acc) 0
    let base := fun (b : ℕ) => 1+131072*b
    let high := fun (b : ℕ) => min 131072 (50000001-base b)
    let test := fun (b : ℕ) => force (bits (base b)) fun v =>
      let goal := (1 <<< high b)-1
      decide ((collect v &&& goal) = goal)
    test
  ) → ∀ b : ℕ, b < 382 → f b = true) (n : ℕ) (hn : 2 ≤ n) (hmax : n ≤ 100000000) (he : Even n) :
    ∃ p : ℕ, p.Prime ∧ Odd p ∧ p ≤ 1117 ∧ (n+p).Prime := by
  let seed : ℕ := 0x48044320240a08320941220a41804a4180110c04120ca41020000a2410812092c00d86424812004d02880434010182412824414814804820022130406980032084520004802c10c860a00a0112520922514480906810c044200b09104000240a0ca0006112100104816814802586100822902002484590424080130100020c14882402d20410490014000d040a40a29140128040a0c94186512422194032010120100100c061061020004a44268121008801904800841028224148929860004a2020c90116802186030014084c309064040208805321a0110002114030024004424990912486084c90804522c004208861104309204a44028024001020a00901865328244908a0004d00484520436980800084524002982c02c801348348924000a04204901904005a0104422812000926094022080c32920584896084810484000814196800880530082090932c04024880906002d20430092900c10480424430800112186430c32100100d025808260901300264b0400802832ca0114086810c02502190024884520582024894810c20c26584822006d10100480c061828329260008360045120a41a00101840128241140a2180032502084490880522502034c108144309a25a48b0810510182004ca2100800522094092094d204a6400c14916022c044a0020110d301821b0484086122d22400c06012410da40808821069009244304340069004265940a28948220825b0826896810804490000982d32c02104c94112422180124496804c309865048928125108a00b40b4086c304205148a48844225064b08349921324240304a2882d129861144a48961205a0434c92196820d864a4c32816d129a64b4cb6e
  let ds := ((List.range 5000).filter seed.testBit).map (fun i => 2*i+1)
  let taps := (List.range 559).filter seed.testBit
  let spacing := fun (k d : ℕ) => Nat.rec (motive := fun _ => ℕ) 1 (fun i v => v ||| (v <<< (2^i*d))) k
  let width : ℕ := w
  let mark := fun (b d : ℕ) =>
    if d*d ≤ 2*(b+width)+1 then
      spacing ((Nat.log2 ((width+10000)/d)).succ) d >>> ((b+(d+1)/2)%d)
    else 0
  let marks := fun (b : ℕ) => ds.foldr (fun d v => mark b d ||| v) 0
  let bits := fun (b : ℕ) =>
    let ones := (1 <<< width)-1
    (ones ^^^ (marks b &&& ones)) ||| (seed >>> b)
  let force := fun (v : ℕ) (k : ℕ → Bool) => match v with | 0 => k 0 | a+1 => k (a+1)
  let collect := fun (v : ℕ) => taps.foldr (fun i acc => (v >>> i) ||| acc) 0
  let base := fun (b : ℕ) => 1+131072*b
  let high := fun (b : ℕ) => min 131072 (50000001-base b)
  let test := fun (b : ℕ) => force (bits (base b)) fun v =>
    let goal := (1 <<< high b)-1
    decide ((collect v &&& goal) = goal)
  let assess := fun (p : ℕ) =>
    if p ≤ 10 then decide (p=2 ∨ p=3 ∨ p=5 ∨ p=7)
    else if p ≤ 100 then decide (p.gcd 3628800 = 1)
    else decide (p.gcd 93326215443944152681699238856266700490715968264381621468592963895217599993229915608941463976156518286253697920827223758251185210916864000000000000000000000000 = 1)
  have recognize (q : ℕ) (small : q < 10000) : assess q = true ↔ q.Prime := by
    dsimp only [assess]
    split
    · rename_i low
      interval_cases q <;> decide
    · rename_i low
      split
      · rename_i mid
        simp only [decide_eq_true_eq]
        exact (trialPrime (b:=10) (by omega) (by omega) (by norm_num; omega)).symm
      · rename_i mid
        simp only [decide_eq_true_eq]
        exact (trialPrime (b:=100) (by omega) (by omega) (by norm_num; omega)).symm
  have seed_cert (i : ℕ) (hi : i < 5000) : seed.testBit i = true ↔ (2*i+1).Prime := by
    have eq := seedChecked (fun a => seed.testBit a == assess (2*a+1)) (by rfl) i hi
    have heq : seed.testBit i = assess (2*i+1) := beq_iff_eq.mp eq
    rw [heq]
    exact recognize _ (by omega)
  have seed_size : seed < 2^5000 := by dsimp only [seed]; decide +kernel
  have sHit (k d j : ℕ) (dv : d ∣ j) (bound : j < 2^k*d) :
      (spacing k d).testBit j = true := by
    induction k generalizing j with
    | zero =>
      simp only [pow_zero,one_mul] at bound
      have z : j = 0 := by
        by_contra ne
        have := Nat.le_of_dvd (Nat.zero_lt_of_ne_zero ne) dv
        omega
      simp [spacing,z]
    | succ k ih =>
      change ((spacing k d) ||| ((spacing k d) <<< (2^k*d))).testBit j = true
      simp only [Nat.testBit_or,Bool.or_eq_true]
      by_cases hj : j < 2^k*d
      · exact Or.inl (ih j dv hj)
      · right
        have le : 2^k*d ≤ j := by omega
        simp only [Nat.testBit_shiftLeft, le, decide_true, Bool.true_and]
        apply ih (j-2^k*d) (Nat.dvd_sub dv (dvd_mul_left ..))
        rw [pow_succ,Nat.mul_right_comm] at bound
        omega
  have mHit (b d j : ℕ) (hd : 2 ≤ d) (dmax : d ≤ 10000) (hw : j < width)
      (hdv : d ∣ 2*(b+j)+1) (cut : d*d ≤ 2*(b+width)+1) :
      (mark b d).testBit j = true := by
    have oddQ : Odd (2*(b+j)+1) := ⟨b+j,by omega⟩
    obtain ⟨t,ht⟩ := oddQ.of_dvd_nat hdv
    have nonz : 0 < d := by omega
    have divides : d ∣ b+(d+1)/2+j := by
      have cop : d.Coprime 2 := Nat.coprime_two_right.mpr ⟨t,ht⟩
      apply cop.dvd_of_dvd_mul_left
      rw [show 2*(b+(d+1)/2+j) = (2*(b+j)+1)+d by omega]
      exact dvd_add hdv dvd_rfl
    simp only [mark,if_pos cut,Nat.testBit_shiftRight]
    refine sHit ((Nat.log2 ((width+10000)/d)).succ) d ((b+(d+1)/2)%d+j) ?_ ?_
    · apply Nat.modEq_zero_iff_dvd.mp
      exact ((Nat.mod_modEq (b+(d+1)/2) d).add_right j).trans (Nat.modEq_zero_iff_dvd.mpr divides)
    · rw [Nat.log2_eq_log_two]
      have up := Nat.lt_pow_succ_log_self (by decide : 1 < 2) ((width+10000)/d)
      have span := (Nat.div_lt_iff_lt_mul nonz).mp up
      have rem := Nat.mod_lt (b+(d+1)/2) nonz
      omega
  have primeBit (b j : ℕ) (hw : j < width) (lo : 2 ≤ 2*(b+j)+1)
      (hi : 2*(b+j)+1 < 100020001) (bit : (bits b).testBit j = true) : (2*(b+j)+1).Prime := by
    simp only [bits,Nat.one_shiftLeft,Nat.testBit_or,Bool.or_eq_true,Nat.testBit_shiftRight] at bit
    rcases bit with raw | restored
    · apply Nat.prime_def_le_sqrt.mpr
      refine ⟨lo,?_⟩
      intro d hd top dv
      let p := d.minFac
      have pd : p ∣ d := Nat.minFac_dvd d
      have pp : p.Prime := Nat.minFac_prime (by omega)
      have pmax : p ≤ d := Nat.le_of_dvd (by omega) pd
      have oddQ : Odd (2*(b+j)+1) := ⟨b+j,by omega⟩
      obtain ⟨t,ht⟩ := oddQ.of_dvd_nat (pd.trans dv)
      have tmax : t < 5000 := by
        have root : (2*(b+j)+1).sqrt < 10001 := Nat.sqrt_lt.mpr hi
        omega
      have mem : p ∈ ds := by
        apply List.mem_map.mpr
        refine ⟨t,List.mem_filter.mpr ⟨List.mem_range.mpr tmax,(seed_cert t tmax).2 ?_⟩,?_⟩
        · simpa only [ht] using pp
        · omega
      have c : p*p ≤ 2*(b+width)+1 := (Nat.le_sqrt.mp (pmax.trans top)).trans (by omega)
      have dh := mHit b p j pp.two_le (by omega) hw (pd.trans dv) c
      have marked : (marks b).testBit j = true := (foldBits ds (mark b) j).2 ⟨p,mem,dh⟩
      simp [Nat.testBit_xor,hw,marked] at raw
    · have iok : b+j < 5000 := by
        by_contra! big
        have bad := zeroPast seed_size big
        simp [bad] at restored
      exact (seed_cert (b+j) iok).1 (by simpa [Nat.add_comm] using restored)
  obtain ⟨k,hk⟩ := he
  let b := (k-1)/131072
  let j := k-base b
  have bSmall : b < 382 := by dsimp [b]; omega
  have right : base b+j = k := by dsimp [b,j,base]; omega
  have jhi : j < high b := by dsimp [b,j,base,high]; omega
  have jj : j < 131072 := by dsimp [b,j,base]; omega
  have full := checks test (by rfl) b bSmall
  have forceEq (v) (f : ℕ → Bool) : force v f = f v := by cases v <;> rfl
  simp only [test,forceEq,Nat.one_shiftLeft] at full
  have point := congrArg (fun x : ℕ => x.testBit j) (of_decide_eq_true full)
  have on : (2^(high b)-1).testBit j = true := by simp [jhi]
  simp only [Nat.testBit_and,on,Bool.and_true] at point
  obtain ⟨i,mem,bit⟩ := (foldBits taps (fun i => bits (base b) >>> i) j).1 point
  obtain ⟨im,ic⟩ := List.mem_filter.mp mem
  have it := List.mem_range.mp im
  have ip := (seed_cert i (by omega)).1 ic
  refine ⟨2*i+1,ip,⟨i,by omega⟩,by omega,?_⟩
  rw [Nat.testBit_shiftRight] at bit
  have eq : n+(2*i+1) = 2*(base b+(j+i))+1 := by omega
  rw [eq]
  apply primeBit (base b) (j+i) (by dsimp [width]; omega) (by omega) (by omega)
  simpa [Nat.add_comm] using bit


set_option maxRecDepth 65536 in
set_option maxHeartbeats 30000000 in
theorem mailletFinite (n : ℕ) (hn : 2 ≤ n) (hmax : n ≤ 100000000) (he : Even n) :
    ∃ p : ℕ, p.Prime ∧ Odd p ∧ p ≤ 1117 ∧ (n+p).Prime :=
  semanticWidth 131630 rfl allCells n hn hmax he

end MailletFinite

namespace OMA.R_oeis_a087243_R3

private theorem odd_multiple (n : ℕ) (hn : 0 < n) (he : Even n) :
    ∃ k p : ℕ, p.Prime ∧ (p+(2*k+1)*n).Prime := by
  obtain ⟨q,hq,unbounded⟩ := MailletProgressions.arbitrarily_large_differences
    (2*n) n (by omega) he
  obtain ⟨u,_,_,hu,hprime⟩ := unbounded n
  change u%(2*n)=n%(2*n) at hu
  rw [Nat.mod_eq_of_lt (by omega : n < 2*n)] at hu
  have decomp := Nat.div_add_mod u (2*n)
  rw [hu] at decomp
  have eq : u=(2*(u/(2*n))+1)*n := by
    calc u=(2*n)*(u/(2*n))+n := decomp.symm
         _=_ := by ring
  exact ⟨u/(2*n),q,hq,eq ▸ hprime⟩

/-- The next finite range, with the observed sharp upper bound for the smaller prime. -/
def H1 : Prop := ∀ n : ℕ, 100000000 < n → n ≤ 1000000000 → Even n →
  ∃ q : ℕ, q ≤ 1481 ∧ q.Prime ∧ (q+n).Prime

/-- At a remaining large even shift whose small translates are composite,
descend from a represented odd multiple to a smaller represented odd multiple. -/
def H2 : Prop := ∀ n : ℕ, 1000000000 < n → Even n →
  (∀ q : ℕ, q.Prime → q ≤ 1117 → ¬ (q+n).Prime) →
  ∀ k : ℕ, 0 < k → (∃ p : ℕ, p.Prime ∧ (p+(2*k+1)*n).Prime) →
    ∃ j : ℕ, j < k ∧ ∃ p : ℕ, p.Prime ∧ (p+(2*j+1)*n).Prime

theorem from_finite
    (small : ∀ n : ℕ, 2≤n → n≤100000000 → Even n →
       ∃ q : ℕ, q.Prime ∧ Odd q ∧ q≤1117 ∧ (n+q).Prime) :
    H1 → H2 → type_of% @OMA.S_oeis_a087243.main := by
  intro finite tail n hn even
  suffices pairs : ∃ q : ℕ, q.Prime ∧ (q+n).Prime by
    obtain ⟨q,hq,hp⟩ := pairs
    exact ⟨q+n,hp,by have := hq.two_le; omega,by simpa using hq⟩
  by_cases hs : n≤100000000
  · have h₂ : 2 ≤ n := by rcases even with ⟨k,h⟩; omega
    obtain ⟨q,hq,_,_,hp⟩ := small n h₂ hs even
    exact ⟨q,hq,by simpa [Nat.add_comm] using hp⟩
  by_cases hm : n≤1000000000
  · obtain ⟨q,_,hq,hp⟩ := finite n (by omega) hm even
    exact ⟨q,hq,hp⟩
  by_cases quick : ∃ q : ℕ, q.Prime ∧ q≤1117 ∧ (q+n).Prime
  · obtain ⟨q,hq,_,hp⟩ := quick
    exact ⟨q,hq,hp⟩
  have none (q : ℕ) (hq : q.Prime) (hb : q≤1117) : ¬ (q+n).Prime :=
    fun hp => quick ⟨q,hq,hb,hp⟩
  obtain ⟨k,p,hp,hsum⟩ := odd_multiple n hn even
  have walk (k : ℕ) (hit : ∃ p : ℕ, p.Prime ∧ (p+(2*k+1)*n).Prime) :
      ∃ q : ℕ, q.Prime ∧ (q+n).Prime := by
    induction k using Nat.strong_induction_on with
    | h k ih =>
      by_cases hz : k=0
      · subst k; simpa using hit
      obtain ⟨j,hj,smallj⟩ := tail n (by omega) even none k (by omega) hit
      exact ih j hj smallj
  exact walk k ⟨p,hp,hsum⟩

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a087243.main := by
  exact from_finite MailletFinite.mailletFinite

end OMA.R_oeis_a087243_R3
