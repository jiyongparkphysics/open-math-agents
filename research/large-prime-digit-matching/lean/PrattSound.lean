import Mathlib.NumberTheory.LucasPrimality
import Mathlib.Data.List.Prime
import Mathlib.Tactic

namespace MatchingPratt

/- The radix-64 modular powering proof follows ConsecutivePrimes141.cast_residue in
`proofs/Erdos141.erdos_141.variants.first_cases.lean`, which credits Deldor14's
HyperperfectNumber certificate. The witness format here stores factor multiplicities. -/
def residue (p : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 1
  | h+1, a, n => if n = 0 then 1 else
      (a ^ (n % 64) * (residue p h a (n/64)) ^ 64) % p

theorem cast_residue (p h a n : ℕ) (hn : n < 64^h) :
    (residue p h a n : ZMod p) = (a : ZMod p)^n := by
  induction h generalizing a n with
  | zero =>
    have : n = 0 := by simpa using hn
    simp [this, residue]
  | succ h ih =>
    by_cases hzero : n = 0
    · simp [hzero, residue]
    rw [pow_succ] at hn
    simp only [residue, if_neg hzero, ZMod.natCast_mod, Nat.cast_mul, Nat.cast_pow,
      ih a (n/64) (by omega), ← pow_mul, ← pow_add]
    congr 1
    omega

abbrev Factors := List (ℕ × ℕ)

def check (p a : ℕ) (f : Factors) : Bool :=
  (f.map (fun t => t.1 ^ t.2)).prod == p-1 && p < 64^11 && residue p 11 a (p-1) == 1 &&
    f.all fun t => residue p 11 a ((p-1)/t.1) % p != 1 % p

theorem certify {p a : ℕ} {f : Factors} (hFactors : ∀ t ∈ f, Nat.Prime t.1)
    (h : check p a f = true) : p.Prime := by
  simp only [check, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  obtain ⟨⟨⟨hp, hsize⟩, hfull⟩, hparts⟩ := h
  apply lucas_primality p (a : ZMod p)
  · rw [← cast_residue p 11 a (p-1) (by omega), hfull, Nat.cast_one]
  · intro q hq hd he
    rw [← hp] at hd
    obtain ⟨v,hv,hdiv⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hv
    have heq := (Nat.prime_dvd_prime_iff_eq hq (hFactors t ht)).mp (hq.prime.dvd_of_dvd_pow hdiv)
    subst q
    have hn := Nat.div_le_self (p-1) t.1
    rw [← cast_residue p 11 a _ (by omega), ← Nat.cast_one (R := ZMod p)] at he
    have hd := List.all_eq_true.mp hparts t ht
    simp [(ZMod.natCast_eq_natCast_iff' ..).mp he] at hd

/-- Each row holds the candidate, a Lucas generator, and the indices and multiplicities
of its already certified prime factors. -/
abbrev Row := ℕ × ℕ × Factors

def value (row : ℕ → Row) (i : ℕ) : ℕ := (row i).1

def rowCheck (row : ℕ → Row) (i : ℕ) : Bool :=
  let (p,a,refs) := row i
  p == 2 || (refs.all (fun t => t.1 < i) &&
    check p a (refs.map fun t => (value row t.1, t.2)))

theorem prime_of_rows {row : ℕ → Row} {size : ℕ} (h : ∀ i < size, rowCheck row i = true)
    (i : ℕ) (hi : i < size) : (value row i).Prime := by
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    have hh := h i hi
    simp only [rowCheck, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hh
    rcases hh with ht | ⟨hlt,hc⟩
    · change Nat.Prime (row i).1
      rw [ht]
      decide
    · refine certify (p := (row i).1) (a := (row i).2.1)
        (f := (row i).2.2.map (fun t => (value row t.1,t.2))) ?_ hc
      intro t ht
      obtain ⟨u,hu,rfl⟩ := List.mem_map.mp ht
      have he := of_decide_eq_true (List.all_eq_true.mp hlt u hu)
      exact ih u.1 he (lt_trans he hi)

end MatchingPratt
