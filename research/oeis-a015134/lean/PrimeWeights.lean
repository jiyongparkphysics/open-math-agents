import Mathlib.Data.Nat.ModEq
import Mathlib.Algebra.BigOperators.Group.List.Defs
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Ring

namespace A015134

def gcdWeight (ts : List ℕ) (L : ℕ) : ℕ := (ts.map fun t => t.gcd L).sum

def bucket (a b c tail : ℕ) : ℕ → ℕ
  | 0 => a
  | 1 => b
  | 2 => c
  | _+3 => tail

theorem weightMod {ts : List ℕ} {u v : ℕ} (h : u ≡ v [MOD 120])
    (cover : ∀ t ∈ ts, t ∣ 120) : gcdWeight ts u = gcdWeight ts v := by
  unfold gcdWeight
  apply congrArg List.sum
  apply List.map_congr_left
  intro t ht
  calc
    t.gcd u = (u%t).gcd t := Nat.gcd_rec t u
    _ = (v%t).gcd t := congrArg (fun n => Nat.gcd n t) (h.of_dvd (cover t ht))
    _ = t.gcd v := (Nat.gcd_rec t v).symm

theorem weightTable (p d : ℕ) (ts : List ℕ) (a b c tail : ℕ)
    (cover : ∀ t ∈ ts, t ∣ 120)
    (cyclic : p^7 ≡ p^3 [MOD 120])
    (small : ∀ i : Fin 7, gcdWeight ts (d*p^i.val) = bucket a b c tail i.val) :
    ∀ k, gcdWeight ts (d*p^k) = bucket a b c tail k := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    by_cases hl : k < 7
    · exact small ⟨k,hl⟩
    · obtain ⟨j,rfl⟩ : ∃ j, k=j+7 := ⟨k-7,by omega⟩
      have h := ((cyclic.mul_left (p^j)).mul_left d)
      simp only [← pow_add] at h
      rw [weightMod h cover, ih (j+3) (by omega)]
      rfl

macro "certify_weight" : tactic =>
  `(tactic| apply weightTable <;> first | decide +kernel | simp)

end A015134
