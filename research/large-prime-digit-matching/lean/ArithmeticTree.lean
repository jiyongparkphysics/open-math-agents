import Mathlib

namespace MatchingArithmetic

/-- Every exponent vector with total at most the spare budget contributes one difference. -/
def branch (pivot : ℕ) : List ℕ → ℕ → ℕ → ℕ → ℕ
  | [], _, used, product => if 2 ≤ used then Nat.dist (pivot^used) product else 1
  | d :: ds, spare, used, product =>
      ((List.range (spare+1)).map (fun c =>
        branch pivot ds (spare-c) (used+c) (product*d^c))).prod

def column (digits : List ℕ) (k pivot : ℕ) : ℕ :=
  branch pivot (digits.erase pivot) k 0 1

def common (digits : List ℕ) (pivots : List ℕ) : ℕ :=
  pivots.foldr (fun d g => (column digits digits.length d).gcd g) 0

end MatchingArithmetic
