import Init

/-! Kernel checks for the finite calculation in Section 4 of the proof. -/

namespace IteratedFibonacci

/-- The Fibonacci recurrence, reducing each new term modulo 24. -/
def pair : Nat → Nat × Nat
  | 0 => (0, 1)
  | n+1 => let (a,b) := pair n; (b, (a+b)%24)

def u (r : Nat) := (pair r).1

/-- At every step record whether the two residues have the same parity,
and flip the sign precisely when their mod-4 classes differ by two. -/
def follow : Nat → Nat → Nat → Bool → Bool → Nat × Nat × Bool × Bool
  | 0, a, b, pos, ok => (a,b,pos,ok)
  | n+1, a, b, pos, ok =>
    follow n (u a) (u b) (if a%4 == b%4 then pos else !pos)
      (ok && (a%2 == b%2))

theorem onePeriod : pair 24 = (0,1) := by decide

theorem signedTable :
    (List.range 12).map (fun r => follow 4 r (r+12) true true) =
    [(0,0,true,true),(1,13,true,true),(1,13,true,true),(1,17,false,true),
     (1,1,true,true),(5,17,true,true),(1,1,false,true),(17,5,true,true),
     (1,1,true,true),(17,1,false,true),(13,1,true,true),(13,1,true,true)] := by
  decide

theorem onAttractor : [0,1,5,13,17].map u = [0,1,5,17,13] := by decide

#print axioms onePeriod
#print axioms signedTable
#print axioms onAttractor

end IteratedFibonacci
