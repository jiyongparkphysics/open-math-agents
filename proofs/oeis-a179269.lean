import OMAStatements.S_oeis_a179269
import Mathlib.Tactic.Ring

namespace OMA.A179269

open OMA.S_oeis_a179269

def build (p g : ℕ) : List ℕ → List ℕ
  | [] => []
  | e :: es => (p + (g + e + 1)) :: build (p + (g + e + 1)) (g + e + 1) es

def excess (p g : ℕ) : List ℕ → List ℕ
  | [] => []
  | x :: xs => (x - (p + g + 1)) :: excess x (x - p) xs

theorem build_valid (es : List ℕ) (p g : ℕ) : valid p g (build p g es) := by
  induction es generalizing p g with
  | nil => trivial
  | cons e es ih =>
    simp only [build, valid, Nat.add_sub_cancel_left]
    exact ⟨by omega, ih _ _⟩

theorem excess_build (es : List ℕ) (p g : ℕ) : excess p g (build p g es) = es := by
  induction es generalizing p g with
  | nil => rfl
  | cons e es ih =>
    simp only [build, excess, Nat.add_sub_cancel_left, ih, List.cons.injEq, and_true]
    omega

theorem build_excess (ps : List ℕ) (p g : ℕ) (h : valid p g ps) :
    build p g (excess p g ps) = ps := by
  induction ps generalizing p g with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨hx, hxs⟩ := h
    have hg : g + (x - (p + g + 1)) + 1 = x - p := by omega
    have hp : p + (x-p) = x := by omega
    simp only [excess, build, hg, hp, ih _ _ hxs]

theorem sum_build (es : List ℕ) (p g : ℕ) :
    (build p g es).sum = es.length * p + triangular es.length * g +
      tetra es.length + degree es := by
  induction es generalizing p g with
  | nil => simp [build, triangular, tetra, degree]
  | cons e es ih =>
    simp only [build, List.sum_cons, List.length_cons, degree, tetra, triangular, ih]
    ring

end OMA.A179269

open OMA.S_oeis_a179269 OMA.A179269

theorem OMA.solution : type_of% @OMA.S_oeis_a179269.main := by
  intro n
  symm
  apply Set.ncard_congr'
  exact
    { toFun := fun e => ⟨build 0 0 e.val, build_valid _ 0 0, by
        have h : tetra e.val.length + degree e.val = n := e.property
        simpa only [Nat.mul_zero, Nat.zero_add] using
          (sum_build e.val 0 0).trans (by simpa only [Nat.mul_zero, Nat.zero_add] using h)⟩
      invFun := fun s => ⟨excess 0 0 s.val, by
        have h := sum_build (excess 0 0 s.val) 0 0
        rw [build_excess s.val 0 0 s.property.1] at h
        simpa using h.symm.trans s.property.2⟩
      left_inv := fun e => Subtype.ext (excess_build e.val 0 0)
      right_inv := fun s => Subtype.ext (build_excess s.val 0 0 s.property.1) }
