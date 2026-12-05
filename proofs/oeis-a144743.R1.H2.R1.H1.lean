import OMAReductions.R_oeis_a144743_R1_H2_R1
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Data.List.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.SplitIfs

/-! The Vieta tree, its monotonicity and checker below are due to @JaviSoto,
in open-math-agents PR 28276, commit 178b45886659d9b283d714169cc8d772faaacb60.
We apply that fixed-integer checker to index 10 and compose disjoint subtrees. -/
namespace A144743Vieta

/-- The two upward moves on a sorted triple. -/
def step (b : Bool) (t : ℤ × ℤ × ℤ) : ℤ × ℤ × ℤ :=
  if b then (t.1, t.2.2, 2 * t.1 * t.2.2 - t.2.1) else (t.2.1, t.2.2, 2 * t.2.1 * t.2.2 - t.1)

/-- The triple reached from the root `j` by the word `w` (last move first). -/
def T : List Bool → ℤ → ℤ × ℤ × ℤ
  | [], j => (j, j + 1, 2 * j * j + 2 * j - 1)
  | b :: w, j => step b (T w j)

theorem ord (w : List Bool) (j : ℤ) (hj : 1 ≤ j) :
    1 ≤ (T w j).1 ∧ (T w j).1 ≤ (T w j).2.1 ∧ (T w j).2.1 ≤ (T w j).2.2 := by
  induction w with
  | nil => simp only [T]; refine ⟨hj, by linarith, by nlinarith⟩
  | cons b w ih =>
    obtain ⟨h1, h2, h3⟩ := ih
    cases b
    · simp only [T, step, Bool.false_eq_true, if_false]
      refine ⟨by linarith, h3, ?_⟩
      nlinarith [mul_nonneg (by linarith : (0 : ℤ) ≤ (T w j).2.1 - 1)
        (by linarith : (0 : ℤ) ≤ (T w j).2.2)]
    · simp only [T, step, if_true]
      refine ⟨h1, by linarith, ?_⟩
      nlinarith [mul_nonneg (by linarith : (0 : ℤ) ≤ (T w j).1 - 1)
        (by linarith : (0 : ℤ) ≤ (T w j).2.2)]

theorem mono (w : List Bool) (j j' : ℤ) (hj : 1 ≤ j) (hjj : j ≤ j') :
    j' - j ≤ (T w j').1 - (T w j).1 ∧
    (T w j').1 - (T w j).1 ≤ (T w j').2.1 - (T w j).2.1 ∧
    (T w j').2.1 - (T w j).2.1 ≤ (T w j').2.2 - (T w j).2.2 := by
  induction w with
  | nil =>
    simp only [T]
    refine ⟨by linarith, by linarith, ?_⟩
    nlinarith [mul_nonneg (by linarith : (0 : ℤ) ≤ j' - j) (by linarith : (0 : ℤ) ≤ j' + j)]
  | cons b w ih =>
    obtain ⟨h1, h2, h3⟩ := ih
    obtain ⟨a1, a2, a3⟩ := ord w j hj
    obtain ⟨b1, b2, b3⟩ := ord w j' (by linarith)
    cases b
    · simp only [T, step, Bool.false_eq_true, if_false]
      refine ⟨by linarith, h3, ?_⟩
      nlinarith [mul_nonneg (by linarith : (0 : ℤ) ≤ (T w j').2.1 - 1)
          (by linarith : (0 : ℤ) ≤ (T w j').2.2 - (T w j).2.2),
        mul_nonneg (by linarith : (0 : ℤ) ≤ (T w j).2.2)
          (by linarith : (0 : ℤ) ≤ (T w j').2.1 - (T w j).2.1)]
    · simp only [T, step, if_true]
      refine ⟨h1, by linarith, ?_⟩
      nlinarith [mul_nonneg (by linarith : (0 : ℤ) ≤ (T w j').1 - 1)
          (by linarith : (0 : ℤ) ≤ (T w j').2.2 - (T w j).2.2),
        mul_nonneg (by linarith : (0 : ℤ) ≤ (T w j).2.2)
          (by linarith : (0 : ℤ) ≤ (T w j').1 - (T w j).1)]

theorem z_mono (w : List Bool) (j j' : ℤ) (hj : 1 ≤ j) (hjj : j ≤ j') :
    (T w j).2.2 ≤ (T w j').2.2 := by
  obtain ⟨h1, h2, h3⟩ := mono w j j' hj hjj
  linarith

theorem ext (u w : List Bool) (j : ℤ) (hj : 1 ≤ j) : (T w j).2.2 ≤ (T (u ++ w) j).2.2 := by
  induction u with
  | nil => simp
  | cons b u ih =>
    obtain ⟨h1, h2, h3⟩ := ord (u ++ w) j hj
    refine le_trans ih ?_
    cases b
    · simp only [List.cons_append, T, step, Bool.false_eq_true, if_false]
      nlinarith [mul_nonneg (by linarith : (0 : ℤ) ≤ (T (u ++ w) j).2.1 - 1)
        (by linarith : (0 : ℤ) ≤ (T (u ++ w) j).2.2)]
    · simp only [List.cons_append, T, step, if_true]
      nlinarith [mul_nonneg (by linarith : (0 : ℤ) ≤ (T (u ++ w) j).1 - 1)
        (by linarith : (0 : ℤ) ≤ (T (u ++ w) j).2.2)]

/-- The certificate checker: walk the tree of words, pruning when `z_w(2) > A` and otherwise
reading a bracket `j` from the hint list. -/
def chk (A : ℤ) : ℕ → List Bool → List ℤ → Option (List ℤ)
  | 0, _, _ => none
  | fuel + 1, w, hs =>
    if A < (T w 2).2.2 then some hs
    else match hs with
      | [] => none
      | j :: hs' =>
        if 2 ≤ j ∧ (T w j).2.2 < A ∧ A < (T w (j + 1)).2.2 then
          (chk A fuel (false :: w) hs').bind (chk A fuel (true :: w))
        else none

theorem chk_sound (A : ℤ) : ∀ (fuel : ℕ) (w : List Bool) (hs hs' : List ℤ),
    chk A fuel w hs = some hs' → ∀ (u : List Bool) (j : ℤ), 2 ≤ j → (T (u ++ w) j).2.2 ≠ A := by
  intro fuel
  induction fuel with
  | zero => intro w hs hs' h; simp [chk] at h
  | succ fuel ih =>
    intro w hs hs' h u j hj
    unfold chk at h
    split_ifs at h with hprune
    · have h1 := ext u w j (by linarith)
      have h2 := z_mono w 2 j (by norm_num) hj
      intro heq
      linarith
    · cases hs with
      | nil => simp at h
      | cons j0 hs0 =>
        simp only at h
        split_ifs at h with hbr
        obtain ⟨hj0, hlo, hhi⟩ := hbr
        obtain ⟨hs1, hf, ht⟩ := Option.bind_eq_some_iff.mp h
        rcases List.eq_nil_or_concat u with rfl | ⟨u', b, rfl⟩
        · simp only [List.nil_append]
          intro heq
          rcases le_or_gt j j0 with hle | hgt
          · have := z_mono w j j0 (by linarith) hle
            linarith
          · have := z_mono w (j0 + 1) j (by linarith) (by linarith)
            linarith
        · have e : u'.concat b ++ w = u' ++ (b :: w) := by simp
          rw [e]
          cases b
          · exact ih _ _ _ hf u' j hj
          · exact ih _ _ _ ht u' j hj


theorem T_eq_foldr (w : List Bool) (j : ℤ) :
    T w j = w.foldr (fun b t => if b then (t.1, t.2.2, 2 * t.1 * t.2.2 - t.2.1)
        else (t.2.1, t.2.2, 2 * t.2.1 * t.2.2 - t.1))
      ((j, j + 1, 2 * j * j + 2 * j - 1) : ℤ × ℤ × ℤ) := by
  induction w with
  | nil => rfl
  | cons b w ih => simp only [T, step, List.foldr_cons, ih]


/-- Encode a root-to-node path without spelling out a long list at every branch. -/
def path : ℕ → ℕ → List Bool
  | 0, _ => []
  | d+1, i => decide (i%2=1) :: path d (i/2)

def Closed (A : ℤ) (w : List Bool) : Prop :=
  ∀ (u : List Bool) (j : ℤ), 2 ≤ j → (T (u ++ w) j).2.2 ≠ A

/-- Join independent subtree certificates and the bracket at their common parent. -/
theorem combine (A : ℤ) (w : List Bool) (j0 : ℤ)
    (br : 2 ≤ j0 ∧ (T w j0).2.2 < A ∧ A < (T w (j0+1)).2.2)
    (left : Closed A (false::w)) (right : Closed A (true::w)) : Closed A w := by
  intro u j hj
  rcases List.eq_nil_or_concat u with rfl | ⟨pre, b, rfl⟩
  · simp only [List.nil_append]
    obtain ⟨hj0, hl, hh⟩ := br
    rcases le_or_gt j j0 with h | h
    · have := z_mono w j j0 (by omega) h
      omega
    · have := z_mono w (j0+1) j (by omega) (by omega)
      omega
  · have e : pre.concat b ++ w = pre ++ (b :: w) := by simp
    rw [e]
    cases b
    · exact left pre j hj
    · exact right pre j hj

end A144743Vieta

namespace A144743Vieta

/-- At a fixed parameter only the integer triple is needed to test every descendant. -/
def exactTree (A : ℤ) : ℕ → ℤ × ℤ × ℤ → Bool
  | 0, _ => false
  | fuel+1,t =>
    if A < t.2.2 then true
    else if A = t.2.2 then false
    else exactTree A fuel (step false t) && exactTree A fuel (step true t)

private theorem past {A : ℤ} {w : List Bool} {a j : ℤ} (ha : 1 ≤ a) (haj : a ≤ j)
    (cut : A < (T w a).2.2) (u : List Bool) : (T (u++w) j).2.2 ≠ A := by
  have h₁ := z_mono w a j ha haj
  have h₂ := ext u w j (by omega)
  omega

theorem exactTree_sound (A : ℤ) (fuel : ℕ) (w : List Bool) (j : ℤ)
    (hj : 2 ≤ j) (ok : exactTree A fuel (T w j) = true) (u : List Bool) :
    (T (u++w) j).2.2 ≠ A := by
  induction fuel generalizing w u with
  | zero => simp [exactTree] at ok
  | succ f ih =>
    rw [exactTree] at ok
    split at ok
    · rename_i more
      exact past (by omega : 1 ≤ j) (le_refl j) more u
    · split at ok
      · contradiction
      · rename_i diff
        have both := Bool.and_eq_true_iff.mp ok
        rcases List.eq_nil_or_concat u with rfl | ⟨v,b,rfl⟩
        · simpa using Ne.symm diff
        · have e : v.concat b ++ w = v ++ (b::w) := by simp
          rw [e]
          cases b
          · exact ih (false::w) both.1 v
          · exact ih (true::w) both.2 v

/-- Starting at a, check all remaining parameters below a+count. An upper
bracket ends the ascending enumeration early by monotonicity. -/
def scanParams (A : ℤ) (fuel : ℕ) (w : List Bool) : ℕ → ℤ → Bool
  | 0, _ => true
  | n+1, j =>
    let t := T w j
    if A < t.2.2 then true
    else exactTree A fuel t && scanParams A fuel w n (j+1)

private theorem scanParams_sound (A : ℤ) (fuel : ℕ) (w : List Bool) (n : ℕ) (a j : ℤ)
    (ha : 2 ≤ a) (lower : a ≤ j) (upper : j < a+n)
    (ok : scanParams A fuel w n a = true) (u : List Bool) :
    (T (u++w) j).2.2 ≠ A := by
  induction n generalizing a with
  | zero => omega
  | succ n ih =>
    rw [scanParams] at ok
    split at ok
    · exact past (by omega) lower (by assumption) u
    · have both := Bool.and_eq_true_iff.mp ok
      by_cases eq : j = a
      · subst j
        exact exactTree_sound A fuel w a ha both.1 u
      · exact ih (a+1) (by omega) (by omega) (by omega) both.2

/-- Retain a bracket hint only while this node is reachable at parameter
K+2. Once it is not, the remaining parameters can be checked as fixed triples. -/
def hybridCheck (A : ℤ) (K : ℕ) : ℕ → List Bool → List ℤ → Option (List ℤ)
  | 0, _, _ => none
  | f+1,w,hs =>
    if A < (T w 2).2.2 then some hs
    else if A < (T w (2+K)).2.2 then
      if scanParams A (f+1) w K 2 then some hs else none
    else match hs with
      | [] => none
      | j::js =>
        if 2 ≤ j ∧ (T w j).2.2 < A ∧ A < (T w (j+1)).2.2 then
          (hybridCheck A K f (false::w) js).bind (hybridCheck A K f (true::w))
        else none

theorem hybrid_sound (A : ℤ) (K f : ℕ) (w : List Bool) (hs rest : List ℤ)
    (ok : hybridCheck A K f w hs = some rest) : Closed A w := by
  induction f generalizing w hs rest with
  | zero => simp [hybridCheck] at ok
  | succ f ih =>
    rw [hybridCheck.eq_def] at ok
    dsimp only at ok
    split at ok
    · rename_i cut
      intro u j hj
      exact past (by decide : (1:ℤ)≤2) hj cut u
    · split at ok
      · rename_i cut
        split at ok
        · rename_i checked
          intro u j hj
          by_cases high : (2:ℤ)+K ≤ j
          · exact past (by omega) high cut u
          · exact scanParams_sound A (f+1) w K 2 j (by decide) hj (by omega) checked u
        · contradiction
      · cases hs with
        | nil => contradiction
        | cons j js =>
          dsimp only at ok
          split at ok
          · rename_i bracket
            obtain ⟨remaining,left,right⟩ := Option.bind_eq_some_iff.mp ok
            exact combine A w j bracket (ih _ _ _ left) (ih _ _ _ right)
          · contradiction

end A144743Vieta

namespace A144743Vieta

abbrev A10 : ℤ := 1289945435110188556306864515543318032062222475996363053491720822112770145357470972152185855827528594264826564973381222318980053348335105689644095491528500045465378014333336747376691744257190361340953655807490193168214425632808346296149643361493685536097197309849557774012872798873156971133290889942499577951562004116853681619

end A144743Vieta

namespace A144743Vieta

def hints_t251 : List ℤ := [292988868,16020,472,82,537,95,33,104043796,9279,330,63,370,72,40874088,5676,239,49,265,56,17515633,3638,178,40,196,44,8093132,2428,136,149,36,3993415,1679,107,116,2087443,1196,85,92,1148105,876,69,74,660607,657,57,61,395696,503,48,51,245697,393,41,43,157568,312,35,37,104037,252,70527,206,48968,170,34747,142,25152,120,18541,103,13897,89,10578,77,8167,67,6388,59,5058,52,4050,47,3277,42,2677,37,2207,34,1835,1538,1299,1104,945,814,705,614,537,472,417,370,330,295,265,239,216,196,178,163,149,136,125,116,107,99,92,85,80,74,69,65,61,57,54,51,48,45,43,41,38,37,35,33]

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t251 : PLift (Closed A10 (path 18 196607)) :=
  ⟨hybrid_sound A10 31 225 (path 18 196607) hints_t251 [] (by decide +kernel)⟩

end A144743Vieta

namespace A144743Vieta

def hints_t0 : List ℤ := [1403270826604268,1739753386,395696,2207,88,216,57,9279,149,1104,36,280,107,52,3993414,5058,170,35,330,74,127593,537,43,63,13897,136,2958,54,945,393,196,111,69,46,33,76838158306,1538869,6388,162,503,116,44,18540,239,38,1678,48,370,131,61,34,292988868,41142,705,40,103,33,1299,51,206,65,8093132,4520,178,37,265,59,660607,1021,69,92,104037,349,35,43,25152,155,8167,82,3277,49,1538,814,472,295,196,136,99,74,57,45,36]

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t0 : PLift (Closed A10 (path 5 0)) :=
  ⟨hybrid_sound A10 31 57 (path 5 0) hints_t0 [] (by decide +kernel)⟩

def hints_t12 : List ℤ := [4736243887165,40874088,41142,537,36,77,1835,57,312,99,44,245697,1021,61,107,13897,155,2207,49,614,239,116,65,40,1739753386,157568,1538,67,178,51,3638,92,472,131,54,17515632,8167,252,48,417,85,866272,1299,79,111,104037,370,36,45,21548,149,6388,74,2428,43,1104,574,330,206,136,95,69,52,41]

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t12 : PLift (Closed A10 (path 6 12)) :=
  ⟨hybrid_sound A10 31 52 (path 6 12) hints_t12 [] (by decide +kernel)⟩

def hints_t24 : List ℤ := [127593,1835,69,227,65,2207,74,280,79,34]

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t24 : PLift (Closed A10 (path 16 16382)) :=
  ⟨hybrid_sound A10 31 16 (path 16 16382) hints_t24 [] (by decide +kernel)⟩

def hints_t36 : List ℤ := [40874088,70527,657,43,85,3277,77,537,162,69,36,127593,813,51,95,6388,107,1020,33,295,120,61,35]

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t36 : PLift (Closed A10 (path 9 190)) :=
  ⟨hybrid_sound A10 31 24 (path 9 190) hints_t36 [] (by decide +kernel)⟩

def hints_t48 : List ℤ := [63653492364945,172233412,104037,945,52,115,34,3638,85,537,155,65,33,660606,1835,88,162,42,29492,239,35,4049,69,1020,370,170,91,55,36,14583453122,508852,3276,106,312,79,8166,148,876,33,216,82,40,104043795,21547,472,76,813,38,142,48,3993414,2958,136,196,46,395696,756,57,74,70526,279,36,18540,130,6388,71,2677,44,1298,704,417,265,178,125,91,69,53,42,34]

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t48 : PLift (Closed A10 (path 8 124)) :=
  ⟨hybrid_sound A10 31 53 (path 8 124) hints_t48 [] (by decide +kernel)⟩

def hints_t60 : List ℤ := [292988868,310479,1538,74,155,42,10578,148,1412,40,370,142,69,39,395696,1678,79,162,44,13897,170,1835,46,472,178,85,47]

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t60 : PLift (Closed A10 (path 18 131070)) :=
  ⟨hybrid_sound A10 31 23 (path 18 131070) hints_t60 [] (by decide +kernel)⟩

def hints_t72 : List ℤ := [104037,1678,65,216,62,1835,67,238,69]

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t72 : PLift (Closed A10 (path 30 536870910)) :=
  ⟨hybrid_sound A10 31 14 (path 30 536870910) hints_t72 [] (by decide +kernel)⟩

def hints_t84 : List ℤ := [3276,170,38,178,40]

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t84 : PLift (Closed A10 (path 42 2199023255550)) :=
  ⟨hybrid_sound A10 31 10 (path 42 2199023255550) hints_t84 [] (by decide +kernel)⟩

def hints_t96 : List ℤ := [472,46,47]

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t96 : PLift (Closed A10 (path 54 9007199254740990)) :=
  ⟨hybrid_sound A10 31 7 (path 54 9007199254740990) hints_t96 [] (by decide +kernel)⟩

def hints_t108 : List ℤ := [136]

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t108 : PLift (Closed A10 (path 66 36893488147419103230)) :=
  ⟨hybrid_sound A10 31 6 (path 66 36893488147419103230) hints_t108 [] (by decide +kernel)⟩

def hints_t120 : List ℤ := [57]

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t120 : PLift (Closed A10 (path 78 151115727451828646838270)) :=
  ⟨hybrid_sound A10 31 5 (path 78 151115727451828646838270) hints_t120 [] (by decide +kernel)⟩

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t132 : PLift (Closed A10 (path 90 618970019642690137449562110)) :=
  ⟨hybrid_sound A10 31 4 (path 90 618970019642690137449562110) [] [] (by decide +kernel)⟩

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t144 : PLift (Closed A10 (path 102 2535301200456458802993406410750)) :=
  ⟨hybrid_sound A10 31 4 (path 102 2535301200456458802993406410750) [] [] (by decide +kernel)⟩

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t156 : PLift (Closed A10 (path 114 10384593717069655257060992658440190)) :=
  ⟨hybrid_sound A10 31 3 (path 114 10384593717069655257060992658440190) [] [] (by decide +kernel)⟩

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t168 : PLift (Closed A10 (path 126 42535295865117307932921825928971026430)) :=
  ⟨hybrid_sound A10 31 3 (path 126 42535295865117307932921825928971026430) [] [] (by decide +kernel)⟩

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t180 : PLift (Closed A10 (path 138 174224571863520493293247799005065324265470)) :=
  ⟨hybrid_sound A10 31 3 (path 138 174224571863520493293247799005065324265470) [] [] (by decide +kernel)⟩

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t192 : PLift (Closed A10 (path 150 713623846352979940529142984724747568191373310)) :=
  ⟨hybrid_sound A10 31 2 (path 150 713623846352979940529142984724747568191373310) [] [] (by decide +kernel)⟩

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t204 : PLift (Closed A10 (path 162 2923003274661805836407369665432566039311865085950)) :=
  ⟨hybrid_sound A10 31 2 (path 162 2923003274661805836407369665432566039311865085950) [] [] (by decide +kernel)⟩

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t216 : PLift (Closed A10 (path 174 11972621413014756705924586149611790497021399392059390)) :=
  ⟨hybrid_sound A10 31 2 (path 174 11972621413014756705924586149611790497021399392059390) [] [] (by decide +kernel)⟩

def hints_t228 : List ℤ := [14583453123,2867774,6388,178,35,444,99,38,48968,371,51,4520,80,945,312,137,72,43,8093133,9279,239,44,537,111,41,157568,657,48,74,13898,143,2677,52,814,330,163,92,57,39]

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t228 : PLift (Closed A10 (path 7 78)) :=
  ⟨hybrid_sound A10 31 35 (path 7 78) hints_t228 [] (by decide +kernel)⟩

def hints_t240 : List ℤ := [192796268244,17515633,18541,350,57,945,40,178,61,196007,814,54,89,13897,149,2428,51,705,280,136,77,48,40874088,25152,444,69,1104,44,196,65,508852,1299,74,120,33,34747,239,35,5676,80,1538,37,574,265,142,85,56,39]

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t240 : PLift (Closed A10 (path 8 190)) :=
  ⟨hybrid_sound A10 31 37 (path 8 190) hints_t240 [] (by decide +kernel)⟩

def hints_t253 : List ℤ := [4736243887165,17515633,29493,418,63,1538,51,280,92,42,104037,657,45,80,6388,103,1104,34,330,137,70,41,6868035733,245697,2207,83,239,65,4520,107,537,143,57,104043796,18541,444,74,705,36,126,43,5641519,3277,149,33,206,48,660607,945,67,86,127593,371,37,44,34748,178,12103,99,5058,61,2428,41,1299,757,473,312,216,156,116,89,70,56,45,38]

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t253 : PLift (Closed A10 (path 6 49)) :=
  ⟨hybrid_sound A10 31 72 (path 6 49) hints_t253 [] (by decide +kernel)⟩

def hints_t265 : List ℤ := [660607,5058,131,473,116,45,7212,149,705,170,65]

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t265 : PLift (Closed A10 (path 11 1790)) :=
  ⟨hybrid_sound A10 31 20 (path 11 1790) hints_t265 [] (by decide +kernel)⟩

def hints_t277 : List ℤ := [292988868,196007,1299,65,143,41,6389,116,876,239,96,48,660607,2011,92,179,47,25152,227,35,3277,63,814,296,137,75,46]

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t277 : PLift (Closed A10 (path 8 246)) :=
  ⟨hybrid_sound A10 31 32 (path 8 246) hints_t277 [] (by decide +kernel)⟩

def hints_t289 : List ℤ := [4736243887165,172233412,70527,814,47,107,33,2429,70,371,112,48,1148105,2208,103,179,46,58600,331,44,8167,99,2011,43,705,312,163,96,61,42,292988869,85391,945,51,121,37,2678,75,393,116,50,2087444,2959,126,216,53,104038,444,39,54,13898,131,3277,56,1105,473,239,137,86,58,41]

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t289 : PLift (Closed A10 (path 12 4094)) :=
  ⟨hybrid_sound A10 31 45 (path 12 4094) hints_t289 [] (by decide +kernel)⟩

def hints_t301 : List ℤ := [2087444,12103,216,38,945,37,206,75,36,13898,228,39,1105,40,239,86,41]

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t301 : PLift (Closed A10 (path 24 16777214)) :=
  ⟨hybrid_sound A10 31 23 (path 24 16777214) hints_t301 [] (by decide +kernel)⟩

def hints_t313 : List ℤ := [13898,444,80,473,86]

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t313 : PLift (Closed A10 (path 36 68719476734)) :=
  ⟨hybrid_sound A10 31 15 (path 36 68719476734) hints_t313 [] (by decide +kernel)⟩

def hints_t325 : List ℤ := [1105,83,86]

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t325 : PLift (Closed A10 (path 48 281474976710654)) :=
  ⟨hybrid_sound A10 31 11 (path 48 281474976710654) hints_t325 [] (by decide +kernel)⟩

def hints_t337 : List ℤ := [239]

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t337 : PLift (Closed A10 (path 60 1152921504606846974)) :=
  ⟨hybrid_sound A10 31 9 (path 60 1152921504606846974) hints_t337 [] (by decide +kernel)⟩

def hints_t349 : List ℤ := [86]

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t349 : PLift (Closed A10 (path 72 4722366482869645213694)) :=
  ⟨hybrid_sound A10 31 7 (path 72 4722366482869645213694) hints_t349 [] (by decide +kernel)⟩

def hints_t361 : List ℤ := [41]

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t361 : PLift (Closed A10 (path 84 19342813113834066795298814)) :=
  ⟨hybrid_sound A10 31 6 (path 84 19342813113834066795298814) hints_t361 [] (by decide +kernel)⟩

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t373 : PLift (Closed A10 (path 96 79228162514264337593543950334)) :=
  ⟨hybrid_sound A10 31 5 (path 96 79228162514264337593543950334) [] [] (by decide +kernel)⟩

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t385 : PLift (Closed A10 (path 108 324518553658426726783156020576254)) :=
  ⟨hybrid_sound A10 31 5 (path 108 324518553658426726783156020576254) [] [] (by decide +kernel)⟩

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t397 : PLift (Closed A10 (path 120 1329227995784915872903807060280344574)) :=
  ⟨hybrid_sound A10 31 4 (path 120 1329227995784915872903807060280344574) [] [] (by decide +kernel)⟩

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t409 : PLift (Closed A10 (path 132 5444517870735015415413993718908291383294)) :=
  ⟨hybrid_sound A10 31 4 (path 132 5444517870735015415413993718908291383294) [] [] (by decide +kernel)⟩

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t421 : PLift (Closed A10 (path 144 22300745198530623141535718272648361505980414)) :=
  ⟨hybrid_sound A10 31 3 (path 144 22300745198530623141535718272648361505980414) [] [] (by decide +kernel)⟩

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t433 : PLift (Closed A10 (path 156 91343852333181432387730302044767688728495783934)) :=
  ⟨hybrid_sound A10 31 3 (path 156 91343852333181432387730302044767688728495783934) [] [] (by decide +kernel)⟩

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t445 : PLift (Closed A10 (path 168 374144419156711147060143317175368453031918731001854)) :=
  ⟨hybrid_sound A10 31 3 (path 168 374144419156711147060143317175368453031918731001854) [] [] (by decide +kernel)⟩

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t457 : PLift (Closed A10 (path 180 1532495540865888858358347027150309183618739122183602174)) :=
  ⟨hybrid_sound A10 31 3 (path 180 1532495540865888858358347027150309183618739122183602174) [] [] (by decide +kernel)⟩

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t469 : PLift (Closed A10 (path 192 6277101735386680763835789423207666416102355444464034512894)) :=
  ⟨hybrid_sound A10 31 2 (path 192 6277101735386680763835789423207666416102355444464034512894) [] [] (by decide +kernel)⟩

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t481 : PLift (Closed A10 (path 204 25711008708143844408671393477458601640355247900524685364822014)) :=
  ⟨hybrid_sound A10 31 2 (path 204 25711008708143844408671393477458601640355247900524685364822014) [] [] (by decide +kernel)⟩

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t493 : PLift (Closed A10 (path 216 105312291668557186697918027683670432318895095400549111254310977534)) :=
  ⟨hybrid_sound A10 31 2 (path 216 105312291668557186697918027683670432318895095400549111254310977534) [] [] (by decide +kernel)⟩

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t505 : PLift (Closed A10 (path 228 431359146674410236714672241392314090778194310760649159697657763987454)) :=
  ⟨hybrid_sound A10 31 2 (path 228 431359146674410236714672241392314090778194310760649159697657763987454) [] [] (by decide +kernel)⟩

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t517 : PLift (Closed A10 (path 240 1766847064778384329583297500742918515827483896875618958121606201292619774)) :=
  ⟨hybrid_sound A10 31 2 (path 240 1766847064778384329583297500742918515827483896875618958121606201292619774) [] [] (by decide +kernel)⟩

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t529 : PLift (Closed A10 (path 252 7237005577332262213973186563042994240829374041602535252466099000494570602494)) :=
  ⟨hybrid_sound A10 31 2 (path 252 7237005577332262213973186563042994240829374041602535252466099000494570602494) [] [] (by decide +kernel)⟩

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t541 : PLift (Closed A10 (path 264 29642774844752946028434172162224104410437116074403984394101141506025761187823614)) :=
  ⟨hybrid_sound A10 31 2 (path 264 29642774844752946028434172162224104410437116074403984394101141506025761187823614) [] [] (by decide +kernel)⟩

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t553 : PLift (Closed A10 (path 276 121416805764108066932466369176469931665150427440758720078238275608681517825325531134)) :=
  ⟨hybrid_sound A10 31 2 (path 276 121416805764108066932466369176469931665150427440758720078238275608681517825325531134) [] [] (by decide +kernel)⟩

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t565 : PLift (Closed A10 (path 288 497323236409786642155382248146820840100456150797347717440463976893159497012533375533054)) :=
  ⟨hybrid_sound A10 31 1 (path 288 497323236409786642155382248146820840100456150797347717440463976893159497012533375533054) [] [] (by decide +kernel)⟩

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t577 : PLift (Closed A10 (path 300 2037035976334486086268445688409378161051468393665936250636140449354381299763336706183397374)) :=
  ⟨hybrid_sound A10 31 1 (path 300 2037035976334486086268445688409378161051468393665936250636140449354381299763336706183397374) [] [] (by decide +kernel)⟩

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t589 : PLift (Closed A10 (path 312 8343699359066055009355553539724812947666814540455674882605631280555545803830627148527195652094)) :=
  ⟨hybrid_sound A10 31 1 (path 312 8343699359066055009355553539724812947666814540455674882605631280555545803830627148527195652094) [] [] (by decide +kernel)⟩

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t601 : PLift (Closed A10 (path 324 34175792574734561318320347298712833833643272357706444319152665725155515612490248800367393390985214)) :=
  ⟨hybrid_sound A10 31 1 (path 324 34175792574734561318320347298712833833643272357706444319152665725155515612490248800367393390985214) [] [] (by decide +kernel)⟩

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t613 : PLift (Closed A10 (path 336 139984046386112763159840142535527767382602843577165595931249318810236991948760059086304843329475444734)) :=
  ⟨hybrid_sound A10 31 1 (path 336 139984046386112763159840142535527767382602843577165595931249318810236991948760059086304843329475444734) [] [] (by decide +kernel)⟩

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t625 : PLift (Closed A10 (path 348 573374653997517877902705223825521735199141247292070280934397209846730719022121202017504638277531421638654)) :=
  ⟨hybrid_sound A10 31 1 (path 348 573374653997517877902705223825521735199141247292070280934397209846730719022121202017504638277531421638654) [] [] (by decide +kernel)⟩

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t637 : PLift (Closed A10 (path 360 2348542582773833227889480596789337027375682548908319870707290971532209025114608443463698998384768703031934974)) :=
  ⟨hybrid_sound A10 31 1 (path 360 2348542582773833227889480596789337027375682548908319870707290971532209025114608443463698998384768703031934974) [] [] (by decide +kernel)⟩

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t649 : PLift (Closed A10 (path 372 9619630419041620901435312524449124464130795720328478190417063819395928166869436184427311097384012607618805661694)) :=
  ⟨hybrid_sound A10 31 1 (path 372 9619630419041620901435312524449124464130795720328478190417063819395928166869436184427311097384012607618805661694) [] [] (by decide +kernel)⟩

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t661 : PLift (Closed A10 (path 384 39402006196394479212279040100143613805079739270465446667948293404245721771497210611414266254884915640806627990306814)) :=
  ⟨hybrid_sound A10 31 1 (path 384 39402006196394479212279040100143613805079739270465446667948293404245721771497210611414266254884915640806627990306814) [] [] (by decide +kernel)⟩

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t673 : PLift (Closed A10 (path 396 161390617380431786853494948250188242145606612051826469551916209783790476376052574664352834580008614464743948248296718334)) :=
  ⟨hybrid_sound A10 31 1 (path 396 161390617380431786853494948250188242145606612051826469551916209783790476376052574664352834580008614464743948248296718334) [] [] (by decide +kernel)⟩

end A144743Vieta

namespace A144743Vieta

def hints_t1 : List ℤ := [14583453122,2087443,5676,162,417,95,36,34747,312,45,3277,67,705,239,107,57,35,11802144,10578,265,48,574,116,42,245697,814,55,85,21548,178,4050,65,1196,472,227,125,77,51,35]

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t1 : PLift (Closed A10 (path 6 2)) :=
  ⟨hybrid_sound A10 31 35 (path 6 2) hints_t1 [] (by decide +kernel)⟩

def hints_t13 : List ℤ := [63653492364946,104043796,85391,814,48,103,3277,79,503,149,63,33,395696,1412,74,136,37,18541,187,2677,55,705,265,125,69,43,32560423792,660607,4050,120,370,92,36,9279,163,945,35,227,85,42,292988868,34747,657,38,99,1104,46,178,57,11802144,5058,196,40,280,61,1148104,1299,82,107,196007,472,43,52,48968,216,16020,116,6388,69,2958,45,1538,876,537,349,239,170,125,95,74,59,48,39,33]

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t13 : PLift (Closed A10 (path 6 13)) :=
  ⟨hybrid_sound A10 31 66 (path 6 13) hints_t13 [] (by decide +kernel)⟩

def hints_t25 : List ℤ := [58599,1104,51,155,48,1299,54,187,57]

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t25 : PLift (Closed A10 (path 17 32766)) :=
  ⟨hybrid_sound A10 31 15 (path 17 32766) hints_t25 [] (by decide +kernel)⟩

def hints_t37 : List ℤ := [4736243887165,3993414,16020,265,44,1104,40,227,79,37,25152,312,48,1835,52,370,125,57,192796268244,660606,5058,131,472,115,45,7211,149,704,170,65,14583453122,157568,2010,74,239,67,2677,82,330,92,38,1739753386,48967,945,46,136,43,1196,51,178,55,292988868,18540,503,85,613,34,107,36,64455507,8167,295,57,349,69,17515632,4050,187,40,216,48,5641519,2207,125,142,35,2087443,1298,88,99,866272,813,65,72,395696,537,49,54,196007,370,38,41,104037,265,33,58599,196,34747,149,21548,115,13897,92,9279,74,6388,61,4520,51,3277,43,2428,36,1835,1412,1104,876,704,574,472,393,330,280,239,205,178,155,136,120,107,95,85,77,69,63,57,52,48,44,40,37,35]

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t37 : PLift (Closed A10 (path 9 191)) :=
  ⟨hybrid_sound A10 31 147 (path 9 191) hints_t37 [] (by decide +kernel)⟩

def hints_t49 : List ℤ := [278581250311393,292988868,157568,1196,61,136,39,5057,102,704,196,79,40,866271,2207,99,186,48,34747,265,38,4519,74,1104,393,178,95,57,37,76838158306,1148104,5676,148,472,111,42,13897,205,34,1298,41,295,107,50,513337952,48967,813,44,115,36,1412,54,216,67,17515632,6388,227,45,330,69,1538869,1538,91,120,245697,537,46,57,58599,239,18540,125,7211,74,3276,48,1678,33,945,573,370,251,178,130,99,76,61,49,40,34]

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t49 : PLift (Closed A10 (path 8 125)) :=
  ⟨hybrid_sound A10 31 61 (path 8 125) hints_t49 [] (by decide +kernel)⟩

def hints_t61 : List ℤ := [104043795,157568,1020,57,115,33,6388,111,944,265,106,53,196006,1104,60,120,34,8166,125,1196,36,330,130,65,37]

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t61 : PLift (Closed A10 (path 19 262142)) :=
  ⟨hybrid_sound A10 31 22 (path 19 262142) hints_t61 [] (by decide +kernel)⟩

def hints_t73 : List ℤ := [70526,1298,55,178,53,1412,57,195,59]

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t73 : PLift (Closed A10 (path 31 1073741822)) :=
  ⟨hybrid_sound A10 31 13 (path 31 1073741822) hints_t73 [] (by decide +kernel)⟩

def hints_t85 : List ℤ := [2677,148,34,155,36]

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t85 : PLift (Closed A10 (path 43 4398046511102)) :=
  ⟨hybrid_sound A10 31 9 (path 43 4398046511102) hints_t85 [] (by decide +kernel)⟩

def hints_t97 : List ℤ := [417,42,44]

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t97 : PLift (Closed A10 (path 55 18014398509481982)) :=
  ⟨hybrid_sound A10 31 7 (path 55 18014398509481982) hints_t97 [] (by decide +kernel)⟩

def hints_t109 : List ℤ := [125]

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t109 : PLift (Closed A10 (path 67 73786976294838206462)) :=
  ⟨hybrid_sound A10 31 6 (path 67 73786976294838206462) hints_t109 [] (by decide +kernel)⟩

def hints_t121 : List ℤ := [53]

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t121 : PLift (Closed A10 (path 79 302231454903657293676542)) :=
  ⟨hybrid_sound A10 31 5 (path 79 302231454903657293676542) hints_t121 [] (by decide +kernel)⟩

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t133 : PLift (Closed A10 (path 91 1237940039285380274899124222)) :=
  ⟨hybrid_sound A10 31 4 (path 91 1237940039285380274899124222) [] [] (by decide +kernel)⟩

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t145 : PLift (Closed A10 (path 103 5070602400912917605986812821502)) :=
  ⟨hybrid_sound A10 31 4 (path 103 5070602400912917605986812821502) [] [] (by decide +kernel)⟩

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t157 : PLift (Closed A10 (path 115 20769187434139310514121985316880382)) :=
  ⟨hybrid_sound A10 31 3 (path 115 20769187434139310514121985316880382) [] [] (by decide +kernel)⟩

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t169 : PLift (Closed A10 (path 127 85070591730234615865843651857942052862)) :=
  ⟨hybrid_sound A10 31 3 (path 127 85070591730234615865843651857942052862) [] [] (by decide +kernel)⟩

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t181 : PLift (Closed A10 (path 139 348449143727040986586495598010130648530942)) :=
  ⟨hybrid_sound A10 31 3 (path 139 348449143727040986586495598010130648530942) [] [] (by decide +kernel)⟩

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t193 : PLift (Closed A10 (path 151 1427247692705959881058285969449495136382746622)) :=
  ⟨hybrid_sound A10 31 2 (path 151 1427247692705959881058285969449495136382746622) [] [] (by decide +kernel)⟩

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t205 : PLift (Closed A10 (path 163 5846006549323611672814739330865132078623730171902)) :=
  ⟨hybrid_sound A10 31 2 (path 163 5846006549323611672814739330865132078623730171902) [] [] (by decide +kernel)⟩

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t217 : PLift (Closed A10 (path 175 23945242826029513411849172299223580994042798784118782)) :=
  ⟨hybrid_sound A10 31 2 (path 175 23945242826029513411849172299223580994042798784118782) [] [] (by decide +kernel)⟩

def hints_t229 : List ℤ := [292988868,245697,1412,70,149,42,8167,131,1104,36,295,116,57,33,508852,1835,86,170,45,18541,196,2428,54,614,227,107,59,37]

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t229 : PLift (Closed A10 (path 8 158)) :=
  ⟨hybrid_sound A10 31 29 (path 8 158) hints_t229 [] (by decide +kernel)⟩

def hints_t241 : List ℤ := [6868035733,2087443,5058,156,370,85,33,41142,330,47,4050,74,876,295,131,69,42,3993415,6388,187,37,417,92,35,85391,472,38,59,8167,107,1679,41,537,227,116,67,43]

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t241 : PLift (Closed A10 (path 9 382)) :=
  ⟨hybrid_sound A10 31 32 (path 9 382) hints_t241 [] (by decide +kernel)⟩

def hints_t254 : List ℤ := [1500856901025,40874088,34748,504,35,74,1538,53,265,86,39,310480,1104,65,111,18541,178,2959,57,814,312,149,83,51,34,292988868,70527,876,48,116,36,2207,67,330,99,43,2867774,3277,137,227,54,157569,537,44,61,21548,163,5058,70,1679,37,705,350,196,121,80,56,41]

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t254 : PLift (Closed A10 (path 6 50)) :=
  ⟨hybrid_sound A10 31 46 (path 6 50) hints_t254 [] (by decide +kernel)⟩

def hints_t266 : List ℤ := [14583453123,157569,2011,74,239,67,2677,83,330,92,39,1739753386,48968,945,47,137,43,1197,51,178,56,292988868,18541,504,86,614,34,107,37,64455507,8167,295,57,350,70,17515633,4050,187,41,216,48,5641519,2207,126,143,35,2087444,1299,89,99,866272,814,65,72,395696,537,49,54,196007,371,39,42,104037,265,33,58600,196,34748,149,21548,116,13898,92,9279,74,6388,61,4520,51,3277,43,2428,37,1835,1412,1104,876,705,574,473,393,330,280,239,206,178,156,137,121,107,95,86,77,70,63,57,52,48,44,41,38,35]

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t266 : PLift (Closed A10 (path 11 1791)) :=
  ⟨hybrid_sound A10 31 161 (path 11 1791) hints_t266 [] (by decide +kernel)⟩

def hints_t278 : List ℤ := [1500856901025,3993415,13898,252,43,945,38,196,70,33,29493,330,50,2208,58,444,149,67,37,14583453123,245697,2429,86,265,72,4050,103,473,126,51,513337953,34748,705,40,107,35,1021,46,163,53,40874088,8167,280,54,371,75,5641519,2677,137,170,41,1148105,1104,77,92,310480,537,48,56,104038,296,33,37,41142,179,18541,116,9279,80,5058,58,2959,43,1836,33,1197,814,574,418,312,239,187,149,121,99,83,70,59,51,44,39,34]

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t278 : PLift (Closed A10 (path 8 247)) :=
  ⟨hybrid_sound A10 31 102 (path 8 247) hints_t278 [] (by decide +kernel)⟩

def hints_t290 : List ℤ := [517862541349,40874088,29493,473,33,72,1299,48,228,75,34,395696,1197,70,116,33,25152,206,4050,68,1105,418,196,107,65,43,64455508,34748,538,36,80,1412,51,239,77,35,660607,1539,83,137,37,41143,266,38,6389,86,1679,39,614,280,149,89,58,40]

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t290 : PLift (Closed A10 (path 13 8190)) :=
  ⟨hybrid_sound A10 31 42 (path 13 8190) hints_t290 [] (by decide +kernel)⟩

def hints_t302 : List ℤ := [1148105,8167,171,705,163,61,9279,179,33,814,33,187,70,34]

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t302 : PLift (Closed A10 (path 25 33554430)) :=
  ⟨hybrid_sound A10 31 22 (path 25 33554430) hints_t302 [] (by decide +kernel)⟩

def hints_t314 : List ℤ := [10579,371,70,393,75]

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t314 : PLift (Closed A10 (path 37 137438953470)) :=
  ⟨hybrid_sound A10 31 15 (path 37 137438953470) hints_t314 [] (by decide +kernel)⟩

def hints_t326 : List ℤ := [945,75,77]

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t326 : PLift (Closed A10 (path 49 562949953421310)) :=
  ⟨hybrid_sound A10 31 11 (path 49 562949953421310) hints_t326 [] (by decide +kernel)⟩

def hints_t338 : List ℤ := [216]

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t338 : PLift (Closed A10 (path 61 2305843009213693950)) :=
  ⟨hybrid_sound A10 31 9 (path 61 2305843009213693950) hints_t338 [] (by decide +kernel)⟩

def hints_t350 : List ℤ := [80]

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t350 : PLift (Closed A10 (path 73 9444732965739290427390)) :=
  ⟨hybrid_sound A10 31 7 (path 73 9444732965739290427390) hints_t350 [] (by decide +kernel)⟩

def hints_t362 : List ℤ := [39]

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t362 : PLift (Closed A10 (path 85 38685626227668133590597630)) :=
  ⟨hybrid_sound A10 31 6 (path 85 38685626227668133590597630) hints_t362 [] (by decide +kernel)⟩

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t374 : PLift (Closed A10 (path 97 158456325028528675187087900670)) :=
  ⟨hybrid_sound A10 31 5 (path 97 158456325028528675187087900670) [] [] (by decide +kernel)⟩

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t386 : PLift (Closed A10 (path 109 649037107316853453566312041152510)) :=
  ⟨hybrid_sound A10 31 5 (path 109 649037107316853453566312041152510) [] [] (by decide +kernel)⟩

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t398 : PLift (Closed A10 (path 121 2658455991569831745807614120560689150)) :=
  ⟨hybrid_sound A10 31 4 (path 121 2658455991569831745807614120560689150) [] [] (by decide +kernel)⟩

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t410 : PLift (Closed A10 (path 133 10889035741470030830827987437816582766590)) :=
  ⟨hybrid_sound A10 31 4 (path 133 10889035741470030830827987437816582766590) [] [] (by decide +kernel)⟩

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t422 : PLift (Closed A10 (path 145 44601490397061246283071436545296723011960830)) :=
  ⟨hybrid_sound A10 31 3 (path 145 44601490397061246283071436545296723011960830) [] [] (by decide +kernel)⟩

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t434 : PLift (Closed A10 (path 157 182687704666362864775460604089535377456991567870)) :=
  ⟨hybrid_sound A10 31 3 (path 157 182687704666362864775460604089535377456991567870) [] [] (by decide +kernel)⟩

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t446 : PLift (Closed A10 (path 169 748288838313422294120286634350736906063837462003710)) :=
  ⟨hybrid_sound A10 31 3 (path 169 748288838313422294120286634350736906063837462003710) [] [] (by decide +kernel)⟩

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t458 : PLift (Closed A10 (path 181 3064991081731777716716694054300618367237478244367204350)) :=
  ⟨hybrid_sound A10 31 3 (path 181 3064991081731777716716694054300618367237478244367204350) [] [] (by decide +kernel)⟩

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t470 : PLift (Closed A10 (path 193 12554203470773361527671578846415332832204710888928069025790)) :=
  ⟨hybrid_sound A10 31 2 (path 193 12554203470773361527671578846415332832204710888928069025790) [] [] (by decide +kernel)⟩

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t482 : PLift (Closed A10 (path 205 51422017416287688817342786954917203280710495801049370729644030)) :=
  ⟨hybrid_sound A10 31 2 (path 205 51422017416287688817342786954917203280710495801049370729644030) [] [] (by decide +kernel)⟩

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t494 : PLift (Closed A10 (path 217 210624583337114373395836055367340864637790190801098222508621955070)) :=
  ⟨hybrid_sound A10 31 2 (path 217 210624583337114373395836055367340864637790190801098222508621955070) [] [] (by decide +kernel)⟩

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t506 : PLift (Closed A10 (path 229 862718293348820473429344482784628181556388621521298319395315527974910)) :=
  ⟨hybrid_sound A10 31 2 (path 229 862718293348820473429344482784628181556388621521298319395315527974910) [] [] (by decide +kernel)⟩

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t518 : PLift (Closed A10 (path 241 3533694129556768659166595001485837031654967793751237916243212402585239550)) :=
  ⟨hybrid_sound A10 31 2 (path 241 3533694129556768659166595001485837031654967793751237916243212402585239550) [] [] (by decide +kernel)⟩

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t530 : PLift (Closed A10 (path 253 14474011154664524427946373126085988481658748083205070504932198000989141204990)) :=
  ⟨hybrid_sound A10 31 2 (path 253 14474011154664524427946373126085988481658748083205070504932198000989141204990) [] [] (by decide +kernel)⟩

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t542 : PLift (Closed A10 (path 265 59285549689505892056868344324448208820874232148807968788202283012051522375647230)) :=
  ⟨hybrid_sound A10 31 2 (path 265 59285549689505892056868344324448208820874232148807968788202283012051522375647230) [] [] (by decide +kernel)⟩

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t554 : PLift (Closed A10 (path 277 242833611528216133864932738352939863330300854881517440156476551217363035650651062270)) :=
  ⟨hybrid_sound A10 31 2 (path 277 242833611528216133864932738352939863330300854881517440156476551217363035650651062270) [] [] (by decide +kernel)⟩

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t566 : PLift (Closed A10 (path 289 994646472819573284310764496293641680200912301594695434880927953786318994025066751066110)) :=
  ⟨hybrid_sound A10 31 1 (path 289 994646472819573284310764496293641680200912301594695434880927953786318994025066751066110) [] [] (by decide +kernel)⟩

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t578 : PLift (Closed A10 (path 301 4074071952668972172536891376818756322102936787331872501272280898708762599526673412366794750)) :=
  ⟨hybrid_sound A10 31 1 (path 301 4074071952668972172536891376818756322102936787331872501272280898708762599526673412366794750) [] [] (by decide +kernel)⟩

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t590 : PLift (Closed A10 (path 313 16687398718132110018711107079449625895333629080911349765211262561111091607661254297054391304190)) :=
  ⟨hybrid_sound A10 31 1 (path 313 16687398718132110018711107079449625895333629080911349765211262561111091607661254297054391304190) [] [] (by decide +kernel)⟩

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t602 : PLift (Closed A10 (path 325 68351585149469122636640694597425667667286544715412888638305331450311031224980497600734786781970430)) :=
  ⟨hybrid_sound A10 31 1 (path 325 68351585149469122636640694597425667667286544715412888638305331450311031224980497600734786781970430) [] [] (by decide +kernel)⟩

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t614 : PLift (Closed A10 (path 337 279968092772225526319680285071055534765205687154331191862498637620473983897520118172609686658950889470)) :=
  ⟨hybrid_sound A10 31 1 (path 337 279968092772225526319680285071055534765205687154331191862498637620473983897520118172609686658950889470) [] [] (by decide +kernel)⟩

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t626 : PLift (Closed A10 (path 349 1146749307995035755805410447651043470398282494584140561868794419693461438044242404035009276555062843277310)) :=
  ⟨hybrid_sound A10 31 1 (path 349 1146749307995035755805410447651043470398282494584140561868794419693461438044242404035009276555062843277310) [] [] (by decide +kernel)⟩

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t638 : PLift (Closed A10 (path 361 4697085165547666455778961193578674054751365097816639741414581943064418050229216886927397996769537406063869950)) :=
  ⟨hybrid_sound A10 31 1 (path 361 4697085165547666455778961193578674054751365097816639741414581943064418050229216886927397996769537406063869950) [] [] (by decide +kernel)⟩

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t650 : PLift (Closed A10 (path 373 19239260838083241802870625048898248928261591440656956380834127638791856333738872368854622194768025215237611323390)) :=
  ⟨hybrid_sound A10 31 1 (path 373 19239260838083241802870625048898248928261591440656956380834127638791856333738872368854622194768025215237611323390) [] [] (by decide +kernel)⟩

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t662 : PLift (Closed A10 (path 385 78804012392788958424558080200287227610159478540930893335896586808491443542994421222828532509769831281613255980613630)) :=
  ⟨hybrid_sound A10 31 1 (path 385 78804012392788958424558080200287227610159478540930893335896586808491443542994421222828532509769831281613255980613630) [] [] (by decide +kernel)⟩

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t674 : PLift (Closed A10 (path 397 322781234760863573706989896500376484291213224103652939103832419567580952752105149328705669160017228929487896496593436670)) :=
  ⟨hybrid_sound A10 31 1 (path 397 322781234760863573706989896500376484291213224103652939103832419567580952752105149328705669160017228929487896496593436670) [] [] (by decide +kernel)⟩

end A144743Vieta

namespace A144743Vieta

def hints_t2 : List ℤ := [63653492364946,40874088,58599,614,40,82,2677,69,444,136,59,157568,876,54,99,8167,120,1299,37,370,149,74,43,192796268244,1148104,6388,155,537,125,48,12102,196,34,1104,38,251,92,44,3385513813,104037,1412,61,178,52,2207,72,295,85,36,172233412,18541,472,79,657,35,116,39,17515632,5058,206,43,265,57,2867774,1835,107,131,33,660607,814,63,74,196007,417,40,46,70527,239,29493,149,13897,99,7212,69,4050,51,2428,38,1538,1021,705,503,370,280,216,170,136,111,92,77,65,55,48,42,36]

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t2 : PLift (Closed A10 (path 6 3)) :=
  ⟨hybrid_sound A10 31 91 (path 6 3) hints_t2 [] (by decide +kernel)⟩

def hints_t14 : List ℤ := [8309025104300482,14583453123,1148104,4520,136,370,88,35,18541,227,36,1835,49,417,149,69,38,26488400,13897,330,57,657,33,125,44,660607,1299,77,116,58599,295,39,10578,107,2958,51,1104,503,265,155,99,67,48,36,76838158307,2087443,7212,178,34,537,120,45,25152,280,43,2207,55,472,163,74,41,172233412,34747,614,37,92,1196,48,196,63,3993414,3277,142,216,51,310479,705,54,72,48968,239,33,12102,107,4050,57,1678,35,814,444,265,170,116,82,61,46,36]

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t14 : PLift (Closed A10 (path 6 14)) :=
  ⟨hybrid_sound A10 31 52 (path 6 14) hints_t14 [] (by decide +kernel)⟩

def hints_t26 : List ℤ := [29493,705,38,111,37,814,41,131,43]

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t26 : PLift (Closed A10 (path 18 65534)) :=
  ⟨hybrid_sound A10 31 14 (path 18 65534) hints_t26 [] (by decide +kernel)⟩

def hints_t38 : List ℤ := [63653492364945,292988868,127593,1104,57,131,38,4050,92,573,162,67,34,1148104,2428,107,196,49,48967,312,43,6388,88,1538,37,537,239,125,74,48,33,6868035732,395696,2677,95,265,69,7211,136,813,205,79,39,40874088,13897,349,61,613,115,40,1538869,1835,99,142,36,157568,472,41,54,29492,178,8167,85,2958,48,1298,657,370,227,148,103,74,55,43,34]

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t38 : PLift (Closed A10 (path 6 24)) :=
  ⟨hybrid_sound A10 31 49 (path 6 24) hints_t38 [] (by decide +kernel)⟩

def hints_t50 : List ℤ := [6053483695536557847,1500856901025,17515632,25151,393,61,1298,46,239,79,36,127593,704,48,82,8166,115,1412,38,417,170,85,49,928694554,104037,1196,57,148,44,2677,76,370,106,45,11802144,6388,216,42,349,74,660606,1104,71,99,85390,330,33,41,18540,136,5676,69,2207,40,1020,537,312,196,130,91,67,50,39,4736243887165,26488400,34747,472,33,69,1678,53,295,95,42,157568,813,52,91,9279,125,1538,40,443,178,88,50,3385513813,196006,1835,74,205,57,4049,99,503,136,55,40874088,12102,330,59,537,102,36,2087443,2010,106,148,37,245697,573,48,61,48967,227,13897,111,5057,63,2207,39,1104,613,370,239,162,115,85,65,50,40,33]

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t50 : PLift (Closed A10 (path 8 126)) :=
  ⟨hybrid_sound A10 31 54 (path 8 126) hints_t50 [] (by decide +kernel)⟩

def hints_t62 : List ℤ := [40874087,85390,704,45,88,4049,85,657,195,82,42,104037,756,47,91,5057,95,813,238,98,50]

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t62 : PLift (Closed A10 (path 20 524286)) :=
  ⟨hybrid_sound A10 31 21 (path 20 524286) hints_t62 [] (by decide +kernel)⟩

def hints_t74 : List ℤ := [48967,1020,47,148,46,1104,49,162,50]

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t74 : PLift (Closed A10 (path 32 2147483646)) :=
  ⟨hybrid_sound A10 31 13 (path 32 2147483646) hints_t74 [] (by decide +kernel)⟩

def hints_t86 : List ℤ := [2207,130,136,33]

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t86 : PLift (Closed A10 (path 44 8796093022206)) :=
  ⟨hybrid_sound A10 31 9 (path 44 8796093022206) hints_t86 [] (by decide +kernel)⟩

def hints_t98 : List ℤ := [370,39,40]

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t98 : PLift (Closed A10 (path 56 36028797018963966)) :=
  ⟨hybrid_sound A10 31 7 (path 56 36028797018963966) hints_t98 [] (by decide +kernel)⟩

def hints_t110 : List ℤ := [115]

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t110 : PLift (Closed A10 (path 68 147573952589676412926)) :=
  ⟨hybrid_sound A10 31 6 (path 68 147573952589676412926) hints_t110 [] (by decide +kernel)⟩

def hints_t122 : List ℤ := [50]

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t122 : PLift (Closed A10 (path 80 604462909807314587353086)) :=
  ⟨hybrid_sound A10 31 5 (path 80 604462909807314587353086) hints_t122 [] (by decide +kernel)⟩

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t134 : PLift (Closed A10 (path 92 2475880078570760549798248446)) :=
  ⟨hybrid_sound A10 31 4 (path 92 2475880078570760549798248446) [] [] (by decide +kernel)⟩

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t146 : PLift (Closed A10 (path 104 10141204801825835211973625643006)) :=
  ⟨hybrid_sound A10 31 4 (path 104 10141204801825835211973625643006) [] [] (by decide +kernel)⟩

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t158 : PLift (Closed A10 (path 116 41538374868278621028243970633760766)) :=
  ⟨hybrid_sound A10 31 3 (path 116 41538374868278621028243970633760766) [] [] (by decide +kernel)⟩

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t170 : PLift (Closed A10 (path 128 170141183460469231731687303715884105726)) :=
  ⟨hybrid_sound A10 31 3 (path 128 170141183460469231731687303715884105726) [] [] (by decide +kernel)⟩

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t182 : PLift (Closed A10 (path 140 696898287454081973172991196020261297061886)) :=
  ⟨hybrid_sound A10 31 3 (path 140 696898287454081973172991196020261297061886) [] [] (by decide +kernel)⟩

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t194 : PLift (Closed A10 (path 152 2854495385411919762116571938898990272765493246)) :=
  ⟨hybrid_sound A10 31 2 (path 152 2854495385411919762116571938898990272765493246) [] [] (by decide +kernel)⟩

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t206 : PLift (Closed A10 (path 164 11692013098647223345629478661730264157247460343806)) :=
  ⟨hybrid_sound A10 31 2 (path 164 11692013098647223345629478661730264157247460343806) [] [] (by decide +kernel)⟩

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t218 : PLift (Closed A10 (path 176 47890485652059026823698344598447161988085597568237566)) :=
  ⟨hybrid_sound A10 31 2 (path 176 47890485652059026823698344598447161988085597568237566) [] [] (by decide +kernel)⟩

def hints_t230 : List ℤ := [17515633,41142,473,35,67,2207,61,393,126,56,70527,574,41,74,4050,83,705,216,92,48]

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t230 : PLift (Closed A10 (path 9 318)) :=
  ⟨hybrid_sound A10 31 25 (path 9 318) hints_t230 [] (by decide +kernel)⟩

def hints_t242 : List ℤ := [513337952,395696,1835,82,178,48,12103,163,1538,43,393,149,72,41,660607,2207,95,196,51,21548,216,34,2677,57,657,239,111,61,38]

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t242 : PLift (Closed A10 (path 10 766)) :=
  ⟨hybrid_sound A10 31 28 (path 10 766) hints_t242 [] (by decide +kernel)⟩

def hints_t255 : List ℤ := [1739753386,660607,2677,103,239,61,16020,196,1835,48,444,163,77,43,2087444,4050,143,296,70,58600,371,33,50,6388,92,1412,37,473,206,107,63,41]

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t255 : PLift (Closed A10 (path 7 102)) :=
  ⟨hybrid_sound A10 31 34 (path 7 102) hints_t255 [] (by decide +kernel)⟩

def hints_t267 : List ℤ := [63653492364946,292988868,127593,1104,58,131,39,4050,92,574,163,67,35,1148105,2428,107,196,50,48968,312,43,6388,89,1538,38,537,239,126,74,48,33,6868035733,395696,2677,96,265,70,7212,137,814,206,80,40,40874088,13898,350,61,614,33,116,41,1538870,1836,99,143,37,157569,473,42,54,29493,179,8167,86,2959,48,1299,657,371,227,149,103,74,56,43,34]

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t267 : PLift (Closed A10 (path 6 56)) :=
  ⟨hybrid_sound A10 31 57 (path 6 56) hints_t267 [] (by decide +kernel)⟩

def hints_t279 : List ℤ := [8309025104300482,3385513814,660607,2959,107,265,67,13898,187,1538,44,371,137,65,37,5641519,6389,196,39,393,86,33,157569,614,47,70,16020,149,3277,58,1021,418,206,116,72,48,34,517862541349,3993415,12103,239,42,814,35,171,61,34748,350,51,2678,63,537,179,80,43,1739753386,104038,1299,59,163,48,2429,75,330,96,41,40874088,10579,312,58,473,92,33,2867774,2208,116,156,39,395696,705,56,70,85391,296,38,25152,149,9279,86,4050,54,2011,37,1105,657,418,280,196,143,107,83,65,53,43,36]

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t279 : PLift (Closed A10 (path 7 124)) :=
  ⟨hybrid_sound A10 31 76 (path 7 124) hints_t279 [] (by decide +kernel)⟩

def hints_t291 : List ℤ := [76838158307,11802144,13898,296,51,757,35,149,53,157569,705,50,80,12103,137,2208,48,658,266,131,75,47,17515633,16020,331,56,814,37,156,54,245697,877,58,92,18541,171,3277,59,945,371,179,99,61,41]

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t291 : PLift (Closed A10 (path 14 16382)) :=
  ⟨hybrid_sound A10 31 39 (path 14 16382) hints_t291 [] (by decide +kernel)⟩

def hints_t303 : List ℤ := [660607,5676,137,538,131,51,6389,143,614,149,58]

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t303 : PLift (Closed A10 (path 26 67108862)) :=
  ⟨hybrid_sound A10 31 21 (path 26 67108862) hints_t303 [] (by decide +kernel)⟩

def hints_t315 : List ℤ := [8167,313,61,331,65]

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t315 : PLift (Closed A10 (path 38 274877906942)) :=
  ⟨hybrid_sound A10 31 14 (path 38 274877906942) hints_t315 [] (by decide +kernel)⟩

def hints_t327 : List ℤ := [814,68,70]

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t327 : PLift (Closed A10 (path 50 1125899906842622)) :=
  ⟨hybrid_sound A10 31 11 (path 50 1125899906842622) hints_t327 [] (by decide +kernel)⟩

def hints_t339 : List ℤ := [196]

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t339 : PLift (Closed A10 (path 62 4611686018427387902)) :=
  ⟨hybrid_sound A10 31 9 (path 62 4611686018427387902) hints_t339 [] (by decide +kernel)⟩

def hints_t351 : List ℤ := [75]

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t351 : PLift (Closed A10 (path 74 18889465931478580854782)) :=
  ⟨hybrid_sound A10 31 7 (path 74 18889465931478580854782) hints_t351 [] (by decide +kernel)⟩

def hints_t363 : List ℤ := [37]

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t363 : PLift (Closed A10 (path 86 77371252455336267181195262)) :=
  ⟨hybrid_sound A10 31 6 (path 86 77371252455336267181195262) hints_t363 [] (by decide +kernel)⟩

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t375 : PLift (Closed A10 (path 98 316912650057057350374175801342)) :=
  ⟨hybrid_sound A10 31 5 (path 98 316912650057057350374175801342) [] [] (by decide +kernel)⟩

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t387 : PLift (Closed A10 (path 110 1298074214633706907132624082305022)) :=
  ⟨hybrid_sound A10 31 5 (path 110 1298074214633706907132624082305022) [] [] (by decide +kernel)⟩

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t399 : PLift (Closed A10 (path 122 5316911983139663491615228241121378302)) :=
  ⟨hybrid_sound A10 31 4 (path 122 5316911983139663491615228241121378302) [] [] (by decide +kernel)⟩

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t411 : PLift (Closed A10 (path 134 21778071482940061661655974875633165533182)) :=
  ⟨hybrid_sound A10 31 4 (path 134 21778071482940061661655974875633165533182) [] [] (by decide +kernel)⟩

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t423 : PLift (Closed A10 (path 146 89202980794122492566142873090593446023921662)) :=
  ⟨hybrid_sound A10 31 3 (path 146 89202980794122492566142873090593446023921662) [] [] (by decide +kernel)⟩

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t435 : PLift (Closed A10 (path 158 365375409332725729550921208179070754913983135742)) :=
  ⟨hybrid_sound A10 31 3 (path 158 365375409332725729550921208179070754913983135742) [] [] (by decide +kernel)⟩

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t447 : PLift (Closed A10 (path 170 1496577676626844588240573268701473812127674924007422)) :=
  ⟨hybrid_sound A10 31 3 (path 170 1496577676626844588240573268701473812127674924007422) [] [] (by decide +kernel)⟩

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t459 : PLift (Closed A10 (path 182 6129982163463555433433388108601236734474956488734408702)) :=
  ⟨hybrid_sound A10 31 3 (path 182 6129982163463555433433388108601236734474956488734408702) [] [] (by decide +kernel)⟩

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t471 : PLift (Closed A10 (path 194 25108406941546723055343157692830665664409421777856138051582)) :=
  ⟨hybrid_sound A10 31 2 (path 194 25108406941546723055343157692830665664409421777856138051582) [] [] (by decide +kernel)⟩

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t483 : PLift (Closed A10 (path 206 102844034832575377634685573909834406561420991602098741459288062)) :=
  ⟨hybrid_sound A10 31 2 (path 206 102844034832575377634685573909834406561420991602098741459288062) [] [] (by decide +kernel)⟩

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t495 : PLift (Closed A10 (path 218 421249166674228746791672110734681729275580381602196445017243910142)) :=
  ⟨hybrid_sound A10 31 2 (path 218 421249166674228746791672110734681729275580381602196445017243910142) [] [] (by decide +kernel)⟩

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t507 : PLift (Closed A10 (path 230 1725436586697640946858688965569256363112777243042596638790631055949822)) :=
  ⟨hybrid_sound A10 31 2 (path 230 1725436586697640946858688965569256363112777243042596638790631055949822) [] [] (by decide +kernel)⟩

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t519 : PLift (Closed A10 (path 242 7067388259113537318333190002971674063309935587502475832486424805170479102)) :=
  ⟨hybrid_sound A10 31 2 (path 242 7067388259113537318333190002971674063309935587502475832486424805170479102) [] [] (by decide +kernel)⟩

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t531 : PLift (Closed A10 (path 254 28948022309329048855892746252171976963317496166410141009864396001978282409982)) :=
  ⟨hybrid_sound A10 31 2 (path 254 28948022309329048855892746252171976963317496166410141009864396001978282409982) [] [] (by decide +kernel)⟩

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t543 : PLift (Closed A10 (path 266 118571099379011784113736688648896417641748464297615937576404566024103044751294462)) :=
  ⟨hybrid_sound A10 31 2 (path 266 118571099379011784113736688648896417641748464297615937576404566024103044751294462) [] [] (by decide +kernel)⟩

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t555 : PLift (Closed A10 (path 278 485667223056432267729865476705879726660601709763034880312953102434726071301302124542)) :=
  ⟨hybrid_sound A10 31 2 (path 278 485667223056432267729865476705879726660601709763034880312953102434726071301302124542) [] [] (by decide +kernel)⟩

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t567 : PLift (Closed A10 (path 290 1989292945639146568621528992587283360401824603189390869761855907572637988050133502132222)) :=
  ⟨hybrid_sound A10 31 1 (path 290 1989292945639146568621528992587283360401824603189390869761855907572637988050133502132222) [] [] (by decide +kernel)⟩

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t579 : PLift (Closed A10 (path 302 8148143905337944345073782753637512644205873574663745002544561797417525199053346824733589502)) :=
  ⟨hybrid_sound A10 31 1 (path 302 8148143905337944345073782753637512644205873574663745002544561797417525199053346824733589502) [] [] (by decide +kernel)⟩

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t591 : PLift (Closed A10 (path 314 33374797436264220037422214158899251790667258161822699530422525122222183215322508594108782608382)) :=
  ⟨hybrid_sound A10 31 1 (path 314 33374797436264220037422214158899251790667258161822699530422525122222183215322508594108782608382) [] [] (by decide +kernel)⟩

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t603 : PLift (Closed A10 (path 326 136703170298938245273281389194851335334573089430825777276610662900622062449960995201469573563940862)) :=
  ⟨hybrid_sound A10 31 1 (path 326 136703170298938245273281389194851335334573089430825777276610662900622062449960995201469573563940862) [] [] (by decide +kernel)⟩

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t615 : PLift (Closed A10 (path 338 559936185544451052639360570142111069530411374308662383724997275240947967795040236345219373317901778942)) :=
  ⟨hybrid_sound A10 31 1 (path 338 559936185544451052639360570142111069530411374308662383724997275240947967795040236345219373317901778942) [] [] (by decide +kernel)⟩

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t627 : PLift (Closed A10 (path 350 2293498615990071511610820895302086940796564989168281123737588839386922876088484808070018553110125686554622)) :=
  ⟨hybrid_sound A10 31 1 (path 350 2293498615990071511610820895302086940796564989168281123737588839386922876088484808070018553110125686554622) [] [] (by decide +kernel)⟩

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t639 : PLift (Closed A10 (path 362 9394170331095332911557922387157348109502730195633279482829163886128836100458433773854795993539074812127739902)) :=
  ⟨hybrid_sound A10 31 1 (path 362 9394170331095332911557922387157348109502730195633279482829163886128836100458433773854795993539074812127739902) [] [] (by decide +kernel)⟩

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t651 : PLift (Closed A10 (path 374 38478521676166483605741250097796497856523182881313912761668255277583712667477744737709244389536050430475222646782)) :=
  ⟨hybrid_sound A10 31 1 (path 374 38478521676166483605741250097796497856523182881313912761668255277583712667477744737709244389536050430475222646782) [] [] (by decide +kernel)⟩

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t663 : PLift (Closed A10 (path 386 157608024785577916849116160400574455220318957081861786671793173616982887085988842445657065019539662563226511961227262)) :=
  ⟨hybrid_sound A10 31 1 (path 386 157608024785577916849116160400574455220318957081861786671793173616982887085988842445657065019539662563226511961227262) [] [] (by decide +kernel)⟩

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t675 : PLift (Closed A10 (path 398 645562469521727147413979793000752968582426448207305878207664839135161905504210298657411338320034457858975792993186873342)) :=
  ⟨hybrid_sound A10 31 1 (path 398 645562469521727147413979793000752968582426448207305878207664839135161905504210298657411338320034457858975792993186873342) [] [] (by decide +kernel)⟩

end A144743Vieta

namespace A144743Vieta

def hints_t3 : List ℤ := [59328697160801684,32560423792,2087443,6388,170,33,472,107,40,29493,295,44,2677,61,574,196,88,48,40874088,18540,393,65,814,37,149,51,866272,1538,85,131,35,70527,330,43,12102,116,3277,54,1196,537,280,162,103,69,49,36,517862541349,5641519,13897,265,45,876,36,178,63,48967,417,34,57,3638,74,705,227,99,52,928694555,85390,1104,54,142,43,2207,69,312,92,39,17515632,7211,239,46,370,77,1148104,1412,85,116,157568,444,40,51,34747,187,10578,95,4050,55,1835,35,945,537,330,216,149,107,79,61,48,38]

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t3 : PLift (Closed A10 (path 5 2)) :=
  ⟨hybrid_sound A10 31 58 (path 5 2) hints_t3 [] (by decide +kernel)⟩

def hints_t15 : List ℤ := [16448263698831,292988868,104037,1021,54,125,37,3277,82,472,136,57,1538869,2677,116,206,51,70527,370,34,48,9279,107,2207,45,757,330,170,99,63,43,928694555,157568,1412,65,163,47,4050,95,537,149,61,5641519,5058,178,36,312,69,245697,705,52,74,29493,196,6388,79,2011,41,814,393,216,131,85,59,43]

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t15 : PLift (Closed A10 (path 7 30)) :=
  ⟨hybrid_sound A10 31 43 (path 7 30) hints_t15 [] (by decide +kernel)⟩

def hints_t27 : List ℤ := [292988868,16020,472,82,537,95,33,104043796,9279,330,63,370,72,40874088,5676,239,49,265,56,17515632,3638,178,39,196,44,8093132,2428,136,149,36,3993415,1679,107,116,2087443,1196,85,92,1148104,876,69,74,660607,657,57,61,395696,503,48,51,245697,393,41,43,157568,312,35,37,104037,252,70527,206,48968,170,34747,142,25152,120,18541,103,13897,88,10578,77,8167,67,6388,59,5058,52,4050,47,3277,42,2677,37,2207,34,1835,1538,1299,1104,945,814,705,614,537,472,417,370,330,295,265,239,216,196,178,163,149,136,125,116,107,99,92,85,80,74,69,65,61,57,54,51,48,45,43,41,38,37,35,33]

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t27 : PLift (Closed A10 (path 18 65535)) :=
  ⟨hybrid_sound A10 31 225 (path 18 65535) hints_t27 [] (by decide +kernel)⟩

def hints_t39 : List ℤ := [59328697160801684,3385513813,866271,3276,115,279,69,18540,216,34,2010,50,472,170,79,44,3993414,5676,178,35,370,82,104037,503,40,61,10578,120,2207,46,704,295,148,85,54,36,16448263698830,17515632,34747,444,33,65,1835,55,330,107,48,85390,613,43,77,5058,92,876,265,111,57,34,76838158306,660606,4519,125,417,103,40,8167,155,813,196,74,36,1739753386,70527,1104,52,148,45,1678,61,239,71,104043796,13897,393,69,537,99,34,11802144,4050,178,38,227,50,2087443,1538,95,115,508852,704,57,67,157568,370,37,43,58599,216,25152,136,12102,92,6388,65,3638,48,2207,36,1412,945,657,472,349,265,205,162,131,107,88,74,63,54,46,40,35]

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t39 : PLift (Closed A10 (path 6 25)) :=
  ⟨hybrid_sound A10 31 87 (path 6 25) hints_t39 [] (by decide +kernel)⟩

def hints_t51 : List ℤ := [59328697160801684,76838158306,2867773,8166,196,36,573,125,46,34747,330,48,2958,65,613,205,91,49,104043795,29492,537,34,82,1104,45,186,61,2087443,2428,115,178,44,157568,503,42,57,25151,170,6388,76,2207,41,945,472,265,162,106,74,53,40,192796268244,3993414,10578,227,40,704,148,53,41142,370,52,3276,69,657,216,95,50,292988868,48967,756,42,106,33,1538,55,239,74,33,5641518,4049,162,34,251,57,395696,813,59,79,58599,265,35,13897,115,4519,61,1835,36,876,472,279,178,120,85,63,48,37]

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t51 : PLift (Closed A10 (path 9 254)) :=
  ⟨hybrid_sound A10 31 48 (path 9 254) hints_t51 [] (by decide +kernel)⟩

def hints_t63 : List ℤ := [17515632,48967,503,36,69,2677,67,472,148,65,34,58599,537,38,71,3276,74,573,178,76,40]

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t63 : PLift (Closed A10 (path 21 1048574)) :=
  ⟨hybrid_sound A10 31 20 (path 21 1048574) hints_t63 [] (by decide +kernel)⟩

def hints_t75 : List ℤ := [34747,813,41,125,40,876,42,136,44]

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t75 : PLift (Closed A10 (path 33 4294967294)) :=
  ⟨hybrid_sound A10 31 12 (path 33 4294967294) hints_t75 [] (by decide +kernel)⟩

def hints_t87 : List ℤ := [1835,115,120]

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t87 : PLift (Closed A10 (path 45 17592186044414)) :=
  ⟨hybrid_sound A10 31 9 (path 45 17592186044414) hints_t87 [] (by decide +kernel)⟩

def hints_t99 : List ℤ := [330,36,37]

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t99 : PLift (Closed A10 (path 57 72057594037927934)) :=
  ⟨hybrid_sound A10 31 7 (path 57 72057594037927934) hints_t99 [] (by decide +kernel)⟩

def hints_t111 : List ℤ := [106]

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t111 : PLift (Closed A10 (path 69 295147905179352825854)) :=
  ⟨hybrid_sound A10 31 6 (path 69 295147905179352825854) hints_t111 [] (by decide +kernel)⟩

def hints_t123 : List ℤ := [47]

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t123 : PLift (Closed A10 (path 81 1208925819614629174706174)) :=
  ⟨hybrid_sound A10 31 5 (path 81 1208925819614629174706174) hints_t123 [] (by decide +kernel)⟩

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t135 : PLift (Closed A10 (path 93 4951760157141521099596496894)) :=
  ⟨hybrid_sound A10 31 4 (path 93 4951760157141521099596496894) [] [] (by decide +kernel)⟩

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t147 : PLift (Closed A10 (path 105 20282409603651670423947251286014)) :=
  ⟨hybrid_sound A10 31 4 (path 105 20282409603651670423947251286014) [] [] (by decide +kernel)⟩

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t159 : PLift (Closed A10 (path 117 83076749736557242056487941267521534)) :=
  ⟨hybrid_sound A10 31 3 (path 117 83076749736557242056487941267521534) [] [] (by decide +kernel)⟩

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t171 : PLift (Closed A10 (path 129 340282366920938463463374607431768211454)) :=
  ⟨hybrid_sound A10 31 3 (path 129 340282366920938463463374607431768211454) [] [] (by decide +kernel)⟩

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t183 : PLift (Closed A10 (path 141 1393796574908163946345982392040522594123774)) :=
  ⟨hybrid_sound A10 31 3 (path 141 1393796574908163946345982392040522594123774) [] [] (by decide +kernel)⟩

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t195 : PLift (Closed A10 (path 153 5708990770823839524233143877797980545530986494)) :=
  ⟨hybrid_sound A10 31 2 (path 153 5708990770823839524233143877797980545530986494) [] [] (by decide +kernel)⟩

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t207 : PLift (Closed A10 (path 165 23384026197294446691258957323460528314494920687614)) :=
  ⟨hybrid_sound A10 31 2 (path 165 23384026197294446691258957323460528314494920687614) [] [] (by decide +kernel)⟩

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t219 : PLift (Closed A10 (path 177 95780971304118053647396689196894323976171195136475134)) :=
  ⟨hybrid_sound A10 31 2 (path 177 95780971304118053647396689196894323976171195136475134) [] [] (by decide +kernel)⟩

def hints_t231 : List ℤ := [2087444,10578,206,37,814,34,178,65,16020,239,40,1299,43,280,99,47]

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t231 : PLift (Closed A10 (path 10 638)) :=
  ⟨hybrid_sound A10 31 21 (path 10 638) hints_t231 [] (by decide +kernel)⟩

def hints_t243 : List ℤ := [64455507,104037,814,49,99,4520,92,705,206,85,44,157568,945,56,107,7212,116,1104,35,312,126,63,37]

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t243 : PLift (Closed A10 (path 11 1534)) :=
  ⟨hybrid_sound A10 31 25 (path 11 1534) hints_t243 [] (by decide +kernel)⟩

def hints_t256 : List ℤ := [26488401,48968,537,38,74,2428,65,418,131,57,104037,705,47,86,5676,99,945,280,116,59,35]

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t256 : PLift (Closed A10 (path 8 206)) :=
  ⟨hybrid_sound A10 31 27 (path 8 206) hints_t256 [] (by decide +kernel)⟩

def hints_t268 : List ℤ := [3385513814,866272,3277,116,280,70,18541,216,35,2011,51,473,170,80,44,3993415,5676,179,36,371,83,104038,504,41,61,10579,121,2208,47,705,296,149,86,54,37]

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t268 : PLift (Closed A10 (path 7 114)) :=
  ⟨hybrid_sound A10 31 37 (path 7 114) hints_t268 [] (by decide +kernel)⟩

def hints_t280 : List ℤ := [6868035733,1148105,4050,131,330,80,21548,239,38,2208,54,504,179,83,46,8093133,8167,227,43,473,99,37,196007,705,51,77,18541,163,3639,61,1104,444,216,121,75,50,35]

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t280 : PLift (Closed A10 (path 8 250)) :=
  ⟨hybrid_sound A10 31 40 (path 8 250) hints_t280 [] (by decide +kernel)⟩

def hints_t292 : List ℤ := [14583453123,3993415,7212,196,38,473,103,39,70527,444,37,58,6389,96,1299,36,418,179,92,54,35,5641519,8167,216,41,504,107,40,104038,538,42,65,9279,116,1836,43,574,239,121,70,44]

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t292 : PLift (Closed A10 (path 15 32766)) :=
  ⟨hybrid_sound A10 31 36 (path 15 32766) hints_t292 [] (by decide +kernel)⟩

def hints_t304 : List ℤ := [395696,4050,112,418,107,43,4520,116,473,121,48]

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t304 : PLift (Closed A10 (path 27 134217726)) :=
  ⟨hybrid_sound A10 31 20 (path 27 134217726) hints_t304 [] (by decide +kernel)⟩

def hints_t316 : List ℤ := [6389,266,54,280,58]

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t316 : PLift (Closed A10 (path 39 549755813886)) :=
  ⟨hybrid_sound A10 31 14 (path 39 549755813886) hints_t316 [] (by decide +kernel)⟩

def hints_t328 : List ℤ := [705,61,63]

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t328 : PLift (Closed A10 (path 51 2251799813685246)) :=
  ⟨hybrid_sound A10 31 11 (path 51 2251799813685246) hints_t328 [] (by decide +kernel)⟩

def hints_t340 : List ℤ := [179]

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t340 : PLift (Closed A10 (path 63 9223372036854775806)) :=
  ⟨hybrid_sound A10 31 8 (path 63 9223372036854775806) hints_t340 [] (by decide +kernel)⟩

def hints_t352 : List ℤ := [70]

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t352 : PLift (Closed A10 (path 75 37778931862957161709566)) :=
  ⟨hybrid_sound A10 31 7 (path 75 37778931862957161709566) hints_t352 [] (by decide +kernel)⟩

def hints_t364 : List ℤ := [35]

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t364 : PLift (Closed A10 (path 87 154742504910672534362390526)) :=
  ⟨hybrid_sound A10 31 6 (path 87 154742504910672534362390526) hints_t364 [] (by decide +kernel)⟩

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t376 : PLift (Closed A10 (path 99 633825300114114700748351602686)) :=
  ⟨hybrid_sound A10 31 5 (path 99 633825300114114700748351602686) [] [] (by decide +kernel)⟩

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t388 : PLift (Closed A10 (path 111 2596148429267413814265248164610046)) :=
  ⟨hybrid_sound A10 31 5 (path 111 2596148429267413814265248164610046) [] [] (by decide +kernel)⟩

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t400 : PLift (Closed A10 (path 123 10633823966279326983230456482242756606)) :=
  ⟨hybrid_sound A10 31 4 (path 123 10633823966279326983230456482242756606) [] [] (by decide +kernel)⟩

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t412 : PLift (Closed A10 (path 135 43556142965880123323311949751266331066366)) :=
  ⟨hybrid_sound A10 31 4 (path 135 43556142965880123323311949751266331066366) [] [] (by decide +kernel)⟩

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t424 : PLift (Closed A10 (path 147 178405961588244985132285746181186892047843326)) :=
  ⟨hybrid_sound A10 31 3 (path 147 178405961588244985132285746181186892047843326) [] [] (by decide +kernel)⟩

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t436 : PLift (Closed A10 (path 159 730750818665451459101842416358141509827966271486)) :=
  ⟨hybrid_sound A10 31 3 (path 159 730750818665451459101842416358141509827966271486) [] [] (by decide +kernel)⟩

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t448 : PLift (Closed A10 (path 171 2993155353253689176481146537402947624255349848014846)) :=
  ⟨hybrid_sound A10 31 3 (path 171 2993155353253689176481146537402947624255349848014846) [] [] (by decide +kernel)⟩

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t460 : PLift (Closed A10 (path 183 12259964326927110866866776217202473468949912977468817406)) :=
  ⟨hybrid_sound A10 31 3 (path 183 12259964326927110866866776217202473468949912977468817406) [] [] (by decide +kernel)⟩

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t472 : PLift (Closed A10 (path 195 50216813883093446110686315385661331328818843555712276103166)) :=
  ⟨hybrid_sound A10 31 2 (path 195 50216813883093446110686315385661331328818843555712276103166) [] [] (by decide +kernel)⟩

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t484 : PLift (Closed A10 (path 207 205688069665150755269371147819668813122841983204197482918576126)) :=
  ⟨hybrid_sound A10 31 2 (path 207 205688069665150755269371147819668813122841983204197482918576126) [] [] (by decide +kernel)⟩

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t496 : PLift (Closed A10 (path 219 842498333348457493583344221469363458551160763204392890034487820286)) :=
  ⟨hybrid_sound A10 31 2 (path 219 842498333348457493583344221469363458551160763204392890034487820286) [] [] (by decide +kernel)⟩

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t508 : PLift (Closed A10 (path 231 3450873173395281893717377931138512726225554486085193277581262111899646)) :=
  ⟨hybrid_sound A10 31 2 (path 231 3450873173395281893717377931138512726225554486085193277581262111899646) [] [] (by decide +kernel)⟩

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t520 : PLift (Closed A10 (path 243 14134776518227074636666380005943348126619871175004951664972849610340958206)) :=
  ⟨hybrid_sound A10 31 2 (path 243 14134776518227074636666380005943348126619871175004951664972849610340958206) [] [] (by decide +kernel)⟩

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t532 : PLift (Closed A10 (path 255 57896044618658097711785492504343953926634992332820282019728792003956564819966)) :=
  ⟨hybrid_sound A10 31 2 (path 255 57896044618658097711785492504343953926634992332820282019728792003956564819966) [] [] (by decide +kernel)⟩

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t544 : PLift (Closed A10 (path 267 237142198758023568227473377297792835283496928595231875152809132048206089502588926)) :=
  ⟨hybrid_sound A10 31 2 (path 267 237142198758023568227473377297792835283496928595231875152809132048206089502588926) [] [] (by decide +kernel)⟩

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t556 : PLift (Closed A10 (path 279 971334446112864535459730953411759453321203419526069760625906204869452142602604249086)) :=
  ⟨hybrid_sound A10 31 2 (path 279 971334446112864535459730953411759453321203419526069760625906204869452142602604249086) [] [] (by decide +kernel)⟩

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t568 : PLift (Closed A10 (path 291 3978585891278293137243057985174566720803649206378781739523711815145275976100267004264446)) :=
  ⟨hybrid_sound A10 31 1 (path 291 3978585891278293137243057985174566720803649206378781739523711815145275976100267004264446) [] [] (by decide +kernel)⟩

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t580 : PLift (Closed A10 (path 303 16296287810675888690147565507275025288411747149327490005089123594835050398106693649467179006)) :=
  ⟨hybrid_sound A10 31 1 (path 303 16296287810675888690147565507275025288411747149327490005089123594835050398106693649467179006) [] [] (by decide +kernel)⟩

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t592 : PLift (Closed A10 (path 315 66749594872528440074844428317798503581334516323645399060845050244444366430645017188217565216766)) :=
  ⟨hybrid_sound A10 31 1 (path 315 66749594872528440074844428317798503581334516323645399060845050244444366430645017188217565216766) [] [] (by decide +kernel)⟩

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t604 : PLift (Closed A10 (path 327 273406340597876490546562778389702670669146178861651554553221325801244124899921990402939147127881726)) :=
  ⟨hybrid_sound A10 31 1 (path 327 273406340597876490546562778389702670669146178861651554553221325801244124899921990402939147127881726) [] [] (by decide +kernel)⟩

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t616 : PLift (Closed A10 (path 339 1119872371088902105278721140284222139060822748617324767449994550481895935590080472690438746635803557886)) :=
  ⟨hybrid_sound A10 31 1 (path 339 1119872371088902105278721140284222139060822748617324767449994550481895935590080472690438746635803557886) [] [] (by decide +kernel)⟩

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t628 : PLift (Closed A10 (path 351 4586997231980143023221641790604173881593129978336562247475177678773845752176969616140037106220251373109246)) :=
  ⟨hybrid_sound A10 31 1 (path 351 4586997231980143023221641790604173881593129978336562247475177678773845752176969616140037106220251373109246) [] [] (by decide +kernel)⟩

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t640 : PLift (Closed A10 (path 363 18788340662190665823115844774314696219005460391266558965658327772257672200916867547709591987078149624255479806)) :=
  ⟨hybrid_sound A10 31 1 (path 363 18788340662190665823115844774314696219005460391266558965658327772257672200916867547709591987078149624255479806) [] [] (by decide +kernel)⟩

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t652 : PLift (Closed A10 (path 375 76957043352332967211482500195592995713046365762627825523336510555167425334955489475418488779072100860950445293566)) :=
  ⟨hybrid_sound A10 31 1 (path 375 76957043352332967211482500195592995713046365762627825523336510555167425334955489475418488779072100860950445293566) [] [] (by decide +kernel)⟩

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t664 : PLift (Closed A10 (path 387 315216049571155833698232320801148910440637914163723573343586347233965774171977684891314130039079325126453023922454526)) :=
  ⟨hybrid_sound A10 31 1 (path 387 315216049571155833698232320801148910440637914163723573343586347233965774171977684891314130039079325126453023922454526) [] [] (by decide +kernel)⟩

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t676 : PLift (Closed A10 (path 399 1291124939043454294827959586001505937164852896414611756415329678270323811008420597314822676640068915717951585986373746686)) :=
  ⟨hybrid_sound A10 31 1 (path 399 1291124939043454294827959586001505937164852896414611756415329678270323811008420597314822676640068915717951585986373746686) [] [] (by decide +kernel)⟩

end A144743Vieta

namespace A144743Vieta

def hints_t4 : List ℤ := [4736243887165,104043796,58599,705,43,95,2207,65,349,107,46,660607,1678,85,149,39,34747,251,36,5058,77,1299,34,472,216,116,69,45,513337952,104037,1104,55,136,40,2958,79,417,120,51,3993414,4050,155,33,265,61,196007,613,48,67,25152,178,5676,74,1835,38,757,370,205,125,82,57,42]

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t4 : PLift (Closed A10 (path 6 6)) :=
  ⟨hybrid_sound A10 31 42 (path 6 6) hints_t4 [] (by decide +kernel)⟩

def hints_t16 : List ℤ := [192796268244,17515632,18541,349,57,945,39,178,61,196007,814,54,88,13897,149,2428,51,705,280,136,77,48,40874088,25152,444,69,1104,44,196,65,508852,1299,74,120,33,34747,239,35,5676,79,1538,36,574,265,142,85,55,38]

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t16 : PLift (Closed A10 (path 8 62)) :=
  ⟨hybrid_sound A10 31 36 (path 8 62) hints_t16 [] (by decide +kernel)⟩

def hints_t28 : List ℤ := [527031708714899353,76838158306,3993414,9279,216,39,613,131,48,48967,393,33,54,4050,77,813,265,115,61,36,64455507,25152,472,74,1020,43,178,59,1148104,1835,95,149,38,85390,370,34,46,13897,125,3638,57,1298,573,295,170,107,72,51,37,4736243887165,17515632,29492,417,63,1538,51,279,92,41,104037,657,45,79,6388,103,1104,34,330,136,69,40,6868035732,245697,2207,82,239,65,4520,107,537,142,57,104043796,18540,444,74,704,35,125,43,5641519,3277,149,33,205,48,660606,945,67,85,127593,370,36,44,34747,178,12102,99,5058,61,2428,40,1298,756,472,312,216,155,115,88,69,55,45,37]

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t28 : PLift (Closed A10 (path 5 8)) :=
  ⟨hybrid_sound A10 31 64 (path 5 8) hints_t28 [] (by decide +kernel)⟩

def hints_t40 : List ℤ := [278581250311393,928694555,245697,1678,74,178,49,6388,120,813,216,85,43,2867773,4050,148,279,65,104037,472,39,57,12102,125,2677,50,876,370,187,107,67,45,14583453122,660606,3638,115,330,82,33,10578,170,1104,37,265,99,48,64455507,18540,417,69,756,36,136,46,2087443,2207,111,162,40,196007,537,45,59,34747,196,9279,92,3276,50,1412,704,393,239,155,107,77,57,44,34]

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t40 : PLift (Closed A10 (path 6 26)) :=
  ⟨hybrid_sound A10 31 49 (path 6 26) hints_t40 [] (by decide +kernel)⟩

def hints_t52 : List ℤ := [1403270826604268,6868035732,660606,3276,111,295,74,12102,178,1298,40,312,115,55,17515632,10578,279,50,537,106,38,508851,1104,69,102,48967,265,36,9279,99,2677,47,1020,472,251,148,95,65,46,34,14583453122,866271,4049,125,349,85,33,13897,196,33,1412,42,330,120,57,40874088,16019,370,63,704,34,130,45,1148104,1678,91,136,35,104037,393,36,47,18540,142,5057,67,1835,37,813,417,239,148,99,69,50,38]

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t52 : PLift (Closed A10 (path 10 510)) :=
  ⟨hybrid_sound A10 31 43 (path 10 510) hints_t52 [] (by decide +kernel)⟩

def hints_t64 : List ℤ := [8093132,29492,370,55,1835,53,349,115,52,34747,393,57,2207,59,417,136,60,33]

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t64 : PLift (Closed A10 (path 22 2097150)) :=
  ⟨hybrid_sound A10 31 19 (path 22 2097150) hints_t64 [] (by decide +kernel)⟩

def hints_t76 : List ℤ := [25151,657,36,106,35,704,37,115,38]

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t76 : PLift (Closed A10 (path 34 8589934590)) :=
  ⟨hybrid_sound A10 31 12 (path 34 8589934590) hints_t76 [] (by decide +kernel)⟩

def hints_t88 : List ℤ := [1538,102,106]

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t88 : PLift (Closed A10 (path 46 35184372088830)) :=
  ⟨hybrid_sound A10 31 9 (path 46 35184372088830) hints_t88 [] (by decide +kernel)⟩

def hints_t100 : List ℤ := [295,33,34]

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t100 : PLift (Closed A10 (path 58 144115188075855870)) :=
  ⟨hybrid_sound A10 31 7 (path 58 144115188075855870) hints_t100 [] (by decide +kernel)⟩

def hints_t112 : List ℤ := [98]

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t112 : PLift (Closed A10 (path 70 590295810358705651710)) :=
  ⟨hybrid_sound A10 31 6 (path 70 590295810358705651710) hints_t112 [] (by decide +kernel)⟩

def hints_t124 : List ℤ := [45]

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t124 : PLift (Closed A10 (path 82 2417851639229258349412350)) :=
  ⟨hybrid_sound A10 31 5 (path 82 2417851639229258349412350) hints_t124 [] (by decide +kernel)⟩

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t136 : PLift (Closed A10 (path 94 9903520314283042199192993790)) :=
  ⟨hybrid_sound A10 31 4 (path 94 9903520314283042199192993790) [] [] (by decide +kernel)⟩

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t148 : PLift (Closed A10 (path 106 40564819207303340847894502572030)) :=
  ⟨hybrid_sound A10 31 3 (path 106 40564819207303340847894502572030) [] [] (by decide +kernel)⟩

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t160 : PLift (Closed A10 (path 118 166153499473114484112975882535043070)) :=
  ⟨hybrid_sound A10 31 3 (path 118 166153499473114484112975882535043070) [] [] (by decide +kernel)⟩

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t172 : PLift (Closed A10 (path 130 680564733841876926926749214863536422910)) :=
  ⟨hybrid_sound A10 31 3 (path 130 680564733841876926926749214863536422910) [] [] (by decide +kernel)⟩

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t184 : PLift (Closed A10 (path 142 2787593149816327892691964784081045188247550)) :=
  ⟨hybrid_sound A10 31 2 (path 142 2787593149816327892691964784081045188247550) [] [] (by decide +kernel)⟩

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t196 : PLift (Closed A10 (path 154 11417981541647679048466287755595961091061972990)) :=
  ⟨hybrid_sound A10 31 2 (path 154 11417981541647679048466287755595961091061972990) [] [] (by decide +kernel)⟩

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t208 : PLift (Closed A10 (path 166 46768052394588893382517914646921056628989841375230)) :=
  ⟨hybrid_sound A10 31 2 (path 166 46768052394588893382517914646921056628989841375230) [] [] (by decide +kernel)⟩

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t220 : PLift (Closed A10 (path 178 191561942608236107294793378393788647952342390272950270)) :=
  ⟨hybrid_sound A10 31 2 (path 178 191561942608236107294793378393788647952342390272950270) [] [] (by decide +kernel)⟩

def hints_t232 : List ℤ := [76838158307,395696,3638,107,371,95,39,5058,121,537,137,54,6868035733,104037,1538,63,196,57,2011,70,265,77,33,928694555,34748,757,41,116,38,945,44,149,48,172233412,13898,418,74,504,92,40874088,6388,252,51,295,61,11802144,3277,163,37,187,43,3993415,1835,111,126,1538870,1104,80,89,660607,705,59,65,310480,473,45,49,157569,330,36,39,85391,239,48968,178,29493,137,18541,107,12103,86,8167,70,5676,57,4050,48,2959,41,2207,35,1679,1299,1021,814,657,537,444,371,312,265,227,196,170,149,131,116,103,92,83,74,67,61,56,51,47,43,40,37,34]

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t232 : PLift (Closed A10 (path 10 639)) :=
  ⟨hybrid_sound A10 31 161 (path 10 639) hints_t232 [] (by decide +kernel)⟩

def hints_t244 : List ℤ := [11802144,34747,417,61,2011,57,370,120,54,48968,472,36,65,2958,69,537,170,74,40]

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t244 : PLift (Closed A10 (path 12 3070)) :=
  ⟨hybrid_sound A10 31 23 (path 12 3070) hints_t244 [] (by decide +kernel)⟩

def hints_t257 : List ℤ := [517862541349,1538870,8167,178,33,657,149,56,13898,216,37,1197,41,265,96,45,14583453123,196007,2207,80,252,70,3277,92,393,107,44,928694555,41142,814,43,121,39,1104,48,170,54,104043796,12103,371,67,473,89,17515633,4520,196,42,239,53,3993415,2011,116,137,34,1148105,1021,74,86,395696,574,51,57,157569,350,37,41,70527,227,34748,156,18541,111,10579,83,6388,63,4050,50,2677,40,1836,1299,945,705,537,418,330,265,216,178,149,126,107,92,80,70,61,54,48,43,39,35]

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t257 : PLift (Closed A10 (path 8 207)) :=
  ⟨hybrid_sound A10 31 125 (path 8 207) hints_t257 [] (by decide +kernel)⟩

def hints_t269 : List ℤ := [16448263698831,17515633,34748,444,33,65,1836,56,330,107,48,85391,614,43,77,5058,92,876,265,111,58,34,76838158307,660607,4520,126,418,103,41,8167,156,814,33,196,74,37,1739753386,70527,1104,53,149,46,1679,61,239,72,104043796,13898,393,70,537,99,35,11802144,4050,179,39,227,51,2087444,1538,96,116,508852,705,58,67,157569,371,38,43,58600,216,25152,137,12103,92,6388,65,3639,48,2208,37,1412,945,657,473,350,265,206,163,131,107,89,75,63,54,47,41,36]

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t269 : PLift (Closed A10 (path 7 115)) :=
  ⟨hybrid_sound A10 31 103 (path 7 115) hints_t269 [] (by decide +kernel)⟩

def hints_t281 : List ℤ := [4736243887165,11802144,25152,371,58,1412,48,265,89,41,70527,537,40,70,4520,86,814,252,107,56,33,14583453123,310480,2678,92,280,75,5058,116,574,149,59,292988868,29493,614,37,96,945,43,156,51,17515633,5676,216,44,296,63,2087444,1679,99,126,33,395696,657,54,65,104038,312,33,39,34748,171,13898,103,6389,67,3277,47,1836,34,1104,705,473,330,239,179,137,107,86,70,58,48,41,35]

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t281 : PLift (Closed A10 (path 8 251)) :=
  ⟨hybrid_sound A10 31 87 (path 8 251) hints_t281 [] (by decide +kernel)⟩

def hints_t293 : List ℤ := [3385513814,1538870,4050,137,312,75,34748,296,43,3639,70,814,280,126,68,41,2087444,4520,149,331,77,48968,350,48,5058,83,1105,33,371,163,86,51,33]

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t293 : PLift (Closed A10 (path 16 65534)) :=
  ⟨hybrid_sound A10 31 34 (path 16 65534) hints_t293 [] (by decide +kernel)⟩

def hints_t305 : List ℤ := [245697,2959,92,331,89,37,3277,96,371,99,41]

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t305 : PLift (Closed A10 (path 28 268435454)) :=
  ⟨hybrid_sound A10 31 19 (path 28 268435454) hints_t305 [] (by decide +kernel)⟩

def hints_t317 : List ℤ := [5058,228,48,239,51]

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t317 : PLift (Closed A10 (path 40 1099511627774)) :=
  ⟨hybrid_sound A10 31 14 (path 40 1099511627774) hints_t317 [] (by decide +kernel)⟩

def hints_t329 : List ℤ := [614,56,58]

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t329 : PLift (Closed A10 (path 52 4503599627370494)) :=
  ⟨hybrid_sound A10 31 10 (path 52 4503599627370494) hints_t329 [] (by decide +kernel)⟩

def hints_t341 : List ℤ := [163]

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t341 : PLift (Closed A10 (path 64 18446744073709551614)) :=
  ⟨hybrid_sound A10 31 8 (path 64 18446744073709551614) hints_t341 [] (by decide +kernel)⟩

def hints_t353 : List ℤ := [65]

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t353 : PLift (Closed A10 (path 76 75557863725914323419134)) :=
  ⟨hybrid_sound A10 31 7 (path 76 75557863725914323419134) hints_t353 [] (by decide +kernel)⟩

def hints_t365 : List ℤ := [34]

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t365 : PLift (Closed A10 (path 88 309485009821345068724781054)) :=
  ⟨hybrid_sound A10 31 6 (path 88 309485009821345068724781054) hints_t365 [] (by decide +kernel)⟩

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t377 : PLift (Closed A10 (path 100 1267650600228229401496703205374)) :=
  ⟨hybrid_sound A10 31 5 (path 100 1267650600228229401496703205374) [] [] (by decide +kernel)⟩

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t389 : PLift (Closed A10 (path 112 5192296858534827628530496329220094)) :=
  ⟨hybrid_sound A10 31 5 (path 112 5192296858534827628530496329220094) [] [] (by decide +kernel)⟩

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t401 : PLift (Closed A10 (path 124 21267647932558653966460912964485513214)) :=
  ⟨hybrid_sound A10 31 4 (path 124 21267647932558653966460912964485513214) [] [] (by decide +kernel)⟩

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t413 : PLift (Closed A10 (path 136 87112285931760246646623899502532662132734)) :=
  ⟨hybrid_sound A10 31 4 (path 136 87112285931760246646623899502532662132734) [] [] (by decide +kernel)⟩

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t425 : PLift (Closed A10 (path 148 356811923176489970264571492362373784095686654)) :=
  ⟨hybrid_sound A10 31 3 (path 148 356811923176489970264571492362373784095686654) [] [] (by decide +kernel)⟩

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t437 : PLift (Closed A10 (path 160 1461501637330902918203684832716283019655932542974)) :=
  ⟨hybrid_sound A10 31 3 (path 160 1461501637330902918203684832716283019655932542974) [] [] (by decide +kernel)⟩

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t449 : PLift (Closed A10 (path 172 5986310706507378352962293074805895248510699696029694)) :=
  ⟨hybrid_sound A10 31 3 (path 172 5986310706507378352962293074805895248510699696029694) [] [] (by decide +kernel)⟩

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t461 : PLift (Closed A10 (path 184 24519928653854221733733552434404946937899825954937634814)) :=
  ⟨hybrid_sound A10 31 3 (path 184 24519928653854221733733552434404946937899825954937634814) [] [] (by decide +kernel)⟩

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t473 : PLift (Closed A10 (path 196 100433627766186892221372630771322662657637687111424552206334)) :=
  ⟨hybrid_sound A10 31 2 (path 196 100433627766186892221372630771322662657637687111424552206334) [] [] (by decide +kernel)⟩

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t485 : PLift (Closed A10 (path 208 411376139330301510538742295639337626245683966408394965837152254)) :=
  ⟨hybrid_sound A10 31 2 (path 208 411376139330301510538742295639337626245683966408394965837152254) [] [] (by decide +kernel)⟩

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t497 : PLift (Closed A10 (path 220 1684996666696914987166688442938726917102321526408785780068975640574)) :=
  ⟨hybrid_sound A10 31 2 (path 220 1684996666696914987166688442938726917102321526408785780068975640574) [] [] (by decide +kernel)⟩

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t509 : PLift (Closed A10 (path 232 6901746346790563787434755862277025452451108972170386555162524223799294)) :=
  ⟨hybrid_sound A10 31 2 (path 232 6901746346790563787434755862277025452451108972170386555162524223799294) [] [] (by decide +kernel)⟩

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t521 : PLift (Closed A10 (path 244 28269553036454149273332760011886696253239742350009903329945699220681916414)) :=
  ⟨hybrid_sound A10 31 2 (path 244 28269553036454149273332760011886696253239742350009903329945699220681916414) [] [] (by decide +kernel)⟩

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t533 : PLift (Closed A10 (path 256 115792089237316195423570985008687907853269984665640564039457584007913129639934)) :=
  ⟨hybrid_sound A10 31 2 (path 256 115792089237316195423570985008687907853269984665640564039457584007913129639934) [] [] (by decide +kernel)⟩

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t545 : PLift (Closed A10 (path 268 474284397516047136454946754595585670566993857190463750305618264096412179005177854)) :=
  ⟨hybrid_sound A10 31 2 (path 268 474284397516047136454946754595585670566993857190463750305618264096412179005177854) [] [] (by decide +kernel)⟩

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t557 : PLift (Closed A10 (path 280 1942668892225729070919461906823518906642406839052139521251812409738904285205208498174)) :=
  ⟨hybrid_sound A10 31 2 (path 280 1942668892225729070919461906823518906642406839052139521251812409738904285205208498174) [] [] (by decide +kernel)⟩

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t569 : PLift (Closed A10 (path 292 7957171782556586274486115970349133441607298412757563479047423630290551952200534008528894)) :=
  ⟨hybrid_sound A10 31 1 (path 292 7957171782556586274486115970349133441607298412757563479047423630290551952200534008528894) [] [] (by decide +kernel)⟩

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t581 : PLift (Closed A10 (path 304 32592575621351777380295131014550050576823494298654980010178247189670100796213387298934358014)) :=
  ⟨hybrid_sound A10 31 1 (path 304 32592575621351777380295131014550050576823494298654980010178247189670100796213387298934358014) [] [] (by decide +kernel)⟩

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t593 : PLift (Closed A10 (path 316 133499189745056880149688856635597007162669032647290798121690100488888732861290034376435130433534)) :=
  ⟨hybrid_sound A10 31 1 (path 316 133499189745056880149688856635597007162669032647290798121690100488888732861290034376435130433534) [] [] (by decide +kernel)⟩

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t605 : PLift (Closed A10 (path 328 546812681195752981093125556779405341338292357723303109106442651602488249799843980805878294255763454)) :=
  ⟨hybrid_sound A10 31 1 (path 328 546812681195752981093125556779405341338292357723303109106442651602488249799843980805878294255763454) [] [] (by decide +kernel)⟩

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t617 : PLift (Closed A10 (path 340 2239744742177804210557442280568444278121645497234649534899989100963791871180160945380877493271607115774)) :=
  ⟨hybrid_sound A10 31 1 (path 340 2239744742177804210557442280568444278121645497234649534899989100963791871180160945380877493271607115774) [] [] (by decide +kernel)⟩

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t629 : PLift (Closed A10 (path 352 9173994463960286046443283581208347763186259956673124494950355357547691504353939232280074212440502746218494)) :=
  ⟨hybrid_sound A10 31 1 (path 352 9173994463960286046443283581208347763186259956673124494950355357547691504353939232280074212440502746218494) [] [] (by decide +kernel)⟩

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t641 : PLift (Closed A10 (path 364 37576681324381331646231689548629392438010920782533117931316655544515344401833735095419183974156299248510959614)) :=
  ⟨hybrid_sound A10 31 1 (path 364 37576681324381331646231689548629392438010920782533117931316655544515344401833735095419183974156299248510959614) [] [] (by decide +kernel)⟩

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t653 : PLift (Closed A10 (path 376 153914086704665934422965000391185991426092731525255651046673021110334850669910978950836977558144201721900890587134)) :=
  ⟨hybrid_sound A10 31 1 (path 376 153914086704665934422965000391185991426092731525255651046673021110334850669910978950836977558144201721900890587134) [] [] (by decide +kernel)⟩

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t665 : PLift (Closed A10 (path 388 630432099142311667396464641602297820881275828327447146687172694467931548343955369782628260078158650252906047844909054)) :=
  ⟨hybrid_sound A10 31 1 (path 388 630432099142311667396464641602297820881275828327447146687172694467931548343955369782628260078158650252906047844909054) [] [] (by decide +kernel)⟩

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t677 : PLift (Closed A10 (path 400 2582249878086908589655919172003011874329705792829223512830659356540647622016841194629645353280137831435903171972747493374)) :=
  ⟨hybrid_sound A10 31 1 (path 400 2582249878086908589655919172003011874329705792829223512830659356540647622016841194629645353280137831435903171972747493374) [] [] (by decide +kernel)⟩

end A144743Vieta

namespace A144743Vieta

def hints_t5 : List ℤ := [14583453122,2867774,6388,178,35,444,99,37,48967,370,51,4520,79,945,312,136,72,43,8093132,9279,239,44,537,111,40,157568,657,48,74,13897,142,2677,52,813,330,162,92,57,38]

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t5 : PLift (Closed A10 (path 7 14)) :=
  ⟨hybrid_sound A10 31 32 (path 7 14) hints_t5 [] (by decide +kernel)⟩

def hints_t17 : List ℤ := [6868035732,2087443,5058,155,370,85,33,41142,330,47,4050,74,876,295,131,69,42,3993414,6388,187,36,417,92,35,85391,472,38,59,8167,107,1678,41,537,227,116,67,43]

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t17 : PLift (Closed A10 (path 9 126)) :=
  ⟨hybrid_sound A10 31 31 (path 9 126) hints_t17 [] (by decide +kernel)⟩

def hints_t29 : List ℤ := [1500856901025,40874088,34747,503,34,74,1538,52,265,85,38,310479,1104,65,111,18540,178,2958,57,813,312,149,82,51,34,292988868,70527,876,48,115,35,2207,67,330,99,43,2867773,3277,136,227,54,157568,537,44,61,21547,162,5058,69,1678,36,704,349,196,120,79,55,40]

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t29 : PLift (Closed A10 (path 6 18)) :=
  ⟨hybrid_sound A10 31 40 (path 6 18) hints_t29 [] (by decide +kernel)⟩

def hints_t41 : List ℤ := [32560423792,3993414,8167,205,38,537,115,43,58599,417,34,55,5058,85,1020,330,142,74,44,17515632,13897,312,54,704,34,136,48,310479,945,61,95,25152,196,4519,69,1298,33,503,239,131,79,52,36]

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t41 : PLift (Closed A10 (path 7 54)) :=
  ⟨hybrid_sound A10 31 34 (path 7 54) hints_t41 [] (by decide +kernel)⟩

def hints_t53 : List ℤ := [63653492364945,928694554,196006,1538,69,170,47,5057,106,657,178,71,36,3993414,4519,162,33,295,67,157568,573,45,65,18540,155,4049,62,1298,537,265,148,91,61,42,1739753386,245697,1835,76,195,53,5676,115,704,186,74,37,8093132,6388,205,40,370,79,310479,813,57,82,34747,216,7211,85,2207,42,876,417,227,136,88,61,44,33]

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t53 : PLift (Closed A10 (path 11 1022)) :=
  ⟨hybrid_sound A10 31 39 (path 11 1022) hints_t53 [] (by decide +kernel)⟩

def hints_t65 : List ℤ := [3993414,18540,279,45,1298,44,265,91,42,21547,295,46,1538,47,312,106,49]

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t65 : PLift (Closed A10 (path 23 4194302)) :=
  ⟨hybrid_sound A10 31 18 (path 23 4194302) hints_t65 [] (by decide +kernel)⟩

def hints_t77 : List ℤ := [18540,537,91,573,33,98,33]

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t77 : PLift (Closed A10 (path 35 17179869182)) :=
  ⟨hybrid_sound A10 31 12 (path 35 17179869182) hints_t77 [] (by decide +kernel)⟩

def hints_t89 : List ℤ := [1298,91,95]

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t89 : PLift (Closed A10 (path 47 70368744177662)) :=
  ⟨hybrid_sound A10 31 9 (path 47 70368744177662) hints_t89 [] (by decide +kernel)⟩

def hints_t101 : List ℤ := [265]

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t101 : PLift (Closed A10 (path 59 288230376151711742)) :=
  ⟨hybrid_sound A10 31 7 (path 59 288230376151711742) hints_t101 [] (by decide +kernel)⟩

def hints_t113 : List ℤ := [91]

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t113 : PLift (Closed A10 (path 71 1180591620717411303422)) :=
  ⟨hybrid_sound A10 31 5 (path 71 1180591620717411303422) hints_t113 [] (by decide +kernel)⟩

def hints_t125 : List ℤ := [42]

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t125 : PLift (Closed A10 (path 83 4835703278458516698824702)) :=
  ⟨hybrid_sound A10 31 5 (path 83 4835703278458516698824702) hints_t125 [] (by decide +kernel)⟩

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t137 : PLift (Closed A10 (path 95 19807040628566084398385987582)) :=
  ⟨hybrid_sound A10 31 4 (path 95 19807040628566084398385987582) [] [] (by decide +kernel)⟩

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t149 : PLift (Closed A10 (path 107 81129638414606681695789005144062)) :=
  ⟨hybrid_sound A10 31 3 (path 107 81129638414606681695789005144062) [] [] (by decide +kernel)⟩

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t161 : PLift (Closed A10 (path 119 332306998946228968225951765070086142)) :=
  ⟨hybrid_sound A10 31 3 (path 119 332306998946228968225951765070086142) [] [] (by decide +kernel)⟩

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t173 : PLift (Closed A10 (path 131 1361129467683753853853498429727072845822)) :=
  ⟨hybrid_sound A10 31 3 (path 131 1361129467683753853853498429727072845822) [] [] (by decide +kernel)⟩

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t185 : PLift (Closed A10 (path 143 5575186299632655785383929568162090376495102)) :=
  ⟨hybrid_sound A10 31 2 (path 143 5575186299632655785383929568162090376495102) [] [] (by decide +kernel)⟩

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t197 : PLift (Closed A10 (path 155 22835963083295358096932575511191922182123945982)) :=
  ⟨hybrid_sound A10 31 2 (path 155 22835963083295358096932575511191922182123945982) [] [] (by decide +kernel)⟩

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t209 : PLift (Closed A10 (path 167 93536104789177786765035829293842113257979682750462)) :=
  ⟨hybrid_sound A10 31 2 (path 167 93536104789177786765035829293842113257979682750462) [] [] (by decide +kernel)⟩

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t221 : PLift (Closed A10 (path 179 383123885216472214589586756787577295904684780545900542)) :=
  ⟨hybrid_sound A10 31 2 (path 179 383123885216472214589586756787577295904684780545900542) [] [] (by decide +kernel)⟩

def hints_t233 : List ℤ := [59328697160801685,14583453123,1538869,5058,149,393,92,36,25152,265,41,2428,57,537,187,85,47,17515633,12103,295,52,614,121,43,395696,1021,65,99,34747,227,33,6388,82,1835,40,705,330,178,107,69,48,35,1500856901025,8093133,18541,312,51,1104,42,216,74,35,58600,472,37,63,4050,80,757,239,103,54,3385513814,157568,1679,69,196,56,3277,89,417,116,48,64455507,13897,370,65,574,107,38,3993415,2677,131,178,43,508852,814,61,77,104037,330,34,41,29493,163,10578,92,4520,57,2207,39,1197,705,444,295,206,149,111,85,67,54,44,37]

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t233 : PLift (Closed A10 (path 5 20)) :=
  ⟨hybrid_sound A10 31 69 (path 5 20) hints_t233 [] (by decide +kernel)⟩

def hints_t245 : List ℤ := [2867774,13897,239,41,1021,38,216,77,37,18541,265,43,1412,45,295,103,48]

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t245 : PLift (Closed A10 (path 13 6142)) :=
  ⟨hybrid_sound A10 31 21 (path 13 6142) hints_t245 [] (by decide +kernel)⟩

def hints_t258 : List ℤ := [517862541349,11802144,18541,330,54,1021,41,196,67,104037,614,44,74,7212,107,1299,37,393,163,83,48,292988868,58600,814,45,111,35,1835,61,280,86,38,3993415,3638,149,239,56,245697,657,51,70,34748,206,8167,89,2677,47,1104,537,295,178,116,80,57,43,33]

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t258 : PLift (Closed A10 (path 6 52)) :=
  ⟨hybrid_sound A10 31 50 (path 6 52) hints_t258 [] (by decide +kernel)⟩

def hints_t270 : List ℤ := [278581250311394,928694555,245697,1679,74,178,50,6388,121,814,216,86,43,2867774,4050,149,280,65,104038,473,40,58,12103,126,2677,51,876,371,187,107,67,46,33,14583453123,660607,3639,116,330,83,33,10579,170,1104,38,265,99,48,64455508,18541,418,70,757,37,137,47,2087444,2208,111,163,41,196007,537,46,59,34748,196,9279,92,3277,51,1412,705,393,239,156,107,77,58,44,35]

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t270 : PLift (Closed A10 (path 6 58)) :=
  ⟨hybrid_sound A10 31 58 (path 6 58) hints_t270 [] (by decide +kernel)⟩

def hints_t282 : List ℤ := [63653492364946,172233412,104038,945,53,116,35,3639,86,537,156,65,34,660607,1836,89,163,43,29493,239,36,4050,70,1021,371,171,92,56,37,14583453123,508852,3277,107,312,80,33,8167,149,877,33,216,83,41,104043796,21548,473,77,814,39,143,48,3993415,2959,137,196,47,395696,757,58,75,70527,280,37,18541,131,6389,72,2678,44,1299,705,418,266,179,126,92,70,54,43,35]

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t282 : PLift (Closed A10 (path 8 252)) :=
  ⟨hybrid_sound A10 31 67 (path 8 252) hints_t282 [] (by decide +kernel)⟩

def hints_t294 : List ℤ := [928694555,660607,2429,99,216,56,18541,206,33,2208,53,538,196,92,51,866272,2678,107,228,58,25152,239,37,2959,61,705,252,116,63,39]

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t294 : PLift (Closed A10 (path 17 131070)) :=
  ⟨hybrid_sound A10 31 32 (path 17 131070) hints_t294 [] (by decide +kernel)⟩

def hints_t306 : List ℤ := [157569,2208,77,266,75,2429,80,296,83,35]

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t306 : PLift (Closed A10 (path 29 536870910)) :=
  ⟨hybrid_sound A10 31 19 (path 29 536870910) hints_t306 [] (by decide +kernel)⟩

def hints_t318 : List ℤ := [4050,196,43,206,46]

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t318 : PLift (Closed A10 (path 41 2199023255550)) :=
  ⟨hybrid_sound A10 31 13 (path 41 2199023255550) hints_t318 [] (by decide +kernel)⟩

def hints_t330 : List ℤ := [538,51,53]

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t330 : PLift (Closed A10 (path 53 9007199254740990)) :=
  ⟨hybrid_sound A10 31 10 (path 53 9007199254740990) hints_t330 [] (by decide +kernel)⟩

def hints_t342 : List ℤ := [149]

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t342 : PLift (Closed A10 (path 65 36893488147419103230)) :=
  ⟨hybrid_sound A10 31 8 (path 65 36893488147419103230) hints_t342 [] (by decide +kernel)⟩

def hints_t354 : List ℤ := [61]

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t354 : PLift (Closed A10 (path 77 151115727451828646838270)) :=
  ⟨hybrid_sound A10 31 7 (path 77 151115727451828646838270) hints_t354 [] (by decide +kernel)⟩

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t366 : PLift (Closed A10 (path 89 618970019642690137449562110)) :=
  ⟨hybrid_sound A10 31 6 (path 89 618970019642690137449562110) [] [] (by decide +kernel)⟩

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t378 : PLift (Closed A10 (path 101 2535301200456458802993406410750)) :=
  ⟨hybrid_sound A10 31 5 (path 101 2535301200456458802993406410750) [] [] (by decide +kernel)⟩

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t390 : PLift (Closed A10 (path 113 10384593717069655257060992658440190)) :=
  ⟨hybrid_sound A10 31 4 (path 113 10384593717069655257060992658440190) [] [] (by decide +kernel)⟩

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t402 : PLift (Closed A10 (path 125 42535295865117307932921825928971026430)) :=
  ⟨hybrid_sound A10 31 4 (path 125 42535295865117307932921825928971026430) [] [] (by decide +kernel)⟩

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t414 : PLift (Closed A10 (path 137 174224571863520493293247799005065324265470)) :=
  ⟨hybrid_sound A10 31 4 (path 137 174224571863520493293247799005065324265470) [] [] (by decide +kernel)⟩

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t426 : PLift (Closed A10 (path 149 713623846352979940529142984724747568191373310)) :=
  ⟨hybrid_sound A10 31 3 (path 149 713623846352979940529142984724747568191373310) [] [] (by decide +kernel)⟩

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t438 : PLift (Closed A10 (path 161 2923003274661805836407369665432566039311865085950)) :=
  ⟨hybrid_sound A10 31 3 (path 161 2923003274661805836407369665432566039311865085950) [] [] (by decide +kernel)⟩

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t450 : PLift (Closed A10 (path 173 11972621413014756705924586149611790497021399392059390)) :=
  ⟨hybrid_sound A10 31 3 (path 173 11972621413014756705924586149611790497021399392059390) [] [] (by decide +kernel)⟩

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t462 : PLift (Closed A10 (path 185 49039857307708443467467104868809893875799651909875269630)) :=
  ⟨hybrid_sound A10 31 3 (path 185 49039857307708443467467104868809893875799651909875269630) [] [] (by decide +kernel)⟩

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t474 : PLift (Closed A10 (path 197 200867255532373784442745261542645325315275374222849104412670)) :=
  ⟨hybrid_sound A10 31 2 (path 197 200867255532373784442745261542645325315275374222849104412670) [] [] (by decide +kernel)⟩

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t486 : PLift (Closed A10 (path 209 822752278660603021077484591278675252491367932816789931674304510)) :=
  ⟨hybrid_sound A10 31 2 (path 209 822752278660603021077484591278675252491367932816789931674304510) [] [] (by decide +kernel)⟩

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t498 : PLift (Closed A10 (path 221 3369993333393829974333376885877453834204643052817571560137951281150)) :=
  ⟨hybrid_sound A10 31 2 (path 221 3369993333393829974333376885877453834204643052817571560137951281150) [] [] (by decide +kernel)⟩

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t510 : PLift (Closed A10 (path 233 13803492693581127574869511724554050904902217944340773110325048447598590)) :=
  ⟨hybrid_sound A10 31 2 (path 233 13803492693581127574869511724554050904902217944340773110325048447598590) [] [] (by decide +kernel)⟩

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t522 : PLift (Closed A10 (path 245 56539106072908298546665520023773392506479484700019806659891398441363832830)) :=
  ⟨hybrid_sound A10 31 2 (path 245 56539106072908298546665520023773392506479484700019806659891398441363832830) [] [] (by decide +kernel)⟩

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t534 : PLift (Closed A10 (path 257 231584178474632390847141970017375815706539969331281128078915168015826259279870)) :=
  ⟨hybrid_sound A10 31 2 (path 257 231584178474632390847141970017375815706539969331281128078915168015826259279870) [] [] (by decide +kernel)⟩

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t546 : PLift (Closed A10 (path 269 948568795032094272909893509191171341133987714380927500611236528192824358010355710)) :=
  ⟨hybrid_sound A10 31 2 (path 269 948568795032094272909893509191171341133987714380927500611236528192824358010355710) [] [] (by decide +kernel)⟩

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t558 : PLift (Closed A10 (path 281 3885337784451458141838923813647037813284813678104279042503624819477808570410416996350)) :=
  ⟨hybrid_sound A10 31 2 (path 281 3885337784451458141838923813647037813284813678104279042503624819477808570410416996350) [] [] (by decide +kernel)⟩

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t570 : PLift (Closed A10 (path 293 15914343565113172548972231940698266883214596825515126958094847260581103904401068017057790)) :=
  ⟨hybrid_sound A10 31 1 (path 293 15914343565113172548972231940698266883214596825515126958094847260581103904401068017057790) [] [] (by decide +kernel)⟩

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t582 : PLift (Closed A10 (path 305 65185151242703554760590262029100101153646988597309960020356494379340201592426774597868716030)) :=
  ⟨hybrid_sound A10 31 1 (path 305 65185151242703554760590262029100101153646988597309960020356494379340201592426774597868716030) [] [] (by decide +kernel)⟩

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t594 : PLift (Closed A10 (path 317 266998379490113760299377713271194014325338065294581596243380200977777465722580068752870260867070)) :=
  ⟨hybrid_sound A10 31 1 (path 317 266998379490113760299377713271194014325338065294581596243380200977777465722580068752870260867070) [] [] (by decide +kernel)⟩

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t606 : PLift (Closed A10 (path 329 1093625362391505962186251113558810682676584715446606218212885303204976499599687961611756588511526910)) :=
  ⟨hybrid_sound A10 31 1 (path 329 1093625362391505962186251113558810682676584715446606218212885303204976499599687961611756588511526910) [] [] (by decide +kernel)⟩

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t618 : PLift (Closed A10 (path 341 4479489484355608421114884561136888556243290994469299069799978201927583742360321890761754986543214231550)) :=
  ⟨hybrid_sound A10 31 1 (path 341 4479489484355608421114884561136888556243290994469299069799978201927583742360321890761754986543214231550) [] [] (by decide +kernel)⟩

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t630 : PLift (Closed A10 (path 353 18347988927920572092886567162416695526372519913346248989900710715095383008707878464560148424881005492436990)) :=
  ⟨hybrid_sound A10 31 1 (path 353 18347988927920572092886567162416695526372519913346248989900710715095383008707878464560148424881005492436990) [] [] (by decide +kernel)⟩

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t642 : PLift (Closed A10 (path 365 75153362648762663292463379097258784876021841565066235862633311089030688803667470190838367948312598497021919230)) :=
  ⟨hybrid_sound A10 31 1 (path 365 75153362648762663292463379097258784876021841565066235862633311089030688803667470190838367948312598497021919230) [] [] (by decide +kernel)⟩

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t654 : PLift (Closed A10 (path 377 307828173409331868845930000782371982852185463050511302093346042220669701339821957901673955116288403443801781174270)) :=
  ⟨hybrid_sound A10 31 1 (path 377 307828173409331868845930000782371982852185463050511302093346042220669701339821957901673955116288403443801781174270) [] [] (by decide +kernel)⟩

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t666 : PLift (Closed A10 (path 389 1260864198284623334792929283204595641762551656654894293374345388935863096687910739565256520156317300505812095689818110)) :=
  ⟨hybrid_sound A10 31 1 (path 389 1260864198284623334792929283204595641762551656654894293374345388935863096687910739565256520156317300505812095689818110) [] [] (by decide +kernel)⟩

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t678 : PLift (Closed A10 (path 400 2582249878086908589655919172003011874329705792829223512830659356540647622016841194629645353280137831435903171972747493375)) :=
  ⟨hybrid_sound A10 31 166 (path 400 2582249878086908589655919172003011874329705792829223512830659356540647622016841194629645353280137831435903171972747493375) [] [] (by decide +kernel)⟩

end A144743Vieta

namespace A144743Vieta

def hints_t6 : List ℤ := [292988868,245697,1412,69,149,42,8167,131,1104,35,295,116,57,33,508852,1835,85,170,45,18540,196,2428,54,613,227,107,59,36]

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t6 : PLift (Closed A10 (path 8 30)) :=
  ⟨hybrid_sound A10 31 27 (path 8 30) hints_t6 [] (by decide +kernel)⟩

def hints_t18 : List ℤ := [513337952,395696,1835,82,178,48,12102,163,1538,43,393,149,72,41,660607,2207,95,196,51,21548,216,34,2677,57,657,239,111,61,37]

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t18 : PLift (Closed A10 (path 10 254)) :=
  ⟨hybrid_sound A10 31 28 (path 10 254) hints_t18 [] (by decide +kernel)⟩

def hints_t30 : List ℤ := [1739753386,660606,2677,103,239,61,16020,196,1835,48,444,162,77,43,2087443,4050,142,295,69,58599,370,33,49,6388,92,1412,36,472,205,107,63,40]

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t30 : PLift (Closed A10 (path 7 38)) :=
  ⟨hybrid_sound A10 31 29 (path 7 38) hints_t30 [] (by decide +kernel)⟩

def hints_t42 : List ℤ := [1403270826604268,172233412,157568,1104,59,125,36,5676,107,813,227,92,46,395696,1538,77,148,40,16020,178,2207,50,573,216,103,57,35,4736243887165,5641519,18540,295,48,1196,43,239,82,38,34747,370,54,2428,61,472,155,69,37,76838158306,508852,4050,115,393,99,39,6388,136,657,162,63,3385513813,85390,1298,57,170,51,1835,65,251,74,292988868,21547,537,33,88,704,36,120,40,40874088,7211,265,52,330,67,8093132,2958,149,34,178,41,2087443,1412,92,107,660606,756,61,69,245697,444,43,48,104037,279,34,48967,187,25152,131,13897,95,8167,71,5058,55,3277,44,2207,35,1538,1104,813,613,472,370,295,239,196,162,136,115,99,85,74,65,57,51,45,40,36,33]

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t42 : PLift (Closed A10 (path 7 55)) :=
  ⟨hybrid_sound A10 31 109 (path 7 55) hints_t42 [] (by decide +kernel)⟩

def hints_t54 : List ℤ := [4736243887165,172233412,70526,813,46,106,33,2428,69,370,111,47,1148104,2207,102,178,45,58599,330,44,8166,99,2010,42,704,312,162,95,61,41,292988868,85390,945,50,120,36,2677,74,393,115,49,2087443,2958,125,216,52,104037,443,38,53,13897,130,3276,55,1104,472,238,136,85,57,40]

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t54 : PLift (Closed A10 (path 12 2046)) :=
  ⟨hybrid_sound A10 31 35 (path 12 2046) hints_t54 [] (by decide +kernel)⟩

def hints_t66 : List ℤ := [2087443,12102,216,37,944,36,205,74,35,13897,227,38,1104,39,238,85,40]

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t66 : PLift (Closed A10 (path 24 8388606)) :=
  ⟨hybrid_sound A10 31 17 (path 24 8388606) hints_t66 [] (by decide +kernel)⟩

def hints_t78 : List ℤ := [13897,443,79,472,85]

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t78 : PLift (Closed A10 (path 36 34359738366)) :=
  ⟨hybrid_sound A10 31 11 (path 36 34359738366) hints_t78 [] (by decide +kernel)⟩

def hints_t90 : List ℤ := [1104,82,85]

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t90 : PLift (Closed A10 (path 48 140737488355326)) :=
  ⟨hybrid_sound A10 31 8 (path 48 140737488355326) hints_t90 [] (by decide +kernel)⟩

def hints_t102 : List ℤ := [238]

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t102 : PLift (Closed A10 (path 60 576460752303423486)) :=
  ⟨hybrid_sound A10 31 7 (path 60 576460752303423486) hints_t102 [] (by decide +kernel)⟩

def hints_t114 : List ℤ := [85]

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t114 : PLift (Closed A10 (path 72 2361183241434822606846)) :=
  ⟨hybrid_sound A10 31 5 (path 72 2361183241434822606846) hints_t114 [] (by decide +kernel)⟩

def hints_t126 : List ℤ := [40]

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t126 : PLift (Closed A10 (path 84 9671406556917033397649406)) :=
  ⟨hybrid_sound A10 31 5 (path 84 9671406556917033397649406) hints_t126 [] (by decide +kernel)⟩

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t138 : PLift (Closed A10 (path 96 39614081257132168796771975166)) :=
  ⟨hybrid_sound A10 31 4 (path 96 39614081257132168796771975166) [] [] (by decide +kernel)⟩

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t150 : PLift (Closed A10 (path 108 162259276829213363391578010288126)) :=
  ⟨hybrid_sound A10 31 3 (path 108 162259276829213363391578010288126) [] [] (by decide +kernel)⟩

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t162 : PLift (Closed A10 (path 120 664613997892457936451903530140172286)) :=
  ⟨hybrid_sound A10 31 3 (path 120 664613997892457936451903530140172286) [] [] (by decide +kernel)⟩

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t174 : PLift (Closed A10 (path 132 2722258935367507707706996859454145691646)) :=
  ⟨hybrid_sound A10 31 3 (path 132 2722258935367507707706996859454145691646) [] [] (by decide +kernel)⟩

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t186 : PLift (Closed A10 (path 144 11150372599265311570767859136324180752990206)) :=
  ⟨hybrid_sound A10 31 2 (path 144 11150372599265311570767859136324180752990206) [] [] (by decide +kernel)⟩

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t198 : PLift (Closed A10 (path 156 45671926166590716193865151022383844364247891966)) :=
  ⟨hybrid_sound A10 31 2 (path 156 45671926166590716193865151022383844364247891966) [] [] (by decide +kernel)⟩

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t210 : PLift (Closed A10 (path 168 187072209578355573530071658587684226515959365500926)) :=
  ⟨hybrid_sound A10 31 2 (path 168 187072209578355573530071658587684226515959365500926) [] [] (by decide +kernel)⟩

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t222 : PLift (Closed A10 (path 179 383123885216472214589586756787577295904684780545900543)) :=
  ⟨hybrid_sound A10 31 245 (path 179 383123885216472214589586756787577295904684780545900543) [] [] (by decide +kernel)⟩

def hints_t234 : List ℤ := [76838158307,5641519,10578,239,43,657,137,49,70527,472,38,61,5676,92,1104,33,350,149,77,45,40874088,21548,417,67,945,41,170,57,660607,1412,80,126,34,48968,280,39,8167,95,2207,44,814,371,196,116,74,51,37]

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t234 : PLift (Closed A10 (path 6 42)) :=
  ⟨hybrid_sound A10 31 40 (path 6 42) hints_t234 [] (by decide +kernel)⟩

def hints_t246 : List ℤ := [866272,6388,149,574,136,52,8167,163,757,178,67,33]

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t246 : PLift (Closed A10 (path 14 12286)) :=
  ⟨hybrid_sound A10 31 19 (path 14 12286) hints_t246 [] (by decide +kernel)⟩

def hints_t259 : List ℤ := [16448263698831,40874088,48968,574,39,80,2207,63,371,116,51,196007,945,57,103,10579,137,1679,43,473,187,92,52,33,14583453123,395696,2959,99,296,77,6388,131,705,178,70,35,172233412,25152,537,34,86,876,41,149,50,8093133,4050,170,37,239,54,866272,1104,74,95,157569,418,40,48,41142,196,13898,107,5676,65,2677,43,1412,814,504,330,227,163,121,92,72,57,47,39]

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t259 : PLift (Closed A10 (path 6 53)) :=
  ⟨hybrid_sound A10 31 72 (path 6 53) hints_t259 [] (by decide +kernel)⟩

def hints_t271 : List ℤ := [32560423793,3993415,8167,206,39,537,116,43,58600,418,35,56,5058,86,1021,330,143,74,44,17515633,13898,312,54,705,34,137,48,310480,945,61,96,25152,196,4520,70,1299,33,504,239,131,80,53,37]

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t271 : PLift (Closed A10 (path 7 118)) :=
  ⟨hybrid_sound A10 31 40 (path 7 118) hints_t271 [] (by decide +kernel)⟩

def hints_t283 : List ℤ := [278581250311394,292988869,157569,1197,61,137,40,5058,103,705,196,80,41,866272,2208,99,187,48,34748,266,39,4520,75,1105,393,179,96,58,38,76838158307,1148105,5676,149,473,112,43,13898,206,35,1299,42,296,107,51,513337953,48968,814,44,116,37,1412,54,216,67,17515633,6389,227,46,330,70,1538870,1538,92,121,245697,537,47,58,58600,239,33,18541,126,7212,75,3277,48,1679,33,945,574,371,252,179,131,99,77,61,50,41,34]

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t283 : PLift (Closed A10 (path 8 253)) :=
  ⟨hybrid_sound A10 31 76 (path 8 253) hints_t283 [] (by decide +kernel)⟩

def hints_t295 : List ℤ := [292988869,310480,1539,75,156,43,10579,149,1412,41,371,143,70,40,395696,1679,80,163,44,13898,171,1836,47,473,179,86,48]

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t295 : PLift (Closed A10 (path 18 262142)) :=
  ⟨hybrid_sound A10 31 30 (path 18 262142) hints_t295 [] (by decide +kernel)⟩

def hints_t307 : List ℤ := [104038,1679,65,216,63,1836,68,239,70]

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t307 : PLift (Closed A10 (path 30 1073741822)) :=
  ⟨hybrid_sound A10 31 18 (path 30 1073741822) hints_t307 [] (by decide +kernel)⟩

def hints_t319 : List ℤ := [3277,171,39,179,41]

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t319 : PLift (Closed A10 (path 42 4398046511102)) :=
  ⟨hybrid_sound A10 31 13 (path 42 4398046511102) hints_t319 [] (by decide +kernel)⟩

def hints_t331 : List ℤ := [473,47,48]

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t331 : PLift (Closed A10 (path 54 18014398509481982)) :=
  ⟨hybrid_sound A10 31 10 (path 54 18014398509481982) hints_t331 [] (by decide +kernel)⟩

def hints_t343 : List ℤ := [137]

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t343 : PLift (Closed A10 (path 66 73786976294838206462)) :=
  ⟨hybrid_sound A10 31 8 (path 66 73786976294838206462) hints_t343 [] (by decide +kernel)⟩

def hints_t355 : List ℤ := [58]

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t355 : PLift (Closed A10 (path 78 302231454903657293676542)) :=
  ⟨hybrid_sound A10 31 7 (path 78 302231454903657293676542) hints_t355 [] (by decide +kernel)⟩

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t367 : PLift (Closed A10 (path 90 1237940039285380274899124222)) :=
  ⟨hybrid_sound A10 31 6 (path 90 1237940039285380274899124222) [] [] (by decide +kernel)⟩

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t379 : PLift (Closed A10 (path 102 5070602400912917605986812821502)) :=
  ⟨hybrid_sound A10 31 5 (path 102 5070602400912917605986812821502) [] [] (by decide +kernel)⟩

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t391 : PLift (Closed A10 (path 114 20769187434139310514121985316880382)) :=
  ⟨hybrid_sound A10 31 4 (path 114 20769187434139310514121985316880382) [] [] (by decide +kernel)⟩

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t403 : PLift (Closed A10 (path 126 85070591730234615865843651857942052862)) :=
  ⟨hybrid_sound A10 31 4 (path 126 85070591730234615865843651857942052862) [] [] (by decide +kernel)⟩

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t415 : PLift (Closed A10 (path 138 348449143727040986586495598010130648530942)) :=
  ⟨hybrid_sound A10 31 4 (path 138 348449143727040986586495598010130648530942) [] [] (by decide +kernel)⟩

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t427 : PLift (Closed A10 (path 150 1427247692705959881058285969449495136382746622)) :=
  ⟨hybrid_sound A10 31 3 (path 150 1427247692705959881058285969449495136382746622) [] [] (by decide +kernel)⟩

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t439 : PLift (Closed A10 (path 162 5846006549323611672814739330865132078623730171902)) :=
  ⟨hybrid_sound A10 31 3 (path 162 5846006549323611672814739330865132078623730171902) [] [] (by decide +kernel)⟩

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t451 : PLift (Closed A10 (path 174 23945242826029513411849172299223580994042798784118782)) :=
  ⟨hybrid_sound A10 31 3 (path 174 23945242826029513411849172299223580994042798784118782) [] [] (by decide +kernel)⟩

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t463 : PLift (Closed A10 (path 186 98079714615416886934934209737619787751599303819750539262)) :=
  ⟨hybrid_sound A10 31 3 (path 186 98079714615416886934934209737619787751599303819750539262) [] [] (by decide +kernel)⟩

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t475 : PLift (Closed A10 (path 198 401734511064747568885490523085290650630550748445698208825342)) :=
  ⟨hybrid_sound A10 31 2 (path 198 401734511064747568885490523085290650630550748445698208825342) [] [] (by decide +kernel)⟩

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t487 : PLift (Closed A10 (path 210 1645504557321206042154969182557350504982735865633579863348609022)) :=
  ⟨hybrid_sound A10 31 2 (path 210 1645504557321206042154969182557350504982735865633579863348609022) [] [] (by decide +kernel)⟩

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t499 : PLift (Closed A10 (path 222 6739986666787659948666753771754907668409286105635143120275902562302)) :=
  ⟨hybrid_sound A10 31 2 (path 222 6739986666787659948666753771754907668409286105635143120275902562302) [] [] (by decide +kernel)⟩

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t511 : PLift (Closed A10 (path 234 27606985387162255149739023449108101809804435888681546220650096895197182)) :=
  ⟨hybrid_sound A10 31 2 (path 234 27606985387162255149739023449108101809804435888681546220650096895197182) [] [] (by decide +kernel)⟩

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t523 : PLift (Closed A10 (path 246 113078212145816597093331040047546785012958969400039613319782796882727665662)) :=
  ⟨hybrid_sound A10 31 2 (path 246 113078212145816597093331040047546785012958969400039613319782796882727665662) [] [] (by decide +kernel)⟩

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t535 : PLift (Closed A10 (path 258 463168356949264781694283940034751631413079938662562256157830336031652518559742)) :=
  ⟨hybrid_sound A10 31 2 (path 258 463168356949264781694283940034751631413079938662562256157830336031652518559742) [] [] (by decide +kernel)⟩

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t547 : PLift (Closed A10 (path 270 1897137590064188545819787018382342682267975428761855001222473056385648716020711422)) :=
  ⟨hybrid_sound A10 31 2 (path 270 1897137590064188545819787018382342682267975428761855001222473056385648716020711422) [] [] (by decide +kernel)⟩

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t559 : PLift (Closed A10 (path 282 7770675568902916283677847627294075626569627356208558085007249638955617140820833992702)) :=
  ⟨hybrid_sound A10 31 2 (path 282 7770675568902916283677847627294075626569627356208558085007249638955617140820833992702) [] [] (by decide +kernel)⟩

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t571 : PLift (Closed A10 (path 294 31828687130226345097944463881396533766429193651030253916189694521162207808802136034115582)) :=
  ⟨hybrid_sound A10 31 1 (path 294 31828687130226345097944463881396533766429193651030253916189694521162207808802136034115582) [] [] (by decide +kernel)⟩

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t583 : PLift (Closed A10 (path 306 130370302485407109521180524058200202307293977194619920040712988758680403184853549195737432062)) :=
  ⟨hybrid_sound A10 31 1 (path 306 130370302485407109521180524058200202307293977194619920040712988758680403184853549195737432062) [] [] (by decide +kernel)⟩

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t595 : PLift (Closed A10 (path 318 533996758980227520598755426542388028650676130589163192486760401955554931445160137505740521734142)) :=
  ⟨hybrid_sound A10 31 1 (path 318 533996758980227520598755426542388028650676130589163192486760401955554931445160137505740521734142) [] [] (by decide +kernel)⟩

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t607 : PLift (Closed A10 (path 330 2187250724783011924372502227117621365353169430893212436425770606409952999199375923223513177023053822)) :=
  ⟨hybrid_sound A10 31 1 (path 330 2187250724783011924372502227117621365353169430893212436425770606409952999199375923223513177023053822) [] [] (by decide +kernel)⟩

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t619 : PLift (Closed A10 (path 342 8958978968711216842229769122273777112486581988938598139599956403855167484720643781523509973086428463102)) :=
  ⟨hybrid_sound A10 31 1 (path 342 8958978968711216842229769122273777112486581988938598139599956403855167484720643781523509973086428463102) [] [] (by decide +kernel)⟩

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t631 : PLift (Closed A10 (path 354 36695977855841144185773134324833391052745039826692497979801421430190766017415756929120296849762010984873982)) :=
  ⟨hybrid_sound A10 31 1 (path 354 36695977855841144185773134324833391052745039826692497979801421430190766017415756929120296849762010984873982) [] [] (by decide +kernel)⟩

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t643 : PLift (Closed A10 (path 366 150306725297525326584926758194517569752043683130132471725266622178061377607334940381676735896625196994043838462)) :=
  ⟨hybrid_sound A10 31 1 (path 366 150306725297525326584926758194517569752043683130132471725266622178061377607334940381676735896625196994043838462) [] [] (by decide +kernel)⟩

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t655 : PLift (Closed A10 (path 378 615656346818663737691860001564743965704370926101022604186692084441339402679643915803347910232576806887603562348542)) :=
  ⟨hybrid_sound A10 31 1 (path 378 615656346818663737691860001564743965704370926101022604186692084441339402679643915803347910232576806887603562348542) [] [] (by decide +kernel)⟩

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t667 : PLift (Closed A10 (path 390 2521728396569246669585858566409191283525103313309788586748690777871726193375821479130513040312634601011624191379636222)) :=
  ⟨hybrid_sound A10 31 1 (path 390 2521728396569246669585858566409191283525103313309788586748690777871726193375821479130513040312634601011624191379636222) [] [] (by decide +kernel)⟩

end A144743Vieta

namespace A144743Vieta

def hints_t7 : List ℤ := [17515632,41142,472,35,67,2207,61,393,125,55,70527,574,40,74,4050,82,705,216,92,48]

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t7 : PLift (Closed A10 (path 9 62)) :=
  ⟨hybrid_sound A10 31 23 (path 9 62) hints_t7 [] (by decide +kernel)⟩

def hints_t19 : List ℤ := [64455507,104037,814,49,99,4520,92,705,206,85,44,157568,945,56,107,7212,116,1104,35,312,125,63,36]

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t19 : PLift (Closed A10 (path 11 510)) :=
  ⟨hybrid_sound A10 31 25 (path 11 510) hints_t19 [] (by decide +kernel)⟩

def hints_t31 : List ℤ := [63653492364945,26488400,48967,537,37,74,2428,65,417,131,57,104037,704,46,85,5676,99,945,279,115,59,34,517862541349,1538869,8167,178,33,657,149,55,13897,216,36,1196,40,265,95,45,14583453122,196007,2207,79,251,69,3277,92,393,107,44,928694555,41142,813,43,120,38,1104,48,170,54,104043796,12102,370,67,472,88,17515632,4519,196,41,239,52,3993414,2010,115,136,34,1148104,1020,74,85,395696,573,51,57,157568,349,36,40,70527,227,34747,155,18540,111,10578,82,6388,63,4050,49,2677,39,1835,1298,945,704,537,417,330,265,216,178,149,125,107,92,79,69,61,54,48,43,38,34]

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t31 : PLift (Closed A10 (path 7 39)) :=
  ⟨hybrid_sound A10 31 109 (path 7 39) hints_t31 [] (by decide +kernel)⟩

def hints_t43 : List ℤ := [6053483695536557847,192796268244,8093132,13897,279,48,813,35,162,57,85390,537,40,67,6388,99,1196,34,370,155,79,46,104043796,34747,573,36,85,1298,49,216,69,1538869,2207,107,170,42,104037,417,37,50,16020,136,4050,61,1412,33,613,312,178,111,74,52,38,63653492364945,64455507,70527,704,44,91,2958,74,472,142,61,245697,1104,63,115,33,12102,148,1835,45,503,196,95,54,34,76838158306,866271,5058,136,443,107,41,10578,178,1020,36,239,88,42,928694554,58599,945,48,130,40,1538,57,227,69,40874088,9279,295,55,417,82,3993414,2428,125,162,39,660606,876,65,79,157568,393,38,45,48967,205,18540,120,8167,76,4049,52,2207,37,1298,813,537,370,265,196,148,115,91,74,61,50,42,36]

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t43 : PLift (Closed A10 (path 6 28)) :=
  ⟨hybrid_sound A10 31 72 (path 6 28) hints_t43 [] (by decide +kernel)⟩

def hints_t55 : List ℤ := [517862541348,40874088,29492,472,33,71,1298,47,227,74,33,395696,1196,69,115,25151,205,4049,67,1104,417,195,106,65,42,64455507,34747,537,35,79,1412,50,238,76,34,660606,1538,82,136,36,41142,265,37,6388,85,1678,38,613,279,148,88,57,39]

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t55 : PLift (Closed A10 (path 13 4094)) :=
  ⟨hybrid_sound A10 31 33 (path 13 4094) hints_t55 [] (by decide +kernel)⟩

def hints_t67 : List ℤ := [1148104,8166,170,704,162,60,9278,178,813,33,186,69,33]

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t67 : PLift (Closed A10 (path 25 16777214)) :=
  ⟨hybrid_sound A10 31 17 (path 25 16777214) hints_t67 [] (by decide +kernel)⟩

def hints_t79 : List ℤ := [10578,370,69,393,74]

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t79 : PLift (Closed A10 (path 37 68719476734)) :=
  ⟨hybrid_sound A10 31 11 (path 37 68719476734) hints_t79 [] (by decide +kernel)⟩

def hints_t91 : List ℤ := [944,74,76]

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t91 : PLift (Closed A10 (path 49 281474976710654)) :=
  ⟨hybrid_sound A10 31 8 (path 49 281474976710654) hints_t91 [] (by decide +kernel)⟩

def hints_t103 : List ℤ := [216]

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t103 : PLift (Closed A10 (path 61 1152921504606846974)) :=
  ⟨hybrid_sound A10 31 6 (path 61 1152921504606846974) hints_t103 [] (by decide +kernel)⟩

def hints_t115 : List ℤ := [79]

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t115 : PLift (Closed A10 (path 73 4722366482869645213694)) :=
  ⟨hybrid_sound A10 31 5 (path 73 4722366482869645213694) hints_t115 [] (by decide +kernel)⟩

def hints_t127 : List ℤ := [38]

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t127 : PLift (Closed A10 (path 85 19342813113834066795298814)) :=
  ⟨hybrid_sound A10 31 4 (path 85 19342813113834066795298814) hints_t127 [] (by decide +kernel)⟩

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t139 : PLift (Closed A10 (path 97 79228162514264337593543950334)) :=
  ⟨hybrid_sound A10 31 4 (path 97 79228162514264337593543950334) [] [] (by decide +kernel)⟩

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t151 : PLift (Closed A10 (path 109 324518553658426726783156020576254)) :=
  ⟨hybrid_sound A10 31 3 (path 109 324518553658426726783156020576254) [] [] (by decide +kernel)⟩

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t163 : PLift (Closed A10 (path 121 1329227995784915872903807060280344574)) :=
  ⟨hybrid_sound A10 31 3 (path 121 1329227995784915872903807060280344574) [] [] (by decide +kernel)⟩

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t175 : PLift (Closed A10 (path 133 5444517870735015415413993718908291383294)) :=
  ⟨hybrid_sound A10 31 3 (path 133 5444517870735015415413993718908291383294) [] [] (by decide +kernel)⟩

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t187 : PLift (Closed A10 (path 145 22300745198530623141535718272648361505980414)) :=
  ⟨hybrid_sound A10 31 2 (path 145 22300745198530623141535718272648361505980414) [] [] (by decide +kernel)⟩

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t199 : PLift (Closed A10 (path 157 91343852333181432387730302044767688728495783934)) :=
  ⟨hybrid_sound A10 31 2 (path 157 91343852333181432387730302044767688728495783934) [] [] (by decide +kernel)⟩

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t211 : PLift (Closed A10 (path 169 374144419156711147060143317175368453031918731001854)) :=
  ⟨hybrid_sound A10 31 2 (path 169 374144419156711147060143317175368453031918731001854) [] [] (by decide +kernel)⟩

def hints_t223 : List ℤ := [1403270826604269,1739753386,395696,2207,89,216,57,9279,149,1104,37,280,107,52,3993415,5058,170,35,330,74,127593,537,43,63,13898,137,2958,54,945,393,196,111,69,47,33,76838158307,1538869,6388,163,504,116,44,18541,239,39,1679,48,371,131,61,34,292988868,41142,705,41,103,33,1299,51,206,65,8093133,4520,178,38,265,59,660607,1021,69,92,104037,350,35,43,25152,156,8167,82,3277,49,1538,814,473,295,196,137,99,74,57,45,37]

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t223 : PLift (Closed A10 (path 5 16)) :=
  ⟨hybrid_sound A10 31 62 (path 5 16) hints_t223 [] (by decide +kernel)⟩

def hints_t235 : List ℤ := [278581250311394,104043796,104037,876,51,107,4050,89,614,178,74,39,310480,1299,69,131,37,13897,163,2011,48,537,206,99,56,35,517862541349,2087444,9279,196,36,705,156,57,18541,252,41,1538,47,330,116,54,6868035733,157568,1835,72,216,61,2958,85,371,103,43,292988868,25152,574,35,92,814,40,137,45,26488401,6388,239,48,312,65,3993415,2207,121,149,37,866272,945,69,82,245697,472,44,51,85391,265,34,34747,163,16020,107,8167,74,4520,54,2677,41,1679,1104,757,537,393,295,227,178,143,116,95,80,67,57,49,43,38,33]

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t235 : PLift (Closed A10 (path 6 43)) :=
  ⟨hybrid_sound A10 31 97 (path 6 43) hints_t235 [] (by decide +kernel)⟩

def hints_t247 : List ℤ := [310480,3277,99,350,92,37,4050,107,444,116,47]

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t247 : PLift (Closed A10 (path 15 24574)) :=
  ⟨hybrid_sound A10 31 17 (path 15 24574) hints_t247 [] (by decide +kernel)⟩

def hints_t260 : List ℤ := [63653492364946,513337953,157569,1299,63,149,43,4520,99,614,170,70,36,2087444,3277,131,239,57,85391,418,37,52,10579,116,2428,48,814,350,178,103,65,44,3385513814,310480,2207,86,227,61,6388,126,757,196,77,39,17515633,9279,265,49,473,95,35,660607,1197,74,107,70527,312,41,13898,121,4050,59,1538,34,705,371,216,137,92,65,48,37]

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t260 : PLift (Closed A10 (path 6 54)) :=
  ⟨hybrid_sound A10 31 51 (path 6 54) hints_t260 [] (by decide +kernel)⟩

def hints_t272 : List ℤ := [172233412,157569,1104,59,126,37,5676,107,814,227,92,47,395696,1538,77,149,41,16020,178,2207,51,574,216,103,58,36]

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t272 : PLift (Closed A10 (path 8 238)) :=
  ⟨hybrid_sound A10 31 30 (path 8 238) hints_t272 [] (by decide +kernel)⟩

def hints_t284 : List ℤ := [1500856901026,17515633,25152,393,61,1299,47,239,80,37,127593,705,48,83,8167,116,1412,39,418,171,86,50,928694555,104038,1197,58,149,44,2678,77,371,107,46,11802144,6389,216,43,350,75,660607,1105,72,99,85391,330,33,42,18541,137,5676,70,2208,41,1021,537,312,196,131,92,68,51,40]

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t284 : PLift (Closed A10 (path 9 508)) :=
  ⟨hybrid_sound A10 31 59 (path 9 508) hints_t284 [] (by decide +kernel)⟩

def hints_t296 : List ℤ := [104043796,157569,1021,58,116,34,6389,112,945,33,266,107,54,196007,1105,61,121,35,8167,126,1197,37,331,131,65,38]

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t296 : PLift (Closed A10 (path 19 524286)) :=
  ⟨hybrid_sound A10 31 29 (path 19 524286) hints_t296 [] (by decide +kernel)⟩

def hints_t308 : List ℤ := [70527,1299,56,179,54,1413,58,196,60]

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t308 : PLift (Closed A10 (path 31 2147483646)) :=
  ⟨hybrid_sound A10 31 18 (path 31 2147483646) hints_t308 [] (by decide +kernel)⟩

def hints_t320 : List ℤ := [2678,149,35,156,37]

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t320 : PLift (Closed A10 (path 43 8796093022206)) :=
  ⟨hybrid_sound A10 31 13 (path 43 8796093022206) hints_t320 [] (by decide +kernel)⟩

def hints_t332 : List ℤ := [418,43,44]

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t332 : PLift (Closed A10 (path 55 36028797018963966)) :=
  ⟨hybrid_sound A10 31 10 (path 55 36028797018963966) hints_t332 [] (by decide +kernel)⟩

def hints_t344 : List ℤ := [126]

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t344 : PLift (Closed A10 (path 67 147573952589676412926)) :=
  ⟨hybrid_sound A10 31 8 (path 67 147573952589676412926) hints_t344 [] (by decide +kernel)⟩

def hints_t356 : List ℤ := [54]

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t356 : PLift (Closed A10 (path 79 604462909807314587353086)) :=
  ⟨hybrid_sound A10 31 7 (path 79 604462909807314587353086) hints_t356 [] (by decide +kernel)⟩

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t368 : PLift (Closed A10 (path 91 2475880078570760549798248446)) :=
  ⟨hybrid_sound A10 31 6 (path 91 2475880078570760549798248446) [] [] (by decide +kernel)⟩

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t380 : PLift (Closed A10 (path 103 10141204801825835211973625643006)) :=
  ⟨hybrid_sound A10 31 5 (path 103 10141204801825835211973625643006) [] [] (by decide +kernel)⟩

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t392 : PLift (Closed A10 (path 115 41538374868278621028243970633760766)) :=
  ⟨hybrid_sound A10 31 4 (path 115 41538374868278621028243970633760766) [] [] (by decide +kernel)⟩

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t404 : PLift (Closed A10 (path 127 170141183460469231731687303715884105726)) :=
  ⟨hybrid_sound A10 31 4 (path 127 170141183460469231731687303715884105726) [] [] (by decide +kernel)⟩

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t416 : PLift (Closed A10 (path 139 696898287454081973172991196020261297061886)) :=
  ⟨hybrid_sound A10 31 4 (path 139 696898287454081973172991196020261297061886) [] [] (by decide +kernel)⟩

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t428 : PLift (Closed A10 (path 151 2854495385411919762116571938898990272765493246)) :=
  ⟨hybrid_sound A10 31 3 (path 151 2854495385411919762116571938898990272765493246) [] [] (by decide +kernel)⟩

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t440 : PLift (Closed A10 (path 163 11692013098647223345629478661730264157247460343806)) :=
  ⟨hybrid_sound A10 31 3 (path 163 11692013098647223345629478661730264157247460343806) [] [] (by decide +kernel)⟩

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t452 : PLift (Closed A10 (path 175 47890485652059026823698344598447161988085597568237566)) :=
  ⟨hybrid_sound A10 31 3 (path 175 47890485652059026823698344598447161988085597568237566) [] [] (by decide +kernel)⟩

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t464 : PLift (Closed A10 (path 187 196159429230833773869868419475239575503198607639501078526)) :=
  ⟨hybrid_sound A10 31 3 (path 187 196159429230833773869868419475239575503198607639501078526) [] [] (by decide +kernel)⟩

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t476 : PLift (Closed A10 (path 199 803469022129495137770981046170581301261101496891396417650686)) :=
  ⟨hybrid_sound A10 31 2 (path 199 803469022129495137770981046170581301261101496891396417650686) [] [] (by decide +kernel)⟩

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t488 : PLift (Closed A10 (path 211 3291009114642412084309938365114701009965471731267159726697218046)) :=
  ⟨hybrid_sound A10 31 2 (path 211 3291009114642412084309938365114701009965471731267159726697218046) [] [] (by decide +kernel)⟩

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t500 : PLift (Closed A10 (path 223 13479973333575319897333507543509815336818572211270286240551805124606)) :=
  ⟨hybrid_sound A10 31 2 (path 223 13479973333575319897333507543509815336818572211270286240551805124606) [] [] (by decide +kernel)⟩

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t512 : PLift (Closed A10 (path 235 55213970774324510299478046898216203619608871777363092441300193790394366)) :=
  ⟨hybrid_sound A10 31 2 (path 235 55213970774324510299478046898216203619608871777363092441300193790394366) [] [] (by decide +kernel)⟩

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t524 : PLift (Closed A10 (path 247 226156424291633194186662080095093570025917938800079226639565593765455331326)) :=
  ⟨hybrid_sound A10 31 2 (path 247 226156424291633194186662080095093570025917938800079226639565593765455331326) [] [] (by decide +kernel)⟩

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t536 : PLift (Closed A10 (path 259 926336713898529563388567880069503262826159877325124512315660672063305037119486)) :=
  ⟨hybrid_sound A10 31 2 (path 259 926336713898529563388567880069503262826159877325124512315660672063305037119486) [] [] (by decide +kernel)⟩

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t548 : PLift (Closed A10 (path 271 3794275180128377091639574036764685364535950857523710002444946112771297432041422846)) :=
  ⟨hybrid_sound A10 31 2 (path 271 3794275180128377091639574036764685364535950857523710002444946112771297432041422846) [] [] (by decide +kernel)⟩

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t560 : PLift (Closed A10 (path 283 15541351137805832567355695254588151253139254712417116170014499277911234281641667985406)) :=
  ⟨hybrid_sound A10 31 1 (path 283 15541351137805832567355695254588151253139254712417116170014499277911234281641667985406) [] [] (by decide +kernel)⟩

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t572 : PLift (Closed A10 (path 295 63657374260452690195888927762793067532858387302060507832379389042324415617604272068231166)) :=
  ⟨hybrid_sound A10 31 1 (path 295 63657374260452690195888927762793067532858387302060507832379389042324415617604272068231166) [] [] (by decide +kernel)⟩

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t584 : PLift (Closed A10 (path 307 260740604970814219042361048116400404614587954389239840081425977517360806369707098391474864126)) :=
  ⟨hybrid_sound A10 31 1 (path 307 260740604970814219042361048116400404614587954389239840081425977517360806369707098391474864126) [] [] (by decide +kernel)⟩

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t596 : PLift (Closed A10 (path 319 1067993517960455041197510853084776057301352261178326384973520803911109862890320275011481043468286)) :=
  ⟨hybrid_sound A10 31 1 (path 319 1067993517960455041197510853084776057301352261178326384973520803911109862890320275011481043468286) [] [] (by decide +kernel)⟩

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t608 : PLift (Closed A10 (path 331 4374501449566023848745004454235242730706338861786424872851541212819905998398751846447026354046107646)) :=
  ⟨hybrid_sound A10 31 1 (path 331 4374501449566023848745004454235242730706338861786424872851541212819905998398751846447026354046107646) [] [] (by decide +kernel)⟩

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t620 : PLift (Closed A10 (path 343 17917957937422433684459538244547554224973163977877196279199912807710334969441287563047019946172856926206)) :=
  ⟨hybrid_sound A10 31 1 (path 343 17917957937422433684459538244547554224973163977877196279199912807710334969441287563047019946172856926206) [] [] (by decide +kernel)⟩

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t632 : PLift (Closed A10 (path 355 73391955711682288371546268649666782105490079653384995959602842860381532034831513858240593699524021969747966)) :=
  ⟨hybrid_sound A10 31 1 (path 355 73391955711682288371546268649666782105490079653384995959602842860381532034831513858240593699524021969747966) [] [] (by decide +kernel)⟩

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t644 : PLift (Closed A10 (path 367 300613450595050653169853516389035139504087366260264943450533244356122755214669880763353471793250393988087676926)) :=
  ⟨hybrid_sound A10 31 1 (path 367 300613450595050653169853516389035139504087366260264943450533244356122755214669880763353471793250393988087676926) [] [] (by decide +kernel)⟩

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t656 : PLift (Closed A10 (path 379 1231312693637327475383720003129487931408741852202045208373384168882678805359287831606695820465153613775207124697086)) :=
  ⟨hybrid_sound A10 31 1 (path 379 1231312693637327475383720003129487931408741852202045208373384168882678805359287831606695820465153613775207124697086) [] [] (by decide +kernel)⟩

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t668 : PLift (Closed A10 (path 391 5043456793138493339171717132818382567050206626619577173497381555743452386751642958261026080625269202023248382759272446)) :=
  ⟨hybrid_sound A10 31 1 (path 391 5043456793138493339171717132818382567050206626619577173497381555743452386751642958261026080625269202023248382759272446) [] [] (by decide +kernel)⟩

end A144743Vieta

namespace A144743Vieta

def hints_t8 : List ℤ := [1500856901025,2087443,10578,205,36,813,34,178,65,16020,239,39,1299,43,280,99,46,76838158306,395696,3638,107,370,95,38,5058,120,537,136,54,6868035732,104037,1538,63,196,57,2010,69,265,77,33,928694555,34747,757,40,116,37,945,44,149,48,172233412,13897,417,74,503,92,40874088,6388,251,51,295,61,11802144,3277,162,36,187,43,3993414,1835,111,125,1538869,1104,79,88,660607,705,59,65,310479,472,45,49,157568,330,35,38,85390,239,48967,178,29493,136,18540,107,12102,85,8167,69,5676,57,4050,48,2958,40,2207,35,1678,1298,1020,813,657,537,444,370,312,265,227,196,170,149,131,116,103,92,82,74,67,61,55,51,46,43,39,36,34]

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t8 : PLift (Closed A10 (path 9 63)) :=
  ⟨hybrid_sound A10 31 147 (path 9 63) hints_t8 [] (by decide +kernel)⟩

def hints_t20 : List ℤ := [11802144,34747,417,61,2011,57,370,120,54,48968,472,36,65,2958,69,537,170,74,39]

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t20 : PLift (Closed A10 (path 12 1022)) :=
  ⟨hybrid_sound A10 31 22 (path 12 1022) hints_t20 [] (by decide +kernel)⟩

def hints_t32 : List ℤ := [6053483695536557847,517862541349,11802144,18540,330,54,1020,40,196,67,104037,613,44,74,7211,107,1298,36,393,162,82,48,292988868,58599,813,45,111,35,1835,61,279,85,37,3993414,3638,149,239,55,245697,657,51,69,34747,205,8167,88,2677,46,1104,537,295,178,115,79,57,43,33,16448263698831,40874088,48967,574,38,79,2207,63,370,115,51,196007,945,57,103,10578,136,1678,43,472,187,92,52,33,14583453122,395696,2958,99,295,77,6388,131,704,178,69,35,172233412,25152,537,34,85,876,40,149,49,8093132,4050,170,36,239,54,866272,1104,74,95,157568,417,39,48,41142,196,13897,107,5676,65,2677,43,1412,813,503,330,227,162,120,92,72,57,46,38]

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t32 : PLift (Closed A10 (path 5 10)) :=
  ⟨hybrid_sound A10 31 64 (path 5 10) hints_t32 [] (by decide +kernel)⟩

def hints_t44 : List ℤ := [517862541348,17515632,21547,370,59,1104,43,205,69,157568,756,50,85,10578,131,1835,44,537,216,107,61,38,172233412,48967,704,41,99,1678,57,265,82,36,2087443,2677,120,196,48,127593,472,40,55,18540,148,4519,65,1538,34,657,330,186,115,76,54,39]

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t44 : PLift (Closed A10 (path 7 58)) :=
  ⟨hybrid_sound A10 31 39 (path 7 58) hints_t44 [] (by decide +kernel)⟩

def hints_t56 : List ℤ := [76838158306,11802144,13897,295,50,756,34,148,52,157568,704,49,79,12102,136,2207,47,657,265,130,74,46,17515632,16019,330,55,813,36,155,53,245697,876,57,91,18540,170,3276,59,944,370,178,99,61,40]

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t56 : PLift (Closed A10 (path 14 8190)) :=
  ⟨hybrid_sound A10 31 30 (path 14 8190) hints_t56 [] (by decide +kernel)⟩

def hints_t68 : List ℤ := [660606,5675,136,537,130,50,6388,142,613,148,57]

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t68 : PLift (Closed A10 (path 26 33554430)) :=
  ⟨hybrid_sound A10 31 16 (path 26 33554430) hints_t68 [] (by decide +kernel)⟩

def hints_t80 : List ℤ := [8166,312,60,330,64]

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t80 : PLift (Closed A10 (path 38 137438953470)) :=
  ⟨hybrid_sound A10 31 11 (path 38 137438953470) hints_t80 [] (by decide +kernel)⟩

def hints_t92 : List ℤ := [813,67,69]

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t92 : PLift (Closed A10 (path 50 562949953421310)) :=
  ⟨hybrid_sound A10 31 8 (path 50 562949953421310) hints_t92 [] (by decide +kernel)⟩

def hints_t104 : List ℤ := [195]

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t104 : PLift (Closed A10 (path 62 2305843009213693950)) :=
  ⟨hybrid_sound A10 31 6 (path 62 2305843009213693950) hints_t104 [] (by decide +kernel)⟩

def hints_t116 : List ℤ := [74]

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t116 : PLift (Closed A10 (path 74 9444732965739290427390)) :=
  ⟨hybrid_sound A10 31 5 (path 74 9444732965739290427390) hints_t116 [] (by decide +kernel)⟩

def hints_t128 : List ℤ := [36]

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t128 : PLift (Closed A10 (path 86 38685626227668133590597630)) :=
  ⟨hybrid_sound A10 31 4 (path 86 38685626227668133590597630) hints_t128 [] (by decide +kernel)⟩

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t140 : PLift (Closed A10 (path 98 158456325028528675187087900670)) :=
  ⟨hybrid_sound A10 31 4 (path 98 158456325028528675187087900670) [] [] (by decide +kernel)⟩

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t152 : PLift (Closed A10 (path 110 649037107316853453566312041152510)) :=
  ⟨hybrid_sound A10 31 3 (path 110 649037107316853453566312041152510) [] [] (by decide +kernel)⟩

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t164 : PLift (Closed A10 (path 122 2658455991569831745807614120560689150)) :=
  ⟨hybrid_sound A10 31 3 (path 122 2658455991569831745807614120560689150) [] [] (by decide +kernel)⟩

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t176 : PLift (Closed A10 (path 134 10889035741470030830827987437816582766590)) :=
  ⟨hybrid_sound A10 31 3 (path 134 10889035741470030830827987437816582766590) [] [] (by decide +kernel)⟩

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t188 : PLift (Closed A10 (path 146 44601490397061246283071436545296723011960830)) :=
  ⟨hybrid_sound A10 31 2 (path 146 44601490397061246283071436545296723011960830) [] [] (by decide +kernel)⟩

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t200 : PLift (Closed A10 (path 158 182687704666362864775460604089535377456991567870)) :=
  ⟨hybrid_sound A10 31 2 (path 158 182687704666362864775460604089535377456991567870) [] [] (by decide +kernel)⟩

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t212 : PLift (Closed A10 (path 170 748288838313422294120286634350736906063837462003710)) :=
  ⟨hybrid_sound A10 31 2 (path 170 748288838313422294120286634350736906063837462003710) [] [] (by decide +kernel)⟩

def hints_t224 : List ℤ := [14583453123,2087444,5676,163,418,95,37,34747,312,45,3277,67,705,239,107,57,35,11802144,10578,265,48,574,116,42,245697,814,56,85,21548,178,4050,65,1197,473,227,126,77,51,36]

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t224 : PLift (Closed A10 (path 6 34)) :=
  ⟨hybrid_sound A10 31 38 (path 6 34) hints_t224 [] (by decide +kernel)⟩

def hints_t236 : List ℤ := [4736243887165,40874088,41142,537,37,77,1835,57,312,99,44,245697,1021,61,107,13897,156,2207,49,614,239,116,65,41,1739753386,157568,1538,67,178,51,3638,92,472,131,54,17515633,8167,252,48,417,85,866272,1299,80,111,104037,370,36,45,21548,149,6388,74,2428,43,1104,574,330,206,137,95,69,52,41]

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t236 : PLift (Closed A10 (path 6 44)) :=
  ⟨hybrid_sound A10 31 53 (path 6 44) hints_t236 [] (by decide +kernel)⟩

def hints_t248 : List ℤ := [127593,1835,69,227,65,2207,74,280,80,34]

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t248 : PLift (Closed A10 (path 16 49150)) :=
  ⟨hybrid_sound A10 31 16 (path 16 49150) hints_t248 [] (by decide +kernel)⟩

def hints_t261 : List ℤ := [76838158307,8093133,12103,265,47,705,33,143,51,104037,574,43,70,8167,111,1538,40,473,196,99,57,37,26488401,18541,371,61,876,39,163,56,395696,1104,67,107,29493,216,5058,74,1412,35,537,252,137,83,54,38]

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t261 : PLift (Closed A10 (path 7 110)) :=
  ⟨hybrid_sound A10 31 39 (path 7 110) hints_t261 [] (by decide +kernel)⟩

def hints_t273 : List ℤ := [4736243887165,5641519,18541,296,48,1197,43,239,83,39,34748,371,54,2428,61,473,156,70,38,76838158307,508852,4050,116,393,99,40,6388,137,657,163,63,3385513814,85391,1299,58,170,51,1836,65,252,74,292988868,21548,537,33,89,705,37,121,41,40874088,7212,265,53,330,67,8093133,2959,149,34,178,42,2087444,1412,92,107,660607,757,61,70,245697,444,43,48,104037,280,35,48968,187,25152,131,13898,96,8167,72,5058,56,3277,44,2207,36,1538,1104,814,614,473,371,296,239,196,163,137,116,99,86,74,65,58,51,46,41,37,33]

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t273 : PLift (Closed A10 (path 8 239)) :=
  ⟨hybrid_sound A10 31 126 (path 8 239) hints_t273 [] (by decide +kernel)⟩

def hints_t285 : List ℤ := [4736243887165,26488401,34748,473,34,70,1679,54,296,96,43,157569,814,53,92,9279,126,1538,41,444,179,89,51,33,3385513814,196007,1836,75,206,58,4050,99,504,137,56,40874088,12103,330,59,537,103,37,2087444,2011,107,149,38,245697,574,48,61,48968,227,13898,112,5058,63,2208,40,1105,614,371,239,163,116,86,65,51,41,33]

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t285 : PLift (Closed A10 (path 9 509)) :=
  ⟨hybrid_sound A10 31 66 (path 9 509) hints_t285 [] (by decide +kernel)⟩

def hints_t297 : List ℤ := [40874088,85391,705,46,89,4050,86,658,196,83,43,104038,757,48,92,5058,96,814,239,99,51]

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t297 : PLift (Closed A10 (path 20 1048574)) :=
  ⟨hybrid_sound A10 31 27 (path 20 1048574) hints_t297 [] (by decide +kernel)⟩

def hints_t309 : List ℤ := [48968,1021,48,149,47,1105,50,163,51]

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t309 : PLift (Closed A10 (path 32 4294967294)) :=
  ⟨hybrid_sound A10 31 17 (path 32 4294967294) hints_t309 [] (by decide +kernel)⟩

def hints_t321 : List ℤ := [2208,131,137,34]

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t321 : PLift (Closed A10 (path 44 17592186044414)) :=
  ⟨hybrid_sound A10 31 12 (path 44 17592186044414) hints_t321 [] (by decide +kernel)⟩

def hints_t333 : List ℤ := [371,40,41]

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t333 : PLift (Closed A10 (path 56 72057594037927934)) :=
  ⟨hybrid_sound A10 31 10 (path 56 72057594037927934) hints_t333 [] (by decide +kernel)⟩

def hints_t345 : List ℤ := [116]

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t345 : PLift (Closed A10 (path 68 295147905179352825854)) :=
  ⟨hybrid_sound A10 31 8 (path 68 295147905179352825854) hints_t345 [] (by decide +kernel)⟩

def hints_t357 : List ℤ := [51]

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t357 : PLift (Closed A10 (path 80 1208925819614629174706174)) :=
  ⟨hybrid_sound A10 31 7 (path 80 1208925819614629174706174) hints_t357 [] (by decide +kernel)⟩

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t369 : PLift (Closed A10 (path 92 4951760157141521099596496894)) :=
  ⟨hybrid_sound A10 31 6 (path 92 4951760157141521099596496894) [] [] (by decide +kernel)⟩

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t381 : PLift (Closed A10 (path 104 20282409603651670423947251286014)) :=
  ⟨hybrid_sound A10 31 5 (path 104 20282409603651670423947251286014) [] [] (by decide +kernel)⟩

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t393 : PLift (Closed A10 (path 116 83076749736557242056487941267521534)) :=
  ⟨hybrid_sound A10 31 4 (path 116 83076749736557242056487941267521534) [] [] (by decide +kernel)⟩

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t405 : PLift (Closed A10 (path 128 340282366920938463463374607431768211454)) :=
  ⟨hybrid_sound A10 31 4 (path 128 340282366920938463463374607431768211454) [] [] (by decide +kernel)⟩

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t417 : PLift (Closed A10 (path 140 1393796574908163946345982392040522594123774)) :=
  ⟨hybrid_sound A10 31 4 (path 140 1393796574908163946345982392040522594123774) [] [] (by decide +kernel)⟩

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t429 : PLift (Closed A10 (path 152 5708990770823839524233143877797980545530986494)) :=
  ⟨hybrid_sound A10 31 3 (path 152 5708990770823839524233143877797980545530986494) [] [] (by decide +kernel)⟩

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t441 : PLift (Closed A10 (path 164 23384026197294446691258957323460528314494920687614)) :=
  ⟨hybrid_sound A10 31 3 (path 164 23384026197294446691258957323460528314494920687614) [] [] (by decide +kernel)⟩

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t453 : PLift (Closed A10 (path 176 95780971304118053647396689196894323976171195136475134)) :=
  ⟨hybrid_sound A10 31 3 (path 176 95780971304118053647396689196894323976171195136475134) [] [] (by decide +kernel)⟩

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t465 : PLift (Closed A10 (path 188 392318858461667547739736838950479151006397215279002157054)) :=
  ⟨hybrid_sound A10 31 3 (path 188 392318858461667547739736838950479151006397215279002157054) [] [] (by decide +kernel)⟩

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t477 : PLift (Closed A10 (path 200 1606938044258990275541962092341162602522202993782792835301374)) :=
  ⟨hybrid_sound A10 31 2 (path 200 1606938044258990275541962092341162602522202993782792835301374) [] [] (by decide +kernel)⟩

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t489 : PLift (Closed A10 (path 212 6582018229284824168619876730229402019930943462534319453394436094)) :=
  ⟨hybrid_sound A10 31 2 (path 212 6582018229284824168619876730229402019930943462534319453394436094) [] [] (by decide +kernel)⟩

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t501 : PLift (Closed A10 (path 224 26959946667150639794667015087019630673637144422540572481103610249214)) :=
  ⟨hybrid_sound A10 31 2 (path 224 26959946667150639794667015087019630673637144422540572481103610249214) [] [] (by decide +kernel)⟩

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t513 : PLift (Closed A10 (path 236 110427941548649020598956093796432407239217743554726184882600387580788734)) :=
  ⟨hybrid_sound A10 31 2 (path 236 110427941548649020598956093796432407239217743554726184882600387580788734) [] [] (by decide +kernel)⟩

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t525 : PLift (Closed A10 (path 248 452312848583266388373324160190187140051835877600158453279131187530910662654)) :=
  ⟨hybrid_sound A10 31 2 (path 248 452312848583266388373324160190187140051835877600158453279131187530910662654) [] [] (by decide +kernel)⟩

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t537 : PLift (Closed A10 (path 260 1852673427797059126777135760139006525652319754650249024631321344126610074238974)) :=
  ⟨hybrid_sound A10 31 2 (path 260 1852673427797059126777135760139006525652319754650249024631321344126610074238974) [] [] (by decide +kernel)⟩

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t549 : PLift (Closed A10 (path 272 7588550360256754183279148073529370729071901715047420004889892225542594864082845694)) :=
  ⟨hybrid_sound A10 31 2 (path 272 7588550360256754183279148073529370729071901715047420004889892225542594864082845694) [] [] (by decide +kernel)⟩

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t561 : PLift (Closed A10 (path 284 31082702275611665134711390509176302506278509424834232340028998555822468563283335970814)) :=
  ⟨hybrid_sound A10 31 1 (path 284 31082702275611665134711390509176302506278509424834232340028998555822468563283335970814) [] [] (by decide +kernel)⟩

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t573 : PLift (Closed A10 (path 296 127314748520905380391777855525586135065716774604121015664758778084648831235208544136462334)) :=
  ⟨hybrid_sound A10 31 1 (path 296 127314748520905380391777855525586135065716774604121015664758778084648831235208544136462334) [] [] (by decide +kernel)⟩

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t585 : PLift (Closed A10 (path 308 521481209941628438084722096232800809229175908778479680162851955034721612739414196782949728254)) :=
  ⟨hybrid_sound A10 31 1 (path 308 521481209941628438084722096232800809229175908778479680162851955034721612739414196782949728254) [] [] (by decide +kernel)⟩

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t597 : PLift (Closed A10 (path 320 2135987035920910082395021706169552114602704522356652769947041607822219725780640550022962086936574)) :=
  ⟨hybrid_sound A10 31 1 (path 320 2135987035920910082395021706169552114602704522356652769947041607822219725780640550022962086936574) [] [] (by decide +kernel)⟩

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t609 : PLift (Closed A10 (path 332 8749002899132047697490008908470485461412677723572849745703082425639811996797503692894052708092215294)) :=
  ⟨hybrid_sound A10 31 1 (path 332 8749002899132047697490008908470485461412677723572849745703082425639811996797503692894052708092215294) [] [] (by decide +kernel)⟩

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t621 : PLift (Closed A10 (path 344 35835915874844867368919076489095108449946327955754392558399825615420669938882575126094039892345713852414)) :=
  ⟨hybrid_sound A10 31 1 (path 344 35835915874844867368919076489095108449946327955754392558399825615420669938882575126094039892345713852414) [] [] (by decide +kernel)⟩

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t633 : PLift (Closed A10 (path 356 146783911423364576743092537299333564210980159306769991919205685720763064069663027716481187399048043939495934)) :=
  ⟨hybrid_sound A10 31 1 (path 356 146783911423364576743092537299333564210980159306769991919205685720763064069663027716481187399048043939495934) [] [] (by decide +kernel)⟩

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t645 : PLift (Closed A10 (path 368 601226901190101306339707032778070279008174732520529886901066488712245510429339761526706943586500787976175353854)) :=
  ⟨hybrid_sound A10 31 1 (path 368 601226901190101306339707032778070279008174732520529886901066488712245510429339761526706943586500787976175353854) [] [] (by decide +kernel)⟩

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t657 : PLift (Closed A10 (path 380 2462625387274654950767440006258975862817483704404090416746768337765357610718575663213391640930307227550414249394174)) :=
  ⟨hybrid_sound A10 31 1 (path 380 2462625387274654950767440006258975862817483704404090416746768337765357610718575663213391640930307227550414249394174) [] [] (by decide +kernel)⟩

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t669 : PLift (Closed A10 (path 392 10086913586276986678343434265636765134100413253239154346994763111486904773503285916522052161250538404046496765518544894)) :=
  ⟨hybrid_sound A10 31 1 (path 392 10086913586276986678343434265636765134100413253239154346994763111486904773503285916522052161250538404046496765518544894) [] [] (by decide +kernel)⟩

end A144743Vieta

namespace A144743Vieta

def hints_t9 : List ℤ := [59328697160801684,14583453123,1538869,5058,149,393,92,36,25152,265,40,2428,57,537,187,85,46,17515632,12102,295,52,614,120,43,395696,1021,65,99,34747,227,33,6388,82,1835,39,705,330,178,107,69,48,35,1500856901025,8093132,18541,312,51,1104,42,216,74,35,58599,472,36,63,4050,79,757,239,103,54,3385513813,157568,1678,69,196,55,3277,88,417,116,48,64455507,13897,370,65,574,107,37,3993414,2677,131,178,43,508852,814,61,77,104037,330,34,40,29493,163,10578,92,4520,57,2207,38,1196,705,444,295,206,149,111,85,67,54,44,36]

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t9 : PLift (Closed A10 (path 5 4)) :=
  ⟨hybrid_sound A10 31 67 (path 5 4) hints_t9 [] (by decide +kernel)⟩

def hints_t21 : List ℤ := [2867774,13897,239,41,1021,38,216,77,37,18541,265,43,1412,45,295,103,48]

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t21 : PLift (Closed A10 (path 13 2046)) :=
  ⟨hybrid_sound A10 31 20 (path 13 2046) hints_t21 [] (by decide +kernel)⟩

def hints_t33 : List ℤ := [63653492364945,513337952,157568,1298,63,149,43,4520,99,613,170,69,35,2087443,3277,131,239,57,85390,417,36,52,10578,115,2428,48,813,349,178,103,65,44,3385513813,310479,2207,85,227,61,6388,125,756,196,77,38,17515632,9279,265,49,472,95,35,660606,1196,74,107,70527,312,40,13897,120,4050,59,1538,34,704,370,216,136,92,65,48,36]

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t33 : PLift (Closed A10 (path 6 22)) :=
  ⟨hybrid_sound A10 31 45 (path 6 22) hints_t33 [] (by decide +kernel)⟩

def hints_t45 : List ℤ := [1403270826604268,292988868,196007,1298,65,142,40,6388,115,876,239,95,48,660606,2010,91,178,46,25152,227,34,3276,63,813,295,136,74,45,1500856901025,3993414,13897,251,43,945,37,196,69,33,29492,330,49,2207,57,443,148,67,36,14583453122,245697,2428,85,265,71,4050,102,472,125,50,513337952,34747,704,39,107,34,1020,45,162,52,40874088,8167,279,54,370,74,5641519,2677,136,170,40,1148104,1104,76,92,310479,537,48,55,104037,295,36,41142,178,18540,115,9279,79,5058,57,2958,43,1835,33,1196,813,573,417,312,239,186,148,120,99,82,69,59,50,44,38,34]

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t45 : PLift (Closed A10 (path 7 59)) :=
  ⟨hybrid_sound A10 31 86 (path 7 59) hints_t45 [] (by decide +kernel)⟩

def hints_t57 : List ℤ := [14583453122,3993414,7211,195,37,472,102,38,70526,443,36,57,6388,95,1298,35,417,178,91,53,34,5641518,8166,216,40,503,106,39,104037,537,41,65,9278,115,1835,42,573,238,120,69,44]

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t57 : PLift (Closed A10 (path 15 16382)) :=
  ⟨hybrid_sound A10 31 28 (path 15 16382) hints_t57 [] (by decide +kernel)⟩

def hints_t69 : List ℤ := [395696,4049,111,417,106,42,4519,115,472,120,47]

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t69 : PLift (Closed A10 (path 27 67108862)) :=
  ⟨hybrid_sound A10 31 15 (path 27 67108862) hints_t69 [] (by decide +kernel)⟩

def hints_t81 : List ℤ := [6388,265,53,279,57]

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t81 : PLift (Closed A10 (path 39 274877906942)) :=
  ⟨hybrid_sound A10 31 10 (path 39 274877906942) hints_t81 [] (by decide +kernel)⟩

def hints_t93 : List ℤ := [704,60,62]

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t93 : PLift (Closed A10 (path 51 1125899906842622)) :=
  ⟨hybrid_sound A10 31 8 (path 51 1125899906842622) hints_t93 [] (by decide +kernel)⟩

def hints_t105 : List ℤ := [178]

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t105 : PLift (Closed A10 (path 63 4611686018427387902)) :=
  ⟨hybrid_sound A10 31 6 (path 63 4611686018427387902) hints_t105 [] (by decide +kernel)⟩

def hints_t117 : List ℤ := [69]

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t117 : PLift (Closed A10 (path 75 18889465931478580854782)) :=
  ⟨hybrid_sound A10 31 5 (path 75 18889465931478580854782) hints_t117 [] (by decide +kernel)⟩

def hints_t129 : List ℤ := [34]

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t129 : PLift (Closed A10 (path 87 77371252455336267181195262)) :=
  ⟨hybrid_sound A10 31 4 (path 87 77371252455336267181195262) hints_t129 [] (by decide +kernel)⟩

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t141 : PLift (Closed A10 (path 99 316912650057057350374175801342)) :=
  ⟨hybrid_sound A10 31 4 (path 99 316912650057057350374175801342) [] [] (by decide +kernel)⟩

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t153 : PLift (Closed A10 (path 111 1298074214633706907132624082305022)) :=
  ⟨hybrid_sound A10 31 3 (path 111 1298074214633706907132624082305022) [] [] (by decide +kernel)⟩

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t165 : PLift (Closed A10 (path 123 5316911983139663491615228241121378302)) :=
  ⟨hybrid_sound A10 31 3 (path 123 5316911983139663491615228241121378302) [] [] (by decide +kernel)⟩

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t177 : PLift (Closed A10 (path 135 21778071482940061661655974875633165533182)) :=
  ⟨hybrid_sound A10 31 3 (path 135 21778071482940061661655974875633165533182) [] [] (by decide +kernel)⟩

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t189 : PLift (Closed A10 (path 147 89202980794122492566142873090593446023921662)) :=
  ⟨hybrid_sound A10 31 2 (path 147 89202980794122492566142873090593446023921662) [] [] (by decide +kernel)⟩

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t201 : PLift (Closed A10 (path 159 365375409332725729550921208179070754913983135742)) :=
  ⟨hybrid_sound A10 31 2 (path 159 365375409332725729550921208179070754913983135742) [] [] (by decide +kernel)⟩

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t213 : PLift (Closed A10 (path 171 1496577676626844588240573268701473812127674924007422)) :=
  ⟨hybrid_sound A10 31 2 (path 171 1496577676626844588240573268701473812127674924007422) [] [] (by decide +kernel)⟩

def hints_t225 : List ℤ := [63653492364946,40874088,58600,614,41,82,2677,69,444,137,59,157568,876,54,99,8167,121,1299,38,371,149,74,43,192796268244,1148105,6388,156,537,126,48,12103,196,34,1104,39,252,92,44,3385513814,104037,1412,61,178,52,2207,72,295,85,37,172233412,18541,473,80,657,35,116,40,17515633,5058,206,43,265,57,2867774,1835,107,131,33,660607,814,63,74,196007,418,41,47,70527,239,29493,149,13897,99,7212,69,4050,51,2428,39,1538,1021,705,504,371,280,216,170,137,111,92,77,65,56,48,42,37]

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t225 : PLift (Closed A10 (path 6 35)) :=
  ⟨hybrid_sound A10 31 97 (path 6 35) hints_t225 [] (by decide +kernel)⟩

def hints_t237 : List ℤ := [63653492364946,104043796,85391,814,48,103,3277,80,503,149,63,33,395696,1412,74,137,38,18541,187,2677,56,705,265,126,69,43,32560423793,660607,4050,121,370,92,37,9279,163,945,35,227,85,42,292988868,34747,657,39,99,1104,47,178,57,11802144,5058,196,41,280,61,1148105,1299,82,107,196007,472,43,52,48968,216,16020,116,6388,69,2958,45,1538,876,537,350,239,170,126,95,74,59,48,40,33]

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t237 : PLift (Closed A10 (path 6 45)) :=
  ⟨hybrid_sound A10 31 69 (path 6 45) hints_t237 [] (by decide +kernel)⟩

def hints_t249 : List ℤ := [58600,1104,51,155,48,1299,54,187,57]

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t249 : PLift (Closed A10 (path 17 98302)) :=
  ⟨hybrid_sound A10 31 15 (path 17 98302) hints_t249 [] (by decide +kernel)⟩

def hints_t262 : List ℤ := [928694555,508852,2207,92,206,54,13898,178,1679,45,418,156,74,42,1148105,2959,116,239,59,34748,280,41,4050,72,945,330,149,80,48]

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t262 : PLift (Closed A10 (path 8 222)) :=
  ⟨hybrid_sound A10 31 31 (path 8 222) hints_t262 [] (by decide +kernel)⟩

def hints_t274 : List ℤ := [192796268244,8093133,13898,280,48,814,36,163,58,85391,537,41,67,6389,99,1197,35,371,156,80,47,104043796,34748,574,37,86,1299,50,216,70,1538870,2208,107,170,43,104038,418,38,51,16020,137,4050,61,1412,33,614,312,179,111,75,53,39]

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t274 : PLift (Closed A10 (path 7 120)) :=
  ⟨hybrid_sound A10 31 47 (path 7 120) hints_t274 [] (by decide +kernel)⟩

def hints_t286 : List ℤ := [59328697160801685,76838158307,2867774,8167,196,37,574,126,47,34748,330,48,2959,65,614,206,92,50,104043796,29493,537,35,83,1105,46,187,61,2087444,2429,116,179,44,157569,504,43,58,25152,171,6389,77,2208,42,945,473,266,163,107,75,54,41,192796268244,3993415,10579,227,41,705,33,149,54,41143,371,53,3277,70,658,216,96,51,292988869,48968,757,43,107,34,1538,56,239,75,33,5641519,4050,163,35,252,58,395696,814,59,80,58600,266,36,13898,116,4520,61,1836,37,877,473,280,179,121,86,63,48,38]

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t286 : PLift (Closed A10 (path 9 510)) :=
  ⟨hybrid_sound A10 31 60 (path 9 510) hints_t286 [] (by decide +kernel)⟩

def hints_t298 : List ℤ := [17515633,48968,504,37,70,2678,68,473,149,65,35,58600,538,39,72,3277,75,574,179,77,41]

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t298 : PLift (Closed A10 (path 21 2097150)) :=
  ⟨hybrid_sound A10 31 26 (path 21 2097150) hints_t298 [] (by decide +kernel)⟩

def hints_t310 : List ℤ := [34748,814,42,126,41,877,43,137,44]

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t310 : PLift (Closed A10 (path 33 8589934590)) :=
  ⟨hybrid_sound A10 31 16 (path 33 8589934590) hints_t310 [] (by decide +kernel)⟩

def hints_t322 : List ℤ := [1836,116,121]

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t322 : PLift (Closed A10 (path 45 35184372088830)) :=
  ⟨hybrid_sound A10 31 12 (path 45 35184372088830) hints_t322 [] (by decide +kernel)⟩

def hints_t334 : List ℤ := [331,37,38]

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t334 : PLift (Closed A10 (path 57 144115188075855870)) :=
  ⟨hybrid_sound A10 31 9 (path 57 144115188075855870) hints_t334 [] (by decide +kernel)⟩

def hints_t346 : List ℤ := [107]

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t346 : PLift (Closed A10 (path 69 590295810358705651710)) :=
  ⟨hybrid_sound A10 31 8 (path 69 590295810358705651710) hints_t346 [] (by decide +kernel)⟩

def hints_t358 : List ℤ := [48]

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t358 : PLift (Closed A10 (path 81 2417851639229258349412350)) :=
  ⟨hybrid_sound A10 31 6 (path 81 2417851639229258349412350) hints_t358 [] (by decide +kernel)⟩

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t370 : PLift (Closed A10 (path 93 9903520314283042199192993790)) :=
  ⟨hybrid_sound A10 31 6 (path 93 9903520314283042199192993790) [] [] (by decide +kernel)⟩

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t382 : PLift (Closed A10 (path 105 40564819207303340847894502572030)) :=
  ⟨hybrid_sound A10 31 5 (path 105 40564819207303340847894502572030) [] [] (by decide +kernel)⟩

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t394 : PLift (Closed A10 (path 117 166153499473114484112975882535043070)) :=
  ⟨hybrid_sound A10 31 4 (path 117 166153499473114484112975882535043070) [] [] (by decide +kernel)⟩

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t406 : PLift (Closed A10 (path 129 680564733841876926926749214863536422910)) :=
  ⟨hybrid_sound A10 31 4 (path 129 680564733841876926926749214863536422910) [] [] (by decide +kernel)⟩

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t418 : PLift (Closed A10 (path 141 2787593149816327892691964784081045188247550)) :=
  ⟨hybrid_sound A10 31 4 (path 141 2787593149816327892691964784081045188247550) [] [] (by decide +kernel)⟩

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t430 : PLift (Closed A10 (path 153 11417981541647679048466287755595961091061972990)) :=
  ⟨hybrid_sound A10 31 3 (path 153 11417981541647679048466287755595961091061972990) [] [] (by decide +kernel)⟩

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t442 : PLift (Closed A10 (path 165 46768052394588893382517914646921056628989841375230)) :=
  ⟨hybrid_sound A10 31 3 (path 165 46768052394588893382517914646921056628989841375230) [] [] (by decide +kernel)⟩

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t454 : PLift (Closed A10 (path 177 191561942608236107294793378393788647952342390272950270)) :=
  ⟨hybrid_sound A10 31 3 (path 177 191561942608236107294793378393788647952342390272950270) [] [] (by decide +kernel)⟩

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t466 : PLift (Closed A10 (path 189 784637716923335095479473677900958302012794430558004314110)) :=
  ⟨hybrid_sound A10 31 2 (path 189 784637716923335095479473677900958302012794430558004314110) [] [] (by decide +kernel)⟩

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t478 : PLift (Closed A10 (path 201 3213876088517980551083924184682325205044405987565585670602750)) :=
  ⟨hybrid_sound A10 31 2 (path 201 3213876088517980551083924184682325205044405987565585670602750) [] [] (by decide +kernel)⟩

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t490 : PLift (Closed A10 (path 213 13164036458569648337239753460458804039861886925068638906788872190)) :=
  ⟨hybrid_sound A10 31 2 (path 213 13164036458569648337239753460458804039861886925068638906788872190) [] [] (by decide +kernel)⟩

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t502 : PLift (Closed A10 (path 225 53919893334301279589334030174039261347274288845081144962207220498430)) :=
  ⟨hybrid_sound A10 31 2 (path 225 53919893334301279589334030174039261347274288845081144962207220498430) [] [] (by decide +kernel)⟩

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t514 : PLift (Closed A10 (path 237 220855883097298041197912187592864814478435487109452369765200775161577470)) :=
  ⟨hybrid_sound A10 31 2 (path 237 220855883097298041197912187592864814478435487109452369765200775161577470) [] [] (by decide +kernel)⟩

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t526 : PLift (Closed A10 (path 249 904625697166532776746648320380374280103671755200316906558262375061821325310)) :=
  ⟨hybrid_sound A10 31 2 (path 249 904625697166532776746648320380374280103671755200316906558262375061821325310) [] [] (by decide +kernel)⟩

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t538 : PLift (Closed A10 (path 261 3705346855594118253554271520278013051304639509300498049262642688253220148477950)) :=
  ⟨hybrid_sound A10 31 2 (path 261 3705346855594118253554271520278013051304639509300498049262642688253220148477950) [] [] (by decide +kernel)⟩

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t550 : PLift (Closed A10 (path 273 15177100720513508366558296147058741458143803430094840009779784451085189728165691390)) :=
  ⟨hybrid_sound A10 31 2 (path 273 15177100720513508366558296147058741458143803430094840009779784451085189728165691390) [] [] (by decide +kernel)⟩

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t562 : PLift (Closed A10 (path 285 62165404551223330269422781018352605012557018849668464680057997111644937126566671941630)) :=
  ⟨hybrid_sound A10 31 1 (path 285 62165404551223330269422781018352605012557018849668464680057997111644937126566671941630) [] [] (by decide +kernel)⟩

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t574 : PLift (Closed A10 (path 297 254629497041810760783555711051172270131433549208242031329517556169297662470417088272924670)) :=
  ⟨hybrid_sound A10 31 1 (path 297 254629497041810760783555711051172270131433549208242031329517556169297662470417088272924670) [] [] (by decide +kernel)⟩

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t586 : PLift (Closed A10 (path 309 1042962419883256876169444192465601618458351817556959360325703910069443225478828393565899456510)) :=
  ⟨hybrid_sound A10 31 1 (path 309 1042962419883256876169444192465601618458351817556959360325703910069443225478828393565899456510) [] [] (by decide +kernel)⟩

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t598 : PLift (Closed A10 (path 321 4271974071841820164790043412339104229205409044713305539894083215644439451561281100045924173873150)) :=
  ⟨hybrid_sound A10 31 1 (path 321 4271974071841820164790043412339104229205409044713305539894083215644439451561281100045924173873150) [] [] (by decide +kernel)⟩

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t610 : PLift (Closed A10 (path 333 17498005798264095394980017816940970922825355447145699491406164851279623993595007385788105416184430590)) :=
  ⟨hybrid_sound A10 31 1 (path 333 17498005798264095394980017816940970922825355447145699491406164851279623993595007385788105416184430590) [] [] (by decide +kernel)⟩

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t622 : PLift (Closed A10 (path 345 71671831749689734737838152978190216899892655911508785116799651230841339877765150252188079784691427704830)) :=
  ⟨hybrid_sound A10 31 1 (path 345 71671831749689734737838152978190216899892655911508785116799651230841339877765150252188079784691427704830) [] [] (by decide +kernel)⟩

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t634 : PLift (Closed A10 (path 357 293567822846729153486185074598667128421960318613539983838411371441526128139326055432962374798096087878991870)) :=
  ⟨hybrid_sound A10 31 1 (path 357 293567822846729153486185074598667128421960318613539983838411371441526128139326055432962374798096087878991870) [] [] (by decide +kernel)⟩

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t646 : PLift (Closed A10 (path 369 1202453802380202612679414065556140558016349465041059773802132977424491020858679523053413887173001575952350707710)) :=
  ⟨hybrid_sound A10 31 1 (path 369 1202453802380202612679414065556140558016349465041059773802132977424491020858679523053413887173001575952350707710) [] [] (by decide +kernel)⟩

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t658 : PLift (Closed A10 (path 381 4925250774549309901534880012517951725634967408808180833493536675530715221437151326426783281860614455100828498788350)) :=
  ⟨hybrid_sound A10 31 1 (path 381 4925250774549309901534880012517951725634967408808180833493536675530715221437151326426783281860614455100828498788350) [] [] (by decide +kernel)⟩

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t670 : PLift (Closed A10 (path 393 20173827172553973356686868531273530268200826506478308693989526222973809547006571833044104322501076808092993531037089790)) :=
  ⟨hybrid_sound A10 31 1 (path 393 20173827172553973356686868531273530268200826506478308693989526222973809547006571833044104322501076808092993531037089790) [] [] (by decide +kernel)⟩

end A144743Vieta

namespace A144743Vieta

def hints_t10 : List ℤ := [76838158306,5641519,10578,239,43,657,136,49,70527,472,37,61,5676,92,1104,33,349,149,77,45,40874088,21548,417,67,945,40,170,57,660607,1412,79,125,34,48968,280,38,8167,95,2207,44,814,370,196,116,74,51,36]

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t10 : PLift (Closed A10 (path 6 10)) :=
  ⟨hybrid_sound A10 31 38 (path 6 10) hints_t10 [] (by decide +kernel)⟩

def hints_t22 : List ℤ := [866272,6388,149,574,136,52,8167,163,757,178,67,33]

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t22 : PLift (Closed A10 (path 14 4094)) :=
  ⟨hybrid_sound A10 31 19 (path 14 4094) hints_t22 [] (by decide +kernel)⟩

def hints_t34 : List ℤ := [76838158306,8093132,12102,265,46,704,33,142,51,104037,574,43,69,8167,111,1538,39,472,196,99,57,36,26488400,18540,370,61,876,38,162,55,395696,1104,67,107,29492,216,5058,74,1412,35,537,251,136,82,54,37]

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t34 : PLift (Closed A10 (path 7 46)) :=
  ⟨hybrid_sound A10 31 35 (path 7 46) hints_t34 [] (by decide +kernel)⟩

def hints_t46 : List ℤ := [8309025104300481,3385513813,660606,2958,107,265,67,13897,186,1538,44,370,136,65,36,5641518,6388,196,38,393,85,157568,613,46,69,16020,148,3276,57,1020,417,205,115,71,48,34,517862541348,3993414,12102,239,41,813,34,170,61,34747,349,50,2677,63,537,178,79,42,1739753386,104037,1298,59,162,48,2428,74,330,95,40,40874088,10578,312,57,472,91,33,2867773,2207,115,155,38,395696,704,55,69,85390,295,37,25152,148,9279,85,4049,54,2010,36,1104,657,417,279,196,142,107,82,65,52,42,35]

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t46 : PLift (Closed A10 (path 7 60)) :=
  ⟨hybrid_sound A10 31 61 (path 7 60) hints_t46 [] (by decide +kernel)⟩

def hints_t58 : List ℤ := [3385513813,1538869,4049,136,312,74,34747,295,42,3638,69,813,279,125,67,40,2087443,4519,148,330,76,48967,349,47,5057,82,1104,370,162,85,50,33]

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t58 : PLift (Closed A10 (path 16 32766)) :=
  ⟨hybrid_sound A10 31 26 (path 16 32766) hints_t58 [] (by decide +kernel)⟩

def hints_t70 : List ℤ := [245697,2958,91,330,88,36,3276,95,370,98,40]

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t70 : PLift (Closed A10 (path 28 134217726)) :=
  ⟨hybrid_sound A10 31 15 (path 28 134217726) hints_t70 [] (by decide +kernel)⟩

def hints_t82 : List ℤ := [5057,227,47,238,50]

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t82 : PLift (Closed A10 (path 40 549755813886)) :=
  ⟨hybrid_sound A10 31 10 (path 40 549755813886) hints_t82 [] (by decide +kernel)⟩

def hints_t94 : List ℤ := [613,55,57]

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t94 : PLift (Closed A10 (path 52 2251799813685246)) :=
  ⟨hybrid_sound A10 31 8 (path 52 2251799813685246) hints_t94 [] (by decide +kernel)⟩

def hints_t106 : List ℤ := [162]

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t106 : PLift (Closed A10 (path 64 9223372036854775806)) :=
  ⟨hybrid_sound A10 31 6 (path 64 9223372036854775806) hints_t106 [] (by decide +kernel)⟩

def hints_t118 : List ℤ := [64]

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t118 : PLift (Closed A10 (path 76 37778931862957161709566)) :=
  ⟨hybrid_sound A10 31 5 (path 76 37778931862957161709566) hints_t118 [] (by decide +kernel)⟩

def hints_t130 : List ℤ := [33]

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t130 : PLift (Closed A10 (path 88 154742504910672534362390526)) :=
  ⟨hybrid_sound A10 31 4 (path 88 154742504910672534362390526) hints_t130 [] (by decide +kernel)⟩

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t142 : PLift (Closed A10 (path 100 633825300114114700748351602686)) :=
  ⟨hybrid_sound A10 31 4 (path 100 633825300114114700748351602686) [] [] (by decide +kernel)⟩

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t154 : PLift (Closed A10 (path 112 2596148429267413814265248164610046)) :=
  ⟨hybrid_sound A10 31 3 (path 112 2596148429267413814265248164610046) [] [] (by decide +kernel)⟩

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t166 : PLift (Closed A10 (path 124 10633823966279326983230456482242756606)) :=
  ⟨hybrid_sound A10 31 3 (path 124 10633823966279326983230456482242756606) [] [] (by decide +kernel)⟩

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t178 : PLift (Closed A10 (path 136 43556142965880123323311949751266331066366)) :=
  ⟨hybrid_sound A10 31 3 (path 136 43556142965880123323311949751266331066366) [] [] (by decide +kernel)⟩

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t190 : PLift (Closed A10 (path 148 178405961588244985132285746181186892047843326)) :=
  ⟨hybrid_sound A10 31 2 (path 148 178405961588244985132285746181186892047843326) [] [] (by decide +kernel)⟩

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t202 : PLift (Closed A10 (path 160 730750818665451459101842416358141509827966271486)) :=
  ⟨hybrid_sound A10 31 2 (path 160 730750818665451459101842416358141509827966271486) [] [] (by decide +kernel)⟩

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t214 : PLift (Closed A10 (path 172 2993155353253689176481146537402947624255349848014846)) :=
  ⟨hybrid_sound A10 31 2 (path 172 2993155353253689176481146537402947624255349848014846) [] [] (by decide +kernel)⟩

def hints_t226 : List ℤ := [59328697160801685,32560423793,2087444,6388,170,33,473,107,41,29493,295,44,2677,61,574,196,89,48,40874088,18541,393,65,814,38,149,51,866272,1538,85,131,35,70527,330,43,12103,116,3277,54,1197,537,280,163,103,70,49,37,517862541349,5641519,13898,265,45,876,37,178,63,48968,418,34,57,3638,74,705,227,99,52,928694555,85391,1104,54,143,43,2207,70,312,92,40,17515633,7212,239,47,371,77,1148105,1412,85,116,157568,444,41,51,34747,187,10578,95,4050,56,1835,36,945,537,330,216,149,107,80,61,48,39]

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t226 : PLift (Closed A10 (path 5 18)) :=
  ⟨hybrid_sound A10 31 62 (path 5 18) hints_t226 [] (by decide +kernel)⟩

def hints_t238 : List ℤ := [8309025104300482,14583453123,1148105,4520,137,370,89,35,18541,227,37,1835,49,417,149,69,39,26488401,13897,330,57,657,33,126,44,660607,1299,77,116,58600,295,40,10578,107,2958,51,1104,503,265,156,99,67,48,36,76838158307,2087444,7212,178,34,537,120,45,25152,280,43,2207,56,472,163,74,41,172233412,34747,614,38,92,1197,48,196,63,3993415,3277,142,216,51,310480,705,54,72,48968,239,33,12103,107,4050,57,1679,35,814,444,265,170,116,82,61,47,37]

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t238 : PLift (Closed A10 (path 6 46)) :=
  ⟨hybrid_sound A10 31 54 (path 6 46) hints_t238 [] (by decide +kernel)⟩

def hints_t250 : List ℤ := [29493,705,38,111,37,814,41,131,43]

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t250 : PLift (Closed A10 (path 18 196606)) :=
  ⟨hybrid_sound A10 31 14 (path 18 196606) hints_t250 [] (by decide +kernel)⟩

def hints_t263 : List ℤ := [40874088,70527,657,43,86,3277,77,537,163,70,37,127593,814,51,95,6388,107,1021,33,295,121,61,36]

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t263 : PLift (Closed A10 (path 9 446)) :=
  ⟨hybrid_sound A10 31 26 (path 9 446) hints_t263 [] (by decide +kernel)⟩

def hints_t275 : List ℤ := [63653492364946,64455508,70527,705,44,92,2959,75,473,143,61,33,245697,1104,63,116,33,12103,149,1836,46,504,196,96,54,34,76838158307,866272,5058,137,444,107,42,10579,179,1021,37,239,89,43,928694555,58600,945,48,131,41,1538,58,227,70,40874088,9279,296,56,418,83,3993415,2429,126,163,40,660607,877,65,80,157569,393,39,46,48968,206,18541,121,8167,77,4050,53,2208,38,1299,814,537,371,265,196,149,116,92,75,61,51,43,37]

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t275 : PLift (Closed A10 (path 7 121)) :=
  ⟨hybrid_sound A10 31 87 (path 7 121) hints_t275 [] (by decide +kernel)⟩

def hints_t287 : List ℤ := [1403270826604269,6868035733,660607,3277,112,296,75,12103,179,1299,41,312,116,56,17515633,10579,280,51,537,107,39,508852,1105,70,103,48968,266,37,9279,99,2678,48,1021,473,252,149,96,65,47,35,14583453123,866272,4050,126,350,86,34,13898,196,33,1412,43,330,121,58,33,40874088,16020,371,63,705,35,131,46,1148105,1679,92,137,36,104038,393,37,48,18541,143,5058,68,1836,38,814,418,239,149,99,70,51,39]

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t287 : PLift (Closed A10 (path 10 1022)) :=
  ⟨hybrid_sound A10 31 54 (path 10 1022) hints_t287 [] (by decide +kernel)⟩

def hints_t299 : List ℤ := [8093133,29493,371,56,1836,54,350,116,53,34748,393,58,2208,60,418,137,61,33]

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t299 : PLift (Closed A10 (path 22 4194302)) :=
  ⟨hybrid_sound A10 31 25 (path 22 4194302) hints_t299 [] (by decide +kernel)⟩

def hints_t311 : List ℤ := [25152,658,37,107,36,705,38,116,39]

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t311 : PLift (Closed A10 (path 34 17179869182)) :=
  ⟨hybrid_sound A10 31 16 (path 34 17179869182) hints_t311 [] (by decide +kernel)⟩

def hints_t323 : List ℤ := [1539,103,107]

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t323 : PLift (Closed A10 (path 46 70368744177662)) :=
  ⟨hybrid_sound A10 31 12 (path 46 70368744177662) hints_t323 [] (by decide +kernel)⟩

def hints_t335 : List ℤ := [296,34,35]

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t335 : PLift (Closed A10 (path 58 288230376151711742)) :=
  ⟨hybrid_sound A10 31 9 (path 58 288230376151711742) hints_t335 [] (by decide +kernel)⟩

def hints_t347 : List ℤ := [99]

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t347 : PLift (Closed A10 (path 70 1180591620717411303422)) :=
  ⟨hybrid_sound A10 31 8 (path 70 1180591620717411303422) hints_t347 [] (by decide +kernel)⟩

def hints_t359 : List ℤ := [46]

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t359 : PLift (Closed A10 (path 82 4835703278458516698824702)) :=
  ⟨hybrid_sound A10 31 6 (path 82 4835703278458516698824702) hints_t359 [] (by decide +kernel)⟩

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t371 : PLift (Closed A10 (path 94 19807040628566084398385987582)) :=
  ⟨hybrid_sound A10 31 6 (path 94 19807040628566084398385987582) [] [] (by decide +kernel)⟩

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t383 : PLift (Closed A10 (path 106 81129638414606681695789005144062)) :=
  ⟨hybrid_sound A10 31 5 (path 106 81129638414606681695789005144062) [] [] (by decide +kernel)⟩

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t395 : PLift (Closed A10 (path 118 332306998946228968225951765070086142)) :=
  ⟨hybrid_sound A10 31 4 (path 118 332306998946228968225951765070086142) [] [] (by decide +kernel)⟩

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t407 : PLift (Closed A10 (path 130 1361129467683753853853498429727072845822)) :=
  ⟨hybrid_sound A10 31 4 (path 130 1361129467683753853853498429727072845822) [] [] (by decide +kernel)⟩

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t419 : PLift (Closed A10 (path 142 5575186299632655785383929568162090376495102)) :=
  ⟨hybrid_sound A10 31 3 (path 142 5575186299632655785383929568162090376495102) [] [] (by decide +kernel)⟩

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t431 : PLift (Closed A10 (path 154 22835963083295358096932575511191922182123945982)) :=
  ⟨hybrid_sound A10 31 3 (path 154 22835963083295358096932575511191922182123945982) [] [] (by decide +kernel)⟩

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t443 : PLift (Closed A10 (path 166 93536104789177786765035829293842113257979682750462)) :=
  ⟨hybrid_sound A10 31 3 (path 166 93536104789177786765035829293842113257979682750462) [] [] (by decide +kernel)⟩

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t455 : PLift (Closed A10 (path 178 383123885216472214589586756787577295904684780545900542)) :=
  ⟨hybrid_sound A10 31 3 (path 178 383123885216472214589586756787577295904684780545900542) [] [] (by decide +kernel)⟩

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t467 : PLift (Closed A10 (path 190 1569275433846670190958947355801916604025588861116008628222)) :=
  ⟨hybrid_sound A10 31 2 (path 190 1569275433846670190958947355801916604025588861116008628222) [] [] (by decide +kernel)⟩

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t479 : PLift (Closed A10 (path 202 6427752177035961102167848369364650410088811975131171341205502)) :=
  ⟨hybrid_sound A10 31 2 (path 202 6427752177035961102167848369364650410088811975131171341205502) [] [] (by decide +kernel)⟩

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t491 : PLift (Closed A10 (path 214 26328072917139296674479506920917608079723773850137277813577744382)) :=
  ⟨hybrid_sound A10 31 2 (path 214 26328072917139296674479506920917608079723773850137277813577744382) [] [] (by decide +kernel)⟩

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t503 : PLift (Closed A10 (path 226 107839786668602559178668060348078522694548577690162289924414440996862)) :=
  ⟨hybrid_sound A10 31 2 (path 226 107839786668602559178668060348078522694548577690162289924414440996862) [] [] (by decide +kernel)⟩

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t515 : PLift (Closed A10 (path 238 441711766194596082395824375185729628956870974218904739530401550323154942)) :=
  ⟨hybrid_sound A10 31 2 (path 238 441711766194596082395824375185729628956870974218904739530401550323154942) [] [] (by decide +kernel)⟩

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t527 : PLift (Closed A10 (path 250 1809251394333065553493296640760748560207343510400633813116524750123642650622)) :=
  ⟨hybrid_sound A10 31 2 (path 250 1809251394333065553493296640760748560207343510400633813116524750123642650622) [] [] (by decide +kernel)⟩

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t539 : PLift (Closed A10 (path 262 7410693711188236507108543040556026102609279018600996098525285376506440296955902)) :=
  ⟨hybrid_sound A10 31 2 (path 262 7410693711188236507108543040556026102609279018600996098525285376506440296955902) [] [] (by decide +kernel)⟩

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t551 : PLift (Closed A10 (path 274 30354201441027016733116592294117482916287606860189680019559568902170379456331382782)) :=
  ⟨hybrid_sound A10 31 2 (path 274 30354201441027016733116592294117482916287606860189680019559568902170379456331382782) [] [] (by decide +kernel)⟩

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t563 : PLift (Closed A10 (path 286 124330809102446660538845562036705210025114037699336929360115994223289874253133343883262)) :=
  ⟨hybrid_sound A10 31 1 (path 286 124330809102446660538845562036705210025114037699336929360115994223289874253133343883262) [] [] (by decide +kernel)⟩

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t575 : PLift (Closed A10 (path 298 509258994083621521567111422102344540262867098416484062659035112338595324940834176545849342)) :=
  ⟨hybrid_sound A10 31 1 (path 298 509258994083621521567111422102344540262867098416484062659035112338595324940834176545849342) [] [] (by decide +kernel)⟩

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t587 : PLift (Closed A10 (path 310 2085924839766513752338888384931203236916703635113918720651407820138886450957656787131798913022)) :=
  ⟨hybrid_sound A10 31 1 (path 310 2085924839766513752338888384931203236916703635113918720651407820138886450957656787131798913022) [] [] (by decide +kernel)⟩

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t599 : PLift (Closed A10 (path 322 8543948143683640329580086824678208458410818089426611079788166431288878903122562200091848347746302)) :=
  ⟨hybrid_sound A10 31 1 (path 322 8543948143683640329580086824678208458410818089426611079788166431288878903122562200091848347746302) [] [] (by decide +kernel)⟩

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t611 : PLift (Closed A10 (path 334 34996011596528190789960035633881941845650710894291398982812329702559247987190014771576210832368861182)) :=
  ⟨hybrid_sound A10 31 1 (path 334 34996011596528190789960035633881941845650710894291398982812329702559247987190014771576210832368861182) [] [] (by decide +kernel)⟩

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t623 : PLift (Closed A10 (path 346 143343663499379469475676305956380433799785311823017570233599302461682679755530300504376159569382855409662)) :=
  ⟨hybrid_sound A10 31 1 (path 346 143343663499379469475676305956380433799785311823017570233599302461682679755530300504376159569382855409662) [] [] (by decide +kernel)⟩

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t635 : PLift (Closed A10 (path 358 587135645693458306972370149197334256843920637227079967676822742883052256278652110865924749596192175757983742)) :=
  ⟨hybrid_sound A10 31 1 (path 358 587135645693458306972370149197334256843920637227079967676822742883052256278652110865924749596192175757983742) [] [] (by decide +kernel)⟩

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t647 : PLift (Closed A10 (path 370 2404907604760405225358828131112281116032698930082119547604265954848982041717359046106827774346003151904701415422)) :=
  ⟨hybrid_sound A10 31 1 (path 370 2404907604760405225358828131112281116032698930082119547604265954848982041717359046106827774346003151904701415422) [] [] (by decide +kernel)⟩

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t659 : PLift (Closed A10 (path 382 9850501549098619803069760025035903451269934817616361666987073351061430442874302652853566563721228910201656997576702)) :=
  ⟨hybrid_sound A10 31 1 (path 382 9850501549098619803069760025035903451269934817616361666987073351061430442874302652853566563721228910201656997576702) [] [] (by decide +kernel)⟩

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t671 : PLift (Closed A10 (path 394 40347654345107946713373737062547060536401653012956617387979052445947619094013143666088208645002153616185987062074179582)) :=
  ⟨hybrid_sound A10 31 1 (path 394 40347654345107946713373737062547060536401653012956617387979052445947619094013143666088208645002153616185987062074179582) [] [] (by decide +kernel)⟩

end A144743Vieta

namespace A144743Vieta

def hints_t11 : List ℤ := [278581250311394,104043796,104037,876,51,107,4050,88,614,178,74,38,310479,1299,69,131,36,13897,163,2011,48,537,206,99,55,35,517862541349,2087443,9279,196,36,705,155,57,18541,251,40,1538,46,330,116,54,6868035732,157568,1835,72,216,61,2958,85,370,103,43,292988868,25152,574,35,92,814,39,136,45,26488400,6388,239,48,312,65,3993414,2207,120,149,36,866272,945,69,82,245697,472,44,51,85391,265,34,34747,163,16020,107,8167,74,4520,54,2677,40,1678,1104,757,537,393,295,227,178,142,116,95,79,67,57,49,43,37,33]

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t11 : PLift (Closed A10 (path 6 11)) :=
  ⟨hybrid_sound A10 31 91 (path 6 11) hints_t11 [] (by decide +kernel)⟩

def hints_t23 : List ℤ := [310479,3277,99,349,92,37,4050,107,444,116,47]

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t23 : PLift (Closed A10 (path 15 8190)) :=
  ⟨hybrid_sound A10 31 17 (path 15 8190) hints_t23 [] (by decide +kernel)⟩

def hints_t35 : List ℤ := [928694555,508852,2207,92,205,54,13897,178,1678,45,417,155,74,41,1148104,2958,115,239,59,34747,280,40,4050,72,945,330,149,79,48]

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t35 : PLift (Closed A10 (path 8 94)) :=
  ⟨hybrid_sound A10 31 28 (path 8 94) hints_t35 [] (by decide +kernel)⟩

def hints_t47 : List ℤ := [59328697160801684,6868035732,1148104,4049,130,330,79,21547,239,37,2207,54,503,178,82,45,8093132,8167,227,42,472,99,36,196007,704,50,76,18540,162,3638,61,1104,443,216,120,74,49,34,4736243887165,11802144,25152,370,57,1412,48,265,88,40,70526,537,39,69,4519,85,813,251,107,55,33,14583453122,310479,2677,91,279,74,5058,115,573,148,59,292988868,29492,613,36,95,945,42,155,50,17515632,5676,216,44,295,63,2087443,1678,99,125,395696,657,54,65,104037,312,33,38,34747,170,13897,102,6388,67,3276,46,1835,34,1104,704,472,330,239,178,136,107,85,69,57,48,40,34]

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t47 : PLift (Closed A10 (path 7 61)) :=
  ⟨hybrid_sound A10 31 72 (path 7 61) hints_t47 [] (by decide +kernel)⟩

def hints_t59 : List ℤ := [928694554,660606,2428,99,216,55,18540,205,33,2207,52,537,195,91,50,866271,2677,106,227,57,25151,238,36,2958,60,704,251,115,62,38]

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t59 : PLift (Closed A10 (path 17 65534)) :=
  ⟨hybrid_sound A10 31 25 (path 17 65534) hints_t59 [] (by decide +kernel)⟩

def hints_t71 : List ℤ := [157568,2207,76,265,74,2428,79,295,82,34]

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t71 : PLift (Closed A10 (path 29 268435454)) :=
  ⟨hybrid_sound A10 31 14 (path 29 268435454) hints_t71 [] (by decide +kernel)⟩

def hints_t83 : List ℤ := [4049,195,42,205,45]

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t83 : PLift (Closed A10 (path 41 1099511627774)) :=
  ⟨hybrid_sound A10 31 10 (path 41 1099511627774) hints_t83 [] (by decide +kernel)⟩

def hints_t95 : List ℤ := [537,50,52]

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t95 : PLift (Closed A10 (path 53 4503599627370494)) :=
  ⟨hybrid_sound A10 31 8 (path 53 4503599627370494) hints_t95 [] (by decide +kernel)⟩

def hints_t107 : List ℤ := [148]

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t107 : PLift (Closed A10 (path 65 18446744073709551614)) :=
  ⟨hybrid_sound A10 31 6 (path 65 18446744073709551614) hints_t107 [] (by decide +kernel)⟩

def hints_t119 : List ℤ := [60]

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t119 : PLift (Closed A10 (path 77 75557863725914323419134)) :=
  ⟨hybrid_sound A10 31 5 (path 77 75557863725914323419134) hints_t119 [] (by decide +kernel)⟩

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t131 : PLift (Closed A10 (path 89 309485009821345068724781054)) :=
  ⟨hybrid_sound A10 31 4 (path 89 309485009821345068724781054) [] [] (by decide +kernel)⟩

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t143 : PLift (Closed A10 (path 101 1267650600228229401496703205374)) :=
  ⟨hybrid_sound A10 31 4 (path 101 1267650600228229401496703205374) [] [] (by decide +kernel)⟩

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t155 : PLift (Closed A10 (path 113 5192296858534827628530496329220094)) :=
  ⟨hybrid_sound A10 31 3 (path 113 5192296858534827628530496329220094) [] [] (by decide +kernel)⟩

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t167 : PLift (Closed A10 (path 125 21267647932558653966460912964485513214)) :=
  ⟨hybrid_sound A10 31 3 (path 125 21267647932558653966460912964485513214) [] [] (by decide +kernel)⟩

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t179 : PLift (Closed A10 (path 137 87112285931760246646623899502532662132734)) :=
  ⟨hybrid_sound A10 31 3 (path 137 87112285931760246646623899502532662132734) [] [] (by decide +kernel)⟩

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t191 : PLift (Closed A10 (path 149 356811923176489970264571492362373784095686654)) :=
  ⟨hybrid_sound A10 31 2 (path 149 356811923176489970264571492362373784095686654) [] [] (by decide +kernel)⟩

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t203 : PLift (Closed A10 (path 161 1461501637330902918203684832716283019655932542974)) :=
  ⟨hybrid_sound A10 31 2 (path 161 1461501637330902918203684832716283019655932542974) [] [] (by decide +kernel)⟩

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t215 : PLift (Closed A10 (path 173 5986310706507378352962293074805895248510699696029694)) :=
  ⟨hybrid_sound A10 31 2 (path 173 5986310706507378352962293074805895248510699696029694) [] [] (by decide +kernel)⟩

def hints_t227 : List ℤ := [4736243887165,104043796,58600,705,43,95,2207,65,350,107,47,660607,1679,86,149,40,34747,252,37,5058,77,1299,34,473,216,116,70,45,513337952,104037,1104,56,137,41,2959,80,418,121,51,3993415,4050,156,33,265,61,196007,614,48,67,25152,178,5676,74,1835,39,757,371,206,126,83,57,42]

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t227 : PLift (Closed A10 (path 6 38)) :=
  ⟨hybrid_sound A10 31 45 (path 6 38) hints_t227 [] (by decide +kernel)⟩

def hints_t239 : List ℤ := [16448263698831,292988868,104037,1021,54,126,38,3277,82,472,136,57,1538869,2677,116,206,51,70527,370,34,48,9279,107,2207,45,757,330,170,99,63,43,928694555,157568,1412,65,163,47,4050,95,537,149,61,5641519,5058,178,37,312,69,245697,705,52,74,29493,196,6388,80,2011,41,814,393,216,131,85,59,43]

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t239 : PLift (Closed A10 (path 7 94)) :=
  ⟨hybrid_sound A10 31 44 (path 7 94) hints_t239 [] (by decide +kernel)⟩

def hints_t252 : List ℤ := [76838158307,3993415,9279,216,40,614,131,48,48968,393,33,54,4050,77,814,265,116,61,37,64455508,25152,473,74,1021,43,178,59,1148105,1835,96,149,39,85391,371,35,47,13898,126,3638,57,1299,574,296,170,107,72,51,38]

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t252 : PLift (Closed A10 (path 6 48)) :=
  ⟨hybrid_sound A10 31 46 (path 6 48) hints_t252 [] (by decide +kernel)⟩

def hints_t264 : List ℤ := [3993415,16020,265,44,1104,41,227,80,38,25152,312,48,1835,52,371,126,57]

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t264 : PLift (Closed A10 (path 10 894)) :=
  ⟨hybrid_sound A10 31 23 (path 10 894) hints_t264 [] (by decide +kernel)⟩

def hints_t276 : List ℤ := [517862541349,17515633,21548,371,59,1104,43,206,70,33,157569,757,51,86,10579,131,1836,44,537,216,107,61,39,172233412,48968,705,42,99,1679,58,265,83,37,2087444,2677,121,196,48,127593,473,41,56,18541,149,4520,65,1538,35,657,330,187,116,77,54,40]

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t276 : PLift (Closed A10 (path 7 122)) :=
  ⟨hybrid_sound A10 31 48 (path 7 122) hints_t276 [] (by decide +kernel)⟩

def hints_t288 : List ℤ := [63653492364946,928694555,196007,1539,70,171,48,5058,107,658,179,72,37,3993415,4520,163,34,296,68,157569,574,46,65,18541,156,4050,63,1299,33,538,266,149,92,61,43,1739753386,245697,1836,77,196,54,5676,116,705,187,75,38,8093133,6389,206,41,371,80,310480,814,58,83,34748,216,7212,86,2208,43,877,418,227,137,89,61,44,33]

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t288 : PLift (Closed A10 (path 11 2046)) :=
  ⟨hybrid_sound A10 31 49 (path 11 2046) hints_t288 [] (by decide +kernel)⟩

def hints_t300 : List ℤ := [3993415,18541,280,46,1299,44,266,92,43,21548,296,47,1539,48,313,107,50]

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t300 : PLift (Closed A10 (path 23 8388606)) :=
  ⟨hybrid_sound A10 31 24 (path 23 8388606) hints_t300 [] (by decide +kernel)⟩

def hints_t312 : List ℤ := [18541,538,33,92,574,34,99,34]

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t312 : PLift (Closed A10 (path 35 34359738366)) :=
  ⟨hybrid_sound A10 31 16 (path 35 34359738366) hints_t312 [] (by decide +kernel)⟩

def hints_t324 : List ℤ := [1299,92,96]

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t324 : PLift (Closed A10 (path 47 140737488355326)) :=
  ⟨hybrid_sound A10 31 11 (path 47 140737488355326) hints_t324 [] (by decide +kernel)⟩

def hints_t336 : List ℤ := [266,33]

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t336 : PLift (Closed A10 (path 59 576460752303423486)) :=
  ⟨hybrid_sound A10 31 9 (path 59 576460752303423486) hints_t336 [] (by decide +kernel)⟩

def hints_t348 : List ℤ := [92]

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t348 : PLift (Closed A10 (path 71 2361183241434822606846)) :=
  ⟨hybrid_sound A10 31 7 (path 71 2361183241434822606846) hints_t348 [] (by decide +kernel)⟩

def hints_t360 : List ℤ := [43]

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t360 : PLift (Closed A10 (path 83 9671406556917033397649406)) :=
  ⟨hybrid_sound A10 31 6 (path 83 9671406556917033397649406) hints_t360 [] (by decide +kernel)⟩

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t372 : PLift (Closed A10 (path 95 39614081257132168796771975166)) :=
  ⟨hybrid_sound A10 31 5 (path 95 39614081257132168796771975166) [] [] (by decide +kernel)⟩

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t384 : PLift (Closed A10 (path 107 162259276829213363391578010288126)) :=
  ⟨hybrid_sound A10 31 5 (path 107 162259276829213363391578010288126) [] [] (by decide +kernel)⟩

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t396 : PLift (Closed A10 (path 119 664613997892457936451903530140172286)) :=
  ⟨hybrid_sound A10 31 4 (path 119 664613997892457936451903530140172286) [] [] (by decide +kernel)⟩

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t408 : PLift (Closed A10 (path 131 2722258935367507707706996859454145691646)) :=
  ⟨hybrid_sound A10 31 4 (path 131 2722258935367507707706996859454145691646) [] [] (by decide +kernel)⟩

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t420 : PLift (Closed A10 (path 143 11150372599265311570767859136324180752990206)) :=
  ⟨hybrid_sound A10 31 3 (path 143 11150372599265311570767859136324180752990206) [] [] (by decide +kernel)⟩

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t432 : PLift (Closed A10 (path 155 45671926166590716193865151022383844364247891966)) :=
  ⟨hybrid_sound A10 31 3 (path 155 45671926166590716193865151022383844364247891966) [] [] (by decide +kernel)⟩

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t444 : PLift (Closed A10 (path 167 187072209578355573530071658587684226515959365500926)) :=
  ⟨hybrid_sound A10 31 3 (path 167 187072209578355573530071658587684226515959365500926) [] [] (by decide +kernel)⟩

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t456 : PLift (Closed A10 (path 179 766247770432944429179173513575154591809369561091801086)) :=
  ⟨hybrid_sound A10 31 3 (path 179 766247770432944429179173513575154591809369561091801086) [] [] (by decide +kernel)⟩

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t468 : PLift (Closed A10 (path 191 3138550867693340381917894711603833208051177722232017256446)) :=
  ⟨hybrid_sound A10 31 2 (path 191 3138550867693340381917894711603833208051177722232017256446) [] [] (by decide +kernel)⟩

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t480 : PLift (Closed A10 (path 203 12855504354071922204335696738729300820177623950262342682411006)) :=
  ⟨hybrid_sound A10 31 2 (path 203 12855504354071922204335696738729300820177623950262342682411006) [] [] (by decide +kernel)⟩

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t492 : PLift (Closed A10 (path 215 52656145834278593348959013841835216159447547700274555627155488766)) :=
  ⟨hybrid_sound A10 31 2 (path 215 52656145834278593348959013841835216159447547700274555627155488766) [] [] (by decide +kernel)⟩

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t504 : PLift (Closed A10 (path 227 215679573337205118357336120696157045389097155380324579848828881993726)) :=
  ⟨hybrid_sound A10 31 2 (path 227 215679573337205118357336120696157045389097155380324579848828881993726) [] [] (by decide +kernel)⟩

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t516 : PLift (Closed A10 (path 239 883423532389192164791648750371459257913741948437809479060803100646309886)) :=
  ⟨hybrid_sound A10 31 2 (path 239 883423532389192164791648750371459257913741948437809479060803100646309886) [] [] (by decide +kernel)⟩

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t528 : PLift (Closed A10 (path 251 3618502788666131106986593281521497120414687020801267626233049500247285301246)) :=
  ⟨hybrid_sound A10 31 2 (path 251 3618502788666131106986593281521497120414687020801267626233049500247285301246) [] [] (by decide +kernel)⟩

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t540 : PLift (Closed A10 (path 263 14821387422376473014217086081112052205218558037201992197050570753012880593911806)) :=
  ⟨hybrid_sound A10 31 2 (path 263 14821387422376473014217086081112052205218558037201992197050570753012880593911806) [] [] (by decide +kernel)⟩

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t552 : PLift (Closed A10 (path 275 60708402882054033466233184588234965832575213720379360039119137804340758912662765566)) :=
  ⟨hybrid_sound A10 31 2 (path 275 60708402882054033466233184588234965832575213720379360039119137804340758912662765566) [] [] (by decide +kernel)⟩

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t564 : PLift (Closed A10 (path 287 248661618204893321077691124073410420050228075398673858720231988446579748506266687766526)) :=
  ⟨hybrid_sound A10 31 1 (path 287 248661618204893321077691124073410420050228075398673858720231988446579748506266687766526) [] [] (by decide +kernel)⟩

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t576 : PLift (Closed A10 (path 299 1018517988167243043134222844204689080525734196832968125318070224677190649881668353091698686)) :=
  ⟨hybrid_sound A10 31 1 (path 299 1018517988167243043134222844204689080525734196832968125318070224677190649881668353091698686) [] [] (by decide +kernel)⟩

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t588 : PLift (Closed A10 (path 311 4171849679533027504677776769862406473833407270227837441302815640277772901915313574263597826046)) :=
  ⟨hybrid_sound A10 31 1 (path 311 4171849679533027504677776769862406473833407270227837441302815640277772901915313574263597826046) [] [] (by decide +kernel)⟩

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t600 : PLift (Closed A10 (path 323 17087896287367280659160173649356416916821636178853222159576332862577757806245124400183696695492606)) :=
  ⟨hybrid_sound A10 31 1 (path 323 17087896287367280659160173649356416916821636178853222159576332862577757806245124400183696695492606) [] [] (by decide +kernel)⟩

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t612 : PLift (Closed A10 (path 335 69992023193056381579920071267763883691301421788582797965624659405118495974380029543152421664737722366)) :=
  ⟨hybrid_sound A10 31 1 (path 335 69992023193056381579920071267763883691301421788582797965624659405118495974380029543152421664737722366) [] [] (by decide +kernel)⟩

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t624 : PLift (Closed A10 (path 347 286687326998758938951352611912760867599570623646035140467198604923365359511060601008752319138765710819326)) :=
  ⟨hybrid_sound A10 31 1 (path 347 286687326998758938951352611912760867599570623646035140467198604923365359511060601008752319138765710819326) [] [] (by decide +kernel)⟩

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t636 : PLift (Closed A10 (path 359 1174271291386916613944740298394668513687841274454159935353645485766104512557304221731849499192384351515967486)) :=
  ⟨hybrid_sound A10 31 1 (path 359 1174271291386916613944740298394668513687841274454159935353645485766104512557304221731849499192384351515967486) [] [] (by decide +kernel)⟩

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t648 : PLift (Closed A10 (path 371 4809815209520810450717656262224562232065397860164239095208531909697964083434718092213655548692006303809402830846)) :=
  ⟨hybrid_sound A10 31 1 (path 371 4809815209520810450717656262224562232065397860164239095208531909697964083434718092213655548692006303809402830846) [] [] (by decide +kernel)⟩

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t660 : PLift (Closed A10 (path 383 19701003098197239606139520050071806902539869635232723333974146702122860885748605305707133127442457820403313995153406)) :=
  ⟨hybrid_sound A10 31 1 (path 383 19701003098197239606139520050071806902539869635232723333974146702122860885748605305707133127442457820403313995153406) [] [] (by decide +kernel)⟩

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 200000 in
def t672 : PLift (Closed A10 (path 395 80695308690215893426747474125094121072803306025913234775958104891895238188026287332176417290004307232371974124148359166)) :=
  ⟨hybrid_sound A10 31 1 (path 395 80695308690215893426747474125094121072803306025913234775958104891895238188026287332176417290004307232371974124148359166) [] [] (by decide +kernel)⟩

end A144743Vieta

namespace A144743Vieta

def j0 : PLift (Closed A10 (path 5 1)) :=
  ⟨combine A10 (path 5 1) 527031708714899354 (by decide +kernel) t1.down t2.down⟩

def j1 : PLift (Closed A10 (path 4 0)) :=
  ⟨combine A10 (path 4 0) 4505142874715799414016052 (by decide +kernel) t0.down j0.down⟩

def j2 : PLift (Closed A10 (path 8 31)) :=
  ⟨combine A10 (path 8 31) 63653492364945 (by decide +kernel) t7.down t8.down⟩

def j3 : PLift (Closed A10 (path 7 15)) :=
  ⟨combine A10 (path 7 15) 8309025104300482 (by decide +kernel) t6.down j2.down⟩

def j4 : PLift (Closed A10 (path 6 7)) :=
  ⟨combine A10 (path 6 7) 6053483695536557847 (by decide +kernel) t5.down j3.down⟩

def j5 : PLift (Closed A10 (path 5 3)) :=
  ⟨combine A10 (path 5 3) 74340802098355740382678 (by decide +kernel) t4.down j4.down⟩

def j6 : PLift (Closed A10 (path 4 1)) :=
  ⟨combine A10 (path 4 1) 155215026050119888886512687000 (by decide +kernel) t3.down j5.down⟩

def j7 : PLift (Closed A10 (path 3 0)) :=
  ⟨combine A10 (path 3 0) 17800006925846512682262571757757443643814 (by decide +kernel) j1.down j6.down⟩

def j8 : PLift (Closed A10 (path 5 5)) :=
  ⟨combine A10 (path 5 5) 6053483695536557847 (by decide +kernel) t10.down t11.down⟩

def j9 : PLift (Closed A10 (path 4 2)) :=
  ⟨combine A10 (path 4 2) 541090757412612771341240632 (by decide +kernel) t9.down j8.down⟩

def j10 : PLift (Closed A10 (path 5 6)) :=
  ⟨combine A10 (path 5 6) 94339829674020804546 (by decide +kernel) t12.down t13.down⟩

def j11 : PLift (Closed A10 (path 17 32767)) :=
  ⟨combine A10 (path 17 32767) 928694555 (by decide +kernel) t26.down t27.down⟩

def j12 : PLift (Closed A10 (path 16 16383)) :=
  ⟨combine A10 (path 16 16383) 3385513813 (by decide +kernel) t25.down j11.down⟩

def j13 : PLift (Closed A10 (path 15 8191)) :=
  ⟨combine A10 (path 15 8191) 14583453123 (by decide +kernel) t24.down j12.down⟩

def j14 : PLift (Closed A10 (path 14 4095)) :=
  ⟨combine A10 (path 14 4095) 76838158307 (by decide +kernel) t23.down j13.down⟩

def j15 : PLift (Closed A10 (path 13 2047)) :=
  ⟨combine A10 (path 13 2047) 517862541349 (by decide +kernel) t22.down j14.down⟩

def j16 : PLift (Closed A10 (path 12 1023)) :=
  ⟨combine A10 (path 12 1023) 4736243887165 (by decide +kernel) t21.down j15.down⟩

def j17 : PLift (Closed A10 (path 11 511)) :=
  ⟨combine A10 (path 11 511) 63653492364946 (by decide +kernel) t20.down j16.down⟩

def j18 : PLift (Closed A10 (path 10 255)) :=
  ⟨combine A10 (path 10 255) 1403270826604268 (by decide +kernel) t19.down j17.down⟩

def j19 : PLift (Closed A10 (path 9 127)) :=
  ⟨combine A10 (path 9 127) 59328697160801684 (by decide +kernel) t18.down j18.down⟩

def j20 : PLift (Closed A10 (path 8 63)) :=
  ⟨combine A10 (path 8 63) 6053483695536557847 (by decide +kernel) t17.down j19.down⟩

def j21 : PLift (Closed A10 (path 7 31)) :=
  ⟨combine A10 (path 7 31) 2120362395216054110796 (by decide +kernel) t16.down j20.down⟩

def j22 : PLift (Closed A10 (path 6 15)) :=
  ⟨combine A10 (path 6 15) 4505142874715799414016052 (by decide +kernel) t15.down j21.down⟩

def j23 : PLift (Closed A10 (path 5 7)) :=
  ⟨combine A10 (path 5 7) 155215026050119888886512687000 (by decide +kernel) t14.down j22.down⟩

def j24 : PLift (Closed A10 (path 4 3)) :=
  ⟨combine A10 (path 4 3) 555524843981893040697819512800098694 (by decide +kernel) j10.down j23.down⟩

def j25 : PLift (Closed A10 (path 3 1)) :=
  ⟨combine A10 (path 3 1) 11053109713253786504756192837255615259983740040 (by decide +kernel) j9.down j24.down⟩

def j26 : PLift (Closed A10 (path 2 0)) :=
  ⟨combine A10 (path 2 0) 38132060329941421250840275406967873524904998081387076996886495724 (by decide +kernel) j7.down j25.down⟩

def j27 : PLift (Closed A10 (path 6 19)) :=
  ⟨combine A10 (path 6 19) 59328697160801684 (by decide +kernel) t30.down t31.down⟩

def j28 : PLift (Closed A10 (path 5 9)) :=
  ⟨combine A10 (path 5 9) 2120362395216054110796 (by decide +kernel) t29.down j27.down⟩

def j29 : PLift (Closed A10 (path 4 4)) :=
  ⟨combine A10 (path 4 4) 155215026050119888886512686999 (by decide +kernel) t28.down j28.down⟩

def j30 : PLift (Closed A10 (path 8 95)) :=
  ⟨combine A10 (path 8 95) 278581250311394 (by decide +kernel) t36.down t37.down⟩

def j31 : PLift (Closed A10 (path 7 47)) :=
  ⟨combine A10 (path 7 47) 59328697160801684 (by decide +kernel) t35.down j30.down⟩

def j32 : PLift (Closed A10 (path 6 23)) :=
  ⟨combine A10 (path 6 23) 94339829674020804546 (by decide +kernel) t34.down j31.down⟩

def j33 : PLift (Closed A10 (path 5 11)) :=
  ⟨combine A10 (path 5 11) 4505142874715799414016052 (by decide +kernel) t33.down j32.down⟩

def j34 : PLift (Closed A10 (path 4 5)) :=
  ⟨combine A10 (path 4 5) 138079796367791296889480122189049 (by decide +kernel) t32.down j33.down⟩

def j35 : PLift (Closed A10 (path 3 2)) :=
  ⟨combine A10 (path 3 2) 11053109713253786504756192837255615259983740040 (by decide +kernel) j29.down j34.down⟩

def j36 : PLift (Closed A10 (path 5 12)) :=
  ⟨combine A10 (path 5 12) 74340802098355740382677 (by decide +kernel) t38.down t39.down⟩

def j37 : PLift (Closed A10 (path 6 27)) :=
  ⟨combine A10 (path 6 27) 6053483695536557847 (by decide +kernel) t41.down t42.down⟩

def j38 : PLift (Closed A10 (path 5 13)) :=
  ⟨combine A10 (path 5 13) 4505142874715799414016052 (by decide +kernel) t40.down j37.down⟩

def j39 : PLift (Closed A10 (path 4 6)) :=
  ⟨combine A10 (path 4 6) 555524843981893040697819512800098694 (by decide +kernel) j36.down j38.down⟩

def j40 : PLift (Closed A10 (path 6 29)) :=
  ⟨combine A10 (path 6 29) 94339829674020804546 (by decide +kernel) t44.down t45.down⟩

def j41 : PLift (Closed A10 (path 5 14)) :=
  ⟨combine A10 (path 5 14) 155215026050119888886512686999 (by decide +kernel) t43.down j40.down⟩

def j42 : PLift (Closed A10 (path 6 30)) :=
  ⟨combine A10 (path 6 30) 4505142874715799414016052 (by decide +kernel) t46.down t47.down⟩

def j43 : PLift (Closed A10 (path 7 62)) :=
  ⟨combine A10 (path 7 62) 2120362395216054110796 (by decide +kernel) t48.down t49.down⟩

def j44 : PLift (Closed A10 (path 178 191561942608236107294793378393788647952342390272950271)) :=
  ⟨combine A10 (path 178 191561942608236107294793378393788647952342390272950271) 30 (by decide +kernel) t221.down t222.down⟩

def j45 : PLift (Closed A10 (path 177 95780971304118053647396689196894323976171195136475135)) :=
  ⟨combine A10 (path 177 95780971304118053647396689196894323976171195136475135) 31 (by decide +kernel) t220.down j44.down⟩

def j46 : PLift (Closed A10 (path 176 47890485652059026823698344598447161988085597568237567)) :=
  ⟨combine A10 (path 176 47890485652059026823698344598447161988085597568237567) 32 (by decide +kernel) t219.down j45.down⟩

def j47 : PLift (Closed A10 (path 175 23945242826029513411849172299223580994042798784118783)) :=
  ⟨combine A10 (path 175 23945242826029513411849172299223580994042798784118783) 33 (by decide +kernel) t218.down j46.down⟩

def j48 : PLift (Closed A10 (path 174 11972621413014756705924586149611790497021399392059391)) :=
  ⟨combine A10 (path 174 11972621413014756705924586149611790497021399392059391) 33 (by decide +kernel) t217.down j47.down⟩

def j49 : PLift (Closed A10 (path 173 5986310706507378352962293074805895248510699696029695)) :=
  ⟨combine A10 (path 173 5986310706507378352962293074805895248510699696029695) 34 (by decide +kernel) t216.down j48.down⟩

def j50 : PLift (Closed A10 (path 172 2993155353253689176481146537402947624255349848014847)) :=
  ⟨combine A10 (path 172 2993155353253689176481146537402947624255349848014847) 35 (by decide +kernel) t215.down j49.down⟩

def j51 : PLift (Closed A10 (path 171 1496577676626844588240573268701473812127674924007423)) :=
  ⟨combine A10 (path 171 1496577676626844588240573268701473812127674924007423) 36 (by decide +kernel) t214.down j50.down⟩

def j52 : PLift (Closed A10 (path 170 748288838313422294120286634350736906063837462003711)) :=
  ⟨combine A10 (path 170 748288838313422294120286634350736906063837462003711) 37 (by decide +kernel) t213.down j51.down⟩

def j53 : PLift (Closed A10 (path 169 374144419156711147060143317175368453031918731001855)) :=
  ⟨combine A10 (path 169 374144419156711147060143317175368453031918731001855) 38 (by decide +kernel) t212.down j52.down⟩

def j54 : PLift (Closed A10 (path 168 187072209578355573530071658587684226515959365500927)) :=
  ⟨combine A10 (path 168 187072209578355573530071658587684226515959365500927) 39 (by decide +kernel) t211.down j53.down⟩

def j55 : PLift (Closed A10 (path 167 93536104789177786765035829293842113257979682750463)) :=
  ⟨combine A10 (path 167 93536104789177786765035829293842113257979682750463) 40 (by decide +kernel) t210.down j54.down⟩

def j56 : PLift (Closed A10 (path 166 46768052394588893382517914646921056628989841375231)) :=
  ⟨combine A10 (path 166 46768052394588893382517914646921056628989841375231) 41 (by decide +kernel) t209.down j55.down⟩

def j57 : PLift (Closed A10 (path 165 23384026197294446691258957323460528314494920687615)) :=
  ⟨combine A10 (path 165 23384026197294446691258957323460528314494920687615) 42 (by decide +kernel) t208.down j56.down⟩

def j58 : PLift (Closed A10 (path 164 11692013098647223345629478661730264157247460343807)) :=
  ⟨combine A10 (path 164 11692013098647223345629478661730264157247460343807) 44 (by decide +kernel) t207.down j57.down⟩

def j59 : PLift (Closed A10 (path 163 5846006549323611672814739330865132078623730171903)) :=
  ⟨combine A10 (path 163 5846006549323611672814739330865132078623730171903) 45 (by decide +kernel) t206.down j58.down⟩

def j60 : PLift (Closed A10 (path 162 2923003274661805836407369665432566039311865085951)) :=
  ⟨combine A10 (path 162 2923003274661805836407369665432566039311865085951) 46 (by decide +kernel) t205.down j59.down⟩

def j61 : PLift (Closed A10 (path 161 1461501637330902918203684832716283019655932542975)) :=
  ⟨combine A10 (path 161 1461501637330902918203684832716283019655932542975) 47 (by decide +kernel) t204.down j60.down⟩

def j62 : PLift (Closed A10 (path 160 730750818665451459101842416358141509827966271487)) :=
  ⟨combine A10 (path 160 730750818665451459101842416358141509827966271487) 49 (by decide +kernel) t203.down j61.down⟩

def j63 : PLift (Closed A10 (path 159 365375409332725729550921208179070754913983135743)) :=
  ⟨combine A10 (path 159 365375409332725729550921208179070754913983135743) 50 (by decide +kernel) t202.down j62.down⟩

def j64 : PLift (Closed A10 (path 158 182687704666362864775460604089535377456991567871)) :=
  ⟨combine A10 (path 158 182687704666362864775460604089535377456991567871) 52 (by decide +kernel) t201.down j63.down⟩

def j65 : PLift (Closed A10 (path 157 91343852333181432387730302044767688728495783935)) :=
  ⟨combine A10 (path 157 91343852333181432387730302044767688728495783935) 53 (by decide +kernel) t200.down j64.down⟩

def j66 : PLift (Closed A10 (path 156 45671926166590716193865151022383844364247891967)) :=
  ⟨combine A10 (path 156 45671926166590716193865151022383844364247891967) 55 (by decide +kernel) t199.down j65.down⟩

def j67 : PLift (Closed A10 (path 155 22835963083295358096932575511191922182123945983)) :=
  ⟨combine A10 (path 155 22835963083295358096932575511191922182123945983) 57 (by decide +kernel) t198.down j66.down⟩

def j68 : PLift (Closed A10 (path 154 11417981541647679048466287755595961091061972991)) :=
  ⟨combine A10 (path 154 11417981541647679048466287755595961091061972991) 59 (by decide +kernel) t197.down j67.down⟩

def j69 : PLift (Closed A10 (path 153 5708990770823839524233143877797980545530986495)) :=
  ⟨combine A10 (path 153 5708990770823839524233143877797980545530986495) 60 (by decide +kernel) t196.down j68.down⟩

def j70 : PLift (Closed A10 (path 152 2854495385411919762116571938898990272765493247)) :=
  ⟨combine A10 (path 152 2854495385411919762116571938898990272765493247) 62 (by decide +kernel) t195.down j69.down⟩

def j71 : PLift (Closed A10 (path 151 1427247692705959881058285969449495136382746623)) :=
  ⟨combine A10 (path 151 1427247692705959881058285969449495136382746623) 64 (by decide +kernel) t194.down j70.down⟩

def j72 : PLift (Closed A10 (path 150 713623846352979940529142984724747568191373311)) :=
  ⟨combine A10 (path 150 713623846352979940529142984724747568191373311) 67 (by decide +kernel) t193.down j71.down⟩

def j73 : PLift (Closed A10 (path 149 356811923176489970264571492362373784095686655)) :=
  ⟨combine A10 (path 149 356811923176489970264571492362373784095686655) 69 (by decide +kernel) t192.down j72.down⟩

def j74 : PLift (Closed A10 (path 148 178405961588244985132285746181186892047843327)) :=
  ⟨combine A10 (path 148 178405961588244985132285746181186892047843327) 71 (by decide +kernel) t191.down j73.down⟩

def j75 : PLift (Closed A10 (path 147 89202980794122492566142873090593446023921663)) :=
  ⟨combine A10 (path 147 89202980794122492566142873090593446023921663) 74 (by decide +kernel) t190.down j74.down⟩

def j76 : PLift (Closed A10 (path 146 44601490397061246283071436545296723011960831)) :=
  ⟨combine A10 (path 146 44601490397061246283071436545296723011960831) 76 (by decide +kernel) t189.down j75.down⟩

def j77 : PLift (Closed A10 (path 145 22300745198530623141535718272648361505980415)) :=
  ⟨combine A10 (path 145 22300745198530623141535718272648361505980415) 79 (by decide +kernel) t188.down j76.down⟩

def j78 : PLift (Closed A10 (path 144 11150372599265311570767859136324180752990207)) :=
  ⟨combine A10 (path 144 11150372599265311570767859136324180752990207) 82 (by decide +kernel) t187.down j77.down⟩

def j79 : PLift (Closed A10 (path 143 5575186299632655785383929568162090376495103)) :=
  ⟨combine A10 (path 143 5575186299632655785383929568162090376495103) 85 (by decide +kernel) t186.down j78.down⟩

def j80 : PLift (Closed A10 (path 142 2787593149816327892691964784081045188247551)) :=
  ⟨combine A10 (path 142 2787593149816327892691964784081045188247551) 88 (by decide +kernel) t185.down j79.down⟩

def j81 : PLift (Closed A10 (path 141 1393796574908163946345982392040522594123775)) :=
  ⟨combine A10 (path 141 1393796574908163946345982392040522594123775) 91 (by decide +kernel) t184.down j80.down⟩

def j82 : PLift (Closed A10 (path 140 696898287454081973172991196020261297061887)) :=
  ⟨combine A10 (path 140 696898287454081973172991196020261297061887) 95 (by decide +kernel) t183.down j81.down⟩

def j83 : PLift (Closed A10 (path 139 348449143727040986586495598010130648530943)) :=
  ⟨combine A10 (path 139 348449143727040986586495598010130648530943) 98 (by decide +kernel) t182.down j82.down⟩

def j84 : PLift (Closed A10 (path 138 174224571863520493293247799005065324265471)) :=
  ⟨combine A10 (path 138 174224571863520493293247799005065324265471) 102 (by decide +kernel) t181.down j83.down⟩

def j85 : PLift (Closed A10 (path 137 87112285931760246646623899502532662132735)) :=
  ⟨combine A10 (path 137 87112285931760246646623899502532662132735) 106 (by decide +kernel) t180.down j84.down⟩

def j86 : PLift (Closed A10 (path 136 43556142965880123323311949751266331066367)) :=
  ⟨combine A10 (path 136 43556142965880123323311949751266331066367) 111 (by decide +kernel) t179.down j85.down⟩

def j87 : PLift (Closed A10 (path 135 21778071482940061661655974875633165533183)) :=
  ⟨combine A10 (path 135 21778071482940061661655974875633165533183) 115 (by decide +kernel) t178.down j86.down⟩

def j88 : PLift (Closed A10 (path 134 10889035741470030830827987437816582766591)) :=
  ⟨combine A10 (path 134 10889035741470030830827987437816582766591) 120 (by decide +kernel) t177.down j87.down⟩

def j89 : PLift (Closed A10 (path 133 5444517870735015415413993718908291383295)) :=
  ⟨combine A10 (path 133 5444517870735015415413993718908291383295) 125 (by decide +kernel) t176.down j88.down⟩

def j90 : PLift (Closed A10 (path 132 2722258935367507707706996859454145691647)) :=
  ⟨combine A10 (path 132 2722258935367507707706996859454145691647) 130 (by decide +kernel) t175.down j89.down⟩

def j91 : PLift (Closed A10 (path 131 1361129467683753853853498429727072845823)) :=
  ⟨combine A10 (path 131 1361129467683753853853498429727072845823) 136 (by decide +kernel) t174.down j90.down⟩

def j92 : PLift (Closed A10 (path 130 680564733841876926926749214863536422911)) :=
  ⟨combine A10 (path 130 680564733841876926926749214863536422911) 142 (by decide +kernel) t173.down j91.down⟩

def j93 : PLift (Closed A10 (path 129 340282366920938463463374607431768211455)) :=
  ⟨combine A10 (path 129 340282366920938463463374607431768211455) 148 (by decide +kernel) t172.down j92.down⟩

def j94 : PLift (Closed A10 (path 128 170141183460469231731687303715884105727)) :=
  ⟨combine A10 (path 128 170141183460469231731687303715884105727) 155 (by decide +kernel) t171.down j93.down⟩

def j95 : PLift (Closed A10 (path 127 85070591730234615865843651857942052863)) :=
  ⟨combine A10 (path 127 85070591730234615865843651857942052863) 162 (by decide +kernel) t170.down j94.down⟩

def j96 : PLift (Closed A10 (path 126 42535295865117307932921825928971026431)) :=
  ⟨combine A10 (path 126 42535295865117307932921825928971026431) 170 (by decide +kernel) t169.down j95.down⟩

def j97 : PLift (Closed A10 (path 125 21267647932558653966460912964485513215)) :=
  ⟨combine A10 (path 125 21267647932558653966460912964485513215) 178 (by decide +kernel) t168.down j96.down⟩

def j98 : PLift (Closed A10 (path 124 10633823966279326983230456482242756607)) :=
  ⟨combine A10 (path 124 10633823966279326983230456482242756607) 186 (by decide +kernel) t167.down j97.down⟩

def j99 : PLift (Closed A10 (path 123 5316911983139663491615228241121378303)) :=
  ⟨combine A10 (path 123 5316911983139663491615228241121378303) 195 (by decide +kernel) t166.down j98.down⟩

def j100 : PLift (Closed A10 (path 122 2658455991569831745807614120560689151)) :=
  ⟨combine A10 (path 122 2658455991569831745807614120560689151) 205 (by decide +kernel) t165.down j99.down⟩

def j101 : PLift (Closed A10 (path 121 1329227995784915872903807060280344575)) :=
  ⟨combine A10 (path 121 1329227995784915872903807060280344575) 216 (by decide +kernel) t164.down j100.down⟩

def j102 : PLift (Closed A10 (path 120 664613997892457936451903530140172287)) :=
  ⟨combine A10 (path 120 664613997892457936451903530140172287) 227 (by decide +kernel) t163.down j101.down⟩

def j103 : PLift (Closed A10 (path 119 332306998946228968225951765070086143)) :=
  ⟨combine A10 (path 119 332306998946228968225951765070086143) 238 (by decide +kernel) t162.down j102.down⟩

def j104 : PLift (Closed A10 (path 118 166153499473114484112975882535043071)) :=
  ⟨combine A10 (path 118 166153499473114484112975882535043071) 251 (by decide +kernel) t161.down j103.down⟩

def j105 : PLift (Closed A10 (path 117 83076749736557242056487941267521535)) :=
  ⟨combine A10 (path 117 83076749736557242056487941267521535) 265 (by decide +kernel) t160.down j104.down⟩

def j106 : PLift (Closed A10 (path 116 41538374868278621028243970633760767)) :=
  ⟨combine A10 (path 116 41538374868278621028243970633760767) 279 (by decide +kernel) t159.down j105.down⟩

def j107 : PLift (Closed A10 (path 115 20769187434139310514121985316880383)) :=
  ⟨combine A10 (path 115 20769187434139310514121985316880383) 295 (by decide +kernel) t158.down j106.down⟩

def j108 : PLift (Closed A10 (path 114 10384593717069655257060992658440191)) :=
  ⟨combine A10 (path 114 10384593717069655257060992658440191) 312 (by decide +kernel) t157.down j107.down⟩

def j109 : PLift (Closed A10 (path 113 5192296858534827628530496329220095)) :=
  ⟨combine A10 (path 113 5192296858534827628530496329220095) 330 (by decide +kernel) t156.down j108.down⟩

def j110 : PLift (Closed A10 (path 112 2596148429267413814265248164610047)) :=
  ⟨combine A10 (path 112 2596148429267413814265248164610047) 349 (by decide +kernel) t155.down j109.down⟩

def j111 : PLift (Closed A10 (path 111 1298074214633706907132624082305023)) :=
  ⟨combine A10 (path 111 1298074214633706907132624082305023) 370 (by decide +kernel) t154.down j110.down⟩

def j112 : PLift (Closed A10 (path 110 649037107316853453566312041152511)) :=
  ⟨combine A10 (path 110 649037107316853453566312041152511) 393 (by decide +kernel) t153.down j111.down⟩

def j113 : PLift (Closed A10 (path 109 324518553658426726783156020576255)) :=
  ⟨combine A10 (path 109 324518553658426726783156020576255) 417 (by decide +kernel) t152.down j112.down⟩

def j114 : PLift (Closed A10 (path 108 162259276829213363391578010288127)) :=
  ⟨combine A10 (path 108 162259276829213363391578010288127) 443 (by decide +kernel) t151.down j113.down⟩

def j115 : PLift (Closed A10 (path 107 81129638414606681695789005144063)) :=
  ⟨combine A10 (path 107 81129638414606681695789005144063) 472 (by decide +kernel) t150.down j114.down⟩

def j116 : PLift (Closed A10 (path 106 40564819207303340847894502572031)) :=
  ⟨combine A10 (path 106 40564819207303340847894502572031) 503 (by decide +kernel) t149.down j115.down⟩

def j117 : PLift (Closed A10 (path 105 20282409603651670423947251286015)) :=
  ⟨combine A10 (path 105 20282409603651670423947251286015) 537 (by decide +kernel) t148.down j116.down⟩

def j118 : PLift (Closed A10 (path 104 10141204801825835211973625643007)) :=
  ⟨combine A10 (path 104 10141204801825835211973625643007) 573 (by decide +kernel) t147.down j117.down⟩

def j119 : PLift (Closed A10 (path 103 5070602400912917605986812821503)) :=
  ⟨combine A10 (path 103 5070602400912917605986812821503) 613 (by decide +kernel) t146.down j118.down⟩

def j120 : PLift (Closed A10 (path 102 2535301200456458802993406410751)) :=
  ⟨combine A10 (path 102 2535301200456458802993406410751) 657 (by decide +kernel) t145.down j119.down⟩

def j121 : PLift (Closed A10 (path 101 1267650600228229401496703205375)) :=
  ⟨combine A10 (path 101 1267650600228229401496703205375) 704 (by decide +kernel) t144.down j120.down⟩

def j122 : PLift (Closed A10 (path 100 633825300114114700748351602687)) :=
  ⟨combine A10 (path 100 633825300114114700748351602687) 756 (by decide +kernel) t143.down j121.down⟩

def j123 : PLift (Closed A10 (path 99 316912650057057350374175801343)) :=
  ⟨combine A10 (path 99 316912650057057350374175801343) 813 (by decide +kernel) t142.down j122.down⟩

def j124 : PLift (Closed A10 (path 98 158456325028528675187087900671)) :=
  ⟨combine A10 (path 98 158456325028528675187087900671) 876 (by decide +kernel) t141.down j123.down⟩

def j125 : PLift (Closed A10 (path 97 79228162514264337593543950335)) :=
  ⟨combine A10 (path 97 79228162514264337593543950335) 944 (by decide +kernel) t140.down j124.down⟩

def j126 : PLift (Closed A10 (path 96 39614081257132168796771975167)) :=
  ⟨combine A10 (path 96 39614081257132168796771975167) 1020 (by decide +kernel) t139.down j125.down⟩

def j127 : PLift (Closed A10 (path 95 19807040628566084398385987583)) :=
  ⟨combine A10 (path 95 19807040628566084398385987583) 1104 (by decide +kernel) t138.down j126.down⟩

def j128 : PLift (Closed A10 (path 94 9903520314283042199192993791)) :=
  ⟨combine A10 (path 94 9903520314283042199192993791) 1196 (by decide +kernel) t137.down j127.down⟩

def j129 : PLift (Closed A10 (path 93 4951760157141521099596496895)) :=
  ⟨combine A10 (path 93 4951760157141521099596496895) 1298 (by decide +kernel) t136.down j128.down⟩

def j130 : PLift (Closed A10 (path 92 2475880078570760549798248447)) :=
  ⟨combine A10 (path 92 2475880078570760549798248447) 1412 (by decide +kernel) t135.down j129.down⟩

def j131 : PLift (Closed A10 (path 91 1237940039285380274899124223)) :=
  ⟨combine A10 (path 91 1237940039285380274899124223) 1538 (by decide +kernel) t134.down j130.down⟩

def j132 : PLift (Closed A10 (path 90 618970019642690137449562111)) :=
  ⟨combine A10 (path 90 618970019642690137449562111) 1678 (by decide +kernel) t133.down j131.down⟩

def j133 : PLift (Closed A10 (path 89 309485009821345068724781055)) :=
  ⟨combine A10 (path 89 309485009821345068724781055) 1835 (by decide +kernel) t132.down j132.down⟩

def j134 : PLift (Closed A10 (path 88 154742504910672534362390527)) :=
  ⟨combine A10 (path 88 154742504910672534362390527) 2010 (by decide +kernel) t131.down j133.down⟩

def j135 : PLift (Closed A10 (path 87 77371252455336267181195263)) :=
  ⟨combine A10 (path 87 77371252455336267181195263) 2207 (by decide +kernel) t130.down j134.down⟩

def j136 : PLift (Closed A10 (path 86 38685626227668133590597631)) :=
  ⟨combine A10 (path 86 38685626227668133590597631) 2428 (by decide +kernel) t129.down j135.down⟩

def j137 : PLift (Closed A10 (path 85 19342813113834066795298815)) :=
  ⟨combine A10 (path 85 19342813113834066795298815) 2677 (by decide +kernel) t128.down j136.down⟩

def j138 : PLift (Closed A10 (path 84 9671406556917033397649407)) :=
  ⟨combine A10 (path 84 9671406556917033397649407) 2958 (by decide +kernel) t127.down j137.down⟩

def j139 : PLift (Closed A10 (path 83 4835703278458516698824703)) :=
  ⟨combine A10 (path 83 4835703278458516698824703) 3276 (by decide +kernel) t126.down j138.down⟩

def j140 : PLift (Closed A10 (path 82 2417851639229258349412351)) :=
  ⟨combine A10 (path 82 2417851639229258349412351) 3638 (by decide +kernel) t125.down j139.down⟩

def j141 : PLift (Closed A10 (path 81 1208925819614629174706175)) :=
  ⟨combine A10 (path 81 1208925819614629174706175) 4049 (by decide +kernel) t124.down j140.down⟩

def j142 : PLift (Closed A10 (path 80 604462909807314587353087)) :=
  ⟨combine A10 (path 80 604462909807314587353087) 4519 (by decide +kernel) t123.down j141.down⟩

def j143 : PLift (Closed A10 (path 79 302231454903657293676543)) :=
  ⟨combine A10 (path 79 302231454903657293676543) 5057 (by decide +kernel) t122.down j142.down⟩

def j144 : PLift (Closed A10 (path 78 151115727451828646838271)) :=
  ⟨combine A10 (path 78 151115727451828646838271) 5675 (by decide +kernel) t121.down j143.down⟩

def j145 : PLift (Closed A10 (path 77 75557863725914323419135)) :=
  ⟨combine A10 (path 77 75557863725914323419135) 6388 (by decide +kernel) t120.down j144.down⟩

def j146 : PLift (Closed A10 (path 76 37778931862957161709567)) :=
  ⟨combine A10 (path 76 37778931862957161709567) 7211 (by decide +kernel) t119.down j145.down⟩

def j147 : PLift (Closed A10 (path 75 18889465931478580854783)) :=
  ⟨combine A10 (path 75 18889465931478580854783) 8166 (by decide +kernel) t118.down j146.down⟩

def j148 : PLift (Closed A10 (path 74 9444732965739290427391)) :=
  ⟨combine A10 (path 74 9444732965739290427391) 9278 (by decide +kernel) t117.down j147.down⟩

def j149 : PLift (Closed A10 (path 73 4722366482869645213695)) :=
  ⟨combine A10 (path 73 4722366482869645213695) 10578 (by decide +kernel) t116.down j148.down⟩

def j150 : PLift (Closed A10 (path 72 2361183241434822606847)) :=
  ⟨combine A10 (path 72 2361183241434822606847) 12102 (by decide +kernel) t115.down j149.down⟩

def j151 : PLift (Closed A10 (path 71 1180591620717411303423)) :=
  ⟨combine A10 (path 71 1180591620717411303423) 13897 (by decide +kernel) t114.down j150.down⟩

def j152 : PLift (Closed A10 (path 70 590295810358705651711)) :=
  ⟨combine A10 (path 70 590295810358705651711) 16019 (by decide +kernel) t113.down j151.down⟩

def j153 : PLift (Closed A10 (path 69 295147905179352825855)) :=
  ⟨combine A10 (path 69 295147905179352825855) 18540 (by decide +kernel) t112.down j152.down⟩

def j154 : PLift (Closed A10 (path 68 147573952589676412927)) :=
  ⟨combine A10 (path 68 147573952589676412927) 21547 (by decide +kernel) t111.down j153.down⟩

def j155 : PLift (Closed A10 (path 67 73786976294838206463)) :=
  ⟨combine A10 (path 67 73786976294838206463) 25151 (by decide +kernel) t110.down j154.down⟩

def j156 : PLift (Closed A10 (path 66 36893488147419103231)) :=
  ⟨combine A10 (path 66 36893488147419103231) 29492 (by decide +kernel) t109.down j155.down⟩

def j157 : PLift (Closed A10 (path 65 18446744073709551615)) :=
  ⟨combine A10 (path 65 18446744073709551615) 34747 (by decide +kernel) t108.down j156.down⟩

def j158 : PLift (Closed A10 (path 64 9223372036854775807)) :=
  ⟨combine A10 (path 64 9223372036854775807) 41142 (by decide +kernel) t107.down j157.down⟩

def j159 : PLift (Closed A10 (path 63 4611686018427387903)) :=
  ⟨combine A10 (path 63 4611686018427387903) 48967 (by decide +kernel) t106.down j158.down⟩

def j160 : PLift (Closed A10 (path 62 2305843009213693951)) :=
  ⟨combine A10 (path 62 2305843009213693951) 58599 (by decide +kernel) t105.down j159.down⟩

def j161 : PLift (Closed A10 (path 61 1152921504606846975)) :=
  ⟨combine A10 (path 61 1152921504606846975) 70526 (by decide +kernel) t104.down j160.down⟩

def j162 : PLift (Closed A10 (path 60 576460752303423487)) :=
  ⟨combine A10 (path 60 576460752303423487) 85390 (by decide +kernel) t103.down j161.down⟩

def j163 : PLift (Closed A10 (path 59 288230376151711743)) :=
  ⟨combine A10 (path 59 288230376151711743) 104037 (by decide +kernel) t102.down j162.down⟩

def j164 : PLift (Closed A10 (path 58 144115188075855871)) :=
  ⟨combine A10 (path 58 144115188075855871) 127592 (by decide +kernel) t101.down j163.down⟩

def j165 : PLift (Closed A10 (path 57 72057594037927935)) :=
  ⟨combine A10 (path 57 72057594037927935) 157568 (by decide +kernel) t100.down j164.down⟩

def j166 : PLift (Closed A10 (path 56 36028797018963967)) :=
  ⟨combine A10 (path 56 36028797018963967) 196006 (by decide +kernel) t99.down j165.down⟩

def j167 : PLift (Closed A10 (path 55 18014398509481983)) :=
  ⟨combine A10 (path 55 18014398509481983) 245697 (by decide +kernel) t98.down j166.down⟩

def j168 : PLift (Closed A10 (path 54 9007199254740991)) :=
  ⟨combine A10 (path 54 9007199254740991) 310479 (by decide +kernel) t97.down j167.down⟩

def j169 : PLift (Closed A10 (path 53 4503599627370495)) :=
  ⟨combine A10 (path 53 4503599627370495) 395696 (by decide +kernel) t96.down j168.down⟩

def j170 : PLift (Closed A10 (path 52 2251799813685247)) :=
  ⟨combine A10 (path 52 2251799813685247) 508851 (by decide +kernel) t95.down j169.down⟩

def j171 : PLift (Closed A10 (path 51 1125899906842623)) :=
  ⟨combine A10 (path 51 1125899906842623) 660606 (by decide +kernel) t94.down j170.down⟩

def j172 : PLift (Closed A10 (path 50 562949953421311)) :=
  ⟨combine A10 (path 50 562949953421311) 866271 (by decide +kernel) t93.down j171.down⟩

def j173 : PLift (Closed A10 (path 49 281474976710655)) :=
  ⟨combine A10 (path 49 281474976710655) 1148104 (by decide +kernel) t92.down j172.down⟩

def j174 : PLift (Closed A10 (path 48 140737488355327)) :=
  ⟨combine A10 (path 48 140737488355327) 1538869 (by decide +kernel) t91.down j173.down⟩

def j175 : PLift (Closed A10 (path 47 70368744177663)) :=
  ⟨combine A10 (path 47 70368744177663) 2087443 (by decide +kernel) t90.down j174.down⟩

def j176 : PLift (Closed A10 (path 46 35184372088831)) :=
  ⟨combine A10 (path 46 35184372088831) 2867773 (by decide +kernel) t89.down j175.down⟩

def j177 : PLift (Closed A10 (path 45 17592186044415)) :=
  ⟨combine A10 (path 45 17592186044415) 3993414 (by decide +kernel) t88.down j176.down⟩

def j178 : PLift (Closed A10 (path 44 8796093022207)) :=
  ⟨combine A10 (path 44 8796093022207) 5641518 (by decide +kernel) t87.down j177.down⟩

def j179 : PLift (Closed A10 (path 43 4398046511103)) :=
  ⟨combine A10 (path 43 4398046511103) 8093132 (by decide +kernel) t86.down j178.down⟩

def j180 : PLift (Closed A10 (path 42 2199023255551)) :=
  ⟨combine A10 (path 42 2199023255551) 11802143 (by decide +kernel) t85.down j179.down⟩

def j181 : PLift (Closed A10 (path 41 1099511627775)) :=
  ⟨combine A10 (path 41 1099511627775) 17515632 (by decide +kernel) t84.down j180.down⟩

def j182 : PLift (Closed A10 (path 40 549755813887)) :=
  ⟨combine A10 (path 40 549755813887) 26488400 (by decide +kernel) t83.down j181.down⟩

def j183 : PLift (Closed A10 (path 39 274877906943)) :=
  ⟨combine A10 (path 39 274877906943) 40874087 (by decide +kernel) t82.down j182.down⟩

def j184 : PLift (Closed A10 (path 38 137438953471)) :=
  ⟨combine A10 (path 38 137438953471) 64455507 (by decide +kernel) t81.down j183.down⟩

def j185 : PLift (Closed A10 (path 37 68719476735)) :=
  ⟨combine A10 (path 37 68719476735) 104043795 (by decide +kernel) t80.down j184.down⟩

def j186 : PLift (Closed A10 (path 36 34359738367)) :=
  ⟨combine A10 (path 36 34359738367) 172233412 (by decide +kernel) t79.down j185.down⟩

def j187 : PLift (Closed A10 (path 35 17179869183)) :=
  ⟨combine A10 (path 35 17179869183) 292988868 (by decide +kernel) t78.down j186.down⟩

def j188 : PLift (Closed A10 (path 34 8589934591)) :=
  ⟨combine A10 (path 34 8589934591) 513337952 (by decide +kernel) t77.down j187.down⟩

def j189 : PLift (Closed A10 (path 33 4294967295)) :=
  ⟨combine A10 (path 33 4294967295) 928694554 (by decide +kernel) t76.down j188.down⟩

def j190 : PLift (Closed A10 (path 32 2147483647)) :=
  ⟨combine A10 (path 32 2147483647) 1739753386 (by decide +kernel) t75.down j189.down⟩

def j191 : PLift (Closed A10 (path 31 1073741823)) :=
  ⟨combine A10 (path 31 1073741823) 3385513813 (by decide +kernel) t74.down j190.down⟩

def j192 : PLift (Closed A10 (path 30 536870911)) :=
  ⟨combine A10 (path 30 536870911) 6868035732 (by decide +kernel) t73.down j191.down⟩

def j193 : PLift (Closed A10 (path 29 268435455)) :=
  ⟨combine A10 (path 29 268435455) 14583453122 (by decide +kernel) t72.down j192.down⟩

def j194 : PLift (Closed A10 (path 28 134217727)) :=
  ⟨combine A10 (path 28 134217727) 32560423792 (by decide +kernel) t71.down j193.down⟩

def j195 : PLift (Closed A10 (path 27 67108863)) :=
  ⟨combine A10 (path 27 67108863) 76838158306 (by decide +kernel) t70.down j194.down⟩

def j196 : PLift (Closed A10 (path 26 33554431)) :=
  ⟨combine A10 (path 26 33554431) 192796268243 (by decide +kernel) t69.down j195.down⟩

def j197 : PLift (Closed A10 (path 25 16777215)) :=
  ⟨combine A10 (path 25 16777215) 517862541348 (by decide +kernel) t68.down j196.down⟩

def j198 : PLift (Closed A10 (path 24 8388607)) :=
  ⟨combine A10 (path 24 8388607) 1500856901025 (by decide +kernel) t67.down j197.down⟩

def j199 : PLift (Closed A10 (path 23 4194303)) :=
  ⟨combine A10 (path 23 4194303) 4736243887165 (by decide +kernel) t66.down j198.down⟩

def j200 : PLift (Closed A10 (path 22 2097151)) :=
  ⟨combine A10 (path 22 2097151) 16448263698830 (by decide +kernel) t65.down j199.down⟩

def j201 : PLift (Closed A10 (path 21 1048575)) :=
  ⟨combine A10 (path 21 1048575) 63653492364945 (by decide +kernel) t64.down j200.down⟩

def j202 : PLift (Closed A10 (path 20 524287)) :=
  ⟨combine A10 (path 20 524287) 278581250311393 (by decide +kernel) t63.down j201.down⟩

def j203 : PLift (Closed A10 (path 19 262143)) :=
  ⟨combine A10 (path 19 262143) 1403270826604268 (by decide +kernel) t62.down j202.down⟩

def j204 : PLift (Closed A10 (path 18 131071)) :=
  ⟨combine A10 (path 18 131071) 8309025104300481 (by decide +kernel) t61.down j203.down⟩

def j205 : PLift (Closed A10 (path 17 65535)) :=
  ⟨combine A10 (path 17 65535) 59328697160801684 (by decide +kernel) t60.down j204.down⟩

def j206 : PLift (Closed A10 (path 16 32767)) :=
  ⟨combine A10 (path 16 32767) 527031708714899353 (by decide +kernel) t59.down j205.down⟩

def j207 : PLift (Closed A10 (path 15 16383)) :=
  ⟨combine A10 (path 15 16383) 6053483695536557847 (by decide +kernel) t58.down j206.down⟩

def j208 : PLift (Closed A10 (path 14 8191)) :=
  ⟨combine A10 (path 14 8191) 94339829674020804546 (by decide +kernel) t57.down j207.down⟩

def j209 : PLift (Closed A10 (path 13 4095)) :=
  ⟨combine A10 (path 13 4095) 2120362395216054110796 (by decide +kernel) t56.down j208.down⟩

def j210 : PLift (Closed A10 (path 12 2047)) :=
  ⟨combine A10 (path 12 2047) 74340802098355740382677 (by decide +kernel) t55.down j209.down⟩

def j211 : PLift (Closed A10 (path 11 1023)) :=
  ⟨combine A10 (path 11 1023) 4505142874715799414016052 (by decide +kernel) t54.down j210.down⟩

def j212 : PLift (Closed A10 (path 10 511)) :=
  ⟨combine A10 (path 10 511) 541090757412612771341240632 (by decide +kernel) t53.down j211.down⟩

def j213 : PLift (Closed A10 (path 9 255)) :=
  ⟨combine A10 (path 9 255) 155215026050119888886512686999 (by decide +kernel) t52.down j212.down⟩

def j214 : PLift (Closed A10 (path 8 127)) :=
  ⟨combine A10 (path 8 127) 138079796367791296889480122189049 (by decide +kernel) t51.down j213.down⟩

def j215 : PLift (Closed A10 (path 7 63)) :=
  ⟨combine A10 (path 7 63) 555524843981893040697819512800098694 (by decide +kernel) t50.down j214.down⟩

def j216 : PLift (Closed A10 (path 6 31)) :=
  ⟨combine A10 (path 6 31) 17800006925846512682262571757757443643814 (by decide +kernel) j43.down j215.down⟩

def j217 : PLift (Closed A10 (path 5 15)) :=
  ⟨combine A10 (path 5 15) 11053109713253786504756192837255615259983740040 (by decide +kernel) j42.down j216.down⟩

def j218 : PLift (Closed A10 (path 4 7)) :=
  ⟨combine A10 (path 4 7) 585558415514709925512097796623638663728179694262457318 (by decide +kernel) j41.down j217.down⟩

def j219 : PLift (Closed A10 (path 3 3)) :=
  ⟨combine A10 (path 3 3) 38132060329941421250840275406967873524904998081387076996886495724 (by decide +kernel) j39.down j218.down⟩

def j220 : PLift (Closed A10 (path 2 1)) :=
  ⟨combine A10 (path 2 1) 633680493120367637676929575268030424860460540938397438857824929477181274264797007 (by decide +kernel) j35.down j219.down⟩

def j221 : PLift (Closed A10 (path 1 0)) :=
  ⟨combine A10 (path 1 0) 685757315960195363200380811305059354357325116382133943486098570963418480953364006983708858495503456530227068 (by decide +kernel) j26.down j220.down⟩

def j222 : PLift (Closed A10 (path 5 17)) :=
  ⟨combine A10 (path 5 17) 527031708714899354 (by decide +kernel) t224.down t225.down⟩

def j223 : PLift (Closed A10 (path 4 8)) :=
  ⟨combine A10 (path 4 8) 4505142874715799414016053 (by decide +kernel) t223.down j222.down⟩

def j224 : PLift (Closed A10 (path 9 319)) :=
  ⟨combine A10 (path 9 319) 1500856901025 (by decide +kernel) t231.down t232.down⟩

def j225 : PLift (Closed A10 (path 8 159)) :=
  ⟨combine A10 (path 8 159) 63653492364946 (by decide +kernel) t230.down j224.down⟩

def j226 : PLift (Closed A10 (path 7 79)) :=
  ⟨combine A10 (path 7 79) 8309025104300482 (by decide +kernel) t229.down j225.down⟩

def j227 : PLift (Closed A10 (path 6 39)) :=
  ⟨combine A10 (path 6 39) 6053483695536557847 (by decide +kernel) t228.down j226.down⟩

def j228 : PLift (Closed A10 (path 5 19)) :=
  ⟨combine A10 (path 5 19) 74340802098355740382678 (by decide +kernel) t227.down j227.down⟩

def j229 : PLift (Closed A10 (path 4 9)) :=
  ⟨combine A10 (path 4 9) 155215026050119888886512687000 (by decide +kernel) t226.down j228.down⟩

def j230 : PLift (Closed A10 (path 3 4)) :=
  ⟨combine A10 (path 3 4) 17800006925846512682262571757757443643814 (by decide +kernel) j223.down j229.down⟩

def j231 : PLift (Closed A10 (path 5 21)) :=
  ⟨combine A10 (path 5 21) 6053483695536557847 (by decide +kernel) t234.down t235.down⟩

def j232 : PLift (Closed A10 (path 4 10)) :=
  ⟨combine A10 (path 4 10) 541090757412612771341240632 (by decide +kernel) t233.down j231.down⟩

def j233 : PLift (Closed A10 (path 5 22)) :=
  ⟨combine A10 (path 5 22) 94339829674020804546 (by decide +kernel) t236.down t237.down⟩

def j234 : PLift (Closed A10 (path 17 98303)) :=
  ⟨combine A10 (path 17 98303) 928694555 (by decide +kernel) t250.down t251.down⟩

def j235 : PLift (Closed A10 (path 16 49151)) :=
  ⟨combine A10 (path 16 49151) 3385513814 (by decide +kernel) t249.down j234.down⟩

def j236 : PLift (Closed A10 (path 15 24575)) :=
  ⟨combine A10 (path 15 24575) 14583453123 (by decide +kernel) t248.down j235.down⟩

def j237 : PLift (Closed A10 (path 14 12287)) :=
  ⟨combine A10 (path 14 12287) 76838158307 (by decide +kernel) t247.down j236.down⟩

def j238 : PLift (Closed A10 (path 13 6143)) :=
  ⟨combine A10 (path 13 6143) 517862541349 (by decide +kernel) t246.down j237.down⟩

def j239 : PLift (Closed A10 (path 12 3071)) :=
  ⟨combine A10 (path 12 3071) 4736243887165 (by decide +kernel) t245.down j238.down⟩

def j240 : PLift (Closed A10 (path 11 1535)) :=
  ⟨combine A10 (path 11 1535) 63653492364946 (by decide +kernel) t244.down j239.down⟩

def j241 : PLift (Closed A10 (path 10 767)) :=
  ⟨combine A10 (path 10 767) 1403270826604269 (by decide +kernel) t243.down j240.down⟩

def j242 : PLift (Closed A10 (path 9 383)) :=
  ⟨combine A10 (path 9 383) 59328697160801685 (by decide +kernel) t242.down j241.down⟩

def j243 : PLift (Closed A10 (path 8 191)) :=
  ⟨combine A10 (path 8 191) 6053483695536557847 (by decide +kernel) t241.down j242.down⟩

def j244 : PLift (Closed A10 (path 7 95)) :=
  ⟨combine A10 (path 7 95) 2120362395216054110796 (by decide +kernel) t240.down j243.down⟩

def j245 : PLift (Closed A10 (path 6 47)) :=
  ⟨combine A10 (path 6 47) 4505142874715799414016053 (by decide +kernel) t239.down j244.down⟩

def j246 : PLift (Closed A10 (path 5 23)) :=
  ⟨combine A10 (path 5 23) 155215026050119888886512687000 (by decide +kernel) t238.down j245.down⟩

def j247 : PLift (Closed A10 (path 4 11)) :=
  ⟨combine A10 (path 4 11) 555524843981893040697819512800098694 (by decide +kernel) j233.down j246.down⟩

def j248 : PLift (Closed A10 (path 3 5)) :=
  ⟨combine A10 (path 3 5) 11053109713253786504756192837255615259983740040 (by decide +kernel) j232.down j247.down⟩

def j249 : PLift (Closed A10 (path 2 2)) :=
  ⟨combine A10 (path 2 2) 38132060329941421250840275406967873524904998081387076996886495724 (by decide +kernel) j230.down j248.down⟩

def j250 : PLift (Closed A10 (path 5 24)) :=
  ⟨combine A10 (path 5 24) 527031708714899354 (by decide +kernel) t252.down t253.down⟩

def j251 : PLift (Closed A10 (path 7 103)) :=
  ⟨combine A10 (path 7 103) 63653492364946 (by decide +kernel) t256.down t257.down⟩

def j252 : PLift (Closed A10 (path 6 51)) :=
  ⟨combine A10 (path 6 51) 59328697160801685 (by decide +kernel) t255.down j251.down⟩

def j253 : PLift (Closed A10 (path 5 25)) :=
  ⟨combine A10 (path 5 25) 2120362395216054110797 (by decide +kernel) t254.down j252.down⟩

def j254 : PLift (Closed A10 (path 4 12)) :=
  ⟨combine A10 (path 4 12) 155215026050119888886512687000 (by decide +kernel) j250.down j253.down⟩

def j255 : PLift (Closed A10 (path 5 26)) :=
  ⟨combine A10 (path 5 26) 6053483695536557847 (by decide +kernel) t258.down t259.down⟩

def j256 : PLift (Closed A10 (path 10 895)) :=
  ⟨combine A10 (path 10 895) 192796268244 (by decide +kernel) t265.down t266.down⟩

def j257 : PLift (Closed A10 (path 9 447)) :=
  ⟨combine A10 (path 9 447) 4736243887165 (by decide +kernel) t264.down j256.down⟩

def j258 : PLift (Closed A10 (path 8 223)) :=
  ⟨combine A10 (path 8 223) 278581250311394 (by decide +kernel) t263.down j257.down⟩

def j259 : PLift (Closed A10 (path 7 111)) :=
  ⟨combine A10 (path 7 111) 59328697160801685 (by decide +kernel) t262.down j258.down⟩

def j260 : PLift (Closed A10 (path 6 55)) :=
  ⟨combine A10 (path 6 55) 94339829674020804546 (by decide +kernel) t261.down j259.down⟩

def j261 : PLift (Closed A10 (path 5 27)) :=
  ⟨combine A10 (path 5 27) 4505142874715799414016053 (by decide +kernel) t260.down j260.down⟩

def j262 : PLift (Closed A10 (path 4 13)) :=
  ⟨combine A10 (path 4 13) 138079796367791296889480122189049 (by decide +kernel) j255.down j261.down⟩

def j263 : PLift (Closed A10 (path 3 6)) :=
  ⟨combine A10 (path 3 6) 11053109713253786504756192837255615259983740040 (by decide +kernel) j254.down j262.down⟩

def j264 : PLift (Closed A10 (path 6 57)) :=
  ⟨combine A10 (path 6 57) 59328697160801685 (by decide +kernel) t268.down t269.down⟩

def j265 : PLift (Closed A10 (path 5 28)) :=
  ⟨combine A10 (path 5 28) 74340802098355740382678 (by decide +kernel) t267.down j264.down⟩

def j266 : PLift (Closed A10 (path 7 119)) :=
  ⟨combine A10 (path 7 119) 1403270826604269 (by decide +kernel) t272.down t273.down⟩

def j267 : PLift (Closed A10 (path 6 59)) :=
  ⟨combine A10 (path 6 59) 6053483695536557847 (by decide +kernel) t271.down j266.down⟩

def j268 : PLift (Closed A10 (path 5 29)) :=
  ⟨combine A10 (path 5 29) 4505142874715799414016053 (by decide +kernel) t270.down j267.down⟩

def j269 : PLift (Closed A10 (path 4 14)) :=
  ⟨combine A10 (path 4 14) 555524843981893040697819512800098695 (by decide +kernel) j265.down j268.down⟩

def j270 : PLift (Closed A10 (path 6 60)) :=
  ⟨combine A10 (path 6 60) 6053483695536557848 (by decide +kernel) t274.down t275.down⟩

def j271 : PLift (Closed A10 (path 7 123)) :=
  ⟨combine A10 (path 7 123) 1403270826604269 (by decide +kernel) t277.down t278.down⟩

def j272 : PLift (Closed A10 (path 6 61)) :=
  ⟨combine A10 (path 6 61) 94339829674020804546 (by decide +kernel) t276.down j271.down⟩

def j273 : PLift (Closed A10 (path 5 30)) :=
  ⟨combine A10 (path 5 30) 155215026050119888886512687000 (by decide +kernel) j270.down j272.down⟩

def j274 : PLift (Closed A10 (path 7 125)) :=
  ⟨combine A10 (path 7 125) 59328697160801685 (by decide +kernel) t280.down t281.down⟩

def j275 : PLift (Closed A10 (path 6 62)) :=
  ⟨combine A10 (path 6 62) 4505142874715799414016053 (by decide +kernel) t279.down j274.down⟩

def j276 : PLift (Closed A10 (path 7 126)) :=
  ⟨combine A10 (path 7 126) 2120362395216054110797 (by decide +kernel) t282.down t283.down⟩

def j277 : PLift (Closed A10 (path 8 254)) :=
  ⟨combine A10 (path 8 254) 6053483695536557848 (by decide +kernel) t284.down t285.down⟩

def j278 : PLift (Closed A10 (path 399 1291124939043454294827959586001505937164852896414611756415329678270323811008420597314822676640068915717951585986373746687)) :=
  ⟨combine A10 (path 399 1291124939043454294827959586001505937164852896414611756415329678270323811008420597314822676640068915717951585986373746687) 3 (by decide +kernel) t677.down t678.down⟩

def j279 : PLift (Closed A10 (path 398 645562469521727147413979793000752968582426448207305878207664839135161905504210298657411338320034457858975792993186873343)) :=
  ⟨combine A10 (path 398 645562469521727147413979793000752968582426448207305878207664839135161905504210298657411338320034457858975792993186873343) 3 (by decide +kernel) t676.down j278.down⟩

def j280 : PLift (Closed A10 (path 397 322781234760863573706989896500376484291213224103652939103832419567580952752105149328705669160017228929487896496593436671)) :=
  ⟨combine A10 (path 397 322781234760863573706989896500376484291213224103652939103832419567580952752105149328705669160017228929487896496593436671) 3 (by decide +kernel) t675.down j279.down⟩

def j281 : PLift (Closed A10 (path 396 161390617380431786853494948250188242145606612051826469551916209783790476376052574664352834580008614464743948248296718335)) :=
  ⟨combine A10 (path 396 161390617380431786853494948250188242145606612051826469551916209783790476376052574664352834580008614464743948248296718335) 3 (by decide +kernel) t674.down j280.down⟩

def j282 : PLift (Closed A10 (path 395 80695308690215893426747474125094121072803306025913234775958104891895238188026287332176417290004307232371974124148359167)) :=
  ⟨combine A10 (path 395 80695308690215893426747474125094121072803306025913234775958104891895238188026287332176417290004307232371974124148359167) 3 (by decide +kernel) t673.down j281.down⟩

def j283 : PLift (Closed A10 (path 394 40347654345107946713373737062547060536401653012956617387979052445947619094013143666088208645002153616185987062074179583)) :=
  ⟨combine A10 (path 394 40347654345107946713373737062547060536401653012956617387979052445947619094013143666088208645002153616185987062074179583) 3 (by decide +kernel) t672.down j282.down⟩

def j284 : PLift (Closed A10 (path 393 20173827172553973356686868531273530268200826506478308693989526222973809547006571833044104322501076808092993531037089791)) :=
  ⟨combine A10 (path 393 20173827172553973356686868531273530268200826506478308693989526222973809547006571833044104322501076808092993531037089791) 3 (by decide +kernel) t671.down j283.down⟩

def j285 : PLift (Closed A10 (path 392 10086913586276986678343434265636765134100413253239154346994763111486904773503285916522052161250538404046496765518544895)) :=
  ⟨combine A10 (path 392 10086913586276986678343434265636765134100413253239154346994763111486904773503285916522052161250538404046496765518544895) 3 (by decide +kernel) t670.down j284.down⟩

def j286 : PLift (Closed A10 (path 391 5043456793138493339171717132818382567050206626619577173497381555743452386751642958261026080625269202023248382759272447)) :=
  ⟨combine A10 (path 391 5043456793138493339171717132818382567050206626619577173497381555743452386751642958261026080625269202023248382759272447) 3 (by decide +kernel) t669.down j285.down⟩

def j287 : PLift (Closed A10 (path 390 2521728396569246669585858566409191283525103313309788586748690777871726193375821479130513040312634601011624191379636223)) :=
  ⟨combine A10 (path 390 2521728396569246669585858566409191283525103313309788586748690777871726193375821479130513040312634601011624191379636223) 3 (by decide +kernel) t668.down j286.down⟩

def j288 : PLift (Closed A10 (path 389 1260864198284623334792929283204595641762551656654894293374345388935863096687910739565256520156317300505812095689818111)) :=
  ⟨combine A10 (path 389 1260864198284623334792929283204595641762551656654894293374345388935863096687910739565256520156317300505812095689818111) 3 (by decide +kernel) t667.down j287.down⟩

def j289 : PLift (Closed A10 (path 388 630432099142311667396464641602297820881275828327447146687172694467931548343955369782628260078158650252906047844909055)) :=
  ⟨combine A10 (path 388 630432099142311667396464641602297820881275828327447146687172694467931548343955369782628260078158650252906047844909055) 3 (by decide +kernel) t666.down j288.down⟩

def j290 : PLift (Closed A10 (path 387 315216049571155833698232320801148910440637914163723573343586347233965774171977684891314130039079325126453023922454527)) :=
  ⟨combine A10 (path 387 315216049571155833698232320801148910440637914163723573343586347233965774171977684891314130039079325126453023922454527) 3 (by decide +kernel) t665.down j289.down⟩

def j291 : PLift (Closed A10 (path 386 157608024785577916849116160400574455220318957081861786671793173616982887085988842445657065019539662563226511961227263)) :=
  ⟨combine A10 (path 386 157608024785577916849116160400574455220318957081861786671793173616982887085988842445657065019539662563226511961227263) 3 (by decide +kernel) t664.down j290.down⟩

def j292 : PLift (Closed A10 (path 385 78804012392788958424558080200287227610159478540930893335896586808491443542994421222828532509769831281613255980613631)) :=
  ⟨combine A10 (path 385 78804012392788958424558080200287227610159478540930893335896586808491443542994421222828532509769831281613255980613631) 3 (by decide +kernel) t663.down j291.down⟩

def j293 : PLift (Closed A10 (path 384 39402006196394479212279040100143613805079739270465446667948293404245721771497210611414266254884915640806627990306815)) :=
  ⟨combine A10 (path 384 39402006196394479212279040100143613805079739270465446667948293404245721771497210611414266254884915640806627990306815) 3 (by decide +kernel) t662.down j292.down⟩

def j294 : PLift (Closed A10 (path 383 19701003098197239606139520050071806902539869635232723333974146702122860885748605305707133127442457820403313995153407)) :=
  ⟨combine A10 (path 383 19701003098197239606139520050071806902539869635232723333974146702122860885748605305707133127442457820403313995153407) 3 (by decide +kernel) t661.down j293.down⟩

def j295 : PLift (Closed A10 (path 382 9850501549098619803069760025035903451269934817616361666987073351061430442874302652853566563721228910201656997576703)) :=
  ⟨combine A10 (path 382 9850501549098619803069760025035903451269934817616361666987073351061430442874302652853566563721228910201656997576703) 3 (by decide +kernel) t660.down j294.down⟩

def j296 : PLift (Closed A10 (path 381 4925250774549309901534880012517951725634967408808180833493536675530715221437151326426783281860614455100828498788351)) :=
  ⟨combine A10 (path 381 4925250774549309901534880012517951725634967408808180833493536675530715221437151326426783281860614455100828498788351) 3 (by decide +kernel) t659.down j295.down⟩

def j297 : PLift (Closed A10 (path 380 2462625387274654950767440006258975862817483704404090416746768337765357610718575663213391640930307227550414249394175)) :=
  ⟨combine A10 (path 380 2462625387274654950767440006258975862817483704404090416746768337765357610718575663213391640930307227550414249394175) 3 (by decide +kernel) t658.down j296.down⟩

def j298 : PLift (Closed A10 (path 379 1231312693637327475383720003129487931408741852202045208373384168882678805359287831606695820465153613775207124697087)) :=
  ⟨combine A10 (path 379 1231312693637327475383720003129487931408741852202045208373384168882678805359287831606695820465153613775207124697087) 3 (by decide +kernel) t657.down j297.down⟩

def j299 : PLift (Closed A10 (path 378 615656346818663737691860001564743965704370926101022604186692084441339402679643915803347910232576806887603562348543)) :=
  ⟨combine A10 (path 378 615656346818663737691860001564743965704370926101022604186692084441339402679643915803347910232576806887603562348543) 3 (by decide +kernel) t656.down j298.down⟩

def j300 : PLift (Closed A10 (path 377 307828173409331868845930000782371982852185463050511302093346042220669701339821957901673955116288403443801781174271)) :=
  ⟨combine A10 (path 377 307828173409331868845930000782371982852185463050511302093346042220669701339821957901673955116288403443801781174271) 3 (by decide +kernel) t655.down j299.down⟩

def j301 : PLift (Closed A10 (path 376 153914086704665934422965000391185991426092731525255651046673021110334850669910978950836977558144201721900890587135)) :=
  ⟨combine A10 (path 376 153914086704665934422965000391185991426092731525255651046673021110334850669910978950836977558144201721900890587135) 3 (by decide +kernel) t654.down j300.down⟩

def j302 : PLift (Closed A10 (path 375 76957043352332967211482500195592995713046365762627825523336510555167425334955489475418488779072100860950445293567)) :=
  ⟨combine A10 (path 375 76957043352332967211482500195592995713046365762627825523336510555167425334955489475418488779072100860950445293567) 3 (by decide +kernel) t653.down j301.down⟩

def j303 : PLift (Closed A10 (path 374 38478521676166483605741250097796497856523182881313912761668255277583712667477744737709244389536050430475222646783)) :=
  ⟨combine A10 (path 374 38478521676166483605741250097796497856523182881313912761668255277583712667477744737709244389536050430475222646783) 3 (by decide +kernel) t652.down j302.down⟩

def j304 : PLift (Closed A10 (path 373 19239260838083241802870625048898248928261591440656956380834127638791856333738872368854622194768025215237611323391)) :=
  ⟨combine A10 (path 373 19239260838083241802870625048898248928261591440656956380834127638791856333738872368854622194768025215237611323391) 3 (by decide +kernel) t651.down j303.down⟩

def j305 : PLift (Closed A10 (path 372 9619630419041620901435312524449124464130795720328478190417063819395928166869436184427311097384012607618805661695)) :=
  ⟨combine A10 (path 372 9619630419041620901435312524449124464130795720328478190417063819395928166869436184427311097384012607618805661695) 3 (by decide +kernel) t650.down j304.down⟩

def j306 : PLift (Closed A10 (path 371 4809815209520810450717656262224562232065397860164239095208531909697964083434718092213655548692006303809402830847)) :=
  ⟨combine A10 (path 371 4809815209520810450717656262224562232065397860164239095208531909697964083434718092213655548692006303809402830847) 3 (by decide +kernel) t649.down j305.down⟩

def j307 : PLift (Closed A10 (path 370 2404907604760405225358828131112281116032698930082119547604265954848982041717359046106827774346003151904701415423)) :=
  ⟨combine A10 (path 370 2404907604760405225358828131112281116032698930082119547604265954848982041717359046106827774346003151904701415423) 3 (by decide +kernel) t648.down j306.down⟩

def j308 : PLift (Closed A10 (path 369 1202453802380202612679414065556140558016349465041059773802132977424491020858679523053413887173001575952350707711)) :=
  ⟨combine A10 (path 369 1202453802380202612679414065556140558016349465041059773802132977424491020858679523053413887173001575952350707711) 3 (by decide +kernel) t647.down j307.down⟩

def j309 : PLift (Closed A10 (path 368 601226901190101306339707032778070279008174732520529886901066488712245510429339761526706943586500787976175353855)) :=
  ⟨combine A10 (path 368 601226901190101306339707032778070279008174732520529886901066488712245510429339761526706943586500787976175353855) 3 (by decide +kernel) t646.down j308.down⟩

def j310 : PLift (Closed A10 (path 367 300613450595050653169853516389035139504087366260264943450533244356122755214669880763353471793250393988087676927)) :=
  ⟨combine A10 (path 367 300613450595050653169853516389035139504087366260264943450533244356122755214669880763353471793250393988087676927) 3 (by decide +kernel) t645.down j309.down⟩

def j311 : PLift (Closed A10 (path 366 150306725297525326584926758194517569752043683130132471725266622178061377607334940381676735896625196994043838463)) :=
  ⟨combine A10 (path 366 150306725297525326584926758194517569752043683130132471725266622178061377607334940381676735896625196994043838463) 3 (by decide +kernel) t644.down j310.down⟩

def j312 : PLift (Closed A10 (path 365 75153362648762663292463379097258784876021841565066235862633311089030688803667470190838367948312598497021919231)) :=
  ⟨combine A10 (path 365 75153362648762663292463379097258784876021841565066235862633311089030688803667470190838367948312598497021919231) 3 (by decide +kernel) t643.down j311.down⟩

def j313 : PLift (Closed A10 (path 364 37576681324381331646231689548629392438010920782533117931316655544515344401833735095419183974156299248510959615)) :=
  ⟨combine A10 (path 364 37576681324381331646231689548629392438010920782533117931316655544515344401833735095419183974156299248510959615) 3 (by decide +kernel) t642.down j312.down⟩

def j314 : PLift (Closed A10 (path 363 18788340662190665823115844774314696219005460391266558965658327772257672200916867547709591987078149624255479807)) :=
  ⟨combine A10 (path 363 18788340662190665823115844774314696219005460391266558965658327772257672200916867547709591987078149624255479807) 3 (by decide +kernel) t641.down j313.down⟩

def j315 : PLift (Closed A10 (path 362 9394170331095332911557922387157348109502730195633279482829163886128836100458433773854795993539074812127739903)) :=
  ⟨combine A10 (path 362 9394170331095332911557922387157348109502730195633279482829163886128836100458433773854795993539074812127739903) 3 (by decide +kernel) t640.down j314.down⟩

def j316 : PLift (Closed A10 (path 361 4697085165547666455778961193578674054751365097816639741414581943064418050229216886927397996769537406063869951)) :=
  ⟨combine A10 (path 361 4697085165547666455778961193578674054751365097816639741414581943064418050229216886927397996769537406063869951) 3 (by decide +kernel) t639.down j315.down⟩

def j317 : PLift (Closed A10 (path 360 2348542582773833227889480596789337027375682548908319870707290971532209025114608443463698998384768703031934975)) :=
  ⟨combine A10 (path 360 2348542582773833227889480596789337027375682548908319870707290971532209025114608443463698998384768703031934975) 3 (by decide +kernel) t638.down j316.down⟩

def j318 : PLift (Closed A10 (path 359 1174271291386916613944740298394668513687841274454159935353645485766104512557304221731849499192384351515967487)) :=
  ⟨combine A10 (path 359 1174271291386916613944740298394668513687841274454159935353645485766104512557304221731849499192384351515967487) 4 (by decide +kernel) t637.down j317.down⟩

def j319 : PLift (Closed A10 (path 358 587135645693458306972370149197334256843920637227079967676822742883052256278652110865924749596192175757983743)) :=
  ⟨combine A10 (path 358 587135645693458306972370149197334256843920637227079967676822742883052256278652110865924749596192175757983743) 4 (by decide +kernel) t636.down j318.down⟩

def j320 : PLift (Closed A10 (path 357 293567822846729153486185074598667128421960318613539983838411371441526128139326055432962374798096087878991871)) :=
  ⟨combine A10 (path 357 293567822846729153486185074598667128421960318613539983838411371441526128139326055432962374798096087878991871) 4 (by decide +kernel) t635.down j319.down⟩

def j321 : PLift (Closed A10 (path 356 146783911423364576743092537299333564210980159306769991919205685720763064069663027716481187399048043939495935)) :=
  ⟨combine A10 (path 356 146783911423364576743092537299333564210980159306769991919205685720763064069663027716481187399048043939495935) 4 (by decide +kernel) t634.down j320.down⟩

def j322 : PLift (Closed A10 (path 355 73391955711682288371546268649666782105490079653384995959602842860381532034831513858240593699524021969747967)) :=
  ⟨combine A10 (path 355 73391955711682288371546268649666782105490079653384995959602842860381532034831513858240593699524021969747967) 4 (by decide +kernel) t633.down j321.down⟩

def j323 : PLift (Closed A10 (path 354 36695977855841144185773134324833391052745039826692497979801421430190766017415756929120296849762010984873983)) :=
  ⟨combine A10 (path 354 36695977855841144185773134324833391052745039826692497979801421430190766017415756929120296849762010984873983) 4 (by decide +kernel) t632.down j322.down⟩

def j324 : PLift (Closed A10 (path 353 18347988927920572092886567162416695526372519913346248989900710715095383008707878464560148424881005492436991)) :=
  ⟨combine A10 (path 353 18347988927920572092886567162416695526372519913346248989900710715095383008707878464560148424881005492436991) 4 (by decide +kernel) t631.down j323.down⟩

def j325 : PLift (Closed A10 (path 352 9173994463960286046443283581208347763186259956673124494950355357547691504353939232280074212440502746218495)) :=
  ⟨combine A10 (path 352 9173994463960286046443283581208347763186259956673124494950355357547691504353939232280074212440502746218495) 4 (by decide +kernel) t630.down j324.down⟩

def j326 : PLift (Closed A10 (path 351 4586997231980143023221641790604173881593129978336562247475177678773845752176969616140037106220251373109247)) :=
  ⟨combine A10 (path 351 4586997231980143023221641790604173881593129978336562247475177678773845752176969616140037106220251373109247) 4 (by decide +kernel) t629.down j325.down⟩

def j327 : PLift (Closed A10 (path 350 2293498615990071511610820895302086940796564989168281123737588839386922876088484808070018553110125686554623)) :=
  ⟨combine A10 (path 350 2293498615990071511610820895302086940796564989168281123737588839386922876088484808070018553110125686554623) 4 (by decide +kernel) t628.down j326.down⟩

def j328 : PLift (Closed A10 (path 349 1146749307995035755805410447651043470398282494584140561868794419693461438044242404035009276555062843277311)) :=
  ⟨combine A10 (path 349 1146749307995035755805410447651043470398282494584140561868794419693461438044242404035009276555062843277311) 4 (by decide +kernel) t627.down j327.down⟩

def j329 : PLift (Closed A10 (path 348 573374653997517877902705223825521735199141247292070280934397209846730719022121202017504638277531421638655)) :=
  ⟨combine A10 (path 348 573374653997517877902705223825521735199141247292070280934397209846730719022121202017504638277531421638655) 4 (by decide +kernel) t626.down j328.down⟩

def j330 : PLift (Closed A10 (path 347 286687326998758938951352611912760867599570623646035140467198604923365359511060601008752319138765710819327)) :=
  ⟨combine A10 (path 347 286687326998758938951352611912760867599570623646035140467198604923365359511060601008752319138765710819327) 4 (by decide +kernel) t625.down j329.down⟩

def j331 : PLift (Closed A10 (path 346 143343663499379469475676305956380433799785311823017570233599302461682679755530300504376159569382855409663)) :=
  ⟨combine A10 (path 346 143343663499379469475676305956380433799785311823017570233599302461682679755530300504376159569382855409663) 4 (by decide +kernel) t624.down j330.down⟩

def j332 : PLift (Closed A10 (path 345 71671831749689734737838152978190216899892655911508785116799651230841339877765150252188079784691427704831)) :=
  ⟨combine A10 (path 345 71671831749689734737838152978190216899892655911508785116799651230841339877765150252188079784691427704831) 4 (by decide +kernel) t623.down j331.down⟩

def j333 : PLift (Closed A10 (path 344 35835915874844867368919076489095108449946327955754392558399825615420669938882575126094039892345713852415)) :=
  ⟨combine A10 (path 344 35835915874844867368919076489095108449946327955754392558399825615420669938882575126094039892345713852415) 4 (by decide +kernel) t622.down j332.down⟩

def j334 : PLift (Closed A10 (path 343 17917957937422433684459538244547554224973163977877196279199912807710334969441287563047019946172856926207)) :=
  ⟨combine A10 (path 343 17917957937422433684459538244547554224973163977877196279199912807710334969441287563047019946172856926207) 4 (by decide +kernel) t621.down j333.down⟩

def j335 : PLift (Closed A10 (path 342 8958978968711216842229769122273777112486581988938598139599956403855167484720643781523509973086428463103)) :=
  ⟨combine A10 (path 342 8958978968711216842229769122273777112486581988938598139599956403855167484720643781523509973086428463103) 4 (by decide +kernel) t620.down j334.down⟩

def j336 : PLift (Closed A10 (path 341 4479489484355608421114884561136888556243290994469299069799978201927583742360321890761754986543214231551)) :=
  ⟨combine A10 (path 341 4479489484355608421114884561136888556243290994469299069799978201927583742360321890761754986543214231551) 4 (by decide +kernel) t619.down j335.down⟩

def j337 : PLift (Closed A10 (path 340 2239744742177804210557442280568444278121645497234649534899989100963791871180160945380877493271607115775)) :=
  ⟨combine A10 (path 340 2239744742177804210557442280568444278121645497234649534899989100963791871180160945380877493271607115775) 4 (by decide +kernel) t618.down j336.down⟩

def j338 : PLift (Closed A10 (path 339 1119872371088902105278721140284222139060822748617324767449994550481895935590080472690438746635803557887)) :=
  ⟨combine A10 (path 339 1119872371088902105278721140284222139060822748617324767449994550481895935590080472690438746635803557887) 4 (by decide +kernel) t617.down j337.down⟩

def j339 : PLift (Closed A10 (path 338 559936185544451052639360570142111069530411374308662383724997275240947967795040236345219373317901778943)) :=
  ⟨combine A10 (path 338 559936185544451052639360570142111069530411374308662383724997275240947967795040236345219373317901778943) 4 (by decide +kernel) t616.down j338.down⟩

def j340 : PLift (Closed A10 (path 337 279968092772225526319680285071055534765205687154331191862498637620473983897520118172609686658950889471)) :=
  ⟨combine A10 (path 337 279968092772225526319680285071055534765205687154331191862498637620473983897520118172609686658950889471) 4 (by decide +kernel) t615.down j339.down⟩

def j341 : PLift (Closed A10 (path 336 139984046386112763159840142535527767382602843577165595931249318810236991948760059086304843329475444735)) :=
  ⟨combine A10 (path 336 139984046386112763159840142535527767382602843577165595931249318810236991948760059086304843329475444735) 4 (by decide +kernel) t614.down j340.down⟩

def j342 : PLift (Closed A10 (path 335 69992023193056381579920071267763883691301421788582797965624659405118495974380029543152421664737722367)) :=
  ⟨combine A10 (path 335 69992023193056381579920071267763883691301421788582797965624659405118495974380029543152421664737722367) 4 (by decide +kernel) t613.down j341.down⟩

def j343 : PLift (Closed A10 (path 334 34996011596528190789960035633881941845650710894291398982812329702559247987190014771576210832368861183)) :=
  ⟨combine A10 (path 334 34996011596528190789960035633881941845650710894291398982812329702559247987190014771576210832368861183) 4 (by decide +kernel) t612.down j342.down⟩

def j344 : PLift (Closed A10 (path 333 17498005798264095394980017816940970922825355447145699491406164851279623993595007385788105416184430591)) :=
  ⟨combine A10 (path 333 17498005798264095394980017816940970922825355447145699491406164851279623993595007385788105416184430591) 4 (by decide +kernel) t611.down j343.down⟩

def j345 : PLift (Closed A10 (path 332 8749002899132047697490008908470485461412677723572849745703082425639811996797503692894052708092215295)) :=
  ⟨combine A10 (path 332 8749002899132047697490008908470485461412677723572849745703082425639811996797503692894052708092215295) 4 (by decide +kernel) t610.down j344.down⟩

def j346 : PLift (Closed A10 (path 331 4374501449566023848745004454235242730706338861786424872851541212819905998398751846447026354046107647)) :=
  ⟨combine A10 (path 331 4374501449566023848745004454235242730706338861786424872851541212819905998398751846447026354046107647) 4 (by decide +kernel) t609.down j345.down⟩

def j347 : PLift (Closed A10 (path 330 2187250724783011924372502227117621365353169430893212436425770606409952999199375923223513177023053823)) :=
  ⟨combine A10 (path 330 2187250724783011924372502227117621365353169430893212436425770606409952999199375923223513177023053823) 4 (by decide +kernel) t608.down j346.down⟩

def j348 : PLift (Closed A10 (path 329 1093625362391505962186251113558810682676584715446606218212885303204976499599687961611756588511526911)) :=
  ⟨combine A10 (path 329 1093625362391505962186251113558810682676584715446606218212885303204976499599687961611756588511526911) 4 (by decide +kernel) t607.down j347.down⟩

def j349 : PLift (Closed A10 (path 328 546812681195752981093125556779405341338292357723303109106442651602488249799843980805878294255763455)) :=
  ⟨combine A10 (path 328 546812681195752981093125556779405341338292357723303109106442651602488249799843980805878294255763455) 4 (by decide +kernel) t606.down j348.down⟩

def j350 : PLift (Closed A10 (path 327 273406340597876490546562778389702670669146178861651554553221325801244124899921990402939147127881727)) :=
  ⟨combine A10 (path 327 273406340597876490546562778389702670669146178861651554553221325801244124899921990402939147127881727) 4 (by decide +kernel) t605.down j349.down⟩

def j351 : PLift (Closed A10 (path 326 136703170298938245273281389194851335334573089430825777276610662900622062449960995201469573563940863)) :=
  ⟨combine A10 (path 326 136703170298938245273281389194851335334573089430825777276610662900622062449960995201469573563940863) 4 (by decide +kernel) t604.down j350.down⟩

def j352 : PLift (Closed A10 (path 325 68351585149469122636640694597425667667286544715412888638305331450311031224980497600734786781970431)) :=
  ⟨combine A10 (path 325 68351585149469122636640694597425667667286544715412888638305331450311031224980497600734786781970431) 4 (by decide +kernel) t603.down j351.down⟩

def j353 : PLift (Closed A10 (path 324 34175792574734561318320347298712833833643272357706444319152665725155515612490248800367393390985215)) :=
  ⟨combine A10 (path 324 34175792574734561318320347298712833833643272357706444319152665725155515612490248800367393390985215) 4 (by decide +kernel) t602.down j352.down⟩

def j354 : PLift (Closed A10 (path 323 17087896287367280659160173649356416916821636178853222159576332862577757806245124400183696695492607)) :=
  ⟨combine A10 (path 323 17087896287367280659160173649356416916821636178853222159576332862577757806245124400183696695492607) 5 (by decide +kernel) t601.down j353.down⟩

def j355 : PLift (Closed A10 (path 322 8543948143683640329580086824678208458410818089426611079788166431288878903122562200091848347746303)) :=
  ⟨combine A10 (path 322 8543948143683640329580086824678208458410818089426611079788166431288878903122562200091848347746303) 5 (by decide +kernel) t600.down j354.down⟩

def j356 : PLift (Closed A10 (path 321 4271974071841820164790043412339104229205409044713305539894083215644439451561281100045924173873151)) :=
  ⟨combine A10 (path 321 4271974071841820164790043412339104229205409044713305539894083215644439451561281100045924173873151) 5 (by decide +kernel) t599.down j355.down⟩

def j357 : PLift (Closed A10 (path 320 2135987035920910082395021706169552114602704522356652769947041607822219725780640550022962086936575)) :=
  ⟨combine A10 (path 320 2135987035920910082395021706169552114602704522356652769947041607822219725780640550022962086936575) 5 (by decide +kernel) t598.down j356.down⟩

def j358 : PLift (Closed A10 (path 319 1067993517960455041197510853084776057301352261178326384973520803911109862890320275011481043468287)) :=
  ⟨combine A10 (path 319 1067993517960455041197510853084776057301352261178326384973520803911109862890320275011481043468287) 5 (by decide +kernel) t597.down j357.down⟩

def j359 : PLift (Closed A10 (path 318 533996758980227520598755426542388028650676130589163192486760401955554931445160137505740521734143)) :=
  ⟨combine A10 (path 318 533996758980227520598755426542388028650676130589163192486760401955554931445160137505740521734143) 5 (by decide +kernel) t596.down j358.down⟩

def j360 : PLift (Closed A10 (path 317 266998379490113760299377713271194014325338065294581596243380200977777465722580068752870260867071)) :=
  ⟨combine A10 (path 317 266998379490113760299377713271194014325338065294581596243380200977777465722580068752870260867071) 5 (by decide +kernel) t595.down j359.down⟩

def j361 : PLift (Closed A10 (path 316 133499189745056880149688856635597007162669032647290798121690100488888732861290034376435130433535)) :=
  ⟨combine A10 (path 316 133499189745056880149688856635597007162669032647290798121690100488888732861290034376435130433535) 5 (by decide +kernel) t594.down j360.down⟩

def j362 : PLift (Closed A10 (path 315 66749594872528440074844428317798503581334516323645399060845050244444366430645017188217565216767)) :=
  ⟨combine A10 (path 315 66749594872528440074844428317798503581334516323645399060845050244444366430645017188217565216767) 5 (by decide +kernel) t593.down j361.down⟩

def j363 : PLift (Closed A10 (path 314 33374797436264220037422214158899251790667258161822699530422525122222183215322508594108782608383)) :=
  ⟨combine A10 (path 314 33374797436264220037422214158899251790667258161822699530422525122222183215322508594108782608383) 5 (by decide +kernel) t592.down j362.down⟩

def j364 : PLift (Closed A10 (path 313 16687398718132110018711107079449625895333629080911349765211262561111091607661254297054391304191)) :=
  ⟨combine A10 (path 313 16687398718132110018711107079449625895333629080911349765211262561111091607661254297054391304191) 5 (by decide +kernel) t591.down j363.down⟩

def j365 : PLift (Closed A10 (path 312 8343699359066055009355553539724812947666814540455674882605631280555545803830627148527195652095)) :=
  ⟨combine A10 (path 312 8343699359066055009355553539724812947666814540455674882605631280555545803830627148527195652095) 5 (by decide +kernel) t590.down j364.down⟩

def j366 : PLift (Closed A10 (path 311 4171849679533027504677776769862406473833407270227837441302815640277772901915313574263597826047)) :=
  ⟨combine A10 (path 311 4171849679533027504677776769862406473833407270227837441302815640277772901915313574263597826047) 5 (by decide +kernel) t589.down j365.down⟩

def j367 : PLift (Closed A10 (path 310 2085924839766513752338888384931203236916703635113918720651407820138886450957656787131798913023)) :=
  ⟨combine A10 (path 310 2085924839766513752338888384931203236916703635113918720651407820138886450957656787131798913023) 5 (by decide +kernel) t588.down j366.down⟩

def j368 : PLift (Closed A10 (path 309 1042962419883256876169444192465601618458351817556959360325703910069443225478828393565899456511)) :=
  ⟨combine A10 (path 309 1042962419883256876169444192465601618458351817556959360325703910069443225478828393565899456511) 5 (by decide +kernel) t587.down j367.down⟩

def j369 : PLift (Closed A10 (path 308 521481209941628438084722096232800809229175908778479680162851955034721612739414196782949728255)) :=
  ⟨combine A10 (path 308 521481209941628438084722096232800809229175908778479680162851955034721612739414196782949728255) 5 (by decide +kernel) t586.down j368.down⟩

def j370 : PLift (Closed A10 (path 307 260740604970814219042361048116400404614587954389239840081425977517360806369707098391474864127)) :=
  ⟨combine A10 (path 307 260740604970814219042361048116400404614587954389239840081425977517360806369707098391474864127) 5 (by decide +kernel) t585.down j369.down⟩

def j371 : PLift (Closed A10 (path 306 130370302485407109521180524058200202307293977194619920040712988758680403184853549195737432063)) :=
  ⟨combine A10 (path 306 130370302485407109521180524058200202307293977194619920040712988758680403184853549195737432063) 5 (by decide +kernel) t584.down j370.down⟩

def j372 : PLift (Closed A10 (path 305 65185151242703554760590262029100101153646988597309960020356494379340201592426774597868716031)) :=
  ⟨combine A10 (path 305 65185151242703554760590262029100101153646988597309960020356494379340201592426774597868716031) 5 (by decide +kernel) t583.down j371.down⟩

def j373 : PLift (Closed A10 (path 304 32592575621351777380295131014550050576823494298654980010178247189670100796213387298934358015)) :=
  ⟨combine A10 (path 304 32592575621351777380295131014550050576823494298654980010178247189670100796213387298934358015) 5 (by decide +kernel) t582.down j372.down⟩

def j374 : PLift (Closed A10 (path 303 16296287810675888690147565507275025288411747149327490005089123594835050398106693649467179007)) :=
  ⟨combine A10 (path 303 16296287810675888690147565507275025288411747149327490005089123594835050398106693649467179007) 5 (by decide +kernel) t581.down j373.down⟩

def j375 : PLift (Closed A10 (path 302 8148143905337944345073782753637512644205873574663745002544561797417525199053346824733589503)) :=
  ⟨combine A10 (path 302 8148143905337944345073782753637512644205873574663745002544561797417525199053346824733589503) 5 (by decide +kernel) t580.down j374.down⟩

def j376 : PLift (Closed A10 (path 301 4074071952668972172536891376818756322102936787331872501272280898708762599526673412366794751)) :=
  ⟨combine A10 (path 301 4074071952668972172536891376818756322102936787331872501272280898708762599526673412366794751) 5 (by decide +kernel) t579.down j375.down⟩

def j377 : PLift (Closed A10 (path 300 2037035976334486086268445688409378161051468393665936250636140449354381299763336706183397375)) :=
  ⟨combine A10 (path 300 2037035976334486086268445688409378161051468393665936250636140449354381299763336706183397375) 5 (by decide +kernel) t578.down j376.down⟩

def j378 : PLift (Closed A10 (path 299 1018517988167243043134222844204689080525734196832968125318070224677190649881668353091698687)) :=
  ⟨combine A10 (path 299 1018517988167243043134222844204689080525734196832968125318070224677190649881668353091698687) 6 (by decide +kernel) t577.down j377.down⟩

def j379 : PLift (Closed A10 (path 298 509258994083621521567111422102344540262867098416484062659035112338595324940834176545849343)) :=
  ⟨combine A10 (path 298 509258994083621521567111422102344540262867098416484062659035112338595324940834176545849343) 6 (by decide +kernel) t576.down j378.down⟩

def j380 : PLift (Closed A10 (path 297 254629497041810760783555711051172270131433549208242031329517556169297662470417088272924671)) :=
  ⟨combine A10 (path 297 254629497041810760783555711051172270131433549208242031329517556169297662470417088272924671) 6 (by decide +kernel) t575.down j379.down⟩

def j381 : PLift (Closed A10 (path 296 127314748520905380391777855525586135065716774604121015664758778084648831235208544136462335)) :=
  ⟨combine A10 (path 296 127314748520905380391777855525586135065716774604121015664758778084648831235208544136462335) 6 (by decide +kernel) t574.down j380.down⟩

def j382 : PLift (Closed A10 (path 295 63657374260452690195888927762793067532858387302060507832379389042324415617604272068231167)) :=
  ⟨combine A10 (path 295 63657374260452690195888927762793067532858387302060507832379389042324415617604272068231167) 6 (by decide +kernel) t573.down j381.down⟩

def j383 : PLift (Closed A10 (path 294 31828687130226345097944463881396533766429193651030253916189694521162207808802136034115583)) :=
  ⟨combine A10 (path 294 31828687130226345097944463881396533766429193651030253916189694521162207808802136034115583) 6 (by decide +kernel) t572.down j382.down⟩

def j384 : PLift (Closed A10 (path 293 15914343565113172548972231940698266883214596825515126958094847260581103904401068017057791)) :=
  ⟨combine A10 (path 293 15914343565113172548972231940698266883214596825515126958094847260581103904401068017057791) 6 (by decide +kernel) t571.down j383.down⟩

def j385 : PLift (Closed A10 (path 292 7957171782556586274486115970349133441607298412757563479047423630290551952200534008528895)) :=
  ⟨combine A10 (path 292 7957171782556586274486115970349133441607298412757563479047423630290551952200534008528895) 6 (by decide +kernel) t570.down j384.down⟩

def j386 : PLift (Closed A10 (path 291 3978585891278293137243057985174566720803649206378781739523711815145275976100267004264447)) :=
  ⟨combine A10 (path 291 3978585891278293137243057985174566720803649206378781739523711815145275976100267004264447) 6 (by decide +kernel) t569.down j385.down⟩

def j387 : PLift (Closed A10 (path 290 1989292945639146568621528992587283360401824603189390869761855907572637988050133502132223)) :=
  ⟨combine A10 (path 290 1989292945639146568621528992587283360401824603189390869761855907572637988050133502132223) 6 (by decide +kernel) t568.down j386.down⟩

def j388 : PLift (Closed A10 (path 289 994646472819573284310764496293641680200912301594695434880927953786318994025066751066111)) :=
  ⟨combine A10 (path 289 994646472819573284310764496293641680200912301594695434880927953786318994025066751066111) 6 (by decide +kernel) t567.down j387.down⟩

def j389 : PLift (Closed A10 (path 288 497323236409786642155382248146820840100456150797347717440463976893159497012533375533055)) :=
  ⟨combine A10 (path 288 497323236409786642155382248146820840100456150797347717440463976893159497012533375533055) 6 (by decide +kernel) t566.down j388.down⟩

def j390 : PLift (Closed A10 (path 287 248661618204893321077691124073410420050228075398673858720231988446579748506266687766527)) :=
  ⟨combine A10 (path 287 248661618204893321077691124073410420050228075398673858720231988446579748506266687766527) 6 (by decide +kernel) t565.down j389.down⟩

def j391 : PLift (Closed A10 (path 286 124330809102446660538845562036705210025114037699336929360115994223289874253133343883263)) :=
  ⟨combine A10 (path 286 124330809102446660538845562036705210025114037699336929360115994223289874253133343883263) 6 (by decide +kernel) t564.down j390.down⟩

def j392 : PLift (Closed A10 (path 285 62165404551223330269422781018352605012557018849668464680057997111644937126566671941631)) :=
  ⟨combine A10 (path 285 62165404551223330269422781018352605012557018849668464680057997111644937126566671941631) 6 (by decide +kernel) t563.down j391.down⟩

def j393 : PLift (Closed A10 (path 284 31082702275611665134711390509176302506278509424834232340028998555822468563283335970815)) :=
  ⟨combine A10 (path 284 31082702275611665134711390509176302506278509424834232340028998555822468563283335970815) 6 (by decide +kernel) t562.down j392.down⟩

def j394 : PLift (Closed A10 (path 283 15541351137805832567355695254588151253139254712417116170014499277911234281641667985407)) :=
  ⟨combine A10 (path 283 15541351137805832567355695254588151253139254712417116170014499277911234281641667985407) 6 (by decide +kernel) t561.down j393.down⟩

def j395 : PLift (Closed A10 (path 282 7770675568902916283677847627294075626569627356208558085007249638955617140820833992703)) :=
  ⟨combine A10 (path 282 7770675568902916283677847627294075626569627356208558085007249638955617140820833992703) 6 (by decide +kernel) t560.down j394.down⟩

def j396 : PLift (Closed A10 (path 281 3885337784451458141838923813647037813284813678104279042503624819477808570410416996351)) :=
  ⟨combine A10 (path 281 3885337784451458141838923813647037813284813678104279042503624819477808570410416996351) 7 (by decide +kernel) t559.down j395.down⟩

def j397 : PLift (Closed A10 (path 280 1942668892225729070919461906823518906642406839052139521251812409738904285205208498175)) :=
  ⟨combine A10 (path 280 1942668892225729070919461906823518906642406839052139521251812409738904285205208498175) 7 (by decide +kernel) t558.down j396.down⟩

def j398 : PLift (Closed A10 (path 279 971334446112864535459730953411759453321203419526069760625906204869452142602604249087)) :=
  ⟨combine A10 (path 279 971334446112864535459730953411759453321203419526069760625906204869452142602604249087) 7 (by decide +kernel) t557.down j397.down⟩

def j399 : PLift (Closed A10 (path 278 485667223056432267729865476705879726660601709763034880312953102434726071301302124543)) :=
  ⟨combine A10 (path 278 485667223056432267729865476705879726660601709763034880312953102434726071301302124543) 7 (by decide +kernel) t556.down j398.down⟩

def j400 : PLift (Closed A10 (path 277 242833611528216133864932738352939863330300854881517440156476551217363035650651062271)) :=
  ⟨combine A10 (path 277 242833611528216133864932738352939863330300854881517440156476551217363035650651062271) 7 (by decide +kernel) t555.down j399.down⟩

def j401 : PLift (Closed A10 (path 276 121416805764108066932466369176469931665150427440758720078238275608681517825325531135)) :=
  ⟨combine A10 (path 276 121416805764108066932466369176469931665150427440758720078238275608681517825325531135) 7 (by decide +kernel) t554.down j400.down⟩

def j402 : PLift (Closed A10 (path 275 60708402882054033466233184588234965832575213720379360039119137804340758912662765567)) :=
  ⟨combine A10 (path 275 60708402882054033466233184588234965832575213720379360039119137804340758912662765567) 7 (by decide +kernel) t553.down j401.down⟩

def j403 : PLift (Closed A10 (path 274 30354201441027016733116592294117482916287606860189680019559568902170379456331382783)) :=
  ⟨combine A10 (path 274 30354201441027016733116592294117482916287606860189680019559568902170379456331382783) 7 (by decide +kernel) t552.down j402.down⟩

def j404 : PLift (Closed A10 (path 273 15177100720513508366558296147058741458143803430094840009779784451085189728165691391)) :=
  ⟨combine A10 (path 273 15177100720513508366558296147058741458143803430094840009779784451085189728165691391) 7 (by decide +kernel) t551.down j403.down⟩

def j405 : PLift (Closed A10 (path 272 7588550360256754183279148073529370729071901715047420004889892225542594864082845695)) :=
  ⟨combine A10 (path 272 7588550360256754183279148073529370729071901715047420004889892225542594864082845695) 7 (by decide +kernel) t550.down j404.down⟩

def j406 : PLift (Closed A10 (path 271 3794275180128377091639574036764685364535950857523710002444946112771297432041422847)) :=
  ⟨combine A10 (path 271 3794275180128377091639574036764685364535950857523710002444946112771297432041422847) 7 (by decide +kernel) t549.down j405.down⟩

def j407 : PLift (Closed A10 (path 270 1897137590064188545819787018382342682267975428761855001222473056385648716020711423)) :=
  ⟨combine A10 (path 270 1897137590064188545819787018382342682267975428761855001222473056385648716020711423) 7 (by decide +kernel) t548.down j406.down⟩

def j408 : PLift (Closed A10 (path 269 948568795032094272909893509191171341133987714380927500611236528192824358010355711)) :=
  ⟨combine A10 (path 269 948568795032094272909893509191171341133987714380927500611236528192824358010355711) 7 (by decide +kernel) t547.down j407.down⟩

def j409 : PLift (Closed A10 (path 268 474284397516047136454946754595585670566993857190463750305618264096412179005177855)) :=
  ⟨combine A10 (path 268 474284397516047136454946754595585670566993857190463750305618264096412179005177855) 7 (by decide +kernel) t546.down j408.down⟩

def j410 : PLift (Closed A10 (path 267 237142198758023568227473377297792835283496928595231875152809132048206089502588927)) :=
  ⟨combine A10 (path 267 237142198758023568227473377297792835283496928595231875152809132048206089502588927) 8 (by decide +kernel) t545.down j409.down⟩

def j411 : PLift (Closed A10 (path 266 118571099379011784113736688648896417641748464297615937576404566024103044751294463)) :=
  ⟨combine A10 (path 266 118571099379011784113736688648896417641748464297615937576404566024103044751294463) 8 (by decide +kernel) t544.down j410.down⟩

def j412 : PLift (Closed A10 (path 265 59285549689505892056868344324448208820874232148807968788202283012051522375647231)) :=
  ⟨combine A10 (path 265 59285549689505892056868344324448208820874232148807968788202283012051522375647231) 8 (by decide +kernel) t543.down j411.down⟩

def j413 : PLift (Closed A10 (path 264 29642774844752946028434172162224104410437116074403984394101141506025761187823615)) :=
  ⟨combine A10 (path 264 29642774844752946028434172162224104410437116074403984394101141506025761187823615) 8 (by decide +kernel) t542.down j412.down⟩

def j414 : PLift (Closed A10 (path 263 14821387422376473014217086081112052205218558037201992197050570753012880593911807)) :=
  ⟨combine A10 (path 263 14821387422376473014217086081112052205218558037201992197050570753012880593911807) 8 (by decide +kernel) t541.down j413.down⟩

def j415 : PLift (Closed A10 (path 262 7410693711188236507108543040556026102609279018600996098525285376506440296955903)) :=
  ⟨combine A10 (path 262 7410693711188236507108543040556026102609279018600996098525285376506440296955903) 8 (by decide +kernel) t540.down j414.down⟩

def j416 : PLift (Closed A10 (path 261 3705346855594118253554271520278013051304639509300498049262642688253220148477951)) :=
  ⟨combine A10 (path 261 3705346855594118253554271520278013051304639509300498049262642688253220148477951) 8 (by decide +kernel) t539.down j415.down⟩

def j417 : PLift (Closed A10 (path 260 1852673427797059126777135760139006525652319754650249024631321344126610074238975)) :=
  ⟨combine A10 (path 260 1852673427797059126777135760139006525652319754650249024631321344126610074238975) 8 (by decide +kernel) t538.down j416.down⟩

def j418 : PLift (Closed A10 (path 259 926336713898529563388567880069503262826159877325124512315660672063305037119487)) :=
  ⟨combine A10 (path 259 926336713898529563388567880069503262826159877325124512315660672063305037119487) 8 (by decide +kernel) t537.down j417.down⟩

def j419 : PLift (Closed A10 (path 258 463168356949264781694283940034751631413079938662562256157830336031652518559743)) :=
  ⟨combine A10 (path 258 463168356949264781694283940034751631413079938662562256157830336031652518559743) 8 (by decide +kernel) t536.down j418.down⟩

def j420 : PLift (Closed A10 (path 257 231584178474632390847141970017375815706539969331281128078915168015826259279871)) :=
  ⟨combine A10 (path 257 231584178474632390847141970017375815706539969331281128078915168015826259279871) 8 (by decide +kernel) t535.down j419.down⟩

def j421 : PLift (Closed A10 (path 256 115792089237316195423570985008687907853269984665640564039457584007913129639935)) :=
  ⟨combine A10 (path 256 115792089237316195423570985008687907853269984665640564039457584007913129639935) 9 (by decide +kernel) t534.down j420.down⟩

def j422 : PLift (Closed A10 (path 255 57896044618658097711785492504343953926634992332820282019728792003956564819967)) :=
  ⟨combine A10 (path 255 57896044618658097711785492504343953926634992332820282019728792003956564819967) 9 (by decide +kernel) t533.down j421.down⟩

def j423 : PLift (Closed A10 (path 254 28948022309329048855892746252171976963317496166410141009864396001978282409983)) :=
  ⟨combine A10 (path 254 28948022309329048855892746252171976963317496166410141009864396001978282409983) 9 (by decide +kernel) t532.down j422.down⟩

def j424 : PLift (Closed A10 (path 253 14474011154664524427946373126085988481658748083205070504932198000989141204991)) :=
  ⟨combine A10 (path 253 14474011154664524427946373126085988481658748083205070504932198000989141204991) 9 (by decide +kernel) t531.down j423.down⟩

def j425 : PLift (Closed A10 (path 252 7237005577332262213973186563042994240829374041602535252466099000494570602495)) :=
  ⟨combine A10 (path 252 7237005577332262213973186563042994240829374041602535252466099000494570602495) 9 (by decide +kernel) t530.down j424.down⟩

def j426 : PLift (Closed A10 (path 251 3618502788666131106986593281521497120414687020801267626233049500247285301247)) :=
  ⟨combine A10 (path 251 3618502788666131106986593281521497120414687020801267626233049500247285301247) 9 (by decide +kernel) t529.down j425.down⟩

def j427 : PLift (Closed A10 (path 250 1809251394333065553493296640760748560207343510400633813116524750123642650623)) :=
  ⟨combine A10 (path 250 1809251394333065553493296640760748560207343510400633813116524750123642650623) 9 (by decide +kernel) t528.down j426.down⟩

def j428 : PLift (Closed A10 (path 249 904625697166532776746648320380374280103671755200316906558262375061821325311)) :=
  ⟨combine A10 (path 249 904625697166532776746648320380374280103671755200316906558262375061821325311) 9 (by decide +kernel) t527.down j427.down⟩

def j429 : PLift (Closed A10 (path 248 452312848583266388373324160190187140051835877600158453279131187530910662655)) :=
  ⟨combine A10 (path 248 452312848583266388373324160190187140051835877600158453279131187530910662655) 9 (by decide +kernel) t526.down j428.down⟩

def j430 : PLift (Closed A10 (path 247 226156424291633194186662080095093570025917938800079226639565593765455331327)) :=
  ⟨combine A10 (path 247 226156424291633194186662080095093570025917938800079226639565593765455331327) 10 (by decide +kernel) t525.down j429.down⟩

def j431 : PLift (Closed A10 (path 246 113078212145816597093331040047546785012958969400039613319782796882727665663)) :=
  ⟨combine A10 (path 246 113078212145816597093331040047546785012958969400039613319782796882727665663) 10 (by decide +kernel) t524.down j430.down⟩

def j432 : PLift (Closed A10 (path 245 56539106072908298546665520023773392506479484700019806659891398441363832831)) :=
  ⟨combine A10 (path 245 56539106072908298546665520023773392506479484700019806659891398441363832831) 10 (by decide +kernel) t523.down j431.down⟩

def j433 : PLift (Closed A10 (path 244 28269553036454149273332760011886696253239742350009903329945699220681916415)) :=
  ⟨combine A10 (path 244 28269553036454149273332760011886696253239742350009903329945699220681916415) 10 (by decide +kernel) t522.down j432.down⟩

def j434 : PLift (Closed A10 (path 243 14134776518227074636666380005943348126619871175004951664972849610340958207)) :=
  ⟨combine A10 (path 243 14134776518227074636666380005943348126619871175004951664972849610340958207) 10 (by decide +kernel) t521.down j433.down⟩

def j435 : PLift (Closed A10 (path 242 7067388259113537318333190002971674063309935587502475832486424805170479103)) :=
  ⟨combine A10 (path 242 7067388259113537318333190002971674063309935587502475832486424805170479103) 10 (by decide +kernel) t520.down j434.down⟩

def j436 : PLift (Closed A10 (path 241 3533694129556768659166595001485837031654967793751237916243212402585239551)) :=
  ⟨combine A10 (path 241 3533694129556768659166595001485837031654967793751237916243212402585239551) 10 (by decide +kernel) t519.down j435.down⟩

def j437 : PLift (Closed A10 (path 240 1766847064778384329583297500742918515827483896875618958121606201292619775)) :=
  ⟨combine A10 (path 240 1766847064778384329583297500742918515827483896875618958121606201292619775) 10 (by decide +kernel) t518.down j436.down⟩

def j438 : PLift (Closed A10 (path 239 883423532389192164791648750371459257913741948437809479060803100646309887)) :=
  ⟨combine A10 (path 239 883423532389192164791648750371459257913741948437809479060803100646309887) 11 (by decide +kernel) t517.down j437.down⟩

def j439 : PLift (Closed A10 (path 238 441711766194596082395824375185729628956870974218904739530401550323154943)) :=
  ⟨combine A10 (path 238 441711766194596082395824375185729628956870974218904739530401550323154943) 11 (by decide +kernel) t516.down j438.down⟩

def j440 : PLift (Closed A10 (path 237 220855883097298041197912187592864814478435487109452369765200775161577471)) :=
  ⟨combine A10 (path 237 220855883097298041197912187592864814478435487109452369765200775161577471) 11 (by decide +kernel) t515.down j439.down⟩

def j441 : PLift (Closed A10 (path 236 110427941548649020598956093796432407239217743554726184882600387580788735)) :=
  ⟨combine A10 (path 236 110427941548649020598956093796432407239217743554726184882600387580788735) 11 (by decide +kernel) t514.down j440.down⟩

def j442 : PLift (Closed A10 (path 235 55213970774324510299478046898216203619608871777363092441300193790394367)) :=
  ⟨combine A10 (path 235 55213970774324510299478046898216203619608871777363092441300193790394367) 11 (by decide +kernel) t513.down j441.down⟩

def j443 : PLift (Closed A10 (path 234 27606985387162255149739023449108101809804435888681546220650096895197183)) :=
  ⟨combine A10 (path 234 27606985387162255149739023449108101809804435888681546220650096895197183) 11 (by decide +kernel) t512.down j442.down⟩

def j444 : PLift (Closed A10 (path 233 13803492693581127574869511724554050904902217944340773110325048447598591)) :=
  ⟨combine A10 (path 233 13803492693581127574869511724554050904902217944340773110325048447598591) 12 (by decide +kernel) t511.down j443.down⟩

def j445 : PLift (Closed A10 (path 232 6901746346790563787434755862277025452451108972170386555162524223799295)) :=
  ⟨combine A10 (path 232 6901746346790563787434755862277025452451108972170386555162524223799295) 12 (by decide +kernel) t510.down j444.down⟩

def j446 : PLift (Closed A10 (path 231 3450873173395281893717377931138512726225554486085193277581262111899647)) :=
  ⟨combine A10 (path 231 3450873173395281893717377931138512726225554486085193277581262111899647) 12 (by decide +kernel) t509.down j445.down⟩

def j447 : PLift (Closed A10 (path 230 1725436586697640946858688965569256363112777243042596638790631055949823)) :=
  ⟨combine A10 (path 230 1725436586697640946858688965569256363112777243042596638790631055949823) 12 (by decide +kernel) t508.down j446.down⟩

def j448 : PLift (Closed A10 (path 229 862718293348820473429344482784628181556388621521298319395315527974911)) :=
  ⟨combine A10 (path 229 862718293348820473429344482784628181556388621521298319395315527974911) 12 (by decide +kernel) t507.down j447.down⟩

def j449 : PLift (Closed A10 (path 228 431359146674410236714672241392314090778194310760649159697657763987455)) :=
  ⟨combine A10 (path 228 431359146674410236714672241392314090778194310760649159697657763987455) 12 (by decide +kernel) t506.down j448.down⟩

def j450 : PLift (Closed A10 (path 227 215679573337205118357336120696157045389097155380324579848828881993727)) :=
  ⟨combine A10 (path 227 215679573337205118357336120696157045389097155380324579848828881993727) 13 (by decide +kernel) t505.down j449.down⟩

def j451 : PLift (Closed A10 (path 226 107839786668602559178668060348078522694548577690162289924414440996863)) :=
  ⟨combine A10 (path 226 107839786668602559178668060348078522694548577690162289924414440996863) 13 (by decide +kernel) t504.down j450.down⟩

def j452 : PLift (Closed A10 (path 225 53919893334301279589334030174039261347274288845081144962207220498431)) :=
  ⟨combine A10 (path 225 53919893334301279589334030174039261347274288845081144962207220498431) 13 (by decide +kernel) t503.down j451.down⟩

def j453 : PLift (Closed A10 (path 224 26959946667150639794667015087019630673637144422540572481103610249215)) :=
  ⟨combine A10 (path 224 26959946667150639794667015087019630673637144422540572481103610249215) 13 (by decide +kernel) t502.down j452.down⟩

def j454 : PLift (Closed A10 (path 223 13479973333575319897333507543509815336818572211270286240551805124607)) :=
  ⟨combine A10 (path 223 13479973333575319897333507543509815336818572211270286240551805124607) 13 (by decide +kernel) t501.down j453.down⟩

def j455 : PLift (Closed A10 (path 222 6739986666787659948666753771754907668409286105635143120275902562303)) :=
  ⟨combine A10 (path 222 6739986666787659948666753771754907668409286105635143120275902562303) 14 (by decide +kernel) t500.down j454.down⟩

def j456 : PLift (Closed A10 (path 221 3369993333393829974333376885877453834204643052817571560137951281151)) :=
  ⟨combine A10 (path 221 3369993333393829974333376885877453834204643052817571560137951281151) 14 (by decide +kernel) t499.down j455.down⟩

def j457 : PLift (Closed A10 (path 220 1684996666696914987166688442938726917102321526408785780068975640575)) :=
  ⟨combine A10 (path 220 1684996666696914987166688442938726917102321526408785780068975640575) 14 (by decide +kernel) t498.down j456.down⟩

def j458 : PLift (Closed A10 (path 219 842498333348457493583344221469363458551160763204392890034487820287)) :=
  ⟨combine A10 (path 219 842498333348457493583344221469363458551160763204392890034487820287) 14 (by decide +kernel) t497.down j457.down⟩

def j459 : PLift (Closed A10 (path 218 421249166674228746791672110734681729275580381602196445017243910143)) :=
  ⟨combine A10 (path 218 421249166674228746791672110734681729275580381602196445017243910143) 14 (by decide +kernel) t496.down j458.down⟩

def j460 : PLift (Closed A10 (path 217 210624583337114373395836055367340864637790190801098222508621955071)) :=
  ⟨combine A10 (path 217 210624583337114373395836055367340864637790190801098222508621955071) 15 (by decide +kernel) t495.down j459.down⟩

def j461 : PLift (Closed A10 (path 216 105312291668557186697918027683670432318895095400549111254310977535)) :=
  ⟨combine A10 (path 216 105312291668557186697918027683670432318895095400549111254310977535) 15 (by decide +kernel) t494.down j460.down⟩

def j462 : PLift (Closed A10 (path 215 52656145834278593348959013841835216159447547700274555627155488767)) :=
  ⟨combine A10 (path 215 52656145834278593348959013841835216159447547700274555627155488767) 15 (by decide +kernel) t493.down j461.down⟩

def j463 : PLift (Closed A10 (path 214 26328072917139296674479506920917608079723773850137277813577744383)) :=
  ⟨combine A10 (path 214 26328072917139296674479506920917608079723773850137277813577744383) 15 (by decide +kernel) t492.down j462.down⟩

def j464 : PLift (Closed A10 (path 213 13164036458569648337239753460458804039861886925068638906788872191)) :=
  ⟨combine A10 (path 213 13164036458569648337239753460458804039861886925068638906788872191) 16 (by decide +kernel) t491.down j463.down⟩

def j465 : PLift (Closed A10 (path 212 6582018229284824168619876730229402019930943462534319453394436095)) :=
  ⟨combine A10 (path 212 6582018229284824168619876730229402019930943462534319453394436095) 16 (by decide +kernel) t490.down j464.down⟩

def j466 : PLift (Closed A10 (path 211 3291009114642412084309938365114701009965471731267159726697218047)) :=
  ⟨combine A10 (path 211 3291009114642412084309938365114701009965471731267159726697218047) 16 (by decide +kernel) t489.down j465.down⟩

def j467 : PLift (Closed A10 (path 210 1645504557321206042154969182557350504982735865633579863348609023)) :=
  ⟨combine A10 (path 210 1645504557321206042154969182557350504982735865633579863348609023) 16 (by decide +kernel) t488.down j466.down⟩

def j468 : PLift (Closed A10 (path 209 822752278660603021077484591278675252491367932816789931674304511)) :=
  ⟨combine A10 (path 209 822752278660603021077484591278675252491367932816789931674304511) 17 (by decide +kernel) t487.down j467.down⟩

def j469 : PLift (Closed A10 (path 208 411376139330301510538742295639337626245683966408394965837152255)) :=
  ⟨combine A10 (path 208 411376139330301510538742295639337626245683966408394965837152255) 17 (by decide +kernel) t486.down j468.down⟩

def j470 : PLift (Closed A10 (path 207 205688069665150755269371147819668813122841983204197482918576127)) :=
  ⟨combine A10 (path 207 205688069665150755269371147819668813122841983204197482918576127) 17 (by decide +kernel) t485.down j469.down⟩

def j471 : PLift (Closed A10 (path 206 102844034832575377634685573909834406561420991602098741459288063)) :=
  ⟨combine A10 (path 206 102844034832575377634685573909834406561420991602098741459288063) 18 (by decide +kernel) t484.down j470.down⟩

def j472 : PLift (Closed A10 (path 205 51422017416287688817342786954917203280710495801049370729644031)) :=
  ⟨combine A10 (path 205 51422017416287688817342786954917203280710495801049370729644031) 18 (by decide +kernel) t483.down j471.down⟩

def j473 : PLift (Closed A10 (path 204 25711008708143844408671393477458601640355247900524685364822015)) :=
  ⟨combine A10 (path 204 25711008708143844408671393477458601640355247900524685364822015) 18 (by decide +kernel) t482.down j472.down⟩

def j474 : PLift (Closed A10 (path 203 12855504354071922204335696738729300820177623950262342682411007)) :=
  ⟨combine A10 (path 203 12855504354071922204335696738729300820177623950262342682411007) 19 (by decide +kernel) t481.down j473.down⟩

def j475 : PLift (Closed A10 (path 202 6427752177035961102167848369364650410088811975131171341205503)) :=
  ⟨combine A10 (path 202 6427752177035961102167848369364650410088811975131171341205503) 19 (by decide +kernel) t480.down j474.down⟩

def j476 : PLift (Closed A10 (path 201 3213876088517980551083924184682325205044405987565585670602751)) :=
  ⟨combine A10 (path 201 3213876088517980551083924184682325205044405987565585670602751) 19 (by decide +kernel) t479.down j475.down⟩

def j477 : PLift (Closed A10 (path 200 1606938044258990275541962092341162602522202993782792835301375)) :=
  ⟨combine A10 (path 200 1606938044258990275541962092341162602522202993782792835301375) 20 (by decide +kernel) t478.down j476.down⟩

def j478 : PLift (Closed A10 (path 199 803469022129495137770981046170581301261101496891396417650687)) :=
  ⟨combine A10 (path 199 803469022129495137770981046170581301261101496891396417650687) 20 (by decide +kernel) t477.down j477.down⟩

def j479 : PLift (Closed A10 (path 198 401734511064747568885490523085290650630550748445698208825343)) :=
  ⟨combine A10 (path 198 401734511064747568885490523085290650630550748445698208825343) 20 (by decide +kernel) t476.down j478.down⟩

def j480 : PLift (Closed A10 (path 197 200867255532373784442745261542645325315275374222849104412671)) :=
  ⟨combine A10 (path 197 200867255532373784442745261542645325315275374222849104412671) 21 (by decide +kernel) t475.down j479.down⟩

def j481 : PLift (Closed A10 (path 196 100433627766186892221372630771322662657637687111424552206335)) :=
  ⟨combine A10 (path 196 100433627766186892221372630771322662657637687111424552206335) 21 (by decide +kernel) t474.down j480.down⟩

def j482 : PLift (Closed A10 (path 195 50216813883093446110686315385661331328818843555712276103167)) :=
  ⟨combine A10 (path 195 50216813883093446110686315385661331328818843555712276103167) 22 (by decide +kernel) t473.down j481.down⟩

def j483 : PLift (Closed A10 (path 194 25108406941546723055343157692830665664409421777856138051583)) :=
  ⟨combine A10 (path 194 25108406941546723055343157692830665664409421777856138051583) 22 (by decide +kernel) t472.down j482.down⟩

def j484 : PLift (Closed A10 (path 193 12554203470773361527671578846415332832204710888928069025791)) :=
  ⟨combine A10 (path 193 12554203470773361527671578846415332832204710888928069025791) 23 (by decide +kernel) t471.down j483.down⟩

def j485 : PLift (Closed A10 (path 192 6277101735386680763835789423207666416102355444464034512895)) :=
  ⟨combine A10 (path 192 6277101735386680763835789423207666416102355444464034512895) 23 (by decide +kernel) t470.down j484.down⟩

def j486 : PLift (Closed A10 (path 191 3138550867693340381917894711603833208051177722232017256447)) :=
  ⟨combine A10 (path 191 3138550867693340381917894711603833208051177722232017256447) 23 (by decide +kernel) t469.down j485.down⟩

def j487 : PLift (Closed A10 (path 190 1569275433846670190958947355801916604025588861116008628223)) :=
  ⟨combine A10 (path 190 1569275433846670190958947355801916604025588861116008628223) 24 (by decide +kernel) t468.down j486.down⟩

def j488 : PLift (Closed A10 (path 189 784637716923335095479473677900958302012794430558004314111)) :=
  ⟨combine A10 (path 189 784637716923335095479473677900958302012794430558004314111) 24 (by decide +kernel) t467.down j487.down⟩

def j489 : PLift (Closed A10 (path 188 392318858461667547739736838950479151006397215279002157055)) :=
  ⟨combine A10 (path 188 392318858461667547739736838950479151006397215279002157055) 25 (by decide +kernel) t466.down j488.down⟩

def j490 : PLift (Closed A10 (path 187 196159429230833773869868419475239575503198607639501078527)) :=
  ⟨combine A10 (path 187 196159429230833773869868419475239575503198607639501078527) 26 (by decide +kernel) t465.down j489.down⟩

def j491 : PLift (Closed A10 (path 186 98079714615416886934934209737619787751599303819750539263)) :=
  ⟨combine A10 (path 186 98079714615416886934934209737619787751599303819750539263) 26 (by decide +kernel) t464.down j490.down⟩

def j492 : PLift (Closed A10 (path 185 49039857307708443467467104868809893875799651909875269631)) :=
  ⟨combine A10 (path 185 49039857307708443467467104868809893875799651909875269631) 27 (by decide +kernel) t463.down j491.down⟩

def j493 : PLift (Closed A10 (path 184 24519928653854221733733552434404946937899825954937634815)) :=
  ⟨combine A10 (path 184 24519928653854221733733552434404946937899825954937634815) 27 (by decide +kernel) t462.down j492.down⟩

def j494 : PLift (Closed A10 (path 183 12259964326927110866866776217202473468949912977468817407)) :=
  ⟨combine A10 (path 183 12259964326927110866866776217202473468949912977468817407) 28 (by decide +kernel) t461.down j493.down⟩

def j495 : PLift (Closed A10 (path 182 6129982163463555433433388108601236734474956488734408703)) :=
  ⟨combine A10 (path 182 6129982163463555433433388108601236734474956488734408703) 28 (by decide +kernel) t460.down j494.down⟩

def j496 : PLift (Closed A10 (path 181 3064991081731777716716694054300618367237478244367204351)) :=
  ⟨combine A10 (path 181 3064991081731777716716694054300618367237478244367204351) 29 (by decide +kernel) t459.down j495.down⟩

def j497 : PLift (Closed A10 (path 180 1532495540865888858358347027150309183618739122183602175)) :=
  ⟨combine A10 (path 180 1532495540865888858358347027150309183618739122183602175) 30 (by decide +kernel) t458.down j496.down⟩

def j498 : PLift (Closed A10 (path 179 766247770432944429179173513575154591809369561091801087)) :=
  ⟨combine A10 (path 179 766247770432944429179173513575154591809369561091801087) 30 (by decide +kernel) t457.down j497.down⟩

def j499 : PLift (Closed A10 (path 178 383123885216472214589586756787577295904684780545900543)) :=
  ⟨combine A10 (path 178 383123885216472214589586756787577295904684780545900543) 31 (by decide +kernel) t456.down j498.down⟩

def j500 : PLift (Closed A10 (path 177 191561942608236107294793378393788647952342390272950271)) :=
  ⟨combine A10 (path 177 191561942608236107294793378393788647952342390272950271) 32 (by decide +kernel) t455.down j499.down⟩

def j501 : PLift (Closed A10 (path 176 95780971304118053647396689196894323976171195136475135)) :=
  ⟨combine A10 (path 176 95780971304118053647396689196894323976171195136475135) 33 (by decide +kernel) t454.down j500.down⟩

def j502 : PLift (Closed A10 (path 175 47890485652059026823698344598447161988085597568237567)) :=
  ⟨combine A10 (path 175 47890485652059026823698344598447161988085597568237567) 34 (by decide +kernel) t453.down j501.down⟩

def j503 : PLift (Closed A10 (path 174 23945242826029513411849172299223580994042798784118783)) :=
  ⟨combine A10 (path 174 23945242826029513411849172299223580994042798784118783) 34 (by decide +kernel) t452.down j502.down⟩

def j504 : PLift (Closed A10 (path 173 11972621413014756705924586149611790497021399392059391)) :=
  ⟨combine A10 (path 173 11972621413014756705924586149611790497021399392059391) 35 (by decide +kernel) t451.down j503.down⟩

def j505 : PLift (Closed A10 (path 172 5986310706507378352962293074805895248510699696029695)) :=
  ⟨combine A10 (path 172 5986310706507378352962293074805895248510699696029695) 36 (by decide +kernel) t450.down j504.down⟩

def j506 : PLift (Closed A10 (path 171 2993155353253689176481146537402947624255349848014847)) :=
  ⟨combine A10 (path 171 2993155353253689176481146537402947624255349848014847) 37 (by decide +kernel) t449.down j505.down⟩

def j507 : PLift (Closed A10 (path 170 1496577676626844588240573268701473812127674924007423)) :=
  ⟨combine A10 (path 170 1496577676626844588240573268701473812127674924007423) 38 (by decide +kernel) t448.down j506.down⟩

def j508 : PLift (Closed A10 (path 169 748288838313422294120286634350736906063837462003711)) :=
  ⟨combine A10 (path 169 748288838313422294120286634350736906063837462003711) 39 (by decide +kernel) t447.down j507.down⟩

def j509 : PLift (Closed A10 (path 168 374144419156711147060143317175368453031918731001855)) :=
  ⟨combine A10 (path 168 374144419156711147060143317175368453031918731001855) 40 (by decide +kernel) t446.down j508.down⟩

def j510 : PLift (Closed A10 (path 167 187072209578355573530071658587684226515959365500927)) :=
  ⟨combine A10 (path 167 187072209578355573530071658587684226515959365500927) 41 (by decide +kernel) t445.down j509.down⟩

def j511 : PLift (Closed A10 (path 166 93536104789177786765035829293842113257979682750463)) :=
  ⟨combine A10 (path 166 93536104789177786765035829293842113257979682750463) 42 (by decide +kernel) t444.down j510.down⟩

def j512 : PLift (Closed A10 (path 165 46768052394588893382517914646921056628989841375231)) :=
  ⟨combine A10 (path 165 46768052394588893382517914646921056628989841375231) 43 (by decide +kernel) t443.down j511.down⟩

def j513 : PLift (Closed A10 (path 164 23384026197294446691258957323460528314494920687615)) :=
  ⟨combine A10 (path 164 23384026197294446691258957323460528314494920687615) 45 (by decide +kernel) t442.down j512.down⟩

def j514 : PLift (Closed A10 (path 163 11692013098647223345629478661730264157247460343807)) :=
  ⟨combine A10 (path 163 11692013098647223345629478661730264157247460343807) 46 (by decide +kernel) t441.down j513.down⟩

def j515 : PLift (Closed A10 (path 162 5846006549323611672814739330865132078623730171903)) :=
  ⟨combine A10 (path 162 5846006549323611672814739330865132078623730171903) 47 (by decide +kernel) t440.down j514.down⟩

def j516 : PLift (Closed A10 (path 161 2923003274661805836407369665432566039311865085951)) :=
  ⟨combine A10 (path 161 2923003274661805836407369665432566039311865085951) 48 (by decide +kernel) t439.down j515.down⟩

def j517 : PLift (Closed A10 (path 160 1461501637330902918203684832716283019655932542975)) :=
  ⟨combine A10 (path 160 1461501637330902918203684832716283019655932542975) 50 (by decide +kernel) t438.down j516.down⟩

def j518 : PLift (Closed A10 (path 159 730750818665451459101842416358141509827966271487)) :=
  ⟨combine A10 (path 159 730750818665451459101842416358141509827966271487) 51 (by decide +kernel) t437.down j517.down⟩

def j519 : PLift (Closed A10 (path 158 365375409332725729550921208179070754913983135743)) :=
  ⟨combine A10 (path 158 365375409332725729550921208179070754913983135743) 53 (by decide +kernel) t436.down j518.down⟩

def j520 : PLift (Closed A10 (path 157 182687704666362864775460604089535377456991567871)) :=
  ⟨combine A10 (path 157 182687704666362864775460604089535377456991567871) 54 (by decide +kernel) t435.down j519.down⟩

def j521 : PLift (Closed A10 (path 156 91343852333181432387730302044767688728495783935)) :=
  ⟨combine A10 (path 156 91343852333181432387730302044767688728495783935) 56 (by decide +kernel) t434.down j520.down⟩

def j522 : PLift (Closed A10 (path 155 45671926166590716193865151022383844364247891967)) :=
  ⟨combine A10 (path 155 45671926166590716193865151022383844364247891967) 58 (by decide +kernel) t433.down j521.down⟩

def j523 : PLift (Closed A10 (path 154 22835963083295358096932575511191922182123945983)) :=
  ⟨combine A10 (path 154 22835963083295358096932575511191922182123945983) 60 (by decide +kernel) t432.down j522.down⟩

def j524 : PLift (Closed A10 (path 153 11417981541647679048466287755595961091061972991)) :=
  ⟨combine A10 (path 153 11417981541647679048466287755595961091061972991) 61 (by decide +kernel) t431.down j523.down⟩

def j525 : PLift (Closed A10 (path 152 5708990770823839524233143877797980545530986495)) :=
  ⟨combine A10 (path 152 5708990770823839524233143877797980545530986495) 63 (by decide +kernel) t430.down j524.down⟩

def j526 : PLift (Closed A10 (path 151 2854495385411919762116571938898990272765493247)) :=
  ⟨combine A10 (path 151 2854495385411919762116571938898990272765493247) 65 (by decide +kernel) t429.down j525.down⟩

def j527 : PLift (Closed A10 (path 150 1427247692705959881058285969449495136382746623)) :=
  ⟨combine A10 (path 150 1427247692705959881058285969449495136382746623) 68 (by decide +kernel) t428.down j526.down⟩

def j528 : PLift (Closed A10 (path 149 713623846352979940529142984724747568191373311)) :=
  ⟨combine A10 (path 149 713623846352979940529142984724747568191373311) 70 (by decide +kernel) t427.down j527.down⟩

def j529 : PLift (Closed A10 (path 148 356811923176489970264571492362373784095686655)) :=
  ⟨combine A10 (path 148 356811923176489970264571492362373784095686655) 72 (by decide +kernel) t426.down j528.down⟩

def j530 : PLift (Closed A10 (path 147 178405961588244985132285746181186892047843327)) :=
  ⟨combine A10 (path 147 178405961588244985132285746181186892047843327) 75 (by decide +kernel) t425.down j529.down⟩

def j531 : PLift (Closed A10 (path 146 89202980794122492566142873090593446023921663)) :=
  ⟨combine A10 (path 146 89202980794122492566142873090593446023921663) 77 (by decide +kernel) t424.down j530.down⟩

def j532 : PLift (Closed A10 (path 145 44601490397061246283071436545296723011960831)) :=
  ⟨combine A10 (path 145 44601490397061246283071436545296723011960831) 80 (by decide +kernel) t423.down j531.down⟩

def j533 : PLift (Closed A10 (path 144 22300745198530623141535718272648361505980415)) :=
  ⟨combine A10 (path 144 22300745198530623141535718272648361505980415) 83 (by decide +kernel) t422.down j532.down⟩

def j534 : PLift (Closed A10 (path 143 11150372599265311570767859136324180752990207)) :=
  ⟨combine A10 (path 143 11150372599265311570767859136324180752990207) 86 (by decide +kernel) t421.down j533.down⟩

def j535 : PLift (Closed A10 (path 142 5575186299632655785383929568162090376495103)) :=
  ⟨combine A10 (path 142 5575186299632655785383929568162090376495103) 89 (by decide +kernel) t420.down j534.down⟩

def j536 : PLift (Closed A10 (path 141 2787593149816327892691964784081045188247551)) :=
  ⟨combine A10 (path 141 2787593149816327892691964784081045188247551) 92 (by decide +kernel) t419.down j535.down⟩

def j537 : PLift (Closed A10 (path 140 1393796574908163946345982392040522594123775)) :=
  ⟨combine A10 (path 140 1393796574908163946345982392040522594123775) 96 (by decide +kernel) t418.down j536.down⟩

def j538 : PLift (Closed A10 (path 139 696898287454081973172991196020261297061887)) :=
  ⟨combine A10 (path 139 696898287454081973172991196020261297061887) 99 (by decide +kernel) t417.down j537.down⟩

def j539 : PLift (Closed A10 (path 138 348449143727040986586495598010130648530943)) :=
  ⟨combine A10 (path 138 348449143727040986586495598010130648530943) 103 (by decide +kernel) t416.down j538.down⟩

def j540 : PLift (Closed A10 (path 137 174224571863520493293247799005065324265471)) :=
  ⟨combine A10 (path 137 174224571863520493293247799005065324265471) 107 (by decide +kernel) t415.down j539.down⟩

def j541 : PLift (Closed A10 (path 136 87112285931760246646623899502532662132735)) :=
  ⟨combine A10 (path 136 87112285931760246646623899502532662132735) 112 (by decide +kernel) t414.down j540.down⟩

def j542 : PLift (Closed A10 (path 135 43556142965880123323311949751266331066367)) :=
  ⟨combine A10 (path 135 43556142965880123323311949751266331066367) 116 (by decide +kernel) t413.down j541.down⟩

def j543 : PLift (Closed A10 (path 134 21778071482940061661655974875633165533183)) :=
  ⟨combine A10 (path 134 21778071482940061661655974875633165533183) 121 (by decide +kernel) t412.down j542.down⟩

def j544 : PLift (Closed A10 (path 133 10889035741470030830827987437816582766591)) :=
  ⟨combine A10 (path 133 10889035741470030830827987437816582766591) 126 (by decide +kernel) t411.down j543.down⟩

def j545 : PLift (Closed A10 (path 132 5444517870735015415413993718908291383295)) :=
  ⟨combine A10 (path 132 5444517870735015415413993718908291383295) 131 (by decide +kernel) t410.down j544.down⟩

def j546 : PLift (Closed A10 (path 131 2722258935367507707706996859454145691647)) :=
  ⟨combine A10 (path 131 2722258935367507707706996859454145691647) 137 (by decide +kernel) t409.down j545.down⟩

def j547 : PLift (Closed A10 (path 130 1361129467683753853853498429727072845823)) :=
  ⟨combine A10 (path 130 1361129467683753853853498429727072845823) 143 (by decide +kernel) t408.down j546.down⟩

def j548 : PLift (Closed A10 (path 129 680564733841876926926749214863536422911)) :=
  ⟨combine A10 (path 129 680564733841876926926749214863536422911) 149 (by decide +kernel) t407.down j547.down⟩

def j549 : PLift (Closed A10 (path 128 340282366920938463463374607431768211455)) :=
  ⟨combine A10 (path 128 340282366920938463463374607431768211455) 156 (by decide +kernel) t406.down j548.down⟩

def j550 : PLift (Closed A10 (path 127 170141183460469231731687303715884105727)) :=
  ⟨combine A10 (path 127 170141183460469231731687303715884105727) 163 (by decide +kernel) t405.down j549.down⟩

def j551 : PLift (Closed A10 (path 126 85070591730234615865843651857942052863)) :=
  ⟨combine A10 (path 126 85070591730234615865843651857942052863) 171 (by decide +kernel) t404.down j550.down⟩

def j552 : PLift (Closed A10 (path 125 42535295865117307932921825928971026431)) :=
  ⟨combine A10 (path 125 42535295865117307932921825928971026431) 179 (by decide +kernel) t403.down j551.down⟩

def j553 : PLift (Closed A10 (path 124 21267647932558653966460912964485513215)) :=
  ⟨combine A10 (path 124 21267647932558653966460912964485513215) 187 (by decide +kernel) t402.down j552.down⟩

def j554 : PLift (Closed A10 (path 123 10633823966279326983230456482242756607)) :=
  ⟨combine A10 (path 123 10633823966279326983230456482242756607) 196 (by decide +kernel) t401.down j553.down⟩

def j555 : PLift (Closed A10 (path 122 5316911983139663491615228241121378303)) :=
  ⟨combine A10 (path 122 5316911983139663491615228241121378303) 206 (by decide +kernel) t400.down j554.down⟩

def j556 : PLift (Closed A10 (path 121 2658455991569831745807614120560689151)) :=
  ⟨combine A10 (path 121 2658455991569831745807614120560689151) 216 (by decide +kernel) t399.down j555.down⟩

def j557 : PLift (Closed A10 (path 120 1329227995784915872903807060280344575)) :=
  ⟨combine A10 (path 120 1329227995784915872903807060280344575) 228 (by decide +kernel) t398.down j556.down⟩

def j558 : PLift (Closed A10 (path 119 664613997892457936451903530140172287)) :=
  ⟨combine A10 (path 119 664613997892457936451903530140172287) 239 (by decide +kernel) t397.down j557.down⟩

def j559 : PLift (Closed A10 (path 118 332306998946228968225951765070086143)) :=
  ⟨combine A10 (path 118 332306998946228968225951765070086143) 252 (by decide +kernel) t396.down j558.down⟩

def j560 : PLift (Closed A10 (path 117 166153499473114484112975882535043071)) :=
  ⟨combine A10 (path 117 166153499473114484112975882535043071) 266 (by decide +kernel) t395.down j559.down⟩

def j561 : PLift (Closed A10 (path 116 83076749736557242056487941267521535)) :=
  ⟨combine A10 (path 116 83076749736557242056487941267521535) 280 (by decide +kernel) t394.down j560.down⟩

def j562 : PLift (Closed A10 (path 115 41538374868278621028243970633760767)) :=
  ⟨combine A10 (path 115 41538374868278621028243970633760767) 296 (by decide +kernel) t393.down j561.down⟩

def j563 : PLift (Closed A10 (path 114 20769187434139310514121985316880383)) :=
  ⟨combine A10 (path 114 20769187434139310514121985316880383) 313 (by decide +kernel) t392.down j562.down⟩

def j564 : PLift (Closed A10 (path 113 10384593717069655257060992658440191)) :=
  ⟨combine A10 (path 113 10384593717069655257060992658440191) 331 (by decide +kernel) t391.down j563.down⟩

def j565 : PLift (Closed A10 (path 112 5192296858534827628530496329220095)) :=
  ⟨combine A10 (path 112 5192296858534827628530496329220095) 350 (by decide +kernel) t390.down j564.down⟩

def j566 : PLift (Closed A10 (path 111 2596148429267413814265248164610047)) :=
  ⟨combine A10 (path 111 2596148429267413814265248164610047) 371 (by decide +kernel) t389.down j565.down⟩

def j567 : PLift (Closed A10 (path 110 1298074214633706907132624082305023)) :=
  ⟨combine A10 (path 110 1298074214633706907132624082305023) 393 (by decide +kernel) t388.down j566.down⟩

def j568 : PLift (Closed A10 (path 109 649037107316853453566312041152511)) :=
  ⟨combine A10 (path 109 649037107316853453566312041152511) 418 (by decide +kernel) t387.down j567.down⟩

def j569 : PLift (Closed A10 (path 108 324518553658426726783156020576255)) :=
  ⟨combine A10 (path 108 324518553658426726783156020576255) 444 (by decide +kernel) t386.down j568.down⟩

def j570 : PLift (Closed A10 (path 107 162259276829213363391578010288127)) :=
  ⟨combine A10 (path 107 162259276829213363391578010288127) 473 (by decide +kernel) t385.down j569.down⟩

def j571 : PLift (Closed A10 (path 106 81129638414606681695789005144063)) :=
  ⟨combine A10 (path 106 81129638414606681695789005144063) 504 (by decide +kernel) t384.down j570.down⟩

def j572 : PLift (Closed A10 (path 105 40564819207303340847894502572031)) :=
  ⟨combine A10 (path 105 40564819207303340847894502572031) 538 (by decide +kernel) t383.down j571.down⟩

def j573 : PLift (Closed A10 (path 104 20282409603651670423947251286015)) :=
  ⟨combine A10 (path 104 20282409603651670423947251286015) 574 (by decide +kernel) t382.down j572.down⟩

def j574 : PLift (Closed A10 (path 103 10141204801825835211973625643007)) :=
  ⟨combine A10 (path 103 10141204801825835211973625643007) 614 (by decide +kernel) t381.down j573.down⟩

def j575 : PLift (Closed A10 (path 102 5070602400912917605986812821503)) :=
  ⟨combine A10 (path 102 5070602400912917605986812821503) 658 (by decide +kernel) t380.down j574.down⟩

def j576 : PLift (Closed A10 (path 101 2535301200456458802993406410751)) :=
  ⟨combine A10 (path 101 2535301200456458802993406410751) 705 (by decide +kernel) t379.down j575.down⟩

def j577 : PLift (Closed A10 (path 100 1267650600228229401496703205375)) :=
  ⟨combine A10 (path 100 1267650600228229401496703205375) 757 (by decide +kernel) t378.down j576.down⟩

def j578 : PLift (Closed A10 (path 99 633825300114114700748351602687)) :=
  ⟨combine A10 (path 99 633825300114114700748351602687) 814 (by decide +kernel) t377.down j577.down⟩

def j579 : PLift (Closed A10 (path 98 316912650057057350374175801343)) :=
  ⟨combine A10 (path 98 316912650057057350374175801343) 877 (by decide +kernel) t376.down j578.down⟩

def j580 : PLift (Closed A10 (path 97 158456325028528675187087900671)) :=
  ⟨combine A10 (path 97 158456325028528675187087900671) 945 (by decide +kernel) t375.down j579.down⟩

def j581 : PLift (Closed A10 (path 96 79228162514264337593543950335)) :=
  ⟨combine A10 (path 96 79228162514264337593543950335) 1021 (by decide +kernel) t374.down j580.down⟩

def j582 : PLift (Closed A10 (path 95 39614081257132168796771975167)) :=
  ⟨combine A10 (path 95 39614081257132168796771975167) 1105 (by decide +kernel) t373.down j581.down⟩

def j583 : PLift (Closed A10 (path 94 19807040628566084398385987583)) :=
  ⟨combine A10 (path 94 19807040628566084398385987583) 1197 (by decide +kernel) t372.down j582.down⟩

def j584 : PLift (Closed A10 (path 93 9903520314283042199192993791)) :=
  ⟨combine A10 (path 93 9903520314283042199192993791) 1299 (by decide +kernel) t371.down j583.down⟩

def j585 : PLift (Closed A10 (path 92 4951760157141521099596496895)) :=
  ⟨combine A10 (path 92 4951760157141521099596496895) 1413 (by decide +kernel) t370.down j584.down⟩

def j586 : PLift (Closed A10 (path 91 2475880078570760549798248447)) :=
  ⟨combine A10 (path 91 2475880078570760549798248447) 1539 (by decide +kernel) t369.down j585.down⟩

def j587 : PLift (Closed A10 (path 90 1237940039285380274899124223)) :=
  ⟨combine A10 (path 90 1237940039285380274899124223) 1679 (by decide +kernel) t368.down j586.down⟩

def j588 : PLift (Closed A10 (path 89 618970019642690137449562111)) :=
  ⟨combine A10 (path 89 618970019642690137449562111) 1836 (by decide +kernel) t367.down j587.down⟩

def j589 : PLift (Closed A10 (path 88 309485009821345068724781055)) :=
  ⟨combine A10 (path 88 309485009821345068724781055) 2011 (by decide +kernel) t366.down j588.down⟩

def j590 : PLift (Closed A10 (path 87 154742504910672534362390527)) :=
  ⟨combine A10 (path 87 154742504910672534362390527) 2208 (by decide +kernel) t365.down j589.down⟩

def j591 : PLift (Closed A10 (path 86 77371252455336267181195263)) :=
  ⟨combine A10 (path 86 77371252455336267181195263) 2429 (by decide +kernel) t364.down j590.down⟩

def j592 : PLift (Closed A10 (path 85 38685626227668133590597631)) :=
  ⟨combine A10 (path 85 38685626227668133590597631) 2678 (by decide +kernel) t363.down j591.down⟩

def j593 : PLift (Closed A10 (path 84 19342813113834066795298815)) :=
  ⟨combine A10 (path 84 19342813113834066795298815) 2959 (by decide +kernel) t362.down j592.down⟩

def j594 : PLift (Closed A10 (path 83 9671406556917033397649407)) :=
  ⟨combine A10 (path 83 9671406556917033397649407) 3277 (by decide +kernel) t361.down j593.down⟩

def j595 : PLift (Closed A10 (path 82 4835703278458516698824703)) :=
  ⟨combine A10 (path 82 4835703278458516698824703) 3639 (by decide +kernel) t360.down j594.down⟩

def j596 : PLift (Closed A10 (path 81 2417851639229258349412351)) :=
  ⟨combine A10 (path 81 2417851639229258349412351) 4050 (by decide +kernel) t359.down j595.down⟩

def j597 : PLift (Closed A10 (path 80 1208925819614629174706175)) :=
  ⟨combine A10 (path 80 1208925819614629174706175) 4520 (by decide +kernel) t358.down j596.down⟩

def j598 : PLift (Closed A10 (path 79 604462909807314587353087)) :=
  ⟨combine A10 (path 79 604462909807314587353087) 5058 (by decide +kernel) t357.down j597.down⟩

def j599 : PLift (Closed A10 (path 78 302231454903657293676543)) :=
  ⟨combine A10 (path 78 302231454903657293676543) 5676 (by decide +kernel) t356.down j598.down⟩

def j600 : PLift (Closed A10 (path 77 151115727451828646838271)) :=
  ⟨combine A10 (path 77 151115727451828646838271) 6389 (by decide +kernel) t355.down j599.down⟩

def j601 : PLift (Closed A10 (path 76 75557863725914323419135)) :=
  ⟨combine A10 (path 76 75557863725914323419135) 7212 (by decide +kernel) t354.down j600.down⟩

def j602 : PLift (Closed A10 (path 75 37778931862957161709567)) :=
  ⟨combine A10 (path 75 37778931862957161709567) 8167 (by decide +kernel) t353.down j601.down⟩

def j603 : PLift (Closed A10 (path 74 18889465931478580854783)) :=
  ⟨combine A10 (path 74 18889465931478580854783) 9279 (by decide +kernel) t352.down j602.down⟩

def j604 : PLift (Closed A10 (path 73 9444732965739290427391)) :=
  ⟨combine A10 (path 73 9444732965739290427391) 10579 (by decide +kernel) t351.down j603.down⟩

def j605 : PLift (Closed A10 (path 72 4722366482869645213695)) :=
  ⟨combine A10 (path 72 4722366482869645213695) 12103 (by decide +kernel) t350.down j604.down⟩

def j606 : PLift (Closed A10 (path 71 2361183241434822606847)) :=
  ⟨combine A10 (path 71 2361183241434822606847) 13898 (by decide +kernel) t349.down j605.down⟩

def j607 : PLift (Closed A10 (path 70 1180591620717411303423)) :=
  ⟨combine A10 (path 70 1180591620717411303423) 16020 (by decide +kernel) t348.down j606.down⟩

def j608 : PLift (Closed A10 (path 69 590295810358705651711)) :=
  ⟨combine A10 (path 69 590295810358705651711) 18541 (by decide +kernel) t347.down j607.down⟩

def j609 : PLift (Closed A10 (path 68 295147905179352825855)) :=
  ⟨combine A10 (path 68 295147905179352825855) 21548 (by decide +kernel) t346.down j608.down⟩

def j610 : PLift (Closed A10 (path 67 147573952589676412927)) :=
  ⟨combine A10 (path 67 147573952589676412927) 25152 (by decide +kernel) t345.down j609.down⟩

def j611 : PLift (Closed A10 (path 66 73786976294838206463)) :=
  ⟨combine A10 (path 66 73786976294838206463) 29493 (by decide +kernel) t344.down j610.down⟩

def j612 : PLift (Closed A10 (path 65 36893488147419103231)) :=
  ⟨combine A10 (path 65 36893488147419103231) 34748 (by decide +kernel) t343.down j611.down⟩

def j613 : PLift (Closed A10 (path 64 18446744073709551615)) :=
  ⟨combine A10 (path 64 18446744073709551615) 41143 (by decide +kernel) t342.down j612.down⟩

def j614 : PLift (Closed A10 (path 63 9223372036854775807)) :=
  ⟨combine A10 (path 63 9223372036854775807) 48968 (by decide +kernel) t341.down j613.down⟩

def j615 : PLift (Closed A10 (path 62 4611686018427387903)) :=
  ⟨combine A10 (path 62 4611686018427387903) 58600 (by decide +kernel) t340.down j614.down⟩

def j616 : PLift (Closed A10 (path 61 2305843009213693951)) :=
  ⟨combine A10 (path 61 2305843009213693951) 70527 (by decide +kernel) t339.down j615.down⟩

def j617 : PLift (Closed A10 (path 60 1152921504606846975)) :=
  ⟨combine A10 (path 60 1152921504606846975) 85391 (by decide +kernel) t338.down j616.down⟩

def j618 : PLift (Closed A10 (path 59 576460752303423487)) :=
  ⟨combine A10 (path 59 576460752303423487) 104038 (by decide +kernel) t337.down j617.down⟩

def j619 : PLift (Closed A10 (path 58 288230376151711743)) :=
  ⟨combine A10 (path 58 288230376151711743) 127593 (by decide +kernel) t336.down j618.down⟩

def j620 : PLift (Closed A10 (path 57 144115188075855871)) :=
  ⟨combine A10 (path 57 144115188075855871) 157569 (by decide +kernel) t335.down j619.down⟩

def j621 : PLift (Closed A10 (path 56 72057594037927935)) :=
  ⟨combine A10 (path 56 72057594037927935) 196007 (by decide +kernel) t334.down j620.down⟩

def j622 : PLift (Closed A10 (path 55 36028797018963967)) :=
  ⟨combine A10 (path 55 36028797018963967) 245697 (by decide +kernel) t333.down j621.down⟩

def j623 : PLift (Closed A10 (path 54 18014398509481983)) :=
  ⟨combine A10 (path 54 18014398509481983) 310480 (by decide +kernel) t332.down j622.down⟩

def j624 : PLift (Closed A10 (path 53 9007199254740991)) :=
  ⟨combine A10 (path 53 9007199254740991) 395696 (by decide +kernel) t331.down j623.down⟩

def j625 : PLift (Closed A10 (path 52 4503599627370495)) :=
  ⟨combine A10 (path 52 4503599627370495) 508852 (by decide +kernel) t330.down j624.down⟩

def j626 : PLift (Closed A10 (path 51 2251799813685247)) :=
  ⟨combine A10 (path 51 2251799813685247) 660607 (by decide +kernel) t329.down j625.down⟩

def j627 : PLift (Closed A10 (path 50 1125899906842623)) :=
  ⟨combine A10 (path 50 1125899906842623) 866272 (by decide +kernel) t328.down j626.down⟩

def j628 : PLift (Closed A10 (path 49 562949953421311)) :=
  ⟨combine A10 (path 49 562949953421311) 1148105 (by decide +kernel) t327.down j627.down⟩

def j629 : PLift (Closed A10 (path 48 281474976710655)) :=
  ⟨combine A10 (path 48 281474976710655) 1538870 (by decide +kernel) t326.down j628.down⟩

def j630 : PLift (Closed A10 (path 47 140737488355327)) :=
  ⟨combine A10 (path 47 140737488355327) 2087444 (by decide +kernel) t325.down j629.down⟩

def j631 : PLift (Closed A10 (path 46 70368744177663)) :=
  ⟨combine A10 (path 46 70368744177663) 2867774 (by decide +kernel) t324.down j630.down⟩

def j632 : PLift (Closed A10 (path 45 35184372088831)) :=
  ⟨combine A10 (path 45 35184372088831) 3993415 (by decide +kernel) t323.down j631.down⟩

def j633 : PLift (Closed A10 (path 44 17592186044415)) :=
  ⟨combine A10 (path 44 17592186044415) 5641519 (by decide +kernel) t322.down j632.down⟩

def j634 : PLift (Closed A10 (path 43 8796093022207)) :=
  ⟨combine A10 (path 43 8796093022207) 8093133 (by decide +kernel) t321.down j633.down⟩

def j635 : PLift (Closed A10 (path 42 4398046511103)) :=
  ⟨combine A10 (path 42 4398046511103) 11802144 (by decide +kernel) t320.down j634.down⟩

def j636 : PLift (Closed A10 (path 41 2199023255551)) :=
  ⟨combine A10 (path 41 2199023255551) 17515633 (by decide +kernel) t319.down j635.down⟩

def j637 : PLift (Closed A10 (path 40 1099511627775)) :=
  ⟨combine A10 (path 40 1099511627775) 26488401 (by decide +kernel) t318.down j636.down⟩

def j638 : PLift (Closed A10 (path 39 549755813887)) :=
  ⟨combine A10 (path 39 549755813887) 40874088 (by decide +kernel) t317.down j637.down⟩

def j639 : PLift (Closed A10 (path 38 274877906943)) :=
  ⟨combine A10 (path 38 274877906943) 64455508 (by decide +kernel) t316.down j638.down⟩

def j640 : PLift (Closed A10 (path 37 137438953471)) :=
  ⟨combine A10 (path 37 137438953471) 104043796 (by decide +kernel) t315.down j639.down⟩

def j641 : PLift (Closed A10 (path 36 68719476735)) :=
  ⟨combine A10 (path 36 68719476735) 172233413 (by decide +kernel) t314.down j640.down⟩

def j642 : PLift (Closed A10 (path 35 34359738367)) :=
  ⟨combine A10 (path 35 34359738367) 292988869 (by decide +kernel) t313.down j641.down⟩

def j643 : PLift (Closed A10 (path 34 17179869183)) :=
  ⟨combine A10 (path 34 17179869183) 513337953 (by decide +kernel) t312.down j642.down⟩

def j644 : PLift (Closed A10 (path 33 8589934591)) :=
  ⟨combine A10 (path 33 8589934591) 928694555 (by decide +kernel) t311.down j643.down⟩

def j645 : PLift (Closed A10 (path 32 4294967295)) :=
  ⟨combine A10 (path 32 4294967295) 1739753387 (by decide +kernel) t310.down j644.down⟩

def j646 : PLift (Closed A10 (path 31 2147483647)) :=
  ⟨combine A10 (path 31 2147483647) 3385513814 (by decide +kernel) t309.down j645.down⟩

def j647 : PLift (Closed A10 (path 30 1073741823)) :=
  ⟨combine A10 (path 30 1073741823) 6868035733 (by decide +kernel) t308.down j646.down⟩

def j648 : PLift (Closed A10 (path 29 536870911)) :=
  ⟨combine A10 (path 29 536870911) 14583453123 (by decide +kernel) t307.down j647.down⟩

def j649 : PLift (Closed A10 (path 28 268435455)) :=
  ⟨combine A10 (path 28 268435455) 32560423793 (by decide +kernel) t306.down j648.down⟩

def j650 : PLift (Closed A10 (path 27 134217727)) :=
  ⟨combine A10 (path 27 134217727) 76838158307 (by decide +kernel) t305.down j649.down⟩

def j651 : PLift (Closed A10 (path 26 67108863)) :=
  ⟨combine A10 (path 26 67108863) 192796268244 (by decide +kernel) t304.down j650.down⟩

def j652 : PLift (Closed A10 (path 25 33554431)) :=
  ⟨combine A10 (path 25 33554431) 517862541349 (by decide +kernel) t303.down j651.down⟩

def j653 : PLift (Closed A10 (path 24 16777215)) :=
  ⟨combine A10 (path 24 16777215) 1500856901026 (by decide +kernel) t302.down j652.down⟩

def j654 : PLift (Closed A10 (path 23 8388607)) :=
  ⟨combine A10 (path 23 8388607) 4736243887165 (by decide +kernel) t301.down j653.down⟩

def j655 : PLift (Closed A10 (path 22 4194303)) :=
  ⟨combine A10 (path 22 4194303) 16448263698831 (by decide +kernel) t300.down j654.down⟩

def j656 : PLift (Closed A10 (path 21 2097151)) :=
  ⟨combine A10 (path 21 2097151) 63653492364946 (by decide +kernel) t299.down j655.down⟩

def j657 : PLift (Closed A10 (path 20 1048575)) :=
  ⟨combine A10 (path 20 1048575) 278581250311394 (by decide +kernel) t298.down j656.down⟩

def j658 : PLift (Closed A10 (path 19 524287)) :=
  ⟨combine A10 (path 19 524287) 1403270826604269 (by decide +kernel) t297.down j657.down⟩

def j659 : PLift (Closed A10 (path 18 262143)) :=
  ⟨combine A10 (path 18 262143) 8309025104300482 (by decide +kernel) t296.down j658.down⟩

def j660 : PLift (Closed A10 (path 17 131071)) :=
  ⟨combine A10 (path 17 131071) 59328697160801685 (by decide +kernel) t295.down j659.down⟩

def j661 : PLift (Closed A10 (path 16 65535)) :=
  ⟨combine A10 (path 16 65535) 527031708714899354 (by decide +kernel) t294.down j660.down⟩

def j662 : PLift (Closed A10 (path 15 32767)) :=
  ⟨combine A10 (path 15 32767) 6053483695536557848 (by decide +kernel) t293.down j661.down⟩

def j663 : PLift (Closed A10 (path 14 16383)) :=
  ⟨combine A10 (path 14 16383) 94339829674020804547 (by decide +kernel) t292.down j662.down⟩

def j664 : PLift (Closed A10 (path 13 8191)) :=
  ⟨combine A10 (path 13 8191) 2120362395216054110797 (by decide +kernel) t291.down j663.down⟩

def j665 : PLift (Closed A10 (path 12 4095)) :=
  ⟨combine A10 (path 12 4095) 74340802098355740382678 (by decide +kernel) t290.down j664.down⟩

def j666 : PLift (Closed A10 (path 11 2047)) :=
  ⟨combine A10 (path 11 2047) 4505142874715799414016053 (by decide +kernel) t289.down j665.down⟩

def j667 : PLift (Closed A10 (path 10 1023)) :=
  ⟨combine A10 (path 10 1023) 541090757412612771341240633 (by decide +kernel) t288.down j666.down⟩

def j668 : PLift (Closed A10 (path 9 511)) :=
  ⟨combine A10 (path 9 511) 155215026050119888886512687000 (by decide +kernel) t287.down j667.down⟩

def j669 : PLift (Closed A10 (path 8 255)) :=
  ⟨combine A10 (path 8 255) 138079796367791296889480122189050 (by decide +kernel) t286.down j668.down⟩

def j670 : PLift (Closed A10 (path 7 127)) :=
  ⟨combine A10 (path 7 127) 555524843981893040697819512800098695 (by decide +kernel) j277.down j669.down⟩

def j671 : PLift (Closed A10 (path 6 63)) :=
  ⟨combine A10 (path 6 63) 17800006925846512682262571757757443643814 (by decide +kernel) j276.down j670.down⟩

def j672 : PLift (Closed A10 (path 5 31)) :=
  ⟨combine A10 (path 5 31) 11053109713253786504756192837255615259983740040 (by decide +kernel) j275.down j671.down⟩

def j673 : PLift (Closed A10 (path 4 15)) :=
  ⟨combine A10 (path 4 15) 585558415514709925512097796623638663728179694262457318 (by decide +kernel) j273.down j672.down⟩

def j674 : PLift (Closed A10 (path 3 7)) :=
  ⟨combine A10 (path 3 7) 38132060329941421250840275406967873524904998081387076996886495724 (by decide +kernel) j269.down j673.down⟩

def j675 : PLift (Closed A10 (path 2 3)) :=
  ⟨combine A10 (path 2 3) 633680493120367637676929575268030424860460540938397438857824929477181274264797007 (by decide +kernel) j263.down j674.down⟩

def j676 : PLift (Closed A10 (path 1 1)) :=
  ⟨combine A10 (path 1 1) 685757315960195363200380811305059354357325116382133943486098570963418480953364006983708858495503456530227068 (by decide +kernel) j249.down j675.down⟩

def j677 : PLift (Closed A10 (path 0 0)) :=
  ⟨combine A10 (path 0 0) 803101934722544593966425168328353699536477522438912383414566652432391197230579382494610459646748953363523766966763976525867636119301225121076709233697643253770572 (by decide +kernel) j221.down j676.down⟩

theorem all_words (w : List Bool) (j : ℤ) (hj : 2 ≤ j) : (T w j).2.2 ≠ A10 := by
  simpa [path] using j677.down w j hj

end A144743Vieta

/-!
The two descent lemmas below are from the merged reduction for OEIS A144743
by @JaviSoto, upstream PR #23788 at dae4975aa152c766339ef8d88cea158e3c5a6269.
They convert an original square solution into a word in the Vieta tree.
-/

namespace A144743Vieta

/-- A solution `k` gives a sorted triple with largest entry `A`. -/
private theorem triple_of_sol (A k s : ℤ) (hA : 3 ≤ A) (hk1 : 1 < k) (hk2 : k < A - 1)
    (hs : s ^ 2 = (A ^ 2 - 1) * (k ^ 2 - 1) + 1) :
    ∃ x y : ℤ, 2 ≤ x ∧ x ≤ y ∧ y ≤ A ∧ x ^ 2 + y ^ 2 + A ^ 2 = 2 * x * y * A + 2 := by
  obtain ⟨s0, hs0, hs0'⟩ : ∃ s0 : ℤ, 0 ≤ s0 ∧ s0 ^ 2 = (A ^ 2 - 1) * (k ^ 2 - 1) + 1 :=
    ⟨|s|, abs_nonneg s, by rw [sq_abs]; exact hs⟩
  have hkA : k ≤ A := by linarith
  have hAk : 0 ≤ A * k := mul_nonneg (by linarith) (by linarith)
  have hlt : s0 < A * k := by
    by_contra h
    rw [not_lt] at h
    nlinarith [mul_self_le_mul_self hAk h, mul_self_nonneg A, mul_self_nonneg k]
  obtain ⟨c, hc⟩ : ∃ c : ℤ, s0 = A * k - c := ⟨A * k - s0, by ring⟩
  have rel : c ^ 2 - 2 * A * k * c + A ^ 2 + k ^ 2 - 2 = 0 := by
    rw [hc] at hs0'
    linear_combination hs0'
  have hc1 : 1 ≤ c := by linarith
  have hcne : c ≠ 1 := by
    intro h1
    rw [h1] at rel
    have h2 : 2 ≤ A - k := by linarith
    nlinarith [mul_nonneg (sub_nonneg.mpr h2) (by linarith : (0 : ℤ) ≤ A - k + 2)]
  have hc2 : 2 ≤ c := by omega
  have hcA : c < A := by
    by_contra h
    rw [not_lt] at h
    have h3 : s0 ≤ A * (k - 1) := by rw [hc]; nlinarith
    have h4 := mul_self_le_mul_self hs0 h3
    nlinarith [mul_nonneg (by linarith : (0 : ℤ) ≤ k - 2) (mul_self_nonneg A),
      mul_self_le_mul_self (by linarith : (0 : ℤ) ≤ k) hkA]
  rcases le_total k c with h | h
  · exact ⟨k, c, by linarith, h, le_of_lt hcA, by linear_combination rel⟩
  · exact ⟨c, k, hc2, h, hkA, by linear_combination rel⟩

/-- Vieta descent: every sorted triple with entries at least `2` comes from a root by a word of
upward moves. -/
private theorem complete : ∀ (m : ℕ) (x y z : ℤ), z.toNat = m → 2 ≤ x → x ≤ y → y ≤ z →
    x ^ 2 + y ^ 2 + z ^ 2 = 2 * x * y * z + 2 →
    ∃ (w : List Bool) (j : ℤ), 2 ≤ j ∧
      w.foldr (fun b t => if b then (t.1, t.2.2, 2 * t.1 * t.2.2 - t.2.1)
        else (t.2.1, t.2.2, 2 * t.2.1 * t.2.2 - t.1))
        ((j, j + 1, 2 * j * j + 2 * j - 1) : ℤ × ℤ × ℤ) = (x, y, z) := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro x y z hm hx hxy hyz h
    have hprod : z * (2 * x * y - z) = x ^ 2 + y ^ 2 - 2 := by linear_combination (-1 : ℤ) * h
    have hpos : 1 ≤ 2 * x * y - z := by
      by_contra hneg
      rw [not_le] at hneg
      have h0 : 2 * x * y - z ≤ 0 := by linarith
      nlinarith [mul_nonneg (by linarith : (0 : ℤ) ≤ z) (by linarith : (0 : ℤ) ≤ -(2 * x * y - z)),
        mul_self_nonneg x, mul_self_nonneg y, mul_nonneg (by linarith : (0 : ℤ) ≤ x - 2)
          (by linarith : (0 : ℤ) ≤ x + 2)]
    have hxx : x * x ≤ y * y := mul_self_le_mul_self (by linarith) hxy
    have hlt : 2 * x * y - z < y := by
      by_contra hge
      rw [not_lt] at hge
      have h1 := mul_nonneg (sub_nonneg.mpr hyz) (sub_nonneg.mpr hge)
      nlinarith [mul_nonneg (by linarith : (0 : ℤ) ≤ x - 2) (mul_self_nonneg y)]
    have hyz' : y < z := by
      rcases lt_or_eq_of_le hyz with h1 | h1
      · exact h1
      · exfalso
        rw [← h1] at hlt
        nlinarith [mul_nonneg (by linarith : (0 : ℤ) ≤ x - 2) (by linarith : (0 : ℤ) ≤ y)]
    have hmeas : y.toNat < m := by
      rw [← hm]
      exact (Int.toNat_lt_toNat (by linarith)).mpr hyz'
    have heq' : x ^ 2 + y ^ 2 + (2 * x * y - z) ^ 2 = 2 * x * y * (2 * x * y - z) + 2 := by
      linear_combination h
    rcases eq_or_lt_of_le hpos with h1 | h1
    · rw [← h1] at heq'
      have hd : (y - x - 1) * (y - x + 1) = 0 := by linear_combination heq'
      have hyx : y = x + 1 := by
        rcases mul_eq_zero.mp hd with h2 | h2
        · linarith
        · linarith
      refine ⟨[], x, hx, ?_⟩
      simp only [List.foldr_nil]
      refine Prod.ext rfl (Prod.ext (by simpa using hyx.symm) ?_)
      simp only
      rw [hyx] at h1
      linarith
    · rcases le_or_gt (2 * x * y - z) x with h2 | h2
      · obtain ⟨w, j, hj, hT⟩ := ih y.toNat hmeas (2 * x * y - z) x y rfl (by linarith) h2 hxy
          (by linear_combination heq')
        refine ⟨false :: w, j, hj, ?_⟩
        simp only [List.foldr_cons, hT, Bool.false_eq_true, if_false]
        refine Prod.ext rfl (Prod.ext rfl ?_)
        simp only
        ring
      · obtain ⟨w, j, hj, hT⟩ := ih y.toNat hmeas x (2 * x * y - z) y rfl hx (by linarith)
          (by linarith) (by linear_combination heq')
        refine ⟨true :: w, j, hj, ?_⟩
        simp only [List.foldr_cons, hT, if_true]
        refine Prod.ext rfl (Prod.ext rfl ?_)
        simp only
        ring

/-- If no Vieta word has largest coordinate A, then A is excluded from A130282. -/
theorem full_of_tree (A : ℤ) (hA : 3 ≤ A)
    (tree : ∀ (w : List Bool) (j : ℤ), 2 ≤ j →
      (w.foldr (fun b t => if b then (t.1, t.2.2, 2*t.1*t.2.2-t.2.1)
        else (t.2.1, t.2.2, 2*t.2.1*t.2.2-t.1))
        ((j, j+1, 2*j*j+2*j-1) : ℤ × ℤ × ℤ)).2.2 ≠ A) :
    ¬ ∃ k : ℤ, 1<k ∧ k<A-1 ∧ ∃ s : ℤ, s^2=(A^2-1)*(k^2-1)+1 := by
  rintro ⟨k, hk1, hk2, s, hs⟩
  obtain ⟨x, y, hx, hxy, hyA, eqn⟩ := triple_of_sol A k s hA hk1 hk2 hs
  obtain ⟨w, j, hj, heq⟩ := complete _ x y A rfl hx hxy hyA eqn
  exact tree w j hj (congrArg (fun t : ℤ × ℤ × ℤ => t.2.2) heq)

end A144743Vieta

namespace A144743Vieta
open OMA.S_oeis_a144743

/-- The tenth term of A144743 is outside A130282 for the entire defining range. -/
theorem original_tenth : ¬ ∃ k : ℤ, 1 < k ∧ k < a 10 - 1 ∧
    ∃ s : ℤ, s^2 = (a 10^2-1)*(k^2-1)+1 := by
  have e : a 10 = A10 := by decide +kernel
  rw [e]
  apply full_of_tree A10 (by decide +kernel)
  intro w j hj
  rw [← T_eq_foldr]
  exact all_words w j hj

/-- The same full-index result in the short-partner formulation of reduction R1. -/
theorem short_tenth (c : ℤ) (hc : 2 ≤ c) (hb : 2*c^2 ≤ a 10) :
    ¬ ∃ s : ℤ, s^2 = (a 10^2-1)*(c^2-1)+1 := by
  rintro ⟨s, hs⟩
  have hk : c < a 10-1 := by
    nlinarith [mul_nonneg (by omega : 0 ≤ c-2) (by omega : 0 ≤ c)]
  exact original_tenth ⟨c, by omega, hk, s, hs⟩

end A144743Vieta

theorem OMA.solution : OMA.R_oeis_a144743_R1_H2_R1.H1 := A144743Vieta.short_tenth
