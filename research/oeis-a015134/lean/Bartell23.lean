import BartellRec
import GoodPeriods
import FivePower

namespace A015134
open OMA.S_oeis_a015134

private def threeTwoValue (k : ℕ) : ℚ :=
  match k with
  | 0 => 2
  | 1 => 4
  | 2 => 10
  | _+3 => 3*(3*(2:ℚ)^k-14)

theorem threeTwo : ∀ k : ℕ, 3 ≤ k → (a (3*2^k) : ℚ) = 3*(3*(2:ℚ)^k-14) := by
  have h : ∀ k, (a (3*2^k) : ℚ) = threeTwoValue k := by
    apply goodClosed (d:=3) (u:=2) (v:=3) (w:=5) (q:=9)
      (by decide) (by decide) (by decide) (by decide) GoodPeriods.primitive_period_two
    · certify_weight
    · norm_num [smallCycles,threeTwoValue]
    · intro k
      rcases k with _|_|_|k <;>
        norm_num [threeTwoValue,bucket,pow_succ] <;> ring
  intro k hk
  obtain ⟨j,rfl⟩ : ∃ j, k=j+3 := ⟨k-3,by omega⟩
  exact h (j+3)

private def pureThreeValue (k : ℕ) : ℚ := ((3:ℚ)^k+1)/2

theorem pureThree : ∀ k : ℕ, (a (3^k) : ℚ) = ((3:ℚ)^k+1)/2 := by
  have h : ∀ k, (a (1*3^k) : ℚ) = pureThreeValue k := by
    apply goodClosed (d:=8) (u:=1) (v:=1) (w:=1) (q:=1)
      (by decide) (by decide) (by decide) (by decide) GoodPeriods.primitive_period_three
    · certify_weight
    · norm_num [smallCycles,pureThreeValue]
    · intro k
      rcases k with _|_|_|k <;>
        norm_num [pureThreeValue,bucket,pow_succ] <;> ring
  simpa only [one_mul,pureThreeValue] using h

private def twoThreeValue (k : ℕ) : ℚ :=
  match k with
  | 0 => 2
  | _+1 => 2*((3:ℚ)^k-1)

theorem twoThree : ∀ k : ℕ, 1 ≤ k → (a (2*3^k) : ℚ) = 2*((3:ℚ)^k-1) := by
  have h : ∀ k, (a (2*3^k) : ℚ) = twoThreeValue k := by
    apply goodClosed (d:=8) (u:=2) (v:=4) (w:=4) (q:=4)
      (by decide) (by decide) (by decide) (by decide) GoodPeriods.primitive_period_three
    · certify_weight
    · norm_num [smallCycles,twoThreeValue]
    · intro k
      rcases k with _|_|_|k <;>
        norm_num [twoThreeValue,bucket,pow_succ] <;> ring
  intro k hk
  obtain ⟨j,rfl⟩ : ∃ j, k=j+1 := ⟨k-1,by omega⟩
  exact h (j+1)

private def fiveThreeValue (k : ℕ) : ℚ := ((3:ℚ)^(k+2)-3)/2

theorem fiveThree : ∀ k : ℕ, (a (5*3^k) : ℚ) = ((3:ℚ)^(k+2)-3)/2 := by
  have h : ∀ k, (a (5*3^k) : ℚ) = fiveThreeValue k := by
    apply goodClosed (d:=8) (u:=9) (v:=9) (w:=9) (q:=9)
      (by decide) (by decide) (by decide) (by decide) GoodPeriods.primitive_period_three
    · certify_weight
    · norm_num [smallCycles,fiveThreeValue]
    · intro k
      rcases k with _|_|_|k <;>
        norm_num [fiveThreeValue,bucket,pow_succ] <;> ring
  exact h

private def tenThreeValue (k : ℕ) : ℚ :=
  match k with
  | 0 => 6
  | _+1 => 6*((3:ℚ)^(k+1)-5)

theorem tenThree : ∀ k : ℕ, 1 ≤ k → (a (10*3^k) : ℚ) = 6*((3:ℚ)^(k+1)-5) := by
  have h : ∀ k, (a (10*3^k) : ℚ) = tenThreeValue k := by
    apply goodClosed (d:=8) (u:=18) (v:=36) (w:=36) (q:=36)
      (by decide) (by decide) (by decide) (by decide) GoodPeriods.primitive_period_three
    · certify_weight
    · norm_num [smallCycles,tenThreeValue]
    · intro k
      rcases k with _|_|_|k <;>
        norm_num [tenThreeValue,bucket,pow_succ] <;> ring
  intro k hk
  obtain ⟨j,rfl⟩ : ∃ j, k=j+1 := ⟨k-1,by omega⟩
  exact h (j+1)

private def twoFiveValue (k : ℕ) : ℚ := (5:ℚ)^k+1

theorem twoFive : ∀ k : ℕ, (a (2*5^k) : ℚ) = (5:ℚ)^k+1 := by
  have h : ∀ k, (a (2*5^k) : ℚ) = twoFiveValue k := by
    apply fiveClosed (w:=2) (by decide) (by decide) (by decide)
    · certify_weight
    · certify_weight
    · norm_num [smallCycles,twoFiveValue]
    · intro k
      rcases k with _|_|_|k <;>
        norm_num [twoFiveValue,bucket,pow_succ] <;> ring
  exact h

private def threeFiveValue (k : ℕ) : ℚ := ((5:ℚ)^(k+1)-1)/2

theorem threeFive : ∀ k : ℕ, (a (3*5^k) : ℚ) = ((5:ℚ)^(k+1)-1)/2 := by
  have h : ∀ k, (a (3*5^k) : ℚ) = threeFiveValue k := by
    apply fiveClosed (w:=5) (by decide) (by decide) (by decide)
    · certify_weight
    · certify_weight
    · norm_num [smallCycles,threeFiveValue]
    · intro k
      rcases k with _|_|_|k <;>
        norm_num [threeFiveValue,bucket,pow_succ] <;> ring
  exact h

private def fourFiveValue (k : ℕ) : ℚ := 3*(5:ℚ)^k+1

theorem fourFive : ∀ k : ℕ, (a (4*5^k) : ℚ) = 3*(5:ℚ)^k+1 := by
  have h : ∀ k, (a (4*5^k) : ℚ) = fourFiveValue k := by
    apply fiveClosed (w:=6) (by decide) (by decide) (by decide)
    · certify_weight
    · certify_weight
    · norm_num [smallCycles,fourFiveValue]
    · intro k
      rcases k with _|_|_|k <;>
        norm_num [fourFiveValue,bucket,pow_succ] <;> ring
  exact h

private def sixFiveValue (k : ℕ) : ℚ := (5:ℚ)^(k+1)-1

theorem sixFive : ∀ k : ℕ, (a (6*5^k) : ℚ) = (5:ℚ)^(k+1)-1 := by
  have h : ∀ k, (a (6*5^k) : ℚ) = sixFiveValue k := by
    apply fiveClosed (w:=10) (by decide) (by decide) (by decide)
    · certify_weight
    · certify_weight
    · norm_num [smallCycles,sixFiveValue]
    · intro k
      rcases k with _|_|_|k <;>
        norm_num [sixFiveValue,bucket,pow_succ] <;> ring
  exact h

private def pureSevenValue (k : ℕ) : ℚ := ((7:ℚ)^k+1)/2

theorem pureSeven : ∀ k : ℕ, (a (7^k) : ℚ) = ((7:ℚ)^k+1)/2 := by
  have h : ∀ k, (a (1*7^k) : ℚ) = pureSevenValue k := by
    apply goodClosed (d:=16) (u:=1) (v:=1) (w:=1) (q:=1)
      (by decide) (by decide) (by decide) (by decide) GoodPeriods.primitive_period_seven
    · certify_weight
    · norm_num [smallCycles,pureSevenValue]
    · intro k
      rcases k with _|_|_|k <;>
        norm_num [pureSevenValue,bucket,pow_succ] <;> ring
  simpa only [one_mul,pureSevenValue] using h

private def twoSevenValue (k : ℕ) : ℚ := (7:ℚ)^k+1

theorem twoSeven : ∀ k : ℕ, (a (2*7^k) : ℚ) = (7:ℚ)^k+1 := by
  have h : ∀ k, (a (2*7^k) : ℚ) = twoSevenValue k := by
    apply goodClosed (d:=16) (u:=2) (v:=2) (w:=2) (q:=2)
      (by decide) (by decide) (by decide) (by decide) GoodPeriods.primitive_period_seven
    · certify_weight
    · norm_num [smallCycles,twoSevenValue]
    · intro k
      rcases k with _|_|_|k <;>
        norm_num [twoSevenValue,bucket,pow_succ] <;> ring
  exact h

theorem bartell2023_all : Bartell2023 :=
  ⟨threeTwo,pureThree,twoThree,fiveThree,tenThree,orbitCount_five_pow,
    twoFive,threeFive,fourFive,sixFive,pureSeven,twoSeven⟩

end A015134
