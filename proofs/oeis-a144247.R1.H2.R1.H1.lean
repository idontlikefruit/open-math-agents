import OMAReductions.R_oeis_a144247_R1_H2_R1
import Mathlib

-- Step oeis-a144247.R1.H2.R1.H1: 11^k + 10 is not a decimal palindrome for 20 < k <= 40 with k = 0 or 2 mod 6.

/-!
For each exponent in the range the decimal digits of the number are written out (`norm_num`) and compared with
their reverse (`decide`); none is a palindrome, so the primality and length hypotheses are not used.
-/

namespace A144247W

theorem pp_24 : (Nat.digits 10 (11 ^ 24 + 10)).reverse ≠ Nat.digits 10 (11 ^ 24 + 10) := by
  have h : Nat.digits 10 (11 ^ 24 + 10) = [1, 5, 8, 1, 1, 7, 4, 9, 0, 1, 1, 6, 7, 0, 8, 5, 7, 6, 2, 3, 7, 9, 4, 8, 9] := by norm_num
  rw [h]
  decide

theorem pp_26 : (Nat.digits 10 (11 ^ 26 + 10)).reverse ≠ Nat.digits 10 (11 ^ 26 + 10) := by
  have h : Nat.digits 10 (11 ^ 26 + 10) = [1, 7, 7, 2, 3, 1, 0, 6, 4, 2, 4, 9, 0, 2, 7, 2, 7, 7, 3, 5, 6, 7, 1, 8, 1, 9, 1, 1] := by norm_num
  rw [h]
  decide

theorem pp_30 : (Nat.digits 10 (11 ^ 30 + 10)).reverse ≠ Nat.digits 10 (11 ^ 30 + 10) := by
  have h : Nat.digits 10 (11 ^ 30 + 10) = [1, 1, 8, 3, 5, 7, 3, 0, 8, 8, 5, 5, 8, 1, 3, 7, 0, 4, 6, 8, 8, 8, 6, 2, 2, 0, 4, 9, 4, 4, 7, 1] := by norm_num
  rw [h]
  decide

theorem pp_32 : (Nat.digits 10 (11 ^ 32 + 10)).reverse ≠ Nat.digits 10 (11 ^ 32 + 10) := by
  have h : Nat.digits 10 (11 ^ 32 + 10) = [1, 3, 9, 9, 0, 2, 4, 5, 2, 5, 1, 6, 5, 4, 5, 5, 8, 2, 5, 5, 2, 5, 3, 5, 4, 7, 6, 7, 7, 3, 1, 1, 1, 2] := by norm_num
  rw [h]
  decide

theorem pp_36 : (Nat.digits 10 (11 ^ 36 + 10)).reverse ≠ Nat.digits 10 (11 ^ 36 + 10) := by
  have h : Nat.digits 10 (11 ^ 36 + 10) = [1, 7, 3, 3, 5, 4, 7, 8, 8, 6, 3, 9, 2, 5, 3, 3, 7, 6, 5, 3, 6, 2, 7, 6, 0, 7, 8, 2, 3, 5, 0, 8, 6, 2, 1, 9, 0, 3] := by norm_num
  rw [h]
  decide

theorem pp_38 : (Nat.digits 10 (11 ^ 38 + 10)).reverse ≠ Nat.digits 10 (11 ^ 38 + 10) := by
  have h : Nat.digits 10 (11 ^ 38 + 10) = [1, 9, 6, 6, 5, 8, 1, 8, 3, 3, 6, 3, 5, 0, 7, 5, 7, 4, 6, 1, 9, 8, 8, 3, 1, 5, 3, 7, 7, 4, 4, 4, 3, 4, 3, 4, 0, 4, 7, 3] := by norm_num
  rw [h]
  decide

theorem mainB : ∀ k : ℕ, 20 < k → k ≤ 40 → (k % 6 = 0 ∨ k % 6 = 2) → (11 ^ k + 10).Prime →
    Odd (Nat.digits 10 (11 ^ k + 10)).length →
    (Nat.digits 10 (11 ^ k + 10)).reverse ≠ Nat.digits 10 (11 ^ k + 10) := by
  intro k h1 h2 hmod _ _
  have hk : k = 24 ∨ k = 26 ∨ k = 30 ∨ k = 32 ∨ k = 36 ∨ k = 38 := by omega
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl
  · exact pp_24
  · exact pp_26
  · exact pp_30
  · exact pp_32
  · exact pp_36
  · exact pp_38

end A144247W

theorem OMA.solution : OMA.R_oeis_a144247_R1_H2_R1.H1 := A144247W.mainB
