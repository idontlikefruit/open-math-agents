import OMAReductions.R_CollatzConjecture_collatz_conjecture_R3_H1_R3_H2_R2
import Mathlib

-- Step CollatzConjecture.collatz_conjecture.R3.H1.R3.H2.R2.H1

/-!
For n = 16 q + r with r one of 1, 2, 6, 9, 10, 11, 14 the parities of the first Collatz steps of n and
of 3 n + 2 = 48 q + 3 r + 2 depend on r only, so each step is an affine map of q, and the two orbits
meet after at most 6 and 5 steps. Each step is checked by linear arithmetic.
-/

namespace L35Collatz
open CollatzConjecture

theorem a1 (q : ℕ) : collatzStep^[4] (16 * q + 1) = 36 * q + 4 := by
  have s0 : collatzStep (16 * q + 1) = 48 * q + 4 := by
    unfold collatzStep; rw [if_neg (Nat.not_even_iff_odd.mpr (Nat.odd_iff.mpr (by omega)))]; omega
  have s1 : collatzStep (48 * q + 4) = 24 * q + 2 := by
    unfold collatzStep; rw [if_pos (Nat.even_iff.mpr (by omega))]; omega
  have s2 : collatzStep (24 * q + 2) = 12 * q + 1 := by
    unfold collatzStep; rw [if_pos (Nat.even_iff.mpr (by omega))]; omega
  have s3 : collatzStep (12 * q + 1) = 36 * q + 4 := by
    unfold collatzStep; rw [if_neg (Nat.not_even_iff_odd.mpr (Nat.odd_iff.mpr (by omega)))]; omega
  have e0 : collatzStep^[0] (16 * q + 1) = 16 * q + 1 := rfl
  have e1 : collatzStep^[1] (16 * q + 1) = 48 * q + 4 :=
    (Function.iterate_succ_apply' collatzStep 0 (16 * q + 1)).trans (by rw [e0, s0])
  have e2 : collatzStep^[2] (16 * q + 1) = 24 * q + 2 :=
    (Function.iterate_succ_apply' collatzStep 1 (16 * q + 1)).trans (by rw [e1, s1])
  have e3 : collatzStep^[3] (16 * q + 1) = 12 * q + 1 :=
    (Function.iterate_succ_apply' collatzStep 2 (16 * q + 1)).trans (by rw [e2, s2])
  have e4 : collatzStep^[4] (16 * q + 1) = 36 * q + 4 :=
    (Function.iterate_succ_apply' collatzStep 3 (16 * q + 1)).trans (by rw [e3, s3])
  exact e4

theorem b1 (q : ℕ) : collatzStep^[3] (48 * q + 5) = 36 * q + 4 := by
  have s0 : collatzStep (48 * q + 5) = 144 * q + 16 := by
    unfold collatzStep; rw [if_neg (Nat.not_even_iff_odd.mpr (Nat.odd_iff.mpr (by omega)))]; omega
  have s1 : collatzStep (144 * q + 16) = 72 * q + 8 := by
    unfold collatzStep; rw [if_pos (Nat.even_iff.mpr (by omega))]; omega
  have s2 : collatzStep (72 * q + 8) = 36 * q + 4 := by
    unfold collatzStep; rw [if_pos (Nat.even_iff.mpr (by omega))]; omega
  have e0 : collatzStep^[0] (48 * q + 5) = 48 * q + 5 := rfl
  have e1 : collatzStep^[1] (48 * q + 5) = 144 * q + 16 :=
    (Function.iterate_succ_apply' collatzStep 0 (48 * q + 5)).trans (by rw [e0, s0])
  have e2 : collatzStep^[2] (48 * q + 5) = 72 * q + 8 :=
    (Function.iterate_succ_apply' collatzStep 1 (48 * q + 5)).trans (by rw [e1, s1])
  have e3 : collatzStep^[3] (48 * q + 5) = 36 * q + 4 :=
    (Function.iterate_succ_apply' collatzStep 2 (48 * q + 5)).trans (by rw [e2, s2])
  exact e3

theorem a2 (q : ℕ) : collatzStep^[2] (16 * q + 2) = 24 * q + 4 := by
  have s0 : collatzStep (16 * q + 2) = 8 * q + 1 := by
    unfold collatzStep; rw [if_pos (Nat.even_iff.mpr (by omega))]; omega
  have s1 : collatzStep (8 * q + 1) = 24 * q + 4 := by
    unfold collatzStep; rw [if_neg (Nat.not_even_iff_odd.mpr (Nat.odd_iff.mpr (by omega)))]; omega
  have e0 : collatzStep^[0] (16 * q + 2) = 16 * q + 2 := rfl
  have e1 : collatzStep^[1] (16 * q + 2) = 8 * q + 1 :=
    (Function.iterate_succ_apply' collatzStep 0 (16 * q + 2)).trans (by rw [e0, s0])
  have e2 : collatzStep^[2] (16 * q + 2) = 24 * q + 4 :=
    (Function.iterate_succ_apply' collatzStep 1 (16 * q + 2)).trans (by rw [e1, s1])
  exact e2

theorem b2 (q : ℕ) : collatzStep^[1] (48 * q + 8) = 24 * q + 4 := by
  have s0 : collatzStep (48 * q + 8) = 24 * q + 4 := by
    unfold collatzStep; rw [if_pos (Nat.even_iff.mpr (by omega))]; omega
  have e0 : collatzStep^[0] (48 * q + 8) = 48 * q + 8 := rfl
  have e1 : collatzStep^[1] (48 * q + 8) = 24 * q + 4 :=
    (Function.iterate_succ_apply' collatzStep 0 (48 * q + 8)).trans (by rw [e0, s0])
  exact e1

theorem a6 (q : ℕ) : collatzStep^[2] (16 * q + 6) = 24 * q + 10 := by
  have s0 : collatzStep (16 * q + 6) = 8 * q + 3 := by
    unfold collatzStep; rw [if_pos (Nat.even_iff.mpr (by omega))]; omega
  have s1 : collatzStep (8 * q + 3) = 24 * q + 10 := by
    unfold collatzStep; rw [if_neg (Nat.not_even_iff_odd.mpr (Nat.odd_iff.mpr (by omega)))]; omega
  have e0 : collatzStep^[0] (16 * q + 6) = 16 * q + 6 := rfl
  have e1 : collatzStep^[1] (16 * q + 6) = 8 * q + 3 :=
    (Function.iterate_succ_apply' collatzStep 0 (16 * q + 6)).trans (by rw [e0, s0])
  have e2 : collatzStep^[2] (16 * q + 6) = 24 * q + 10 :=
    (Function.iterate_succ_apply' collatzStep 1 (16 * q + 6)).trans (by rw [e1, s1])
  exact e2

theorem b6 (q : ℕ) : collatzStep^[1] (48 * q + 20) = 24 * q + 10 := by
  have s0 : collatzStep (48 * q + 20) = 24 * q + 10 := by
    unfold collatzStep; rw [if_pos (Nat.even_iff.mpr (by omega))]; omega
  have e0 : collatzStep^[0] (48 * q + 20) = 48 * q + 20 := rfl
  have e1 : collatzStep^[1] (48 * q + 20) = 24 * q + 10 :=
    (Function.iterate_succ_apply' collatzStep 0 (48 * q + 20)).trans (by rw [e0, s0])
  exact e1

theorem a9 (q : ℕ) : collatzStep^[4] (16 * q + 9) = 36 * q + 22 := by
  have s0 : collatzStep (16 * q + 9) = 48 * q + 28 := by
    unfold collatzStep; rw [if_neg (Nat.not_even_iff_odd.mpr (Nat.odd_iff.mpr (by omega)))]; omega
  have s1 : collatzStep (48 * q + 28) = 24 * q + 14 := by
    unfold collatzStep; rw [if_pos (Nat.even_iff.mpr (by omega))]; omega
  have s2 : collatzStep (24 * q + 14) = 12 * q + 7 := by
    unfold collatzStep; rw [if_pos (Nat.even_iff.mpr (by omega))]; omega
  have s3 : collatzStep (12 * q + 7) = 36 * q + 22 := by
    unfold collatzStep; rw [if_neg (Nat.not_even_iff_odd.mpr (Nat.odd_iff.mpr (by omega)))]; omega
  have e0 : collatzStep^[0] (16 * q + 9) = 16 * q + 9 := rfl
  have e1 : collatzStep^[1] (16 * q + 9) = 48 * q + 28 :=
    (Function.iterate_succ_apply' collatzStep 0 (16 * q + 9)).trans (by rw [e0, s0])
  have e2 : collatzStep^[2] (16 * q + 9) = 24 * q + 14 :=
    (Function.iterate_succ_apply' collatzStep 1 (16 * q + 9)).trans (by rw [e1, s1])
  have e3 : collatzStep^[3] (16 * q + 9) = 12 * q + 7 :=
    (Function.iterate_succ_apply' collatzStep 2 (16 * q + 9)).trans (by rw [e2, s2])
  have e4 : collatzStep^[4] (16 * q + 9) = 36 * q + 22 :=
    (Function.iterate_succ_apply' collatzStep 3 (16 * q + 9)).trans (by rw [e3, s3])
  exact e4

theorem b9 (q : ℕ) : collatzStep^[3] (48 * q + 29) = 36 * q + 22 := by
  have s0 : collatzStep (48 * q + 29) = 144 * q + 88 := by
    unfold collatzStep; rw [if_neg (Nat.not_even_iff_odd.mpr (Nat.odd_iff.mpr (by omega)))]; omega
  have s1 : collatzStep (144 * q + 88) = 72 * q + 44 := by
    unfold collatzStep; rw [if_pos (Nat.even_iff.mpr (by omega))]; omega
  have s2 : collatzStep (72 * q + 44) = 36 * q + 22 := by
    unfold collatzStep; rw [if_pos (Nat.even_iff.mpr (by omega))]; omega
  have e0 : collatzStep^[0] (48 * q + 29) = 48 * q + 29 := rfl
  have e1 : collatzStep^[1] (48 * q + 29) = 144 * q + 88 :=
    (Function.iterate_succ_apply' collatzStep 0 (48 * q + 29)).trans (by rw [e0, s0])
  have e2 : collatzStep^[2] (48 * q + 29) = 72 * q + 44 :=
    (Function.iterate_succ_apply' collatzStep 1 (48 * q + 29)).trans (by rw [e1, s1])
  have e3 : collatzStep^[3] (48 * q + 29) = 36 * q + 22 :=
    (Function.iterate_succ_apply' collatzStep 2 (48 * q + 29)).trans (by rw [e2, s2])
  exact e3

theorem a10 (q : ℕ) : collatzStep^[2] (16 * q + 10) = 24 * q + 16 := by
  have s0 : collatzStep (16 * q + 10) = 8 * q + 5 := by
    unfold collatzStep; rw [if_pos (Nat.even_iff.mpr (by omega))]; omega
  have s1 : collatzStep (8 * q + 5) = 24 * q + 16 := by
    unfold collatzStep; rw [if_neg (Nat.not_even_iff_odd.mpr (Nat.odd_iff.mpr (by omega)))]; omega
  have e0 : collatzStep^[0] (16 * q + 10) = 16 * q + 10 := rfl
  have e1 : collatzStep^[1] (16 * q + 10) = 8 * q + 5 :=
    (Function.iterate_succ_apply' collatzStep 0 (16 * q + 10)).trans (by rw [e0, s0])
  have e2 : collatzStep^[2] (16 * q + 10) = 24 * q + 16 :=
    (Function.iterate_succ_apply' collatzStep 1 (16 * q + 10)).trans (by rw [e1, s1])
  exact e2

theorem b10 (q : ℕ) : collatzStep^[1] (48 * q + 32) = 24 * q + 16 := by
  have s0 : collatzStep (48 * q + 32) = 24 * q + 16 := by
    unfold collatzStep; rw [if_pos (Nat.even_iff.mpr (by omega))]; omega
  have e0 : collatzStep^[0] (48 * q + 32) = 48 * q + 32 := rfl
  have e1 : collatzStep^[1] (48 * q + 32) = 24 * q + 16 :=
    (Function.iterate_succ_apply' collatzStep 0 (48 * q + 32)).trans (by rw [e0, s0])
  exact e1

theorem a11 (q : ℕ) : collatzStep^[6] (16 * q + 11) = 54 * q + 40 := by
  have s0 : collatzStep (16 * q + 11) = 48 * q + 34 := by
    unfold collatzStep; rw [if_neg (Nat.not_even_iff_odd.mpr (Nat.odd_iff.mpr (by omega)))]; omega
  have s1 : collatzStep (48 * q + 34) = 24 * q + 17 := by
    unfold collatzStep; rw [if_pos (Nat.even_iff.mpr (by omega))]; omega
  have s2 : collatzStep (24 * q + 17) = 72 * q + 52 := by
    unfold collatzStep; rw [if_neg (Nat.not_even_iff_odd.mpr (Nat.odd_iff.mpr (by omega)))]; omega
  have s3 : collatzStep (72 * q + 52) = 36 * q + 26 := by
    unfold collatzStep; rw [if_pos (Nat.even_iff.mpr (by omega))]; omega
  have s4 : collatzStep (36 * q + 26) = 18 * q + 13 := by
    unfold collatzStep; rw [if_pos (Nat.even_iff.mpr (by omega))]; omega
  have s5 : collatzStep (18 * q + 13) = 54 * q + 40 := by
    unfold collatzStep; rw [if_neg (Nat.not_even_iff_odd.mpr (Nat.odd_iff.mpr (by omega)))]; omega
  have e0 : collatzStep^[0] (16 * q + 11) = 16 * q + 11 := rfl
  have e1 : collatzStep^[1] (16 * q + 11) = 48 * q + 34 :=
    (Function.iterate_succ_apply' collatzStep 0 (16 * q + 11)).trans (by rw [e0, s0])
  have e2 : collatzStep^[2] (16 * q + 11) = 24 * q + 17 :=
    (Function.iterate_succ_apply' collatzStep 1 (16 * q + 11)).trans (by rw [e1, s1])
  have e3 : collatzStep^[3] (16 * q + 11) = 72 * q + 52 :=
    (Function.iterate_succ_apply' collatzStep 2 (16 * q + 11)).trans (by rw [e2, s2])
  have e4 : collatzStep^[4] (16 * q + 11) = 36 * q + 26 :=
    (Function.iterate_succ_apply' collatzStep 3 (16 * q + 11)).trans (by rw [e3, s3])
  have e5 : collatzStep^[5] (16 * q + 11) = 18 * q + 13 :=
    (Function.iterate_succ_apply' collatzStep 4 (16 * q + 11)).trans (by rw [e4, s4])
  have e6 : collatzStep^[6] (16 * q + 11) = 54 * q + 40 :=
    (Function.iterate_succ_apply' collatzStep 5 (16 * q + 11)).trans (by rw [e5, s5])
  exact e6

theorem b11 (q : ℕ) : collatzStep^[5] (48 * q + 35) = 54 * q + 40 := by
  have s0 : collatzStep (48 * q + 35) = 144 * q + 106 := by
    unfold collatzStep; rw [if_neg (Nat.not_even_iff_odd.mpr (Nat.odd_iff.mpr (by omega)))]; omega
  have s1 : collatzStep (144 * q + 106) = 72 * q + 53 := by
    unfold collatzStep; rw [if_pos (Nat.even_iff.mpr (by omega))]; omega
  have s2 : collatzStep (72 * q + 53) = 216 * q + 160 := by
    unfold collatzStep; rw [if_neg (Nat.not_even_iff_odd.mpr (Nat.odd_iff.mpr (by omega)))]; omega
  have s3 : collatzStep (216 * q + 160) = 108 * q + 80 := by
    unfold collatzStep; rw [if_pos (Nat.even_iff.mpr (by omega))]; omega
  have s4 : collatzStep (108 * q + 80) = 54 * q + 40 := by
    unfold collatzStep; rw [if_pos (Nat.even_iff.mpr (by omega))]; omega
  have e0 : collatzStep^[0] (48 * q + 35) = 48 * q + 35 := rfl
  have e1 : collatzStep^[1] (48 * q + 35) = 144 * q + 106 :=
    (Function.iterate_succ_apply' collatzStep 0 (48 * q + 35)).trans (by rw [e0, s0])
  have e2 : collatzStep^[2] (48 * q + 35) = 72 * q + 53 :=
    (Function.iterate_succ_apply' collatzStep 1 (48 * q + 35)).trans (by rw [e1, s1])
  have e3 : collatzStep^[3] (48 * q + 35) = 216 * q + 160 :=
    (Function.iterate_succ_apply' collatzStep 2 (48 * q + 35)).trans (by rw [e2, s2])
  have e4 : collatzStep^[4] (48 * q + 35) = 108 * q + 80 :=
    (Function.iterate_succ_apply' collatzStep 3 (48 * q + 35)).trans (by rw [e3, s3])
  have e5 : collatzStep^[5] (48 * q + 35) = 54 * q + 40 :=
    (Function.iterate_succ_apply' collatzStep 4 (48 * q + 35)).trans (by rw [e4, s4])
  exact e5

theorem a14 (q : ℕ) : collatzStep^[2] (16 * q + 14) = 24 * q + 22 := by
  have s0 : collatzStep (16 * q + 14) = 8 * q + 7 := by
    unfold collatzStep; rw [if_pos (Nat.even_iff.mpr (by omega))]; omega
  have s1 : collatzStep (8 * q + 7) = 24 * q + 22 := by
    unfold collatzStep; rw [if_neg (Nat.not_even_iff_odd.mpr (Nat.odd_iff.mpr (by omega)))]; omega
  have e0 : collatzStep^[0] (16 * q + 14) = 16 * q + 14 := rfl
  have e1 : collatzStep^[1] (16 * q + 14) = 8 * q + 7 :=
    (Function.iterate_succ_apply' collatzStep 0 (16 * q + 14)).trans (by rw [e0, s0])
  have e2 : collatzStep^[2] (16 * q + 14) = 24 * q + 22 :=
    (Function.iterate_succ_apply' collatzStep 1 (16 * q + 14)).trans (by rw [e1, s1])
  exact e2

theorem b14 (q : ℕ) : collatzStep^[1] (48 * q + 44) = 24 * q + 22 := by
  have s0 : collatzStep (48 * q + 44) = 24 * q + 22 := by
    unfold collatzStep; rw [if_pos (Nat.even_iff.mpr (by omega))]; omega
  have e0 : collatzStep^[0] (48 * q + 44) = 48 * q + 44 := rfl
  have e1 : collatzStep^[1] (48 * q + 44) = 24 * q + 22 :=
    (Function.iterate_succ_apply' collatzStep 0 (48 * q + 44)).trans (by rw [e0, s0])
  exact e1

theorem main (n : ℕ) (hn : n % 16 ∈ ([1, 2, 6, 9, 10, 11, 14] : List ℕ)) :
    ∃ s t : ℕ, s ≤ 6 ∧ t ≤ 5 ∧ collatzStep^[s] n = collatzStep^[t] (3 * n + 2) := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
  rcases hn with h | h | h | h | h | h | h
  · obtain ⟨q, rfl⟩ : ∃ q, n = 16 * q + 1 := ⟨n / 16, by omega⟩
    refine ⟨4, 3, by norm_num, by norm_num, ?_⟩
    rw [show 3 * (16 * q + 1) + 2 = 48 * q + 5 by ring, a1, b1]
  · obtain ⟨q, rfl⟩ : ∃ q, n = 16 * q + 2 := ⟨n / 16, by omega⟩
    refine ⟨2, 1, by norm_num, by norm_num, ?_⟩
    rw [show 3 * (16 * q + 2) + 2 = 48 * q + 8 by ring, a2, b2]
  · obtain ⟨q, rfl⟩ : ∃ q, n = 16 * q + 6 := ⟨n / 16, by omega⟩
    refine ⟨2, 1, by norm_num, by norm_num, ?_⟩
    rw [show 3 * (16 * q + 6) + 2 = 48 * q + 20 by ring, a6, b6]
  · obtain ⟨q, rfl⟩ : ∃ q, n = 16 * q + 9 := ⟨n / 16, by omega⟩
    refine ⟨4, 3, by norm_num, by norm_num, ?_⟩
    rw [show 3 * (16 * q + 9) + 2 = 48 * q + 29 by ring, a9, b9]
  · obtain ⟨q, rfl⟩ : ∃ q, n = 16 * q + 10 := ⟨n / 16, by omega⟩
    refine ⟨2, 1, by norm_num, by norm_num, ?_⟩
    rw [show 3 * (16 * q + 10) + 2 = 48 * q + 32 by ring, a10, b10]
  · obtain ⟨q, rfl⟩ : ∃ q, n = 16 * q + 11 := ⟨n / 16, by omega⟩
    refine ⟨6, 5, by norm_num, by norm_num, ?_⟩
    rw [show 3 * (16 * q + 11) + 2 = 48 * q + 35 by ring, a11, b11]
  · obtain ⟨q, rfl⟩ : ∃ q, n = 16 * q + 14 := ⟨n / 16, by omega⟩
    refine ⟨2, 1, by norm_num, by norm_num, ?_⟩
    rw [show 3 * (16 * q + 14) + 2 = 48 * q + 44 by ring, a14, b14]

end L35Collatz

theorem OMA.solution : OMA.R_CollatzConjecture_collatz_conjecture_R3_H1_R3_H2_R2.H1 :=
  L35Collatz.main
