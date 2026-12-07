import OMAStatements.S_mo_286160
import Mathlib

/-!
Split on the sign of `h` (with `-1 < h < 1`). In each case every `min`, `max` and `if`
in `clip` and `clipSlope` is resolved explicitly, and the remaining identity is linear.
-/

theorem OMA.solution : type_of% @OMA.S_mo_286160.main := by
  intro h hh
  obtain ⟨h1, h2⟩ := abs_lt.1 hh
  unfold OMA.S_mo_286160.clip OMA.S_mo_286160.clipSlope
  rcases lt_or_ge h 0 with hn | hn
  · constructor
    · rw [min_eq_right (by linarith : 1 + h ≤ 1), min_self (1:ℝ),
        max_eq_right (by linarith : (-1:ℝ) ≤ 1 + h), max_eq_right (by norm_num : (-1:ℝ) ≤ 1),
        if_neg (not_lt.2 (by linarith : (-1:ℝ) ≤ 1 + h)), if_pos (by linarith : 1 + h < 1)]
      ring
    · rw [min_eq_right (by linarith : -1 + h ≤ 1), min_eq_right (by norm_num : (-1:ℝ) ≤ 1),
        max_eq_left (by linarith : -1 + h ≤ -1), max_self (-1:ℝ),
        if_pos (by linarith : -1 + h < -1)]
      ring
  · constructor
    · rw [min_eq_left (by linarith : (1:ℝ) ≤ 1 + h), min_self (1:ℝ),
        max_eq_right (by norm_num : (-1:ℝ) ≤ 1),
        if_neg (not_lt.2 (by linarith : (-1:ℝ) ≤ 1 + h)),
        if_neg (not_lt.2 (by linarith : (1:ℝ) ≤ 1 + h))]
      ring
    · rw [min_eq_right (by linarith : -1 + h ≤ 1), min_eq_right (by norm_num : (-1:ℝ) ≤ 1),
        max_eq_right (by linarith : (-1:ℝ) ≤ -1 + h), max_self (-1:ℝ),
        if_neg (not_lt.2 (by linarith : (-1:ℝ) ≤ -1 + h)), if_pos (by linarith : -1 + h < 1)]
      ring
