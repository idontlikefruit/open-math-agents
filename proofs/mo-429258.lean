import OMAStatements.S_mo_429258
import Mathlib

theorem P10K2_approx_pi (n : ℕ) : ∃ a b : ℤ, 0 < (a : ℝ) * 1 * Real.pi + b ∧
    (a : ℝ) * 1 * Real.pi + b < 1 / (n.factorial : ℝ) := by
  have hN : 0 < n.factorial := Nat.factorial_pos n
  obtain ⟨j, k, hk, -, hle⟩ := Real.exists_int_int_abs_mul_sub_le Real.pi hN
  have hNr : (0 : ℝ) < (n.factorial : ℝ) := by exact_mod_cast hN
  have hlt : 1 / ((n.factorial : ℝ) + 1) < 1 / (n.factorial : ℝ) := by
    apply one_div_lt_one_div_of_lt hNr
    linarith
  have hne : (k : ℝ) * Real.pi - j ≠ 0 := by
    intro h0
    have hk0 : (k : ℝ) ≠ 0 := by exact_mod_cast hk.ne'
    have hpi : Real.pi = (j : ℝ) / k := by
      field_simp
      linarith
    exact irrational_pi (by rw [hpi]; exact ⟨(j : ℚ) / k, by push_cast; ring⟩)
  rcases lt_or_gt_of_ne hne with hneg | hpos
  · refine ⟨-k, j, ?_, ?_⟩
    · push_cast; linarith
    · have : |(k : ℝ) * Real.pi - j| = -((k : ℝ) * Real.pi - j) := abs_of_neg hneg
      push_cast
      linarith
  · refine ⟨k, -j, ?_, ?_⟩
    · push_cast; linarith
    · have : |(k : ℝ) * Real.pi - j| = (k : ℝ) * Real.pi - j := abs_of_pos hpos
      push_cast
      linarith

theorem OMA.solution : type_of% @OMA.S_mo_429258.main := by
  intro h
  have h1 := h 1 P10K2_approx_pi
  exact h1 ⟨1, by simp⟩
