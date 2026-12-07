import OMAStatements.S_mo_309764
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_309764.main := by
  intro v
  refine ⟨by norm_num [v], by norm_num [v], ?_, ?_⟩
  · rintro x ⟨h0, h1⟩
    simp only [v]; rw [abs_of_nonpos (by linarith)]; ring
  · intro x y
    simp only [v, Real.dist_eq]
    have h := abs_abs_sub_abs_le_abs_sub (y-1) (x-1)
    have e1 : (1 - |x-1| - (1 - |y-1|)) = |y-1| - |x-1| := by ring
    have e2 : (y - 1) - (x - 1) = -(x - y) := by ring
    rw [e1]; rw [e2, abs_neg] at h; exact h
