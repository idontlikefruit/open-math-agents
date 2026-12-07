import OMAStatements.S_mo_236687
import Mathlib

/-!
A sum of two squares vanishes only when both vanish; g * z = z with z ≠ 0
forces g = 1 by cancellation; g = -1 has norm one and fixes 0; the derivative
at 0 is computed with the product and sum rules.
-/

theorem OMA.solution : type_of% @OMA.S_mo_236687.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x y
    constructor
    · intro h
      have hx : x ^ 2 = 0 := by nlinarith [sq_nonneg x, sq_nonneg y]
      have hy : y ^ 2 = 0 := by nlinarith [sq_nonneg x, sq_nonneg y]
      exact ⟨(pow_eq_zero_iff two_ne_zero).1 hx, (pow_eq_zero_iff two_ne_zero).1 hy⟩
    · rintro ⟨rfl, rfl⟩
      norm_num
  · intro g z hz h
    exact mul_right_cancel₀ hz (h.trans (one_mul z).symm)
  · exact ⟨-1, by simp, by norm_num, by simp⟩
  · intro x y v w
    have h1 := (hasDerivAt_id' (0 : ℝ)).mul_const v |>.const_add x
    have h2 := (hasDerivAt_id' (0 : ℝ)).mul_const w |>.const_add y
    have h3 := ((h1.mul h1).add (h2.mul h2)).div_const 2
    have e : (fun t : ℝ => ((x + t * v) ^ 2 + (y + t * w) ^ 2) / 2) =
        (fun t : ℝ => ((x + t * v) * (x + t * v) + (y + t * w) * (y + t * w)) / 2) := by
      funext t
      ring
    rw [e]
    exact h3.congr_deriv (by ring)
