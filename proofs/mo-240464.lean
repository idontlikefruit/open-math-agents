import OMAStatements.S_mo_240464
import Mathlib

/-!
# Selecting independent columns from two invertible 2×2 real matrices (MathOverflow 240464)

If both `[a, b; c, d]` and `[e, f; g, h]` are nonsingular, then `a * g - c * e` and `a * h - c * f`
cannot both vanish: otherwise `a * (e * h - f * g) = 0` and `c * (e * h - f * g) = 0`, forcing
`a = 0` and `c = 0`, contradicting `a * d - b * c ≠ 0`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_240464.main := by
  intro a b c d e f g h had heh
  by_contra hcon
  push Not at hcon
  rcases hcon with ⟨h1, h2⟩
  have ha : a * (e * h - f * g) = 0 := by linear_combination e * h2 - f * h1
  have hc : c * (e * h - f * g) = 0 := by linear_combination g * h2 - h * h1
  rcases mul_eq_zero.mp ha with rfl | hzero
  · rcases mul_eq_zero.mp hc with rfl | hzero
    · exact had (by ring)
    · exact heh hzero
  · exact heh hzero
