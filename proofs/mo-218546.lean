import OMAStatements.S_mo_218546
import Mathlib

/-!
`1 - z ≠ 0` since `|z| < 1`. Writing `z = x + iy`, the imaginary part of
`I(1+z)/(1-z)` is `(1 - x² - y²) / |1 - z|²`, which is positive.
-/

theorem OMA.solution : type_of% @OMA.S_mo_218546.main := by
  intro z hz
  have hN : 0 < Complex.normSq (1 - z) := by
    refine Complex.normSq_pos.2 fun h => ?_
    have hz1 : z = 1 := by linear_combination -h
    rw [hz1, map_one] at hz
    exact lt_irrefl _ hz
  rw [Complex.normSq_apply] at hz
  rw [Complex.div_im, ← sub_div]
  refine div_pos ?_ hN
  simp only [Complex.mul_im, Complex.mul_re, Complex.I_re, Complex.I_im, Complex.add_re,
    Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im]
  linarith
