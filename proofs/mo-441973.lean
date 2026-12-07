import OMAStatements.S_mo_441973
import Mathlib

/-!
Proof that the zero fiber `y^2 - x^2 (x - 1) = 0` of the Legendre family vanishes at `(0, 0)`
with vanishing partial derivatives and quadratic tangent form `x^2 + y^2`.
-/

open OMA.S_mo_441973

theorem OMA.solution : type_of% @OMA.S_mo_441973.main := by
  refine ⟨by norm_num, ?_, ?_, fun x y => by ring⟩
  · exact ((hasDerivAt_const 0 ((0 : ℝ) ^ 2)).sub
      ((hasDerivAt_pow 2 (0 : ℝ)).mul ((hasDerivAt_id (0 : ℝ)).sub_const 1))).congr_deriv
      (by norm_num)
  · exact ((hasDerivAt_pow 2 (0 : ℝ)).sub_const ((0 : ℝ) ^ 2 * (0 - 1))).congr_deriv
      (by norm_num)
