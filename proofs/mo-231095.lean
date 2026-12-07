import OMAStatements.S_mo_231095
import Mathlib

/-!
Multiplicativity of the determinant and of x ↦ x ^ c on nonnegative reals gives the first identity
after moving the scalars out of the product. For the second, det (s • A) = s ^ n * det A with
s = |det A| ^ c > 0.
-/

theorem OMA.solution : type_of% @OMA.S_mo_231095.main := by
  intro n A B c hA _
  refine ⟨?_, ?_⟩
  · rw [Matrix.det_mul, abs_mul, Real.mul_rpow (abs_nonneg _) (abs_nonneg _), Matrix.smul_mul,
      Matrix.mul_smul, smul_smul]
  · rw [Matrix.det_smul]
    exact mul_ne_zero (pow_ne_zero _ (Real.rpow_pos_of_pos (abs_pos.mpr hA) c).ne') hA
