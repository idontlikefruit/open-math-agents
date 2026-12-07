import OMAStatements.S_mo_371274

/-!
# Exact perturbation identity for the Gram projection (Proof)

We prove `OMA.S_mo_371274.main`. For `P = (X + W) * B * (X + W)^T`, left-inverseness
`B * ((X + W)^T * (X + W)) = 1` gives `P * (X + W) = X + W`, and expanding `P * (X + W)`
yields `P * X = X + W - P * W`.
-/

open Matrix

theorem OMA.solution : type_of% @OMA.S_mo_371274.main := by
  intro m n X W B hB
  have hsum : ((X + W) * B * (X + W)ᵀ) * X + ((X + W) * B * (X + W)ᵀ) * W = X + W := by
    calc
      ((X + W) * B * (X + W)ᵀ) * X + ((X + W) * B * (X + W)ᵀ) * W
        = ((X + W) * B * (X + W)ᵀ) * (X + W) := (Matrix.mul_add _ _ _).symm
      _ = (X + W) * (B * ((X + W)ᵀ * (X + W))) := by simp only [Matrix.mul_assoc]
      _ = (X + W) * (1 : Matrix (Fin n) (Fin n) ℝ) := by rw [hB]
      _ = X + W := Matrix.mul_one _
  exact eq_sub_of_add_eq hsum
