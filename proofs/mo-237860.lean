import OMAStatements.S_mo_237860
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_237860.main := by
  intro a ha
  have e : ∀ b : ℚ, OMA.S_mo_237860.skew b = !![0, b; -b, 0] := fun b => by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  rw [e, e, Matrix.mul_fin_two, Matrix.mul_fin_two, Matrix.one_fin_two]
  constructor <;> simp [ha]
