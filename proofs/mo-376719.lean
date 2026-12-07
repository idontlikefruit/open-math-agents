import OMAStatements.S_mo_376719
import Mathlib
open OMA.S_mo_376719
theorem OMA.solution : type_of% @OMA.S_mo_376719.main := by
  have hEF : bracket E F = H := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [bracket, E, F, H, Matrix.mul_apply, Fin.sum_univ_two]
  refine ⟨hEF, by simp [eta, E], by simp [eta, F], by simp [eta, H] <;> norm_num, by rw [hEF]; simp [eta, H] <;> norm_num, ?_, ?_⟩
  · simp [eta, bracket, H, E, Matrix.mul_apply, Fin.sum_univ_two]
  · simp [eta, bracket, H, F, Matrix.mul_apply, Fin.sum_univ_two]
