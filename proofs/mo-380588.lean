import OMAStatements.S_mo_380588
import Mathlib
theorem OMA.solution : type_of% @OMA.S_mo_380588.main := by
  intro n A
  rw [Matrix.det_mul, Matrix.det_conjTranspose]
