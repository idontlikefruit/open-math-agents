import OMAStatements.S_mo_217830
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_217830.main := by
  intro k A h
  have := congrArg Matrix.det h
  rw [Matrix.det_transpose, Matrix.det_neg, Fintype.card_fin, pow_succ, pow_mul] at this
  norm_num at this; linarith
