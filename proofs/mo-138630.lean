import OMAStatements.S_mo_138630
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_138630.main := by
  intro u p x hu hu1
  have hu0 : u ≠ 0 := ne_of_gt hu
  have hu10 : 1 - u ≠ 0 := sub_ne_zero.mpr (ne_of_gt hu1)
  constructor <;> field_simp <;> ring
