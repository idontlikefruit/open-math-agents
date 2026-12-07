import OMAStatements.S_mo_212259
import Mathlib

open OMA.S_mo_212259


theorem OMA.solution : type_of% @OMA.S_mo_212259.main := by
  refine ⟨fun x y hxy => ?_, by simp⟩
  have : x - y ≠ 0 := sub_ne_zero.2 hxy
  field_simp
  ring
