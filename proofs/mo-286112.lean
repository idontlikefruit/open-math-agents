import OMAStatements.S_mo_286112
import Mathlib

open OMA.S_mo_286112

theorem OMA.solution : type_of% @OMA.S_mo_286112.main := by
  intro n k f i x y t ht0 ht1 hx hy j
  simp [map_smul]
  nlinarith [hx j, hy j]
