import OMAStatements.S_mo_486049
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_486049.main := by
  intro J h1 h2
  interval_cases J <;> decide +kernel
