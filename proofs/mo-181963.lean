import OMAStatements.S_mo_181963
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_181963.main := by
  intro n
  exact Nat.sum_zeckendorf_fib n
