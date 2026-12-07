import OMAStatements.S_mo_297153
import Mathlib

open OMA.S_mo_297153


theorem OMA.solution : type_of% @OMA.S_mo_297153.main := by
  intro β n
  rw [Finset.sum_range_succ', add_comm, pow_zero, pow_one]
  congr 1
  exact Finset.sum_congr rfl fun i _ => by rw [pow_succ', pow_mul]
