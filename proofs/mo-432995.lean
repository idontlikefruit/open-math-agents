import OMAStatements.S_mo_432995
import Mathlib

open OMA.S_mo_432995


theorem OMA.solution : type_of% @OMA.S_mo_432995.main := by
  refine ⟨fun x y h hne => ?_, by norm_num⟩
  rcases abs_cases x with ⟨hx, _⟩ | ⟨hx, _⟩ <;> rcases abs_cases y with ⟨hy, _⟩ | ⟨hy, _⟩ <;>
    rw [hx, hy] <;> rcases hne with h1 | h1 <;> omega
