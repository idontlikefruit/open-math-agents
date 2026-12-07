import OMAStatements.S_mo_124612
import Mathlib
theorem OMA.solution : type_of% @OMA.S_mo_124612.main := by
  intro b t hb
  refine ⟨?_, fun ht => ?_⟩
  · have := ((hasDerivAt_id' t).const_mul (-b)).exp
    rw [show -b * Real.exp (-b * t) = Real.exp (-b * t) * (-b * 1) by ring]
    exact this
  · rw [abs_of_pos (Real.exp_pos _), Real.log_exp, mul_div_assoc, div_self ht, mul_one]
