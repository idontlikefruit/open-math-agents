import OMAStatements.S_mo_439826
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_439826.main := by
  refine ⟨?_, ?_⟩
  · intro v h1 h3
    rw [h1, h3]
    intro h
    have : 4*(v 0 * v 0 - v 2 * v 2) = -2 := by linear_combination h
    omega
  · intro m hm v h1 h3
    constructor
    · apply mul_left_cancel₀ hm; linear_combination h1
    · apply mul_left_cancel₀ hm; linear_combination h3
