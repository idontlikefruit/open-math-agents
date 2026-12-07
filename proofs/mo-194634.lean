import OMAStatements.S_mo_194634
import Mathlib

open OMA.S_mo_194634


theorem OMA.solution : type_of% @OMA.S_mo_194634.main := by
  intro φ d c x h
  refine ⟨?_, by ring⟩
  have h2 : HasDerivAt (fun y => c * Real.exp (-φ y)) (c * (Real.exp (-φ x) * -d)) x :=
    h.neg.exp.const_mul c
  convert h2 using 1
  ring
