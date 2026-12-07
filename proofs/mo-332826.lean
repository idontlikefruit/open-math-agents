import OMAStatements.S_mo_332826
import Mathlib

open scoped Gradient

theorem OMA.solution : type_of% @OMA.S_mo_332826.main := by
  intro f
  refine ⟨Function.const _ (f 0 + 1), fun h => by have := congrFun h 0; simp at this, fun x => ?_⟩
  have hg : ∇ (Function.const (EuclideanSpace ℝ (Fin 3)) (f 0 + 1)) = 0 := by
    funext y
    exact gradient_const y _
  rw [hg]
  simp [VectorField.lieBracket_zero_right]
