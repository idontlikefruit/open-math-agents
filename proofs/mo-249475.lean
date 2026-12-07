import OMAStatements.S_mo_249475
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_249475.main := by
  intro A B
  have h1 : A*B+B*A = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [A, B, Matrix.mul_apply, Fin.sum_univ_two]
  have h2 : A*B-B*A = !![1,0;0,-1] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [A, B, Matrix.mul_apply, Fin.sum_univ_two]
  refine ⟨h1, h2, ?_⟩
  rw [h1, h2]
  intro h
  have := congrFun (congrFun h 1) 1
  simp at this
