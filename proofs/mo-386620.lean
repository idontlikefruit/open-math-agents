import OMAStatements.S_mo_386620
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_386620.main := by
  refine ⟨?_, ?_⟩
  · intro A B C
    refine ⟨?_, ?_, ?_⟩
    · simp only [OMA.S_mo_386620.omega, Matrix.sub_mul, Matrix.trace_sub]
      rw [Matrix.trace_mul_cycle B C A, Matrix.trace_mul_cycle B A C]
    · simp [OMA.S_mo_386620.omega]
    · simp only [OMA.S_mo_386620.omega, Matrix.sub_mul, Matrix.trace_sub]
      rw [Matrix.trace_mul_cycle B A A, sub_self]
  · refine ⟨!![0,1,0;0,0,0;0,0,0], !![0,0,0;1,0,0;0,0,0], !![1/2,0,0;0,-1/2,0;0,0,0], ?_, ?_, ?_, ?_⟩
    · simp [Matrix.trace, Fin.sum_univ_three]
    · simp [Matrix.trace, Fin.sum_univ_three]
    · simp [Matrix.trace, Fin.sum_univ_three]; norm_num
    · simp [OMA.S_mo_386620.omega, Matrix.trace, Fin.sum_univ_three]; norm_num
