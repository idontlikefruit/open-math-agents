import OMAStatements.S_mo_162458
import Mathlib

open MeasureTheory in
theorem OMA.solution : type_of% @OMA.S_mo_162458.main := by
  rintro ⟨A, B, C, hd, rfl, hsub, hC⟩
  have hA : A = ∅ := by simpa using hd
  subst hA
  simp only [Set.union_empty, Set.empty_union] at hsub
  have := measure_mono (μ := volume) hsub
  rw [hC, Real.volume_Icc] at this
  norm_num at this
