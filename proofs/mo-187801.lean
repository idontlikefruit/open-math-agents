import OMAStatements.S_mo_187801
import Mathlib
theorem OMA.solution : type_of% @OMA.S_mo_187801.main := by
  refine ⟨by decide, by decide, ?_⟩
  simp only [OMA.S_mo_187801.points, Finset.mem_insert, Finset.mem_singleton]
  rintro p (rfl | rfl | rfl | rfl | rfl) <;> norm_num [OMA.S_mo_187801.onCurve]
