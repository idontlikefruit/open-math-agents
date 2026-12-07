import OMAStatements.S_mo_334241
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_334241.main := by
  intro R _ I h
  ext x
  simp only [Set.mem_setOf_eq, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton']
  constructor
  · rintro ⟨hx, a, rfl⟩
    refine ⟨a, ?_, mul_comm a h⟩
    rw [Submodule.mem_colon_singleton]
    simpa [mul_comm] using hx
  · rintro ⟨y, hy, rfl⟩
    rw [Submodule.mem_colon_singleton] at hy
    exact ⟨by simpa [mul_comm] using hy, y, mul_comm y h⟩
