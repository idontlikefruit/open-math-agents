import OMAStatements.S_mo_312145
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_312145.main := by
  intro A _ _
  refine ⟨PowerSeries.mk 1, ⟨1 - Polynomial.X, ?_⟩, ?_⟩
  · have h := PowerSeries.mk_one_mul_one_sub_eq_one A
    simpa using h
  · intro h
    have h1 := h 1 le_rfl
    simp at h1
    obtain ⟨n, hn⟩ := h1
    rw [one_pow] at hn
    exact one_ne_zero hn
