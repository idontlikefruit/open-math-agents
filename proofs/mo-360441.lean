import OMAStatements.S_mo_360441
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_360441.main := by
  intro p12 p13 p14 p23 p24 p34
  constructor
  · rintro ⟨rfl, rfl, h⟩
    simp at h
    tauto
  · rintro (⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩) <;> simp
