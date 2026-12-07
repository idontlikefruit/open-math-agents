import OMAStatements.S_mo_201827
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_201827.main := by
  intro t x s ht
  rcases abs_cases x with ⟨h1, h1'⟩ | ⟨h1, h1'⟩ <;>
  rcases abs_cases (x - t) with ⟨h2, h2'⟩ | ⟨h2, h2'⟩ <;>
  rcases abs_cases (x - t / 2) with ⟨h3, h3'⟩ | ⟨h3, h3'⟩ <;>
  rw [h1, h2, h3] <;>
  constructor <;> intro h <;> (try obtain ⟨h, h'⟩ := h) <;> (try constructor) <;> linarith
