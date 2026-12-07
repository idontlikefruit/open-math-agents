import OMAStatements.S_mo_378603
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_378603.main := by
  intro x y
  exact ⟨by ring, by norm_num⟩
