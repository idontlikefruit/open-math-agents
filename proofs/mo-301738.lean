import OMAStatements.S_mo_301738
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_301738.main := by
  intro f a b hab hf h1 h2
  obtain ⟨c, hc, hfc⟩ := intermediate_value_Icc hab hf ⟨h1, h2⟩
  exact ⟨c, hc, hfc⟩
