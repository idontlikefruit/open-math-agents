import OMAStatements.S_mo_231469
import Mathlib

open OMA.S_mo_231469

theorem OMA.solution : type_of% @OMA.S_mo_231469.main := by
  have hsq : ∀ x : ℝ, (h x) ^ 2 = (1 / 2 : ℝ) := by
    intro x
    unfold h
    split_ifs <;> norm_num
  have hint : (∫ x in (0 : ℝ)..1, (h x) ^ 2) = 1 / 2 := by
    simp_rw [hsq]
    simp
  exact ⟨hint, by norm_num [hint]⟩
