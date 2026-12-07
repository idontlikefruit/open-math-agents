import OMAStatements.S_mo_453356
import Mathlib
theorem OMA.solution : type_of% @OMA.S_mo_453356.main := by
  intro a b h
  rcases h with h | h
  · exact ⟨0, a⁻¹, by rw [mul_inv_cancel₀ h, mul_zero, sub_zero]⟩
  · exact ⟨-b⁻¹, 0, by rw [mul_zero, zero_sub, mul_neg, neg_neg, mul_inv_cancel₀ h]⟩
