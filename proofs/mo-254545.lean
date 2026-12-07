import OMAStatements.S_mo_254545
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_254545.main := by
  intro a τ ξ ha
  refine ⟨fun h => ?_, by ring⟩
  have h1 : τ ^ 2 = 0 := by
    nlinarith [sq_nonneg τ, sq_nonneg ξ, mul_nonneg (neg_nonneg.mpr ha.le) (sq_nonneg ξ)]
  have h2 : ξ ^ 2 = 0 := by
    nlinarith [sq_nonneg τ, sq_nonneg ξ, mul_pos_of_neg_of_neg ha ha]
  exact ⟨by simpa using h1, by simpa using h2⟩
