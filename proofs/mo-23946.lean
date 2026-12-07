import OMAStatements.S_mo_23946
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_23946.main := by
  intro x
  rw [Real.sin_eq_zero_iff]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  constructor
  · rintro ⟨n, hn⟩
    refine ⟨n, ?_⟩
    have : ((n : ℝ) - x) * Real.pi = 0 := by linarith
    rcases mul_eq_zero.mp this with h | h
    · linarith
    · exact absurd h hpi
  · rintro ⟨n, hn⟩
    exact ⟨n, by rw [hn]; ring⟩
