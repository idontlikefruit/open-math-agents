import OMAStatements.S_oeis_a342401
import Mathlib

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a342401.main) := by
  intro h
  have h0 : (0 : ℕ) ∈ {k : ℕ | OMA.S_oeis_a342401.han k ∧ k ≠ 3 ∧ k ≠ 10} := by
    show OMA.S_oeis_a342401.han 0 ∧ (0 : ℕ) ≠ 3 ∧ (0 : ℕ) ≠ 10
    exact ⟨fun m _ hlt => absurd hlt (Nat.not_lt_zero m), by norm_num, by norm_num⟩
  rw [← h] at h0
  have h1 : (1 : ℕ) ≤ 0 ∧ OMA.S_oeis_a342401.rec_ 0 := h0
  exact absurd h1.1 (by norm_num)
