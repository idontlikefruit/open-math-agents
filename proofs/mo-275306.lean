import OMAStatements.S_mo_275306
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_275306.main := by
  intro a N ha0 ha1 hN
  have h1 : ∫ x in (0:ℝ)..N, x ^ (-a) = N ^ (1 - a) / (1 - a) := by
    rw [integral_rpow (Or.inl (by linarith))]
    have : -a + 1 = 1 - a := by ring
    rw [this, Real.zero_rpow (by linarith)]
    ring
  have h2 : ∫ x in (0:ℝ)..N, x ^ (1 - a) = N ^ (2 - a) / (2 - a) := by
    rw [integral_rpow (Or.inl (by linarith))]
    have : 1 - a + 1 = 2 - a := by ring
    rw [this, Real.zero_rpow (by linarith)]
    ring
  rw [h1, h2]
  have h3 : N ^ (2 - a) = N * N ^ (1 - a) := by
    rw [show (2 - a) = 1 + (1 - a) by ring, Real.rpow_add hN, Real.rpow_one]
  rw [h3]
  have : (1 - a) ≠ 0 := by linarith
  have : (2 - a) ≠ 0 := by linarith
  field_simp
  ring
