import OMAStatements.S_mo_315142
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_315142.main := by
  intro E I J _ _ _ _ even odd w σ τ ne no _ _ he ho
  intro ρ
  have h1 : ∀ i, w (even i) = even (σ i) - (2 : ℚ) • (if ne i then even (σ i) else 0) := by
    intro i
    rw [he i]
    split_ifs
    · module
    · module
  have h2 : ∀ j, w (odd j) = odd (τ j) - (2 : ℚ) • (if no j then odd (τ j) else 0) := by
    intro j
    rw [ho j]
    split_ifs
    · module
    · module
  have e1 : ∑ i, even (σ i) = ∑ i, even i := Equiv.sum_comp σ even
  have e2 : ∑ j, odd (τ j) = ∑ j, odd j := Equiv.sum_comp τ odd
  show w ((1 / 2 : ℚ) • ((∑ i, even i) - ∑ j, odd j)) =
    (1 / 2 : ℚ) • ((∑ i, even i) - ∑ j, odd j) + (∑ j, if no j then odd (τ j) else 0) -
      (∑ i, if ne i then even (σ i) else 0)
  rw [map_smul, map_sub, map_sum, map_sum]
  simp only [h1, h2, Finset.sum_sub_distrib, ← Finset.smul_sum, e1, e2]
  module
