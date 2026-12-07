import OMAStatements.S_oeis_a340063
import Mathlib

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a340063.main) := by
  intro h
  obtain ⟨a, hA, _, hr⟩ := h
  have h1 : a 1 = 1 := by
    obtain ⟨_, _, h1, _⟩ := hA
    exact h1
  have hmem : a 1 ∈ Set.range a := ⟨1, rfl⟩
  rw [hr, h1] at hmem
  exact absurd (Set.mem_Ioi.mp hmem) (lt_irrefl 1)
