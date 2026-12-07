import OMAStatements.S_mo_427978
import Mathlib
open Set in
theorem OMA.solution : type_of% @OMA.S_mo_427978.main := by
  intro k f c hf hm hc hlo hhi
  have hex : ∀ i, ∃ a ∈ Icc (0:ℝ) 1, f a = c i := by
    intro i
    exact intermediate_value_Icc zero_le_one hf ⟨(hlo i).le, (hhi i).le⟩
  choose a ha hfa using hex
  refine ⟨a, fun i => ⟨ha i, hfa i⟩, ?_⟩
  intro i j hij
  by_contra hle
  push Not at hle
  have h := hm (ha j) (ha i) hle
  rw [hfa, hfa] at h
  exact absurd (hc hij) (not_lt.mpr h)
