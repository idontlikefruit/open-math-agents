import OMAStatements.S_mo_403021
import Mathlib
theorem OMA.solution : type_of% @OMA.S_mo_403021.main := by
  intro Ω _ μ f g C hf hg
  have hall : ∀ᵐ x ∂μ, ∀ n, |f n x| ≤ C := MeasureTheory.ae_all_iff.mpr hf
  filter_upwards [hall, hg] with x h1 h2
  exact le_of_tendsto h2.abs (Filter.Eventually.of_forall h1)
