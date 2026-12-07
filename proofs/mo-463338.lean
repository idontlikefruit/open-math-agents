import OMAStatements.S_mo_463338
import Mathlib
theorem OMA.solution : type_of% @OMA.S_mo_463338.main := by
  intro n d hnd v
  have hW : Submodule.span ℝ (Set.range v) ≠ ⊤ := by
    intro h
    have h1 := finrank_range_le_card (R := ℝ) v
    unfold Set.finrank at h1
    rw [h, finrank_top, Module.finrank_fin_fun] at h1
    simp only [Fintype.card_fin] at h1
    omega
  have key : ∀ T : Set (Fin d → ℝ), T ⊆ (Submodule.span ℝ (Set.range v) : Set (Fin d → ℝ)) →
      interior T = ∅ ∧ MeasureTheory.volume T = 0 := by
    intro T hT
    have h0 : MeasureTheory.volume T = 0 :=
      MeasureTheory.measure_mono_null hT (MeasureTheory.Measure.addHaar_submodule _ _ hW)
    refine ⟨?_, h0⟩
    have hi : MeasureTheory.volume (interior T) = 0 := MeasureTheory.measure_mono_null interior_subset h0
    exact (isOpen_interior.measure_eq_zero_iff MeasureTheory.volume).mp hi
  apply key
  rintro x ⟨-, c, -, rfl⟩
  exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
