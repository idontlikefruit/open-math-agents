import OMAStatements.S_mo_324703
import Mathlib

open MeasureTheory in
open scoped ENNReal in
theorem OMA.solution : type_of% @OMA.S_mo_324703.main := by
  classical
  intro X Y _ _ _ _ n m _ _ x y γ
  set A := OMA.S_mo_324703.sampleValues x with hA
  set B := OMA.S_mo_324703.sampleValues y with hB
  have L1 : ∀ w : X × Y → ℝ≥0∞, (∑ z ∈ A ×ˢ B, w z • Measure.dirac z).map Prod.fst =
      ∑ z ∈ A ×ˢ B, w z • Measure.dirac z.1 := by
    intro w; ext s hs
    rw [Measure.map_apply measurable_fst hs]
    simp only [Measure.coe_finset_sum, Finset.sum_apply, Measure.smul_apply, smul_eq_mul,
      Measure.dirac_apply' _ (measurable_fst hs), Measure.dirac_apply' _ hs, Set.indicator_apply,
      Set.mem_preimage, Pi.one_apply]
  have L2 : ∀ w : X × Y → ℝ≥0∞, (∑ z ∈ A ×ˢ B, w z • Measure.dirac z).map Prod.snd =
      ∑ z ∈ A ×ˢ B, w z • Measure.dirac z.2 := by
    intro w; ext s hs
    rw [Measure.map_apply measurable_snd hs]
    simp only [Measure.coe_finset_sum, Finset.sum_apply, Measure.smul_apply, smul_eq_mul,
      Measure.dirac_apply' _ (measurable_snd hs), Measure.dirac_apply' _ hs, Set.indicator_apply,
      Set.mem_preimage, Pi.one_apply]
  constructor
  · rintro ⟨h1, h2⟩
    have Z1 : γ (Prod.fst ⁻¹' (↑A : Set X)ᶜ) = 0 := by
      have hm : MeasurableSet ((↑A : Set X)ᶜ) := (A.finite_toSet.measurableSet).compl
      rw [← Measure.map_apply measurable_fst hm, h1]
      unfold OMA.S_mo_324703.empirical
      simp only [Measure.smul_apply, Measure.coe_finset_sum, Finset.sum_apply, smul_eq_mul,
        Measure.dirac_apply' _ hm]
      apply mul_eq_zero_of_right
      apply Finset.sum_eq_zero
      intro i _
      have : x i ∈ A := by
        rw [hA]; unfold OMA.S_mo_324703.sampleValues
        exact Finset.mem_image.2 ⟨i, Finset.mem_univ _, rfl⟩
      simp [this]
    have Z2 : γ (Prod.snd ⁻¹' (↑B : Set Y)ᶜ) = 0 := by
      have hm : MeasurableSet ((↑B : Set Y)ᶜ) := (B.finite_toSet.measurableSet).compl
      rw [← Measure.map_apply measurable_snd hm, h2]
      unfold OMA.S_mo_324703.empirical
      simp only [Measure.smul_apply, Measure.coe_finset_sum, Finset.sum_apply, smul_eq_mul,
        Measure.dirac_apply' _ hm]
      apply mul_eq_zero_of_right
      apply Finset.sum_eq_zero
      intro i _
      have : y i ∈ B := by
        rw [hB]; unfold OMA.S_mo_324703.sampleValues
        exact Finset.mem_image.2 ⟨i, Finset.mem_univ _, rfl⟩
      simp [this]
    have hc : γ ((↑(A ×ˢ B) : Set (X × Y))ᶜ) = 0 := by
      apply measure_mono_null _ (measure_union_null Z1 Z2)
      intro z hz
      simp only [Finset.coe_product, Set.mem_compl_iff, Set.mem_prod, not_and_or] at hz
      rcases hz with hz | hz
      · exact Or.inl hz
      · exact Or.inr hz
    have hγ : γ = ∑ z ∈ A ×ˢ B, γ {z} • Measure.dirac z := by
      ext s hs
      rw [← measure_inter_conull hc]
      rw [show s ∩ ↑(A ×ˢ B) = ↑((A ×ˢ B).filter (· ∈ s)) by ext; simp; tauto]
      rw [← MeasureTheory.sum_measure_singleton]
      simp only [Measure.coe_finset_sum, Finset.sum_apply, Measure.smul_apply, smul_eq_mul,
        Measure.dirac_apply' _ hs, Set.indicator_apply, Pi.one_apply, Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro z _
      split_ifs <;> simp
    refine ⟨fun z => γ {z}, hγ, ?_, ?_⟩
    · rw [← L1, ← hγ, h1]
    · rw [← L2, ← hγ, h2]
  · rintro ⟨w, hw, h1, h2⟩
    rw [hw, L1, L2]; exact ⟨h1, h2⟩
