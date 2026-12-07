import OMAStatements.S_arxiv_2412_13430
import Mathlib

namespace OMA.P_arxiv_2412_13430

open MeasureTheory Set OMA.S_arxiv_2412_13430

theorem mix_second {d : ℕ} (μ ν : Measure (EuclideanSpace ℝ (Fin d)))
    (hμ : HasSecondMoment μ) (hν : HasSecondMoment ν) (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    HasSecondMoment (mix t μ ν) := by
  obtain ⟨h1, h2⟩ := hμ
  obtain ⟨h3, h4⟩ := hν
  refine ⟨⟨?_⟩, ?_⟩
  · simp only [mix, Measure.add_apply, Measure.smul_apply, measure_univ, smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_add ht0 (by linarith)]
    simp
  · simp only [mix]
    rw [lintegral_add_measure, lintegral_smul_measure, lintegral_smul_measure]
    exact ENNReal.add_lt_top.2 ⟨ENNReal.mul_lt_top ENNReal.ofReal_lt_top h2,
      ENNReal.mul_lt_top ENNReal.ofReal_lt_top h4⟩

theorem pair_bound {X : Type*} [MeasurableSpace X] (σ : SignedMeasure X) (g : X → ℝ) (M : ℝ)
    (hg : ∀ x, |g x| ≤ M) :
    |signedIntegral σ g| ≤ M * σ.totalVariation.real univ := by
  have hM : 0 ≤ M ∨ IsEmpty X := by
    by_cases h : Nonempty X
    · obtain ⟨x⟩ := h
      exact Or.inl ((abs_nonneg _).trans (hg x))
    · exact Or.inr (not_nonempty_iff.1 h)
  rw [SignedMeasure.totalVariation_eq_variation]
  have : IsFiniteMeasure σ.variation := by
    rw [← SignedMeasure.totalVariation_eq_variation]; infer_instance
  have h := VectorMeasure.norm_integral_le_of_norm_le_const (μ := σ)
    (B := ContinuousLinearMap.mul ℝ ℝ) (f := g) (C := M)
    (Filter.Eventually.of_forall (fun x => by simpa [Real.norm_eq_abs] using hg x))
  have hB := ContinuousLinearMap.opNorm_mul_le ℝ ℝ
  rcases hM with hM | hM
  · have hv : 0 ≤ σ.variation.real univ := measureReal_nonneg
    calc |signedIntegral σ g| = ‖VectorMeasure.integral σ g (ContinuousLinearMap.mul ℝ ℝ)‖ := by
          rw [Real.norm_eq_abs]; rfl
      _ ≤ M * ‖ContinuousLinearMap.mul ℝ ℝ‖ * σ.variation.real univ := h
      _ ≤ M * 1 * σ.variation.real univ := by gcongr
      _ = M * σ.variation.real univ := by ring
  · have : σ.variation = 0 := Measure.eq_zero_of_isEmpty _
    have h0 : σ.variation.real univ = 0 := by rw [this]; simp
    rw [h0, mul_zero] at h ⊢
    calc |signedIntegral σ g| = ‖VectorMeasure.integral σ g (ContinuousLinearMap.mul ℝ ℝ)‖ := by
          rw [Real.norm_eq_abs]; rfl
      _ ≤ 0 := h

theorem solution_main : type_of% @OMA.S_arxiv_2412_13430.main := by
  intro d f D hbdd hf μ ν hμ hν
  set M := sSup (derivativeNorms D)
  have hle : ∀ ρ, HasSecondMoment ρ → ∀ x, |D ρ x| ≤ M := fun ρ hρ x =>
    le_csSup hbdd ⟨ρ, hρ, x, rfl⟩
  rw [hf μ ν hμ hν]
  have key : ∀ t ∈ Set.uIoc (0 : ℝ) 1, ‖signedIntegral (signedDiff μ ν hμ hν) (D (mix t μ ν))‖ ≤
      M * (signedDiff μ ν hμ hν).totalVariation.real univ := by
    intro t ht
    rw [uIoc_of_le zero_le_one] at ht
    rw [Real.norm_eq_abs]
    exact pair_bound _ _ _ (hle _ (mix_second μ ν hμ hν t ht.1.le ht.2))
  have := intervalIntegral.norm_integral_le_of_norm_le_const key
  rw [Real.norm_eq_abs] at this
  simpa using this

end OMA.P_arxiv_2412_13430

theorem OMA.solution : type_of% @OMA.S_arxiv_2412_13430.main :=
  OMA.P_arxiv_2412_13430.solution_main
