import OMAStatements.S_mo_115538

open OMA.S_mo_115538
open MeasureTheory ProbabilityTheory

namespace OMA.P_mo_115538

lemma conc {Ω : Type} {m : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] [StandardBorelSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (hm : m ≤ mΩ) {s : Set Ω}
    (hs : MeasurableSet[m] s) :
    ∀ᵐ ω ∂P, ω ∉ s → condExpKernel P m ω s = 0 := by
  have h1 := condExpKernel_ae_eq_condExp (μ := P) hm (hm s hs)
  have h2 : P[s.indicator (fun _ => (1:ℝ)) | m] = s.indicator (fun _ => (1:ℝ)) := by
    refine condExp_of_stronglyMeasurable hm ?_ ?_
    · exact (stronglyMeasurable_const).indicator hs
    · exact (integrable_const (1:ℝ)).indicator (hm s hs)
  filter_upwards [h1] with ω hω hns
  have h3 : (condExpKernel P m ω).real s = 0 :=
    hω.trans (by rw [h2]; simp [hns])
  exact (measureReal_eq_zero_iff (measure_ne_top _ _)).1 h3

lemma aux {Ω E : Type} {m : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] [StandardBorelSpace Ω]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
    (P : Measure Ω) [IsProbabilityMeasure P] (hm : m ≤ mΩ)
    (H D : ℝ × Ω → E) (M : Ω → ℝ) (hH : Measurable H) (hD : Measurable D)
    (hM : Integrable M P)
    (hderiv : ∀ t ω, HasDerivAt (fun s => H (s, ω)) (D (t, ω)) t)
    (hbound : ∀ t ω, ‖H (t, ω)‖ ≤ M ω ∧ ‖D (t, ω)‖ ≤ M ω) :
    (∀ t, (fun ω => ∫ y, H (t, y) ∂condExpKernel P m ω) =ᵐ[P] P[fun ω => H (t, ω) | m]) ∧
    (∀ t, (fun ω => ∫ y, D (t, y) ∂condExpKernel P m ω) =ᵐ[P] P[fun ω => D (t, ω) | m]) ∧
    (∀ᵐ ω ∂P, ∀ t, HasDerivAt (fun t => ∫ y, H (t, y) ∂condExpKernel P m ω)
      (∫ y, D (t, y) ∂condExpKernel P m ω) t) ∧
    ∀ u : Ω → ℝ, Measurable[m, borel ℝ] u →
      (fun ω => ∫ y, D (u ω, y) ∂condExpKernel P m ω) =ᵐ[P] P[fun ω => D (u ω, ω) | m] := by
  have hHt : ∀ t, Measurable (fun ω => H (t, ω)) :=
    fun t => hH.comp (measurable_const.prodMk measurable_id)
  have hDt : ∀ t, Measurable (fun ω => D (t, ω)) :=
    fun t => hD.comp (measurable_const.prodMk measurable_id)
  have hHint : ∀ t, Integrable (fun ω => H (t, ω)) P := fun t =>
    hM.mono' (hHt t).aestronglyMeasurable (Filter.Eventually.of_forall fun ω => (hbound t ω).1)
  have hDint : ∀ t, Integrable (fun ω => D (t, ω)) P := fun t =>
    hM.mono' (hDt t).aestronglyMeasurable (Filter.Eventually.of_forall fun ω => (hbound t ω).2)
  refine ⟨fun t => (condExp_ae_eq_integral_condExpKernel hm (hHint t)).symm,
    fun t => (condExp_ae_eq_integral_condExpKernel hm (hDint t)).symm, ?_, ?_⟩
  · filter_upwards [hM.condExpKernel_ae (m := m)] with ω hω t
    have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (μ := condExpKernel P m ω) (F := fun s y => H (s, y)) (F' := fun s y => D (s, y))
      (x₀ := t) (s := Set.univ) (bound := M) Filter.univ_mem
      (Filter.Eventually.of_forall fun s => (hHt s).aestronglyMeasurable)
      (hω.mono' (hHt t).aestronglyMeasurable
        (Filter.Eventually.of_forall fun y => (hbound t y).1))
      (hDt t).aestronglyMeasurable
      (Filter.Eventually.of_forall fun y s _ => (hbound s y).2)
      hω
      (Filter.Eventually.of_forall fun y s _ => hderiv s y)
    exact key.2
  · intro u hu
    have hu' : Measurable u := fun t ht => hm _ (hu ht)
    have hDu : Measurable (fun ω => D (u ω, ω)) := hD.comp (hu'.prodMk measurable_id)
    have hDuint : Integrable (fun ω => D (u ω, ω)) P :=
      hM.mono' hDu.aestronglyMeasurable
        (Filter.Eventually.of_forall fun ω => (hbound (u ω) ω).2)
    have hA : ∀ q : ℚ, ∀ᵐ ω ∂P, ω ∉ u ⁻¹' Set.Iio (q:ℝ) →
        condExpKernel P m ω (u ⁻¹' Set.Iio (q:ℝ)) = 0 :=
      fun q => conc P hm (hu measurableSet_Iio)
    have hB : ∀ q : ℚ, ∀ᵐ ω ∂P, ω ∉ u ⁻¹' Set.Ioi (q:ℝ) →
        condExpKernel P m ω (u ⁻¹' Set.Ioi (q:ℝ)) = 0 :=
      fun q => conc P hm (hu measurableSet_Ioi)
    rw [← ae_all_iff] at hA hB
    filter_upwards [condExp_ae_eq_integral_condExpKernel hm hDuint, hA, hB] with ω h1 h2 h3
    rw [h1]
    show ∫ y, D (u ω, y) ∂condExpKernel P m ω = ∫ y, D (u y, y) ∂condExpKernel P m ω
    apply integral_congr_ae
    have hall : ∀ᵐ y ∂condExpKernel P m ω, ∀ q : ℚ,
        (ω ∉ u ⁻¹' Set.Iio (q:ℝ) → y ∉ u ⁻¹' Set.Iio (q:ℝ)) ∧
        (ω ∉ u ⁻¹' Set.Ioi (q:ℝ) → y ∉ u ⁻¹' Set.Ioi (q:ℝ)) := by
      rw [ae_all_iff]
      intro q
      have a1 : ∀ᵐ y ∂condExpKernel P m ω,
          ω ∉ u ⁻¹' Set.Iio (q:ℝ) → y ∉ u ⁻¹' Set.Iio (q:ℝ) := by
        by_cases h : ω ∉ u ⁻¹' Set.Iio (q:ℝ)
        · filter_upwards [measure_eq_zero_iff_ae_notMem.1 (h2 q h)] with y hy _ using hy
        · exact Filter.Eventually.of_forall fun y hy => absurd hy h
      have a2 : ∀ᵐ y ∂condExpKernel P m ω,
          ω ∉ u ⁻¹' Set.Ioi (q:ℝ) → y ∉ u ⁻¹' Set.Ioi (q:ℝ) := by
        by_cases h : ω ∉ u ⁻¹' Set.Ioi (q:ℝ)
        · filter_upwards [measure_eq_zero_iff_ae_notMem.1 (h3 q h)] with y hy _ using hy
        · exact Filter.Eventually.of_forall fun y hy => absurd hy h
      filter_upwards [a1, a2] with y b1 b2 using ⟨b1, b2⟩
    filter_upwards [hall] with y hy
    have huy : u y = u ω := by
      apply le_antisymm
      · by_contra hlt
        push_neg at hlt
        obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn hlt
        exact (hy q).2 (by simp [hq1.le]) (by simpa using hq2)
      · by_contra hlt
        push_neg at hlt
        obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn hlt
        exact (hy q).1 (by simp [hq2.le]) (by simpa using hq1)
    simp only [huy]

end OMA.P_mo_115538

theorem OMA.solution : type_of% @OMA.S_mo_115538.main := by
  intro Ω E mΩ _ _ _ _ _ _ _ _ P _ m
  intro hm H D M hH hD hM hderiv hbound
  exact OMA.P_mo_115538.aux (m := m) (mΩ := mΩ) P hm H D M hH hD hM hderiv hbound
