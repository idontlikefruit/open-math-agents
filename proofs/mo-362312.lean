import OMAStatements.S_mo_362312

open Set Filter
open scoped Topology Interval

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_362312.main) := by
  intro h
  have hv : Continuous (fun x : ℝ => 1 + |x|) := continuous_const.add continuous_abs
  have hv12 : ContinuousOn (fun r : ℝ => 1 + r) (Ici 0) :=
    (continuous_const.add continuous_id).continuousOn
  have hm12 : MonotoneOn (fun r : ℝ => 1 + r) (Ici 0) :=
    fun _ _ _ _ hab => by linarith
  have hge1 : ∀ a ≥ (0 : ℝ), 1 ≤ 1 + a ∧ 1 ≤ 1 + a :=
    fun _ ha => ⟨by linarith, by linarith⟩
  have hvb : ∀ x : ℝ, 1 + ‖x‖ ≤ 1 + |x| ∧ 1 + |x| ≤ 1 + ‖x‖ :=
    fun x => by rw [Real.norm_eq_abs]; exact ⟨le_rfl, le_rfl⟩
  have htend : Tendsto (fun r : ℝ => 1 + r) atTop atTop :=
    Filter.tendsto_atTop_atTop.mpr fun b => ⟨b, fun a ha => by linarith⟩
  have hpoly : ∀ a > (0 : ℝ), a * (1 + a) ≤ (1 : ℝ) * (1 + a) ^ (2 : ℝ) := by
    intro a ha
    rw [Real.rpow_two]
    nlinarith
  have hlip : ∀ (c c' : ℝ → ℝ), ContinuousOn c (Icc 0 1) → ContinuousOn c' (Icc 0 1) →
      (∀ t ∈ Ioo 0 1, HasDerivAt c (c' t) t) →
      |c 1 - c 0| ≤ ∫ t in (0 : ℝ)..1, (1 + |c t|) * ‖c' t‖ := by
    intro c c' hc hc' hd
    have hint1 : IntervalIntegrable c' MeasureTheory.volume 0 1 :=
      hc'.intervalIntegrable_of_Icc (by norm_num)
    have hftc : ∫ t in (0 : ℝ)..1, c' t = c 1 - c 0 :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (by norm_num) hc hd hint1
    have hle1 : |c 1 - c 0| ≤ ∫ t in (0 : ℝ)..1, ‖c' t‖ := by
      rw [← hftc, ← Real.norm_eq_abs]
      exact intervalIntegral.norm_integral_le_integral_norm (by norm_num)
    have hle2 : ∫ t in (0 : ℝ)..1, ‖c' t‖ ≤ ∫ t in (0 : ℝ)..1, (1 + |c t|) * ‖c' t‖ := by
      apply intervalIntegral.integral_mono_on (by norm_num)
      · exact hc'.norm.intervalIntegrable_of_Icc (by norm_num)
      · exact ((continuousOn_const.add hc.abs).mul hc'.norm).intervalIntegrable_of_Icc (by norm_num)
      · intro t _
        nlinarith [abs_nonneg (c t), norm_nonneg (c' t)]
    exact hle1.trans hle2
  have h0 := h ℝ (fun x => 1 + |x|) (fun r => 1 + r) (fun r => 1 + r) 1 2 2 0 (fun x => x)
    hv hv12 hv12 hm12 hm12 hge1 hvb htend (by norm_num) (by norm_num) hpoly
    (by norm_num) (by norm_num) differentiable_id rfl hlip 0
  have hf : fderiv ℝ (fun x : ℝ => x) 0 = ContinuousLinearMap.id ℝ ℝ := fderiv_id
  rw [hf, ContinuousLinearMap.norm_id] at h0
  norm_num at h0
