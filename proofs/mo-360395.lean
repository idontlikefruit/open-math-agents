import OMAStatements.S_mo_360395
import Mathlib

open Set MeasureTheory Filter Topology OMA.S_mo_360395 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_360395.main) := by
  intro h
  let u : ℝ × ℝ → ℝ := fun p => if 0 < p.2 then 1 else 0
  have hum : Measurable u :=
    Measurable.ite (measurableSet_lt measurable_const measurable_snd) measurable_const
      measurable_const
  have hslit_fin : volume slit < ⊤ := by
    have hb : Bornology.IsBounded slit := by
      refine (Metric.isBounded_closedBall (x := (0 : ℝ × ℝ)) (r := 1)).subset ?_
      intro p hp
      have h1 : p.1 ^ 2 + p.2 ^ 2 < 1 := hp.1
      rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def, max_le_iff, Real.norm_eq_abs,
        Real.norm_eq_abs]
      constructor
      · rw [abs_le]; constructor <;> nlinarith [sq_nonneg p.2]
      · rw [abs_le]; constructor <;> nlinarith [sq_nonneg p.1]
    exact hb.measure_lt_top
  have hH1 : H1 slit u := by
    haveI : IsFiniteMeasure (volume.restrict slit) := isFiniteMeasure_restrict.2 hslit_fin.ne
    refine ⟨?_, 0, 0, MemLp.zero, MemLp.zero, ?_, ?_⟩
    · refine MemLp.of_bound hum.aestronglyMeasurable 1 (Eventually.of_forall fun p => ?_)
      simp only [u]
      split_ifs <;> norm_num
    · refine Eventually.of_forall fun y => ⟨fun _ => if 0 < y then (1 : ℝ) else 0,
        Eventually.of_forall fun _ => rfl, continuousOn_const, fun a b _ _ => ⟨by simp, by simp⟩⟩
    · refine Eventually.of_forall fun x => ⟨fun y => u (x, y), Eventually.of_forall fun _ => rfl,
        ?_, fun a b hab hsub => ⟨by simp, ?_⟩⟩
      · intro y0 hy0
        have hy0' : y0 ≠ 0 := hy0.2
        apply ContinuousAt.continuousWithinAt
        rcases lt_or_gt_of_ne hy0' with hneg | hpos
        · have : (fun y => u (x, y)) =ᶠ[𝓝 y0] fun _ => (0 : ℝ) := by
            filter_upwards [Iio_mem_nhds hneg] with y hy
            simp only [u]; rw [if_neg (not_lt.2 (le_of_lt (show y < 0 from hy)))]
          exact continuousAt_const.congr this.symm
        · have : (fun y => u (x, y)) =ᶠ[𝓝 y0] fun _ => (1 : ℝ) := by
            filter_upwards [Ioi_mem_nhds hpos] with y hy
            simp only [u]; rw [if_pos (show 0 < y from hy)]
          exact continuousAt_const.congr this.symm
      · have ha : a ∈ Icc a b := ⟨le_rfl, hab⟩
        have hb : b ∈ Icc a b := ⟨hab, le_rfl⟩
        have ha0 : a ≠ 0 := (hsub ha).2
        have hb0 : b ≠ 0 := (hsub hb).2
        simp only [Pi.zero_apply, intervalIntegral.integral_zero, u]
        rcases lt_or_gt_of_ne ha0 with ha' | ha'
        · rcases lt_or_gt_of_ne hb0 with hb' | hb'
          · rw [if_neg (by linarith), if_neg (by linarith)]; ring
          · exfalso
            have : (0 : ℝ) ∈ Icc a b := ⟨ha'.le, hb'.le⟩
            exact (hsub this).2 rfl
        · rw [if_pos (by linarith), if_pos ha']; ring
  obtain ⟨v, ⟨_, gx, gy, _, _, _, hvert⟩, heq⟩ := h u hH1
  -- pick a good vertical line with |x| < 1/2
  have hI : volume (Ioo (-(1 / 2) : ℝ) (1 / 2)) ≠ 0 := by
    rw [Real.volume_Ioo]; norm_num
  haveI : (ae (volume.restrict (Ioo (-(1 / 2) : ℝ) (1 / 2)))).NeBot := by
    rw [ae_neBot]; intro h0; rw [Measure.restrict_eq_zero] at h0; exact hI h0
  obtain ⟨x, hxI, hx⟩ :=
    ((ae_restrict_mem (μ := volume) (measurableSet_Ioo (a := (-(1 / 2) : ℝ)) (b := 1 / 2))).and
      (ae_restrict_of_ae hvert)).exists
  obtain ⟨w, hw_ae, hw_cont, _⟩ := hx
  set T : Set ℝ := {y | (x, y) ∈ disk} with hT
  have hx2 : x ^ 2 < 1 / 4 := by
    obtain ⟨h1, h2⟩ := hxI; nlinarith
  have hTopen : IsOpen T := by
    have : T = {y : ℝ | x ^ 2 + y ^ 2 < 1} := rfl
    rw [this]
    exact isOpen_lt (by fun_prop) continuous_const
  have hJT : ∀ y ∈ Ioo (-(1 / 2) : ℝ) (1 / 2), y ∈ T := by
    intro y hy
    show x ^ 2 + y ^ 2 < 1
    have := hy.1; have := hy.2; nlinarith
  have h0T : (0 : ℝ) ∈ T := hJT 0 ⟨by norm_num, by norm_num⟩
  have hwc0 : ContinuousAt w 0 := hw_cont.continuousAt (hTopen.mem_nhds h0T)
  -- w = 1 on (0, 1/2) and w = 0 on (-1/2, 0)
  have side : ∀ (U : Set ℝ) (c : ℝ), IsOpen U → U ⊆ Ioo (-(1 / 2) : ℝ) (1 / 2) →
      (∀ y ∈ U, y ≠ 0 ∧ u (x, y) = c) → EqOn w (fun _ => c) U := by
    intro U c hU hUsub hval
    have hUT : U ⊆ T := fun y hy => hJT y (hUsub hy)
    have h1 : ∀ᵐ y ∂volume.restrict U, v (x, y) = w y :=
      ae_restrict_of_ae_restrict_of_subset hUT hw_ae
    have h2 : w =ᵐ[volume.restrict U] fun _ => c := by
      filter_upwards [h1, ae_restrict_mem hU.measurableSet] with y hy hyU
      rw [← hy, heq ⟨hUT hyU, (hval y hyU).1⟩]
      exact (hval y hyU).2
    exact Measure.eqOn_open_of_ae_eq h2 hU (hw_cont.mono hUT) continuousOn_const
  have hpos := side (Ioo 0 (1 / 2)) 1 isOpen_Ioo
    (fun y hy => ⟨by linarith [hy.1], by linarith [hy.2]⟩)
    (fun y hy => ⟨hy.1.ne', by simp only [u]; rw [if_pos hy.1]⟩)
  have hneg := side (Ioo (-(1 / 2)) 0) 0 isOpen_Ioo
    (fun y hy => ⟨by linarith [hy.1], by linarith [hy.2]⟩)
    (fun y hy => ⟨hy.2.ne, by simp only [u]; rw [if_neg (not_lt.2 hy.2.le)]⟩)
  have t1 : Tendsto w (𝓝[>] 0) (𝓝 1) := by
    have : w =ᶠ[𝓝[>] 0] fun _ => (1 : ℝ) := by
      filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 2 by norm_num)] with y hy
      exact hpos hy
    exact tendsto_const_nhds.congr' this.symm
  have t0 : Tendsto w (𝓝[<] 0) (𝓝 0) := by
    have : w =ᶠ[𝓝[<] 0] fun _ => (0 : ℝ) := by
      filter_upwards [Ioo_mem_nhdsLT (show -(1 / 2) < (0 : ℝ) by norm_num)] with y hy
      exact hneg hy
    exact tendsto_const_nhds.congr' this.symm
  have e1 : w 0 = 1 := tendsto_nhds_unique (hwc0.tendsto.mono_left nhdsWithin_le_nhds) t1
  have e0 : w 0 = 0 := tendsto_nhds_unique (hwc0.tendsto.mono_left nhdsWithin_le_nhds) t0
  rw [e1] at e0
  exact one_ne_zero e0
