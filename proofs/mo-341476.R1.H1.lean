import OMAReductions.R_mo_341476_R1

/-!
Proof of `mo-341476.R1.H1`: for every smooth compactly supported test function `f` on `ℝ³`,
`core f x` is integrable for every `x`, and `reg n f` is continuous (hence `AEStronglyMeasurable`)
for every `n`.
-/

open MeasureTheory Metric Filter
open scoped Topology ENNReal

private abbrev E3 := OMA.S_mo_341476.E

private lemma volume_closedBall_scale (r : ℝ) (hr : 0 ≤ r) :
    volume (closedBall (0 : E3) r) = ENNReal.ofReal (r ^ 3) * volume (ball (0 : E3) 1) := by
  have hfin : Module.finrank ℝ E3 = 3 := by
    simp [E3, OMA.S_mo_341476.E]
  have h1 := Measure.addHaar_closedBall (μ := (volume : Measure E3)) (0 : E3) hr
  rw [hfin] at h1
  exact h1

private lemma integrableOn_inv_norm_closedBall (R : ℝ) (hR : 0 < R) :
    IntegrableOn (fun z : E3 => ‖z‖⁻¹) (closedBall (0 : E3) R) volume := by
  have hmeas : AEStronglyMeasurable (fun z : E3 => ‖z‖⁻¹) (volume.restrict (closedBall (0 : E3) R)) :=
    (continuous_norm.measurable.inv).aestronglyMeasurable
  refine ⟨hmeas, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun z => inv_nonneg.mpr (norm_nonneg z))]
  let S : ℕ → Set E3 := fun k => closedBall (0 : E3) (R / 2 ^ k) \ closedBall (0 : E3) (R / 2 ^ (k + 1))
  have hsub : closedBall (0 : E3) R \ ({0} : Set E3) ⊆ ⋃ k : ℕ, S k := by
    intro z hz
    have hzR : ‖z‖ ≤ R := by simpa [mem_closedBall, dist_zero_right] using hz.1
    have hz0 : z ≠ 0 := by simpa using hz.2
    have hpos : 0 < ‖z‖ := norm_pos_iff.mpr hz0
    have hex : ∃ k : ℕ, R / 2 ^ (k + 1) < ‖z‖ := by
      have hlim : Tendsto (fun k : ℕ => R / (2 : ℝ) ^ (k + 1)) atTop (𝓝 0) := by
        have h2 : Tendsto (fun k : ℕ => (2 : ℝ) ^ (k + 1)) atTop atTop :=
          (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)).comp
            (tendsto_add_atTop_nat 1)
        exact tendsto_const_nhds.div_atTop h2
      exact (hlim.eventually (gt_mem_nhds hpos)).exists
    classical
    let k := Nat.find hex
    have hk : R / 2 ^ (k + 1) < ‖z‖ := Nat.find_spec hex
    have hkle : ‖z‖ ≤ R / 2 ^ k := by
      cases hk_eq : k with
      | zero => simpa using hzR
      | succ m =>
        have hmin := Nat.find_min hex (show m < Nat.find hex by change m < k; omega)
        exact le_of_not_gt hmin
    refine Set.mem_iUnion.mpr ⟨k, ?_, ?_⟩
    · simpa [mem_closedBall, dist_zero_right] using hkle
    · simpa [mem_closedBall, dist_zero_right] using not_le_of_gt hk
  have hzero : volume ({0} : Set E3) = 0 := by simp
  have hle0 : ∫⁻ z in closedBall (0 : E3) R, ENNReal.ofReal ‖z‖⁻¹ ≤
      ∫⁻ z in closedBall (0 : E3) R \ ({0} : Set E3), ENNReal.ofReal ‖z‖⁻¹ := by
    have hcov : closedBall (0 : E3) R ⊆ ({0} : Set E3) ∪ (closedBall (0 : E3) R \ ({0} : Set E3)) := by
      intro z hz
      by_cases h0 : z = 0
      · exact Or.inl h0
      · exact Or.inr ⟨hz, h0⟩
    calc ∫⁻ z in closedBall (0 : E3) R, ENNReal.ofReal ‖z‖⁻¹
        ≤ ∫⁻ z in ({0} : Set E3) ∪ (closedBall (0 : E3) R \ ({0} : Set E3)), ENNReal.ofReal ‖z‖⁻¹ :=
          lintegral_mono_set hcov
      _ ≤ (∫⁻ z in ({0} : Set E3), ENNReal.ofReal ‖z‖⁻¹) +
            ∫⁻ z in closedBall (0 : E3) R \ ({0} : Set E3), ENNReal.ofReal ‖z‖⁻¹ :=
          lintegral_union_le _ _ _
      _ = ∫⁻ z in closedBall (0 : E3) R \ ({0} : Set E3), ENNReal.ofReal ‖z‖⁻¹ := by
          rw [setLIntegral_measure_zero _ _ hzero, zero_add]
  have hle1 : ∫⁻ z in closedBall (0 : E3) R, ENNReal.ofReal ‖z‖⁻¹ ≤
      ∑' k : ℕ, ∫⁻ z in S k, ENNReal.ofReal ‖z‖⁻¹ :=
    hle0.trans ((lintegral_mono_set hsub).trans (lintegral_iUnion_le S _))
  have hterm : ∀ k : ℕ, ∫⁻ z in S k, ENNReal.ofReal ‖z‖⁻¹ ≤
      ENNReal.ofReal (2 * R ^ 2) * volume (ball (0 : E3) 1) * (ENNReal.ofReal (1 / 4 : ℝ)) ^ k := by
    intro k
    have hbound : ∀ z ∈ S k, ENNReal.ofReal ‖z‖⁻¹ ≤ ENNReal.ofReal (2 ^ (k + 1) / R) := by
      intro z hz
      apply ENNReal.ofReal_le_ofReal
      have hgt : R / 2 ^ (k + 1) < ‖z‖ := by
        simpa [S, mem_closedBall, dist_zero_right] using hz.2
      have hpos : 0 < R / 2 ^ (k + 1) := by positivity
      have hinv := inv_le_inv₀ (lt_trans hpos hgt) hpos |>.mpr (le_of_lt hgt)
      simpa [inv_div] using hinv
    have h1 := setLIntegral_mono' (μ := volume) (measurableSet_closedBall.diff measurableSet_closedBall) hbound
    rw [setLIntegral_const] at h1
    have hvol : volume (S k) ≤ ENNReal.ofReal ((R / 2 ^ k) ^ 3) * volume (ball (0 : E3) 1) := by
      calc volume (S k) ≤ volume (closedBall (0 : E3) (R / 2 ^ k)) :=
            measure_mono Set.sdiff_subset
        _ = ENNReal.ofReal ((R / 2 ^ k) ^ 3) * volume (ball (0 : E3) 1) :=
            volume_closedBall_scale (R / 2 ^ k) (by positivity)
    have hmul : ENNReal.ofReal (2 ^ (k + 1) / R) * ENNReal.ofReal ((R / 2 ^ k) ^ 3) =
        ENNReal.ofReal (2 * R ^ 2) * (ENNReal.ofReal (1 / 4 : ℝ)) ^ k := by
      rw [← ENNReal.ofReal_pow (by positivity : (0 : ℝ) ≤ 1 / 4),
        ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      have hRne : R ≠ 0 := ne_of_gt hR
      have hpow : (1 / 4 : ℝ) ^ k * (2 : ℝ) ^ (k * 3) = (2 : ℝ) ^ k := by
        rw [show (1 / 4 : ℝ) = ((2 : ℝ) ^ 2)⁻¹ by norm_num, inv_pow, ← pow_mul,
          show k * 3 = 2 * k + k by omega, pow_add]
        field_simp
      field_simp [hRne]
      rw [pow_succ, ← pow_mul]
      linear_combination -2 * hpow
    calc ∫⁻ z in S k, ENNReal.ofReal ‖z‖⁻¹
        ≤ ENNReal.ofReal (2 ^ (k + 1) / R) * volume (S k) := h1
      _ ≤ ENNReal.ofReal (2 ^ (k + 1) / R) *
            (ENNReal.ofReal ((R / 2 ^ k) ^ 3) * volume (ball (0 : E3) 1)) := by
          gcongr
      _ = ENNReal.ofReal (2 * R ^ 2) * volume (ball (0 : E3) 1) *
            (ENNReal.ofReal (1 / 4 : ℝ)) ^ k := by
          rw [← mul_assoc, hmul]
          ring
  have hsum : ∑' k : ℕ, ∫⁻ z in S k, ENNReal.ofReal ‖z‖⁻¹ ≤
      ENNReal.ofReal (2 * R ^ 2) * volume (ball (0 : E3) 1) *
        ∑' k : ℕ, (ENNReal.ofReal (1 / 4 : ℝ)) ^ k := by
    rw [← ENNReal.tsum_mul_left]
    exact ENNReal.tsum_le_tsum hterm
  have hlt : ENNReal.ofReal (2 * R ^ 2) * volume (ball (0 : E3) 1) *
      ∑' k : ℕ, (ENNReal.ofReal (1 / 4 : ℝ)) ^ k < ⊤ := by
    have hgeom : ∑' k : ℕ, (ENNReal.ofReal (1 / 4 : ℝ)) ^ k < ⊤ := by
      rw [ENNReal.tsum_geometric]
      have h14 : ENNReal.ofReal (1 / 4 : ℝ) < 1 := by
        rw [← ENNReal.ofReal_one]
        exact ENNReal.ofReal_lt_ofReal_iff (by norm_num) |>.mpr (by norm_num)
      exact ENNReal.inv_lt_top.mpr (tsub_pos_of_lt h14)
    have hvol1 : volume (ball (0 : E3) 1) < ⊤ := measure_ball_lt_top
    exact ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hvol1) hgeom
  exact lt_of_le_of_lt (hle1.trans hsum) hlt

private lemma integrable_indicator_inv_norm (R : ℝ) (hR : 0 < R) :
    Integrable (Set.indicator (closedBall (0 : E3) R) (fun z : E3 => ‖z‖⁻¹)) volume :=
  (integrable_indicator_iff measurableSet_closedBall).mpr (integrableOn_inv_norm_closedBall R hR)

private lemma test_bound_and_support {f : E3 → ℂ} (hf : OMA.S_mo_341476.test f) :
    ∃ (C R₀ : ℝ), 0 ≤ C ∧ 0 < R₀ ∧ (∀ y, ‖f y‖ ≤ C) ∧ (∀ y, R₀ < ‖y‖ → f y = 0) := by
  have hcont : Continuous f := hf.1.continuous
  have hcomp : IsCompact (tsupport f) := hf.2
  obtain ⟨C, hC⟩ := hcomp.exists_bound_of_continuousOn hcont.continuousOn
  obtain ⟨R₀, hR₀⟩ := hcomp.isBounded.subset_closedBall (0 : E3)
  refine ⟨max C 0, max R₀ 1, le_max_right _ _, lt_of_lt_of_le zero_lt_one (le_max_right _ _), ?_, ?_⟩
  · intro y
    by_cases hy : y ∈ tsupport f
    · exact (hC y hy).trans (le_max_left _ _)
    · have hfy : f y = 0 := image_eq_zero_of_notMem_tsupport hy
      simp [hfy]
  · intro y hy
    apply image_eq_zero_of_notMem_tsupport
    intro hmem
    have hball := hR₀ hmem
    rw [mem_closedBall, dist_zero_right] at hball
    have : R₀ ≤ max R₀ 1 := le_max_left _ _
    linarith

private lemma norm_kernel_le (z : E3) :
    ‖Complex.exp (Complex.I * (‖z‖ : ℝ)) / ((4 * Real.pi * ‖z‖ : ℝ) : ℂ)‖ ≤
      (1 / (4 * Real.pi)) * ‖z‖⁻¹ := by
  by_cases hz : ‖z‖ = 0
  · simp [hz]
  · have hpos : 0 < ‖z‖ := lt_of_le_of_ne (norm_nonneg z) (Ne.symm hz)
    have hpi : 0 < Real.pi := Real.pi_pos
    rw [norm_div, Complex.norm_exp_I_mul_ofReal, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    have hEq : 1 / (4 * Real.pi * ‖z‖) = (1 / (4 * Real.pi)) * ‖z‖⁻¹ := by
      field_simp
    exact le_of_eq hEq

theorem OMA.solution : OMA.R_mo_341476_R1.H1 := by
  intro f hf
  obtain ⟨C, R₀, hC0, hR₀0, hCf, hsuppf⟩ := test_bound_and_support hf
  have hcont_f : Continuous f := hf.1.continuous
  constructor
  · intro x
    let R : ℝ := R₀ + ‖x‖ + 1
    have hR : 0 < R := by positivity
    have hdom : Integrable (fun y : E3 =>
        (C / (4 * Real.pi)) * Set.indicator (closedBall (0 : E3) R) (fun z : E3 => ‖z‖⁻¹) (x - y)) volume := by
      have h1 := (integrable_indicator_inv_norm R hR).comp_sub_left x
      exact h1.const_mul (C / (4 * Real.pi))
    have hmeas : AEStronglyMeasurable (OMA.S_mo_341476.core f x) volume := by
      unfold OMA.S_mo_341476.core
      have h1 : Measurable (fun y : E3 => ‖x - y‖) := (continuous_const.sub continuous_id).norm.measurable
      have h2 : Measurable (fun y : E3 => Complex.exp (Complex.I * (‖x - y‖ : ℝ))) :=
        Complex.continuous_exp.measurable.comp (measurable_const.mul (Complex.continuous_ofReal.measurable.comp h1))
      have h3 : Measurable (fun y : E3 => ((4 * Real.pi * ‖x - y‖ : ℝ) : ℂ)) :=
        Complex.continuous_ofReal.measurable.comp (measurable_const.mul h1)
      exact ((h2.div h3).mul hcont_f.measurable).aestronglyMeasurable
    refine hdom.mono' hmeas (ae_of_all _ fun y => ?_)
    unfold OMA.S_mo_341476.core
    rw [norm_mul]
    by_cases hy : x - y ∈ closedBall (0 : E3) R
    · rw [Set.indicator_of_mem hy]
      have hk := norm_kernel_le (x - y)
      have hf' := hCf y
      calc ‖Complex.exp (Complex.I * (‖x - y‖ : ℝ)) / ((4 * Real.pi * ‖x - y‖ : ℝ) : ℂ)‖ * ‖f y‖
          ≤ ((1 / (4 * Real.pi)) * ‖x - y‖⁻¹) * C :=
            mul_le_mul hk hf' (norm_nonneg _) (by positivity)
        _ = C / (4 * Real.pi) * ‖x - y‖⁻¹ := by ring
    · rw [Set.indicator_of_notMem hy, mul_zero]
      have hgt : R < ‖x - y‖ := by
        rw [mem_closedBall, dist_zero_right, not_le] at hy
        exact hy
      have htri : ‖x - y‖ ≤ ‖x‖ + ‖y‖ := norm_sub_le x y
      have hyR0 : R₀ < ‖y‖ := by linarith
      simp [hsuppf y hyR0]
  · intro n
    have hcont_reg : Continuous (OMA.S_mo_341476.reg n f) := by
      rw [continuous_iff_continuousAt]
      intro x₀
      have hrew : ∀ x : E3, OMA.S_mo_341476.reg n f x =
          ∫ z : E3, (OMA.S_mo_341476.damp n 0 z : ℂ) *
            (Complex.exp (Complex.I * (‖z‖ : ℝ)) / ((4 * Real.pi * ‖z‖ : ℝ) : ℂ)) * f (x - z) := by
        intro x
        unfold OMA.S_mo_341476.reg OMA.S_mo_341476.core OMA.S_mo_341476.damp
        rw [← integral_sub_left_eq_self _ volume x]
        congr 1
        ext z
        simp only [sub_sub_cancel, zero_sub, norm_neg]
        ring
      let F : E3 → E3 → ℂ := fun x z =>
        (OMA.S_mo_341476.damp n 0 z : ℂ) *
          (Complex.exp (Complex.I * (‖z‖ : ℝ)) / ((4 * Real.pi * ‖z‖ : ℝ) : ℂ)) * f (x - z)
      have hreg_eq : OMA.S_mo_341476.reg n f = fun x => ∫ z : E3, F x z := funext hrew
      rw [hreg_eq]
      let R : ℝ := R₀ + ‖x₀‖ + 2
      have hR : 0 < R := by positivity
      let bound : E3 → ℝ := fun z =>
        (C / (4 * Real.pi)) * Set.indicator (closedBall (0 : E3) R) (fun w : E3 => ‖w‖⁻¹) z
      have hbound_int : Integrable bound volume :=
        (integrable_indicator_inv_norm R hR).const_mul (C / (4 * Real.pi))
      refine continuousAt_of_dominated (bound := bound) ?_ ?_ hbound_int ?_
      · exact Eventually.of_forall fun x => by
          have h1 : Measurable (fun z : E3 => ‖z‖) := continuous_norm.measurable
          have hd : Measurable (fun z : E3 => (OMA.S_mo_341476.damp n 0 z : ℂ)) := by
            unfold OMA.S_mo_341476.damp
            have h0 : Measurable (fun z : E3 => ‖(0 : E3) - z‖) := (continuous_const.sub continuous_id).norm.measurable
            exact Complex.continuous_ofReal.measurable.comp
              (Real.continuous_exp.measurable.comp (h0.neg.mul_const _))
          have h2 : Measurable (fun z : E3 => Complex.exp (Complex.I * (‖z‖ : ℝ))) :=
            Complex.continuous_exp.measurable.comp (measurable_const.mul (Complex.continuous_ofReal.measurable.comp h1))
          have h3 : Measurable (fun z : E3 => ((4 * Real.pi * ‖z‖ : ℝ) : ℂ)) :=
            Complex.continuous_ofReal.measurable.comp (measurable_const.mul h1)
          have h4 : Measurable (fun z : E3 => f (x - z)) :=
            hcont_f.measurable.comp (continuous_const.sub continuous_id).measurable
          exact ((hd.mul (h2.div h3)).mul h4).aestronglyMeasurable
      · filter_upwards [ball_mem_nhds x₀ zero_lt_one] with x hx
        refine ae_of_all _ fun z => ?_
        dsimp only [F, bound]
        rw [norm_mul, norm_mul]
        have hdamp_le : ‖(OMA.S_mo_341476.damp n 0 z : ℂ)‖ ≤ 1 := by
          unfold OMA.S_mo_341476.damp
          rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_nonneg _)]
          exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (norm_nonneg _)) (by positivity))
        by_cases hz : z ∈ closedBall (0 : E3) R
        · rw [Set.indicator_of_mem hz]
          have hk := norm_kernel_le z
          have hf' := hCf (x - z)
          calc ‖(OMA.S_mo_341476.damp n 0 z : ℂ)‖ *
                ‖Complex.exp (Complex.I * (‖z‖ : ℝ)) / ((4 * Real.pi * ‖z‖ : ℝ) : ℂ)‖ * ‖f (x - z)‖
              ≤ 1 * ((1 / (4 * Real.pi)) * ‖z‖⁻¹) * C :=
                mul_le_mul (mul_le_mul hdamp_le hk (norm_nonneg _) zero_le_one) hf' (norm_nonneg _) (by positivity)
            _ = C / (4 * Real.pi) * ‖z‖⁻¹ := by ring
        · rw [Set.indicator_of_notMem hz, mul_zero]
          have hzgt : R < ‖z‖ := by
            rw [mem_closedBall, dist_zero_right, not_le] at hz
            exact hz
          have hx_lt : ‖x - x₀‖ < 1 := by simpa [mem_ball, dist_eq_norm] using hx
          have hx_norm : ‖x‖ < ‖x₀‖ + 1 := by
            have := norm_sub_norm_le x x₀
            linarith
          have hxz : R₀ < ‖x - z‖ := by
            have := norm_sub_norm_le z x
            rw [norm_sub_rev] at this
            linarith
          simp [hsuppf (x - z) hxz]
      · refine ae_of_all _ fun z => ?_
        dsimp only [F]
        exact continuousAt_const.mul (hcont_f.continuousAt.comp (continuousAt_id.sub continuousAt_const))
    exact hcont_reg.aestronglyMeasurable
