import OMAStatements.S_mo_294247


/-! ## Fourier inversion for finite measures with integrable characteristic function.

`ν = volume.withDensity (ofReal ∘ re ∘ 𝓕 g)` with `g u = charFun ν (2π • u)`, proved by Gaussian
smoothing (the smoothed densities are nonnegative and have total mass `ν univ`; Fatou gives
integrability; Mathlib's inversion theorem and `Measure.ext_of_charFun` finish). -/

namespace OMA.MeasureInversion

open MeasureTheory Complex Filter Module
open scoped FourierTransform RealInnerProductSpace Topology ENNReal

noncomputable section

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

/-- The rescaled characteristic function `u ↦ charFun ν (2π • u)`. -/
def g (ν : Measure V) (u : V) : ℂ := charFun ν ((2 * Real.pi) • u)

/-- The Gaussian-smoothed density (up to the constant `(π / c) ^ (n / 2)`). -/
def K (ν : Measure V) (c : ℝ) (x : V) : ℝ :=
  ∫ y, Real.exp (-(Real.pi ^ 2 / c) * ‖y - x‖ ^ 2) ∂ν

lemma integrand_eq (ν : Measure V) [IsFiniteMeasure ν] (c : ℝ) (x u : V) :
    cexp (-(c : ℂ) * ‖u‖ ^ 2) * (𝐞 (-⟪u, x⟫) • g ν u) =
      ∫ y, cexp (-(c : ℂ) * ‖u‖ ^ 2 + (2 * Real.pi * I) * ⟪y - x, u⟫) ∂ν := by
  rw [g, charFun_apply, Circle.smul_def, Real.fourierChar_apply, smul_eq_mul,
    ← integral_const_mul, ← integral_const_mul]
  congr 1
  funext y
  rw [← Complex.exp_add, ← Complex.exp_add]
  congr 1
  rw [inner_sub_left, inner_smul_right, real_inner_comm x u]
  push_cast
  ring

lemma integrable_gauss {c : ℝ} (hc : 0 < c) :
    Integrable (fun u : V => Real.exp (-c * ‖u‖ ^ 2)) := by
  have h := GaussianFourier.integrable_cexp_neg_mul_sq_norm_add (V := V)
    (show 0 < (c : ℂ).re by simpa using hc) 0 (0 : V)
  refine h.norm.congr (Eventually.of_forall fun u => ?_)
  dsimp only
  rw [Complex.norm_exp]
  congr 1
  simp [← Complex.ofReal_pow]

lemma smoothed_eq (ν : Measure V) [IsFiniteMeasure ν] {c : ℝ} (hc : 0 < c) (x : V) :
    ∫ u, cexp (-(c : ℂ) * ‖u‖ ^ 2) * (𝐞 (-⟪u, x⟫) • g ν u) =
      (((Real.pi / c) ^ (finrank ℝ V / 2 : ℝ) * K ν c x : ℝ) : ℂ) := by
  simp_rw [integrand_eq ν c x]
  have hint : Integrable (Function.uncurry fun (u : V) (y : V) =>
      cexp (-(c : ℂ) * ‖u‖ ^ 2 + (2 * Real.pi * I) * ⟪y - x, u⟫)) (volume.prod ν) := by
    refine Integrable.mono' ((integrable_gauss (V := V) hc).comp_fst ν) ?_ ?_
    · exact (Continuous.aestronglyMeasurable (by fun_prop))
    · refine Eventually.of_forall fun p => ?_
      show ‖cexp (-(c : ℂ) * ‖p.1‖ ^ 2 + (2 * Real.pi * I) * ⟪p.2 - x, p.1⟫)‖ ≤
        Real.exp (-c * ‖p.1‖ ^ 2)
      rw [Complex.norm_exp]
      apply le_of_eq
      congr 1
      simp [← Complex.ofReal_pow, Complex.mul_re]
  rw [integral_integral_swap hint]
  have hb : 0 < (c : ℂ).re := by simpa using hc
  simp_rw [GaussianFourier.integral_cexp_neg_mul_sq_norm_add hb]
  rw [integral_const_mul]
  have hfun : ∀ a : V, cexp ((2 * (Real.pi : ℂ) * I) ^ 2 * (‖a - x‖ : ℂ) ^ 2 / (4 * (c : ℂ))) =
      ((Real.exp (-(Real.pi ^ 2 / c) * ‖a - x‖ ^ 2) : ℝ) : ℂ) := by
    intro a
    rw [Complex.ofReal_exp]
    congr 1
    have hc' : (c : ℂ) ≠ 0 := by exact_mod_cast hc.ne'
    rw [show (2 * (Real.pi : ℂ) * I) ^ 2 = -(4 * (Real.pi : ℂ) ^ 2) by
      rw [mul_pow, I_sq]; ring]
    push_cast
    field_simp
  simp_rw [hfun]
  have hpow : ((Real.pi : ℂ) / c) ^ (finrank ℝ V / 2 : ℂ) =
      (((Real.pi / c) ^ (finrank ℝ V / 2 : ℝ) : ℝ) : ℂ) := by
    rw [Complex.ofReal_cpow (by positivity)]
    push_cast
    ring_nf
  rw [integral_complex_ofReal, hpow, K, ← Complex.ofReal_mul]

end

end OMA.MeasureInversion

namespace OMA.MeasureInversion

open MeasureTheory Complex Filter Module
open scoped FourierTransform RealInnerProductSpace Topology ENNReal

noncomputable section

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

/-- The inversion density (complex form). -/
def J (ν : Measure V) (x : V) : ℂ := 𝓕 (g ν) x

/-- The smoothed density `A c x = (π / c) ^ (n / 2) * K ν c x`. -/
def A (ν : Measure V) (c : ℝ) (x : V) : ℝ := (Real.pi / c) ^ (finrank ℝ V / 2 : ℝ) * K ν c x

variable (ν : Measure V) [IsFiniteMeasure ν]

lemma continuous_g : Continuous (g ν) :=
  (continuous_charFun (μ := ν)).comp (continuous_const_smul _)

lemma integrable_g (hφ : Integrable (charFun ν)) : Integrable (g ν) :=
  hφ.comp_smul (R := 2 * Real.pi) (by positivity)

lemma continuous_J (hφ : Integrable (charFun ν)) : Continuous (J ν) :=
  VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar (innerSL ℝ).continuous₂
    (integrable_g ν hφ)

lemma K_nonneg (c : ℝ) (x : V) : 0 ≤ K ν c x :=
  integral_nonneg fun y => (Real.exp_pos _).le

lemma A_nonneg {c : ℝ} (hc : 0 < c) (x : V) : 0 ≤ A ν c x :=
  mul_nonneg (Real.rpow_nonneg (div_pos Real.pi_pos hc).le _) (K_nonneg ν c x)

lemma tendsto_A (hφ : Integrable (charFun ν)) (x : V) :
    Tendsto (fun c => ((A ν c x : ℝ) : ℂ)) (𝓝[>] 0) (𝓝 (J ν x)) := by
  have hlim : Tendsto (fun c : ℝ => ∫ u, cexp (-(c : ℂ) * ‖u‖ ^ 2) * (𝐞 (-⟪u, x⟫) • g ν u))
      (𝓝[>] 0) (𝓝 (J ν x)) := by
    rw [J, Real.fourier_eq]
    apply tendsto_integral_filter_of_dominated_convergence (fun u => ‖g ν u‖)
    · exact Eventually.of_forall fun c =>
        (Continuous.aestronglyMeasurable (by
          have := continuous_g ν
          fun_prop))
    · filter_upwards [self_mem_nhdsWithin] with c (hc : 0 < c)
      refine Eventually.of_forall fun u => ?_
      rw [norm_mul, Circle.norm_smul, Complex.norm_exp]
      calc Real.exp (-(c : ℂ) * ‖u‖ ^ 2).re * ‖g ν u‖ ≤ 1 * ‖g ν u‖ := by
            gcongr
            rw [Real.exp_le_one_iff]
            have : (-(c : ℂ) * ‖u‖ ^ 2).re = -c * ‖u‖ ^ 2 := by
              simp [← Complex.ofReal_pow]
            rw [this]
            nlinarith [sq_nonneg ‖u‖]
        _ = ‖g ν u‖ := one_mul _
    · exact (integrable_g ν hφ).norm
    · refine Eventually.of_forall fun u => ?_
      have hc : Tendsto (fun c : ℝ => cexp (-(c : ℂ) * ‖u‖ ^ 2)) (𝓝[>] 0) (𝓝 1) := by
        have : Continuous (fun c : ℝ => cexp (-(c : ℂ) * ‖u‖ ^ 2)) := by fun_prop
        have h0 := this.tendsto 0
        simp only [Complex.ofReal_zero, neg_zero, zero_mul, Complex.exp_zero] at h0
        exact h0.mono_left nhdsWithin_le_nhds
      simpa using hc.mul_const (𝐞 (-⟪u, x⟫) • g ν u)
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with c (hc : 0 < c)
  rw [smoothed_eq ν hc x, A]

lemma J_im (hφ : Integrable (charFun ν)) (x : V) : (J ν x).im = 0 := by
  have h := (Complex.continuous_im.tendsto _).comp (tendsto_A ν hφ x)
  simp only [Function.comp_def, Complex.ofReal_im] at h
  exact tendsto_nhds_unique h tendsto_const_nhds

lemma J_re_nonneg (hφ : Integrable (charFun ν)) (x : V) : 0 ≤ (J ν x).re := by
  have h := (Complex.continuous_re.tendsto _).comp (tendsto_A ν hφ x)
  simp only [Function.comp_def, Complex.ofReal_re] at h
  refine ge_of_tendsto h ?_
  filter_upwards [self_mem_nhdsWithin] with c (hc : 0 < c)
  exact A_nonneg ν hc x

lemma J_eq (hφ : Integrable (charFun ν)) (x : V) : J ν x = ((J ν x).re : ℂ) := by
  apply Complex.ext <;> simp [J_im ν hφ x]

end

end OMA.MeasureInversion

namespace OMA.MeasureInversion

open MeasureTheory Complex Filter Module
open scoped FourierTransform RealInnerProductSpace Topology ENNReal NNReal

noncomputable section

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

variable (ν : Measure V) [IsFiniteMeasure ν]

lemma continuous_K {c : ℝ} (hc : 0 < c) : Continuous (K ν c) := by
  refine continuous_of_dominated (bound := fun _ => (1 : ℝ)) ?_ ?_ (integrable_const _) ?_
  · exact fun x => (Continuous.aestronglyMeasurable (by fun_prop))
  · intro x
    refine Eventually.of_forall fun y => ?_
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]
    have : 0 ≤ Real.pi ^ 2 / c := by positivity
    nlinarith [sq_nonneg ‖y - x‖, mul_nonneg this (sq_nonneg ‖y - x‖)]
  · exact Eventually.of_forall fun y => by fun_prop

lemma lintegral_gauss_shift {c : ℝ} (hc : 0 < c) (y : V) :
    ∫⁻ x, ENNReal.ofReal (Real.exp (-(Real.pi ^ 2 / c) * ‖y - x‖ ^ 2)) =
      ENNReal.ofReal ((c / Real.pi) ^ (finrank ℝ V / 2 : ℝ)) := by
  have ha : 0 < Real.pi ^ 2 / c := by positivity
  have hshift : (fun x : V => Real.exp (-(Real.pi ^ 2 / c) * ‖y - x‖ ^ 2)) =
      fun x => (fun z : V => Real.exp (-(Real.pi ^ 2 / c) * ‖z‖ ^ 2)) (x - y) := by
    funext x; rw [norm_sub_rev]
  have hint : Integrable (fun x : V => Real.exp (-(Real.pi ^ 2 / c) * ‖y - x‖ ^ 2)) := by
    rw [hshift]
    exact (integrable_gauss (V := V) ha).comp_sub_right y
  rw [← ofReal_integral_eq_lintegral_ofReal hint
    (Eventually.of_forall fun x => (Real.exp_pos _).le)]
  congr 1
  rw [hshift, integral_sub_right_eq_self (fun z : V => Real.exp (-(Real.pi ^ 2 / c) * ‖z‖ ^ 2)) y,
    GaussianFourier.integral_rexp_neg_mul_sq_norm ha]
  congr 1
  field_simp

lemma lintegral_A {c : ℝ} (hc : 0 < c) : ∫⁻ x, ENNReal.ofReal (A ν c x) = ν Set.univ := by
  have hP : 0 ≤ (Real.pi / c) ^ (finrank ℝ V / 2 : ℝ) := Real.rpow_nonneg (by positivity) _
  have hK : ∀ x, ENNReal.ofReal (K ν c x) =
      ∫⁻ y, ENNReal.ofReal (Real.exp (-(Real.pi ^ 2 / c) * ‖y - x‖ ^ 2)) ∂ν := by
    intro x
    rw [K, ofReal_integral_eq_lintegral_ofReal]
    · refine Integrable.of_bound (Continuous.aestronglyMeasurable (by fun_prop)) 1
        (Eventually.of_forall fun y => ?_)
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]
      have : 0 ≤ Real.pi ^ 2 / c := by positivity
      nlinarith [sq_nonneg ‖y - x‖, mul_nonneg this (sq_nonneg ‖y - x‖)]
    · exact Eventually.of_forall fun y => (Real.exp_pos _).le
  simp_rw [A, ENNReal.ofReal_mul hP, hK]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  rw [lintegral_lintegral_swap (Measurable.aemeasurable (by
    apply Measurable.ennreal_ofReal
    exact (Continuous.measurable (by fun_prop))))]
  simp_rw [lintegral_gauss_shift hc]
  rw [lintegral_const, ← mul_assoc, ← ENNReal.ofReal_mul hP, ← Real.mul_rpow (by positivity)
    (by positivity)]
  have : Real.pi / c * (c / Real.pi) = 1 := by field_simp
  rw [this, Real.one_rpow, ENNReal.ofReal_one, one_mul]

lemma lintegral_dens_le (hφ : Integrable (charFun ν)) :
    ∫⁻ x, ENNReal.ofReal (J ν x).re ≤ ν Set.univ := by
  have hlim : ∀ x, Tendsto (fun c => ENNReal.ofReal (A ν c x)) (𝓝[>] 0)
      (𝓝 (ENNReal.ofReal (J ν x).re)) := by
    intro x
    have h := (Complex.continuous_re.tendsto _).comp (tendsto_A ν hφ x)
    simp only [Function.comp_def, Complex.ofReal_re] at h
    exact ENNReal.tendsto_ofReal h
  have hseq : Tendsto (fun n : ℕ => (1 : ℝ) / (n + 1)) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_one_div_add_atTop_nhds_zero_nat,
      Eventually.of_forall fun n => Set.mem_Ioi.mpr (by positivity)⟩
  calc ∫⁻ x, ENNReal.ofReal (J ν x).re
      = ∫⁻ x, liminf (fun n : ℕ => ENNReal.ofReal (A ν (1 / (n + 1)) x)) atTop := by
        congr 1; funext x; exact (((hlim x).comp hseq).liminf_eq).symm
    _ ≤ liminf (fun n : ℕ => ∫⁻ x, ENNReal.ofReal (A ν (1 / (n + 1)) x)) atTop :=
        lintegral_liminf_le' fun n => (Measurable.ennreal_ofReal
          ((continuous_const.mul (continuous_K ν (by positivity))).measurable)).aemeasurable
    _ = ν Set.univ := by
        have : (fun n : ℕ => ∫⁻ x, ENNReal.ofReal (A ν (1 / (n + 1)) x)) = fun _ => ν Set.univ := by
          funext n
          exact lintegral_A ν (by positivity)
        rw [this, liminf_const]

/-- **Fourier inversion for measures.** A finite measure on a finite-dimensional real inner product
space whose characteristic function is integrable has the continuous density
`x ↦ re (𝓕 g x)`, `g u = charFun ν (2π • u)`. -/
theorem eq_withDensity (hφ : Integrable (charFun ν)) :
    ν = volume.withDensity (fun x => ENNReal.ofReal (J ν x).re) := by
  have hdi : Integrable (fun x => (J ν x).re) := by
    refine ⟨(Complex.continuous_re.comp (continuous_J ν hφ)).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall (J_re_nonneg ν hφ))]
    exact (lintegral_dens_le ν hφ).trans_lt (measure_lt_top _ _)
  have hJi : Integrable (𝓕 (g ν)) := by
    have : 𝓕 (g ν) = fun x => ((J ν x).re : ℂ) := funext (J_eq ν hφ)
    rw [this]
    exact hdi.ofReal
  have : IsFiniteMeasure (volume.withDensity (fun x => ENNReal.ofReal (J ν x).re)) := by
    refine ⟨?_⟩
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    exact (lintegral_dens_le ν hφ).trans_lt (measure_lt_top _ _)
  apply Measure.ext_of_charFun
  funext t
  have hmeas : Measurable (fun x => Real.toNNReal (J ν x).re) :=
    (continuous_real_toNNReal.comp (Complex.continuous_re.comp (continuous_J ν hφ))).measurable
  have key : charFun ν t = 𝓕⁻ (𝓕 (g ν)) ((2 * Real.pi)⁻¹ • t) := by
    rw [(integrable_g ν hφ).fourierInv_fourier_eq hJi (continuous_g ν).continuousAt, g, smul_smul,
      mul_inv_cancel₀ (by positivity), one_smul]
  rw [key, Real.fourierInv_eq]
  conv_rhs => rw [charFun_apply]
  change _ = ∫ x, cexp (⟪x, t⟫ * I) ∂(volume.withDensity
    (fun x => ((Real.toNNReal (J ν x).re : ℝ≥0) : ℝ≥0∞)))
  rw [integral_withDensity_eq_integral_smul hmeas]
  congr 1
  funext x
  have hJ : 𝓕 (g ν) x = (((J ν x).re : ℝ) : ℂ) := J_eq ν hφ x
  rw [Circle.smul_def, Real.fourierChar_apply, smul_eq_mul, hJ, NNReal.smul_def,
    Real.coe_toNNReal _ (J_re_nonneg ν hφ x), Complex.real_smul, inner_smul_right]
  have h2 : 2 * Real.pi * ((2 * Real.pi)⁻¹ * ⟪x, t⟫) = ⟪x, t⟫ := by field_simp
  rw [h2, mul_comm]

end

end OMA.MeasureInversion

/-! ## Van der Corput's lemma, first-derivative case (monotone derivative). -/

namespace OMA.VdC

open Complex intervalIntegral MeasureTheory Set

lemma inv_abs_le {lam y : ℝ} (hlam : 0 < lam) (hy : lam ≤ |y|) : |1 / y| ≤ 1 / lam := by
  rw [abs_div, abs_one]
  exact one_div_le_one_div_of_le hlam hy

/-- **Van der Corput, k = 1.** If `|f'| ≥ λ` on `[a, b]` and `f''` has constant sign, then
`‖∫_a^b exp(i f)‖ ≤ 4 / λ`. -/
lemma vdc1 {f f1 f2 : ℝ → ℝ} {a b lam : ℝ} (hab : a ≤ b) (hlam : 0 < lam)
    (hf : ∀ x ∈ Icc a b, HasDerivAt f (f1 x) x)
    (hf1 : ∀ x ∈ Icc a b, HasDerivAt f1 (f2 x) x)
    (hf2 : ContinuousOn f2 (Icc a b))
    (hsign : (∀ x ∈ Icc a b, 0 ≤ f2 x) ∨ (∀ x ∈ Icc a b, f2 x ≤ 0))
    (hlow : ∀ x ∈ Icc a b, lam ≤ |f1 x|) :
    ‖∫ x in a..b, cexp (f x * I)‖ ≤ 4 / lam := by
  have hne : ∀ x ∈ Icc a b, f1 x ≠ 0 := fun x hx h => by
    have := hlow x hx
    rw [h, abs_zero] at this
    linarith
  have hzI : ∀ x ∈ Icc a b, (f1 x : ℂ) * I ≠ 0 := fun x hx =>
    mul_ne_zero (by exact_mod_cast hne x hx) I_ne_zero
  have huI : uIcc a b = Icc a b := uIcc_of_le hab
  have hf1c : ContinuousOn f1 (Icc a b) := fun x hx => (hf1 x hx).continuousAt.continuousWithinAt
  have hfc : ContinuousOn f (Icc a b) := fun x hx => (hf x hx).continuousAt.continuousWithinAt
  let u : ℝ → ℂ := fun x => ((f1 x : ℂ) * I)⁻¹
  let u' : ℝ → ℂ := fun x => -((f2 x : ℂ) * I) / ((f1 x : ℂ) * I) ^ 2
  have hu : ∀ x ∈ uIcc a b, HasDerivAt u (u' x) x := by
    intro x hx
    rw [huI] at hx
    have h1 : HasDerivAt (fun x => (f1 x : ℂ) * I) ((f2 x : ℂ) * I) x :=
      ((hf1 x hx).ofReal_comp).mul_const I
    exact h1.inv (hzI x hx)
  have hv : ∀ x ∈ uIcc a b, HasDerivAt (fun x => cexp (f x * I))
      (cexp (f x * I) * ((f1 x : ℂ) * I)) x := by
    intro x hx
    rw [huI] at hx
    exact (((hf x hx).ofReal_comp).mul_const I).cexp
  have key : ∫ x in a..b, cexp (f x * I) =
      ∫ x in a..b, u x * (cexp (f x * I) * ((f1 x : ℂ) * I)) := by
    apply integral_congr
    intro x hx
    rw [huI] at hx
    simp only [u]
    have h1 : (f1 x : ℂ) ≠ 0 := by exact_mod_cast hne x hx
    field_simp [hzI x hx]
  have hu'c : ContinuousOn u' (Icc a b) := by
    apply ContinuousOn.div
    · exact ((continuous_ofReal.comp_continuousOn hf2).mul continuousOn_const).neg
    · exact ((continuous_ofReal.comp_continuousOn hf1c).mul continuousOn_const).pow 2
    · intro x hx
      exact pow_ne_zero 2 (hzI x hx)
  have hv'c : ContinuousOn (fun x => cexp (f x * I) * ((f1 x : ℂ) * I)) (Icc a b) := by
    apply ContinuousOn.mul
    · exact (((continuous_ofReal.comp_continuousOn hfc).mul continuousOn_const)).cexp
    · exact (continuous_ofReal.comp_continuousOn hf1c).mul continuousOn_const
  rw [key, integral_mul_deriv_eq_deriv_mul hu hv
    ((huI ▸ hu'c).intervalIntegrable) ((huI ▸ hv'c).intervalIntegrable)]
  -- the boundary terms
  have hbd : ∀ x ∈ Icc a b, ‖u x * cexp (f x * I)‖ ≤ 1 / lam := by
    intro x hx
    simp only [u, norm_mul, norm_inv, Complex.norm_exp_ofReal_mul_I, mul_one, norm_I,
      Complex.norm_real, Real.norm_eq_abs]
    rw [← one_div]
    exact one_div_le_one_div_of_le hlam (hlow x hx)
  -- the integral term
  let gg : ℝ → ℝ := fun x => |f2 x| / f1 x ^ 2
  have hgg : ∀ x ∈ Ioc a b, ‖u' x * cexp (f x * I)‖ ≤ gg x := by
    intro x _
    simp only [u', gg, norm_mul, norm_div, norm_neg, norm_pow, Complex.norm_exp_ofReal_mul_I,
      mul_one, norm_I, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    rfl
  have hint1 : ‖∫ x in a..b, u' x * cexp (f x * I)‖ ≤ ∫ x in a..b, gg x :=
    norm_integral_le_of_norm_le hab (Filter.Eventually.of_forall hgg)
      (by
        apply ContinuousOn.intervalIntegrable
        rw [huI]
        apply ContinuousOn.div (continuous_abs.comp_continuousOn hf2) (hf1c.pow 2)
        intro x hx
        exact pow_ne_zero 2 (hne x hx))
  have hgint : ∫ x in a..b, gg x ≤ 2 / lam := by
    rcases hsign with hpos | hneg
    · have hd : ∀ x ∈ uIcc a b, HasDerivAt (fun x => -(1 / f1 x)) (gg x) x := by
        intro x hx
        rw [huI] at hx
        have h := ((hf1 x hx).inv (hne x hx)).neg
        have e1 : (fun x => -(1 / f1 x)) = fun y => -(f1 y)⁻¹ := by
          funext y; rw [one_div]
        rw [e1]
        refine h.congr_deriv ?_
        simp only [gg, abs_of_nonneg (hpos x hx)]
        ring
      rw [integral_eq_sub_of_hasDerivAt hd]
      · have h1 := inv_abs_le hlam (hlow a ⟨le_rfl, hab⟩)
        have h2 := inv_abs_le hlam (hlow b ⟨hab, le_rfl⟩)
        have h3 := abs_le.mp h1
        have h4 := abs_le.mp h2
        have h5 : 2 / lam = 1 / lam + 1 / lam := by ring
        linarith [h3.1, h3.2, h4.1, h4.2]
      · apply ContinuousOn.intervalIntegrable
        rw [huI]
        apply ContinuousOn.div (continuous_abs.comp_continuousOn hf2) (hf1c.pow 2)
        intro x hx
        exact pow_ne_zero 2 (hne x hx)
    · have hd : ∀ x ∈ uIcc a b, HasDerivAt (fun x => 1 / f1 x) (gg x) x := by
        intro x hx
        rw [huI] at hx
        have h := (hf1 x hx).inv (hne x hx)
        have e1 : (fun x => 1 / f1 x) = fun y => (f1 y)⁻¹ := by
          funext y; rw [one_div]
        rw [e1]
        refine h.congr_deriv ?_
        simp only [gg, abs_of_nonpos (hneg x hx)]
      rw [integral_eq_sub_of_hasDerivAt hd]
      · have h1 := inv_abs_le hlam (hlow a ⟨le_rfl, hab⟩)
        have h2 := inv_abs_le hlam (hlow b ⟨hab, le_rfl⟩)
        have h3 := abs_le.mp h1
        have h4 := abs_le.mp h2
        have h5 : 2 / lam = 1 / lam + 1 / lam := by ring
        linarith [h3.1, h3.2, h4.1, h4.2]
      · apply ContinuousOn.intervalIntegrable
        rw [huI]
        apply ContinuousOn.div (continuous_abs.comp_continuousOn hf2) (hf1c.pow 2)
        intro x hx
        exact pow_ne_zero 2 (hne x hx)
  calc ‖u b * cexp (f b * I) - u a * cexp (f a * I) - ∫ x in a..b, u' x * cexp (f x * I)‖
      ≤ ‖u b * cexp (f b * I)‖ + ‖u a * cexp (f a * I)‖ +
          ‖∫ x in a..b, u' x * cexp (f x * I)‖ := by
        refine (norm_sub_le _ _).trans ?_
        gcongr
        exact norm_sub_le _ _
    _ ≤ 1 / lam + 1 / lam + 2 / lam := by
        gcongr
        · exact hbd b ⟨hab, le_rfl⟩
        · exact hbd a ⟨le_rfl, hab⟩
        · exact hint1.trans hgint
    _ = 4 / lam := by ring

end OMA.VdC

namespace OMA.VdC

open Complex intervalIntegral MeasureTheory Set

/-- A continuous function bounded away from `0` on an interval has constant sign. -/
lemma const_sign {g : ℝ → ℝ} {a b lam : ℝ} (hlam : 0 < lam) (hg : ContinuousOn g (Icc a b))
    (hlow : ∀ x ∈ Icc a b, lam ≤ |g x|) :
    (∀ x ∈ Icc a b, 0 ≤ g x) ∨ (∀ x ∈ Icc a b, g x ≤ 0) := by
  by_contra hcon
  simp only [not_or, not_forall, not_le] at hcon
  obtain ⟨⟨x, hx, hgx⟩, ⟨y, hy, hgy⟩⟩ := hcon
  have hsub : uIcc x y ⊆ Icc a b := uIcc_subset_Icc hx hy
  have hivt := intermediate_value_uIcc (hg.mono hsub)
  have h0 : (0 : ℝ) ∈ uIcc (g x) (g y) := by
    rw [mem_uIcc]; left; exact ⟨hgx.le, hgy.le⟩
  obtain ⟨z, hz, hgz⟩ := hivt h0
  have := hlow z (hsub hz)
  rw [hgz, abs_zero] at this
  linarith

/-- Cut points for an increasing `F` with `F' ≥ λ`: `|F| ≥ δ` left of `c₁` and right of `c₂`,
and `c₂ - c₁ ≤ 2δ/λ`. -/
lemma split_points_mono {F F' : ℝ → ℝ} {a b lam δ : ℝ} (hab : a ≤ b) (hlam : 0 < lam)
    (hδ : 0 < δ) (hF : ∀ x ∈ Icc a b, HasDerivAt F (F' x) x)
    (hpos : ∀ x ∈ Icc a b, lam ≤ F' x) :
    ∃ c₁ c₂, a ≤ c₁ ∧ c₁ ≤ c₂ ∧ c₂ ≤ b ∧ c₂ - c₁ ≤ 2 * δ / lam ∧
      (c₁ = a ∨ ∀ x ∈ Icc a c₁, δ ≤ |F x|) ∧ (c₂ = b ∨ ∀ x ∈ Icc c₂ b, δ ≤ |F x|) := by
  have hFc : ContinuousOn F (Icc a b) := fun x hx => (hF x hx).continuousAt.continuousWithinAt
  -- `F x - λ x` is monotone, so `F y - F x ≥ λ (y - x)`
  have hmono : MonotoneOn (fun x => F x - lam * x) (Icc a b) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc a b)
      (hFc.sub (continuousOn_const.mul continuousOn_id))
    · intro x hx
      have hx' : x ∈ Icc a b := interior_subset hx
      exact (((hF x hx').sub ((hasDerivAt_id x).const_mul lam))).hasDerivWithinAt
    · intro x hx
      have hx' : x ∈ Icc a b := interior_subset hx
      simp only [mul_one]
      linarith [hpos x hx']
  have hgrow : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, x ≤ y → lam * (y - x) ≤ F y - F x := by
    intro x hx y hy hxy
    have := hmono hx hy hxy
    simp only at this
    linarith
  have hFmono : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, x ≤ y → F x ≤ F y := by
    intro x hx y hy hxy
    have := hgrow x hx y hy hxy
    nlinarith
  have ha : a ∈ Icc a b := ⟨le_rfl, hab⟩
  have hb : b ∈ Icc a b := ⟨hab, le_rfl⟩
  -- choose c₁
  obtain ⟨c₁, hc₁a, hc₁b, hc₁⟩ : ∃ c₁, a ≤ c₁ ∧ c₁ ≤ b ∧
      ((c₁ = a ∧ -δ ≤ F a) ∨ (c₁ = b ∧ F b ≤ -δ) ∨ F c₁ = -δ) := by
    by_cases h1 : -δ ≤ F a
    · exact ⟨a, le_rfl, hab, Or.inl ⟨rfl, h1⟩⟩
    by_cases h2 : F b ≤ -δ
    · exact ⟨b, hab, le_rfl, Or.inr (Or.inl ⟨rfl, h2⟩)⟩
    rw [not_le] at h1 h2
    obtain ⟨c, hc, hFc'⟩ := intermediate_value_Icc hab hFc ⟨h1.le, h2.le⟩
    exact ⟨c, hc.1, hc.2, Or.inr (Or.inr hFc')⟩
  obtain ⟨c₂, hc₂a, hc₂b, hc₂⟩ : ∃ c₂, a ≤ c₂ ∧ c₂ ≤ b ∧
      ((c₂ = b ∧ F b ≤ δ) ∨ (c₂ = a ∧ δ ≤ F a) ∨ F c₂ = δ) := by
    by_cases h1 : F b ≤ δ
    · exact ⟨b, hab, le_rfl, Or.inl ⟨rfl, h1⟩⟩
    by_cases h2 : δ ≤ F a
    · exact ⟨a, le_rfl, hab, Or.inr (Or.inl ⟨rfl, h2⟩)⟩
    rw [not_le] at h1 h2
    obtain ⟨c, hc, hFc'⟩ := intermediate_value_Icc hab hFc ⟨h2.le, h1.le⟩
    exact ⟨c, hc.1, hc.2, Or.inr (Or.inr hFc')⟩
  have hc₁m : c₁ ∈ Icc a b := ⟨hc₁a, hc₁b⟩
  have hc₂m : c₂ ∈ Icc a b := ⟨hc₂a, hc₂b⟩
  -- left part
  have hleft : c₁ = a ∨ ∀ x ∈ Icc a c₁, δ ≤ |F x| := by
    rcases hc₁ with ⟨h, _⟩ | ⟨h, hF'⟩ | h
    · exact Or.inl h
    · right
      intro x hx
      have hxm : x ∈ Icc a b := ⟨hx.1, hx.2.trans hc₁b⟩
      have := hFmono x hxm c₁ hc₁m hx.2
      rw [h] at this
      rw [abs_of_neg (by linarith)]
      linarith
    · right
      intro x hx
      have hxm : x ∈ Icc a b := ⟨hx.1, hx.2.trans hc₁b⟩
      have := hFmono x hxm c₁ hc₁m hx.2
      rw [abs_of_neg (by linarith)]
      linarith
  have hright : c₂ = b ∨ ∀ x ∈ Icc c₂ b, δ ≤ |F x| := by
    rcases hc₂ with ⟨h, _⟩ | ⟨h, hF'⟩ | h
    · exact Or.inl h
    · right
      intro x hx
      have hxm : x ∈ Icc a b := ⟨hc₂a.trans hx.1, hx.2⟩
      have := hFmono c₂ hc₂m x hxm hx.1
      rw [h] at this
      rw [abs_of_pos (by linarith)]
      linarith
    · right
      intro x hx
      have hxm : x ∈ Icc a b := ⟨hc₂a.trans hx.1, hx.2⟩
      have := hFmono c₂ hc₂m x hxm hx.1
      rw [abs_of_pos (by linarith)]
      linarith
  -- ordering and length
  have hord : c₁ ≤ c₂ ∧ c₂ - c₁ ≤ 2 * δ / lam := by
    have hdiv : ∀ {p q : ℝ}, p ∈ Icc a b → q ∈ Icc a b → p ≤ q → F q - F p ≤ 2 * δ →
        q - p ≤ 2 * δ / lam := by
      intro p q hp hq hpq hF2
      have := hgrow p hp q hq hpq
      rw [le_div_iff₀ hlam]
      linarith
    rcases hc₁ with ⟨h1, h1'⟩ | ⟨h1, h1'⟩ | h1
    · -- c₁ = a, F a ≥ -δ
      subst h1
      refine ⟨hc₂a, hdiv ha hc₂m hc₂a ?_⟩
      rcases hc₂ with ⟨h2, h2'⟩ | ⟨h2, _⟩ | h2
      · subst h2; linarith
      · subst h2; linarith
      · rw [h2]; linarith
    · -- c₁ = b, F b ≤ -δ: then c₂ = b
      subst h1
      have : c₂ = c₁ := by
        rcases hc₂ with ⟨h2, _⟩ | ⟨h2, h2'⟩ | h2
        · exact h2
        · exfalso
          have := hFmono a ha c₁ hb hab
          linarith
        · exfalso
          have := hFmono c₂ hc₂m c₁ hb hc₂b
          linarith
      rw [this]
      exact ⟨le_rfl, by rw [sub_self]; positivity⟩
    · -- F c₁ = -δ
      rcases hc₂ with ⟨h2, h2'⟩ | ⟨h2, h2'⟩ | h2
      · subst h2
        exact ⟨hc₁b, hdiv hc₁m hb hc₁b (by linarith)⟩
      · exfalso
        have := hFmono a ha c₁ hc₁m hc₁a
        linarith
      · have hlt : c₁ ≤ c₂ := by
          by_contra hcon
          rw [not_le] at hcon
          have := hFmono c₂ hc₂m c₁ hc₁m hcon.le
          linarith
        exact ⟨hlt, hdiv hc₁m hc₂m hlt (by linarith)⟩
  exact ⟨c₁, c₂, hc₁a, hord.1, hc₂b, hord.2, hleft, hright⟩

end OMA.VdC

namespace OMA.VdC

open Complex intervalIntegral MeasureTheory Set

lemma norm_cexp_mul_I (y : ℝ) : ‖cexp (y * I)‖ = 1 := Complex.norm_exp_ofReal_mul_I y

/-- Splitting `[a, b]` where `|F| < δ` (an interval of length `≤ 2δ/λ` when `|F'| ≥ λ`). -/
lemma split_bound {f F F' : ℝ → ℝ} {a b lam δ B : ℝ} (hab : a ≤ b) (hlam : 0 < lam)
    (hδ : 0 < δ) (hB : 0 ≤ B)
    (hF : ∀ x ∈ Icc a b, HasDerivAt F (F' x) x) (hF'c : ContinuousOn F' (Icc a b))
    (hF'low : ∀ x ∈ Icc a b, lam ≤ |F' x|) (hfc : ContinuousOn f (Icc a b))
    (hsub : ∀ a' b', a ≤ a' → a' ≤ b' → b' ≤ b → (∀ x ∈ Icc a' b', δ ≤ |F x|) →
      ‖∫ x in a'..b', cexp (f x * I)‖ ≤ B) :
    ‖∫ x in a..b, cexp (f x * I)‖ ≤ 2 * B + 2 * δ / lam := by
  have hint : ∀ p q, a ≤ p → p ≤ b → a ≤ q → q ≤ b →
      IntervalIntegrable (fun x => cexp (f x * I)) volume p q := by
    intro p q hp1 hp2 hq1 hq2
    apply ContinuousOn.intervalIntegrable
    apply ContinuousOn.mono _ (uIcc_subset_Icc ⟨hp1, hp2⟩ ⟨hq1, hq2⟩)
    exact ((continuous_ofReal.comp_continuousOn hfc).mul continuousOn_const).cexp
  have main : ∀ c₁ c₂, a ≤ c₁ → c₁ ≤ c₂ → c₂ ≤ b → c₂ - c₁ ≤ 2 * δ / lam →
      (c₁ = a ∨ ∀ x ∈ Icc a c₁, δ ≤ |F x|) → (c₂ = b ∨ ∀ x ∈ Icc c₂ b, δ ≤ |F x|) →
      ‖∫ x in a..b, cexp (f x * I)‖ ≤ 2 * B + 2 * δ / lam := by
    intro c₁ c₂ h1 h12 h2 hlen hl hr
    rw [← integral_add_adjacent_intervals (hint a c₁ le_rfl hab h1 (h12.trans h2))
      (hint c₁ b h1 (h12.trans h2) hab le_rfl),
      ← integral_add_adjacent_intervals (hint c₁ c₂ h1 (h12.trans h2) (h1.trans h12) h2)
      (hint c₂ b (h1.trans h12) h2 hab le_rfl)]
    have hA : ‖∫ x in a..c₁, cexp (f x * I)‖ ≤ B := by
      rcases hl with h | h
      · rw [h, integral_same, norm_zero]; exact hB
      · exact hsub a c₁ le_rfl h1 (h12.trans h2) h
    have hC : ‖∫ x in c₂..b, cexp (f x * I)‖ ≤ B := by
      rcases hr with h | h
      · rw [h, integral_same, norm_zero]; exact hB
      · exact hsub c₂ b (h1.trans h12) h2 le_rfl h
    have hM : ‖∫ x in c₁..c₂, cexp (f x * I)‖ ≤ 2 * δ / lam := by
      have := norm_integral_le_of_norm_le_const (a := c₁) (b := c₂) (C := 1)
        (f := fun x => cexp (f x * I)) (fun x _ => (norm_cexp_mul_I (f x)).le)
      rw [one_mul, abs_of_nonneg (by linarith)] at this
      linarith
    calc ‖(∫ x in a..c₁, cexp (f x * I)) + ((∫ x in c₁..c₂, cexp (f x * I)) +
          ∫ x in c₂..b, cexp (f x * I))‖
        ≤ ‖∫ x in a..c₁, cexp (f x * I)‖ + (‖∫ x in c₁..c₂, cexp (f x * I)‖ +
          ‖∫ x in c₂..b, cexp (f x * I)‖) := by
          refine (norm_add_le _ _).trans ?_
          gcongr
          exact norm_add_le _ _
      _ ≤ B + (2 * δ / lam + B) := by gcongr
      _ = 2 * B + 2 * δ / lam := by ring
  rcases const_sign hlam hF'c hF'low with hpos | hneg
  · have hpos' : ∀ x ∈ Icc a b, lam ≤ F' x := fun x hx => by
      have := hF'low x hx
      rwa [abs_of_nonneg (hpos x hx)] at this
    obtain ⟨c₁, c₂, h1, h12, h2, hlen, hl, hr⟩ := split_points_mono hab hlam hδ hF hpos'
    exact main c₁ c₂ h1 h12 h2 hlen hl hr
  · have hpos' : ∀ x ∈ Icc a b, lam ≤ -F' x := fun x hx => by
      have := hF'low x hx
      rwa [abs_of_nonpos (hneg x hx)] at this
    obtain ⟨c₁, c₂, h1, h12, h2, hlen, hl, hr⟩ :=
      split_points_mono (F := fun x => -F x) (F' := fun x => -F' x) hab hlam hδ
        (fun x hx => (hF x hx).neg) hpos'
    refine main c₁ c₂ h1 h12 h2 hlen ?_ ?_
    · rcases hl with h | h
      · exact Or.inl h
      · exact Or.inr fun x hx => by simpa using h x hx
    · rcases hr with h | h
      · exact Or.inl h
      · exact Or.inr fun x hx => by simpa using h x hx

lemma rpow_div_self {lam p q : ℝ} (hlam : 0 < lam) (hpq : p + q = 1) :
    lam ^ p / lam = 1 / lam ^ q := by
  have h1 : lam = lam ^ p * lam ^ q := by rw [← Real.rpow_add hlam, hpq, Real.rpow_one]
  have hq : 0 < lam ^ q := Real.rpow_pos_of_pos hlam q
  have hp : 0 < lam ^ p := Real.rpow_pos_of_pos hlam p
  calc lam ^ p / lam = lam ^ p / (lam ^ p * lam ^ q) := by rw [← h1]
    _ = 1 / lam ^ q := by field_simp

/-- **Van der Corput, k = 2.** -/
lemma vdc2 {f f1 f2 f3 : ℝ → ℝ} {a b lam : ℝ} (hab : a ≤ b) (hlam : 0 < lam)
    (hf : ∀ x ∈ Icc a b, HasDerivAt f (f1 x) x)
    (hf1 : ∀ x ∈ Icc a b, HasDerivAt f1 (f2 x) x)
    (hf2 : ∀ x ∈ Icc a b, HasDerivAt f2 (f3 x) x)
    (hlow : ∀ x ∈ Icc a b, lam ≤ |f2 x|) :
    ‖∫ x in a..b, cexp (f x * I)‖ ≤ 10 / lam ^ (1 / 2 : ℝ) := by
  have hf2c : ContinuousOn f2 (Icc a b) := fun x hx => (hf2 x hx).continuousAt.continuousWithinAt
  have hfc : ContinuousOn f (Icc a b) := fun x hx => (hf x hx).continuousAt.continuousWithinAt
  have hsign := const_sign hlam hf2c hlow
  set δ := lam ^ (1 / 2 : ℝ) with hδdef
  have hδ : 0 < δ := Real.rpow_pos_of_pos hlam _
  have h := split_bound (f := f) (F := f1) (F' := f2) (B := 4 / δ) hab hlam hδ (by positivity)
    hf1 hf2c hlow hfc (by
      intro a' b' ha' hab' hb' hδF
      have hsub : Icc a' b' ⊆ Icc a b := Icc_subset_Icc ha' hb'
      refine vdc1 hab' hδ (fun x hx => hf x (hsub hx)) (fun x hx => hf1 x (hsub hx))
        (hf2c.mono hsub) ?_ hδF
      rcases hsign with hp | hn
      · exact Or.inl fun x hx => hp x (hsub hx)
      · exact Or.inr fun x hx => hn x (hsub hx))
  have e : δ / lam = 1 / lam ^ (1 / 2 : ℝ) := rpow_div_self hlam (by norm_num)
  calc ‖∫ x in a..b, cexp (f x * I)‖ ≤ 2 * (4 / δ) + 2 * δ / lam := h
    _ = 10 / lam ^ (1 / 2 : ℝ) := by
      rw [mul_div_assoc, e, hδdef]
      ring

/-- **Van der Corput, k = 3.** -/
lemma vdc3 {f f1 f2 f3 f4 : ℝ → ℝ} {a b lam : ℝ} (hab : a ≤ b) (hlam : 0 < lam)
    (hf : ∀ x ∈ Icc a b, HasDerivAt f (f1 x) x)
    (hf1 : ∀ x ∈ Icc a b, HasDerivAt f1 (f2 x) x)
    (hf2 : ∀ x ∈ Icc a b, HasDerivAt f2 (f3 x) x)
    (hf3 : ∀ x ∈ Icc a b, HasDerivAt f3 (f4 x) x)
    (hlow : ∀ x ∈ Icc a b, lam ≤ |f3 x|) :
    ‖∫ x in a..b, cexp (f x * I)‖ ≤ 22 / lam ^ (1 / 3 : ℝ) := by
  have hf3c : ContinuousOn f3 (Icc a b) := fun x hx => (hf3 x hx).continuousAt.continuousWithinAt
  have hfc : ContinuousOn f (Icc a b) := fun x hx => (hf x hx).continuousAt.continuousWithinAt
  set δ := lam ^ (2 / 3 : ℝ) with hδdef
  have hδ : 0 < δ := Real.rpow_pos_of_pos hlam _
  have hδr : δ ^ (1 / 2 : ℝ) = lam ^ (1 / 3 : ℝ) := by
    rw [hδdef, ← Real.rpow_mul hlam.le]; norm_num
  have h := split_bound (f := f) (F := f2) (F' := f3) (B := 10 / δ ^ (1 / 2 : ℝ)) hab hlam hδ
    (by positivity) hf2 hf3c hlow hfc (by
      intro a' b' ha' hab' hb' hδF
      have hsub : Icc a' b' ⊆ Icc a b := Icc_subset_Icc ha' hb'
      exact vdc2 hab' hδ (fun x hx => hf x (hsub hx)) (fun x hx => hf1 x (hsub hx))
        (fun x hx => hf2 x (hsub hx)) hδF)
  have e : δ / lam = 1 / lam ^ (1 / 3 : ℝ) := rpow_div_self hlam (by norm_num)
  calc ‖∫ x in a..b, cexp (f x * I)‖ ≤ 2 * (10 / δ ^ (1 / 2 : ℝ)) + 2 * δ / lam := h
    _ = 22 / lam ^ (1 / 3 : ℝ) := by
      rw [mul_div_assoc, e, hδr]
      ring

/-- **Van der Corput, k = 4.** -/
lemma vdc4 {f f1 f2 f3 f4 f5 : ℝ → ℝ} {a b lam : ℝ} (hab : a ≤ b) (hlam : 0 < lam)
    (hf : ∀ x ∈ Icc a b, HasDerivAt f (f1 x) x)
    (hf1 : ∀ x ∈ Icc a b, HasDerivAt f1 (f2 x) x)
    (hf2 : ∀ x ∈ Icc a b, HasDerivAt f2 (f3 x) x)
    (hf3 : ∀ x ∈ Icc a b, HasDerivAt f3 (f4 x) x)
    (hf4 : ∀ x ∈ Icc a b, HasDerivAt f4 (f5 x) x)
    (hlow : ∀ x ∈ Icc a b, lam ≤ |f4 x|) :
    ‖∫ x in a..b, cexp (f x * I)‖ ≤ 46 / lam ^ (1 / 4 : ℝ) := by
  have hf4c : ContinuousOn f4 (Icc a b) := fun x hx => (hf4 x hx).continuousAt.continuousWithinAt
  have hfc : ContinuousOn f (Icc a b) := fun x hx => (hf x hx).continuousAt.continuousWithinAt
  set δ := lam ^ (3 / 4 : ℝ) with hδdef
  have hδ : 0 < δ := Real.rpow_pos_of_pos hlam _
  have hδr : δ ^ (1 / 3 : ℝ) = lam ^ (1 / 4 : ℝ) := by
    rw [hδdef, ← Real.rpow_mul hlam.le]; norm_num
  have h := split_bound (f := f) (F := f3) (F' := f4) (B := 22 / δ ^ (1 / 3 : ℝ)) hab hlam hδ
    (by positivity) hf3 hf4c hlow hfc (by
      intro a' b' ha' hab' hb' hδF
      have hsub : Icc a' b' ⊆ Icc a b := Icc_subset_Icc ha' hb'
      exact vdc3 hab' hδ (fun x hx => hf x (hsub hx)) (fun x hx => hf1 x (hsub hx))
        (fun x hx => hf2 x (hsub hx)) (fun x hx => hf3 x (hsub hx)) hδF)
  have e : δ / lam = 1 / lam ^ (1 / 4 : ℝ) := rpow_div_self hlam (by norm_num)
  calc ‖∫ x in a..b, cexp (f x * I)‖ ≤ 2 * (22 / δ ^ (1 / 3 : ℝ)) + 2 * δ / lam := h
    _ = 46 / lam ^ (1 / 4 : ℝ) := by
      rw [mul_div_assoc, e, hδr]
      ring

end OMA.VdC

/-! ## Decay of `φ(s,t) = ∫₀¹ exp(i (s x³ + t x⁴)) dx` via van der Corput (k = 3, 4). -/
namespace OMA.CubeQuartic

open Complex intervalIntegral MeasureTheory Set OMA.VdC

/-- The phase `s x³ + t x⁴`. -/
def ph (s t x : ℝ) : ℝ := s * x ^ 3 + t * x ^ 4

/-- `φ(s,t)`. -/
noncomputable def phi (s t : ℝ) : ℂ := ∫ x in (0 : ℝ)..1, cexp ((ph s t x : ℂ) * I)

lemma d0 (s t x : ℝ) : HasDerivAt (ph s t) (3 * s * x ^ 2 + 4 * t * x ^ 3) x := by
  have h := ((hasDerivAt_pow 3 x).const_mul s).add ((hasDerivAt_pow 4 x).const_mul t)
  refine h.congr_deriv ?_
  push_cast
  ring

lemma d1 (s t x : ℝ) : HasDerivAt (fun x => 3 * s * x ^ 2 + 4 * t * x ^ 3)
    (6 * s * x + 12 * t * x ^ 2) x := by
  have h := ((hasDerivAt_pow 2 x).const_mul (3 * s)).add ((hasDerivAt_pow 3 x).const_mul (4 * t))
  refine h.congr_deriv ?_
  push_cast
  ring

lemma d2 (s t x : ℝ) : HasDerivAt (fun x => 6 * s * x + 12 * t * x ^ 2) (6 * s + 24 * t * x) x := by
  have h := ((hasDerivAt_id x).const_mul (6 * s)).add ((hasDerivAt_pow 2 x).const_mul (12 * t))
  refine h.congr_deriv ?_
  push_cast
  ring

lemma d3 (s t x : ℝ) : HasDerivAt (fun x => 6 * s + 24 * t * x) (24 * t) x := by
  have h := ((hasDerivAt_id x).const_mul (24 * t)).const_add (6 * s)
  refine h.congr_deriv ?_
  ring

lemma d4 (t x : ℝ) : HasDerivAt (fun _ : ℝ => 24 * t) 0 x := hasDerivAt_const x _

lemma norm_phi_le_one (s t : ℝ) : ‖phi s t‖ ≤ 1 := by
  have := norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1) (C := 1)
    (f := fun x => cexp ((ph s t x : ℂ) * I)) (fun x _ => (norm_cexp_mul_I _).le)
  rw [phi]
  simpa using this

lemma phi_bound_t {s t : ℝ} (ht : t ≠ 0) : ‖phi s t‖ ≤ 46 / (24 * |t|) ^ (1 / 4 : ℝ) := by
  have hlam : 0 < 24 * |t| := by positivity
  exact vdc4 (f := ph s t) zero_le_one hlam (fun x _ => d0 s t x) (fun x _ => d1 s t x)
    (fun x _ => d2 s t x) (fun x _ => d3 s t x) (fun x _ => d4 t x)
    (fun x _ => by rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 24)])

lemma phi_bound_s {s t : ℝ} (hs : s ≠ 0) (hst : 8 * |t| ≤ |s|) :
    ‖phi s t‖ ≤ 22 / (3 * |s|) ^ (1 / 3 : ℝ) := by
  have hlam : 0 < 3 * |s| := by positivity
  refine vdc3 (f := ph s t) zero_le_one hlam (fun x _ => d0 s t x) (fun x _ => d1 s t x)
    (fun x _ => d2 s t x) (fun x _ => d3 s t x) (fun x hx => ?_)
  have hx0 : 0 ≤ x := hx.1
  have hx1 : x ≤ 1 := hx.2
  have h1 : |24 * t * x| ≤ 3 * |s| := by
    rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 24), abs_of_nonneg hx0]
    nlinarith [abs_nonneg t]
  rcases abs_le.mp h1 with ⟨h1a, h1b⟩
  rcases le_or_gt 0 s with hs0 | hs0
  · rw [abs_of_nonneg hs0] at h1a h1b ⊢
    rw [le_abs]; left; linarith
  · rw [abs_of_neg hs0] at h1a h1b ⊢
    rw [le_abs]; right; linarith

/-- Uniform decay `‖φ(s,t)‖ ≤ 46 (1 + max(|s|,|t|))^(-1/4)`. -/
lemma phi_decay (s t : ℝ) : ‖phi s t‖ ≤ 46 / (1 + max |s| |t|) ^ (1 / 4 : ℝ) := by
  set m := max |s| |t| with hm
  have hm0 : 0 ≤ m := le_max_of_le_left (abs_nonneg s)
  have h1m : 0 < 1 + m := by linarith
  by_cases hsmall : m ≤ 1
  · have : (1 + m) ^ (1 / 4 : ℝ) ≤ 46 := by
      calc (1 + m) ^ (1 / 4 : ℝ) ≤ (2 : ℝ) ^ (1 / 4 : ℝ) :=
            Real.rpow_le_rpow h1m.le (by linarith) (by norm_num)
        _ ≤ 2 := by
            conv_rhs => rw [← Real.rpow_one (2 : ℝ)]
            exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
        _ ≤ 46 := by norm_num
    have hpos : 0 < (1 + m) ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos h1m _
    rw [le_div_iff₀ hpos]
    nlinarith [norm_phi_le_one s t, norm_nonneg (phi s t)]
  rw [not_le] at hsmall
  by_cases hts : |s| ≤ 8 * |t|
  · -- the quartic term dominates
    have ht : t ≠ 0 := by
      intro h0
      rw [h0, abs_zero] at hts
      have : |s| ≤ 0 := by linarith
      have hs0 : |s| = 0 := le_antisymm this (abs_nonneg s)
      rw [hm, hs0, h0, abs_zero, max_self] at hsmall
      linarith
    have hmt : m ≤ 8 * |t| := max_le hts (by linarith [abs_nonneg t])
    have hle : 1 + m ≤ 24 * |t| := by
      have : 1 < m := hsmall
      linarith
    calc ‖phi s t‖ ≤ 46 / (24 * |t|) ^ (1 / 4 : ℝ) := phi_bound_t ht
      _ ≤ 46 / (1 + m) ^ (1 / 4 : ℝ) := by
          apply div_le_div_of_nonneg_left (by norm_num) (Real.rpow_pos_of_pos h1m _)
          exact Real.rpow_le_rpow h1m.le hle (by norm_num)
  · -- the cubic term dominates
    rw [not_le] at hts
    have hs : s ≠ 0 := by
      intro h0
      rw [h0, abs_zero] at hts
      linarith [abs_nonneg t]
    have hms : m = |s| := max_eq_left (by linarith [abs_nonneg t])
    have hs1 : 1 < |s| := hms ▸ hsmall
    have hle : 1 + m ≤ 3 * |s| := by rw [hms]; linarith
    calc ‖phi s t‖ ≤ 22 / (3 * |s|) ^ (1 / 3 : ℝ) := phi_bound_s hs hts.le
      _ ≤ 46 / (1 + m) ^ (1 / 4 : ℝ) := by
          have h3 : (1 + m) ^ (1 / 4 : ℝ) ≤ (3 * |s|) ^ (1 / 3 : ℝ) := by
            calc (1 + m) ^ (1 / 4 : ℝ) ≤ (3 * |s|) ^ (1 / 4 : ℝ) :=
                  Real.rpow_le_rpow h1m.le hle (by norm_num)
              _ ≤ (3 * |s|) ^ (1 / 3 : ℝ) :=
                  Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
          have hp1 : 0 < (1 + m) ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos h1m _
          calc 22 / (3 * |s|) ^ (1 / 3 : ℝ) ≤ 22 / (1 + m) ^ (1 / 4 : ℝ) :=
                div_le_div_of_nonneg_left (by norm_num) hp1 h3
            _ ≤ 46 / (1 + m) ^ (1 / 4 : ℝ) := by
                apply div_le_div_of_nonneg_right (by norm_num) hp1.le

end OMA.CubeQuartic

/-! ## Conjunct 1 of mo-294247: the `d = 12, p = 3` density by Fourier inversion. -/
namespace OMA.P_mo_294247

open MeasureTheory Complex Filter Module OMA.S_mo_294247 OMA.CubeQuartic OMA.MeasureInversion
open scoped FourierTransform RealInnerProductSpace Topology ENNReal

noncomputable section

abbrev E2 := EuclideanSpace ℝ (Fin 2)

/-- `ℝ × ℝ ≃ᵐ ℝ²` (Euclidean). -/
def e : ℝ × ℝ ≃ᵐ E2 := MeasurableEquiv.finTwoArrow.symm.trans (MeasurableEquiv.toLp 2 (Fin 2 → ℝ))

lemma e_apply (z : ℝ × ℝ) (i : Fin 2) : e z i = ![z.1, z.2] i := rfl

lemma e_mp : MeasurePreserving e volume volume :=
  (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2)).symm.comp
    (volume_preserving_finTwoArrow ℝ).symm

lemma inner_e (z w : ℝ × ℝ) : ⟪e z, e w⟫ = z.1 * w.1 + z.2 * w.2 := by
  simp only [PiLp.inner_apply, Fin.sum_univ_two, e_apply, RCLike.inner_apply, conj_trivial]
  simp [Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

/-- The map `x ↦ (Σ xᵢ³, Σ xᵢ⁴)`. -/
def T (x : Fin 12 → ℝ) : ℝ × ℝ := (∑ i, x i ^ 3, ∑ i, x i ^ 4)

lemma jointLaw_eq : jointLaw 3 12 =
    Measure.map T (Measure.pi fun _ : Fin 12 => volume.restrict (Set.Ioo (0 : ℝ) 1)) := by
  rw [jointLaw]
  congr 1
  funext x
  simp only [T]
  congr 1
  · refine Finset.sum_congr rfl fun i _ => ?_
    exact_mod_cast Real.rpow_natCast (x i) 3
  · refine Finset.sum_congr rfl fun i _ => ?_
    norm_num

lemma measurable_T : Measurable T := by
  unfold T
  fun_prop

instance : IsProbabilityMeasure (jointLaw 3 12) := by
  rw [jointLaw_eq]
  have : ∀ _ : Fin 12, IsProbabilityMeasure (volume.restrict (Set.Ioo (0 : ℝ) 1)) := fun _ =>
    ⟨by simp⟩
  exact Measure.isProbabilityMeasure_map measurable_T.aemeasurable

/-- The pushed-forward law on `ℝ²`. -/
def ν : Measure E2 := Measure.map e (jointLaw 3 12)

instance : IsFiniteMeasure ν := by
  unfold ν
  infer_instance

lemma charFun_ν (w : E2) : charFun ν w = phi (w 0) (w 1) ^ 12 := by
  rw [charFun_apply, ν, integral_map e.measurable.aemeasurable (by fun_prop), jointLaw_eq,
    integral_map measurable_T.aemeasurable (by fun_prop)]
  have hw : w = e (w 0, w 1) := by
    ext i
    fin_cases i <;> rfl
  have hpt : ∀ x : Fin 12 → ℝ, cexp (⟪e (T x), w⟫ * I) =
      ∏ i, cexp ((ph (w 0) (w 1) (x i) : ℂ) * I) := by
    intro x
    rw [← Complex.exp_sum, hw, inner_e]
    congr 1
    simp only [T, ph]
    push_cast
    rw [← Finset.sum_mul]
    congr 1
    rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [e_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  simp_rw [hpt]
  rw [integral_fintype_prod_eq_prod (𝕜 := ℂ) (fun _ y => cexp ((ph (w 0) (w 1) y : ℂ) * I))]
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  congr 1
  rw [phi, intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]

lemma norm_le_sum (w : E2) : ‖w‖ ≤ |w 0| + |w 1| := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
  rw [Real.sqrt_le_left (by positivity)]
  simp only [Real.norm_eq_abs, sq_abs]
  nlinarith [abs_nonneg (w 0), abs_nonneg (w 1), sq_abs (w 0), sq_abs (w 1),
    mul_nonneg (abs_nonneg (w 0)) (abs_nonneg (w 1))]

lemma integrable_charFun_ν : Integrable (charFun ν) := by
  have hint := integrable_one_add_norm (E := E2) (μ := volume) (r := 3)
    (by rw [finrank_euclideanSpace_fin]; norm_num)
  refine (hint.const_mul (46 ^ 12 * 8)).mono' (continuous_charFun).aestronglyMeasurable
    (Eventually.of_forall fun w => ?_)
  rw [charFun_ν, norm_pow]
  set m := max |w 0| |w 1|
  have hm0 : 0 ≤ m := le_max_of_le_left (abs_nonneg _)
  have h1m : 0 < 1 + m := by linarith
  have hd := phi_decay (w 0) (w 1)
  have hw1 : 0 < 1 + ‖w‖ := by positivity
  have hwm : 1 + ‖w‖ ≤ 2 * (1 + m) := by
    have := norm_le_sum w
    have h0 : |w 0| ≤ m := le_max_left _ _
    have h1 : |w 1| ≤ m := le_max_right _ _
    linarith
  -- ‖φ‖^12 ≤ 46^12 / (1+m)^3 ≤ 46^12 * 8 / (1+‖w‖)^3
  have hp : ‖phi (w 0) (w 1)‖ ^ 12 ≤ (46 / (1 + m) ^ (1 / 4 : ℝ)) ^ 12 :=
    pow_le_pow_left₀ (norm_nonneg _) hd 12
  have hq : (46 / (1 + m) ^ (1 / 4 : ℝ)) ^ 12 = 46 ^ 12 / (1 + m) ^ (3 : ℝ) := by
    rw [div_pow, ← Real.rpow_natCast ((1 + m) ^ (1 / 4 : ℝ)), ← Real.rpow_mul h1m.le]
    norm_num
  have hr : 46 ^ 12 / (1 + m) ^ (3 : ℝ) ≤ 46 ^ 12 * 8 * (1 + ‖w‖) ^ (-(3 : ℝ)) := by
    rw [Real.rpow_neg hw1.le, ← div_eq_mul_inv, div_le_div_iff₀ (Real.rpow_pos_of_pos h1m _)
      (Real.rpow_pos_of_pos hw1 _)]
    have : (1 + ‖w‖) ^ (3 : ℝ) ≤ (2 * (1 + m)) ^ (3 : ℝ) :=
      Real.rpow_le_rpow hw1.le hwm (by norm_num)
    rw [Real.mul_rpow (by norm_num) h1m.le] at this
    have h8 : (2 : ℝ) ^ (3 : ℝ) = 8 := by norm_num
    rw [h8] at this
    nlinarith [Real.rpow_pos_of_pos h1m (3 : ℝ)]
  calc ‖phi (w 0) (w 1)‖ ^ 12 ≤ _ := hp
    _ = _ := hq
    _ ≤ _ := hr

end

end OMA.P_mo_294247

namespace OMA.P_mo_294247

open MeasureTheory Complex Filter Module OMA.S_mo_294247 OMA.CubeQuartic OMA.MeasureInversion
open scoped FourierTransform RealInnerProductSpace Topology ENNReal

noncomputable section

lemma cft_eq (s t : ℝ) : cubeFourthTransform s t = phi s t := by
  unfold cubeFourthTransform phi
  congr 1
  funext x
  congr 1
  simp only [ph]
  push_cast
  ring

lemma J_e (a b : ℝ) : J ν (e (a, b)) = (((2 * Real.pi) ^ 2)⁻¹ : ℝ) *
    ∫ z : ℝ × ℝ, cexp (-Complex.I * ((z.1 * a + z.2 * b : ℝ) : ℂ)) *
      cubeFourthTransform z.1 z.2 ^ 12 := by
  set x := e (a, b)
  let F : E2 → ℂ := fun w => cexp (-((⟪w, x⟫ : ℝ) : ℂ) * Complex.I) * charFun ν w
  have h1 : J ν x = ∫ u : E2, F ((2 * Real.pi) • u) := by
    rw [J, Real.fourier_eq]
    congr 1
    funext u
    simp only [F, g, Circle.smul_def, Real.fourierChar_apply, smul_eq_mul, real_inner_smul_left]
    congr 2
    push_cast
    ring
  have h2 : ∫ u : E2, F ((2 * Real.pi) • u) =
      |(((2 * Real.pi) ^ finrank ℝ E2)⁻¹ : ℝ)| • ∫ w : E2, F w :=
    Measure.integral_comp_smul volume F (2 * Real.pi)
  have h3 : ∫ w : E2, F w = ∫ z : ℝ × ℝ, F (e z) := (e_mp.integral_comp' F).symm
  rw [h1, h2, h3, finrank_euclideanSpace_fin, abs_of_pos (by positivity), Complex.real_smul]
  congr 1
  congr 1
  funext z
  simp only [F, x]
  rw [inner_e, charFun_ν, cft_eq]
  have he0 : e z 0 = z.1 := rfl
  have he1 : e z 1 = z.2 := rfl
  rw [he0, he1]
  congr 2
  push_cast
  ring

lemma density_eq (a b : ℝ) : cubeFourthDensity a b = (J ν (e (a, b))).re := by
  rw [J_e, cubeFourthDensity, Complex.re_ofReal_mul, inv_mul_eq_div]

lemma map_withDensity_e (G : E2 → ℝ≥0∞) :
    Measure.map e.symm ((volume : Measure E2).withDensity G) =
      (volume : Measure (ℝ × ℝ)).withDensity (fun z => G (e z)) := by
  ext s hs
  rw [Measure.map_apply e.symm.measurable hs, withDensity_apply _ (e.symm.measurable hs),
    withDensity_apply _ hs]
  have := e_mp.setLIntegral_comp_preimage_emb e.measurableEmbedding G (e.symm ⁻¹' s)
  rw [← this]
  congr 1

/-- **Conjunct 1.** -/
theorem conj1 : IsDensity 3 12 cubeFourthDensity := by
  have hφ := integrable_charFun_ν
  refine ⟨fun a b => by rw [density_eq]; exact J_re_nonneg ν hφ _, ?_, ?_⟩
  · have : (fun x : ℝ × ℝ => cubeFourthDensity x.1 x.2) = fun x => (J ν (e x)).re := by
      funext x; rw [density_eq]
    rw [this]
    exact (Complex.continuous_re.comp (continuous_J ν hφ)).measurable.comp e.measurable
  · have hjl : jointLaw 3 12 = Measure.map e.symm ν := by
      rw [ν, Measure.map_map e.symm.measurable e.measurable]
      simp
    rw [hjl, eq_withDensity ν hφ, map_withDensity_e]
    congr 1
    funext x
    rw [density_eq]

end

end OMA.P_mo_294247


/-! ## Local CLT core: Taylor bound for `e^{iu}`, second-order expansion of a characteristic
function, and `∫ ‖φ(ξ/√d)^d - e^{-Q(ξ)/2}‖ dξ → 0`. -/

namespace OMA.LCLT

open MeasureTheory Complex Filter Set
open scoped RealInnerProductSpace Topology

noncomputable section

/-- `R₁ t = e^{it} - 1 - it`. -/
def R₁ (t : ℝ) : ℂ := cexp (t * I) - 1 - t * I

lemma hasDerivAt_R₁ (t : ℝ) : HasDerivAt R₁ (I * (cexp (t * I) - 1)) t := by
  have h1 : HasDerivAt (fun u : ℝ => cexp (u * I)) (cexp (t * I) * I) t := by
    have := ((hasDerivAt_id (t : ℂ)).mul_const I).cexp
    simpa using this.comp_ofReal
  have h2 : HasDerivAt (fun u : ℝ => (u : ℂ) * I) I t := by
    simpa using ((hasDerivAt_id (t : ℂ)).mul_const I).comp_ofReal
  have := (h1.sub_const 1).sub h2
  refine this.congr_deriv ?_
  ring

/-- `R u = e^{iu} - 1 - iu + u²/2`. -/
def R (u : ℝ) : ℂ := cexp (u * I) - 1 - u * I + (u : ℂ) ^ 2 / 2

lemma hasDerivAt_R (u : ℝ) : HasDerivAt R (I * R₁ u) u := by
  unfold R₁
  have h1 : HasDerivAt (fun u : ℝ => cexp (u * I)) (cexp (u * I) * I) u := by
    have := ((hasDerivAt_id (u : ℂ)).mul_const I).cexp
    simpa using this.comp_ofReal
  have h2 : HasDerivAt (fun u : ℝ => (u : ℂ) * I) I u := by
    simpa using ((hasDerivAt_id (u : ℂ)).mul_const I).comp_ofReal
  have h3 : HasDerivAt (fun u : ℝ => (u : ℂ) ^ 2 / 2) (u : ℂ) u := by
    have := (((hasDerivAt_id (u : ℂ)).pow 2).div_const 2).comp_ofReal
    simpa [mul_comm] using this
  have := ((h1.sub_const 1).sub h2).add h3
  refine this.congr_deriv ?_
  ring_nf
  rw [I_sq]
  ring

lemma norm_exp_sub_one (s : ℝ) : ‖cexp (s * I) - 1‖ ≤ |s| := by
  have := Real.norm_exp_I_mul_ofReal_sub_one_le (x := s)
  rw [mul_comm] at this
  simpa using this

lemma norm_R₁_le (t : ℝ) (ht : 0 ≤ t) : ‖R₁ t‖ ≤ t ^ 2 / 2 := by
  have hR : R₁ t = ∫ s in (0 : ℝ)..t, I * (cexp (s * I) - 1) := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hasDerivAt_R₁ s)]
    · simp [R₁]
    · exact (by fun_prop : Continuous fun s : ℝ => I * (cexp (s * I) - 1)).intervalIntegrable _ _
  rw [hR]
  calc ‖∫ s in (0 : ℝ)..t, I * (cexp (s * I) - 1)‖ ≤ ∫ s in (0 : ℝ)..t, s :=
        intervalIntegral.norm_integral_le_of_norm_le ht
          (Eventually.of_forall fun s hs => by
            rw [norm_mul, norm_I, one_mul]
            have := norm_exp_sub_one s
            rwa [abs_of_pos hs.1] at this)
          (continuous_id.intervalIntegrable _ _)
    _ = t ^ 2 / 2 := by simp [integral_id]

lemma norm_R₁_le' (t : ℝ) (ht : 0 ≤ t) : ‖R₁ t‖ ≤ 2 * t := by
  calc ‖R₁ t‖ = ‖(cexp (t * I) - 1) - t * I‖ := rfl
    _ ≤ ‖cexp (t * I) - 1‖ + ‖(t : ℂ) * I‖ := norm_sub_le _ _
    _ ≤ |t| + |t| := by
        gcongr
        · exact norm_exp_sub_one t
        · simp
    _ = 2 * t := by rw [abs_of_nonneg ht]; ring

lemma R_eq_integral (u : ℝ) : R u = ∫ t in (0 : ℝ)..u, I * R₁ t := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hasDerivAt_R t)]
  · simp [R]
  · exact (by unfold R₁; fun_prop : Continuous fun t : ℝ => I * R₁ t).intervalIntegrable _ _

lemma norm_R_le_of_nonneg (u : ℝ) (hu : 0 ≤ u) : ‖R u‖ ≤ min (u ^ 3) (u ^ 2) := by
  rw [R_eq_integral]
  have hc : Continuous fun t : ℝ => ‖I * R₁ t‖ := by unfold R₁; fun_prop
  refine le_min ?_ ?_
  · calc ‖∫ t in (0 : ℝ)..u, I * R₁ t‖ ≤ ∫ t in (0 : ℝ)..u, t ^ 2 / 2 :=
          intervalIntegral.norm_integral_le_of_norm_le hu
            (Eventually.of_forall fun t ht => by
              rw [norm_mul, norm_I, one_mul]; exact norm_R₁_le t ht.1.le)
            ((by fun_prop : Continuous fun t : ℝ => t ^ 2 / 2).intervalIntegrable _ _)
      _ = u ^ 3 / 6 := by
          rw [intervalIntegral.integral_div, integral_pow]; ring
      _ ≤ u ^ 3 := by nlinarith [pow_nonneg hu 3]
  · calc ‖∫ t in (0 : ℝ)..u, I * R₁ t‖ ≤ ∫ t in (0 : ℝ)..u, 2 * t :=
          intervalIntegral.norm_integral_le_of_norm_le hu
            (Eventually.of_forall fun t ht => by
              rw [norm_mul, norm_I, one_mul]; exact norm_R₁_le' t ht.1.le)
            ((by fun_prop : Continuous fun t : ℝ => 2 * t).intervalIntegrable _ _)
      _ = u ^ 2 := by
          rw [intervalIntegral.integral_const_mul, integral_id]; ring

lemma R_neg (u : ℝ) : R (-u) = (starRingEnd ℂ) (R u) := by
  simp only [R, map_add, map_sub, map_div₀, map_pow, map_one, map_mul, conj_ofReal, conj_I,
    ← Complex.exp_conj, map_ofNat]
  push_cast
  ring_nf

/-- `‖e^{iu} - 1 - iu + u²/2‖ ≤ min(|u|³, u²)`. -/
lemma norm_R_le (u : ℝ) : ‖R u‖ ≤ min (|u| ^ 3) (u ^ 2) := by
  rcases le_or_gt 0 u with hu | hu
  · rw [abs_of_nonneg hu]; exact norm_R_le_of_nonneg u hu
  · have := norm_R_le_of_nonneg (-u) (by linarith)
    rw [R_neg, Complex.norm_conj, neg_sq] at this
    rw [abs_of_neg hu]
    convert this using 2

end

end OMA.LCLT

namespace OMA.LCLT

open MeasureTheory Complex Filter Set
open scoped RealInnerProductSpace Topology

noncomputable section

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

/-- The covariance form `Q ξ = ∫ ⟪x, ξ⟫²`. -/
def Q (ν : Measure V) (ξ : V) : ℝ := ∫ x, ⟪x, ξ⟫ ^ 2 ∂ν

/-- The Taylor error weight `Er r = ∫ min(r ‖x‖³, ‖x‖²)`. -/
def Er (ν : Measure V) (r : ℝ) : ℝ := ∫ x, min (r * ‖x‖ ^ 3) (‖x‖ ^ 2) ∂ν

variable (ν : Measure V) [IsProbabilityMeasure ν]

lemma integrable_norm_of_sq (h2 : Integrable (fun x => ‖x‖ ^ 2) ν) :
    Integrable (fun x => ‖x‖) ν := by
  refine ((h2.add (integrable_const (1 : ℝ)))).mono' (by fun_prop) (Eventually.of_forall fun x => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg x)]
  simp only [Pi.add_apply]
  nlinarith [sq_nonneg (‖x‖ - 1)]

lemma integrable_inner (h2 : Integrable (fun x => ‖x‖ ^ 2) ν) (ξ : V) :
    Integrable (fun x => ⟪x, ξ⟫) ν := by
  refine ((integrable_norm_of_sq ν h2).mul_const ‖ξ‖).mono' (by fun_prop)
    (Eventually.of_forall fun x => ?_)
  rw [Real.norm_eq_abs]
  exact abs_real_inner_le_norm x ξ

lemma integrable_inner_sq (h2 : Integrable (fun x => ‖x‖ ^ 2) ν) (ξ : V) :
    Integrable (fun x => ⟪x, ξ⟫ ^ 2) ν := by
  refine (h2.mul_const (‖ξ‖ ^ 2)).mono' (by fun_prop) (Eventually.of_forall fun x => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← mul_pow, ← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm x ξ) 2

lemma Q_le (h2 : Integrable (fun x => ‖x‖ ^ 2) ν) (ξ : V) :
    Q ν ξ ≤ (∫ x, ‖x‖ ^ 2 ∂ν) * ‖ξ‖ ^ 2 := by
  rw [Q, ← integral_mul_const]
  refine integral_mono (integrable_inner_sq ν h2 ξ) (h2.mul_const _) fun x => ?_
  rw [← mul_pow, ← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm x ξ) 2

lemma Q_nonneg (ξ : V) : 0 ≤ Q ν ξ := integral_nonneg fun x => sq_nonneg _

lemma Q_smul (t : ℝ) (ξ : V) : Q ν (t • ξ) = t ^ 2 * Q ν ξ := by
  rw [Q, Q, ← integral_const_mul]
  congr 1
  funext x
  rw [real_inner_smul_right]
  ring

/-- **Second-order expansion** of a centred characteristic function. -/
lemma charFun_taylor (h2 : Integrable (fun x => ‖x‖ ^ 2) ν) (h0 : ∀ ξ, ∫ x, ⟪x, ξ⟫ ∂ν = 0)
    (ξ : V) : ‖charFun ν ξ - (1 - (Q ν ξ / 2 : ℝ))‖ ≤ ‖ξ‖ ^ 2 * Er ν ‖ξ‖ := by
  have hI1 := integrable_inner ν h2 ξ
  have hI2 := integrable_inner_sq ν h2 ξ
  have hexp : Integrable (fun x => cexp (⟪x, ξ⟫ * I)) ν :=
    (integrable_const (1 : ℝ)).mono' (by fun_prop)
      (Eventually.of_forall fun x => by rw [Complex.norm_exp_ofReal_mul_I])
  have hsq : Integrable (fun x => ((⟪x, ξ⟫ : ℂ) ^ 2 / 2)) ν := by
    simp_rw [← Complex.ofReal_pow]
    exact hI2.ofReal.div_const _
  have hR : ∫ x, R ⟪x, ξ⟫ ∂ν = (∫ x, cexp (⟪x, ξ⟫ * I) ∂ν) - ∫ _x, (1 : ℂ) ∂ν -
      ∫ x, ((⟪x, ξ⟫ : ℂ) * I) ∂ν + ∫ x, ((⟪x, ξ⟫ : ℂ) ^ 2 / 2) ∂ν := by
    simp only [R]
    rw [integral_add, integral_sub, integral_sub]
    all_goals first
      | exact hexp
      | exact integrable_const _
      | exact hsq
      | exact (hI1.ofReal).mul_const _
      | exact hexp.sub (integrable_const _)
      | exact (hexp.sub (integrable_const _)).sub ((hI1.ofReal).mul_const _)
  have e2 : ∫ x, ((⟪x, ξ⟫ : ℂ) * I) ∂ν = 0 := by
    rw [integral_mul_const, integral_complex_ofReal, h0 ξ]; simp
  have e3 : ∫ x, ((⟪x, ξ⟫ : ℂ) ^ 2 / 2) ∂ν = ((Q ν ξ / 2 : ℝ) : ℂ) := by
    rw [integral_div]
    simp_rw [← Complex.ofReal_pow]
    rw [integral_complex_ofReal, Q]
    push_cast
    ring
  have hrep : charFun ν ξ - (1 - (Q ν ξ / 2 : ℝ)) = ∫ x, R ⟪x, ξ⟫ ∂ν := by
    rw [hR, e2, e3, charFun_apply]
    simp
    ring
  rw [hrep]
  have hb : ∀ x, ‖R ⟪x, ξ⟫‖ ≤ ‖ξ‖ ^ 2 * min (‖ξ‖ * ‖x‖ ^ 3) (‖x‖ ^ 2) := by
    intro x
    have h := norm_R_le ⟪x, ξ⟫
    have hc := abs_real_inner_le_norm x ξ
    refine h.trans ?_
    rw [mul_min_of_nonneg _ _ (sq_nonneg _)]
    apply min_le_min
    · calc |⟪x, ξ⟫| ^ 3 ≤ (‖x‖ * ‖ξ‖) ^ 3 := pow_le_pow_left₀ (abs_nonneg _) hc 3
        _ = ‖ξ‖ ^ 2 * (‖ξ‖ * ‖x‖ ^ 3) := by ring
    · calc ⟪x, ξ⟫ ^ 2 = |⟪x, ξ⟫| ^ 2 := (sq_abs _).symm
        _ ≤ (‖x‖ * ‖ξ‖) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hc 2
        _ = ‖ξ‖ ^ 2 * ‖x‖ ^ 2 := by ring
  have hmin : Integrable (fun x => min (‖ξ‖ * ‖x‖ ^ 3) (‖x‖ ^ 2)) ν :=
    h2.mono' (by fun_prop) (Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs, abs_of_nonneg (le_min (by positivity) (by positivity))]
      exact min_le_right _ _)
  calc ‖∫ x, R ⟪x, ξ⟫ ∂ν‖ ≤ ∫ x, ‖ξ‖ ^ 2 * min (‖ξ‖ * ‖x‖ ^ 3) (‖x‖ ^ 2) ∂ν :=
        norm_integral_le_of_norm_le (hmin.const_mul _) (Eventually.of_forall hb)
    _ = ‖ξ‖ ^ 2 * Er ν ‖ξ‖ := by rw [integral_const_mul, Er]

lemma Er_nonneg {r : ℝ} (hr : 0 ≤ r) : 0 ≤ Er ν r :=
  integral_nonneg fun x => le_min (by positivity) (by positivity)

lemma tendsto_Er (h2 : Integrable (fun x => ‖x‖ ^ 2) ν) :
    Tendsto (Er ν) (𝓝[≥] 0) (𝓝 0) := by
  have key : Tendsto (fun r : ℝ => ∫ x, min (r * ‖x‖ ^ 3) (‖x‖ ^ 2) ∂ν) (𝓝[≥] (0 : ℝ))
      (𝓝 (∫ x, min (0 * ‖x‖ ^ 3) (‖x‖ ^ 2) ∂ν)) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun x => ‖x‖ ^ 2)
    · exact Eventually.of_forall fun r => (by fun_prop : Continuous fun x : V =>
        min (r * ‖x‖ ^ 3) (‖x‖ ^ 2)).aestronglyMeasurable
    · filter_upwards [self_mem_nhdsWithin] with r (hr : 0 ≤ r)
      exact Eventually.of_forall fun x => by
        rw [Real.norm_eq_abs, abs_of_nonneg (le_min (by positivity) (by positivity))]
        exact min_le_right _ _
    · exact h2
    · refine Eventually.of_forall fun x => ?_
      have : Continuous fun r : ℝ => min (r * ‖x‖ ^ 3) (‖x‖ ^ 2) := by fun_prop
      exact (this.tendsto 0).mono_left nhdsWithin_le_nhds
  have hz : ∫ x, min (0 * ‖x‖ ^ 3) (‖x‖ ^ 2) ∂ν = 0 := by simp
  rw [hz] at key
  exact key

/-- `‖a^d - b^d‖ ≤ d ‖a - b‖` in the unit disc. -/
lemma norm_pow_sub_pow_le {a b : ℂ} (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) (d : ℕ) :
    ‖a ^ d - b ^ d‖ ≤ d * ‖a - b‖ := by
  induction d with
  | zero => simp
  | succ d ih =>
    have e : a ^ (d + 1) - b ^ (d + 1) = a * (a ^ d - b ^ d) + (a - b) * b ^ d := by ring
    rw [e]
    calc ‖a * (a ^ d - b ^ d) + (a - b) * b ^ d‖ ≤ ‖a * (a ^ d - b ^ d)‖ + ‖(a - b) * b ^ d‖ :=
          norm_add_le _ _
      _ ≤ 1 * (d * ‖a - b‖) + ‖a - b‖ * 1 := by
          rw [norm_mul, norm_mul, norm_pow]
          gcongr
          exact pow_le_one₀ (norm_nonneg _) hb
      _ = (d + 1 : ℕ) * ‖a - b‖ := by push_cast; ring

end

end OMA.LCLT

namespace OMA.LCLT

open MeasureTheory Complex Filter Set Module
open scoped RealInnerProductSpace Topology

noncomputable section

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

variable (ν : Measure V) [IsProbabilityMeasure ν]

lemma integrable_gaussV {c : ℝ} (hc : 0 < c) :
    Integrable (fun u : V => Real.exp (-c * ‖u‖ ^ 2)) := by
  have h := GaussianFourier.integrable_cexp_neg_mul_sq_norm_add (V := V)
    (show 0 < (c : ℂ).re by simpa using hc) 0 (0 : V)
  refine h.norm.congr (Eventually.of_forall fun u => ?_)
  dsimp only
  rw [Complex.norm_exp]
  congr 1
  simp [← Complex.ofReal_pow]

/-- Pointwise convergence `φ(ξ/√d)^d → e^{-Q(ξ)/2}`. -/
lemma tendsto_pointwise (h2 : Integrable (fun x => ‖x‖ ^ 2) ν) (h0 : ∀ ξ, ∫ x, ⟪x, ξ⟫ ∂ν = 0)
    (ξ : V) : Tendsto (fun d : ℕ => ‖charFun ν ((Real.sqrt d)⁻¹ • ξ) ^ d -
      cexp (-(Q ν ξ / 2 : ℝ))‖) atTop (𝓝 0) := by
  have hQ0 := Q_nonneg ν ξ
  -- the bound d‖a - b‖ ≤ ‖ξ‖² Er(‖ξ‖/√d) + Q²/(4d)
  have hbound : ∀ᶠ d : ℕ in atTop, ‖charFun ν ((Real.sqrt d)⁻¹ • ξ) ^ d -
      cexp (-(Q ν ξ / 2 : ℝ))‖ ≤ ‖ξ‖ ^ 2 * Er ν (‖ξ‖ / Real.sqrt d) + (Q ν ξ) ^ 2 / (4 * d) := by
    filter_upwards [eventually_ge_atTop (⌈Q ν ξ⌉₊ + 1)] with d hd
    have hd1 : (1 : ℝ) ≤ d := by
      have : 1 ≤ d := le_trans (Nat.le_add_left 1 _) hd
      exact_mod_cast this
    have hdpos : (0 : ℝ) < d := by linarith
    have hsq : Real.sqrt d ^ 2 = d := Real.sq_sqrt hdpos.le
    have hsqpos : 0 < Real.sqrt d := Real.sqrt_pos.mpr hdpos
    set s := (Real.sqrt d)⁻¹ with hs
    have hs2 : s ^ 2 = 1 / d := by rw [hs, inv_pow, hsq, one_div]
    set a := charFun ν (s • ξ)
    set t := Q ν ξ / (2 * d) with ht
    have ht0 : 0 ≤ t := by positivity
    have ht1 : t ≤ 1 := by
      rw [ht, div_le_one (by positivity)]
      have : Q ν ξ ≤ ⌈Q ν ξ⌉₊ := Nat.le_ceil _
      have : (⌈Q ν ξ⌉₊ : ℝ) + 1 ≤ d := by exact_mod_cast hd
      linarith
    set b : ℂ := ((Real.exp (-t) : ℝ) : ℂ)
    have hbd : b ^ d = cexp (-(Q ν ξ / 2 : ℝ)) := by
      show ((Real.exp (-t) : ℝ) : ℂ) ^ d = _
      rw [Complex.ofReal_exp, ← Complex.exp_nat_mul]
      congr 1
      rw [ht]
      have hdc : (d : ℂ) ≠ 0 := by exact_mod_cast hdpos.ne'
      push_cast
      field_simp
    have ha1 : ‖a‖ ≤ 1 := norm_charFun_le_one _
    have hb1 : ‖b‖ ≤ 1 := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      exact Real.exp_le_one_iff.mpr (by linarith)
    have hQs : Q ν (s • ξ) = Q ν ξ / d := by rw [Q_smul, hs2]; ring
    have h1 : ‖a - (1 - (Q ν (s • ξ) / 2 : ℝ))‖ ≤ ‖ξ‖ ^ 2 / d * Er ν (‖ξ‖ / Real.sqrt d) := by
      have := charFun_taylor ν h2 h0 (s • ξ)
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hsqpos)] at this
      convert this using 2
      · rw [mul_pow, inv_pow, hsq]; ring
      · rw [div_eq_inv_mul]
    have h2' : ‖((1 - (Q ν (s • ξ) / 2 : ℝ) : ℝ) : ℂ) - b‖ ≤ t ^ 2 := by
      rw [hQs, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
      have := Real.abs_exp_sub_one_sub_id_le (x := -t) (by rw [abs_neg, abs_of_nonneg ht0]; exact ht1)
      rw [show 1 - Q ν ξ / d / 2 - Real.exp (-t) = -(Real.exp (-t) - 1 - -t) by rw [ht]; field_simp; ring,
        abs_neg]
      simpa using this
    calc ‖a ^ d - cexp (-(Q ν ξ / 2 : ℝ))‖ = ‖a ^ d - b ^ d‖ := by rw [hbd]
      _ ≤ d * ‖a - b‖ := norm_pow_sub_pow_le ha1 hb1 d
      _ ≤ d * (‖ξ‖ ^ 2 / d * Er ν (‖ξ‖ / Real.sqrt d) + t ^ 2) := by
          gcongr
          calc ‖a - b‖ = ‖(a - (1 - (Q ν (s • ξ) / 2 : ℝ))) +
                (((1 - (Q ν (s • ξ) / 2 : ℝ) : ℝ) : ℂ) - b)‖ := by push_cast; ring_nf
            _ ≤ _ := norm_add_le _ _
            _ ≤ _ := add_le_add h1 h2'
      _ = ‖ξ‖ ^ 2 * Er ν (‖ξ‖ / Real.sqrt d) + (Q ν ξ) ^ 2 / (4 * d) := by
          rw [ht]; field_simp; ring
  -- the bound tends to 0
  have hEr : Tendsto (fun d : ℕ => Er ν (‖ξ‖ / Real.sqrt d)) atTop (𝓝 0) := by
    refine (tendsto_Er ν h2).comp (tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩)
    · have : Tendsto (fun d : ℕ => Real.sqrt d) atTop atTop :=
        Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
      simpa [div_eq_mul_inv] using this.inv_tendsto_atTop.const_mul ‖ξ‖
    · exact Eventually.of_forall fun d => Set.mem_Ici.mpr (by positivity)
  have hlim : Tendsto (fun d : ℕ => ‖ξ‖ ^ 2 * Er ν (‖ξ‖ / Real.sqrt d) + (Q ν ξ) ^ 2 / (4 * d))
      atTop (𝓝 0) := by
    have h3 : Tendsto (fun d : ℕ => (Q ν ξ) ^ 2 / (4 * (d : ℝ))) atTop (𝓝 0) := by
      have := (tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop (by norm_num : (0 : ℝ) < 4)
      exact tendsto_const_nhds.div_atTop this
    simpa using (hEr.const_mul (‖ξ‖ ^ 2)).add h3
  exact squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) hbound hlim

end

end OMA.LCLT

namespace OMA.LCLT

open MeasureTheory Complex Filter Set Module
open scoped RealInnerProductSpace Topology

noncomputable section

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

variable (ν : Measure V) [IsProbabilityMeasure ν]

/-- Near `0`, `‖φ(η)‖ ≤ e^{-Q(η)/4}`. -/
lemma exists_small_bound (h2 : Integrable (fun x => ‖x‖ ^ 2) ν)
    (h0 : ∀ ξ, ∫ x, ⟪x, ξ⟫ ∂ν = 0) {c : ℝ} (hc : 0 < c) (hQ : ∀ ξ, c * ‖ξ‖ ^ 2 ≤ Q ν ξ) :
    ∃ δ > 0, ∀ η : V, ‖η‖ ≤ δ → ‖charFun ν η‖ ≤ Real.exp (-(Q ν η / 4)) := by
  set M := ∫ x, ‖x‖ ^ 2 ∂ν
  have hM : 0 ≤ M := integral_nonneg fun x => sq_nonneg _
  obtain ⟨δ₁, hδ₁, hE⟩ : ∃ δ₁ > 0, ∀ r, 0 ≤ r → r < δ₁ → Er ν r < c / 4 := by
    obtain ⟨ε, hε, hball⟩ := Metric.tendsto_nhdsWithin_nhds.mp (tendsto_Er ν h2) (c / 4)
      (by positivity)
    refine ⟨ε, hε, fun r hr hrε => ?_⟩
    have := hball (Set.mem_Ici.mpr hr) (by rw [Real.dist_eq, sub_zero, abs_of_nonneg hr]; exact hrε)
    rw [Real.dist_eq, sub_zero] at this
    exact lt_of_le_of_lt (le_abs_self _) this
  set δ := min (δ₁ / 2) (Real.sqrt (2 / (M + 1))) with hδ
  have hδpos : 0 < δ := lt_min (by linarith) (Real.sqrt_pos.mpr (by positivity))
  refine ⟨δ, hδpos, fun η hη => ?_⟩
  have hη1 : ‖η‖ < δ₁ := lt_of_le_of_lt (hη.trans (min_le_left _ _)) (by linarith)
  have hQη : Q ν η ≤ 2 := by
    have h1 := Q_le ν h2 η
    have h2' : ‖η‖ ^ 2 ≤ 2 / (M + 1) := by
      have := hη.trans (min_le_right _ _)
      calc ‖η‖ ^ 2 ≤ Real.sqrt (2 / (M + 1)) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) this 2
        _ = 2 / (M + 1) := Real.sq_sqrt (by positivity)
    calc Q ν η ≤ M * ‖η‖ ^ 2 := h1
      _ ≤ (M + 1) * (2 / (M + 1)) := by
          apply mul_le_mul (by linarith) h2' (sq_nonneg _) (by linarith)
      _ = 2 := by field_simp
  have hT := charFun_taylor ν h2 h0 η
  have hEη := hE ‖η‖ (norm_nonneg _) hη1
  have h1 : ‖charFun ν η‖ ≤ (1 - Q ν η / 2) + ‖η‖ ^ 2 * Er ν ‖η‖ := by
    have : ‖((1 - Q ν η / 2 : ℝ) : ℂ)‖ = 1 - Q ν η / 2 := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
    calc ‖charFun ν η‖ = ‖(charFun ν η - (1 - (Q ν η / 2 : ℝ))) + ((1 - Q ν η / 2 : ℝ) : ℂ)‖ := by
          push_cast; ring_nf
      _ ≤ ‖charFun ν η - (1 - (Q ν η / 2 : ℝ))‖ + ‖((1 - Q ν η / 2 : ℝ) : ℂ)‖ := norm_add_le _ _
      _ ≤ ‖η‖ ^ 2 * Er ν ‖η‖ + (1 - Q ν η / 2) := by rw [this]; exact add_le_add hT le_rfl
      _ = _ := by ring
  have h2'' : ‖η‖ ^ 2 * Er ν ‖η‖ ≤ Q ν η / 4 := by
    calc ‖η‖ ^ 2 * Er ν ‖η‖ ≤ ‖η‖ ^ 2 * (c / 4) :=
          mul_le_mul_of_nonneg_left hEη.le (sq_nonneg _)
      _ ≤ Q ν η / 4 := by have := hQ η; linarith
  calc ‖charFun ν η‖ ≤ 1 + (-(Q ν η / 4)) := by linarith
    _ ≤ Real.exp (-(Q ν η / 4)) := by
        have := Real.add_one_le_exp (-(Q ν η / 4)); linarith

/-- **Local CLT core.** -/
theorem lclt_core (h2 : Integrable (fun x => ‖x‖ ^ 2) ν) (h0 : ∀ ξ, ∫ x, ⟪x, ξ⟫ ∂ν = 0)
    {c : ℝ} (hc : 0 < c) (hQ : ∀ ξ, c * ‖ξ‖ ^ 2 ≤ Q ν ξ) {m₀ : ℕ}
    (hm : Integrable (fun ξ => ‖charFun ν ξ‖ ^ m₀))
    (hρ : ∀ δ > 0, ∃ ρ < 1, ∀ ξ : V, δ ≤ ‖ξ‖ → ‖charFun ν ξ‖ ≤ ρ) :
    Tendsto (fun d : ℕ => ∫ ξ, ‖charFun ν ((Real.sqrt d)⁻¹ • ξ) ^ d -
      cexp (-(Q ν ξ / 2 : ℝ))‖) atTop (𝓝 0) := by
  obtain ⟨δ, hδ, hsmall⟩ := exists_small_bound ν h2 h0 hc hQ
  obtain ⟨ρ₀, hρ₀, hρb⟩ := hρ δ hδ
  set ρ := max ρ₀ (1 / 2) with hρdef
  have hρ1 : ρ < 1 := max_lt hρ₀ (by norm_num)
  have hρ0 : 0 < ρ := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
  have hρbound : ∀ ξ : V, δ ≤ ‖ξ‖ → ‖charFun ν ξ‖ ≤ ρ := fun ξ h => (hρb ξ h).trans (le_max_left _ _)
  set n := finrank ℝ V
  set C := ∫ ξ, ‖charFun ν ξ‖ ^ m₀
  have hC : 0 ≤ C := integral_nonneg fun _ => by positivity
  -- abbreviations
  let a : ℕ → V → ℂ := fun d ξ => charFun ν ((Real.sqrt d)⁻¹ • ξ)
  let G : V → ℂ := fun ξ => cexp (-(Q ν ξ / 2 : ℝ))
  have hGn : ∀ ξ, ‖G ξ‖ = Real.exp (-(Q ν ξ / 2)) := fun ξ => by
    simp only [G]; rw [← Complex.ofReal_neg, Complex.norm_exp_ofReal]
  have hGle : ∀ ξ, ‖G ξ‖ ≤ Real.exp (-(c / 2) * ‖ξ‖ ^ 2) := fun ξ => by
    rw [hGn]; apply Real.exp_le_exp.mpr; have := hQ ξ; nlinarith
  have hQcont : Continuous (Q ν) := by
    refine continuous_iff_continuousAt.2 fun ξ₀ => ?_
    refine continuousAt_of_dominated (bound := fun x => ‖x‖ ^ 2 * (‖ξ₀‖ + 1) ^ 2) ?_ ?_
      (h2.mul_const _) ?_
    · exact Eventually.of_forall fun ξ =>
        (by fun_prop : Continuous fun x : V => ⟪x, ξ⟫ ^ 2).aestronglyMeasurable
    · filter_upwards [Metric.ball_mem_nhds ξ₀ one_pos] with ξ hξ
      refine Eventually.of_forall fun x => ?_
      have hξn : ‖ξ‖ ≤ ‖ξ₀‖ + 1 := by
        have h3 := norm_sub_norm_le ξ ξ₀
        rw [Metric.mem_ball, dist_eq_norm] at hξ
        linarith
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs, ← mul_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) ((abs_real_inner_le_norm x ξ).trans
        (mul_le_mul_of_nonneg_left hξn (norm_nonneg _))) 2
    · exact Eventually.of_forall fun x =>
        (by fun_prop : Continuous fun ξ : V => ⟪x, ξ⟫ ^ 2).continuousAt
  have hacont : ∀ d : ℕ, Continuous (a d) := fun d =>
    (continuous_charFun (μ := ν)).comp (continuous_const_smul _)
  have hGcont : Continuous G := by
    simp only [G]
    exact Complex.continuous_exp.comp (continuous_ofReal.comp (hQcont.div_const 2)).neg
  have ha1 : ∀ d ξ, ‖a d ξ‖ ≤ 1 := fun d ξ => norm_charFun_le_one _
  -- inside the ball of radius δ√d
  have hin : ∀ d : ℕ, 0 < d → ∀ ξ : V, ‖ξ‖ ≤ δ * Real.sqrt d →
      ‖a d ξ‖ ^ d ≤ Real.exp (-(c / 4) * ‖ξ‖ ^ 2) := by
    intro d hd ξ hξ
    have hdpos : (0 : ℝ) < d := by exact_mod_cast hd
    have hsq : 0 < Real.sqrt d := Real.sqrt_pos.mpr hdpos
    have hη : ‖(Real.sqrt d)⁻¹ • ξ‖ ≤ δ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hsq), inv_mul_le_iff₀ hsq]
      linarith
    have h1 := hsmall _ hη
    have hQs : Q ν ((Real.sqrt d)⁻¹ • ξ) = Q ν ξ / d := by
      rw [Q_smul, inv_pow, Real.sq_sqrt hdpos.le]; field_simp
    rw [hQs] at h1
    calc ‖a d ξ‖ ^ d ≤ (Real.exp (-(Q ν ξ / d / 4))) ^ d :=
          pow_le_pow_left₀ (norm_nonneg _) h1 d
      _ = Real.exp (-(Q ν ξ / 4)) := by
          rw [← Real.exp_nat_mul]; congr 1; field_simp
      _ ≤ Real.exp (-(c / 4) * ‖ξ‖ ^ 2) := by
          apply Real.exp_le_exp.mpr; have := hQ ξ; nlinarith
  have hout : ∀ d : ℕ, 0 < d → ∀ ξ : V, δ * Real.sqrt d < ‖ξ‖ → ‖a d ξ‖ ≤ ρ := by
    intro d hd ξ hξ
    have hdpos : (0 : ℝ) < d := by exact_mod_cast hd
    have hsq : 0 < Real.sqrt d := Real.sqrt_pos.mpr hdpos
    apply hρbound
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hsq), le_inv_mul_iff₀ hsq]
    linarith
  -- the pieces
  let S : ℕ → Set V := fun d => {ξ | ‖ξ‖ ≤ δ * Real.sqrt d}
  have hSm : ∀ d, MeasurableSet (S d) := fun d =>
    (isClosed_le continuous_norm continuous_const).measurableSet
  let F : ℕ → V → ℝ := fun d ξ => ‖a d ξ ^ d - G ξ‖
  have hFcont : ∀ d, Continuous (F d) := fun d => by
    simp only [F]; exact (((hacont d).pow d).sub hGcont).norm
  have hgauss4 := integrable_gaussV (V := V) (show 0 < c / 4 by positivity)
  have hgauss2 := integrable_gaussV (V := V) (show 0 < c / 2 by positivity)
  -- (A) the inner part
  have hA : Tendsto (fun d => ∫ ξ, (S d).indicator (F d) ξ) atTop (𝓝 0) := by
    have key : Tendsto (fun d => ∫ ξ, (S d).indicator (F d) ξ) atTop (𝓝 (∫ ξ : V, (0 : ℝ))) := by
      apply tendsto_integral_filter_of_dominated_convergence
        (fun ξ => 2 * Real.exp (-(c / 4) * ‖ξ‖ ^ 2))
      · exact Eventually.of_forall fun d => ((hFcont d).aestronglyMeasurable.indicator (hSm d))
      · filter_upwards [eventually_gt_atTop 0] with d hd
        refine Eventually.of_forall fun ξ => ?_
        by_cases hξ : ξ ∈ S d
        · rw [indicator_of_mem hξ, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
          calc F d ξ ≤ ‖a d ξ ^ d‖ + ‖G ξ‖ := norm_sub_le _ _
            _ ≤ Real.exp (-(c / 4) * ‖ξ‖ ^ 2) + Real.exp (-(c / 2) * ‖ξ‖ ^ 2) := by
                rw [norm_pow]; exact add_le_add (hin d hd ξ hξ) (hGle ξ)
            _ ≤ 2 * Real.exp (-(c / 4) * ‖ξ‖ ^ 2) := by
                have : Real.exp (-(c / 2) * ‖ξ‖ ^ 2) ≤ Real.exp (-(c / 4) * ‖ξ‖ ^ 2) :=
                  Real.exp_le_exp.mpr (by nlinarith [sq_nonneg ‖ξ‖])
                linarith
        · rw [indicator_of_notMem hξ, norm_zero]; positivity
      · exact hgauss4.const_mul 2
      · refine Eventually.of_forall fun ξ => ?_
        have hp := tendsto_pointwise ν h2 h0 ξ
        refine squeeze_zero (fun d => ?_) (fun d => ?_) hp
        · exact indicator_nonneg (fun _ _ => norm_nonneg _) _
        · exact indicator_le_self' (fun _ _ => norm_nonneg _) ξ
    simpa using key
  -- (B) the outer Gaussian tail
  have hT : Tendsto (fun d => ∫ ξ, (S d)ᶜ.indicator (fun ξ => Real.exp (-(c / 2) * ‖ξ‖ ^ 2)) ξ)
      atTop (𝓝 0) := by
    have key : Tendsto (fun d => ∫ ξ, (S d)ᶜ.indicator
        (fun ξ => Real.exp (-(c / 2) * ‖ξ‖ ^ 2)) ξ) atTop (𝓝 (∫ ξ : V, (0 : ℝ))) := by
      apply tendsto_integral_of_dominated_convergence (fun ξ => Real.exp (-(c / 2) * ‖ξ‖ ^ 2))
      · exact fun d => (hgauss2.aestronglyMeasurable.indicator (hSm d).compl)
      · exact hgauss2
      · intro d
        refine Eventually.of_forall fun ξ => ?_
        rw [Real.norm_eq_abs, abs_of_nonneg (indicator_nonneg (fun _ _ => (Real.exp_pos _).le) _)]
        exact indicator_le_self' (fun _ _ => (Real.exp_pos _).le) ξ
      · refine Eventually.of_forall fun ξ => ?_
        have hev : ∀ᶠ d : ℕ in atTop, ξ ∈ S d := by
          have : Tendsto (fun d : ℕ => δ * Real.sqrt d) atTop atTop :=
            (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).const_mul_atTop hδ
          exact this.eventually_ge_atTop ‖ξ‖
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [hev] with d hd
        rw [indicator_of_notMem (show ξ ∉ (S d)ᶜ from fun h => h hd)]
    simpa using key
  -- (C) the outer characteristic-function part
  have hscale : ∀ d : ℕ, 0 < d → ∫ ξ, ‖a d ξ‖ ^ m₀ = Real.sqrt d ^ n * C := by
    intro d hd
    have hdpos : (0 : ℝ) < d := by exact_mod_cast hd
    have := Measure.integral_comp_smul (μ := (volume : Measure V))
      (fun ξ => ‖charFun ν ξ‖ ^ m₀) (Real.sqrt d)⁻¹
    rw [this, inv_pow, inv_inv, abs_of_pos (by positivity), smul_eq_mul]
  have hR : Tendsto (fun d : ℕ => ρ ^ (d - m₀) * (Real.sqrt d ^ n * C)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun d : ℕ => (d : ℝ) ^ n * ρ ^ d) atTop (𝓝 0) :=
      tendsto_pow_const_mul_const_pow_of_abs_lt_one n (by rw [abs_of_pos hρ0]; exact hρ1)
    have h2' : Tendsto (fun d : ℕ => (d : ℝ) ^ n * ρ ^ d * (C / ρ ^ m₀)) atTop (𝓝 0) := by
      simpa using h1.mul_const (C / ρ ^ m₀)
    refine squeeze_zero' (Eventually.of_forall fun d => by positivity) ?_ h2'
    filter_upwards [eventually_ge_atTop m₀] with d hd
    have hsqle : Real.sqrt d ^ n ≤ (d : ℝ) ^ n := by
      apply pow_le_pow_left₀ (Real.sqrt_nonneg _)
      rcases Nat.eq_zero_or_pos d with h | h
      · subst h; simp
      · have : (1 : ℝ) ≤ d := by exact_mod_cast h
        calc Real.sqrt d ≤ Real.sqrt d * Real.sqrt d := by
              nlinarith [Real.one_le_sqrt.mpr this, Real.sqrt_nonneg (d : ℝ)]
          _ = d := Real.mul_self_sqrt (by positivity)
    have hpow : ρ ^ (d - m₀) = ρ ^ d / ρ ^ m₀ := by
      rw [eq_div_iff (pow_ne_zero _ hρ0.ne'), ← pow_add, Nat.sub_add_cancel hd]
    rw [hpow]
    calc ρ ^ d / ρ ^ m₀ * (Real.sqrt d ^ n * C) ≤ ρ ^ d / ρ ^ m₀ * ((d : ℝ) ^ n * C) := by
          gcongr
      _ = (d : ℝ) ^ n * ρ ^ d * (C / ρ ^ m₀) := by ring
  -- (D) the pointwise split and the squeeze
  have hsplit : ∀ᶠ d : ℕ in atTop, ∫ ξ, F d ξ ≤ (∫ ξ, (S d).indicator (F d) ξ) +
      ρ ^ (d - m₀) * (Real.sqrt d ^ n * C) +
      ∫ ξ, (S d)ᶜ.indicator (fun ξ => Real.exp (-(c / 2) * ‖ξ‖ ^ 2)) ξ := by
    filter_upwards [eventually_ge_atTop (max m₀ 1)] with d hd
    have hd0 : 0 < d := lt_of_lt_of_le (by norm_num) (le_trans (le_max_right _ _) hd)
    have hdm : m₀ ≤ d := le_trans (le_max_left _ _) hd
    have hint_am : Integrable (fun ξ => ‖a d ξ‖ ^ m₀) :=
      hm.comp_smul (inv_ne_zero (Real.sqrt_pos.mpr (by exact_mod_cast hd0)).ne')
    have hFle : ∀ ξ, F d ξ ≤ ‖a d ξ‖ ^ m₀ + Real.exp (-(c / 2) * ‖ξ‖ ^ 2) := fun ξ => by
      calc F d ξ ≤ ‖a d ξ ^ d‖ + ‖G ξ‖ := norm_sub_le _ _
        _ ≤ ‖a d ξ‖ ^ m₀ + Real.exp (-(c / 2) * ‖ξ‖ ^ 2) := by
            rw [norm_pow]
            exact add_le_add (pow_le_pow_of_le_one (norm_nonneg _) (ha1 d ξ) hdm) (hGle ξ)
    have hFint : Integrable (F d) :=
      (hint_am.add hgauss2).mono' (hFcont d).aestronglyMeasurable
        (Eventually.of_forall fun ξ => by
          rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]; exact hFle ξ)
    have hI1 : Integrable (fun ξ => (S d)ᶜ.indicator (fun ξ => ρ ^ (d - m₀) * ‖a d ξ‖ ^ m₀) ξ) :=
      (hint_am.const_mul _).indicator (hSm d).compl
    have hI2 : Integrable (fun ξ => (S d)ᶜ.indicator
        (fun ξ => Real.exp (-(c / 2) * ‖ξ‖ ^ 2)) ξ) := hgauss2.indicator (hSm d).compl
    have hpt : ∀ ξ, F d ξ ≤ (S d).indicator (F d) ξ +
        ((S d)ᶜ.indicator (fun ξ => ρ ^ (d - m₀) * ‖a d ξ‖ ^ m₀) ξ +
          (S d)ᶜ.indicator (fun ξ => Real.exp (-(c / 2) * ‖ξ‖ ^ 2)) ξ) := by
      intro ξ
      by_cases hξ : ξ ∈ S d
      · have hc' : ξ ∉ (S d)ᶜ := fun h => h hξ
        rw [indicator_of_mem hξ, indicator_of_notMem hc', indicator_of_notMem hc']
        simp
      · have hc' : ξ ∈ (S d)ᶜ := hξ
        rw [indicator_of_notMem hξ, indicator_of_mem hc', indicator_of_mem hc', zero_add]
        have hgt : δ * Real.sqrt d < ‖ξ‖ := lt_of_not_ge hξ
        have hρa := hout d hd0 ξ hgt
        calc F d ξ ≤ ‖a d ξ ^ d‖ + ‖G ξ‖ := norm_sub_le _ _
          _ ≤ ρ ^ (d - m₀) * ‖a d ξ‖ ^ m₀ + Real.exp (-(c / 2) * ‖ξ‖ ^ 2) := by
              rw [norm_pow]
              refine add_le_add ?_ (hGle ξ)
              have hsplitpow : ‖a d ξ‖ ^ d = ‖a d ξ‖ ^ (d - m₀) * ‖a d ξ‖ ^ m₀ := by
                rw [← pow_add, Nat.sub_add_cancel hdm]
              rw [hsplitpow]
              exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hρa _)
                (by positivity)
    have hbound1 : ∫ ξ, (S d)ᶜ.indicator (fun ξ => ρ ^ (d - m₀) * ‖a d ξ‖ ^ m₀) ξ ≤
        ρ ^ (d - m₀) * (Real.sqrt d ^ n * C) := by
      calc ∫ ξ, (S d)ᶜ.indicator (fun ξ => ρ ^ (d - m₀) * ‖a d ξ‖ ^ m₀) ξ
          ≤ ∫ ξ, ρ ^ (d - m₀) * ‖a d ξ‖ ^ m₀ :=
            integral_mono hI1 (hint_am.const_mul _)
              (fun ξ => indicator_le_self' (fun _ _ => by positivity) ξ)
        _ = ρ ^ (d - m₀) * (Real.sqrt d ^ n * C) := by
            rw [integral_const_mul, hscale d hd0]
    calc ∫ ξ, F d ξ ≤ ∫ ξ, ((S d).indicator (F d) ξ +
          ((S d)ᶜ.indicator (fun ξ => ρ ^ (d - m₀) * ‖a d ξ‖ ^ m₀) ξ +
            (S d)ᶜ.indicator (fun ξ => Real.exp (-(c / 2) * ‖ξ‖ ^ 2)) ξ)) :=
          integral_mono hFint ((hFint.indicator (hSm d)).add (hI1.add hI2)) hpt
      _ = (∫ ξ, (S d).indicator (F d) ξ) +
          ((∫ ξ, (S d)ᶜ.indicator (fun ξ => ρ ^ (d - m₀) * ‖a d ξ‖ ^ m₀) ξ) +
            ∫ ξ, (S d)ᶜ.indicator (fun ξ => Real.exp (-(c / 2) * ‖ξ‖ ^ 2)) ξ) := by
          rw [integral_add, integral_add]
          all_goals first
            | exact hFint.indicator (hSm d)
            | exact hI1
            | exact hI2
            | exact hI1.add hI2
      _ ≤ _ := by linarith
  have hupper := (hA.add hR).add hT
  simp only [add_zero] at hupper
  exact squeeze_zero' (Eventually.of_forall fun d => integral_nonneg fun ξ => norm_nonneg _)
    hsplit hupper

end

end OMA.LCLT


-- Source: https://github.com/lefttosolve2/open-math-agents/blob/bee32f8a421bffbfa8a1d9fb2d7777fee5ed7ee5/proofs/oeis-a357532.lean#L450-L548 (via LTS Wiki)
-- (real-argument Stirling formula: `gammaCorr_tendsto`, copied from the accepted proof of oeis-a357532)
namespace OMA.StirlingCopy
open Real Filter
open scoped Topology

noncomputable def stirCore (x : ℝ) := (x+1/2)*log x - x
noncomputable def gammaCorr (x : ℝ) := log (Gamma (x+1)) - stirCore x

lemma correction_int : Tendsto (fun m : ℕ => gammaCorr m) atTop (𝓝 (log (sqrt (2*Real.pi)))) := by
  have h := (Stirling.tendsto_stirlingSeq_sqrt_pi.log (by positivity)).add_const ((1/2)*log 2)
  rw [show log (sqrt Real.pi) + (1/2)*log 2 = log (sqrt (2*Real.pi)) by
    rw [log_sqrt (by positivity), log_sqrt (by positivity), log_mul (by norm_num) pi_ne_zero]; ring] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with m hm
  have hn : (0:ℝ) < m := by exact_mod_cast hm
  rw [Stirling.log_stirlingSeq_formula, log_mul (by norm_num) hn.ne',
    log_div hn.ne' (exp_pos _).ne', log_exp]
  simp only [gammaCorr, Gamma_nat_eq_factorial, stirCore]
  ring

theorem gamma_shift {m : ℕ} (hm : 1 ≤ m) {d : ℝ} (hd : 0 ≤ d) (hd' : d ≤ 1) :
    0 ≤ log (Gamma (m+d+1))-log (Gamma (m+1))-d*log m ∧
    log (Gamma (m+d+1))-log (Gamma (m+1))-d*log m ≤ 1/m := by
  have mp : (0:ℝ) < m := by exact_mod_cast hm
  rcases hd.eq_or_lt with rfl|dp
  · simp [mp.le]
  have feq {y : ℝ} (hy : 0<y) : log (Gamma (y+1)) = log (Gamma y)+log y := by
    rw [Gamma_add_one hy.ne', log_mul hy.ne' (Gamma_pos_of_pos hy).ne',add_comm]
  have lo := BohrMollerup.f_add_nat_ge convexOn_log_Gamma (@feq) (n:=m+1) (by omega) dp
  have hi := BohrMollerup.f_add_nat_le convexOn_log_Gamma (@feq) (n:=m+1) (by omega) dp hd'
  push_cast at lo hi
  rw [add_sub_cancel_right] at lo
  rw [show (m:ℝ)+1+d=m+d+1 by ring] at hi lo
  have muldiff : d*(log (m+1)-log m) ≤ (1:ℝ)/m := by
    have ratio : (0:ℝ)<(m+1)/m := by positivity
    have bound := log_le_sub_one_of_pos ratio
    rw [log_div (by positivity) mp.ne'] at bound
    have e : ((m:ℝ)+1)/m-1=1/m := by field_simp <;> ring
    rw [e] at bound
    calc
      _ ≤ d*(1/m) := mul_le_mul_of_nonneg_left bound hd
      _ ≤ 1/m := mul_le_of_le_one_left (by positivity) hd'
  simp only [Function.comp_apply] at lo hi
  constructor <;> linarith

theorem core_shift {m d : ℝ} (hm : 1 ≤ m) (hd : 0 ≤ d) (hd' : d ≤ 1) :
    0 ≤ stirCore (m+d) - stirCore m - d*log m ∧
    stirCore (m+d) - stirCore m - d*log m ≤ 2/m := by
  have mp : 0 < m := by linarith
  have mdp : 0 < m+d := by linarith
  have rp : 0 < (m+d)/m := div_pos mdp mp
  have lb := one_sub_inv_le_log_of_pos rp
  have ub := log_le_sub_one_of_pos rp
  rw [log_div mdp.ne' mp.ne'] at lb ub
  have e : (m+d)/m - 1 = d/m := by field_simp <;> ring
  have f : 1-((m+d)/m)⁻¹ = d/(m+d) := by rw [inv_div]; field_simp <;> ring
  rw [e] at ub
  rw [f] at lb
  have v : stirCore (m+d) - stirCore m - d*log m =
      (m+d+1/2)*(log (m+d)-log m)-d := by unfold stirCore; ring
  rw [v]
  have lp : 0 ≤ log (m+d)-log m := sub_nonneg.mpr (log_le_log mp (by linarith))
  constructor
  · have h := (div_le_iff₀ mdp).mp lb
    nlinarith
  · have h := mul_le_mul_of_nonneg_left ub (show 0 ≤ m+d+1/2 by linarith)
    apply (le_div_iff₀ mp).2
    have z : ((m+d+1/2)*(d/m))*m = (m+d+1/2)*d := by field_simp <;> ring
    have h' := mul_le_mul_of_nonneg_right h mp.le
    rw [z] at h'
    nlinarith [mul_le_mul_of_nonneg_right hd' hd]

lemma gammaCorr_tendsto : Tendsto gammaCorr atTop (𝓝 (log (sqrt (2*Real.pi)))) := by
  have base := correction_int.comp (tendsto_nat_floor_atTop (α:=ℝ))
  have err : Tendsto (fun x : ℝ => gammaCorr x - gammaCorr ⌊x⌋₊) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    have den : Tendsto (fun x : ℝ => (⌊x⌋₊:ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.comp tendsto_nat_floor_atTop
    have upper : Tendsto (fun x : ℝ => 2/(⌊x⌋₊:ℝ)) atTop (𝓝 0) := by
      simpa [div_eq_mul_inv] using (tendsto_inv_atTop_zero.comp den).const_mul 2
    apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ upper
    filter_upwards [eventually_ge_atTop (2:ℝ)] with x hx
    let m := ⌊x⌋₊
    have hm : 1 ≤ m := (Nat.le_floor (by norm_num; linarith))
    have hmr : (1:ℝ) ≤ m := by exact_mod_cast hm
    let d : ℝ := x-m
    have hd : 0 ≤ d := sub_nonneg.mpr (Nat.floor_le (by linarith))
    have hd' : d ≤ 1 := by dsimp [d,m]; linarith [Nat.lt_floor_add_one x]
    have g := gamma_shift hm hd hd'
    have f := core_shift hmr hd hd'
    have eqx : (m:ℝ)+d=x := by dsimp [d]; ring
    rw [eqx] at g f
    change |gammaCorr x - gammaCorr (m:ℝ)| ≤ 2/m
    unfold gammaCorr
    rw [abs_le]
    constructor <;> linarith [g.1,g.2,f.1,f.2,show (1:ℝ)/m ≤ 2/m by gcongr <;> norm_num]
  convert base.add err using 1 <;> simp [Function.comp_def]

end OMA.StirlingCopy

namespace OMA.StirlingCopy
open Real Filter
open scoped Topology

/-- Real Stirling: `Γ(x) x^(1/2 - x) e^x → √(2π)`. -/
lemma tendsto_Gamma_stirling :
    Tendsto (fun x : ℝ => Gamma x * x ^ (1 / 2 - x) * exp x) atTop (𝓝 (sqrt (2 * Real.pi))) := by
  have h := (Real.continuous_exp.tendsto _).comp gammaCorr_tendsto
  rw [Function.comp_def, exp_log (by positivity)] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with x hx
  unfold gammaCorr stirCore
  rw [Real.exp_sub, Real.exp_sub, Real.exp_log (Gamma_pos_of_pos (by linarith)),
    Real.rpow_def_of_pos hx, Gamma_add_one hx.ne']
  rw [show Real.log x * (1 / 2 - x) = Real.log x - (x + 1 / 2) * Real.log x by ring,
    Real.exp_sub, Real.exp_log hx]
  field_simp

end OMA.StirlingCopy


/-! ## Conjunct 2 (A): the residual variance is positive (strict Cauchy–Schwarz for Gamma moments). -/
namespace OMA.P_mo_294247

open MeasureTheory Set OMA.S_mo_294247

noncomputable section

/-- The Gamma weight `exp(-x) x^(s-1)`. -/
def gw (s x : ℝ) : ℝ := Real.exp (-x) * x ^ (s - 1)

lemma gw_int {s : ℝ} (hs : 0 < s) : IntegrableOn (gw s) (Ioi 0) := Real.GammaIntegral_convergent hs

lemma gw_integral {s : ℝ} (hs : 0 < s) : ∫ x in Ioi 0, gw s x = Real.Gamma s :=
  (Real.Gamma_eq_integral hs).symm

/-- `x^β` is not affine on `(0, ∞)` for `β > 0`, `β ≠ 1`: it is strictly convex or concave. -/
lemma not_affine {β m c : ℝ} (hβ0 : 0 < β) (hβ1 : β ≠ 1) :
    ∃ x : ℝ, 0 < x ∧ x ^ β - m - c * x ≠ 0 := by
  by_contra hcon
  simp only [not_exists, not_and, not_not] at hcon
  have h1 := hcon 1 one_pos
  have h2 := hcon 2 two_pos
  have h3 := hcon 3 (by norm_num)
  have hx1 : (1 : ℝ) ∈ Ici (0 : ℝ) := by simp
  have hx3 : (3 : ℝ) ∈ Ici (0 : ℝ) := by simp
  have hne : (1 : ℝ) ≠ 3 := by norm_num
  have e2 : (1 / 2 : ℝ) • (1 : ℝ) + (1 / 2 : ℝ) • (3 : ℝ) = 2 := by norm_num
  rcases lt_or_gt_of_ne hβ1 with hlt | hgt
  · have hc := (Real.strictConcaveOn_rpow hβ0 hlt).2 hx1 hx3 hne (by norm_num : (0 : ℝ) < 1 / 2)
      (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
    rw [e2] at hc
    simp only [smul_eq_mul] at hc
    linarith
  · have hc := (strictConvexOn_rpow hgt).2 hx1 hx3 hne (by norm_num : (0 : ℝ) < 1 / 2)
      (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
    rw [e2] at hc
    simp only [smul_eq_mul] at hc
    linarith

lemma gw_shift {s x : ℝ} (hx : 0 < x) (a : ℝ) : gw (s + a) x = gw s x * x ^ a := by
  unfold gw
  rw [show s + a - 1 = (s - 1) + a by ring, Real.rpow_add hx]
  ring

lemma gw_nonneg {s x : ℝ} (hx : 0 < x) : 0 ≤ gw s x :=
  mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg hx.le _)

lemma gw_pos {s x : ℝ} (hx : 0 < x) : 0 < gw s x :=
  mul_pos (Real.exp_pos _) (Real.rpow_pos_of_pos hx _)

/-- The pointwise expansion of `(x^β - k - c x)² e^{-x} x^{α-1}`. -/
lemma sq_expand {α β k c x : ℝ} (hx : 0 < x) :
    gw (α + 2 * β) x - 2 * k * gw (α + β) x - 2 * c * gw (α + β + 1) x + k ^ 2 * gw α x +
      2 * k * c * gw (α + 1) x + c ^ 2 * gw (α + 2) x = (x ^ β - k - c * x) ^ 2 * gw α x := by
  rw [gw_shift hx (2 * β), gw_shift hx β, show α + β + 1 = α + (β + 1) by ring,
    gw_shift hx (β + 1), gw_shift hx 1, gw_shift hx 2, Real.rpow_add hx, Real.rpow_one,
    show (2 : ℝ) * β = β * 2 by ring, Real.rpow_mul hx.le]
  norm_num
  ring

lemma sq_integrable {α β k c : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    IntegrableOn (fun x => (x ^ β - k - c * x) ^ 2 * gw α x) (Ioi 0) := by
  have i1 := gw_int (show 0 < α + 2 * β by positivity)
  have i2 := gw_int (show 0 < α + β by positivity)
  have i3 := gw_int (show 0 < α + β + 1 by positivity)
  have i4 := gw_int hα
  have i5 := gw_int (show 0 < α + 1 by positivity)
  have i6 := gw_int (show 0 < α + 2 by positivity)
  refine IntegrableOn.congr_fun (((((i1.sub (i2.const_mul (2 * k))).sub
    (i3.const_mul (2 * c))).add (i4.const_mul (k ^ 2))).add (i5.const_mul (2 * k * c))).add
    (i6.const_mul (c ^ 2))) ?_ measurableSet_Ioi
  intro x hx
  exact sq_expand hx

/-- Expansion of `∫ (x^β - k - c x)² e^{-x} x^{α-1}` into Gamma values. -/
lemma sq_integral {α β k c : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    ∫ x in Ioi 0, (x ^ β - k - c * x) ^ 2 * gw α x =
      Real.Gamma (α + 2 * β) - 2 * k * Real.Gamma (α + β) - 2 * c * Real.Gamma (α + β + 1) +
        k ^ 2 * Real.Gamma α + 2 * k * c * Real.Gamma (α + 1) +
        c ^ 2 * Real.Gamma (α + 2) := by
  rw [← setIntegral_congr_fun measurableSet_Ioi (fun x hx => sq_expand (α := α) (β := β)
    (k := k) (c := c) hx)]
  have i1 := gw_int (show 0 < α + 2 * β by positivity)
  have i2 := gw_int (show 0 < α + β by positivity)
  have i3 := gw_int (show 0 < α + β + 1 by positivity)
  have i4 := gw_int hα
  have i5 := gw_int (show 0 < α + 1 by positivity)
  have i6 := gw_int (show 0 < α + 2 by positivity)
  rw [integral_add, integral_add, integral_add, integral_sub, integral_sub,
    integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul,
    integral_const_mul, gw_integral (s := α + 2 * β) (by positivity),
    gw_integral (s := α + β) (by positivity), gw_integral (s := α + β + 1) (by positivity),
    gw_integral hα, gw_integral (s := α + 1) (by positivity),
    gw_integral (s := α + 2) (by positivity)]
  all_goals first
    | exact i1 | exact i2.const_mul _ | exact i3.const_mul _ | exact i4.const_mul _
    | exact i5.const_mul _ | exact i6.const_mul _
    | exact (i1.sub (i2.const_mul _))
    | exact ((i1.sub (i2.const_mul _)).sub (i3.const_mul _))
    | exact (((i1.sub (i2.const_mul _)).sub (i3.const_mul _)).add (i4.const_mul _))
    | exact ((((i1.sub (i2.const_mul _)).sub (i3.const_mul _)).add (i4.const_mul _)).add
        (i5.const_mul _))

/-- **Positivity of the residual variance** for `p > 1`, `p ≠ 2`. -/
theorem residualVariance_pos {p : ℝ} (hp : 1 < p) (hp2 : p ≠ 2) :
    0 < residualVariance (shape p) (powerRatio p) := by
  set α := shape p with hαdef
  set β := powerRatio p with hβdef
  have hp0 : 0 < p := by linarith
  have hα : 0 < α := by rw [hαdef, shape]; positivity
  have hβ : 0 < β := by
    rw [hβdef, powerRatio]
    have : 2 / p < 2 := by rw [div_lt_iff₀ hp0]; linarith
    linarith
  have hβ1 : β ≠ 1 := by
    rw [hβdef, powerRatio]
    intro h
    have : 2 / p = 1 := by linarith
    rw [div_eq_one_iff_eq hp0.ne'] at this
    exact hp2 this.symm
  set m := gammaMoment α β with hmdef
  set c := β * m / α with hcdef
  set k := m - c * α with hkdef
  have hG : 0 < Real.Gamma α := Real.Gamma_pos_of_pos hα
  have hm : Real.Gamma (α + β) = m * Real.Gamma α := by
    rw [hmdef, gammaMoment]; field_simp
  have hm1 : Real.Gamma (α + β + 1) = (α + β) * (m * Real.Gamma α) := by
    rw [Real.Gamma_add_one (by positivity), hm]
  have hg1 : Real.Gamma (α + 1) = α * Real.Gamma α := Real.Gamma_add_one hα.ne'
  have hg2 : Real.Gamma (α + 2) = (α + 1) * (α * Real.Gamma α) := by
    rw [show α + 2 = (α + 1) + 1 by ring, Real.Gamma_add_one (by positivity), hg1]
  have hI := sq_integral (k := k) (c := c) hα hβ
  rw [hm, hm1, hg1, hg2] at hI
  have hnum : Real.Gamma (α + 2 * β) - 2 * k * (m * Real.Gamma α) -
      2 * c * ((α + β) * (m * Real.Gamma α)) + k ^ 2 * Real.Gamma α +
      2 * k * c * (α * Real.Gamma α) + c ^ 2 * ((α + 1) * (α * Real.Gamma α)) =
      Real.Gamma α * (gammaMoment α (2 * β) - m ^ 2 - (β * m) ^ 2 / α) := by
    rw [gammaMoment, hkdef, hcdef]
    field_simp
    ring
  rw [hnum] at hI
  obtain ⟨x₀, hx₀, hne⟩ := not_affine (m := k) (c := c) hβ hβ1
  have hcont : ContinuousOn (fun x => (x ^ β - k - c * x) ^ 2 * gw α x) (Ioi 0) := by
    intro x hx
    have hx : 0 < x := hx
    apply ContinuousAt.continuousWithinAt
    unfold gw
    have h1 : ContinuousAt (fun x : ℝ => x ^ β) x :=
      Real.continuousAt_rpow_const _ _ (Or.inl hx.ne')
    have h2 : ContinuousAt (fun x : ℝ => x ^ (α - 1)) x :=
      Real.continuousAt_rpow_const _ _ (Or.inl hx.ne')
    exact (((h1.sub continuousAt_const).sub (continuousAt_const.mul continuousAt_id)).pow 2).mul
      ((Real.continuous_exp.continuousAt.comp continuousAt_id.neg).mul h2)
  have hpos : 0 < ∫ x in Ioi 0, (x ^ β - k - c * x) ^ 2 * gw α x := by
    rw [setIntegral_pos_iff_support_of_nonneg_ae
      (ae_restrict_of_forall_mem measurableSet_Ioi fun x hx => mul_nonneg (sq_nonneg _)
        (gw_nonneg hx)) (sq_integrable hα hβ)]
    have hopen : IsOpen ((Ioi 0) ∩ (fun x => (x ^ β - k - c * x) ^ 2 * gw α x) ⁻¹' (Ioi 0)) :=
      hcont.isOpen_inter_preimage isOpen_Ioi isOpen_Ioi
    have hmem : x₀ ∈ (Ioi 0) ∩ (fun x => (x ^ β - k - c * x) ^ 2 * gw α x) ⁻¹' (Ioi 0) :=
      ⟨hx₀, mul_pos (by positivity) (gw_pos hx₀)⟩
    have hsub : (Ioi 0) ∩ (fun x => (x ^ β - k - c * x) ^ 2 * gw α x) ⁻¹' (Ioi 0) ⊆
        Function.support (fun x => (x ^ β - k - c * x) ^ 2 * gw α x) ∩ Ioi 0 := by
      intro x hx
      exact ⟨ne_of_gt hx.2, hx.1⟩
    exact lt_of_lt_of_le (hopen.measure_pos volume ⟨x₀, hmem⟩) (measure_mono hsub)
  have hN : 0 < gammaMoment α (2 * β) - m ^ 2 - (β * m) ^ 2 / α := by
    rw [hI] at hpos
    exact pos_of_mul_pos_right hpos hG.le
  unfold residualVariance
  exact div_pos hN (Real.rpow_pos_of_pos hα _)

end

end OMA.P_mo_294247

/-! ## Common definitions for conjunct 2 -/
namespace OMA.P_mo_294247
open MeasureTheory Complex Filter Module ProbabilityTheory OMA.S_mo_294247 OMA.MeasureInversion
open scoped FourierTransform RealInnerProductSpace Topology ENNReal
noncomputable section

/-- Law of the centred pair `(G - α, G^β - m)`, `G ~ Gamma(α, 1)`, on `ℝ²`. -/
def νc (α β : ℝ) : Measure E2 :=
  (gammaMeasure α 1).map (fun x => e (x - α, x ^ β - gammaMoment α β))

/-- Law of `S = (Σ Gᵢ, Σ Gᵢ^β)`, `Gᵢ` iid `Gamma(α, 1)`, on `ℝ²`. -/
def νS (α β : ℝ) (d : ℕ) : Measure E2 :=
  (Measure.pi fun _ : Fin d => gammaMeasure α 1).map (fun y => e (∑ i, y i, ∑ i, y i ^ β))

/-- Its inversion density, as a function on `ℝ × ℝ`. -/
def g1 (α β : ℝ) (d : ℕ) (a b : ℝ) : ℝ := (J (νS α β d) (e (a, b))).re

/-- The Gamma(α,1) characteristic function of the curve `x ↦ (x, x^β)`. -/
def psi (α β s t : ℝ) : ℂ := ∫ x, cexp (((s * x + t * x ^ β : ℝ) : ℂ) * I) ∂(gammaMeasure α 1)

end
end OMA.P_mo_294247


/-! ## Absolute continuity of the joint law (piece AC) -/
namespace OMA.P_mo_294247
open MeasureTheory Filter Set OMA.S_mo_294247
open scoped ENNReal
noncomputable section

/-- One coordinate: `a ↦ (a^p, a^(2p-2))`. -/
def acF (p : ℝ) (a : ℝ) : ℝ × ℝ := (a ^ p, a ^ (2 * p - 2))

/-- Law of `(X^p, X^(2p-2))` for `X` uniform on `(0,1)`. -/
def acLaw1 (p : ℝ) : Measure (ℝ × ℝ) := (volume.restrict (Ioo (0 : ℝ) 1)).map (acF p)

/-- The map defining `jointLaw p n`. -/
def acG (p : ℝ) (n : ℕ) (x : Fin n → ℝ) : ℝ × ℝ :=
  (∑ i : Fin n, x i ^ p, ∑ i : Fin n, x i ^ (2 * p - 2))

/-- The two-coordinate map. -/
def acPhi (p : ℝ) (z : ℝ × ℝ) : ℝ × ℝ :=
  (z.1 ^ p + z.2 ^ p, z.1 ^ (2 * p - 2) + z.2 ^ (2 * p - 2))

lemma acF_meas (p : ℝ) : Measurable (acF p) :=
  (measurable_id.pow_const _).prodMk (measurable_id.pow_const _)

lemma acG_meas (p : ℝ) (n : ℕ) : Measurable (acG p n) := by
  unfold acG
  refine Measurable.prodMk ?_ ?_
  · exact Finset.measurable_sum _ fun i _ => (measurable_pi_apply i).pow_const _
  · exact Finset.measurable_sum _ fun i _ => (measurable_pi_apply i).pow_const _

lemma acPhi_meas (p : ℝ) : Measurable (acPhi p) := by
  unfold acPhi
  refine Measurable.prodMk ?_ ?_
  · exact (measurable_fst.pow_const _).add (measurable_snd.pow_const _)
  · exact (measurable_fst.pow_const _).add (measurable_snd.pow_const _)

lemma acAdd_meas : Measurable (fun z : (ℝ × ℝ) × (ℝ × ℝ) => z.1 + z.2) :=
  measurable_fst.add measurable_snd

lemma acLaw1_finite (p : ℝ) : IsFiniteMeasure (acLaw1 p) := by
  unfold acLaw1; infer_instance

lemma ac_jointLaw_finite (p : ℝ) (n : ℕ) : IsFiniteMeasure (jointLaw p n) := by
  unfold jointLaw; infer_instance

lemma ac_jointLaw_eq_map (p : ℝ) (n : ℕ) :
    jointLaw p n = (Measure.pi fun _ : Fin n => volume.restrict (Ioo (0 : ℝ) 1)).map (acG p n) :=
  rfl

lemma ac_jointLaw_one (p : ℝ) : jointLaw p 1 = acLaw1 p := by
  have hmp := measurePreserving_funUnique (volume.restrict (Ioo (0 : ℝ) 1)) (Fin 1)
  have hcomp : acG p 1 = acF p ∘ (MeasurableEquiv.funUnique (Fin 1) ℝ) := by
    funext x
    simp [acG, acF, MeasurableEquiv.funUnique]
  rw [ac_jointLaw_eq_map, hcomp, ← Measure.map_map (acF_meas p) (MeasurableEquiv.measurable _)]
  exact congrArg (Measure.map (acF p)) hmp.map_eq

lemma ac_jointLaw_succ (p : ℝ) (n : ℕ) :
    jointLaw p (n + 1) = ((acLaw1 p).prod (jointLaw p n)).map (fun z => z.1 + z.2) := by
  set μ1 : Measure ℝ := volume.restrict (Ioo (0 : ℝ) 1) with hμ1
  set E := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0 with hE
  have hmp : MeasurePreserving E (Measure.pi fun _ : Fin (n + 1) => μ1)
      (μ1.prod (Measure.pi fun _ : Fin n => μ1)) :=
    measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => μ1) 0
  have hPG : Measurable (Prod.map (acF p) (acG p n)) := (acF_meas p).prodMap (acG_meas p n)
  have hcomp : acG p (n + 1) =
      (fun z : (ℝ × ℝ) × (ℝ × ℝ) => z.1 + z.2) ∘ (Prod.map (acF p) (acG p n) ∘ E) := by
    funext x
    simp [hE, acG, acF, Fin.sum_univ_succ, Fin.tail]
  calc jointLaw p (n + 1) = (Measure.pi fun _ : Fin (n + 1) => μ1).map (acG p (n + 1)) := rfl
    _ = ((Measure.pi fun _ : Fin (n + 1) => μ1).map (Prod.map (acF p) (acG p n) ∘ E)).map
          (fun z : (ℝ × ℝ) × (ℝ × ℝ) => z.1 + z.2) := by
        rw [Measure.map_map acAdd_meas (hPG.comp E.measurable), ← hcomp]
    _ = (((Measure.pi fun _ : Fin (n + 1) => μ1).map E).map (Prod.map (acF p) (acG p n))).map
          (fun z : (ℝ × ℝ) × (ℝ × ℝ) => z.1 + z.2) := by
        rw [Measure.map_map hPG E.measurable]
    _ = ((μ1.prod (Measure.pi fun _ : Fin n => μ1)).map (Prod.map (acF p) (acG p n))).map
          (fun z : (ℝ × ℝ) × (ℝ × ℝ) => z.1 + z.2) := by
        rw [hmp.map_eq]
    _ = ((acLaw1 p).prod (jointLaw p n)).map (fun z => z.1 + z.2) := by
        rw [← Measure.map_prod_map _ _ (acF_meas p) (acG_meas p n)]
        rfl

/-- Convolution with an absolutely continuous measure is absolutely continuous. -/
lemma ac_conv_ac (μ ν : Measure (ℝ × ℝ)) [SFinite μ] [SFinite ν] (hν : ν ≪ volume) :
    (μ.prod ν).map (fun z => z.1 + z.2) ≪ (volume : Measure (ℝ × ℝ)) := by
  refine Measure.AbsolutelyContinuous.mk fun N hN h0 => ?_
  rw [Measure.map_apply acAdd_meas hN, Measure.prod_apply (acAdd_meas hN)]
  have : ∀ x : ℝ × ℝ,
      ν (Prod.mk x ⁻¹' ((fun z : (ℝ × ℝ) × (ℝ × ℝ) => z.1 + z.2) ⁻¹' N)) = 0 := by
    intro x
    apply hν
    change (volume : Measure (ℝ × ℝ)) ((fun y => x + y) ⁻¹' N) = 0
    rw [measure_preimage_add]
    exact h0
  simp only [this, lintegral_zero]

lemma ac_law1_conv (p : ℝ) : ((acLaw1 p).prod (acLaw1 p)).map (fun z => z.1 + z.2) =
    (volume.restrict (Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1)).map (acPhi p) := by
  rw [acLaw1, Measure.map_prod_map _ _ (acF_meas p) (acF_meas p),
    Measure.map_map acAdd_meas ((acF_meas p).prodMap (acF_meas p)), Measure.prod_restrict]
  rfl

/-- The derivative of `acPhi p` at `z`. -/
def acD (p : ℝ) (z : ℝ × ℝ) : ℝ × ℝ →L[ℝ] ℝ × ℝ :=
  ((p * z.1 ^ (p - 1)) • ContinuousLinearMap.fst ℝ ℝ ℝ +
      (p * z.2 ^ (p - 1)) • ContinuousLinearMap.snd ℝ ℝ ℝ).prod
    (((2 * p - 2) * z.1 ^ (2 * p - 2 - 1)) • ContinuousLinearMap.fst ℝ ℝ ℝ +
      ((2 * p - 2) * z.2 ^ (2 * p - 2 - 1)) • ContinuousLinearMap.snd ℝ ℝ ℝ)

lemma acPhi_hasFDerivAt (p : ℝ) {z : ℝ × ℝ} (h1 : 0 < z.1) (h2 : 0 < z.2) :
    HasFDerivAt (acPhi p) (acD p z) z := by
  have hf := hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := z)
  have hs := hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := z)
  exact ((hf.rpow_const (p := p) (Or.inl h1.ne')).add
      (hs.rpow_const (p := p) (Or.inl h2.ne'))).prodMk
    ((hf.rpow_const (p := 2 * p - 2) (Or.inl h1.ne')).add
      (hs.rpow_const (p := 2 * p - 2) (Or.inl h2.ne')))

lemma ac_det_fst_snd (a b c d : ℝ) :
    ((a • ContinuousLinearMap.fst ℝ ℝ ℝ + b • ContinuousLinearMap.snd ℝ ℝ ℝ).prod
      (c • ContinuousLinearMap.fst ℝ ℝ ℝ + d • ContinuousLinearMap.snd ℝ ℝ ℝ)).det =
      a * d - b * c := by
  rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix (Module.Basis.finTwoProd ℝ), Matrix.det_fin_two]
  simp [LinearMap.toMatrix_apply]

lemma acD_det_ne {p : ℝ} (hp : 1 < p) (hp2 : p ≠ 2) {z : ℝ × ℝ} (h1 : 0 < z.1) (h2 : 0 < z.2)
    (h12 : z.1 ≠ z.2) : (acD p z).det ≠ 0 := by
  rw [acD, ac_det_fst_snd]
  have hq : 0 < 2 * p - 2 := by linarith
  have hexp : 2 * p - 2 - 1 = (p - 1) + (p - 2) := by ring
  rw [hexp, Real.rpow_add h1, Real.rpow_add h2]
  intro h
  have hx1 : 0 < z.1 ^ (p - 1) := Real.rpow_pos_of_pos h1 _
  have hy1 : 0 < z.2 ^ (p - 1) := Real.rpow_pos_of_pos h2 _
  have hc : 0 < p * (2 * p - 2) * (z.1 ^ (p - 1) * z.2 ^ (p - 1)) :=
    mul_pos (mul_pos (by linarith) hq) (mul_pos hx1 hy1)
  have h0 : p * (2 * p - 2) * (z.1 ^ (p - 1) * z.2 ^ (p - 1)) *
      (z.2 ^ (p - 2) - z.1 ^ (p - 2)) = 0 := by linear_combination h
  rcases mul_eq_zero.1 h0 with h' | h'
  · exact hc.ne' h'
  · have key : z.2 ^ (p - 2) = z.1 ^ (p - 2) := by linarith
    have := (Real.rpow_left_inj h2.le h1.le (sub_ne_zero.2 hp2)).1 key
    exact h12 this.symm

lemma ac_sc_sum_lt {g : ℝ → ℝ} (hg : StrictConvexOn ℝ (Ici 0) g) {a1 b1 a2 b2 : ℝ}
    (ha1 : 0 ≤ a1) (h12 : a1 < a2) (hab : a2 < b2) (hs : a1 + b1 = a2 + b2) :
    g a2 + g b2 < g a1 + g b1 := by
  have hb1 : a1 < b1 := by linarith
  have hd : 0 < b1 - a1 := by linarith
  obtain ⟨θ, hθ⟩ : ∃ θ : ℝ, θ = (b1 - a2) / (b1 - a1) := ⟨_, rfl⟩
  have hθm : θ * (b1 - a1) = b1 - a2 := by rw [hθ]; field_simp
  have hθ0 : 0 < θ := by rw [hθ]; exact div_pos (by linarith) hd
  have hθ1' : θ < 1 := by rw [hθ, div_lt_one hd]; linarith
  have hθ1 : 0 < 1 - θ := by linarith
  have e1 : θ • a1 + (1 - θ) • b1 = a2 := by
    simp only [smul_eq_mul]; linear_combination -hθm
  have e2 : (1 - θ) • a1 + θ • b1 = b2 := by
    simp only [smul_eq_mul]; linear_combination hθm + hs
  have hA : a1 ∈ Ici (0 : ℝ) := mem_Ici.2 ha1
  have hB : b1 ∈ Ici (0 : ℝ) := mem_Ici.2 (by linarith)
  have i1 := hg.2 hA hB hb1.ne hθ0 hθ1 (by ring)
  have i2 := hg.2 hA hB hb1.ne hθ1 hθ0 (by ring)
  rw [e1] at i1
  rw [e2] at i2
  simp only [smul_eq_mul] at i1 i2
  linarith

lemma ac_rpow_sum_ne {β : ℝ} (hβ0 : 0 < β) (hβ1 : β ≠ 1) {a1 b1 a2 b2 : ℝ}
    (ha1 : 0 ≤ a1) (h12 : a1 < a2) (hab : a2 < b2) (hs : a1 + b1 = a2 + b2) :
    a2 ^ β + b2 ^ β ≠ a1 ^ β + b1 ^ β := by
  rcases lt_or_gt_of_ne hβ1 with hβ | hβ
  · have := ac_sc_sum_lt (Real.strictConcaveOn_rpow hβ0 hβ).neg ha1 h12 hab hs
    simp only [Pi.neg_apply] at this
    intro h
    linarith
  · have := ac_sc_sum_lt (strictConvexOn_rpow hβ) ha1 h12 hab hs
    intro h
    linarith

lemma ac_rpow_eq_of_sums {β : ℝ} (hβ0 : 0 < β) (hβ1 : β ≠ 1) {a1 b1 a2 b2 : ℝ}
    (ha1 : 0 ≤ a1) (ha2 : 0 ≤ a2) (h1 : a1 < b1) (h2 : a2 < b2) (hs : a1 + b1 = a2 + b2)
    (hβs : a1 ^ β + b1 ^ β = a2 ^ β + b2 ^ β) : a1 = a2 := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with h | h
  · exact ac_rpow_sum_ne hβ0 hβ1 ha1 h h2 hs hβs.symm
  · exact ac_rpow_sum_ne hβ0 hβ1 ha2 h h1 hs.symm hβs

lemma acPhi_injOn {p : ℝ} (hp : 1 < p) (hp2 : p ≠ 2) :
    InjOn (acPhi p) {z : ℝ × ℝ | 0 < z.1 ∧ z.1 < z.2} := by
  rintro ⟨x1, y1⟩ ⟨hx1, hxy1⟩ ⟨x2, y2⟩ ⟨hx2, hxy2⟩ h
  simp only [acPhi, Prod.mk.injEq] at h
  obtain ⟨h1, h2⟩ := h
  dsimp only at hx1 hxy1 hx2 hxy2
  have hp0 : 0 < p := by linarith
  have hpne : p ≠ 0 := hp0.ne'
  obtain ⟨β, hβ⟩ : ∃ β : ℝ, β = (2 * p - 2) / p := ⟨_, rfl⟩
  have hβ0 : 0 < β := by rw [hβ]; exact div_pos (by linarith) hp0
  have hβ1 : β ≠ 1 := by
    rw [hβ, Ne, div_eq_one_iff_eq hpne]
    intro h
    apply hp2
    linarith
  have hpβ : p * β = 2 * p - 2 := by rw [hβ]; field_simp
  have hpow : ∀ t : ℝ, 0 ≤ t → t ^ (2 * p - 2) = (t ^ p) ^ β := by
    intro t ht
    rw [← Real.rpow_mul ht, hpβ]
  have hy1 : 0 < y1 := by linarith
  have hy2 : 0 < y2 := by linarith
  have hu := ac_rpow_eq_of_sums hβ0 hβ1 (Real.rpow_nonneg hx1.le p) (Real.rpow_nonneg hx2.le p)
    (Real.rpow_lt_rpow hx1.le hxy1 hp0) (Real.rpow_lt_rpow hx2.le hxy2 hp0) h1
    (by rw [← hpow x1 hx1.le, ← hpow y1 hy1.le, ← hpow x2 hx2.le, ← hpow y2 hy2.le]; exact h2)
  have hx : x1 = x2 := (Real.rpow_left_inj hx1.le hx2.le hpne).1 hu
  have hv : y1 ^ p = y2 ^ p := by rw [hu] at h1; linarith
  have hy : y1 = y2 := (Real.rpow_left_inj hy1.le hy2.le hpne).1 hv
  rw [hx, hy]

lemma acPhi_ac_on {p : ℝ} (hp : 1 < p) (hp2 : p ≠ 2) {t : Set (ℝ × ℝ)} (ht : MeasurableSet t)
    (hpos : ∀ z ∈ t, 0 < z.1 ∧ 0 < z.2 ∧ z.1 ≠ z.2) (hinj : InjOn (acPhi p) t) :
    (volume.restrict t).map (acPhi p) ≪ (volume : Measure (ℝ × ℝ)) := by
  have hd : ∀ z ∈ t, HasFDerivWithinAt (acPhi p) (acD p z) t z := fun z hz =>
    (acPhi_hasFDerivAt p (hpos z hz).1 (hpos z hz).2.1).hasFDerivWithinAt
  have key := map_withDensity_abs_det_fderiv_eq_addHaar (volume : Measure (ℝ × ℝ))
    ht.nullMeasurableSet hd hinj
  have hac : volume.restrict t ≪
      (volume.restrict t).withDensity (fun z => ENNReal.ofReal |(acD p z).det|) := by
    refine withDensity_absolutelyContinuous'
      (aemeasurable_ofReal_abs_det_fderivWithin volume ht hd) ?_
    refine (ae_restrict_iff' ht).2 (Eventually.of_forall fun z hz => ?_)
    obtain ⟨h1, h2, h12⟩ := hpos z hz
    exact (ENNReal.ofReal_pos.2 (abs_pos.2 (acD_det_ne hp hp2 h1 h2 h12))).ne'
  refine (hac.map (acPhi_meas p)).trans ?_
  rw [key]
  exact Measure.absolutelyContinuous_of_le Measure.restrict_le_self

lemma ac_diag_null : (volume : Measure (ℝ × ℝ)) {z | z.1 = z.2} = 0 := by
  have hm : MeasurableSet {z : ℝ × ℝ | z.1 = z.2} :=
    measurableSet_eq_fun measurable_fst measurable_snd
  rw [Measure.volume_eq_prod, Measure.prod_apply hm]
  have : ∀ x : ℝ, (volume : Measure ℝ) (Prod.mk x ⁻¹' {z : ℝ × ℝ | z.1 = z.2}) = 0 := by
    intro x
    have he : Prod.mk x ⁻¹' {z : ℝ × ℝ | z.1 = z.2} = {x} := by
      ext y
      show x = y ↔ y = x
      exact eq_comm
    rw [he]
    exact measure_singleton x
  simp only [this, lintegral_zero]

lemma acPhi_ac_sq {p : ℝ} (hp : 1 < p) (hp2 : p ≠ 2) :
    (volume.restrict (Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1)).map (acPhi p) ≪
      (volume : Measure (ℝ × ℝ)) := by
  have hsm : MeasurableSet {z : ℝ × ℝ | 0 < z.1 ∧ z.1 < z.2} :=
    (measurableSet_lt measurable_const measurable_fst).inter
      (measurableSet_lt measurable_fst measurable_snd)
  have hsm' : MeasurableSet {z : ℝ × ℝ | 0 < z.2 ∧ z.2 < z.1} :=
    (measurableSet_lt measurable_const measurable_snd).inter
      (measurableSet_lt measurable_snd measurable_fst)
  have hinj := acPhi_injOn hp hp2
  have hsw : ∀ u : ℝ × ℝ, acPhi p u.swap = acPhi p u := fun u => by
    simp only [acPhi, Prod.fst_swap, Prod.snd_swap, add_comm]
  have hinj' : InjOn (acPhi p) {z : ℝ × ℝ | 0 < z.2 ∧ z.2 < z.1} := by
    intro z hz w hw h
    have := hinj (show z.swap ∈ {z : ℝ × ℝ | 0 < z.1 ∧ z.1 < z.2} from ⟨hz.1, hz.2⟩)
      (show w.swap ∈ {z : ℝ × ℝ | 0 < z.1 ∧ z.1 < z.2} from ⟨hw.1, hw.2⟩)
      (by rw [hsw, hsw, h])
    exact Prod.swap_injective this
  have h1 := acPhi_ac_on hp hp2 hsm
    (fun z hz => ⟨hz.1, by linarith [hz.1, hz.2], hz.2.ne⟩) hinj
  have h2 := acPhi_ac_on hp hp2 hsm'
    (fun z hz => ⟨by linarith [hz.1, hz.2], hz.1, hz.2.ne'⟩) hinj'
  have hle : volume.restrict (Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1) ≪
      volume.restrict {z : ℝ × ℝ | 0 < z.1 ∧ z.1 < z.2} +
        volume.restrict {z : ℝ × ℝ | 0 < z.2 ∧ z.2 < z.1} := by
    refine Measure.AbsolutelyContinuous.mk fun A hA h0 => ?_
    rw [Measure.add_apply, add_eq_zero, Measure.restrict_apply hA,
      Measure.restrict_apply hA] at h0
    rw [Measure.restrict_apply hA]
    refine measure_mono_null ?_ (measure_union_null (measure_union_null h0.1 h0.2) ac_diag_null)
    rintro ⟨x, y⟩ ⟨hxA, ⟨hx0, hx1⟩, ⟨hy0, hy1⟩⟩
    rcases lt_trichotomy x y with h | h | h
    · exact Or.inl (Or.inl ⟨hxA, hx0, h⟩)
    · exact Or.inr h
    · exact Or.inl (Or.inr ⟨hxA, hy0, h⟩)
  refine (hle.map (acPhi_meas p)).trans ?_
  rw [Measure.map_add _ _ (acPhi_meas p)]
  exact h1.add_left h2

theorem jointLaw_ac {p : ℝ} (hp : 1 < p) (hp2 : p ≠ 2) {d : ℕ} (hd : 2 ≤ d) :
    jointLaw p d ≪ (volume : Measure (ℝ × ℝ)) := by
  induction d, hd using Nat.le_induction with
  | base =>
    show jointLaw p (1 + 1) ≪ _
    rw [ac_jointLaw_succ, ac_jointLaw_one, ac_law1_conv]
    exact acPhi_ac_sq hp hp2
  | succ n hn ih =>
    rw [ac_jointLaw_succ]
    have := ac_jointLaw_finite p n
    have := acLaw1_finite p
    exact ac_conv_ac _ _ ih

end
end OMA.P_mo_294247


/-! ## TILT: the Gamma tilt of the joint law on `{0 < a < 1}` -/
namespace OMA.P_mo_294247
open MeasureTheory Filter Set ProbabilityTheory OMA.S_mo_294247 OMA.MeasureInversion
open scoped ENNReal
noncomputable section

/-- The map `y ↦ (Σ yᵢ, Σ yᵢ^β)`. -/
def tiltT (β : ℝ) (d : ℕ) (y : Fin d → ℝ) : ℝ × ℝ := (∑ i, y i, ∑ i, y i ^ β)

/-- The tilt density on `(0,1)` relative to `Gamma(1/p, l)`. -/
def tiltK (p l : ℝ) : ℝ → ℝ≥0∞ :=
  (Ioo (0 : ℝ) 1).indicator
    (fun y => ENNReal.ofReal (Real.Gamma (shape p + 1) * l ^ (-shape p) * Real.exp (l * y)))

lemma tilt_measurable_T (β : ℝ) (d : ℕ) : Measurable (tiltT β d) := by
  unfold tiltT
  fun_prop

lemma tilt_measurable_K (p l : ℝ) : Measurable (tiltK p l) := by
  unfold tiltK
  exact (Measurable.ennreal_ofReal (by fun_prop)).indicator measurableSet_Ioo

lemma tilt_map_withDensity_comp {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) {T : X → Y} (hT : Measurable T) {f : Y → ℝ≥0∞} (hf : Measurable f) :
    (μ.withDensity (fun x => f (T x))).map T = (μ.map T).withDensity f := by
  ext s hs
  rw [Measure.map_apply hT hs, withDensity_apply _ (hT hs), withDensity_apply _ hs,
    setLIntegral_map hs hf hT]

lemma tilt_map_volume_div {c : ℝ} (hc : 0 < c) :
    (volume : Measure ℝ).map (fun x => x / c) = ENNReal.ofReal c • volume := by
  have h := Real.map_volume_mul_right (inv_ne_zero hc.ne')
  rw [inv_inv, abs_of_pos hc] at h
  simpa only [div_eq_mul_inv] using h

lemma tilt_gamma_scale {α l : ℝ} (hl : 0 < l) :
    gammaMeasure α l = (gammaMeasure α 1).map (fun y => y / l) := by
  have hmeas : Measurable (fun y : ℝ => gammaPDF α 1 (y * l)) :=
    (measurable_gammaPDFReal α 1).ennreal_ofReal.comp (measurable_id.mul_const l)
  have h1 : volume.withDensity (gammaPDF α 1) =
      volume.withDensity (fun y => (fun z => gammaPDF α 1 (z * l)) (y / l)) := by
    congr 1
    funext y
    simp only [div_mul_cancel₀ y hl.ne']
  have hdiv : Measurable (fun y : ℝ => y / l) := by fun_prop
  unfold gammaMeasure
  rw [h1, tilt_map_withDensity_comp volume hdiv hmeas,
    tilt_map_volume_div hl, withDensity_smul_measure, ← withDensity_smul' _ _ ENNReal.ofReal_ne_top]
  congr 1
  funext y
  simp only [Pi.smul_apply, smul_eq_mul]
  rcases lt_or_ge y 0 with hy | hy
  · rw [gammaPDF_of_neg hy, gammaPDF_of_neg (mul_neg_of_neg_of_pos hy hl), mul_zero]
  · rw [gammaPDF_of_nonneg hy, gammaPDF_of_nonneg (mul_nonneg hy hl.le),
      ← ENNReal.ofReal_mul hl.le]
    congr 1
    rw [Real.mul_rpow hy hl.le, Real.one_rpow, Real.rpow_sub_one hl.ne', one_mul, mul_comm y l]
    field_simp

lemma tilt_map_vol_prod {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (volume : Measure (ℝ × ℝ)).map (fun z => (z.1 / a, z.2 / b)) =
      ENNReal.ofReal (a * b) • (volume : Measure (ℝ × ℝ)) := by
  rw [Measure.volume_eq_prod]
  have h : (fun z : ℝ × ℝ => (z.1 / a, z.2 / b)) = Prod.map (fun x => x / a) (fun x => x / b) :=
    rfl
  have hda : Measurable (fun x : ℝ => x / a) := by fun_prop
  have hdb : Measurable (fun x : ℝ => x / b) := by fun_prop
  rw [h, ← Measure.map_prod_map _ _ hda hdb,
    tilt_map_volume_div ha, tilt_map_volume_div hb, Measure.prod_smul_left,
    Measure.prod_smul_right, smul_smul, ENNReal.ofReal_mul ha.le]

lemma tilt_map_withDensity_scale {a b : ℝ} (ha : 0 < a) (hb : 0 < b) {G : ℝ × ℝ → ℝ≥0∞}
    (hG : Measurable G) :
    ((volume : Measure (ℝ × ℝ)).withDensity G).map (fun z => (z.1 / a, z.2 / b)) =
      (volume : Measure (ℝ × ℝ)).withDensity
        (fun z => ENNReal.ofReal (a * b) * G (a * z.1, b * z.2)) := by
  have hD : Measurable (fun z : ℝ × ℝ => (z.1 / a, z.2 / b)) := by fun_prop
  have hG' : Measurable (fun z : ℝ × ℝ => G (a * z.1, b * z.2)) := hG.comp (by fun_prop)
  have h1 : (volume : Measure (ℝ × ℝ)).withDensity G = (volume : Measure (ℝ × ℝ)).withDensity
      (fun z => (fun w : ℝ × ℝ => G (a * w.1, b * w.2)) ((fun z : ℝ × ℝ => (z.1 / a, z.2 / b)) z)) := by
    congr 1
    funext z
    congr 1
    ext <;> field_simp
  rw [h1, tilt_map_withDensity_comp _ hD hG', tilt_map_vol_prod ha hb, withDensity_smul_measure,
    ← withDensity_smul' _ _ ENNReal.ofReal_ne_top]
  rfl

lemma tilt_gamma_ae_nonneg (α r : ℝ) : ∀ᵐ x ∂(gammaMeasure α r), 0 ≤ x := by
  have hm : Measurable (gammaPDF α r) := (measurable_gammaPDFReal α r).ennreal_ofReal
  rw [gammaMeasure, ae_withDensity_iff hm]
  refine ae_of_all _ fun x hx => ?_
  by_contra h
  exact hx (gammaPDF_of_neg (not_le.mp h))

lemma tilt_gamma_ae_pos {α : ℝ} (hα1 : α ≠ 1) (r : ℝ) : ∀ᵐ x ∂(gammaMeasure α r), 0 < x := by
  have hm : Measurable (gammaPDF α r) := (measurable_gammaPDFReal α r).ennreal_ofReal
  rw [gammaMeasure, ae_withDensity_iff hm]
  refine ae_of_all _ fun x hx => ?_
  rcases lt_trichotomy x 0 with h | h | h
  · exact absurd (gammaPDF_of_neg h) hx
  · subst h
    refine absurd ?_ hx
    rw [gammaPDF_of_nonneg le_rfl, Real.zero_rpow (sub_ne_zero.mpr hα1)]
    simp
  · exact h

lemma tilt_pi_ae {d : ℕ} (μ : Measure ℝ) [SigmaFinite μ] {P : ℝ → Prop} (h : ∀ᵐ x ∂μ, P x) :
    ∀ᵐ y ∂(Measure.pi fun _ : Fin d => μ), ∀ i, P (y i) := by
  rw [Filter.eventually_all]
  intro i
  exact Measure.tendsto_eval_ae_ae.eventually h

/-- Product of densities over `Measure.pi`, for a probability base measure. -/
lemma tilt_pi_withDensity (d : ℕ) (μ : Measure ℝ) [IsProbabilityMeasure μ] {f : ℝ → ℝ≥0∞}
    (hf : Measurable f) [SigmaFinite (μ.withDensity f)] :
    Measure.pi (fun _ : Fin d => μ.withDensity f) =
      (Measure.pi fun _ : Fin d => μ).withDensity (fun x => ∏ i, f (x i)) := by
  classical
  refine Measure.pi_eq fun s hs => ?_
  have hS : MeasurableSet (Set.univ.pi s) := MeasurableSet.univ_pi hs
  have hind : (Set.univ.pi s).indicator (fun x : Fin d → ℝ => ∏ i, f (x i)) =
      fun x => ∏ i, (s i).indicator f (x i) := by
    funext x
    by_cases hx : x ∈ Set.univ.pi s
    · rw [Set.indicator_of_mem hx]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [Set.indicator_of_mem (hx i (Set.mem_univ i))]
    · rw [Set.indicator_of_notMem hx]
      simp only [Set.mem_pi, Set.mem_univ, true_implies, not_forall] at hx
      obtain ⟨i, hi⟩ := hx
      exact (Finset.prod_eq_zero (Finset.mem_univ i) (Set.indicator_of_notMem hi _)).symm
  rw [withDensity_apply _ hS, ← lintegral_indicator hS, hind,
    lintegral_prod_eq_prod_lintegral_of_indepFun Finset.univ
      (fun i (x : Fin d → ℝ) => (s i).indicator f (x i))
      (iIndepFun_pi (μ := fun _ => μ) (X := fun i => (s i).indicator f)
        (fun i => (hf.indicator (hs i)).aemeasurable))
      (fun i => (hf.indicator (hs i)).comp (measurable_pi_apply i))]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [withDensity_apply _ (hs i), ← lintegral_indicator (hs i)]
  exact (measurePreserving_eval (fun _ : Fin d => μ) i).lintegral_comp (hf.indicator (hs i))

/-- Law of `U^p`, `U` uniform on `(0,1)`, as a tilt of `Gamma(1/p, l)`. -/
lemma tilt_law1 {p : ℝ} (hp : 1 < p) {l : ℝ} (hl : 0 < l) :
    (volume.restrict (Ioo (0 : ℝ) 1)).map (fun x => x ^ p) =
      (gammaMeasure (shape p) l).withDensity (tiltK p l) := by
  have hp0 : 0 < p := by linarith
  have hsh : shape p = p⁻¹ := one_div p
  have ha : 0 < p⁻¹ := inv_pos.mpr hp0
  have hpow : Measurable (fun x : ℝ => x ^ p) := measurable_id.pow_const p
  have hgm : Measurable (gammaPDF p⁻¹ l) := (measurable_gammaPDFReal _ l).ennreal_ofReal
  have hKm : Measurable (fun y : ℝ =>
      ENNReal.ofReal (Real.Gamma (p⁻¹ + 1) * l ^ (-p⁻¹) * Real.exp (l * y))) := by fun_prop
  rw [tiltK, hsh]
  ext s hs
  have hA : MeasurableSet (s ∩ Ioo (0 : ℝ) 1) := hs.inter measurableSet_Ioo
  have hset : (fun x : ℝ => x ^ p) ⁻¹' s ∩ Ioo 0 1 =
      (fun y : ℝ => y ^ p⁻¹) '' (s ∩ Ioo 0 1) := by
    ext x
    constructor
    · rintro ⟨hxs, hx0, hx1⟩
      exact ⟨x ^ p, ⟨hxs, Real.rpow_pos_of_pos hx0 p, Real.rpow_lt_one hx0.le hx1 hp0⟩,
        Real.rpow_rpow_inv hx0.le hp0.ne'⟩
    · rintro ⟨y, ⟨hys, hy0, hy1⟩, rfl⟩
      refine ⟨?_, Real.rpow_pos_of_pos hy0 _, Real.rpow_lt_one hy0.le hy1 ha⟩
      show (y ^ p⁻¹) ^ p ∈ s
      rw [Real.rpow_inv_rpow hy0.le hp0.ne']
      exact hys
  have hderiv : ∀ y ∈ s ∩ Ioo (0 : ℝ) 1,
      HasDerivWithinAt (fun y : ℝ => y ^ p⁻¹) (p⁻¹ * y ^ (p⁻¹ - 1)) (s ∩ Ioo 0 1) y :=
    fun y hy => (Real.hasDerivAt_rpow_const (Or.inl hy.2.1.ne')).hasDerivWithinAt
  have hinj : InjOn (fun y : ℝ => y ^ p⁻¹) (s ∩ Ioo 0 1) := by
    intro y1 hy1 y2 hy2 h
    have h' := congrArg (fun t : ℝ => t ^ p) h
    simp only at h'
    rwa [Real.rpow_inv_rpow hy1.2.1.le hp0.ne', Real.rpow_inv_rpow hy2.2.1.le hp0.ne'] at h'
  rw [Measure.map_apply hpow hs, Measure.restrict_apply (hpow hs), hset,
    ← setLIntegral_one ((fun y : ℝ => y ^ p⁻¹) '' (s ∩ Ioo 0 1)),
    lintegral_image_eq_lintegral_abs_deriv_mul hA hderiv hinj (fun _ => 1),
    withDensity_indicator measurableSet_Ioo, withDensity_apply _ hs, Measure.restrict_restrict hs,
    gammaMeasure, setLIntegral_withDensity_eq_setLIntegral_mul _ hgm hKm hA]
  refine setLIntegral_congr_fun hA (fun y hy => ?_)
  have hy0 : 0 < y := hy.2.1
  simp only [Pi.mul_apply, mul_one]
  have hG : 0 < Real.Gamma p⁻¹ := Real.Gamma_pos_of_pos ha
  have hlp : 0 < l ^ p⁻¹ := Real.rpow_pos_of_pos hl _
  rw [gammaPDF_of_nonneg hy0.le, ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  rw [abs_of_pos (by positivity), Real.Gamma_add_one ha.ne', Real.rpow_neg hl.le, Real.exp_neg]
  field_simp

/-- `jointLaw` as the image of the product of the laws of `Uᵢ^p`. -/
lemma tilt_jointLaw_eq {p : ℝ} (hp : 1 < p) (d : ℕ) :
    jointLaw p d = (Measure.pi fun _ : Fin d =>
      (volume.restrict (Ioo (0 : ℝ) 1)).map (fun x => x ^ p)).map (tiltT (powerRatio p) d) := by
  have hp0 : 0 < p := by linarith
  have hpow : Measurable (fun x : ℝ => x ^ p) := measurable_id.pow_const p
  have hP : Measurable (fun (x : Fin d → ℝ) (i : Fin d) => x i ^ p) :=
    measurable_pi_lambda _ fun i => hpow.comp (measurable_pi_apply i)
  rw [← Measure.pi_map_pi (μ := fun _ => volume.restrict (Ioo (0 : ℝ) 1))
      (f := fun _ x => x ^ p) (fun _ => hpow.aemeasurable),
    Measure.map_map (tilt_measurable_T _ d) hP]
  unfold jointLaw
  refine Measure.map_congr ?_
  filter_upwards [tilt_pi_ae (d := d) (volume.restrict (Ioo (0 : ℝ) 1))
    ((ae_restrict_mem measurableSet_Ioo).mono fun x hx => hx.1)] with x hx
  simp only [Function.comp_apply, tiltT]
  show (∑ i, x i ^ p, ∑ i, x i ^ (2 * p - 2)) = (∑ i, x i ^ p, ∑ i, (x i ^ p) ^ powerRatio p)
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Real.rpow_mul (hx i).le]
  congr 1
  rw [powerRatio]
  field_simp

lemma tilt_map_T_one {α β : ℝ} (hα : 0 < α) {d : ℕ} (hint : Integrable (charFun (νS α β d))) :
    (Measure.pi fun _ : Fin d => gammaMeasure α 1).map (tiltT β d) =
      volume.withDensity (fun z => ENNReal.ofReal (g1 α β d z.1 z.2)) := by
  have := isProbabilityMeasure_gammaMeasure hα one_pos
  have : IsFiniteMeasure (νS α β d) := by unfold νS; infer_instance
  have hT := tilt_measurable_T β d
  have h1 : (νS α β d).map e.symm = (Measure.pi fun _ : Fin d => gammaMeasure α 1).map (tiltT β d) := by
    change (Measure.map (fun y => e (tiltT β d y))
      (Measure.pi fun _ : Fin d => gammaMeasure α 1)).map e.symm = _
    have hm : Measurable (fun y => e (tiltT β d y)) := e.measurable.comp hT
    rw [Measure.map_map e.symm.measurable hm]
    congr 1
  rw [← h1]
  have h2 := eq_withDensity (νS α β d) hint
  calc (νS α β d).map e.symm
      = (volume.withDensity (fun x => ENNReal.ofReal (J (νS α β d) x).re)).map e.symm := by
        rw [← h2]
    _ = _ := map_withDensity_e _

lemma tilt_scale_T {α β : ℝ} (hα : 0 < α) {d : ℕ} (hint : Integrable (charFun (νS α β d)))
    {l : ℝ} (hl : 0 < l) :
    (Measure.pi fun _ : Fin d => gammaMeasure α l).map (tiltT β d) =
      volume.withDensity (fun z => ENNReal.ofReal (l ^ (1 + β) * g1 α β d (l * z.1) (l ^ β * z.2))) := by
  have := isProbabilityMeasure_gammaMeasure hα one_pos
  have : IsFiniteMeasure (νS α β d) := by unfold νS; infer_instance
  have hT := tilt_measurable_T β d
  have hdiv : Measurable (fun x : ℝ => x / l) := measurable_id.div_const l
  have hlb : 0 < l ^ β := Real.rpow_pos_of_pos hl β
  have hG : Measurable (fun z : ℝ × ℝ => ENNReal.ofReal (g1 α β d z.1 z.2)) :=
    (Complex.measurable_re.comp ((continuous_J (νS α β d) hint).measurable.comp
      e.measurable)).ennreal_ofReal
  have hP : Measurable (fun (x : Fin d → ℝ) (i : Fin d) => x i / l) :=
    measurable_pi_lambda _ fun i => hdiv.comp (measurable_pi_apply i)
  have hD : Measurable (fun z : ℝ × ℝ => (z.1 / l, z.2 / l ^ β)) := by fun_prop
  have hae : ∀ᵐ y ∂(Measure.pi fun _ : Fin d => gammaMeasure α 1),
      (tiltT β d ∘ fun (x : Fin d → ℝ) (i : Fin d) => x i / l) y =
        ((fun z : ℝ × ℝ => (z.1 / l, z.2 / l ^ β)) ∘ tiltT β d) y := by
    filter_upwards [tilt_pi_ae (d := d) (gammaMeasure α 1) (tilt_gamma_ae_nonneg α 1)] with y hy
    simp only [Function.comp_apply, tiltT]
    show (∑ i, y i / l, ∑ i, (y i / l) ^ β) = ((∑ i, y i) / l, (∑ i, y i ^ β) / l ^ β)
    rw [Finset.sum_div, Finset.sum_div]
    congr 1
    exact Finset.sum_congr rfl fun i _ => Real.div_rpow (hy i) hl.le β
  rw [tilt_gamma_scale hl, ← Measure.pi_map_pi (μ := fun _ => gammaMeasure α 1)
      (f := fun _ x => x / l) (fun _ => hdiv.aemeasurable),
    Measure.map_map hT hP, Measure.map_congr hae, ← Measure.map_map hD hT, tilt_map_T_one hα hint,
    tilt_map_withDensity_scale hl hlb hG]
  congr 1
  funext z
  show ENNReal.ofReal (l * l ^ β) * ENNReal.ofReal (g1 α β d (l * z.1) (l ^ β * z.2)) = _
  rw [← ENNReal.ofReal_mul (mul_nonneg hl.le hlb.le), Real.rpow_add hl, Real.rpow_one]

/-- Final assembly: restrict a tilted pushforward to `R`. -/
lemma tilt_assembly {X : Type*} [MeasurableSpace X] (P : Measure X) (K : X → ℝ≥0∞)
    {T : X → ℝ × ℝ} (hT : Measurable T) {R : Set (ℝ × ℝ)} (hR : MeasurableSet R)
    {E G : ℝ × ℝ → ℝ≥0∞} (hE : Measurable E) (hG : Measurable G)
    (hKE : ∀ᵐ y ∂P, T y ∈ R → K y = E (T y)) (hPT : P.map T = volume.withDensity G) :
    ((P.withDensity K).map T).restrict R = (volume.restrict R).withDensity (G * E) := by
  have hKE' : K =ᵐ[P.restrict (T ⁻¹' R)] fun y => E (T y) := by
    rw [EventuallyEq, ae_restrict_iff' (hT hR)]
    exact hKE
  rw [Measure.restrict_map hT hR, restrict_withDensity (hT hR), withDensity_congr_ae hKE',
    ← restrict_withDensity (hT hR), ← Measure.restrict_map hT hR,
    tilt_map_withDensity_comp _ hT hE, hPT, ← withDensity_mul _ hG hE, restrict_withDensity hR]

theorem tilt {p : ℝ} (hp : 1 < p) (hp2 : p ≠ 2) {d : ℕ} (hd : 1 ≤ d)
    (hint : Integrable (charFun (νS (shape p) (powerRatio p) d))) {l : ℝ} (hl : 0 < l) :
    (jointLaw p d).restrict {z : ℝ × ℝ | 0 < z.1 ∧ z.1 < 1} =
      ((volume : Measure (ℝ × ℝ)).restrict {z : ℝ × ℝ | 0 < z.1 ∧ z.1 < 1}).withDensity (fun z =>
        ENNReal.ofReal ((Real.Gamma (shape p + 1) * l ^ (-shape p)) ^ d * Real.exp (l * z.1) *
          l ^ (1 + powerRatio p) *
          g1 (shape p) (powerRatio p) d (l * z.1) (l ^ powerRatio p * z.2))) := by
  have hp0 : 0 < p := by linarith
  have hα : 0 < shape p := by unfold shape; positivity
  have hα1 : shape p ≠ 1 := by
    unfold shape
    intro h
    rw [div_eq_one_iff_eq hp0.ne'] at h
    linarith
  have := isProbabilityMeasure_gammaMeasure hα hl
  have : IsFiniteMeasure (νS (shape p) (powerRatio p) d) := by
    have := isProbabilityMeasure_gammaMeasure hα one_pos
    unfold νS
    infer_instance
  have hL1 := tilt_law1 hp hl
  have : IsFiniteMeasure ((gammaMeasure (shape p) l).withDensity (tiltK p l)) := by
    rw [← hL1]
    infer_instance
  have hc0 : 0 ≤ Real.Gamma (shape p + 1) * l ^ (-shape p) :=
    mul_nonneg (Real.Gamma_pos_of_pos (by linarith)).le (Real.rpow_nonneg hl.le _)
  have hR : MeasurableSet {z : ℝ × ℝ | 0 < z.1 ∧ z.1 < 1} :=
    (measurableSet_lt measurable_const measurable_fst).inter
      (measurableSet_lt measurable_fst measurable_const)
  have hE : Measurable (fun z : ℝ × ℝ => ENNReal.ofReal
      ((Real.Gamma (shape p + 1) * l ^ (-shape p)) ^ d * Real.exp (l * z.1))) := by fun_prop
  have hG : Measurable (fun z : ℝ × ℝ => ENNReal.ofReal
      (l ^ (1 + powerRatio p) * g1 (shape p) (powerRatio p) d (l * z.1) (l ^ powerRatio p * z.2))) :=
    ((measurable_const.mul ((Complex.measurable_re.comp
      ((continuous_J (νS (shape p) (powerRatio p) d) hint).measurable.comp e.measurable)).comp
      (by fun_prop : Measurable (fun z : ℝ × ℝ => (l * z.1, l ^ powerRatio p * z.2)))))).ennreal_ofReal
  have hKE : ∀ᵐ y ∂(Measure.pi fun _ : Fin d => gammaMeasure (shape p) l),
      tiltT (powerRatio p) d y ∈ {z : ℝ × ℝ | 0 < z.1 ∧ z.1 < 1} →
        (∏ i, tiltK p l (y i)) = ENNReal.ofReal
          ((Real.Gamma (shape p + 1) * l ^ (-shape p)) ^ d * Real.exp (l * ∑ i, y i)) := by
    filter_upwards [tilt_pi_ae (d := d) (gammaMeasure (shape p) l) (tilt_gamma_ae_pos hα1 l)]
      with y hy hyR
    have hsum : ∑ i, y i < 1 := hyR.2
    have hy1 : ∀ i, y i < 1 := fun i =>
      lt_of_le_of_lt (Finset.single_le_sum (fun j _ => (hy j).le) (Finset.mem_univ i)) hsum
    have hk : ∀ i, tiltK p l (y i) = ENNReal.ofReal
        (Real.Gamma (shape p + 1) * l ^ (-shape p) * Real.exp (l * y i)) :=
      fun i => by
        rw [tiltK]
        exact Set.indicator_of_mem (show y i ∈ Ioo (0 : ℝ) 1 from ⟨hy i, hy1 i⟩) _
    simp only [hk]
    rw [← ENNReal.ofReal_prod_of_nonneg (fun i _ => mul_nonneg hc0 (Real.exp_pos _).le)]
    congr 1
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      ← Real.exp_sum, ← Finset.mul_sum]
  rw [tilt_jointLaw_eq hp d, hL1, tilt_pi_withDensity d _ (tilt_measurable_K p l),
    tilt_assembly _ _ (tilt_measurable_T _ d) hR hE hG hKE (tilt_scale_T hα hint hl)]
  congr 1
  funext z
  simp only [Pi.mul_apply]
  have hg1 : 0 ≤ g1 (shape p) (powerRatio p) d (l * z.1) (l ^ powerRatio p * z.2) :=
    J_re_nonneg _ hint _
  rw [← ENNReal.ofReal_mul (mul_nonneg (Real.rpow_nonneg hl.le _) hg1)]
  congr 1
  ring

end
end OMA.P_mo_294247


/-! ## GM: the two-dimensional Gaussian integral and the moments of `νc`. -/
namespace OMA.P_mo_294247

open MeasureTheory Complex Filter Set ProbabilityTheory OMA.S_mo_294247
open scoped RealInnerProductSpace ENNReal

noncomputable section

lemma GM_e0 (z : ℝ × ℝ) : e z 0 = z.1 := by simp [e_apply]

lemma GM_e1 (z : ℝ × ℝ) : e z 1 = z.2 := by simp [e_apply]

lemma GM_inner (z : ℝ × ℝ) (ξ : E2) : ⟪e z, ξ⟫ = z.1 * ξ 0 + z.2 * ξ 1 := by
  simp only [PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply, conj_trivial, GM_e0, GM_e1]
  ring

lemma GM_normsq (z : ℝ × ℝ) : ‖e z‖ ^ 2 = z.1 ^ 2 + z.2 ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, GM_e0, GM_e1]

lemma GM_normsq' (ξ : E2) : ‖ξ‖ ^ 2 = ξ 0 ^ 2 + ξ 1 ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]

/-- The positive definite quadratic form dominates a multiple of the squared norm. -/
lemma GM_quad_lb {a b c : ℝ} (ha : 0 < a) (hdet : 0 < a * c - b ^ 2) (x y : ℝ) :
    (a * c - b ^ 2) / (a + c) * (x ^ 2 + y ^ 2) ≤ a * x ^ 2 + 2 * b * x * y + c * y ^ 2 := by
  have hc : 0 < c := by nlinarith [sq_nonneg b]
  have hs : 0 < a + c := by linarith
  rw [div_mul_eq_mul_div, div_le_iff₀ hs]
  nlinarith [sq_nonneg (a * x + b * y), sq_nonneg (b * x + c * y)]

theorem gauss_integrable {a b c : ℝ} (ha : 0 < a) (hdet : 0 < a * c - b ^ 2) :
    Integrable (fun ξ : E2 => Real.exp (-((a * ξ 0 ^ 2 + 2 * b * ξ 0 * ξ 1 + c * ξ 1 ^ 2) / 2))) := by
  have hc : 0 < c := by nlinarith [sq_nonneg b]
  have hs : 0 < a + c := by linarith
  set k := (a * c - b ^ 2) / (a + c) / 2 with hk
  have hk0 : 0 < k := div_pos (div_pos hdet hs) two_pos
  have hG : Integrable (fun v : E2 => Real.exp (-k * ‖v‖ ^ 2)) := by
    have h0 := (GaussianFourier.integrable_cexp_neg_mul_sq_norm_add (V := E2) (b := (k : ℂ))
      (by simpa using hk0) 0 0).norm
    refine h0.congr (Eventually.of_forall fun v => ?_)
    simp only [inner_zero_left, ofReal_zero, mul_zero, add_zero, Complex.norm_exp]
    rw [← ofReal_pow, ← ofReal_neg, ← ofReal_mul, ofReal_re]
  refine hG.mono' ?_ (Eventually.of_forall fun ξ => ?_)
  · exact (by fun_prop : Continuous fun ξ : E2 =>
      Real.exp (-((a * ξ 0 ^ 2 + 2 * b * ξ 0 * ξ 1 + c * ξ 1 ^ 2) / 2))).aestronglyMeasurable
  · rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    apply Real.exp_le_exp.mpr
    have h1 := GM_quad_lb ha hdet (ξ 0) (ξ 1)
    have h2 : -k * ‖ξ‖ ^ 2 = -((a * c - b ^ 2) / (a + c) * (ξ 0 ^ 2 + ξ 1 ^ 2)) / 2 := by
      rw [GM_normsq', hk]
      ring
    rw [h2]
    linarith

/-- `cpow` of a nonnegative real at `1/2` is the real square root. -/
lemma GM_cpow_half {x : ℝ} (hx : 0 ≤ x) : (x : ℂ) ^ (1 / 2 : ℂ) = ((Real.sqrt x : ℝ) : ℂ) := by
  rw [Real.sqrt_eq_rpow, Complex.ofReal_cpow hx]
  norm_num

lemma GM_norm_factor (t r : ℝ) : ‖cexp (-(t : ℂ) * I) * cexp (-(r : ℂ))‖ = Real.exp (-r) := by
  rw [norm_mul, ← ofReal_neg, Complex.norm_exp_ofReal_mul_I, ← ofReal_neg, ← ofReal_exp,
    Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), one_mul]

theorem gauss_integral {a b c : ℝ} (ha : 0 < a) (hdet : 0 < a * c - b ^ 2) (y : ℝ) :
    ∫ ξ : E2, cexp (-((y * ξ 1 : ℝ) : ℂ) * I) *
        cexp (-(((a * ξ 0 ^ 2 + 2 * b * ξ 0 * ξ 1 + c * ξ 1 ^ 2) / 2 : ℝ) : ℂ)) =
      ((2 * Real.pi / Real.sqrt (a * c - b ^ 2) *
        Real.exp (-(a * y ^ 2) / (2 * (a * c - b ^ 2))) : ℝ) : ℂ) := by
  have hc : 0 < c := by nlinarith [sq_nonneg b]
  have ha' : (a : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
  have hD' : (a : ℂ) * c - b ^ 2 ≠ 0 := by exact_mod_cast hdet.ne'
  have h2pa : 0 < 2 * Real.pi / a := by positivity
  have h2pD : 0 < 2 * Real.pi * a / (a * c - b ^ 2) := by positivity
  have hDa : 0 < (a * c - b ^ 2) / (2 * a) := by positivity
  set G : E2 → ℂ := fun ξ => cexp (-((y * ξ 1 : ℝ) : ℂ) * I) *
        cexp (-(((a * ξ 0 ^ 2 + 2 * b * ξ 0 * ξ 1 + c * ξ 1 ^ 2) / 2 : ℝ) : ℂ)) with hGdef
  have hGi : Integrable G := by
    refine (gauss_integrable ha hdet).mono' ?_ (Eventually.of_forall fun ξ => ?_)
    · exact (by fun_prop : Continuous G).aestronglyMeasurable
    · exact (GM_norm_factor _ _).le
  have hGe : Integrable (fun z : ℝ × ℝ => G (e z)) (volume.prod volume) :=
    (e_mp.integrable_comp_emb e.measurableEmbedding).mpr hGi
  rw [← e_mp.integral_comp' G]
  have hF : ∫ z : ℝ × ℝ, G (e z) = ∫ v : ℝ, ∫ u : ℝ, G (e (u, v)) := integral_prod_symm _ hGe
  rw [hF]
  -- inner integral
  have hin : ∀ v : ℝ, ∫ u : ℝ, G (e (u, v)) =
      (((Real.sqrt (2 * Real.pi / a)) : ℝ) : ℂ) *
        cexp (((-((a * c - b ^ 2) / (2 * a)) : ℝ) : ℂ) * (v : ℂ) ^ 2 + (-(y : ℂ) * I) * v + 0) := by
    intro v
    have h1 : (fun u : ℝ => G (e (u, v))) = fun u : ℝ =>
        cexp (((-(a / 2) : ℝ) : ℂ) * (u : ℂ) ^ 2 + ((-(b * v) : ℝ) : ℂ) * (u : ℂ) +
          (((-(c / 2 * v ^ 2)) : ℝ) - (y : ℂ) * v * I)) := by
      funext u
      rw [hGdef]
      simp only [GM_e0, GM_e1]
      rw [← Complex.exp_add]
      congr 1
      push_cast
      ring
    rw [h1, integral_cexp_quadratic (b := ((-(a / 2) : ℝ) : ℂ)) (by rw [ofReal_re]; linarith)]
    congr 1
    · rw [← GM_cpow_half h2pa.le]
      congr 1
      push_cast
      field_simp
    · congr 1
      push_cast
      field_simp
      ring
  simp_rw [hin]
  rw [integral_const_mul, integral_cexp_quadratic
    (b := ((-((a * c - b ^ 2) / (2 * a)) : ℝ) : ℂ)) (by rw [ofReal_re]; linarith)]
  have hK : (Real.pi : ℂ) / -(((-((a * c - b ^ 2) / (2 * a)) : ℝ) : ℂ)) =
      ((2 * Real.pi * a / (a * c - b ^ 2) : ℝ) : ℂ) := by
    push_cast
    field_simp
  have hI2 : (-(y : ℂ) * I) ^ 2 = -((y : ℂ) ^ 2) := by
    rw [mul_pow, I_sq]
    ring
  have hE : (0 : ℂ) - (-(y : ℂ) * I) ^ 2 / (4 * (((-((a * c - b ^ 2) / (2 * a)) : ℝ) : ℂ))) =
      ((-(a * y ^ 2) / (2 * (a * c - b ^ 2)) : ℝ) : ℂ) := by
    rw [hI2]
    push_cast
    field_simp
    ring
  rw [hK, hE, GM_cpow_half h2pD.le, ← ofReal_exp, ← ofReal_mul, ← ofReal_mul]
  congr 1
  rw [← mul_assoc, ← Real.sqrt_mul h2pa.le]
  have hsq : 2 * Real.pi / a * (2 * Real.pi * a / (a * c - b ^ 2)) =
      (2 * Real.pi) ^ 2 / (a * c - b ^ 2) := by
    field_simp
  rw [hsq, Real.sqrt_div (sq_nonneg (2 * Real.pi)),
    Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 2 * Real.pi)]

/-! ### Moments of the Gamma law -/

/-- The Gamma weight `exp(-x) x^(s-1)`. -/
def GMw (s x : ℝ) : ℝ := Real.exp (-x) * x ^ (s - 1)

lemma GMw_shift {s x : ℝ} (hx : 0 < x) (a : ℝ) : GMw (s + a) x = GMw s x * x ^ a := by
  unfold GMw
  rw [show s + a - 1 = (s - 1) + a by ring, Real.rpow_add hx]
  ring

lemma GM_pdf_smul {α : ℝ} (hα : 0 < α) (f : ℝ → ℝ) (x : ℝ) :
    (gammaPDF α 1 x).toReal • f x =
      (Ici 0).indicator (fun x => f x * GMw α x / Real.Gamma α) x := by
  rw [gammaPDF, ENNReal.toReal_ofReal (gammaPDFReal_nonneg hα one_pos x), smul_eq_mul]
  by_cases hx : 0 ≤ x
  · rw [indicator_of_mem (show x ∈ Ici 0 from hx), gammaPDFReal, if_pos hx]
    simp only [GMw, Real.one_rpow, one_mul]
    ring
  · rw [indicator_of_notMem (show x ∉ Ici 0 from hx), gammaPDFReal, if_neg hx, zero_mul]

lemma GM_meas_pdf (α : ℝ) : Measurable (gammaPDF α 1) :=
  (measurable_gammaPDFReal α 1).ennreal_ofReal

lemma GM_fin_pdf (α : ℝ) : ∀ᵐ x ∂(volume : Measure ℝ), gammaPDF α 1 x < ∞ :=
  ae_of_all _ fun _ => ENNReal.ofReal_lt_top

lemma GM_int_gamma {α : ℝ} (hα : 0 < α) (f : ℝ → ℝ) :
    ∫ x, f x ∂(gammaMeasure α 1) = (∫ x in Ioi 0, f x * GMw α x) / Real.Gamma α := by
  rw [gammaMeasure, integral_withDensity_eq_integral_toReal_smul (GM_meas_pdf α) (GM_fin_pdf α)]
  simp_rw [GM_pdf_smul hα f]
  rw [integral_indicator measurableSet_Ici, integral_Ici_eq_integral_Ioi, integral_div]

lemma GM_intble_gamma {α : ℝ} (hα : 0 < α) {f : ℝ → ℝ}
    (hf : IntegrableOn (fun x => f x * GMw α x) (Ioi 0)) : Integrable f (gammaMeasure α 1) := by
  rw [gammaMeasure, integrable_withDensity_iff_integrable_smul' (GM_meas_pdf α) (GM_fin_pdf α)]
  simp_rw [GM_pdf_smul hα f]
  rw [integrable_indicator_iff measurableSet_Ici]
  exact (integrableOn_Ici_iff_integrableOn_Ioi).mpr (hf.div_const _)

/-- Six-term linear combinations of Gamma weights. -/
lemma GM_lin6 {s1 s2 s3 s4 s5 s6 : ℝ} (h1 : 0 < s1) (h2 : 0 < s2) (h3 : 0 < s3) (h4 : 0 < s4)
    (h5 : 0 < s5) (h6 : 0 < s6) (c1 c2 c3 c4 c5 c6 : ℝ) :
    IntegrableOn (fun x => c1 * GMw s1 x + c2 * GMw s2 x + c3 * GMw s3 x + c4 * GMw s4 x +
      c5 * GMw s5 x + c6 * GMw s6 x) (Ioi 0) ∧
    ∫ x in Ioi 0, (c1 * GMw s1 x + c2 * GMw s2 x + c3 * GMw s3 x + c4 * GMw s4 x +
      c5 * GMw s5 x + c6 * GMw s6 x) =
      c1 * Real.Gamma s1 + c2 * Real.Gamma s2 + c3 * Real.Gamma s3 + c4 * Real.Gamma s4 +
        c5 * Real.Gamma s5 + c6 * Real.Gamma s6 := by
  have j : ∀ {s : ℝ}, 0 < s → ∀ c : ℝ, IntegrableOn (fun x => c * GMw s x) (Ioi 0) :=
    fun hs c => (Real.GammaIntegral_convergent hs).const_mul c
  have g : ∀ {s : ℝ}, 0 < s → ∀ c : ℝ, ∫ x in Ioi 0, c * GMw s x = c * Real.Gamma s := by
    intro s hs c
    rw [integral_const_mul]
    congr 1
    exact (Real.Gamma_eq_integral hs).symm
  have k2 : IntegrableOn (fun x => c1 * GMw s1 x + c2 * GMw s2 x) (Ioi 0) :=
    (j h1 c1).add (j h2 c2)
  have k3 : IntegrableOn (fun x => c1 * GMw s1 x + c2 * GMw s2 x + c3 * GMw s3 x) (Ioi 0) :=
    k2.add (j h3 c3)
  have k4 : IntegrableOn (fun x => c1 * GMw s1 x + c2 * GMw s2 x + c3 * GMw s3 x +
      c4 * GMw s4 x) (Ioi 0) := k3.add (j h4 c4)
  have k5 : IntegrableOn (fun x => c1 * GMw s1 x + c2 * GMw s2 x + c3 * GMw s3 x +
      c4 * GMw s4 x + c5 * GMw s5 x) (Ioi 0) := k4.add (j h5 c5)
  have k6 : IntegrableOn (fun x => c1 * GMw s1 x + c2 * GMw s2 x + c3 * GMw s3 x +
      c4 * GMw s4 x + c5 * GMw s5 x + c6 * GMw s6 x) (Ioi 0) := k5.add (j h6 c6)
  refine ⟨k6, ?_⟩
  rw [integral_add, integral_add, integral_add, integral_add, integral_add, g h1, g h2, g h3,
    g h4, g h5, g h6]
  all_goals first
    | exact k5 | exact k4 | exact k3 | exact k2 | exact j h1 c1 | exact j h2 c2
    | exact j h3 c3 | exact j h4 c4 | exact j h5 c5 | exact j h6 c6

/-- Pointwise expansion of a quadratic form in `(x - α, x^β - m)` against the weight. -/
lemma GM_quadform {α β m p q r x : ℝ} (hx : 0 < x) :
    (p * (x - α) ^ 2 + 2 * q * ((x - α) * (x ^ β - m)) + r * (x ^ β - m) ^ 2) * GMw α x =
      p * GMw (α + 2) x + (-2 * α * p - 2 * q * m) * GMw (α + 1) x +
        2 * q * GMw (α + (β + 1)) x + (-2 * q * α - 2 * m * r) * GMw (α + β) x +
        r * GMw (α + 2 * β) x + (α ^ 2 * p + 2 * α * m * q + m ^ 2 * r) * GMw α x := by
  have e1 : GMw (α + 1) x = GMw α x * x := by rw [GMw_shift hx, Real.rpow_one]
  have e2 : GMw (α + 2) x = GMw α x * x ^ 2 := by rw [GMw_shift hx, Real.rpow_two]
  have e3 : GMw (α + β) x = GMw α x * x ^ β := GMw_shift hx β
  have e4 : GMw (α + (β + 1)) x = GMw α x * (x ^ β * x) := by
    rw [GMw_shift hx, Real.rpow_add hx, Real.rpow_one]
  have e5 : GMw (α + 2 * β) x = GMw α x * (x ^ β) ^ 2 := by
    rw [GMw_shift hx, two_mul, Real.rpow_add hx]
    ring
  rw [e1, e2, e3, e4, e5]
  ring

/-- Pointwise expansion of a linear form in `(x - α, x^β - m)` against the weight. -/
lemma GM_linform {α β m u v x : ℝ} (hx : 0 < x) :
    ((x - α) * u + (x ^ β - m) * v) * GMw α x =
      u * GMw (α + 1) x + (-(α * u) - m * v) * GMw α x + v * GMw (α + β) x +
        0 * GMw α x + 0 * GMw α x + 0 * GMw α x := by
  rw [GMw_shift hx 1, GMw_shift hx β, Real.rpow_one]
  ring

lemma GM_quadform_int {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (p q r : ℝ) :
    IntegrableOn (fun x => (p * (x - α) ^ 2 + 2 * q * ((x - α) * (x ^ β - gammaMoment α β)) +
      r * (x ^ β - gammaMoment α β) ^ 2) * GMw α x) (Ioi 0) ∧
    ∫ x in Ioi 0, (p * (x - α) ^ 2 + 2 * q * ((x - α) * (x ^ β - gammaMoment α β)) +
      r * (x ^ β - gammaMoment α β) ^ 2) * GMw α x =
      Real.Gamma α * (p * α + 2 * q * (β * gammaMoment α β) +
        r * (gammaMoment α (2 * β) - gammaMoment α β ^ 2)) := by
  set m := gammaMoment α β with hm
  obtain ⟨hI, hV⟩ := GM_lin6 (s1 := α + 2) (s2 := α + 1) (s3 := α + (β + 1)) (s4 := α + β)
    (s5 := α + 2 * β) (s6 := α) (by positivity) (by positivity) (by positivity) (by positivity)
    (by positivity) hα p (-2 * α * p - 2 * q * m) (2 * q) (-2 * q * α - 2 * m * r) r
    (α ^ 2 * p + 2 * α * m * q + m ^ 2 * r)
  have hcongr : EqOn (fun x => (p * (x - α) ^ 2 + 2 * q * ((x - α) * (x ^ β - m)) +
      r * (x ^ β - m) ^ 2) * GMw α x) (fun x => p * GMw (α + 2) x +
        (-2 * α * p - 2 * q * m) * GMw (α + 1) x +
        2 * q * GMw (α + (β + 1)) x + (-2 * q * α - 2 * m * r) * GMw (α + β) x +
        r * GMw (α + 2 * β) x + (α ^ 2 * p + 2 * α * m * q + m ^ 2 * r) * GMw α x) (Ioi 0) :=
    fun x hx => GM_quadform hx
  refine ⟨hI.congr_fun hcongr.symm measurableSet_Ioi, ?_⟩
  rw [setIntegral_congr_fun measurableSet_Ioi hcongr, hV]
  have hG' : Real.Gamma α ≠ 0 := (Real.Gamma_pos_of_pos hα).ne'
  have g1 : Real.Gamma (α + 1) = α * Real.Gamma α := Real.Gamma_add_one hα.ne'
  have g2 : Real.Gamma (α + 2) = (α + 1) * (α * Real.Gamma α) := by
    rw [show α + 2 = (α + 1) + 1 by ring, Real.Gamma_add_one (by positivity), g1]
  have gm : Real.Gamma (α + β) = m * Real.Gamma α := by
    rw [hm, gammaMoment, div_mul_cancel₀ _ hG']
  have gm1 : Real.Gamma (α + (β + 1)) = (α + β) * (m * Real.Gamma α) := by
    rw [← add_assoc, Real.Gamma_add_one (by positivity), gm]
  have gM : Real.Gamma (α + 2 * β) = gammaMoment α (2 * β) * Real.Gamma α := by
    rw [gammaMoment, div_mul_cancel₀ _ hG']
  rw [g1, g2, gm, gm1, gM]
  ring

lemma GM_meas_map (α β : ℝ) : Measurable (fun x : ℝ => e (x - α, x ^ β - gammaMoment α β)) :=
  e.measurable.comp ((measurable_id.sub_const α).prodMk
    ((measurable_id.pow_const β).sub_const _))

lemma isProb_νc {α β : ℝ} (hα : 0 < α) : IsProbabilityMeasure (νc α β) := by
  have := isProbabilityMeasure_gammaMeasure hα one_pos
  exact Measure.isProbabilityMeasure_map (GM_meas_map α β).aemeasurable

lemma νc_sq {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) : Integrable (fun x : E2 => ‖x‖ ^ 2) (νc α β) := by
  rw [νc, integrable_map_measure (by fun_prop : Continuous fun x : E2 => ‖x‖ ^ 2).aestronglyMeasurable
    (GM_meas_map α β).aemeasurable]
  apply GM_intble_gamma hα
  refine (GM_quadform_int hα hβ 1 0 1).1.congr_fun (fun x _ => ?_) measurableSet_Ioi
  simp only [Function.comp_apply, GM_normsq]
  ring

lemma νc_mean {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (ξ : E2) : ∫ x, ⟪x, ξ⟫ ∂(νc α β) = 0 := by
  rw [νc, integral_map (GM_meas_map α β).aemeasurable
    (by fun_prop : Continuous fun x : E2 => ⟪x, ξ⟫).aestronglyMeasurable]
  simp_rw [GM_inner]
  rw [GM_int_gamma hα]
  set m := gammaMoment α β with hm
  obtain ⟨-, hV⟩ := GM_lin6 (s1 := α + 1) (s2 := α) (s3 := α + β) (s4 := α)
    (s5 := α) (s6 := α) (by positivity) hα (by positivity) hα hα hα (ξ 0)
    (-(α * ξ 0) - m * ξ 1) (ξ 1) 0 0 0
  have hcongr : EqOn (fun x => ((x - α) * ξ 0 + (x ^ β - m) * ξ 1) * GMw α x)
      (fun x => ξ 0 * GMw (α + 1) x + (-(α * ξ 0) - m * ξ 1) * GMw α x + ξ 1 * GMw (α + β) x +
        0 * GMw α x + 0 * GMw α x + 0 * GMw α x) (Ioi 0) :=
    fun x hx => GM_linform hx
  rw [setIntegral_congr_fun measurableSet_Ioi hcongr, hV]
  have hG' : Real.Gamma α ≠ 0 := (Real.Gamma_pos_of_pos hα).ne'
  have g1 : Real.Gamma (α + 1) = α * Real.Gamma α := Real.Gamma_add_one hα.ne'
  have gm : Real.Gamma (α + β) = m * Real.Gamma α := by
    rw [hm, gammaMoment, div_mul_cancel₀ _ hG']
  rw [g1, gm]
  ring

lemma Q_νc {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (ξ : E2) :
    OMA.LCLT.Q (νc α β) ξ = α * ξ 0 ^ 2 + 2 * (β * gammaMoment α β) * ξ 0 * ξ 1 +
      (gammaMoment α (2 * β) - gammaMoment α β ^ 2) * ξ 1 ^ 2 := by
  unfold OMA.LCLT.Q
  rw [νc, integral_map (GM_meas_map α β).aemeasurable
    (by fun_prop : Continuous fun x : E2 => ⟪x, ξ⟫ ^ 2).aestronglyMeasurable]
  simp_rw [GM_inner]
  rw [GM_int_gamma hα]
  have hpt : ∀ x : ℝ, ((x - α) * ξ 0 + (x ^ β - gammaMoment α β) * ξ 1) ^ 2 * GMw α x =
      (ξ 0 ^ 2 * (x - α) ^ 2 + 2 * (ξ 0 * ξ 1) * ((x - α) * (x ^ β - gammaMoment α β)) +
        ξ 1 ^ 2 * (x ^ β - gammaMoment α β) ^ 2) * GMw α x := fun x => by ring
  simp_rw [hpt]
  rw [(GM_quadform_int hα hβ _ _ _).2, mul_div_cancel_left₀ _ (Real.Gamma_pos_of_pos hα).ne']
  ring

end

end OMA.P_mo_294247


/-! ## Decay of the Gamma characteristic function along the curve `x ↦ (x, x^β)` -/
namespace OMA.P_mo_294247
open MeasureTheory Complex Filter Set ProbabilityTheory
open scoped Topology ENNReal
noncomputable section

lemma psi_eq_Ioi {α β : ℝ} (hα0 : 0 < α) (s t : ℝ) :
    psi α β s t = (((Real.Gamma α)⁻¹ : ℝ) : ℂ) *
      ∫ x in Ioi 0, ((Real.exp (-x) * x ^ (α - 1) : ℝ) : ℂ) *
        cexp (((s * x + t * x ^ β : ℝ) : ℂ) * I) := by
  unfold psi gammaMeasure
  rw [integral_withDensity_eq_integral_toReal_smul
    (show Measurable (gammaPDF α 1) from (measurable_gammaPDFReal α 1).ennreal_ofReal)
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  rw [← integral_const_mul, ← integral_Ici_eq_integral_Ioi, ← integral_indicator measurableSet_Ici]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  dsimp only
  by_cases hx : 0 ≤ x
  · rw [Set.indicator_of_mem (Set.mem_Ici.mpr hx), gammaPDF_of_nonneg hx,
      ENNReal.toReal_ofReal (mul_nonneg (mul_nonneg (div_nonneg (by positivity)
        (Real.Gamma_pos_of_pos hα0).le) (Real.rpow_nonneg hx _)) (Real.exp_pos _).le),
      Complex.real_smul]
    have e : ((1 : ℝ) ^ α / Real.Gamma α * x ^ (α - 1) * Real.exp (-(1 * x)) : ℝ) =
        (Real.Gamma α)⁻¹ * (Real.exp (-x) * x ^ (α - 1)) := by
      rw [Real.one_rpow, one_mul]; ring
    rw [e, Complex.ofReal_mul, mul_assoc]
  · rw [Set.indicator_of_notMem (by simpa using hx), gammaPDF_eq, if_neg hx, ENNReal.ofReal_zero,
      ENNReal.toReal_zero, zero_smul]

lemma norm_psi_le_one {α β : ℝ} (hα0 : 0 < α) (s t : ℝ) : ‖psi α β s t‖ ≤ 1 := by
  have := isProbabilityMeasure_gammaMeasure hα0 one_pos
  unfold psi
  calc ‖∫ x, cexp (((s * x + t * x ^ β : ℝ) : ℂ) * I) ∂(gammaMeasure α 1)‖
      ≤ 1 * (gammaMeasure α 1).real univ :=
        norm_integral_le_of_norm_le_const (ae_of_all _ fun x => (Complex.norm_exp_ofReal_mul_I _).le)
    _ = 1 := by simp

lemma continuous_psi {α β : ℝ} (hα0 : 0 < α) (hβ0 : 0 < β) :
    Continuous (fun p : ℝ × ℝ => psi α β p.1 p.2) := by
  have := isProbabilityMeasure_gammaMeasure hα0 one_pos
  have hc : Continuous (fun x : ℝ => x ^ β) := Real.continuous_rpow_const hβ0.le
  unfold psi
  refine continuous_of_dominated (bound := fun _ => (1 : ℝ)) ?_ ?_ (integrable_const _) ?_
  · intro p
    exact (Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp
      ((continuous_const.mul continuous_id).add (continuous_const.mul hc))).mul
        continuous_const)).aestronglyMeasurable
  · intro p
    exact ae_of_all _ fun x => (Complex.norm_exp_ofReal_mul_I _).le
  · exact ae_of_all _ fun x => by fun_prop

lemma integrableOn_amp {α β : ℝ} (hα0 : 0 < α) (s t : ℝ) :
    IntegrableOn (fun x : ℝ => ((Real.exp (-x) * x ^ (α - 1) : ℝ) : ℂ) *
      cexp (((s * x + t * x ^ β : ℝ) : ℂ) * I)) (Ioi 0) := by
  refine (Real.GammaIntegral_convergent hα0).mono' ?_ ?_
  · have hm : Measurable (fun x : ℝ => ((Real.exp (-x) * x ^ (α - 1) : ℝ) : ℂ) *
        cexp (((s * x + t * x ^ β : ℝ) : ℂ) * I)) := by fun_prop
    exact hm.aestronglyMeasurable
  · refine (ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all _ fun x hx => ?_)
    have hx0 : 0 < x := hx
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
      Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg hx0.le _))]

/-- Weighted van der Corput: a decreasing nonnegative weight costs its value at the left end. -/
lemma weighted_bound {g : ℝ → ℂ} {w w' : ℝ → ℝ} {a b B : ℝ} (hab : a ≤ b) (hg : Continuous g)
    (hw : ∀ x ∈ Icc a b, HasDerivAt w (w' x) x) (hw'c : ContinuousOn w' (Icc a b))
    (hw'0 : ∀ x ∈ Icc a b, w' x ≤ 0) (hwb : 0 ≤ w b)
    (hB : ∀ c ∈ Icc a b, ‖∫ x in a..c, g x‖ ≤ B) :
    ‖∫ x in a..b, (w x : ℂ) * g x‖ ≤ B * w a := by
  have hFd : ∀ x, HasDerivAt (fun c => ∫ y in a..c, g y) (g x) x :=
    fun x => (hg.integral_hasStrictDerivAt a x).hasDerivAt
  have hwd : ∀ x ∈ uIcc a b, HasDerivAt (fun y => (w y : ℂ)) (w' x : ℂ) x := by
    intro x hx
    rw [uIcc_of_le hab] at hx
    exact (hw x hx).ofReal_comp
  have hw'i : IntervalIntegrable (fun x => (w' x : ℂ)) volume a b :=
    (Complex.continuous_ofReal.comp_continuousOn hw'c).intervalIntegrable_of_Icc hab
  have hgi : IntervalIntegrable g volume a b := hg.intervalIntegrable a b
  have ibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul hwd (fun x _ => hFd x) hw'i hgi
  rw [ibp, intervalIntegral.integral_same, mul_zero, sub_zero]
  have hB0 : 0 ≤ B := le_trans (norm_nonneg _) (hB a ⟨le_rfl, hab⟩)
  have h1 : ‖(w b : ℂ) * ∫ y in a..b, g y‖ ≤ w b * B := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hwb]
    exact mul_le_mul_of_nonneg_left (hB b ⟨hab, le_rfl⟩) hwb
  have h2 : ‖∫ x in a..b, (w' x : ℂ) * ∫ y in a..x, g y‖ ≤ ∫ x in a..b, -w' x * B := by
    apply intervalIntegral.norm_integral_le_of_norm_le (μ := volume) hab
    · refine ae_of_all _ fun x hx => ?_
      have hx' : x ∈ Icc a b := Ioc_subset_Icc_self hx
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonpos (hw'0 x hx')]
      exact mul_le_mul_of_nonneg_left (hB x hx') (by linarith [hw'0 x hx'])
    · exact (hw'c.neg.mul continuousOn_const).intervalIntegrable_of_Icc hab
  have h3 : ∫ x in a..b, -w' x * B = (w a - w b) * B := by
    rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_neg,
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x hx => hw x (by rwa [uIcc_of_le hab] at hx))
        (hw'c.intervalIntegrable_of_Icc hab)]
    ring
  calc ‖(w b : ℂ) * (∫ y in a..b, g y) - ∫ x in a..b, (w' x : ℂ) * ∫ y in a..x, g y‖
      ≤ ‖(w b : ℂ) * ∫ y in a..b, g y‖ + ‖∫ x in a..b, (w' x : ℂ) * ∫ y in a..x, g y‖ :=
        norm_sub_le _ _
    _ ≤ w b * B + (w a - w b) * B := add_le_add h1 (h2.trans h3.le)
    _ = B * w a := by ring

lemma rpow_le_of_mem {x ρ γ : ℝ} (hρ : 1 ≤ ρ) (hx1 : ρ⁻¹ ≤ x) (hx2 : x ≤ ρ) (hγ1 : γ ≤ 1)
    (hγ2 : -1 ≤ γ) : x ^ γ ≤ ρ := by
  have hρ0 : 0 < ρ := by linarith
  have hx0 : 0 < x := lt_of_lt_of_le (inv_pos.mpr hρ0) hx1
  rcases le_total 0 γ with hγ | hγ
  · calc x ^ γ ≤ ρ ^ γ := Real.rpow_le_rpow hx0.le hx2 hγ
      _ ≤ ρ ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hρ hγ1
      _ = ρ := Real.rpow_one ρ
  · calc x ^ γ ≤ (ρ⁻¹) ^ γ := Real.rpow_le_rpow_of_nonpos (inv_pos.mpr hρ0) hx1 hγ
      _ = ρ ^ (-γ) := by rw [Real.inv_rpow hρ0.le, Real.rpow_neg hρ0.le]
      _ ≤ ρ ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hρ (by linarith)
      _ = ρ := Real.rpow_one ρ

lemma rpow_ge_of_le {x ρ γ : ℝ} (hρ : 1 ≤ ρ) (hx0 : 0 < x) (hx2 : x ≤ ρ) (hγ0 : γ ≤ 0)
    (hγ2 : -2 ≤ γ) : (ρ ^ 2)⁻¹ ≤ x ^ γ := by
  calc (ρ ^ 2)⁻¹ = ρ ^ (-2 : ℝ) := by rw [Real.rpow_neg (by linarith), Real.rpow_two]
    _ ≤ ρ ^ γ := Real.rpow_le_rpow_of_exponent_le hρ hγ2
    _ ≤ x ^ γ := Real.rpow_le_rpow_of_nonpos hx0 hx2 hγ0

lemma tail_zero {α β : ℝ} (hα0 : 0 < α) (s t : ℝ) {ρ : ℝ} (hρ : 1 ≤ ρ) :
    ‖∫ x in Ioc 0 ρ⁻¹, ((Real.exp (-x) * x ^ (α - 1) : ℝ) : ℂ) *
      cexp (((s * x + t * x ^ β : ℝ) : ℂ) * I)‖ ≤ ρ ^ (-α) / α := by
  have hρ0 : 0 < ρ := by linarith
  have hi0 : 0 ≤ ρ⁻¹ := (inv_pos.mpr hρ0).le
  calc _ ≤ ∫ x in Ioc 0 ρ⁻¹, x ^ (α - 1) := by
        refine norm_integral_le_of_norm_le
          (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := ρ⁻¹)
            (by linarith : -1 < α - 1)).1 ?_
        refine (ae_restrict_iff' measurableSet_Ioc).mpr (ae_of_all _ fun x hx => ?_)
        have hx0 : 0 < x := hx.1
        rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
          Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg hx0.le _))]
        calc Real.exp (-x) * x ^ (α - 1) ≤ 1 * x ^ (α - 1) :=
              mul_le_mul_of_nonneg_right (Real.exp_le_one_iff.mpr (by linarith))
                (Real.rpow_nonneg hx0.le _)
          _ = x ^ (α - 1) := one_mul _
    _ = ρ ^ (-α) / α := by
        rw [← intervalIntegral.integral_of_le hi0, integral_rpow (Or.inl (by linarith)),
          show α - 1 + 1 = α by ring, Real.zero_rpow hα0.ne', sub_zero, Real.inv_rpow hρ0.le,
          Real.rpow_neg hρ0.le]

lemma tail_inf {α β : ℝ} (hα1 : α < 1) (s t : ℝ) {ρ : ℝ} (hρ : 1 ≤ ρ) :
    ‖∫ x in Ioi ρ, ((Real.exp (-x) * x ^ (α - 1) : ℝ) : ℂ) *
      cexp (((s * x + t * x ^ β : ℝ) : ℂ) * I)‖ ≤ ρ⁻¹ := by
  have hρ0 : 0 < ρ := by linarith
  have hI : IntegrableOn (fun x : ℝ => Real.exp (-x)) (Ioi ρ) := by
    simpa using exp_neg_integrableOn_Ioi ρ one_pos
  calc _ ≤ ∫ x in Ioi ρ, Real.exp (-x) := by
        refine norm_integral_le_of_norm_le hI ?_
        refine (ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all _ fun x hx => ?_)
        have hx' : ρ < x := hx
        have hx1 : 1 ≤ x := by linarith
        rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
          Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg (by linarith) _))]
        calc Real.exp (-x) * x ^ (α - 1) ≤ Real.exp (-x) * 1 :=
              mul_le_mul_of_nonneg_left (Real.rpow_le_one_of_one_le_of_nonpos hx1 (by linarith))
                (Real.exp_pos _).le
          _ = Real.exp (-x) := mul_one _
    _ = Real.exp (-ρ) := integral_exp_neg_Ioi ρ
    _ ≤ ρ⁻¹ := by
        rw [Real.exp_neg]
        exact inv_anti₀ hρ0 (by linarith [Real.add_one_le_exp ρ])

lemma mid_bound {α β : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hβ0 : 0 < β) (hβ2 : β < 2) (hβ1 : β ≠ 1)
    {s t ρ : ℝ} (hρ : 2 ≤ ρ) (hst : ρ ^ 16 ≤ max |s| |t|) :
    ‖∫ x in ρ⁻¹..ρ, ((Real.exp (-x) * x ^ (α - 1) : ℝ) : ℂ) *
      cexp (((s * x + t * x ^ β : ℝ) : ℂ) * I)‖ ≤ (10 / Real.sqrt |β * (β - 1)| + 8) * ρ⁻¹ := by
  have hρ1 : 1 ≤ ρ := by linarith
  have hρ0 : 0 < ρ := by linarith
  have hρne : ρ ≠ 0 := hρ0.ne'
  have hil : ρ⁻¹ ≤ ρ := (inv_le_one_of_one_le₀ hρ1).trans hρ1
  have hi0 : 0 < ρ⁻¹ := inv_pos.mpr hρ0
  have hk : 0 < |β * (β - 1)| := abs_pos.mpr (mul_ne_zero hβ0.ne' (sub_ne_zero.mpr hβ1))
  have hsk : 0 < Real.sqrt |β * (β - 1)| := Real.sqrt_pos.mpr hk
  have hskne : Real.sqrt |β * (β - 1)| ≠ 0 := hsk.ne'
  have hpos : ∀ x ∈ Icc ρ⁻¹ ρ, 0 < x := fun x hx => lt_of_lt_of_le hi0 hx.1
  have hf : ∀ x ∈ Icc ρ⁻¹ ρ, HasDerivAt (fun x => s * x + t * x ^ β)
      (s + t * (β * x ^ (β - 1))) x := by
    intro x hx
    exact (((hasDerivAt_id' x).const_mul s).add
      ((Real.hasDerivAt_rpow_const (Or.inl (hpos x hx).ne')).const_mul t)).congr_deriv (by ring)
  have hf1 : ∀ x ∈ Icc ρ⁻¹ ρ, HasDerivAt (fun x => s + t * (β * x ^ (β - 1)))
      (t * (β * ((β - 1) * x ^ (β - 1 - 1)))) x := by
    intro x hx
    exact ((hasDerivAt_const x s).add (((Real.hasDerivAt_rpow_const
      (Or.inl (hpos x hx).ne')).const_mul β).const_mul t)).congr_deriv (by ring)
  have hf2 : ∀ x ∈ Icc ρ⁻¹ ρ, HasDerivAt (fun x => t * (β * ((β - 1) * x ^ (β - 1 - 1))))
      (t * (β * ((β - 1) * ((β - 1 - 1) * x ^ (β - 1 - 1 - 1))))) x := by
    intro x hx
    exact (((Real.hasDerivAt_rpow_const (Or.inl (hpos x hx).ne')).const_mul (β - 1)).const_mul
      β).const_mul t
  obtain ⟨B, hB, hBρ⟩ : ∃ B : ℝ, (∀ c ∈ Icc ρ⁻¹ ρ,
      ‖∫ x in ρ⁻¹..c, cexp (((s * x + t * x ^ β : ℝ) : ℂ) * I)‖ ≤ B) ∧
      B * ρ ≤ (10 / Real.sqrt |β * (β - 1)| + 8) * ρ⁻¹ := by
    by_cases ht : ρ ^ 8 ≤ |t|
    · refine ⟨10 / (Real.sqrt |β * (β - 1)| * ρ ^ 3), fun c hc => ?_, ?_⟩
      · have hsub : Icc ρ⁻¹ c ⊆ Icc ρ⁻¹ ρ := Icc_subset_Icc_right hc.2
        have hlow : ∀ x ∈ Icc ρ⁻¹ c,
            |β * (β - 1)| * ρ ^ 6 ≤ |t * (β * ((β - 1) * x ^ (β - 1 - 1)))| := by
          intro x hx
          have hx0 := hpos x (hsub hx)
          have e : t * (β * ((β - 1) * x ^ (β - 1 - 1))) =
              t * (β * (β - 1)) * x ^ (β - 1 - 1) := by ring
          rw [e, abs_mul (t * (β * (β - 1))), abs_mul t, abs_of_pos (Real.rpow_pos_of_pos hx0 _)]
          have hxg : (ρ ^ 2)⁻¹ ≤ x ^ (β - 1 - 1) :=
            rpow_ge_of_le hρ1 hx0 (hsub hx).2 (by linarith) (by linarith)
          calc |β * (β - 1)| * ρ ^ 6 = ρ ^ 8 * |β * (β - 1)| * (ρ ^ 2)⁻¹ := by
                field_simp
            _ ≤ |t| * |β * (β - 1)| * x ^ (β - 1 - 1) :=
              mul_le_mul (mul_le_mul_of_nonneg_right ht hk.le) hxg (by positivity) (by positivity)
        have hv := OMA.VdC.vdc2 (f := fun x => s * x + t * x ^ β) (lam := |β * (β - 1)| * ρ ^ 6)
          hc.1 (by positivity) (fun x hx => hf x (hsub hx)) (fun x hx => hf1 x (hsub hx))
          (fun x hx => hf2 x (hsub hx)) hlow
        have e2 : (|β * (β - 1)| * ρ ^ 6) ^ (1 / 2 : ℝ) = Real.sqrt |β * (β - 1)| * ρ ^ 3 := by
          rw [← Real.sqrt_eq_rpow, Real.sqrt_mul hk.le, show ρ ^ 6 = (ρ ^ 3) ^ 2 by ring,
            Real.sqrt_sq (by positivity)]
        rw [e2] at hv
        exact hv
      · have e : 10 / (Real.sqrt |β * (β - 1)| * ρ ^ 3) * ρ =
            10 / Real.sqrt |β * (β - 1)| * (ρ ^ 2)⁻¹ := by
          field_simp
        have h2 : (ρ ^ 2)⁻¹ ≤ ρ⁻¹ := inv_anti₀ hρ0 (by nlinarith)
        rw [e]
        calc 10 / Real.sqrt |β * (β - 1)| * (ρ ^ 2)⁻¹
            ≤ 10 / Real.sqrt |β * (β - 1)| * ρ⁻¹ :=
              mul_le_mul_of_nonneg_left h2 (by positivity)
          _ ≤ (10 / Real.sqrt |β * (β - 1)| + 8) * ρ⁻¹ :=
              mul_le_mul_of_nonneg_right (by linarith) hi0.le
    · push Not at ht
      have hs : ρ ^ 16 ≤ |s| := by
        have h8 : ρ ^ 8 ≤ ρ ^ 16 := pow_le_pow_right₀ hρ1 (by norm_num)
        rcases le_max_iff.mp hst with h | h
        · exact h
        · linarith
      refine ⟨8 / ρ ^ 16, fun c hc => ?_, ?_⟩
      · have hsub : Icc ρ⁻¹ c ⊆ Icc ρ⁻¹ ρ := Icc_subset_Icc_right hc.2
        have hcont : ContinuousOn (fun x => t * (β * ((β - 1) * x ^ (β - 1 - 1)))) (Icc ρ⁻¹ c) :=
          fun x hx => (hf2 x (hsub hx)).continuousAt.continuousWithinAt
        have hsign : (∀ x ∈ Icc ρ⁻¹ c, 0 ≤ t * (β * ((β - 1) * x ^ (β - 1 - 1)))) ∨
            (∀ x ∈ Icc ρ⁻¹ c, t * (β * ((β - 1) * x ^ (β - 1 - 1))) ≤ 0) := by
          rcases le_total 0 (t * (β * (β - 1))) with h0 | h0
          · left
            intro x hx
            have := Real.rpow_nonneg (hpos x (hsub hx)).le (β - 1 - 1)
            have e : t * (β * ((β - 1) * x ^ (β - 1 - 1))) =
                t * (β * (β - 1)) * x ^ (β - 1 - 1) := by ring
            rw [e]; exact mul_nonneg h0 this
          · right
            intro x hx
            have := Real.rpow_nonneg (hpos x (hsub hx)).le (β - 1 - 1)
            have e : t * (β * ((β - 1) * x ^ (β - 1 - 1))) =
                t * (β * (β - 1)) * x ^ (β - 1 - 1) := by ring
            rw [e]; nlinarith
        have hlow : ∀ x ∈ Icc ρ⁻¹ c, ρ ^ 16 / 2 ≤ |s + t * (β * x ^ (β - 1))| := by
          intro x hx
          have hx0 := hpos x (hsub hx)
          have hxb : x ^ (β - 1) ≤ ρ :=
            rpow_le_of_mem hρ1 hx.1 (hsub hx).2 (by linarith) (by linarith)
          have hxb0 : 0 ≤ x ^ (β - 1) := Real.rpow_nonneg hx0.le _
          have h1 : |t * (β * x ^ (β - 1))| ≤ 2 * ρ ^ 9 := by
            rw [abs_mul, abs_mul, abs_of_nonneg hxb0, abs_of_pos hβ0]
            calc |t| * (β * x ^ (β - 1)) ≤ ρ ^ 8 * (2 * ρ) :=
                  mul_le_mul ht.le (mul_le_mul hβ2.le hxb hxb0 (by norm_num)) (by positivity)
                    (by positivity)
              _ = 2 * ρ ^ 9 := by ring
          have h2 : |s| ≤ |s + t * (β * x ^ (β - 1))| + |t * (β * x ^ (β - 1))| := by
            have := abs_add_le (s + t * (β * x ^ (β - 1))) (-(t * (β * x ^ (β - 1))))
            rw [abs_neg] at this
            simpa using this
          have h7 : (2 : ℝ) ^ 7 ≤ ρ ^ 7 := pow_le_pow_left₀ (by norm_num) hρ 7
          have h3 : 4 * ρ ^ 9 ≤ ρ ^ 16 := by
            have e : ρ ^ 16 = ρ ^ 9 * ρ ^ 7 := by ring
            rw [e]
            have : 0 ≤ ρ ^ 9 := by positivity
            nlinarith
          linarith
        have hv := OMA.VdC.vdc1 (f := fun x => s * x + t * x ^ β) (lam := ρ ^ 16 / 2) hc.1
          (by positivity) (fun x hx => hf x (hsub hx)) (fun x hx => hf1 x (hsub hx)) hcont hsign
          hlow
        calc _ ≤ 4 / (ρ ^ 16 / 2) := hv
          _ = 8 / ρ ^ 16 := by field_simp; ring
      · have e : 8 / ρ ^ 16 * ρ = 8 * (ρ ^ 15)⁻¹ := by field_simp
        have h15 : (ρ ^ 15)⁻¹ ≤ ρ⁻¹ := inv_anti₀ hρ0 (le_self_pow₀ hρ1 (by norm_num))
        rw [e]
        calc 8 * (ρ ^ 15)⁻¹ ≤ 8 * ρ⁻¹ := mul_le_mul_of_nonneg_left h15 (by norm_num)
          _ ≤ (10 / Real.sqrt |β * (β - 1)| + 8) * ρ⁻¹ :=
              mul_le_mul_of_nonneg_right (by linarith [div_pos (by norm_num : (0:ℝ) < 10) hsk])
                hi0.le
  have hB0 : 0 ≤ B := le_trans (norm_nonneg _) (hB ρ⁻¹ ⟨le_rfl, hil⟩)
  have hg : Continuous (fun x : ℝ => cexp (((s * x + t * x ^ β : ℝ) : ℂ) * I)) := by
    have hc : Continuous (fun x : ℝ => x ^ β) := Real.continuous_rpow_const hβ0.le
    exact Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp
      ((continuous_const.mul continuous_id).add (continuous_const.mul hc))).mul continuous_const)
  have hw : ∀ x ∈ Icc ρ⁻¹ ρ, HasDerivAt (fun x => Real.exp (-x) * x ^ (α - 1))
      (-(Real.exp (-x) * x ^ (α - 1)) + (α - 1) * (Real.exp (-x) * x ^ (α - 1 - 1))) x := by
    intro x hx
    exact (((hasDerivAt_neg (x := x)).exp).mul
      (Real.hasDerivAt_rpow_const (Or.inl (hpos x hx).ne'))).congr_deriv (by ring)
  have hc1 : ContinuousOn (fun x : ℝ => x ^ (α - 1)) (Icc ρ⁻¹ ρ) :=
    continuousOn_id.rpow_const fun x hx => Or.inl (hpos x hx).ne'
  have hc2 : ContinuousOn (fun x : ℝ => x ^ (α - 1 - 1)) (Icc ρ⁻¹ ρ) :=
    continuousOn_id.rpow_const fun x hx => Or.inl (hpos x hx).ne'
  have hce : ContinuousOn (fun x : ℝ => Real.exp (-x)) (Icc ρ⁻¹ ρ) :=
    (Real.continuous_exp.comp continuous_neg).continuousOn
  have hw'c : ContinuousOn (fun x => -(Real.exp (-x) * x ^ (α - 1)) +
      (α - 1) * (Real.exp (-x) * x ^ (α - 1 - 1))) (Icc ρ⁻¹ ρ) :=
    (hce.mul hc1).neg.add (continuousOn_const.mul (hce.mul hc2))
  have hw'0 : ∀ x ∈ Icc ρ⁻¹ ρ, -(Real.exp (-x) * x ^ (α - 1)) +
      (α - 1) * (Real.exp (-x) * x ^ (α - 1 - 1)) ≤ 0 := by
    intro x hx
    have h1 := mul_pos (Real.exp_pos (-x)) (Real.rpow_pos_of_pos (hpos x hx) (α - 1))
    have h2 := mul_pos (Real.exp_pos (-x)) (Real.rpow_pos_of_pos (hpos x hx) (α - 1 - 1))
    nlinarith
  have hwb : 0 ≤ Real.exp (-ρ) * ρ ^ (α - 1) :=
    mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg hρ0.le _)
  have key := weighted_bound (g := fun x : ℝ => cexp (((s * x + t * x ^ β : ℝ) : ℂ) * I))
    (w := fun x => Real.exp (-x) * x ^ (α - 1)) hil hg hw hw'c hw'0 hwb hB
  have hwη : Real.exp (-ρ⁻¹) * ρ⁻¹ ^ (α - 1) ≤ ρ := by
    calc Real.exp (-ρ⁻¹) * ρ⁻¹ ^ (α - 1) ≤ 1 * ρ⁻¹ ^ (α - 1) :=
          mul_le_mul_of_nonneg_right (Real.exp_le_one_iff.mpr (by linarith))
            (Real.rpow_nonneg hi0.le _)
      _ = ρ⁻¹ ^ (α - 1) := one_mul _
      _ ≤ ρ := rpow_le_of_mem hρ1 le_rfl hil (by linarith) (by linarith)
  calc _ ≤ B * (Real.exp (-ρ⁻¹) * ρ⁻¹ ^ (α - 1)) := key
    _ ≤ B * ρ := mul_le_mul_of_nonneg_left hwη hB0
    _ ≤ _ := hBρ

lemma psi_core {α β : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hβ0 : 0 < β) (hβ2 : β < 2) (hβ1 : β ≠ 1)
    {s t ρ : ℝ} (hρ : 2 ≤ ρ) (hst : ρ ^ 16 ≤ max |s| |t|) :
    ‖psi α β s t‖ ≤
      (Real.Gamma α)⁻¹ * ((1 / α + 10 / Real.sqrt |β * (β - 1)| + 9) * ρ ^ (-α)) := by
  have hρ1 : 1 ≤ ρ := by linarith
  have hρ0 : 0 < ρ := by linarith
  have hi0 : 0 < ρ⁻¹ := inv_pos.mpr hρ0
  have hil : ρ⁻¹ ≤ ρ := (inv_le_one_of_one_le₀ hρ1).trans hρ1
  have hΓ : 0 < Real.Gamma α := Real.Gamma_pos_of_pos hα0
  have hInt := integrableOn_amp (β := β) hα0 s t
  rw [psi_eq_Ioi hα0]
  have hsplit : ∫ x in Ioi 0, ((Real.exp (-x) * x ^ (α - 1) : ℝ) : ℂ) *
        cexp (((s * x + t * x ^ β : ℝ) : ℂ) * I) =
      (∫ x in Ioc 0 ρ⁻¹, ((Real.exp (-x) * x ^ (α - 1) : ℝ) : ℂ) *
        cexp (((s * x + t * x ^ β : ℝ) : ℂ) * I)) +
      (∫ x in ρ⁻¹..ρ, ((Real.exp (-x) * x ^ (α - 1) : ℝ) : ℂ) *
        cexp (((s * x + t * x ^ β : ℝ) : ℂ) * I)) +
      ∫ x in Ioi ρ, ((Real.exp (-x) * x ^ (α - 1) : ℝ) : ℂ) *
        cexp (((s * x + t * x ^ β : ℝ) : ℂ) * I) := by
    rw [intervalIntegral.integral_of_le hil, ← Ioc_union_Ioi_eq_Ioi hρ0.le,
      setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
        (hInt.mono_set Ioc_subset_Ioi_self) (hInt.mono_set (Ioi_subset_Ioi hρ0.le)),
      ← Ioc_union_Ioc_eq_Ioc hi0.le hil,
      setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
        (hInt.mono_set Ioc_subset_Ioi_self)
        (hInt.mono_set (Ioc_subset_Ioi_self.trans (Ioi_subset_Ioi hi0.le)))]
  rw [hsplit, norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_pos.mpr hΓ).le]
  refine mul_le_mul_of_nonneg_left ?_ (inv_pos.mpr hΓ).le
  have T1 := tail_zero (β := β) hα0 s t hρ1
  have T2 := mid_bound hα0 hα1 hβ0 hβ2 hβ1 hρ hst
  have T3 := tail_inf (β := β) hα1 s t hρ1
  have hinv : ρ⁻¹ ≤ ρ ^ (-α) := by
    rw [← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le hρ1 (by linarith)
  have hk0 : 0 ≤ 10 / Real.sqrt |β * (β - 1)| := by positivity
  calc _ ≤ _ := norm_add₃_le
    _ ≤ ρ ^ (-α) / α + (10 / Real.sqrt |β * (β - 1)| + 8) * ρ⁻¹ + ρ⁻¹ :=
        add_le_add (add_le_add T1 T2) T3
    _ ≤ ρ ^ (-α) / α + (10 / Real.sqrt |β * (β - 1)| + 8) * ρ ^ (-α) + ρ ^ (-α) := by
        gcongr
    _ = (1 / α + 10 / Real.sqrt |β * (β - 1)| + 9) * ρ ^ (-α) := by ring

theorem psi_decay {α β : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hβ0 : 0 < β) (hβ2 : β < 2) (hβ1 : β ≠ 1) :
    ∃ C κ : ℝ, 0 < κ ∧ ∀ s t : ℝ, ‖psi α β s t‖ ≤ C * (1 + max |s| |t|) ^ (-κ) := by
  obtain ⟨K, hK⟩ : ∃ K : ℝ,
      K = (Real.Gamma α)⁻¹ * (1 / α + 10 / Real.sqrt |β * (β - 1)| + 9) := ⟨_, rfl⟩
  have hK0 : 0 ≤ K := by
    rw [hK]; exact mul_nonneg (inv_nonneg.mpr (Real.Gamma_pos_of_pos hα0).le) (by positivity)
  have hκ : 0 < α / 16 := by positivity
  refine ⟨K * 2 ^ (α / 16) + (1 + 2 ^ 16) ^ (α / 16), α / 16, hκ, fun s t => ?_⟩
  obtain ⟨r, hr⟩ : ∃ r : ℝ, r = max |s| |t| := ⟨_, rfl⟩
  rw [← hr]
  have hr0 : 0 ≤ r := by rw [hr]; exact le_max_of_le_left (abs_nonneg s)
  have hA : 0 ≤ K * 2 ^ (α / 16) * (1 + r) ^ (-(α / 16)) :=
    mul_nonneg (mul_nonneg hK0 (by positivity)) (Real.rpow_nonneg (by linarith) _)
  have hB : 0 ≤ (1 + 2 ^ 16) ^ (α / 16) * (1 + r) ^ (-(α / 16)) :=
    mul_nonneg (by positivity) (Real.rpow_nonneg (by linarith) _)
  rw [add_mul]
  by_cases hbig : (2 : ℝ) ^ 16 ≤ r
  · have hr1 : 0 < r := lt_of_lt_of_le (by positivity) hbig
    have hρ16 : (r ^ ((16 : ℝ)⁻¹)) ^ 16 = r := by
      have := Real.rpow_inv_natCast_pow hr0 (n := 16) (by norm_num)
      simpa using this
    have hρ2 : 2 ≤ r ^ ((16 : ℝ)⁻¹) := by
      have h2 : ((2 : ℝ) ^ 16) ^ ((16 : ℝ)⁻¹) = 2 := by
        have := Real.pow_rpow_inv_natCast (by norm_num : (0 : ℝ) ≤ 2) (n := 16) (by norm_num)
        simpa using this
      calc (2 : ℝ) = ((2 : ℝ) ^ 16) ^ ((16 : ℝ)⁻¹) := h2.symm
        _ ≤ r ^ ((16 : ℝ)⁻¹) := Real.rpow_le_rpow (by positivity) hbig (by positivity)
    have hcore := psi_core hα0 hα1 hβ0 hβ2 hβ1 hρ2 (by rw [hρ16, hr])
    have hρα : (r ^ ((16 : ℝ)⁻¹)) ^ (-α) = r ^ (-(α / 16)) := by
      rw [← Real.rpow_mul hr0]; congr 1; ring
    have hcmp : r ^ (-(α / 16)) ≤ 2 ^ (α / 16) * (1 + r) ^ (-(α / 16)) := by
      rw [Real.rpow_neg hr0, Real.rpow_neg (by linarith), ← div_eq_mul_inv,
        le_div_iff₀ (Real.rpow_pos_of_pos (by linarith) _),
        inv_mul_le_iff₀ (Real.rpow_pos_of_pos hr1 _), ← Real.mul_rpow hr0 (by norm_num)]
      have hr1' : (1 : ℝ) ≤ r := le_trans (by norm_num) hbig
      exact Real.rpow_le_rpow (by linarith) (by linarith) hκ.le
    calc ‖psi α β s t‖ ≤ K * (r ^ ((16 : ℝ)⁻¹)) ^ (-α) := by rw [hK, mul_assoc]; exact hcore
      _ = K * r ^ (-(α / 16)) := by rw [hρα]
      _ ≤ K * (2 ^ (α / 16) * (1 + r) ^ (-(α / 16))) := mul_le_mul_of_nonneg_left hcmp hK0
      _ ≤ K * 2 ^ (α / 16) * (1 + r) ^ (-(α / 16)) +
          (1 + 2 ^ 16) ^ (α / 16) * (1 + r) ^ (-(α / 16)) := by rw [← mul_assoc]; linarith
  · push Not at hbig
    have h1 : 1 ≤ (1 + 2 ^ 16) ^ (α / 16) * (1 + r) ^ (-(α / 16)) := by
      rw [Real.rpow_neg (by linarith), ← div_eq_mul_inv,
        le_div_iff₀ (Real.rpow_pos_of_pos (by linarith) _), one_mul]
      exact Real.rpow_le_rpow (by linarith) (by linarith) hκ.le
    calc ‖psi α β s t‖ ≤ 1 := norm_psi_le_one hα0 s t
      _ ≤ _ := by linarith

theorem psi_lt_one {α β : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hβ0 : 0 < β) (hβ2 : β < 2) (hβ1 : β ≠ 1)
    {s t : ℝ} (h : s ≠ 0 ∨ t ≠ 0) : ‖psi α β s t‖ < 1 := by
  by_contra hcon
  push Not at hcon
  have hΓ : 0 < Real.Gamma α := Real.Gamma_pos_of_pos hα0
  obtain ⟨G, hG⟩ : ∃ G : ℝ → ℂ, G = fun x => cexp (((s * x + t * x ^ β : ℝ) : ℂ) * I) :=
    ⟨_, rfl⟩
  obtain ⟨w, hw⟩ : ∃ w : ℝ → ℝ, w = fun x => Real.exp (-x) * x ^ (α - 1) := ⟨_, rfl⟩
  obtain ⟨z, hz⟩ : ∃ z : ℂ, z = ∫ x in Ioi 0, (w x : ℂ) * G x := ⟨_, rfl⟩
  have hpsi : psi α β s t = (((Real.Gamma α)⁻¹ : ℝ) : ℂ) * z := by
    rw [psi_eq_Ioi hα0, hz, hw, hG]
  have hzΓ : Real.Gamma α ≤ ‖z‖ := by
    rw [hpsi, norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_pos.mpr hΓ).le] at hcon
    rwa [inv_mul_eq_div, le_div_iff₀ hΓ, one_mul] at hcon
  have hz0 : z ≠ 0 := by
    intro h0; rw [h0, norm_zero] at hzΓ; linarith
  have hGc : Continuous G := by
    have hc : Continuous (fun x : ℝ => x ^ β) := Real.continuous_rpow_const hβ0.le
    rw [hG]
    exact Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp
      ((continuous_const.mul continuous_id).add (continuous_const.mul hc))).mul continuous_const)
  have hGn : ∀ x, ‖G x‖ = 1 := by intro x; rw [hG]; exact Complex.norm_exp_ofReal_mul_I _
  have hInt : IntegrableOn (fun x => (w x : ℂ) * G x) (Ioi 0) := by
    rw [hw, hG]; exact integrableOn_amp hα0 s t
  have hwInt : IntegrableOn w (Ioi 0) := by rw [hw]; exact Real.GammaIntegral_convergent hα0
  have hwΓ : ∫ x in Ioi 0, w x = Real.Gamma α := by rw [hw, Real.Gamma_eq_integral hα0]
  have hwpos : ∀ x ∈ Ioi (0 : ℝ), 0 < w x := by
    intro x hx; rw [hw]; exact mul_pos (Real.exp_pos _) (Real.rpow_pos_of_pos hx _)
  have hwc : ContinuousOn w (Ioi 0) := by
    rw [hw]
    exact (Real.continuous_exp.comp continuous_neg).continuousOn.mul
      (continuousOn_id.rpow_const fun x hx => Or.inl (ne_of_gt hx))
  obtain ⟨F, hF⟩ : ∃ F : ℝ → ℝ,
      F = fun x => ‖z‖ * w x - (starRingEnd ℂ z * ((w x : ℂ) * G x)).re := ⟨_, rfl⟩
  have hFeq : ∀ x, F x = w x * (‖z‖ - (starRingEnd ℂ z * G x).re) := by
    intro x
    rw [hF]
    dsimp only
    rw [show starRingEnd ℂ z * ((w x : ℂ) * G x) = (w x : ℂ) * (starRingEnd ℂ z * G x) by ring,
      Complex.re_ofReal_mul]
    ring
  have hre_le : ∀ x, (starRingEnd ℂ z * G x).re ≤ ‖z‖ := by
    intro x
    calc (starRingEnd ℂ z * G x).re ≤ ‖starRingEnd ℂ z * G x‖ := Complex.re_le_norm _
      _ = ‖z‖ := by rw [norm_mul, Complex.norm_conj, hGn, mul_one]
  have hFnn : ∀ x ∈ Ioi (0 : ℝ), 0 ≤ F x := by
    intro x hx
    rw [hFeq]
    exact mul_nonneg (hwpos x hx).le (by linarith [hre_le x])
  have h1 : Integrable (fun x => ‖z‖ * w x) (volume.restrict (Ioi 0)) := hwInt.const_mul _
  have h2 : Integrable (fun x => (starRingEnd ℂ z * ((w x : ℂ) * G x)).re)
      (volume.restrict (Ioi 0)) := (hInt.const_mul (starRingEnd ℂ z)).re
  have hFint : IntegrableOn F (Ioi 0) := by rw [hF]; exact h1.sub h2
  have hFval : ∫ x in Ioi 0, F x = ‖z‖ * Real.Gamma α - ‖z‖ ^ 2 := by
    rw [hF, integral_sub h1 h2, integral_const_mul, hwΓ]
    congr 1
    have hc := Complex.reCLM.integral_comp_comm (hInt.const_mul (starRingEnd ℂ z))
    simp only [Complex.reCLM_apply] at hc
    rw [hc, integral_const_mul, ← hz, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
  have hF0 : ∫ x in Ioi 0, F x = 0 := by
    apply le_antisymm
    · rw [hFval]; nlinarith [norm_nonneg z]
    · exact setIntegral_nonneg measurableSet_Ioi hFnn
  have hae : F =ᵐ[volume.restrict (Ioi 0)] 0 :=
    (setIntegral_eq_zero_iff_of_nonneg_ae
      ((ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all _ hFnn)) hFint).mp hF0
  have hFc : ContinuousOn F (Ioi 0) := by
    rw [hF]
    exact (continuousOn_const.mul hwc).sub (Complex.continuous_re.comp_continuousOn
      (continuousOn_const.mul ((Complex.continuous_ofReal.comp_continuousOn hwc).mul
        hGc.continuousOn)))
  have hEq : EqOn F 0 (Ioi 0) := Measure.eqOn_of_ae_eq hae hFc continuousOn_const
    (by rw [interior_Ioi]; exact subset_closure)
  have hval : ∀ x ∈ Ioi (0 : ℝ), starRingEnd ℂ z * G x = (‖z‖ : ℂ) := by
    intro x hx
    have hx1 := hEq hx
    rw [hFeq, Pi.zero_apply] at hx1
    have hre : (starRingEnd ℂ z * G x).re = ‖z‖ := by
      rcases mul_eq_zero.mp hx1 with h' | h'
      · exact absurd h' (hwpos x hx).ne'
      · linarith
    have hn : ‖starRingEnd ℂ z * G x‖ = ‖z‖ := by
      rw [norm_mul, Complex.norm_conj, hGn, mul_one]
    have him : (starRingEnd ℂ z * G x).im = 0 := by
      have := Complex.sq_norm_sub_sq_re (starRingEnd ℂ z * G x)
      rw [hn, hre, sub_self] at this
      exact (pow_eq_zero_iff (n := 2) (by norm_num)).mp this.symm
    apply Complex.ext
    · rw [hre, Complex.ofReal_re]
    · rw [him, Complex.ofReal_im]
  have hc0 : starRingEnd ℂ z ≠ 0 := (map_ne_zero (starRingEnd ℂ)).mpr hz0
  have hGconst : ∀ x ∈ Ioi (0 : ℝ), G x = G 1 := by
    intro x hx
    exact mul_left_cancel₀ hc0 ((hval x hx).trans (hval 1 (Set.mem_Ioi.mpr one_pos)).symm)
  have hderiv0 : ∀ x : ℝ, 0 < x → s + t * (β * x ^ (β - 1)) = 0 := by
    intro x hx
    have hφ : HasDerivAt (fun x => s * x + t * x ^ β) (s + t * (β * x ^ (β - 1))) x :=
      (((hasDerivAt_id' x).const_mul s).add
        ((Real.hasDerivAt_rpow_const (Or.inl hx.ne')).const_mul t)).congr_deriv (by ring)
    have hG1 : HasDerivAt G (cexp (((s * x + t * x ^ β : ℝ) : ℂ) * I) *
        (((s + t * (β * x ^ (β - 1)) : ℝ) : ℂ) * I)) x := by
      rw [hG]; exact (hφ.ofReal_comp.mul_const I).cexp
    have hG2 : HasDerivAt G 0 x := by
      apply (hasDerivAt_const x (G 1)).congr_of_eventuallyEq
      filter_upwards [Ioi_mem_nhds hx] with y hy using hGconst y hy
    have hu := hG1.unique hG2
    rcases mul_eq_zero.mp hu with h' | h'
    · exact absurd h' (Complex.exp_ne_zero _)
    · rcases mul_eq_zero.mp h' with h'' | h''
      · exact_mod_cast h''
      · exact absurd h'' Complex.I_ne_zero
  have e1 := hderiv0 1 one_pos
  have e2 := hderiv0 2 two_pos
  rw [Real.one_rpow, mul_one] at e1
  have h2ne : (2 : ℝ) ^ (β - 1) ≠ 1 := by
    rcases lt_or_gt_of_ne hβ1 with hb | hb
    · exact (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)).ne
    · exact (Real.one_lt_rpow (by norm_num) (by linarith)).ne'
  have htb : t * β * ((2 : ℝ) ^ (β - 1) - 1) = 0 := by linear_combination e2 - e1
  have ht0 : t = 0 := by
    rcases mul_eq_zero.mp htb with h' | h'
    · rcases mul_eq_zero.mp h' with h'' | h''
      · exact h''
      · exact absurd h'' hβ0.ne'
    · exact absurd (sub_eq_zero.mp h') h2ne
  have hs0 : s = 0 := by rw [ht0] at e1; linarith
  rcases h with h' | h'
  · exact h' hs0
  · exact h' ht0

theorem psi_sup {α β : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hβ0 : 0 < β) (hβ2 : β < 2) (hβ1 : β ≠ 1) :
    ∀ δ > 0, ∃ ρ < 1, ∀ s t : ℝ, δ ≤ max |s| |t| → ‖psi α β s t‖ ≤ ρ := by
  intro δ hδ
  obtain ⟨C, κ, hκ, hC⟩ := psi_decay hα0 hα1 hβ0 hβ2 hβ1
  have hlim : Tendsto (fun r : ℝ => C * (1 + r) ^ (-κ)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun r : ℝ => 1 + r) atTop atTop :=
      tendsto_atTop_add_const_left _ 1 tendsto_id
    have := ((tendsto_rpow_neg_atTop hκ).comp h1).const_mul C
    simpa using this
  obtain ⟨r1, hr1⟩ :=
    eventually_atTop.mp (hlim.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)))
  have hm : Continuous (fun p : ℝ × ℝ => max |p.1| |p.2|) :=
    (continuous_abs.comp continuous_fst).max (continuous_abs.comp continuous_snd)
  obtain ⟨K, hKdef⟩ : ∃ K : Set (ℝ × ℝ),
      K = {p | δ ≤ max |p.1| |p.2| ∧ max |p.1| |p.2| ≤ r1} := ⟨_, rfl⟩
  have hmem : ∀ p : ℝ × ℝ, p ∈ K ↔ δ ≤ max |p.1| |p.2| ∧ max |p.1| |p.2| ≤ r1 := by
    intro p; rw [hKdef]; exact Iff.rfl
  have hKc : IsCompact K := by
    apply Metric.isCompact_of_isClosed_isBounded
    · rw [hKdef]
      exact (isClosed_le continuous_const hm).inter (isClosed_le hm continuous_const)
    · refine (Metric.isBounded_closedBall (x := (0 : ℝ × ℝ)) (r := r1)).subset ?_
      intro p hp
      rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def, Real.norm_eq_abs,
        Real.norm_eq_abs]
      exact ((hmem p).mp hp).2
  have hcont : Continuous (fun p : ℝ × ℝ => ‖psi α β p.1 p.2‖) := (continuous_psi hα0 hβ0).norm
  rcases K.eq_empty_or_nonempty with hKe | hKne
  · refine ⟨1 / 2, by norm_num, fun s t hst => ?_⟩
    have hr : r1 < max |s| |t| := by
      by_contra hle
      push Not at hle
      have hin : (s, t) ∈ K := (hmem (s, t)).mpr ⟨hst, hle⟩
      rw [hKe] at hin
      exact hin
    exact (hC s t).trans (hr1 _ hr.le).le
  · obtain ⟨p0, hp0K, hmax⟩ := hKc.exists_isMaxOn hKne hcont.continuousOn
    have hp0K' := (hmem p0).mp hp0K
    have hp0 : p0.1 ≠ 0 ∨ p0.2 ≠ 0 := by
      by_contra hc
      push Not at hc
      have h0 := hp0K'.1
      rw [hc.1, hc.2] at h0
      simp at h0
      linarith
    have hM := psi_lt_one hα0 hα1 hβ0 hβ2 hβ1 hp0
    refine ⟨max ‖psi α β p0.1 p0.2‖ (1 / 2), max_lt hM (by norm_num), fun s t hst => ?_⟩
    by_cases hle : max |s| |t| ≤ r1
    · have := isMaxOn_iff.mp hmax (s, t) ((hmem (s, t)).mpr ⟨hst, hle⟩)
      exact this.trans (le_max_left _ _)
    · push Not at hle
      exact ((hC s t).trans (hr1 _ hle.le).le).trans (le_max_right _ _)

end
end OMA.P_mo_294247


/-! ## Conjunct 2: characteristic functions and the local limit for the inversion density -/
namespace OMA.P_mo_294247

open MeasureTheory Complex Filter Module Set ProbabilityTheory OMA.S_mo_294247 OMA.MeasureInversion
open scoped FourierTransform RealInnerProductSpace Topology ENNReal

noncomputable section

lemma lt_inner_e (ξ : E2) (z : ℝ × ℝ) : ⟪ξ, e z⟫ = ξ 0 * z.1 + ξ 1 * z.2 := by
  rw [real_inner_comm, GM_inner]
  ring

lemma lt_abs_le_norm (w : E2) : max |w 0| |w 1| ≤ ‖w‖ := by
  have h := GM_normsq' w
  have hn : 0 ≤ ‖w‖ := norm_nonneg w
  exact max_le (abs_le.mpr (abs_le_of_sq_le_sq' (by nlinarith [sq_nonneg (w 1)]) hn))
    (abs_le.mpr (abs_le_of_sq_le_sq' (by nlinarith [sq_nonneg (w 0)]) hn))

lemma lt_norm_le_max (w : E2) : ‖w‖ ≤ 2 * max |w 0| |w 1| := by
  have h := GM_normsq' w
  have hn : 0 ≤ ‖w‖ := norm_nonneg w
  have h0 : |w 0| ≤ max |w 0| |w 1| := le_max_left _ _
  have h1 : |w 1| ≤ max |w 0| |w 1| := le_max_right _ _
  have hm : 0 ≤ max |w 0| |w 1| := le_trans (abs_nonneg _) h0
  have hs : ‖w‖ ^ 2 ≤ (2 * max |w 0| |w 1|) ^ 2 := by
    rw [h]
    have a0 : w 0 ^ 2 ≤ (max |w 0| |w 1|) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h0 2
    have a1 : w 1 ^ 2 ≤ (max |w 0| |w 1|) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h1 2
    nlinarith
  exact (abs_le_of_sq_le_sq' hs (by linarith)).2

lemma lt_meas_c (α β : ℝ) : Measurable (fun x : ℝ => e (x - α, x ^ β - gammaMoment α β)) :=
  e.measurable.comp ((measurable_id.sub_const _).prodMk ((measurable_id.pow_const _).sub_const _))

lemma charFun_νc (α β : ℝ) (ξ : E2) :
    charFun (νc α β) ξ = cexp (-((ξ 0 * α + ξ 1 * gammaMoment α β : ℝ) : ℂ) * I) *
      psi α β (ξ 0) (ξ 1) := by
  rw [charFun_apply, νc, integral_map (lt_meas_c α β).aemeasurable (by fun_prop), psi,
    ← integral_const_mul]
  congr 1
  funext x
  rw [← Complex.exp_add, real_inner_comm, lt_inner_e]
  congr 1
  push_cast
  ring

lemma norm_charFun_νc (α β : ℝ) (ξ : E2) : ‖charFun (νc α β) ξ‖ = ‖psi α β (ξ 0) (ξ 1)‖ := by
  rw [charFun_νc, norm_mul, ← Complex.ofReal_neg, Complex.norm_exp_ofReal_mul_I, one_mul]

lemma charFun_νS {α : ℝ} (hα : 0 < α) (β : ℝ) (d : ℕ) (ξ : E2) :
    charFun (νS α β d) ξ = psi α β (ξ 0) (ξ 1) ^ d := by
  have := isProbabilityMeasure_gammaMeasure (a := α) (r := 1) hα one_pos
  have hmeas : AEMeasurable (fun y : Fin d → ℝ => e (∑ i, y i, ∑ i, y i ^ β))
      (Measure.pi fun _ : Fin d => gammaMeasure α 1) :=
    (e.measurable.comp (tilt_measurable_T β d)).aemeasurable
  rw [charFun_apply, νS, integral_map hmeas (by fun_prop)]
  have hpt : ∀ y : Fin d → ℝ, cexp (⟪e (∑ i, y i, ∑ i, y i ^ β), ξ⟫ * I) =
      ∏ i, cexp (((ξ 0 * y i + ξ 1 * y i ^ β : ℝ) : ℂ) * I) := by
    intro y
    rw [← Complex.exp_sum, real_inner_comm, lt_inner_e]
    congr 1
    push_cast
    rw [← Finset.sum_mul]
    congr 1
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  simp_rw [hpt]
  rw [integral_fintype_prod_eq_prod (𝕜 := ℂ)
    (fun _ y => cexp (((ξ 0 * y + ξ 1 * y ^ β : ℝ) : ℂ) * I))]
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rfl

/-- Polynomial decay transfers to `E2` and gives integrability of high powers. -/
lemma lt_integrable_pow {α β C κ : ℝ} (hκ : 0 < κ)
    (hC : ∀ s t : ℝ, ‖psi α β s t‖ ≤ C * (1 + max |s| |t|) ^ (-κ)) {n : ℕ} (hn : 2 < κ * n)
    (hcont : Continuous (fun ξ : E2 => ‖psi α β (ξ 0) (ξ 1)‖ ^ n)) :
    Integrable (fun ξ : E2 => ‖psi α β (ξ 0) (ξ 1)‖ ^ n) := by
  have hC0 : 0 ≤ C := by
    have := hC 0 0
    simp only [abs_zero, max_self, add_zero, Real.one_rpow, mul_one] at this
    exact le_trans (norm_nonneg _) this
  have hint := integrable_one_add_norm (E := E2) (μ := volume) (r := κ * n)
    (by rw [finrank_euclideanSpace_fin]; exact_mod_cast hn)
  refine (hint.const_mul ((C * 2 ^ κ) ^ n)).mono' hcont.aestronglyMeasurable
    (Eventually.of_forall fun ξ => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  have hm0 : 0 ≤ max |ξ 0| |ξ 1| := le_trans (abs_nonneg _) (le_max_left _ _)
  have h1 : ‖psi α β (ξ 0) (ξ 1)‖ ≤ C * 2 ^ κ * (1 + ‖ξ‖) ^ (-κ) := by
    refine (hC _ _).trans ?_
    have hle : (1 + ‖ξ‖) / 2 ≤ 1 + max |ξ 0| |ξ 1| := by
      have := lt_norm_le_max ξ; linarith
    have hpos : 0 < (1 + ‖ξ‖) / 2 := by positivity
    have := Real.rpow_le_rpow_of_nonpos hpos hle (by linarith : -κ ≤ 0)
    rw [Real.div_rpow (by positivity) (by norm_num), Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2),
      div_inv_eq_mul] at this
    calc C * (1 + max |ξ 0| |ξ 1|) ^ (-κ) ≤ C * ((1 + ‖ξ‖) ^ (-κ) * 2 ^ κ) :=
          mul_le_mul_of_nonneg_left this hC0
      _ = C * 2 ^ κ * (1 + ‖ξ‖) ^ (-κ) := by ring
  calc ‖psi α β (ξ 0) (ξ 1)‖ ^ n ≤ (C * 2 ^ κ * (1 + ‖ξ‖) ^ (-κ)) ^ n :=
        pow_le_pow_left₀ (norm_nonneg _) h1 n
    _ = (C * 2 ^ κ) ^ n * (1 + ‖ξ‖) ^ (-(κ * n)) := by
        rw [mul_pow, ← Real.rpow_natCast ((1 + ‖ξ‖) ^ (-κ)), ← Real.rpow_mul (by positivity)]
        congr 2
        ring

/-- The inversion density in frequency variables. -/
lemma J_formula (ν : Measure E2) (x : E2) :
    J ν x = (((2 * Real.pi) ^ 2)⁻¹ : ℝ) *
      ∫ w : E2, cexp (-((⟪w, x⟫ : ℝ) : ℂ) * I) * charFun ν w := by
  let F : E2 → ℂ := fun w => cexp (-((⟪w, x⟫ : ℝ) : ℂ) * I) * charFun ν w
  have h1 : J ν x = ∫ u : E2, F ((2 * Real.pi) • u) := by
    rw [J, Real.fourier_eq]
    congr 1
    funext u
    simp only [F, g, Circle.smul_def, Real.fourierChar_apply, smul_eq_mul, real_inner_smul_left]
    congr 2
    push_cast
    ring
  have h2 : ∫ u : E2, F ((2 * Real.pi) • u) =
      |(((2 * Real.pi) ^ finrank ℝ E2)⁻¹ : ℝ)| • ∫ w : E2, F w :=
    Measure.integral_comp_smul volume F (2 * Real.pi)
  rw [h1, h2, finrank_euclideanSpace_fin, abs_of_pos (by positivity), Complex.real_smul]

lemma lt_e_add (a b a' b' c : ℝ) : e (a, b) + c • e (a', b') = e (a + c * a', b + c * b') := by
  ext i
  fin_cases i <;> simp [e_apply]

lemma lt_isFinite_νS {α : ℝ} (hα : 0 < α) (β : ℝ) (d : ℕ) : IsFiniteMeasure (νS α β d) := by
  have := isProbabilityMeasure_gammaMeasure (a := α) (r := 1) hα one_pos
  unfold νS; infer_instance

/-- Recentred and rescaled inversion density. -/
lemma dJ_eq {α : ℝ} (hα : 0 < α) (β : ℝ) {d : ℕ} (hd : 0 < d) (z : E2) :
    (d : ℂ) * J (νS α β d) (e (d * α, d * gammaMoment α β) + Real.sqrt d • z) =
      (((2 * Real.pi) ^ 2)⁻¹ : ℝ) *
        ∫ η : E2, cexp (-((⟪η, z⟫ : ℝ) : ℂ) * I) * charFun (νc α β) ((Real.sqrt d)⁻¹ • η) ^ d := by
  set x := e (d * α, d * gammaMoment α β) + Real.sqrt d • z
  let F : E2 → ℂ := fun w => cexp (-((⟪w, x⟫ : ℝ) : ℂ) * I) * charFun (νS α β d) w
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hs : 0 < Real.sqrt d := Real.sqrt_pos.mpr hd'
  have hsub : ∫ η : E2, F ((Real.sqrt d)⁻¹ • η) =
      |((((Real.sqrt d)⁻¹) ^ finrank ℝ E2)⁻¹ : ℝ)| • ∫ w : E2, F w :=
    Measure.integral_comp_smul volume F (Real.sqrt d)⁻¹
  rw [finrank_euclideanSpace_fin, inv_pow, inv_inv, Real.sq_sqrt hd'.le,
    abs_of_pos hd', Complex.real_smul] at hsub
  rw [J_formula, ← mul_assoc, mul_comm (d : ℂ), mul_assoc]
  congr 1
  have hint : ∫ w : E2, F w = (d : ℂ)⁻¹ * ∫ η : E2, F ((Real.sqrt d)⁻¹ • η) := by
    rw [hsub]
    push_cast
    rw [← mul_assoc, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hd.ne'), one_mul]
  change (d : ℂ) * ∫ w : E2, F w = _
  rw [hint, ← mul_assoc, mul_inv_cancel₀ (by exact_mod_cast hd.ne'), one_mul]
  congr 1
  funext η
  simp only [F, x]
  rw [charFun_νS hα, charFun_νc, mul_pow, ← Complex.exp_nat_mul, ← mul_assoc, ← Complex.exp_add]
  have e0 : ((Real.sqrt d)⁻¹ • η) 0 = (Real.sqrt d)⁻¹ * η 0 := rfl
  have e1 : ((Real.sqrt d)⁻¹ • η) 1 = (Real.sqrt d)⁻¹ * η 1 := rfl
  have key : ⟪(Real.sqrt d)⁻¹ • η, x⟫ = d * ((Real.sqrt d)⁻¹ * η 0 * α +
      (Real.sqrt d)⁻¹ * η 1 * gammaMoment α β) + ⟪η, z⟫ := by
    rw [real_inner_smul_left, inner_add_right, lt_inner_e, real_inner_smul_right]
    field_simp
  rw [key, e0, e1]
  push_cast
  ring

end

end OMA.P_mo_294247


/-! ## Conjunct 2: the uniform local limit for the inversion density of `S` -/
namespace OMA.P_mo_294247

open MeasureTheory Complex Filter Module Set ProbabilityTheory OMA.S_mo_294247 OMA.MeasureInversion
open scoped FourierTransform RealInnerProductSpace Topology ENNReal

noncomputable section

lemma lt_params {p : ℝ} (hp : 1 < p) (hp2 : p ≠ 2) :
    0 < shape p ∧ shape p < 1 ∧ 0 < powerRatio p ∧ powerRatio p < 2 ∧ powerRatio p ≠ 1 := by
  have hp0 : 0 < p := by linarith
  have h2p : 2 / p < 2 := by rw [div_lt_iff₀ hp0]; linarith
  have h2p' : 0 < 2 / p := by positivity
  refine ⟨by unfold shape; positivity, ?_, ?_, ?_, ?_⟩
  · unfold shape; rw [div_lt_one hp0]; exact hp
  · unfold powerRatio; linarith
  · unfold powerRatio; linarith
  · unfold powerRatio
    intro h
    have h1 : 2 / p = 1 := by linarith
    rw [div_eq_one_iff_eq hp0.ne'] at h1
    exact hp2 h1.symm

/-- The determinant of the covariance of `(G, G^β)`. -/
def ltDet (p : ℝ) : ℝ :=
  shape p * (gammaMoment (shape p) (2 * powerRatio p) - gammaMoment (shape p) (powerRatio p) ^ 2) -
    (powerRatio p * gammaMoment (shape p) (powerRatio p)) ^ 2

/-- The limiting density on the line `{0} × ℝ`. -/
def ltPhi (p y : ℝ) : ℝ :=
  Real.exp (-(shape p * y ^ 2) / (2 * ltDet p)) / (2 * Real.pi * Real.sqrt (ltDet p))

lemma ltDet_eq (p : ℝ) (hα : 0 < shape p) : ltDet p =
    shape p * (residualVariance (shape p) (powerRatio p) * shape p ^ (2 * powerRatio p)) := by
  have hden : 0 < shape p ^ (2 * powerRatio p) := Real.rpow_pos_of_pos hα _
  unfold ltDet residualVariance
  simp only
  field_simp

lemma ltDet_pos {p : ℝ} (hp : 1 < p) (hp2 : p ≠ 2) : 0 < ltDet p := by
  obtain ⟨hα, -, -, -, -⟩ := lt_params hp hp2
  rw [ltDet_eq p hα]
  have := residualVariance_pos hp hp2
  have hden : 0 < shape p ^ (2 * powerRatio p) := Real.rpow_pos_of_pos hα _
  positivity

lemma lt_m0 {p : ℝ} (hp : 1 < p) (hp2 : p ≠ 2) : ∃ m0 : ℕ, 1 ≤ m0 ∧ ∀ n : ℕ, m0 ≤ n →
    Integrable (fun ξ : E2 => ‖psi (shape p) (powerRatio p) (ξ 0) (ξ 1)‖ ^ n) := by
  obtain ⟨hα0, hα1, hβ0, hβ2, hβ1⟩ := lt_params hp hp2
  obtain ⟨C, κ, hκ, hC⟩ := psi_decay hα0 hα1 hβ0 hβ2 hβ1
  refine ⟨⌈2 / κ⌉₊ + 1, by omega, fun n hn => ?_⟩
  have hn' : 2 < κ * n := by
    have h1 : 2 / κ < (n : ℝ) := by
      have := Nat.le_ceil (2 / κ)
      have h2 : ((⌈2 / κ⌉₊ + 1 : ℕ) : ℝ) ≤ n := by exact_mod_cast hn
      push_cast at h2
      linarith
    rw [div_lt_iff₀ hκ] at h1
    linarith
  have hc : Continuous (fun ξ : E2 => ‖psi (shape p) (powerRatio p) (ξ 0) (ξ 1)‖ ^ n) := by
    have h := continuous_psi hα0 hβ0
    have h2 : Continuous (fun ξ : E2 => ((ξ 0, ξ 1) : ℝ × ℝ)) := by fun_prop
    exact (continuous_norm.comp (h.comp h2)).pow n
  exact lt_integrable_pow hκ hC hn' hc

lemma lt_int_νS {p : ℝ} (hp : 1 < p) (hp2 : p ≠ 2) {m0 : ℕ}
    (hm0 : ∀ n : ℕ, m0 ≤ n →
      Integrable (fun ξ : E2 => ‖psi (shape p) (powerRatio p) (ξ 0) (ξ 1)‖ ^ n))
    {d : ℕ} (hd : m0 ≤ d) : Integrable (charFun (νS (shape p) (powerRatio p) d)) := by
  obtain ⟨hα0, -, -, -, -⟩ := lt_params hp hp2
  have := lt_isFinite_νS hα0 (powerRatio p) d
  refine (hm0 d hd).mono' continuous_charFun.aestronglyMeasurable (Eventually.of_forall fun ξ => ?_)
  rw [charFun_νS hα0, norm_pow]

lemma lt_Q_lb {p : ℝ} (hp : 1 < p) (hp2 : p ≠ 2) :
    ∃ c > 0, ∀ ξ : E2, c * ‖ξ‖ ^ 2 ≤ OMA.LCLT.Q (νc (shape p) (powerRatio p)) ξ := by
  obtain ⟨hα0, -, hβ0, -, -⟩ := lt_params hp hp2
  have hdet := ltDet_pos hp hp2
  unfold ltDet at hdet
  set α := shape p
  set β := powerRatio p
  set m := gammaMoment α β
  set c₂ := gammaMoment α (2 * β) - m ^ 2
  have hc₂ : 0 < c₂ := by nlinarith [sq_nonneg (β * m)]
  refine ⟨(α * c₂ - (β * m) ^ 2) / (α + c₂), by positivity, fun ξ => ?_⟩
  rw [Q_νc hα0 hβ0, GM_normsq']
  exact GM_quad_lb hα0 hdet (ξ 0) (ξ 1)

lemma lt_tendsto {p : ℝ} (hp : 1 < p) (hp2 : p ≠ 2) :
    Tendsto (fun d : ℕ => ∫ ξ, ‖charFun (νc (shape p) (powerRatio p)) ((Real.sqrt d)⁻¹ • ξ) ^ d -
      cexp (-(OMA.LCLT.Q (νc (shape p) (powerRatio p)) ξ / 2 : ℝ))‖) atTop (𝓝 0) := by
  obtain ⟨hα0, hα1, hβ0, hβ2, hβ1⟩ := lt_params hp hp2
  have := isProb_νc (α := shape p) (β := powerRatio p) hα0
  obtain ⟨m0, -, hm0⟩ := lt_m0 hp hp2
  obtain ⟨c, hc, hQ⟩ := lt_Q_lb hp hp2
  refine OMA.LCLT.lclt_core _ (νc_sq hα0 hβ0) (νc_mean hα0 hβ0) hc hQ (m₀ := m0) ?_ ?_
  · simp_rw [norm_charFun_νc]
    exact hm0 m0 le_rfl
  · intro δ hδ
    obtain ⟨ρ, hρ, hb⟩ := psi_sup hα0 hα1 hβ0 hβ2 hβ1 (δ / 2) (by positivity)
    refine ⟨ρ, hρ, fun ξ hξ => ?_⟩
    rw [norm_charFun_νc]
    exact hb _ _ (by have := lt_norm_le_max ξ; linarith)

lemma lt_gauss_val {p : ℝ} (hp : 1 < p) (hp2 : p ≠ 2) (y : ℝ) :
    (((2 * Real.pi) ^ 2)⁻¹ : ℝ) * ∫ η : E2, cexp (-((⟪η, e (0, y)⟫ : ℝ) : ℂ) * I) *
      cexp (-(OMA.LCLT.Q (νc (shape p) (powerRatio p)) η / 2 : ℝ)) = ((ltPhi p y : ℝ) : ℂ) := by
  obtain ⟨hα0, -, hβ0, -, -⟩ := lt_params hp hp2
  have hdet := ltDet_pos hp hp2
  have hdet' := hdet
  unfold ltDet at hdet'
  have hfun : (fun η : E2 => cexp (-((⟪η, e (0, y)⟫ : ℝ) : ℂ) * I) *
      cexp (-(OMA.LCLT.Q (νc (shape p) (powerRatio p)) η / 2 : ℝ))) = fun ξ : E2 =>
      cexp (-((y * ξ 1 : ℝ) : ℂ) * I) *
        cexp (-(((shape p * ξ 0 ^ 2 + 2 * (powerRatio p * gammaMoment (shape p) (powerRatio p)) *
          ξ 0 * ξ 1 + (gammaMoment (shape p) (2 * powerRatio p) -
            gammaMoment (shape p) (powerRatio p) ^ 2) * ξ 1 ^ 2) / 2 : ℝ) : ℂ)) := by
    funext η
    rw [Q_νc hα0 hβ0, lt_inner_e]
    simp only [mul_zero, zero_add, mul_comm (η 1) y]
  rw [hfun, gauss_integral hα0 hdet' y, ← Complex.ofReal_mul]
  congr 1
  unfold ltPhi ltDet
  have hs : 0 < Real.sqrt (shape p * (gammaMoment (shape p) (2 * powerRatio p) -
      gammaMoment (shape p) (powerRatio p) ^ 2) -
      (powerRatio p * gammaMoment (shape p) (powerRatio p)) ^ 2) := Real.sqrt_pos.mpr hdet'
  field_simp

/-- **Uniform local limit** for the inversion density of `S = (Σ Gᵢ, Σ Gᵢ^β)`. -/
theorem lt_uniform {p : ℝ} (hp : 1 < p) (hp2 : p ≠ 2) :
    ∃ m0 : ℕ, 1 ≤ m0 ∧ (∀ d, m0 ≤ d → Integrable (charFun (νS (shape p) (powerRatio p) d))) ∧
    ∀ ε > 0, ∃ D : ℕ, ∀ d : ℕ, D ≤ d → ∀ y : ℝ,
      |(d : ℝ) * g1 (shape p) (powerRatio p) d (d * shape p)
          (d * gammaMoment (shape p) (powerRatio p) + Real.sqrt d * y) - ltPhi p y| < ε := by
  obtain ⟨hα0, -, hβ0, -, -⟩ := lt_params hp hp2
  obtain ⟨m0, hm1, hm0⟩ := lt_m0 hp hp2
  refine ⟨m0, hm1, fun d hd => lt_int_νS hp hp2 hm0 hd, fun ε hε => ?_⟩
  have hT := lt_tendsto hp hp2
  have hK : (0 : ℝ) < (2 * Real.pi) ^ 2 := by positivity
  obtain ⟨D1, hD1⟩ := eventually_atTop.mp
    ((tendsto_order.mp hT).2 ((2 * Real.pi) ^ 2 * ε) (by positivity))
  refine ⟨max D1 m0, fun d hd y => ?_⟩
  have hdD1 : D1 ≤ d := le_trans (le_max_left _ _) hd
  have hdm : m0 ≤ d := le_trans (le_max_right _ _) hd
  have hd0 : 0 < d := lt_of_lt_of_le hm1 hdm
  set α := shape p
  set β := powerRatio p
  set ν := νc α β
  have hνp : IsProbabilityMeasure ν := isProb_νc hα0
  set z : E2 := e (0, y)
  have hpt : e (d * α, d * gammaMoment α β + Real.sqrt d * y) =
      e (d * α, d * gammaMoment α β) + Real.sqrt d • z := by
    rw [lt_e_add]; simp
  -- the two integrands
  set A : E2 → ℂ := fun η => cexp (-((⟪η, z⟫ : ℝ) : ℂ) * I) * charFun ν ((Real.sqrt d)⁻¹ • η) ^ d
  set B : E2 → ℂ := fun η => cexp (-((⟪η, z⟫ : ℝ) : ℂ) * I) * cexp (-(OMA.LCLT.Q ν η / 2 : ℝ))
  have hnA : ∀ η, ‖cexp (-((⟪η, z⟫ : ℝ) : ℂ) * I)‖ = 1 := fun η => by
    rw [← Complex.ofReal_neg, Complex.norm_exp_ofReal_mul_I]
  have hIA : Integrable A := by
    have hI : Integrable (fun w : E2 => ‖charFun ν w‖ ^ d) := by
      simp_rw [ν, norm_charFun_νc]
      exact hm0 d hdm
    have hI2 := hI.comp_smul (R := (Real.sqrt d)⁻¹)
      (inv_ne_zero (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hd0 : (0 : ℝ) < d)).ne')
    refine hI2.mono' ?_ (Eventually.of_forall fun η => ?_)
    · exact ((by fun_prop : Continuous fun η : E2 => cexp (-((⟪η, z⟫ : ℝ) : ℂ) * I)).mul
        ((continuous_charFun.comp (continuous_const_smul _)).pow d)).aestronglyMeasurable
    · simp only [A, norm_mul, hnA, one_mul, norm_pow]
      exact le_rfl
  have hIB : Integrable B := by
    have hfun : B = fun η : E2 => cexp (-((⟪η, z⟫ : ℝ) : ℂ) * I) *
        cexp (-(((α * η 0 ^ 2 + 2 * (β * gammaMoment α β) * η 0 * η 1 +
          (gammaMoment α (2 * β) - gammaMoment α β ^ 2) * η 1 ^ 2) / 2 : ℝ) : ℂ)) := by
      funext η; simp only [B, ν]; rw [Q_νc hα0 hβ0]
    have hdet := ltDet_pos hp hp2
    unfold ltDet at hdet
    rw [hfun]
    refine (gauss_integrable hα0 hdet).mono' (by fun_prop) (Eventually.of_forall fun η => ?_)
    rw [norm_mul, hnA, one_mul, ← Complex.ofReal_neg, Complex.norm_exp_ofReal]
  have hdJ := dJ_eq hα0 β hd0 z
  have hG := lt_gauss_val hp hp2 y
  have hre : (d : ℝ) * g1 α β d (d * α) (d * gammaMoment α β + Real.sqrt d * y) =
      ((d : ℂ) * J (νS α β d) (e (d * α, d * gammaMoment α β) + Real.sqrt d • z)).re := by
    rw [g1, hpt]; simp
  rw [hre]
  have hdiff : (d : ℂ) * J (νS α β d) (e (d * α, d * gammaMoment α β) + Real.sqrt d • z) -
      ((ltPhi p y : ℝ) : ℂ) = (((2 * Real.pi) ^ 2)⁻¹ : ℝ) * ∫ η, (A η - B η) := by
    rw [hdJ, ← hG, integral_sub hIA hIB, mul_sub]
  calc |((d : ℂ) * J (νS α β d) (e (d * α, d * gammaMoment α β) + Real.sqrt d • z)).re - ltPhi p y|
      = |((d : ℂ) * J (νS α β d) (e (d * α, d * gammaMoment α β) + Real.sqrt d • z) -
          ((ltPhi p y : ℝ) : ℂ)).re| := by rw [Complex.sub_re, Complex.ofReal_re]
    _ ≤ ‖(d : ℂ) * J (νS α β d) (e (d * α, d * gammaMoment α β) + Real.sqrt d • z) -
          ((ltPhi p y : ℝ) : ℂ)‖ := Complex.abs_re_le_norm _
    _ = ((2 * Real.pi) ^ 2)⁻¹ * ‖∫ η, (A η - B η)‖ := by
        rw [hdiff, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
    _ ≤ ((2 * Real.pi) ^ 2)⁻¹ * ∫ η, ‖charFun ν ((Real.sqrt d)⁻¹ • η) ^ d -
          cexp (-(OMA.LCLT.Q ν η / 2 : ℝ))‖ := by
        gcongr
        refine (norm_integral_le_integral_norm _).trans (le_of_eq ?_)
        congr 1
        funext η
        simp only [A, B]
        rw [← mul_sub, norm_mul, hnA, one_mul]
    _ < ((2 * Real.pi) ^ 2)⁻¹ * ((2 * Real.pi) ^ 2 * ε) := by
        gcongr
        exact hD1 d hdD1
    _ = ε := by field_simp

end

end OMA.P_mo_294247


/-! ## Conjunct 2: assembly -/
namespace OMA.P_mo_294247

open MeasureTheory Complex Filter Module Set ProbabilityTheory OMA.S_mo_294247 OMA.MeasureInversion
open scoped FourierTransform RealInnerProductSpace Topology ENNReal

noncomputable section

/-- The tilted density at rate `l` (from `tilt`). -/
def finFl (p : ℝ) (d : ℕ) (l a b : ℝ) : ℝ :=
  (Real.Gamma (shape p + 1) * l ^ (-shape p)) ^ d * Real.exp (l * a) * l ^ (1 + powerRatio p) *
    g1 (shape p) (powerRatio p) d (l * a) (l ^ powerRatio p * b)

/-- A real version of the Radon–Nikodym derivative. -/
def finH (p : ℝ) (d : ℕ) (a b : ℝ) : ℝ := ((jointLaw p d).rnDeriv volume (a, b)).toReal

/-- The density used for conjunct 2. -/
def finf (p : ℝ) (m0 d : ℕ) (a b : ℝ) : ℝ :=
  if m0 ≤ d ∧ 0 < a ∧ a < 1 then finFl p d 1 a b else finH p d a b

lemma fin_e_cont : Continuous (fun z : ℝ × ℝ => e z) := by
  have : (fun z : ℝ × ℝ => e z) = fun z => WithLp.toLp 2 (![z.1, z.2] : Fin 2 → ℝ) := by
    funext z; rfl
  rw [this]
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
  fin_cases i
  · simpa using continuous_fst
  · simpa using continuous_snd

lemma finFl_cont {p : ℝ} (hp : 1 < p) (hp2 : p ≠ 2) {d : ℕ}
    (hint : Integrable (charFun (νS (shape p) (powerRatio p) d))) (l : ℝ) :
    Continuous (fun z : ℝ × ℝ => finFl p d l z.1 z.2) := by
  obtain ⟨hα0, -, -, -, -⟩ := lt_params hp hp2
  have := lt_isFinite_νS hα0 (powerRatio p) d
  have hJ : Continuous (fun z : ℝ × ℝ => (J (νS (shape p) (powerRatio p) d) (e z)).re) :=
    Complex.continuous_re.comp ((continuous_J _ hint).comp fin_e_cont)
  have hg : Continuous (fun z : ℝ × ℝ =>
      g1 (shape p) (powerRatio p) d (l * z.1) (l ^ powerRatio p * z.2)) :=
    hJ.comp (by fun_prop : Continuous fun z : ℝ × ℝ => ((l * z.1, l ^ powerRatio p * z.2) : ℝ × ℝ))
  unfold finFl
  exact ((continuous_const.mul (Real.continuous_exp.comp (by fun_prop))).mul continuous_const).mul hg

lemma finFl_nonneg {p : ℝ} (hp : 1 < p) (hp2 : p ≠ 2) {d : ℕ}
    (hint : Integrable (charFun (νS (shape p) (powerRatio p) d))) {l : ℝ} (hl : 0 < l) (a b : ℝ) :
    0 ≤ finFl p d l a b := by
  obtain ⟨hα0, -, -, -, -⟩ := lt_params hp hp2
  have := lt_isFinite_νS hα0 (powerRatio p) d
  have hG := Real.Gamma_pos_of_pos (by linarith : 0 < shape p + 1)
  have hg : 0 ≤ g1 (shape p) (powerRatio p) d (l * a) (l ^ powerRatio p * b) :=
    J_re_nonneg _ hint _
  unfold finFl
  exact mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg (mul_nonneg hG.le (Real.rpow_nonneg hl.le _)) _)
    (Real.exp_pos _).le) (Real.rpow_nonneg hl.le _)) hg

lemma fin_R_open : IsOpen {z : ℝ × ℝ | 0 < z.1 ∧ z.1 < 1} :=
  (isOpen_lt continuous_const continuous_fst).inter (isOpen_lt continuous_fst continuous_const)

lemma fin_R_meas : MeasurableSet {z : ℝ × ℝ | 0 < z.1 ∧ z.1 < 1} := fin_R_open.measurableSet

/-- Step 2: all tilts give the same continuous density on `0 < a < 1`. -/
lemma fin_eqOn {p : ℝ} (hp : 1 < p) (hp2 : p ≠ 2) {d : ℕ} (hd : 1 ≤ d)
    (hint : Integrable (charFun (νS (shape p) (powerRatio p) d))) {l : ℝ} (hl : 0 < l)
    {a b : ℝ} (ha0 : 0 < a) (ha1 : a < 1) : finFl p d 1 a b = finFl p d l a b := by
  have h1 : (jointLaw p d).restrict {z : ℝ × ℝ | 0 < z.1 ∧ z.1 < 1} =
      ((volume : Measure (ℝ × ℝ)).restrict {z : ℝ × ℝ | 0 < z.1 ∧ z.1 < 1}).withDensity
        (fun z => ENNReal.ofReal (finFl p d 1 z.1 z.2)) := tilt hp hp2 hd hint one_pos
  have hl' : (jointLaw p d).restrict {z : ℝ × ℝ | 0 < z.1 ∧ z.1 < 1} =
      ((volume : Measure (ℝ × ℝ)).restrict {z : ℝ × ℝ | 0 < z.1 ∧ z.1 < 1}).withDensity
        (fun z => ENNReal.ofReal (finFl p d l z.1 z.2)) := tilt hp hp2 hd hint hl
  have hc1 := finFl_cont hp hp2 hint 1
  have hcl := finFl_cont hp hp2 hint l
  have hae := (withDensity_eq_iff_of_sigmaFinite
    (ENNReal.measurable_ofReal.comp hc1.measurable).aemeasurable
    (ENNReal.measurable_ofReal.comp hcl.measurable).aemeasurable).mp (h1.symm.trans hl')
  have hae' : (fun z : ℝ × ℝ => finFl p d 1 z.1 z.2) =ᵐ[(volume : Measure (ℝ × ℝ)).restrict
      {z : ℝ × ℝ | 0 < z.1 ∧ z.1 < 1}] (fun z => finFl p d l z.1 z.2) := by
    filter_upwards [hae] with z hz
    exact (ENNReal.ofReal_eq_ofReal_iff (finFl_nonneg hp hp2 hint one_pos _ _)
      (finFl_nonneg hp hp2 hint hl _ _)).mp hz
  exact Measure.eqOn_open_of_ae_eq hae' fin_R_open hc1.continuousOn hcl.continuousOn
    (show ((a, b) : ℝ × ℝ) ∈ {z : ℝ × ℝ | 0 < z.1 ∧ z.1 < 1} from ⟨ha0, ha1⟩)

lemma finH_meas (p : ℝ) (d : ℕ) : Measurable (fun x : ℝ × ℝ => finH p d x.1 x.2) := by
  simp only [finH, Prod.mk.eta]
  exact (Measure.measurable_rnDeriv _ _).ennreal_toReal

lemma fin_isDensity {p : ℝ} (hp : 1 < p) (hp2 : p ≠ 2) {m0 : ℕ} (hm1 : 1 ≤ m0)
    (hint : ∀ d, m0 ≤ d → Integrable (charFun (νS (shape p) (powerRatio p) d)))
    {d : ℕ} (hd : 2 ≤ d) : IsDensity p d (finf p m0 d) := by
  have hfinJ : IsFiniteMeasure (jointLaw p d) := by unfold jointLaw; infer_instance
  have hac := jointLaw_ac hp hp2 hd
  have hrn : jointLaw p d = (volume : Measure (ℝ × ℝ)).withDensity
      (fun x => ENNReal.ofReal (finH p d x.1 x.2)) := by
    conv_lhs => rw [← Measure.withDensity_rnDeriv_eq _ _ hac]
    refine withDensity_congr_ae ?_
    filter_upwards [Measure.rnDeriv_ne_top (jointLaw p d) volume] with x hx
    simp only [finH, Prod.mk.eta]
    exact (ENNReal.ofReal_toReal hx).symm
  refine ⟨fun a b => ?_, ?_, ?_⟩
  · unfold finf
    split_ifs with h
    · exact finFl_nonneg hp hp2 (hint d h.1) one_pos a b
    · exact ENNReal.toReal_nonneg
  · by_cases hdm : m0 ≤ d
    · have : (fun x : ℝ × ℝ => finf p m0 d x.1 x.2) = fun x =>
          if x ∈ {z : ℝ × ℝ | 0 < z.1 ∧ z.1 < 1} then finFl p d 1 x.1 x.2 else finH p d x.1 x.2 := by
        funext x
        simp only [finf, hdm, true_and, Set.mem_ofPred_eq]
      rw [this]
      exact Measurable.ite fin_R_meas (finFl_cont hp hp2 (hint d hdm) 1).measurable (finH_meas p d)
    · have : (fun x : ℝ × ℝ => finf p m0 d x.1 x.2) = fun x => finH p d x.1 x.2 := by
        funext x
        simp only [finf, hdm, false_and, if_false]
      rw [this]
      exact finH_meas p d
  · by_cases hdm : m0 ≤ d
    · set R := {z : ℝ × ℝ | 0 < z.1 ∧ z.1 < 1} with hRdef
      have ht := tilt hp hp2 (by omega) (hint d hdm) one_pos
      rw [← Measure.restrict_add_restrict_compl (μ := jointLaw p d) fin_R_meas,
        ← Measure.restrict_add_restrict_compl (μ := (volume : Measure (ℝ × ℝ)).withDensity
          (fun x => ENNReal.ofReal (finf p m0 d x.1 x.2))) fin_R_meas]
      congr 1
      · rw [restrict_withDensity fin_R_meas]
        refine ht.trans (withDensity_congr_ae ?_)
        filter_upwards [ae_restrict_mem fin_R_meas] with x hx
        have hx' : 0 < x.1 ∧ x.1 < 1 := hx
        simp only [finf, hdm, hx', and_self, if_true]
        rfl
      · rw [restrict_withDensity fin_R_meas.compl]
        conv_lhs => rw [hrn]
        rw [restrict_withDensity fin_R_meas.compl]
        refine withDensity_congr_ae ?_
        filter_upwards [ae_restrict_mem fin_R_meas.compl] with x hx
        have hx' : ¬ (0 < x.1 ∧ x.1 < 1) := hx
        simp only [finf, hdm, true_and, hx', if_false]
    · rw [hrn]
      refine withDensity_congr_ae (Eventually.of_forall fun x => ?_)
      simp only [finf, hdm, false_and, if_false]

/-! ### Real-number identities for the normalisation -/

lemma fin_P {α β a : ℝ} {d : ℕ} (hα : 0 < α) (ha : 0 < a) (hd : 0 < d) :
    (((d : ℝ) * α / a) ^ (-α)) ^ d * ((d : ℝ) * α / a) ^ (1 + β) =
      a ^ ((d : ℝ) * α - 1 - β) * (d : ℝ) ^ (β - 1 / 2 + 1) * ((d : ℝ) * α) ^ (1 / 2 - (d : ℝ) * α) *
        α ^ (1 / 2 + β) := by
  have hd' : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hx : 0 < (d : ℝ) * α := mul_pos hd' hα
  have hxa : 0 < (d : ℝ) * α / a := div_pos hx ha
  rw [← Real.rpow_natCast, ← Real.rpow_mul hxa.le]
  rw [Real.rpow_def_of_pos hxa, Real.rpow_def_of_pos hxa, Real.rpow_def_of_pos ha,
    Real.rpow_def_of_pos hd', Real.rpow_def_of_pos hx, Real.rpow_def_of_pos hα]
  simp only [← Real.exp_add]
  congr 1
  rw [Real.log_div hx.ne' ha.ne', Real.log_mul hd'.ne' hα.ne']
  ring

lemma fin_A1 {α β a G : ℝ} {d : ℕ} (hα : 0 < α) (ha : 0 < a) (hd : 0 < d) :
    (Real.Gamma (α + 1) * ((d : ℝ) * α / a) ^ (-α)) ^ d * Real.exp ((d : ℝ) * α) *
        ((d : ℝ) * α / a) ^ (1 + β) * G =
      scale α β d a * (Real.Gamma ((d : ℝ) * α) * ((d : ℝ) * α) ^ (1 / 2 - (d : ℝ) * α) *
        Real.exp ((d : ℝ) * α) * α ^ (1 / 2 + β) * ((d : ℝ) * G)) := by
  have hd' : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hx : 0 < (d : ℝ) * α := mul_pos hd' hα
  have hGx : 0 < Real.Gamma ((d : ℝ) * α) := Real.Gamma_pos_of_pos hx
  have hP := fin_P (β := β) hα ha hd
  rw [Real.rpow_add_one hd'.ne'] at hP
  unfold scale
  calc (Real.Gamma (α + 1) * ((d : ℝ) * α / a) ^ (-α)) ^ d * Real.exp ((d : ℝ) * α) *
        ((d : ℝ) * α / a) ^ (1 + β) * G
      = Real.Gamma (α + 1) ^ d * Real.exp ((d : ℝ) * α) * G *
          ((((d : ℝ) * α / a) ^ (-α)) ^ d * ((d : ℝ) * α / a) ^ (1 + β)) := by ring
    _ = Real.Gamma (α + 1) ^ d * Real.exp ((d : ℝ) * α) * G *
          (a ^ ((d : ℝ) * α - 1 - β) * ((d : ℝ) ^ (β - 1 / 2) * d) *
            ((d : ℝ) * α) ^ (1 / 2 - (d : ℝ) * α) * α ^ (1 / 2 + β)) := by rw [hP]
    _ = _ := by field_simp

lemma fin_A2 {α β a b m : ℝ} {d : ℕ} (hα : 0 < α) (ha : 0 < a) (hd : 0 < d) :
    ((d : ℝ) * α / a) ^ β * b = d * m + Real.sqrt d *
      (α ^ β * (Real.sqrt d * ((d : ℝ) ^ (β - 1) * (b / a ^ β) - m / α ^ β))) := by
  have hd' : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hx : 0 < (d : ℝ) * α := mul_pos hd' hα
  have hsq : Real.sqrt d * Real.sqrt d = d := Real.mul_self_sqrt hd'.le
  have hαβ : 0 < α ^ β := Real.rpow_pos_of_pos hα _
  have haβ : 0 < a ^ β := Real.rpow_pos_of_pos ha _
  rw [Real.div_rpow hx.le ha.le, Real.mul_rpow hd'.le hα.le, Real.rpow_sub_one hd'.ne']
  have e1 : ∀ X : ℝ, Real.sqrt d * (α ^ β * (Real.sqrt d * X)) = d * α ^ β * X := by
    intro X
    calc Real.sqrt d * (α ^ β * (Real.sqrt d * X)) = (Real.sqrt d * Real.sqrt d) * α ^ β * X := by
          ring
      _ = d * α ^ β * X := by rw [hsq]
  rw [e1]
  field_simp
  ring

lemma fin_A3 {p : ℝ} (hp : 1 < p) (hp2 : p ≠ 2) (w : ℝ) :
    gaussianDensity (residualVariance (shape p) (powerRatio p)) w =
      Real.sqrt (2 * Real.pi) * shape p ^ (1 / 2 + powerRatio p) *
        ltPhi p (shape p ^ powerRatio p * w) := by
  obtain ⟨hα, -, -, -, -⟩ := lt_params hp hp2
  have hv := residualVariance_pos hp hp2
  unfold gaussianDensity ltPhi
  rw [ltDet_eq p hα]
  set α := shape p
  set β := powerRatio p
  set v := residualVariance α β
  set A := α ^ β with hA
  have hApos : 0 < A := Real.rpow_pos_of_pos hα _
  have hA2 : α ^ (2 * β) = A ^ 2 := by
    rw [hA, show 2 * β = β * 2 by ring, Real.rpow_mul hα.le, Real.rpow_two]
  have hα12 : α ^ (1 / 2 + β) = Real.sqrt α * A := by
    rw [Real.rpow_add hα, Real.sqrt_eq_rpow]
  rw [hA2, hα12]
  have hs1 : Real.sqrt (α * (v * A ^ 2)) = Real.sqrt α * Real.sqrt v * A := by
    rw [Real.sqrt_mul hα.le, Real.sqrt_mul hv.le, Real.sqrt_sq hApos.le]; ring
  have hs2 : Real.sqrt (2 * Real.pi * v) = Real.sqrt (2 * Real.pi) * Real.sqrt v :=
    Real.sqrt_mul (by positivity) v
  have hs3 : Real.sqrt (2 * Real.pi) * Real.sqrt (2 * Real.pi) = 2 * Real.pi :=
    Real.mul_self_sqrt (by positivity)
  have hsa : 0 < Real.sqrt α := Real.sqrt_pos.mpr hα
  have hsv : 0 < Real.sqrt v := Real.sqrt_pos.mpr hv
  have hs2p : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.mpr (by positivity)
  have hexp : -(w ^ 2) / (2 * v) = -(α * (A * w) ^ 2) / (2 * (α * (v * A ^ 2))) := by
    field_simp
  rw [hs1, hs2, hexp]
  have h2pi : 2 * Real.pi * (Real.sqrt α * Real.sqrt v * A) =
      Real.sqrt (2 * Real.pi) * Real.sqrt (2 * Real.pi) * (Real.sqrt α * Real.sqrt v * A) := by
    rw [hs3]
  rw [h2pi]
  field_simp

lemma fin_approx {K S s X Φ M ε1 ε2 : ℝ} (hK : 0 ≤ K) (hs : 0 ≤ s) (hΦ : |Φ| ≤ M)
    (h1 : |X - Φ| < ε1) (h1' : ε1 ≤ 1) (h2 : |S - s| < ε2) :
    |S * K * X - s * K * Φ| ≤ K * (ε2 * (M + 1) + s * ε1) := by
  have hX : |X| ≤ M + 1 := by
    have := abs_sub_abs_le_abs_sub X Φ
    linarith
  have e : S * K * X - s * K * Φ = K * ((S - s) * X + s * (X - Φ)) := by ring
  rw [e, abs_mul, abs_of_nonneg hK]
  refine mul_le_mul_of_nonneg_left ?_ hK
  calc |(S - s) * X + s * (X - Φ)| ≤ |S - s| * |X| + s * |X - Φ| := by
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul, abs_mul, abs_of_nonneg hs]
    _ ≤ ε2 * (M + 1) + s * ε1 :=
        add_le_add (mul_le_mul h2.le hX (abs_nonneg _) ((abs_nonneg _).trans h2.le))
          (mul_le_mul_of_nonneg_left h1.le hs)

lemma ltPhi_bound {p : ℝ} (hp : 1 < p) (hp2 : p ≠ 2) (y : ℝ) :
    |ltPhi p y| ≤ 1 / (2 * Real.pi * Real.sqrt (ltDet p)) := by
  obtain ⟨hα, -, -, -, -⟩ := lt_params hp hp2
  have hdet := ltDet_pos hp hp2
  have hs : 0 < Real.sqrt (ltDet p) := Real.sqrt_pos.mpr hdet
  unfold ltPhi
  rw [abs_of_nonneg (by positivity)]
  gcongr
  rw [Real.exp_le_one_iff]
  have : 0 ≤ shape p * y ^ 2 / (2 * ltDet p) := by positivity
  rw [neg_div]
  linarith

lemma fin_eps {K s M ε : ℝ} (hK : 0 < K) (hs : 0 < s) (hM : 0 ≤ M) (hε : 0 < ε) :
    K * (ε / (2 * (K * (M + 1) + 1)) * (M + 1) + s * min 1 (ε / (2 * (K * s + 1)))) < ε := by
  have hks : 0 < K * s := mul_pos hK hs
  have hkm : 0 < K * (M + 1) := mul_pos hK (by linarith)
  have h1 : K * (s * min 1 (ε / (2 * (K * s + 1)))) < ε / 2 := by
    have hle : min 1 (ε / (2 * (K * s + 1))) ≤ ε / (2 * (K * s + 1)) := min_le_right _ _
    have hlt : K * s / (K * s + 1) < 1 := by rw [div_lt_one (by positivity)]; linarith
    calc K * (s * min 1 (ε / (2 * (K * s + 1)))) ≤ K * (s * (ε / (2 * (K * s + 1)))) := by gcongr
      _ = ε / 2 * (K * s / (K * s + 1)) := by field_simp
      _ < ε / 2 := mul_lt_of_lt_one_right (by positivity) hlt
  have h2 : K * (ε / (2 * (K * (M + 1) + 1)) * (M + 1)) < ε / 2 := by
    have hlt : K * (M + 1) / (K * (M + 1) + 1) < 1 := by rw [div_lt_one (by positivity)]; linarith
    calc K * (ε / (2 * (K * (M + 1) + 1)) * (M + 1)) = ε / 2 * (K * (M + 1) / (K * (M + 1) + 1)) := by
          field_simp
      _ < ε / 2 := mul_lt_of_lt_one_right (by positivity) hlt
  rw [mul_add]
  linarith

set_option maxHeartbeats 1000000 in
/-- **Conjunct 2.** -/
theorem conj2 : ∀ p : ℝ, 1 < p → p ≠ 2 →
      let α := shape p
      let β := powerRatio p
      0 < residualVariance α β ∧
      ∃ f : ℕ → ℝ → ℝ → ℝ,
        (∀ d : ℕ, 2 ≤ d → IsDensity p d (f d)) ∧
        ∀ ε : ℝ, 0 < ε → ∃ D : ℕ, 2 ≤ D ∧
          ∀ d : ℕ, D ≤ d → ∀ a : ℝ, 0 < a → a < 1 →
            ∀ b : ℝ, lowerSupport β d a < b → b < upperSupport β d a →
              |f d a b / scale α β d a -
                gaussianDensity (residualVariance α β) (centeredValue α β d a b)| < ε := by
  intro p hp hp2
  dsimp only
  obtain ⟨hα0, -, -, -, -⟩ := lt_params hp hp2
  refine ⟨residualVariance_pos hp hp2, ?_⟩
  obtain ⟨m0, hm1, hint, hunif⟩ := lt_uniform hp hp2
  refine ⟨finf p m0, fun d hd => fin_isDensity hp hp2 hm1 hint hd, fun ε hε => ?_⟩
  set α := shape p with hαdef
  set β := powerRatio p with hβdef
  set m := gammaMoment α β with hmdef
  set K := α ^ (1 / 2 + β) with hKdef
  have hK : 0 < K := Real.rpow_pos_of_pos hα0 _
  set s := Real.sqrt (2 * Real.pi) with hsdef
  have hs : 0 < s := Real.sqrt_pos.mpr (by positivity)
  set M := 1 / (2 * Real.pi * Real.sqrt (ltDet p)) with hMdef
  have hM : 0 ≤ M := le_trans (abs_nonneg _) (ltPhi_bound hp hp2 0)
  set ε1 := min 1 (ε / (2 * (K * s + 1))) with hε1def
  have hε1 : 0 < ε1 := lt_min one_pos (by positivity)
  set ε2 := ε / (2 * (K * (M + 1) + 1)) with hε2def
  have hε2 : 0 < ε2 := by positivity
  obtain ⟨D1, hD1⟩ := hunif ε1 hε1
  have hS := (OMA.StirlingCopy.tendsto_Gamma_stirling.comp
    (tendsto_natCast_atTop_atTop.atTop_mul_const hα0))
  obtain ⟨D2, hD2⟩ := Metric.tendsto_atTop.mp hS ε2 hε2
  refine ⟨max (max D1 D2) (max m0 2), le_trans (le_max_right _ _) (le_max_right _ _),
    fun d hd a ha0 ha1 b _ _ => ?_⟩
  have hdD1 : D1 ≤ d := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hd
  have hdD2 : D2 ≤ d := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hd
  have hdm : m0 ≤ d := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hd
  have hd0 : 0 < d := lt_of_lt_of_le hm1 hdm
  have hd' : (0 : ℝ) < d := Nat.cast_pos.mpr hd0
  -- the density at `(a, b)` through the tilt `l = d α / a`
  set l := (d : ℝ) * α / a with hldef
  have hl : 0 < l := by positivity
  have hf : finf p m0 d a b = finFl p d 1 a b := by
    simp only [finf, hdm, ha0, ha1, and_self, if_true]
  have heq := fin_eqOn (b := b) hp hp2 (by omega) (hint d hdm) hl ha0 ha1
  set w := centeredValue α β d a b with hwdef
  have hla : l * a = d * α := by rw [hldef]; field_simp
  have hlb : l ^ β * b = d * m + Real.sqrt d * (α ^ β * w) := by
    rw [hldef, hwdef, centeredValue, OMA.S_mo_294247.center]
    exact fin_A2 hα0 ha0 hd0
  set G := g1 α β d (d * α) (d * m + Real.sqrt d * (α ^ β * w)) with hGdef
  have hFl : finFl p d l a b = scale α β d a *
      (Real.Gamma ((d : ℝ) * α) * ((d : ℝ) * α) ^ (1 / 2 - (d : ℝ) * α) *
        Real.exp ((d : ℝ) * α) * K * ((d : ℝ) * G)) := by
    unfold finFl
    rw [hla, hlb]
    exact fin_A1 hα0 ha0 hd0
  have hscale : 0 < scale α β d a := by
    unfold scale
    have := Real.Gamma_pos_of_pos (by linarith : 0 < α + 1)
    have := Real.Gamma_pos_of_pos (mul_pos hd' hα0)
    positivity
  rw [hf, heq, hFl, mul_div_cancel_left₀ _ hscale.ne', fin_A3 hp hp2 w]
  have hX := hD1 d hdD1 (α ^ β * w)
  have hSd := hD2 d hdD2
  rw [Real.dist_eq] at hSd
  have hfin := fin_approx hK.le hs.le (ltPhi_bound hp hp2 (α ^ β * w)) hX (min_le_left _ _) hSd
  simp only [Function.comp] at hfin
  exact lt_of_le_of_lt hfin (fin_eps hK hs hM hε)

end

end OMA.P_mo_294247

theorem OMA.solution : type_of% @OMA.S_mo_294247.main :=
  ⟨OMA.P_mo_294247.conj1, OMA.P_mo_294247.conj2⟩
