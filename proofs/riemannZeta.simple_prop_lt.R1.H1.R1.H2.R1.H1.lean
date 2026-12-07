import OMAReductions.R_riemannZeta_simple_prop_lt_R1_H1_R1_H2_R1

-- Credit: @Oceanswave

/-!
# Proof of `riemannZeta.simple_prop_lt.R1.H1.R1.H2.R1.H1`

Evaluates the Montgomery–Taylor cosine kernel
`K x = ∫_{-1/2}^{1/2} cos(√2 t) cos(2π x t) dt` in closed form for all `x : ℝ`:
1. For any `ω : ℝ`, `∫_{-1/2}^{1/2} cos(ω t) dt = Real.sinc (ω / 2)` by the Fundamental Theorem
   of Calculus (`intervalIntegral.integral_eq_sub_of_hasDerivAt`).
2. Product-to-sum splits `cos(√2 t) cos(2π x t)` into two cosine integrals at frequencies
   `2π x ± √2`, giving `K x = (sinc(π x - (√2)⁻¹) + sinc(π x + (√2)⁻¹)) / 2` and
   `K 0 = sinc((√2)⁻¹)`.
3. Dividing yields the exact ratio identity `K x / K 0`.
-/

namespace OMA.RiemannZetaSimpleKernelH1

private lemma integral_cos_mul (ω : ℝ) :
    (∫ t in (-(1 : ℝ) / 2)..(1 / 2), Real.cos (ω * t)) = Real.sinc (ω / 2) := by
  by_cases hω : ω = 0
  · subst hω
    simp only [zero_mul, Real.cos_zero, intervalIntegral.integral_const, smul_eq_mul, mul_one,
      zero_div, Real.sinc_zero]
    norm_num
  · have hω2 : ω / 2 ≠ 0 := div_ne_zero hω (by norm_num)
    have hderiv : ∀ t ∈ Set.uIcc (-(1 : ℝ) / 2) (1 / 2),
        HasDerivAt (fun s => Real.sin (ω * s) / ω) (Real.cos (ω * t)) t := by
      intro t _
      have h1 : HasDerivAt (fun s => ω * s) ω t := by
        simpa only [mul_one] using (hasDerivAt_id' t).const_mul ω
      have h2 : HasDerivAt (fun s => Real.sin (ω * s)) (Real.cos (ω * t) * ω) t :=
        (Real.hasDerivAt_sin (ω * t)).comp t h1
      have h3 := h2.div_const ω
      rwa [mul_div_cancel_right₀ _ hω] at h3
    have hint : IntervalIntegrable (fun t => Real.cos (ω * t)) MeasureTheory.volume
        (-(1 : ℝ) / 2) (1 / 2) :=
      (Real.continuous_cos.comp (continuous_const.mul continuous_id)).intervalIntegrable _ _
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint,
      Real.sinc_of_ne_zero hω2]
    have hneg : ω * (-(1 : ℝ) / 2) = -(ω / 2) := by ring
    have hpos : ω * ((1 : ℝ) / 2) = ω / 2 := by ring
    rw [hneg, hpos, Real.sin_neg, neg_div, sub_neg_eq_add, ← add_div,
      div_div_eq_mul_div, mul_comm (Real.sin (ω / 2)) 2, two_mul]

private lemma kernel_eval (x : ℝ) :
    (∫ t in (-(1 : ℝ) / 2)..(1 / 2),
        Real.cos (Real.sqrt 2 * t) * Real.cos (2 * Real.pi * x * t)) =
      (Real.sinc (Real.pi * x - (Real.sqrt 2)⁻¹) +
        Real.sinc (Real.pi * x + (Real.sqrt 2)⁻¹)) / 2 := by
  have hprod : ∀ t : ℝ,
      Real.cos (Real.sqrt 2 * t) * Real.cos (2 * Real.pi * x * t) =
        (Real.cos ((2 * Real.pi * x - Real.sqrt 2) * t) +
          Real.cos ((2 * Real.pi * x + Real.sqrt 2) * t)) / 2 := by
    intro t
    have h1 := Real.cos_sub (2 * Real.pi * x * t) (Real.sqrt 2 * t)
    have h2 := Real.cos_add (2 * Real.pi * x * t) (Real.sqrt 2 * t)
    have ha : (2 * Real.pi * x - Real.sqrt 2) * t = 2 * Real.pi * x * t - Real.sqrt 2 * t := by
      ring
    have hb : (2 * Real.pi * x + Real.sqrt 2) * t = 2 * Real.pi * x * t + Real.sqrt 2 * t := by
      ring
    rw [ha, hb, h1, h2]
    ring
  simp_rw [hprod]
  have hint1 : IntervalIntegrable (fun t => Real.cos ((2 * Real.pi * x - Real.sqrt 2) * t))
      MeasureTheory.volume (-(1 : ℝ) / 2) (1 / 2) :=
    (Real.continuous_cos.comp (continuous_const.mul continuous_id)).intervalIntegrable _ _
  have hint2 : IntervalIntegrable (fun t => Real.cos ((2 * Real.pi * x + Real.sqrt 2) * t))
      MeasureTheory.volume (-(1 : ℝ) / 2) (1 / 2) :=
    (Real.continuous_cos.comp (continuous_const.mul continuous_id)).intervalIntegrable _ _
  rw [intervalIntegral.integral_div, intervalIntegral.integral_add hint1 hint2,
    integral_cos_mul, integral_cos_mul]
  have hsq : Real.sqrt 2 / 2 = (Real.sqrt 2)⁻¹ := by
    have hne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    have hm : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    apply (div_eq_iff (by norm_num : (2 : ℝ) ≠ 0)).mpr
    calc
      Real.sqrt 2 = ((Real.sqrt 2)⁻¹ * Real.sqrt 2) * Real.sqrt 2 := by
        rw [inv_mul_cancel₀ hne, one_mul]
      _ = (Real.sqrt 2)⁻¹ * (Real.sqrt 2 * Real.sqrt 2) := mul_assoc _ _ _
      _ = (Real.sqrt 2)⁻¹ * 2 := by rw [hm]
  have harg1 : (2 * Real.pi * x - Real.sqrt 2) / 2 = Real.pi * x - (Real.sqrt 2)⁻¹ := by
    linarith [hsq]
  have harg2 : (2 * Real.pi * x + Real.sqrt 2) / 2 = Real.pi * x + (Real.sqrt 2)⁻¹ := by
    linarith [hsq]
  rw [harg1, harg2]

private lemma kernel_eval_zero :
    (∫ t in (-(1 : ℝ) / 2)..(1 / 2),
        Real.cos (Real.sqrt 2 * t) * Real.cos (2 * Real.pi * 0 * t)) =
      Real.sinc (Real.sqrt 2)⁻¹ := by
  rw [kernel_eval 0]
  simp only [mul_zero, zero_sub, zero_add, Real.sinc_neg]
  ring

end OMA.RiemannZetaSimpleKernelH1

theorem OMA.solution :
    OMA.R_riemannZeta_simple_prop_lt_R1_H1_R1_H2_R1.H1 := by
  intro x
  dsimp only
  rw [OMA.RiemannZetaSimpleKernelH1.kernel_eval x,
    OMA.RiemannZetaSimpleKernelH1.kernel_eval_zero, div_div]
