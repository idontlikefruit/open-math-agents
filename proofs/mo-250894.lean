import OMAStatements.S_mo_250894
import Mathlib

/-!
# Proof for mo-250894: Uniform ellipticity does not control the full Sobolev norm on ℝ

Given any candidate constant `C > 0`, takes a smooth compactly supported bump function `φ` equal to
`1` on `[-1, 1]` and rescales it by `u x = φ (a * x)` for a sufficiently small `a > 0`. Then
`∫ u^2 = a⁻¹ * ∫ φ^2` while `∫ (u')^2 = a * ∫ (φ')^2`, violating the inequality for small `a`.
-/

open MeasureTheory
open scoped ContDiff ENat

/-- Proof of `OMA.S_mo_250894.main`. -/
theorem OMA.solution : type_of% @OMA.S_mo_250894.main := by
  rintro ⟨C, hC_pos, hC⟩
  let φ : ContDiffBump (0 : ℝ) := ⟨1, 2, zero_lt_one, one_lt_two⟩
  have hφ_cont : Continuous φ := φ.continuous
  have hφ_smooth : ContDiff ℝ ∞ φ := φ.contDiff
  have hφ_supp : HasCompactSupport φ := φ.hasCompactSupport
  have hφ_sq_supp : HasCompactSupport (fun y : ℝ => φ y ^ 2) :=
    HasCompactSupport.comp_left (g := fun t : ℝ => t ^ 2) hφ_supp (by norm_num)
  have hφ_sq_int : Integrable (fun y : ℝ => φ y ^ 2) :=
    (hφ_cont.pow 2).integrable_of_hasCompactSupport hφ_sq_supp
  let A : ℝ := ∫ y : ℝ, φ y ^ 2
  let B : ℝ := ∫ y : ℝ, deriv φ y ^ 2
  have hB_nonneg : 0 ≤ B := integral_nonneg fun y => sq_nonneg (deriv φ y)
  have hA_ge : (2 : ℝ) ≤ A := by
    let g : ℝ → ℝ := Set.indicator (Set.Icc (-1 : ℝ) 1) (fun _ => (1 : ℝ))
    have hg_int : Integrable g :=
      (integrable_indicator_iff measurableSet_Icc).mpr continuousOn_const.integrableOn_Icc
    have hle : ∀ y : ℝ, g y ≤ φ y ^ 2 := by
      intro y
      by_cases hy : y ∈ Set.Icc (-1 : ℝ) 1
      · have hy_ball : y ∈ Metric.closedBall (0 : ℝ) 1 := by
          rw [Metric.mem_closedBall, Real.dist_eq, sub_zero, abs_le]
          exact hy
        have h1 : φ y = 1 := φ.one_of_mem_closedBall hy_ball
        simp [g, hy, h1]
      · simp [g, hy, sq_nonneg]
    have hg_val : ∫ y : ℝ, g y = 2 := by
      rw [integral_indicator measurableSet_Icc, setIntegral_const, Measure.real_def,
        Real.volume_Icc, smul_eq_mul, mul_one, ENNReal.toReal_ofReal (by norm_num)]
      norm_num
    calc
      (2 : ℝ) = ∫ y : ℝ, g y := hg_val.symm
      _ ≤ ∫ y : ℝ, φ y ^ 2 := integral_mono hg_int hφ_sq_int hle
  have hA_pos : 0 < A := by linarith
  let a : ℝ := Real.sqrt (A / (2 * C * (B + 1)))
  have hdenom_pos : 0 < 2 * C * (B + 1) := by positivity
  have ha_pos : 0 < a := Real.sqrt_pos.mpr (div_pos hA_pos hdenom_pos)
  let u : ℝ → ℝ := fun x => φ (a * x)
  have hu_smooth : ContDiff ℝ ∞ u := hφ_smooth.comp (contDiff_const.mul contDiff_id)
  have hu_supp : HasCompactSupport u :=
    hφ_supp.comp_homeomorph (Homeomorph.mulLeft₀ a ha_pos.ne')
  have hderiv_u : ∀ x : ℝ, deriv u x = a * deriv φ (a * x) := by
    intro x
    have hφ_diff : DifferentiableAt ℝ φ (a * x) :=
      (hφ_smooth.differentiable (by simp)).differentiableAt
    have hlin : HasDerivAt (fun t : ℝ => a * t) (a * 1) x :=
      (hasDerivAt_id x).const_mul a
    have hcomp := (hφ_diff.hasDerivAt.comp x hlin).deriv
    change deriv u x = deriv φ (a * x) * (a * 1) at hcomp
    linarith
  have hsupp_bound : ∃ M : ℝ, 0 < M ∧ ∀ y : ℝ, M ≤ |y| → φ y = 0 ∧ deriv φ y = 0 := by
    obtain ⟨R, hR⟩ := hφ_supp.isCompact.isBounded.subset_closedBall (0 : ℝ)
    refine ⟨max R 1 + 1, by positivity, fun y hy => ?_⟩
    have hy_not_mem : y ∉ tsupport φ := by
      intro hmem
      have hball := hR hmem
      rw [Metric.mem_closedBall, Real.dist_eq, sub_zero] at hball
      linarith [le_max_left R 1]
    have hzero_nhds : φ =ᶠ[nhds y] 0 := by
      filter_upwards [(isClosed_tsupport (φ : ℝ → ℝ)).isOpen_compl.mem_nhds hy_not_mem] with z hz
      exact image_eq_zero_of_notMem_tsupport hz
    exact ⟨hzero_nhds.eq_of_nhds, hzero_nhds.deriv_eq.trans (by simp)⟩
  obtain ⟨M, hM_pos, hM_zero⟩ := hsupp_bound
  have hint_scale : ∀ (f : ℝ → ℝ), (∀ y : ℝ, M ≤ |y| → f y = 0) →
      ∫ x : ℝ, f (a * x) = a⁻¹ * ∫ y : ℝ, f y := by
    intro f hf_zero
    have hsupp_f : ∀ y ∉ Set.Ioc (-M) M, f y = 0 := by
      intro y hy
      apply hf_zero
      rw [Set.mem_Ioc, not_and_or, not_lt, not_le] at hy
      rcases hy with h | h
      · rw [abs_of_nonpos (by linarith)]; linarith
      · rw [abs_of_pos (by linarith)]; linarith
    have hsupp_fa : ∀ x ∉ Set.Ioc (-(M / a)) (M / a), f (a * x) = 0 := by
      intro x hx
      apply hf_zero
      rw [Set.mem_Ioc, not_and_or, not_lt, not_le] at hx
      rcases hx with h | h
      · have hax : a * x ≤ -M := by
          calc a * x ≤ a * (-(M / a)) := mul_le_mul_of_nonneg_left h ha_pos.le
            _ = -M := by field_simp [ha_pos.ne']
        rw [abs_of_nonpos (by linarith)]; linarith
      · have hax : M < a * x := by
          calc M = a * (M / a) := by field_simp [ha_pos.ne']
            _ < a * x := mul_lt_mul_of_pos_left h ha_pos
        rw [abs_of_pos (by linarith)]; linarith
    have hL : ∫ x : ℝ, f (a * x) = ∫ x in (-(M / a))..(M / a), f (a * x) := by
      rw [intervalIntegral.integral_of_le (by have := div_pos hM_pos ha_pos; linarith),
        setIntegral_eq_integral_of_forall_compl_eq_zero hsupp_fa]
    have hR : ∫ y : ℝ, f y = ∫ y in (-M)..M, f y := by
      rw [intervalIntegral.integral_of_le (by linarith),
        setIntegral_eq_integral_of_forall_compl_eq_zero hsupp_f]
    rw [hL, hR, intervalIntegral.integral_comp_mul_left f ha_pos.ne', smul_eq_mul]
    have heq1 : a * -(M / a) = -M := by field_simp [ha_pos.ne']
    have heq2 : a * (M / a) = M := by field_simp [ha_pos.ne']
    rw [heq1, heq2]
  have hu_sq_int : ∫ x : ℝ, u x ^ 2 = a⁻¹ * A := by
    have h1 : (fun x : ℝ => u x ^ 2) = fun x : ℝ => (fun y => φ y ^ 2) (a * x) := rfl
    rw [h1]
    exact hint_scale (fun y => φ y ^ 2) fun y hy => by rw [(hM_zero y hy).1]; norm_num
  have hdu_sq_int : ∫ x : ℝ, deriv u x ^ 2 = a * B := by
    have h1 : (fun x : ℝ => deriv u x ^ 2) =
        fun x : ℝ => a ^ 2 * (fun y => deriv φ y ^ 2) (a * x) := by
      funext x
      rw [hderiv_u x, mul_pow]
    rw [h1, integral_const_mul,
      hint_scale (fun y => deriv φ y ^ 2) fun y hy => by rw [(hM_zero y hy).2]; norm_num]
    have ha_ne : a ≠ 0 := ha_pos.ne'
    dsimp [B]
    field_simp [ha_ne]
  have hineq := hC u hu_smooth hu_supp
  rw [hu_sq_int, hdu_sq_int] at hineq
  have ha_sq : a ^ 2 = A / (2 * C * (B + 1)) := Real.sq_sqrt (div_pos hA_pos hdenom_pos).le
  have hu_pos : 0 ≤ a * B := mul_nonneg ha_pos.le hB_nonneg
  have hlt1 : a⁻¹ * A ≤ C * (a * B) := by linarith
  have hmul : A ≤ C * B * a ^ 2 := by
    have h := mul_le_mul_of_nonneg_right hlt1 ha_pos.le
    have ha_ne : a ≠ 0 := ha_pos.ne'
    calc
      A = a⁻¹ * A * a := by field_simp [ha_ne]
      _ ≤ C * (a * B) * a := h
      _ = C * B * a ^ 2 := by ring
  rw [ha_sq] at hmul
  have hcalc : C * B * (A / (2 * C * (B + 1))) = A * (B / (2 * (B + 1))) := by
    have hC_ne : C ≠ 0 := hC_pos.ne'
    have hB_ne : B + 1 ≠ 0 := by linarith
    field_simp [hC_ne, hB_ne]
  rw [hcalc] at hmul
  have hfrac : B / (2 * (B + 1)) < 1 := by
    rw [div_lt_one (by linarith)]
    linarith
  have hstrict : A * (B / (2 * (B + 1))) < A * 1 := mul_lt_mul_of_pos_left hfrac hA_pos
  linarith