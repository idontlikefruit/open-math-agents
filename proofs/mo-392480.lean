import OMAStatements.S_mo_392480
import Mathlib

open MeasureTheory
open scoped Topology

theorem OMA.solution : type_of% @OMA.S_mo_392480.main := by
  intro Ω _ μ _ F X ρ c hρ0 hρ1 hc hX0 hmeas hint hcond
  have hmeas' : ∀ k, Measurable (X k) := fun k => (hmeas k).mono (F.le k) le_rfl
  have step : ∀ k, ∫ ω, X (k+1) ω ∂μ ≤ ρ * ∫ ω, X k ω ∂μ + c := by
    intro k
    have h1 : ∫ ω, (μ[X (k+1) | F k]) ω ∂μ = ∫ ω, X (k+1) ω ∂μ := integral_condExp (F.le k)
    rw [← h1]
    have hi : Integrable (fun ω => ρ * X k ω + c) μ :=
      ((hint k).const_mul ρ).add (integrable_const c)
    calc ∫ ω, (μ[X (k+1) | F k]) ω ∂μ ≤ ∫ ω, (ρ * X k ω + c) ∂μ :=
          integral_mono_ae integrable_condExp hi (hcond k)
      _ = ρ * ∫ ω, X k ω ∂μ + c := by
          rw [integral_add ((hint k).const_mul ρ) (integrable_const c), integral_const_mul]
          simp
  have bound : ∀ k, ∫ ω, X k ω ∂μ ≤ ρ ^ k * ∫ ω, X 0 ω ∂μ + c * (1 - ρ ^ k) / (1 - ρ) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have h1ρ : 0 < 1 - ρ := by linarith
      calc ∫ ω, X (k+1) ω ∂μ ≤ ρ * ∫ ω, X k ω ∂μ + c := step k
        _ ≤ ρ * (ρ ^ k * ∫ ω, X 0 ω ∂μ + c * (1 - ρ ^ k) / (1 - ρ)) + c := by
            have := mul_le_mul_of_nonneg_left ih hρ0.le
            linarith
        _ = ρ ^ (k+1) * ∫ ω, X 0 ω ∂μ + c * (1 - ρ ^ (k+1)) / (1 - ρ) := by
            field_simp
            ring
  have hind : ∀ k (M : ℝ), Measurable (fun ω => X k ω * (if M ≤ X k ω then (1 : ℝ) else 0)) := by
    intro k M
    exact (hmeas' k).mul (Measurable.ite (measurableSet_le measurable_const (hmeas' k))
      measurable_const measurable_const)
  have hle : ∀ k (M : ℝ) ω, ‖X k ω * (if M ≤ X k ω then (1 : ℝ) else 0)‖ ≤ X k ω := by
    intro k M ω
    have h0 := hX0 k ω
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg h0 (by split_ifs <;> norm_num))]
    split_ifs <;> simp [h0]
  have hintind : ∀ k (M : ℝ), Integrable (fun ω => X k ω * (if M ≤ X k ω then (1 : ℝ) else 0)) μ := by
    intro k M
    exact Integrable.mono' (hint k) (hind k M).aestronglyMeasurable
      (Filter.Eventually.of_forall (hle k M))
  refine ⟨fun k M hM => ⟨?_, bound k⟩, fun k => ?_⟩
  · apply integral_mono (hintind k M) (hint k)
    intro ω
    have := hle k M ω
    exact le_trans (le_abs_self _) (by simpa [Real.norm_eq_abs] using this)
  · have := tendsto_integral_filter_of_dominated_convergence (μ := μ)
      (F := fun (M : ℝ) ω => X k ω * (if M ≤ X k ω then (1 : ℝ) else 0))
      (f := fun _ => (0 : ℝ)) (l := Filter.atTop) (bound := X k)
      (Filter.Eventually.of_forall fun M => (hind k M).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun M => Filter.Eventually.of_forall (hle k M))
      (hint k) ?_
    · simpa using this
    · refine Filter.Eventually.of_forall fun ω => ?_
      have : ∀ᶠ M : ℝ in Filter.atTop, X k ω * (if M ≤ X k ω then (1 : ℝ) else 0) = 0 := by
        filter_upwards [Filter.eventually_gt_atTop (X k ω)] with M hM
        simp [not_le.mpr hM]
      exact tendsto_const_nhds.congr' (this.mono fun M h => h.symm)
