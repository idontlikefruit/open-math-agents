import OMAStatements.S_mo_366629
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_366629.main := by
  intro x hx t
  set G : ℝ → ℝ := fun s => ∫ u in (0 : ℝ)..s, x u with hG
  have hGd : ∀ s, HasDerivAt G (x s) s := fun s =>
    intervalIntegral.integral_hasDerivAt_right (hx.intervalIntegrable _ _)
      hx.aestronglyMeasurable.stronglyMeasurableAtFilter hx.continuousAt
  have hid : ∀ s, HasDerivAt (fun s : ℝ => s) 1 s := fun s => hasDerivAt_id s
  have ibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul (a := 0) (b := t)
    (fun s _ => hGd s) (fun s _ => hid s) (hx.intervalIntegrable _ _)
    (continuous_const.intervalIntegrable _ _)
  simp only [mul_one] at ibp
  rw [ibp]
  have hG0 : G 0 = 0 := by simp [hG]
  rw [hG0, zero_mul, sub_zero]
  have e : (fun s => (t - s) * x s) = fun s => t * x s - x s * s := by funext s; ring
  rw [e, intervalIntegral.integral_sub ((hx.intervalIntegrable _ _).const_mul t)
    ((show Continuous (fun s => x s * s) by fun_prop).intervalIntegrable _ _), intervalIntegral.integral_const_mul]
  simp only [hG]
  ring
