import OMAStatements.S_mo_203822
import Mathlib

/-!
# Proof for MO 203822 (Solution characterization at `p = 1`)

Since `(1 : ℕ) - 1 = 0`, the `0`-th power in the integrand collapses to `1` identically, reducing
the integral to `∫ x in (0 : ℝ)..1, x = 1 / 2`. Thus `σ ^ 2 = 1 / 2 ↔ σ = √2 / 2 ∨ σ = -√2 / 2`.
-/

/-- Proof of `OMA.S_mo_203822.main`. -/
theorem OMA.solution : type_of% @OMA.S_mo_203822.main := by
  intro E B R σ _ _
  have hint :
      (∫ x in (0 : ℝ)..1,
        (((1 / 2 : ℝ) * E ((x + B) / (Real.sqrt (2 * (R - 1)) * σ)) +
          (1 / 2 : ℝ) * E ((x - B) / (Real.sqrt (2 * (R - 1)) * σ))) ^ ((1 : ℕ) - 1)) * x) =
        1 / 2 := by
    have hfun :
        (fun x : ℝ =>
          (((1 / 2 : ℝ) * E ((x + B) / (Real.sqrt (2 * (R - 1)) * σ)) +
            (1 / 2 : ℝ) * E ((x - B) / (Real.sqrt (2 * (R - 1)) * σ))) ^ ((1 : ℕ) - 1)) * x) =
          fun x => x := by
      ext x
      simp
    rw [hfun, integral_id]
    norm_num
  rw [hint]
  have hhalf : (1 / 2 : ℝ) = (Real.sqrt 2 / 2) ^ 2 := by
    rw [div_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  rw [hhalf, sq_eq_sq_iff_eq_or_eq_neg]
  simp [neg_div]
