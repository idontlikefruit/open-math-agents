import OMAStatements.S_mo_262560
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_262560.main := by
  intro A B hA hB
  have hA0 : A ≠ 0 := by
    intro h
    rw [h, norm_zero] at hA
    exact zero_ne_one hA
  set θ : ℝ := Complex.arg (B / A) with hθ
  refine ⟨fun t => A * Complex.exp ((t * θ : ℝ) * Complex.I), by fun_prop, ?_, ?_, ?_⟩
  · simp
  · have h1 : ‖B / A‖ = 1 := by rw [norm_div, hA, hB, div_one]
    have h2 : Complex.exp ((θ : ℂ) * Complex.I) = B / A := by
      have := Complex.norm_mul_exp_arg_mul_I (B / A)
      rw [h1] at this
      simpa [hθ] using this
    simp only [one_mul]
    rw [h2]
    field_simp
  · intro t
    rw [norm_mul, hA, Complex.norm_exp_ofReal_mul_I, one_mul]
