import OMAStatements.S_mo_471803
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_471803.main := by
  refine ⟨fun x => 1 + |x|, ?_, fun x => by linarith [abs_nonneg x], ?_⟩
  · apply LipschitzWith.of_dist_le_mul
    intro x y
    simp only [Real.dist_eq, NNReal.coe_one, one_mul]
    rw [show 1 + |x| - (1 + |y|) = |x| - |y| by ring]
    exact abs_abs_sub_abs_le_abs_sub x y
  · rintro ⟨m, p, hm, hp, h⟩
    have hne : ∀ x, m x * p x ≠ 0 := fun x hx => by
      have := h x; rw [hx] at this; simp at this
    have hd : DifferentiableAt ℝ (fun x => 2 / (m x * p x)) 0 :=
      (differentiableAt_const 2).div ((hm.mul hp).differentiable (by simp) 0) (hne 0)
    have heq : (fun x : ℝ => 1 + |x|) = fun x => Real.sqrt (2 / (m x * p x)) := by
      funext x
      have hx := h x
      have : 2 / (m x * p x) = (1 + |x|) ^ 2 := by
        rw [div_eq_iff (hne x)]; linarith
      rw [this, Real.sqrt_sq (by linarith [abs_nonneg x])]
    have hsd : DifferentiableAt ℝ (fun x => Real.sqrt (2 / (m x * p x))) 0 :=
      hd.sqrt (div_ne_zero two_ne_zero (hne 0))
    rw [← heq] at hsd
    have habs : DifferentiableAt ℝ (fun x : ℝ => |x|) 0 := by
      have := hsd.sub_const 1
      simpa using this
    exact not_differentiableAt_abs_zero habs
