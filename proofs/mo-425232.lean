import OMAStatements.S_mo_425232
import Mathlib

-- Problem: Fundamental solutions for weighted laplace equation
-- Upstream: formal-conjectures statements/mo-425232.lean:0 (declaration OMA.S_mo_425232.main)
-- Credit: @shingokmg (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

theorem OMA.solution : type_of% @OMA.S_mo_425232.main := by
  intro n α c₁ c₂ r hr
  have hd : deriv (fun t : ℝ => c₁ * t ^ (2-n-α) + c₂) r = c₁ * ((2-n-α) * r ^ (2-n-α-1)) := by
    have := ((Real.hasDerivAt_rpow_const (p := 2-n-α) (Or.inl hr.ne')).const_mul c₁).add_const c₂
    exact this.deriv
  rw [hd]
  have hp : r ^ (n-1+α) * r ^ (2-n-α-1) = 1 := by
    rw [← Real.rpow_add hr, show n-1+α+(2-n-α-1) = (0:ℝ) by ring, Real.rpow_zero]
  calc r ^ (n-1+α) * (c₁ * ((2-n-α) * r ^ (2-n-α-1)))
      = c₁ * (2-n-α) * (r ^ (n-1+α) * r ^ (2-n-α-1)) := by ring
    _ = c₁ * (2-n-α) := by rw [hp, mul_one]

