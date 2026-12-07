import OMAStatements.S_mo_239319
import Mathlib

/-!
With g(t) = exp(-t^2/2) we have g' = -t g and g'' = (t^2 - 1) g. Each second partial derivative of
F = g(x) g(y) g(z) is (coordinate^2 - 1) F, so the Laplacian is (x^2 + y^2 + z^2 - 3) F.
-/

theorem OMA.solution : type_of% @OMA.S_mo_239319.main := by
  intro x y z
  have hg1 : ∀ t, HasDerivAt OMA.S_mo_239319.g (-t * OMA.S_mo_239319.g t) t := by
    intro t
    have h := ((hasDerivAt_pow 2 t).div_const 2).neg.exp
    refine h.congr_deriv ?_
    have h2 : -((2 : ℕ) * t ^ (2 - 1) / 2 : ℝ) = -t := by norm_num
    rw [h2, mul_comm]
    rfl
  have hg2 : ∀ t, HasDerivAt (fun s => -s * OMA.S_mo_239319.g s)
      ((t ^ 2 - 1) * OMA.S_mo_239319.g t) t := by
    intro t
    refine ((hasDerivAt_id' t).neg.mul (hg1 t)).congr_deriv ?_
    simp only [Pi.neg_apply]
    ring
  have d1 : deriv (fun t => OMA.S_mo_239319.F t y z) = fun t =>
      -t * OMA.S_mo_239319.g t * OMA.S_mo_239319.g y * OMA.S_mo_239319.g z := by
    funext t
    exact (((hg1 t).mul_const _).mul_const _).deriv
  have e1 : deriv (fun t =>
      -t * OMA.S_mo_239319.g t * OMA.S_mo_239319.g y * OMA.S_mo_239319.g z) x =
      (x ^ 2 - 1) * OMA.S_mo_239319.g x * OMA.S_mo_239319.g y * OMA.S_mo_239319.g z :=
    (((hg2 x).mul_const _).mul_const _).deriv
  have d2 : deriv (fun t => OMA.S_mo_239319.F x t z) = fun t =>
      OMA.S_mo_239319.g x * (-t * OMA.S_mo_239319.g t) * OMA.S_mo_239319.g z := by
    funext t
    exact (((hg1 t).const_mul _).mul_const _).deriv
  have e2 : deriv (fun t =>
      OMA.S_mo_239319.g x * (-t * OMA.S_mo_239319.g t) * OMA.S_mo_239319.g z) y =
      OMA.S_mo_239319.g x * ((y ^ 2 - 1) * OMA.S_mo_239319.g y) * OMA.S_mo_239319.g z :=
    (((hg2 y).const_mul _).mul_const _).deriv
  have d3 : deriv (fun t => OMA.S_mo_239319.F x y t) = fun t =>
      OMA.S_mo_239319.g x * OMA.S_mo_239319.g y * (-t * OMA.S_mo_239319.g t) := by
    funext t
    exact ((hg1 t).const_mul _).deriv
  have e3 : deriv (fun t =>
      OMA.S_mo_239319.g x * OMA.S_mo_239319.g y * (-t * OMA.S_mo_239319.g t)) z =
      OMA.S_mo_239319.g x * OMA.S_mo_239319.g y * ((z ^ 2 - 1) * OMA.S_mo_239319.g z) :=
    ((hg2 z).const_mul _).deriv
  rw [d1, d2, d3, e1, e2, e3]
  unfold OMA.S_mo_239319.F
  ring
