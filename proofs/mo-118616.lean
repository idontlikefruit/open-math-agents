import OMAStatements.S_mo_118616
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_118616.main := by
  intro G _ f h g
  have h2 : (fun x : G => ‖f (g⁻¹ * x) - f x‖ ^ 2) = (fun x : G => ‖f (x * g⁻¹) - f x‖ ^ 2) := by
    funext x
    rw [mul_comm]
  rw [h2]
  exact h g⁻¹
