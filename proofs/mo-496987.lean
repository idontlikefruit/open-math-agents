import OMAStatements.S_mo_496987
import Mathlib
open OMA.S_mo_496987 MeasureTheory
theorem OMA.solution : type_of% @OMA.S_mo_496987.main := by
  intro K δ hK hδ
  obtain ⟨r, hr, hr'⟩ := exists_between (lt_min hδ (inv_pos.2 hK))
  rw [lt_min_iff] at hr'
  refine ⟨r, hr, hr'.1, fun x => x * (x - r), by fun_prop, by simp, by simp, ?_⟩
  have hdd : deriv (deriv fun x : ℝ => x * (x - r)) = fun _ => 2 := by
    have : deriv (fun x : ℝ => x * (x - r)) = fun x => x - r + x := by ext; simp (disch := fun_prop) [deriv_mul]
    ext
    simp (disch := fun_prop) [this]
    norm_num
  have hp : 0 < secondNorm r fun x => x * (x - r) := by
    simp [secondNorm, hdd, hr.le, measureReal_def]
    positivity
  have := mul_lt_mul_of_pos_left hr'.2 hK
  rw [mul_inv_cancel₀ hK.ne'] at this
  simpa using mul_lt_mul_of_pos_right this hp
