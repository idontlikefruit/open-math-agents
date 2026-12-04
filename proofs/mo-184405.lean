import OMAStatements.S_mo_184405
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_184405.main := by
  refine ⟨0, 0, 0, 1, 1, 1, 1, by norm_num, by norm_num, ?_,
    fun ε _ => ε⁻¹, fun ε _ => ε⁻¹, ?_, ?_⟩
  · intro x
    simp
  · intro ε hε
    simp [contDiff_const, hε.ne']
  · intro M δ hδ
    let K := |M| + δ⁻¹ + 1
    have hK : 0 < K := by dsimp [K]; positivity
    refine ⟨K⁻¹, inv_pos.mpr hK, ?_, ?_, ?_⟩
    · apply (inv_lt_comm₀ hK hδ).2
      dsimp [K]
      linarith [abs_nonneg M]
    all_goals
      simp only [inv_inv, intervalIntegral.integral_const, sub_zero, one_smul]
      dsimp [K]
      nlinarith [sq_nonneg (|M| + δ⁻¹), le_abs_self M, abs_nonneg M, inv_pos.mpr hδ]
