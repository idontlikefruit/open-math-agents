import OMAStatements.S_mo_230618
import Mathlib

open scoped InnerProductSpace in
open OMA.S_mo_230618 in
theorem OMA.solution : type_of% @OMA.S_mo_230618.main := by
  intro E _ _ e
  refine ⟨?_, ?_, ?_⟩
  · unfold extension
    exact ((contDiff_const.mul (contDiff_const.add (contDiff_id.inner ℝ contDiff_id))).smul
      contDiff_const).sub ((contDiff_const.inner ℝ contDiff_id).smul contDiff_id)
  · intro x hx
    simp only [extension, hx]
    norm_num
  · intro x u v
    have h1 : HasFDerivAt (fun x : E => ⟪x, x⟫_ℝ) _ x := (hasFDerivAt_id x).inner ℝ (hasFDerivAt_id x)
    have h2 := ((h1.const_add 1).const_mul (1 / 2 : ℝ)).smul_const e
    have h3 := ((hasFDerivAt_const e x).inner ℝ (hasFDerivAt_id x)).smul (hasFDerivAt_id x)
    have h := h2.sub h3
    have hf : fderiv ℝ (extension e) x = _ := h.fderiv
    rw [hf]
    simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.add_apply,
      ContinuousLinearMap.smul_apply, ContinuousLinearMap.smulRight_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply, fderivInnerCLM_apply,
      ContinuousLinearMap.id_apply, ContinuousLinearMap.zero_apply, ContinuousLinearMap.coe_id',
      id, inner_sub_left, inner_sub_right, inner_add_left, inner_add_right, inner_smul_left,
      inner_smul_right, inner_zero_left, inner_zero_right, smul_eq_mul, RCLike.conj_to_real,
      zero_add, add_zero]
    rw [real_inner_comm u e, real_inner_comm v e, real_inner_comm u x, real_inner_comm v x,
      real_inner_comm x e]
    ring
