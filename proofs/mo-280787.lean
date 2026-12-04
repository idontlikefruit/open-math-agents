import OMAStatements.S_mo_280787
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_280787.main := by
  intro m₁ m₂ u v
  constructor
  · let c := Real.hasDerivAt_cos 0
    let s := Real.hasDerivAt_sin 0
    have ha := (c.const_mul u).fun_add (s.const_mul v)
    have hb := (s.const_mul (-u)).fun_add (c.const_mul v)
    apply ((((ha.fun_pow 2).const_mul m₁).fun_add ((hb.fun_pow 2).const_mul m₂)).div_const 2).congr_deriv
    simp
    ring
  · simp [mul_ne_zero_iff, sub_ne_zero, and_assoc]
