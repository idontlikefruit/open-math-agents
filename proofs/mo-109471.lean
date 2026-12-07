import OMAStatements.S_mo_109471

theorem OMA.solution : type_of% @OMA.S_mo_109471.main := by
  intro H _ _ b x c hb
  have hbn : ‖b‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hb)
  have h1 : inner ℝ b ((c / ‖b‖ ^ 2) • b) = c := by
    rw [inner_smul_right, real_inner_self_eq_norm_sq, div_mul_cancel₀ _ hbn]
  refine ⟨h1, fun hx => ?_⟩
  have horth : inner ℝ ((c / ‖b‖ ^ 2) • b) (x - (c / ‖b‖ ^ 2) • b) = 0 := by
    rw [inner_smul_left, inner_sub_right, hx, h1, sub_self, mul_zero]
  have hsq : ‖x‖ ^ 2 = ‖(c / ‖b‖ ^ 2) • b‖ ^ 2 + 2 * inner ℝ ((c / ‖b‖ ^ 2) • b) (x - (c / ‖b‖ ^ 2) • b) +
      ‖x - (c / ‖b‖ ^ 2) • b‖ ^ 2 := by
    conv_lhs => rw [← add_sub_cancel ((c / ‖b‖ ^ 2) • b) x]
    rw [norm_add_sq_real]
  rw [horth] at hsq
  linarith
