import OMAStatements.S_mo_302691

open Complex

theorem OMA.solution : type_of% @OMA.S_mo_302691.main := by
  rintro G _ δ hpos ⟨g0, hg0⟩
  have hL : Real.log (δ g0) ≠ 0 := Real.log_ne_zero_of_pos_of_ne_one (hpos g0) hg0
  let D : G →* ℂ :=
    { toFun := fun g => exp (((Real.pi / Real.log (δ g0) * Real.log (δ g) : ℝ) : ℂ) * I)
      map_one' := by simp
      map_mul' := by
        intro a b
        simp only [map_mul]
        rw [Real.log_mul (hpos a).ne' (hpos b).ne', ← exp_add]
        congr 1
        push_cast
        ring }
  refine ⟨D, g0, ?_⟩
  show exp (((Real.pi / Real.log (δ g0) * Real.log (δ g0) : ℝ) : ℂ) * I) = -1
  rw [div_mul_cancel₀ _ hL]
  exact exp_pi_mul_I
