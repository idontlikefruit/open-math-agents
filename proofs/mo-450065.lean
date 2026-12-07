import OMAStatements.S_mo_450065
theorem OMA.solution : type_of% @OMA.S_mo_450065.main := by
  intro X
  refine ⟨by simp [X], by simp [X]; norm_num, ?_⟩
  intro t ht
  have h0 : max (t-1) 0 = 0 := by
    apply max_eq_right
    linarith [ht.2]
  have hX0 : X 0 = 1/2 := by simp [X]
  rw [h0, hX0]
  refine ⟨rfl, ?_⟩
  have h := ((hasDerivAt_id' t).const_mul (9/4:ℝ)).const_sub (1/2:ℝ)
  have e : (1/2:ℝ) * (1 - 1/2) * (-9) = -((9/4:ℝ) * 1) := by norm_num
  rw [e]
  exact h
