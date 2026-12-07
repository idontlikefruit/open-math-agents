import OMAStatements.S_mo_64159

theorem OMA.solution : type_of% @OMA.S_mo_64159.main := by
  intro x y hf hg
  have hx : x = 1 := sub_eq_zero.mp hg
  subst x
  have hy2 : y ^ 2 = 0 := by linear_combination hf
  have hy : y = 0 := (mul_eq_zero.mp (show y * y = 0 by simpa only [pow_two] using hy2)).elim id id
  simp [hy]
