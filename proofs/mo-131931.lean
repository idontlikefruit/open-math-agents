import OMAStatements.S_mo_131931

theorem OMA.solution : type_of% @OMA.S_mo_131931.main := by
  set x := Real.sqrt (540 ^ 2 + 360 ^ 2)
  have l : 648.99922958 < x := Real.lt_sqrt_of_sq_lt (by norm_num)
  have u : x < 648.99922959 := (Real.sqrt_lt' (by norm_num)).2 (by norm_num)
  refine ⟨by norm_num, by linarith, by linarith, ?_, ?_⟩ <;>
    rw [abs_lt] <;> constructor <;> linarith
