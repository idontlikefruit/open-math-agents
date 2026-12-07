import OMAStatements.S_mo_355437
theorem OMA.solution : type_of% @OMA.S_mo_355437.main := by
  intro Ω _ μ X m h n hh hn
  have hn0 : 0 < n := hh.trans hn
  refine ⟨?_, MeasureTheory.integral_nonneg (fun ω => sq_nonneg _)⟩
  have : Real.log (h/n) < 0 := Real.log_neg (div_pos hh hn0) ((div_lt_one hn0).2 hn)
  exact mul_neg_of_pos_of_neg hh this
