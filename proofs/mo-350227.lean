import OMAStatements.S_mo_350227

theorem OMA.solution : type_of% @OMA.S_mo_350227.main := by
  intro E _ _ _ M m _ _ _
  refine ⟨0, le_refl 0, ?_⟩
  intro x _ y _ nx ny _ _
  simp only [zero_mul]
  exact norm_nonneg _
