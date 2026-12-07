import OMAStatements.S_mo_69588

theorem OMA.solution : type_of% @OMA.S_mo_69588.main := by
  intro J x hJ
  constructor
  · intro h
    rcases lt_trichotomy x 0 with hx | rfl | hx
    · have harc : Real.arctan x < 0 := by
        rw [← Real.arctan_zero]
        exact Real.arctan_strictMono hx
      have hmul : 0 ≤ J * Real.arctan x := mul_nonneg_of_nonpos_of_nonpos hJ harc.le
      linarith
    · rfl
    · have harc : 0 < Real.arctan x := by
        rw [← Real.arctan_zero]
        exact Real.arctan_strictMono hx
      have hmul : J * Real.arctan x ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hJ harc.le
      linarith
  · rintro rfl; simp
