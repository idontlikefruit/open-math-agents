import OMAStatements.S_mo_266152

theorem OMA.solution : type_of% @OMA.S_mo_266152.main := by
  intro a b ha hb
  have hsq : Real.sqrt (a ^ 2 + b ^ 2) ^ 2 = a ^ 2 + b ^ 2 := Real.sq_sqrt (by positivity)
  have h1 : b < Real.sqrt (a ^ 2 + b ^ 2) := by
    nlinarith [Real.sqrt_nonneg (a ^ 2 + b ^ 2)]
  have h2 : a < Real.sqrt (a ^ 2 + b ^ 2) := by
    nlinarith [Real.sqrt_nonneg (a ^ 2 + b ^ 2)]
  exact ⟨by linarith, by linarith⟩
