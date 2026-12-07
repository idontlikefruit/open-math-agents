import OMAStatements.S_mo_337202

namespace OMA.P_mo_337202

/-- Shows there is no real linear isometry between the Lorentzian signature `(-1, 1)`
and Euclidean signature `(1, 1)` quadratic forms on `ℝ²`. -/
theorem solution_main : type_of% @OMA.S_mo_337202.main := by
  intro a b c d h1 h2 h3
  have hc : c ^ 2 = 1 + a ^ 2 := by linarith
  have hd : d ^ 2 = 1 + b ^ 2 := by linarith
  have hcd : c * d = a * b := by linarith
  have hsq : (c * d) ^ 2 = (a * b) ^ 2 := congrArg (· ^ 2) hcd
  nlinarith [sq_nonneg a, sq_nonneg b]

end OMA.P_mo_337202

theorem OMA.solution : type_of% @OMA.S_mo_337202.main :=
  OMA.P_mo_337202.solution_main
