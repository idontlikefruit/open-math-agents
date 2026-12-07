import OMAStatements.S_mo_368982

open MvPolynomial

theorem OMA.solution : type_of% @OMA.S_mo_368982.main := by
  intro p q r
  constructor
  · intro h m
    simpa only [coeff_add, coeff_pderiv, coeff_zero] using congrArg (coeff m) h
  · intro h
    apply MvPolynomial.ext
    intro m
    simpa only [coeff_add, coeff_pderiv, coeff_zero] using h m
