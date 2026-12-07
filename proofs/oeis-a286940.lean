import OMAStatements.S_oeis_a286940

-- Problem: A286940 (no term in the window 9 ≤ n < 76 equals 2)
-- Credit: @dashu-code

set_option maxRecDepth 100000 in
theorem OMA.solution : type_of% @OMA.S_oeis_a286940.main := by
  decide
