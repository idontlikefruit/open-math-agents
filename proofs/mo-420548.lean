import OMAStatements.S_mo_420548

/-!
Proof of `mo-420548`: finite verification of the degree-7 monodromy permutations
and their realization by invertible `3 × 3` matrices over `ZMod 2`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_420548.main := by
  intros; first | decide +kernel | (interval_cases n <;> decide +kernel) | (interval_cases k <;> decide +kernel) | (interval_cases N <;> decide +kernel)
