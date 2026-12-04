import OMAStatements.S_mo_210619

/-!
Proof of `mo-210619`: affine parametrization of the feasible line segment
`{(3/10 + t, 7/10 - 2t, t) | 0 ≤ t ≤ 7/20}`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_210619.main := by
  intro x y z
  constructor
  · rintro ⟨_, _, hz, _, _⟩
    refine ⟨z, hz, ?_, ?_, ?_, rfl⟩ <;> linarith
  · rintro ⟨t, ht, _, rfl, rfl, rfl⟩
    refine ⟨?_, ?_, ht, ?_, ?_⟩ <;> linarith
