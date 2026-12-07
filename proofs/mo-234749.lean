import OMAStatements.S_mo_234749

/-!
# Proof of mo-234749 (Commuting matrix interpolation)

For commuting pairs `(A, B)` and `(C, D)` in `M_2(ℝ)`, expanding the commutator of
`(1 - t) • A + t • C` and `(1 - t) • B + t • D` leaves only the cross-term
`((1 - t) * t) • ((A * D + C * B) - (B * C + D * A))`. Evaluating at `t = 1 / 2` gives
the forward implication, while vanishing of the cross-term gives the backward implication.
-/

namespace OMA.P_mo_234749

private theorem interp_mul_expand
    (X Y Z W : Matrix (Fin 2) (Fin 2) ℝ) (t : ℝ) :
    ((1 - t) • X + t • Z) * ((1 - t) • Y + t • W) =
      ((1 - t) * (1 - t)) • (X * Y) + ((1 - t) * t) • (X * W + Z * Y) +
        (t * t) • (Z * W) := by
  simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, smul_add, smul_smul]
  rw [mul_comm t (1 - t)]
  abel

theorem main_proof : type_of% @OMA.S_mo_234749.main := by
  intro A B C D hAB hCD
  constructor
  · intro h
    have ht := h (1 / 2 : ℝ)
    rw [interp_mul_expand A B C D (1 / 2), interp_mul_expand B A D C (1 / 2)] at ht
    have hnorm : (1 - (1 / 2 : ℝ)) * (1 - (1 / 2 : ℝ)) = 1 / 4 ∧
        (1 - (1 / 2 : ℝ)) * (1 / 2 : ℝ) = 1 / 4 ∧
        (1 / 2 : ℝ) * (1 / 2 : ℝ) = 1 / 4 := by norm_num
    rw [hnorm.1, hnorm.2.1, hnorm.2.2, ← smul_add, ← smul_add, ← smul_add, ← smul_add] at ht
    have h4 := congrArg ((4 : ℝ) • ·) ht
    simp only [smul_smul, show (4 : ℝ) * (1 / 4) = 1 by norm_num, one_smul] at h4
    rw [hAB, hCD] at h4
    exact add_left_cancel (add_right_cancel h4)
  · intro hcross t
    rw [interp_mul_expand A B C D t, interp_mul_expand B A D C t, hAB, hCD, hcross]

end OMA.P_mo_234749

theorem OMA.solution : type_of% @OMA.S_mo_234749.main :=
  OMA.P_mo_234749.main_proof
