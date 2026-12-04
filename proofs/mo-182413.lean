import OMAStatements.S_mo_182413

open MvPolynomial

theorem OMA.solution : type_of% @OMA.S_mo_182413.main := by
  intro n
  refine ⟨(X 0 ^ 2 - X 1 ^ 2) ^ n, ?_, ?_⟩
  · rw [Nat.mul_comm 2 n]
    apply (totalDegree_pow _ _).trans (Nat.mul_le_mul_left n ?_)
    apply (totalDegree_sub _ _).trans
    simp [totalDegree_X_pow]
  · have rootPower : Real.sqrt ((2 : ℝ) ^ n) = Real.sqrt 2 ^ n := by
      rw [Real.sqrt_eq_iff_eq_sq (by positivity) (by positivity), pow_right_comm,
        Real.sq_sqrt (by norm_num)]
    simp only [map_pow, map_sub, aeval_X, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [← Real.cos_two_mul', show 2 * (Real.pi / 8) = Real.pi / 4 by ring,
      Real.cos_pi_div_four, Real.sqrt_div_self', div_pow, one_pow, rootPower]
