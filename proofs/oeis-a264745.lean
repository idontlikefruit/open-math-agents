import OMAStatements.S_oeis_a264745

open PowerSeries (C X coeff coeff_C_mul coeff_X_pow coeff_mk coeff_mul_C coeff_mul_X_pow' mk)

open OMA.S_oeis_a264745 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a264745.main) := by
  intro h
  have h1 := h 1 le_rfl
  have hA1 : A 1 1 = 1 := by decide
  have hA2 : A 1 2 = 3 := by decide
  have hc : A001566 1 = 7 := by decide
  have eL : X * mk (fun j => (A 1 (j + 1) : ℚ)) *
      (1 - C (A001566 1 : ℚ) * X + X ^ 2) =
      mk (fun j => (A 1 (j + 1) : ℚ)) * X ^ 1 -
        C (A001566 1 : ℚ) * (mk (fun j => (A 1 (j + 1) : ℚ)) * X ^ 2) +
        mk (fun j => (A 1 (j + 1) : ℚ)) * X ^ 3 := by ring
  have eR : X * (C (Nat.fib (2 ^ (1 - 1) + 1) : ℚ) -
      C (Nat.fib (2 ^ (1 - 1) - 1) : ℚ) * X) =
      X ^ 1 * C (Nat.fib (2 ^ (1 - 1) + 1) : ℚ) -
        X ^ 2 * C (Nat.fib (2 ^ (1 - 1) - 1) : ℚ) := by ring
  have h2 := congrArg (fun f : PowerSeries ℚ => coeff 2 f) (eL.symm.trans (h1.trans eR))
  simp only [map_add, map_sub, coeff_C_mul, coeff_mul_X_pow', coeff_mk, coeff_X_pow, coeff_mul_C] at h2
  norm_num [hA1, hA2, hc] at h2
