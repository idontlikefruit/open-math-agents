import OMAStatements.S_mo_268138

/-!
Proof of `OMA.S_mo_268138.main`:
By induction on `n` using the standard central binomial recurrence
`(n + 1) * Nat.centralBinom (n + 1) = 2 * (2 * n + 1) * Nat.centralBinom n`,
any sequence `a : ℕ → ℚ` satisfying `a 0 = 1` and
`a (n + 1) = (2 * (2 * n + 1) / (n + 1)) * a n` equals `(Nat.centralBinom n : ℚ)`
and hence takes integer values for all `n : ℕ`.
-/

/-- Solution to `OMA.S_mo_268138.main`. -/
theorem OMA.solution : type_of% @OMA.S_mo_268138.main := by
  intro a h0 hrec
  have ha : ∀ n : ℕ, a n = (Nat.centralBinom n : ℚ) := by
    intro n
    induction n with
    | zero =>
      simp [h0]
    | succ k ih =>
      have hrat : ((k : ℚ) + 1) * (Nat.centralBinom (k + 1) : ℚ) =
          2 * (2 * (k : ℚ) + 1) * (Nat.centralBinom k : ℚ) := by
        exact_mod_cast Nat.succ_mul_centralBinom_succ k
      have hk_ne : ((k : ℚ) + 1) ≠ 0 := by positivity
      rw [hrec k, ih]
      calc
        2 * (2 * (k : ℚ) + 1) / ((k : ℚ) + 1) * (Nat.centralBinom k : ℚ)
          = (2 * (2 * (k : ℚ) + 1) * (Nat.centralBinom k : ℚ)) / ((k : ℚ) + 1) := by ring
        _ = (((k : ℚ) + 1) * (Nat.centralBinom (k + 1) : ℚ)) / ((k : ℚ) + 1) := by rw [hrat]
        _ = (Nat.centralBinom (k + 1) : ℚ) := by field_simp [hk_ne]
  refine ⟨ha, fun n => ⟨(Nat.centralBinom n : ℤ), ?_⟩⟩
  rw [ha n]
  simp
