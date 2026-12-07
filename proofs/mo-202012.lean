import OMAStatements.S_mo_202012
import Mathlib

/-!
Proof of mo-202012:
Algebraic rearrangement of the sieve inequality on `[2, 3)` using positivity of `Real.log 2`
and `Real.log 3`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_202012.main := by
  intro K h
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hmul : 2 * Real.log 2 < Real.log 3 * (1 + K / Real.log 2) := by
    calc 2 * Real.log 2
        < (Real.log 3 / Real.log 2 * (1 + K / Real.log 2)) * Real.log 2 :=
          mul_lt_mul_of_pos_right h h2
      _ = Real.log 3 * (1 + K / Real.log 2) := by field_simp
  have hmul2 : 2 * (Real.log 2) ^ 2 < Real.log 3 * (Real.log 2 + K) := by
    calc 2 * (Real.log 2) ^ 2
        = (2 * Real.log 2) * Real.log 2 := by ring
      _ < (Real.log 3 * (1 + K / Real.log 2)) * Real.log 2 :=
          mul_lt_mul_of_pos_right hmul h2
      _ = Real.log 3 * (Real.log 2 + K) := by field_simp
  have hdiv : 2 * (Real.log 2) ^ 2 / Real.log 3 < Real.log 2 + K :=
    (div_lt_iff₀ h3).mpr (by linarith)
  linarith
