import OMAStatements.S_mo_250304
import Mathlib

/-!
# Proof of mo-250304

For two orthonormal `k`-frames `u, v : Fin k → E` in a real inner product space `E`,
expanding `0 ≤ ‖v j - ∑ i, ⟪u i, v j⟫_ℝ • u i‖ ^ 2` via orthonormality of `u` gives
`∑ i : Fin k, ‖⟪u i, v j⟫_ℝ‖ ^ 2 ≤ ‖v j‖ ^ 2 = 1` for each `j : Fin k`.
Summing over `j : Fin k` yields `∑ j : Fin k, ∑ i : Fin k, ‖⟪u i, v j⟫_ℝ‖ ^ 2 ≤ k`.
-/

open scoped InnerProductSpace

theorem OMA.solution : type_of% @OMA.S_mo_250304.main := by
  intro E _ _ k u v hu hv
  calc
    ∑ j : Fin k, ∑ i : Fin k, ‖⟪u i, v j⟫_ℝ‖ ^ 2
      ≤ ∑ _j : Fin k, (1 : ℝ) := by
          refine Finset.sum_le_sum fun j _ => ?_
          let c : Fin k → ℝ := fun i => ⟪u i, v j⟫_ℝ
          let w : E := ∑ i : Fin k, c i • u i
          have hwv : ⟪w, v j⟫_ℝ = ∑ i : Fin k, c i ^ 2 := by
            simp only [w, sum_inner, real_inner_smul_left, c]
            refine Finset.sum_congr rfl fun i _ => by ring
          have hvw : ⟪v j, w⟫_ℝ = ∑ i : Fin k, c i ^ 2 := by
            rw [real_inner_comm, hwv]
          have hww : ⟪w, w⟫_ℝ = ∑ i : Fin k, c i ^ 2 := by
            simp only [w, sum_inner, inner_sum, real_inner_smul_left, real_inner_smul_right]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.sum_eq_single i]
            · rw [real_inner_self_eq_norm_sq, hu.1 i]
              ring
            · intro i' _ hne
              rw [hu.2 hne, mul_zero, mul_zero]
            · intro hmem
              exact False.elim (hmem (Finset.mem_univ i))
          have hvv : ⟪v j, v j⟫_ℝ = 1 := by
            rw [real_inner_self_eq_norm_sq, hv.1 j, one_pow]
          have hsq : 0 ≤ ‖v j - w‖ ^ 2 := sq_nonneg _
          rw [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right, inner_sub_right,
            hvv, hvw, hwv, hww] at hsq
          have hnorm : (∑ i : Fin k, ‖⟪u i, v j⟫_ℝ‖ ^ 2) = ∑ i : Fin k, c i ^ 2 := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Real.norm_eq_abs, sq_abs]
          rw [hnorm]
          linarith
    _ = k := by simp
