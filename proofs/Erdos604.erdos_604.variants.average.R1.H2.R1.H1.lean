import OMAReductions.R_Erdos604_erdos_604_variants_average_R1_H2_R1

open Finset Erdos604 Filter
open scoped EuclideanGeometry Classical

theorem OMA.solution :
    OMA.R_Erdos604_erdos_604_variants_average_R1_H2_R1.H1 := by
  rintro ⟨K, N, hK, hN, hbound⟩
  have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (by omega : 0 < K)
  refine ⟨Real.sqrt (K : ℝ), Real.sqrt_pos.mpr hK_pos,
    eventually_atTop.mpr ⟨max N 2, fun n hn A hAcard hM1 hM2 => ?_⟩⟩
  have hnN : N ≤ n := le_trans (le_max_left _ _) hn
  have hn2 : 2 ≤ n := le_trans (le_max_right _ _) hn
  have hlogn_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
  set M : ℕ := A.offDiag.sup fun p => (A.filter fun x => dist p.2 x = dist p.1 x).card
  have hM2_sq : (M : ℝ) ^ 2 * Real.log (n : ℝ) < (n : ℝ) ^ 2 := by
    have hsq : ((M : ℝ) * (Real.log (n : ℝ)).sqrt) ^ 2 < (n : ℝ) ^ 2 :=
      pow_lt_pow_left₀ hM2 (mul_nonneg (Nat.cast_nonneg M) (Real.sqrt_nonneg _)) (by norm_num)
    rwa [mul_pow, Real.sq_sqrt hlogn_nn] at hsq
  have hsq_le := hbound n hnN A hAcard hM1 hM2_sq
  have hsq2 : (n : ℝ) ^ 2 ≤
      (Real.sqrt (K : ℝ) * (Real.log (n : ℝ)).sqrt * ((A.sup (distinctDistancesFrom A) : ℕ) : ℝ)) ^ 2 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt hK_pos.le, Real.sq_sqrt hlogn_nn]
    exact hsq_le
  have hsqrt := Real.sqrt_le_sqrt hsq2
  rwa [Real.sqrt_sq (Nat.cast_nonneg n),
    Real.sqrt_sq (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) (Nat.cast_nonneg _))] at hsqrt
