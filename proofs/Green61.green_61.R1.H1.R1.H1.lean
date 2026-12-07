import OMAReductions.R_Green61_green_61_R1_H1_R1

open Filter Pointwise

theorem OMA.solution :
    OMA.R_Green61_green_61_R1_H1_R1.H1 := by
  intro hcore ε hε
  set k : ℕ := max 2 ⌈1 / ε⌉₊
  have hk2 : 2 ≤ k := le_max_left _ _
  have hk_pos : 0 < k := by omega
  have hk_posR : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk_pos
  have h1k_le : (1 : ℝ) / (k : ℝ) ≤ ε := by
    have hceil : 1 / ε ≤ (k : ℝ) := le_trans (Nat.le_ceil _) (by exact_mod_cast le_max_right 2 ⌈1 / ε⌉₊)
    rw [div_le_iff₀ hk_posR]
    have h1 := (div_le_iff₀ hε).mp hceil
    linarith
  obtain ⟨N, hN⟩ := hcore k hk2
  rw [eventually_atTop]
  refine ⟨max N 1, fun n hn A hA => ?_⟩
  have hn1 : 1 ≤ n := le_trans (le_max_right _ _) hn
  have hn1R : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
  have hnN : N ≤ n := le_trans (le_max_left _ _) hn
  have hbound : ((n : ℝ)) ^ (k - 1 : ℕ) ≤ (A.card : ℝ) ^ (k : ℕ) := by
    exact_mod_cast hN n hnN A hA
  have hbound' : ((n : ℝ)) ^ ((k - 1 : ℕ) : ℝ) ≤ ((A.card : ℝ)) ^ (k : ℝ) := by
    simpa [Real.rpow_natCast] using hbound
  have hnn_n : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
  have hnn_A : 0 ≤ (A.card : ℝ) := Nat.cast_nonneg A.card
  have hpow := Real.rpow_le_rpow (Real.rpow_nonneg hnn_n _) hbound' (by positivity : (0 : ℝ) ≤ 1 / (k : ℝ))
  rw [← Real.rpow_mul hnn_n, ← Real.rpow_mul hnn_A, mul_one_div_cancel hk_posR.ne', Real.rpow_one] at hpow
  have hexp : 1 - ε ≤ ((k - 1 : ℕ) : ℝ) * (1 / (k : ℝ)) := by
    have hkm1 : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by exact_mod_cast Nat.cast_sub (by omega : 1 ≤ k)
    rw [hkm1]
    have hsimp : ((k : ℝ) - 1) * (1 / (k : ℝ)) = 1 - 1 / (k : ℝ) := by
      field_simp [hk_posR.ne']
    linarith
  exact le_trans (Real.rpow_le_rpow_of_exponent_le hn1R hexp) hpow
