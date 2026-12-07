import OMAReductions.R_Erdos87_erdos_87_parts_i_R1_H2_R1

open SimpleGraph Filter Finset

theorem OMA.solution :
    OMA.R_Erdos87_erdos_87_parts_i_R1_H2_R1.H1 := by
  intro hcore ε hε0 hε1
  obtain ⟨m0, hm0⟩ := exists_nat_gt (1 / ε)
  set m : ℕ := max m0 2
  have hm2 : 2 ≤ m := le_max_right _ _
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  obtain ⟨K, hK⟩ := hcore m hm2
  have h1m_le : 1 / (m : ℝ) ≤ ε := by
    rw [div_le_iff₀ hm_pos]
    have hm0' : 1 / ε < (m : ℝ) := lt_of_lt_of_le hm0 (by exact_mod_cast le_max_left m0 2)
    have := (div_lt_iff₀ hε0).mp hm0'
    linarith
  have hfrac : 1 - ε ≤ ((m - 1 : ℕ) : ℝ) / (m : ℝ) := by
    rw [Nat.cast_sub (by omega : 1 ≤ m)]
    push_cast
    have hEq : ((m : ℝ) - 1) / (m : ℝ) = 1 - 1 / (m : ℝ) := by
      field_simp [hm_pos.ne']
    linarith
  refine eventually_atTop.mpr ⟨K, fun k hk V _ G hchi hfree hcard => ?_⟩
  have hpow_le : (1 - ε) ^ k ≤ (((m - 1 : ℕ) : ℝ) / (m : ℝ)) ^ k :=
    pow_le_pow_left₀ (by linarith) hfrac k
  have hcard2 : (Fintype.card V : ℝ) ≤ (((m - 1 : ℕ) : ℝ) / (m : ℝ)) ^ k * (diagonalRamsey k : ℝ) :=
    le_trans hcard (mul_le_mul_of_nonneg_right hpow_le (Nat.cast_nonneg _))
  rw [div_pow] at hcard2
  have hmk_pos : (0 : ℝ) < (m : ℝ) ^ k := pow_pos hm_pos k
  have hnatR : (m : ℝ) ^ k * (Fintype.card V : ℝ) ≤ ((m - 1 : ℕ) : ℝ) ^ k * (diagonalRamsey k : ℝ) := by
    have h1 := mul_le_mul_of_nonneg_left hcard2 hmk_pos.le
    have hR : (m : ℝ) ^ k * (((m - 1 : ℕ) : ℝ) ^ k / (m : ℝ) ^ k * (diagonalRamsey k : ℝ)) =
        ((m - 1 : ℕ) : ℝ) ^ k * (diagonalRamsey k : ℝ) := by
      field_simp [hmk_pos.ne']
    linarith
  have hnat : m ^ k * Fintype.card V ≤ (m - 1) ^ k * diagonalRamsey k := by exact_mod_cast hnatR
  have hlt_nat := hK k hk V G hchi hfree hnat
  have hltR : ((m - 1 : ℕ) : ℝ) ^ k * (diagonalRamsey k : ℝ) <
      (m : ℝ) ^ k * (diagonalGraphRamsey G : ℝ) := by exact_mod_cast hlt_nat
  have hdiv := div_lt_div_of_pos_right hltR hmk_pos
  rw [mul_div_cancel_left₀ _ hmk_pos.ne'] at hdiv
  have hL : ((m - 1 : ℕ) : ℝ) ^ k * (diagonalRamsey k : ℝ) / (m : ℝ) ^ k =
      (((m - 1 : ℕ) : ℝ) / (m : ℝ)) ^ k * (diagonalRamsey k : ℝ) := by
    rw [div_pow]; ring
  rw [hL] at hdiv
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right hpow_le (Nat.cast_nonneg _)) hdiv
