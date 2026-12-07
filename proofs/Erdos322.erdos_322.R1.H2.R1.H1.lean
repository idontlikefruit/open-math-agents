import OMAReductions.R_Erdos322_erdos_322_R1_H2_R1

open Erdos322

theorem OMA.solution :
    OMA.R_Erdos322_erdos_322_R1_H2_R1.H1 := by
  intro hcore k hk
  obtain ⟨m, hm1, hN⟩ := hcore k hk
  have hm_posR : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  refine ⟨1 / (m : ℝ), one_div_pos.mpr hm_posR, ?_⟩
  rw [Set.infinite_iff_exists_gt]
  intro N
  obtain ⟨n, hnN, hlt⟩ := hN (N + 1)
  refine ⟨n, ?_, by omega⟩
  rw [Set.mem_setOf_eq]
  have hltR : (n : ℝ) < (representationCount k n : ℝ) ^ (m : ℝ) := by
    rw [Real.rpow_natCast]
    exact_mod_cast hlt
  have hpow := Real.rpow_lt_rpow (Nat.cast_nonneg n) hltR (one_div_pos.mpr hm_posR)
  rw [← Real.rpow_mul (Nat.cast_nonneg _) (m : ℝ) (1 / (m : ℝ)),
    mul_one_div_cancel hm_posR.ne', Real.rpow_one] at hpow
  exact hpow
