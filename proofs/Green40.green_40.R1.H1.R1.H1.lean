import OMAReductions.R_Green40_green_40_R1_H1_R1

open Filter Topology
open scoped ENNReal

theorem OMA.solution :
    OMA.R_Green40_green_40_R1_H1_R1.H1 := by
  intro hcore
  rw [ENNReal.tendsto_nhds_top_iff_nat]
  intro M
  obtain ⟨R, hR⟩ := hcore (M + 1)
  rw [eventually_atTop]
  refine ⟨R, fun r hr => ?_⟩
  unfold Green40.f_tilde
  obtain ⟨N, hN⟩ := hR r hr
  have hevt : ∀ᶠ n in atTop, ((M + 1 : ℕ) : ℝ≥0∞) ≤ Green40.minDensityFinset n r := by
    rw [eventually_atTop]
    refine ⟨N, fun n hn => ?_⟩
    unfold Green40.minDensityFinset
    refine le_iInf₂ fun V hcov => ?_
    have h2ne0 : (2 ^ n : ℝ≥0∞) ≠ 0 := by positivity
    have h2netop : (2 ^ n : ℝ≥0∞) ≠ ⊤ := ENNReal.pow_ne_top ENNReal.ofNat_ne_top
    rw [ENNReal.le_div_iff_mul_le (Or.inl h2ne0) (Or.inl h2netop)]
    exact_mod_cast hN n hn V hcov
  have hle : ((M + 1 : ℕ) : ℝ≥0∞) ≤ liminf (fun n => Green40.minDensityFinset n r) atTop :=
    le_liminf_of_le (by isBoundedDefault) hevt
  exact lt_of_lt_of_le (by exact_mod_cast Nat.lt_succ_self M) hle
