import OMAReductions.R_mo_83550_R1

open Filter

theorem OMA.solution :
    OMA.R_mo_83550_R1.H1 := by
  intro hcore
  rw [tendsto_atTop_atTop]
  intro C
  have hpi : (0 : ℝ) < Real.pi := Real.pi_pos
  obtain ⟨N, hN⟩ := hcore (max C 0 * (Real.pi / 2))
  refine ⟨N, fun n hn => ?_⟩
  set m : ℤ := round ((n : ℝ) / Real.pi)
  have hdist : |(n : ℝ) - (m : ℝ) * Real.pi| ≤ Real.pi / 2 := by
    have hr := abs_sub_round ((n : ℝ) / Real.pi)
    have hmul := mul_le_mul_of_nonneg_right hr (abs_nonneg Real.pi)
    rw [← abs_mul, sub_mul, div_mul_cancel₀ _ hpi.ne', abs_of_pos hpi] at hmul
    linarith
  have hsin_eq : |Real.sin (n : ℝ)| = Real.sin |(n : ℝ) - (m : ℝ) * Real.pi| := by
    have h1 : Real.sin (n : ℝ) = Real.sin (((n : ℝ) - (m : ℝ) * Real.pi) + (m : ℝ) * Real.pi) := by
      congr 1; ring
    rw [h1, Real.sin_add_int_mul_pi, abs_mul, abs_zpow, abs_neg, abs_one, one_zpow, one_mul]
    rcases le_total 0 ((n : ℝ) - (m : ℝ) * Real.pi) with hnn | hnp
    · rw [abs_of_nonneg hnn, abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi hnn (by
        have := abs_of_nonneg hnn; linarith))]
    · rw [abs_of_nonpos hnp, Real.sin_neg, abs_of_nonpos (by
        have hpos : 0 ≤ -((n : ℝ) - (m : ℝ) * Real.pi) := by linarith
        have hle : -((n : ℝ) - (m : ℝ) * Real.pi) ≤ Real.pi := by
          have := abs_of_nonpos hnp; linarith
        have hsin_nn := Real.sin_nonneg_of_nonneg_of_le_pi hpos hle
        rw [Real.sin_neg] at hsin_nn
        linarith)]
  have hsin_ge : (2 / Real.pi) * |(n : ℝ) - (m : ℝ) * Real.pi| ≤ |Real.sin (n : ℝ)| := by
    rw [hsin_eq]
    exact Real.mul_le_sin (abs_nonneg _) hdist
  have hcore_n := hN n hn m
  have hmul : (2 / Real.pi) * (max C 0 * (Real.pi / 2)) ≤ (n : ℝ) ^ 2 * |Real.sin (n : ℝ)| := by
    calc (2 / Real.pi) * (max C 0 * (Real.pi / 2))
        ≤ (2 / Real.pi) * ((n : ℝ) ^ 2 * |(n : ℝ) - (m : ℝ) * Real.pi|) :=
          mul_le_mul_of_nonneg_left hcore_n (by positivity)
      _ = (n : ℝ) ^ 2 * ((2 / Real.pi) * |(n : ℝ) - (m : ℝ) * Real.pi|) := by ring
      _ ≤ (n : ℝ) ^ 2 * |Real.sin (n : ℝ)| :=
          mul_le_mul_of_nonneg_left hsin_ge (sq_nonneg _)
  have hsimp : (2 / Real.pi) * (max C 0 * (Real.pi / 2)) = max C 0 := by
    field_simp [hpi.ne']
  linarith [le_max_left C 0]
