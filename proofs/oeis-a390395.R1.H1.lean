import OMAReductions.R_oeis_a390395_R1

open Filter Asymptotics

theorem OMA.solution :
    OMA.R_oeis_a390395_R1.H1 := by
  intro hcore
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨k, hk⟩ := exists_nat_gt (1 / ε)
  obtain ⟨N, hN⟩ := hcore k
  refine ⟨max N 1, fun n hn => ?_⟩
  have hnN : N ≤ n := le_trans (le_max_left _ _) hn
  have hn1 : 1 ≤ n := le_trans (le_max_right _ _) hn
  have h1 := hN n hnN
  have h1R : ((k : ℝ) + 1) * |2 * (OMA.S_oeis_a390395.a n : ℝ) - 1 * (n : ℝ)| <
      2 * (n : ℝ) := by
    exact_mod_cast h1
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hpos : (0 : ℝ) < 2 * (n : ℝ) := by positivity
  have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  rw [Real.dist_eq]
  have heq : |(OMA.S_oeis_a390395.a n : ℝ) / (n : ℝ) - 1 / 2| =
      |2 * (OMA.S_oeis_a390395.a n : ℝ) - 1 * (n : ℝ)| / (2 * (n : ℝ)) := by
    rw [← abs_of_pos hpos, ← abs_div]
    congr 1
    field_simp [hn_pos.ne']
  rw [heq]
  have hlt1 : |2 * (OMA.S_oeis_a390395.a n : ℝ) - 1 * (n : ℝ)| / (2 * (n : ℝ)) <
      1 / ((k : ℝ) + 1) := by
    rw [div_lt_div_iff₀ hpos hk1_pos]
    linarith
  have hlt2 : 1 / ((k : ℝ) + 1) < ε := by
    rw [div_lt_iff₀ hk1_pos]
    have := (div_lt_iff₀ hε).mp hk
    linarith
  exact lt_trans hlt1 hlt2
