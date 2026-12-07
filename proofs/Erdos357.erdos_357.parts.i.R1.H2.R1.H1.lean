import OMAReductions.R_Erdos357_erdos_357_parts_i_R1_H2_R1

open Finset

theorem OMA.solution :
    OMA.R_Erdos357_erdos_357_parts_i_R1_H2_R1.H1 := by
  intro hcore j hj ε hε
  obtain ⟨m0, hm0⟩ := exists_nat_gt (1 / ε)
  set m : ℕ := max m0 1
  have hm1 : 1 ≤ m := le_max_right _ _
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  obtain ⟨C, hC⟩ := hcore j hj m hm1
  refine ⟨C, fun c hc k a hmono hdist => ?_⟩
  have hR : (m : ℝ) * ((univ.filter (fun i : Fin k => (c : ℤ) ≤ a i ∧ a i < 2 * (c : ℤ) ∧
      ∃ h : i.val + 1 < k, a ⟨i.val + 1, h⟩ = a i + (j : ℤ))).card : ℝ) ≤ (c : ℝ) := by
    exact_mod_cast hC c hc k a hmono hdist
  have hdiv := div_le_div_of_nonneg_right hR hm_pos.le
  rw [mul_div_cancel_left₀ _ hm_pos.ne'] at hdiv
  have h1m : 1 / (m : ℝ) ≤ ε := by
    rw [div_le_iff₀ hm_pos]
    have hm0' : 1 / ε < (m : ℝ) := lt_of_lt_of_le hm0 (by exact_mod_cast le_max_left m0 1)
    have := (div_lt_iff₀ hε).mp hm0'
    linarith
  have hmul := mul_le_mul_of_nonneg_right h1m (Nat.cast_nonneg c)
  linarith [show (c : ℝ) / (m : ℝ) = (1 / (m : ℝ)) * (c : ℝ) by ring]
