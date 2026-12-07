import OMAStatements.S_mo_342379
import Mathlib
theorem OMA.solution : type_of% @OMA.S_mo_342379.main := by
  intro ε a b c d h0 h1 h2 h3 h4 h5
  obtain ⟨_, k1⟩ := abs_le.mp h2
  obtain ⟨_, k2⟩ := abs_le.mp h5
  have hm : |a * d * (b * c)| ≤ ε * ε := by
    rw [abs_mul]
    exact mul_le_mul h3 h4 (abs_nonneg _) h0
  have hm2 := (abs_le.mp hm).2
  have hac : 1 - ε ≤ a * c := by linarith
  have hbd : 1 - ε ≤ b * d := by linarith
  have hp : (1 - ε) * (1 - ε) ≤ (a * c) * (b * d) := mul_le_mul hac hbd (by linarith) (by linarith)
  nlinarith
