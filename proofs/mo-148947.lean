import OMAStatements.S_mo_148947
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_148947.main := by
  intro m g h x B c hB hc hg hmin
  rw [Metric.continuous_iff]
  intro w ε hε
  refine ⟨c * ε ^ 2 / (B + 1), by positivity, ?_⟩
  intro w' hw'
  have h1 := hmin w' (x w)
  have h2 := hmin w (x w')
  rw [dist_comm (x w) (x w')] at h2
  have hbound : 2 * c * dist (x w') (x w) ^ 2 ≤ (w' - w) * (g (x w) - g (x w')) := by
    linarith
  have habs : (w' - w) * (g (x w) - g (x w')) ≤ |w' - w| * (2 * B) := by
    calc (w' - w) * (g (x w) - g (x w'))
        ≤ |(w' - w) * (g (x w) - g (x w'))| := le_abs_self _
      _ = |w' - w| * |g (x w) - g (x w')| := abs_mul _ _
      _ ≤ |w' - w| * (|g (x w)| + |g (x w')|) := by
          gcongr
          exact abs_sub _ _
      _ ≤ |w' - w| * (B + B) := by
          gcongr
          · exact hg (x w)
          · exact hg (x w')
      _ = |w' - w| * (2 * B) := by ring
  have hdist : dist w' w = |w' - w| := Real.dist_eq w' w
  have hle : c * dist (x w') (x w) ^ 2 ≤ B * dist w' w := by
    have h4 : |w' - w| * (2 * B) = 2 * (B * dist w' w) := by
      rw [hdist]; ring
    linarith
  have hc_dist : c * dist (x w') (x w) ^ 2 < c * ε ^ 2 := by
    calc c * dist (x w') (x w) ^ 2
        ≤ B * dist w' w := hle
      _ ≤ (B + 1) * dist w' w := by gcongr; linarith
      _ < (B + 1) * (c * ε ^ 2 / (B + 1)) := mul_lt_mul_of_pos_left hw' (by linarith)
      _ = c * ε ^ 2 := by
          have hB1 : B + 1 ≠ 0 := by linarith
          field_simp [hB1]
  have hsq : dist (x w') (x w) ^ 2 < ε ^ 2 := by nlinarith
  nlinarith [dist_nonneg (x := x w') (y := x w)]
