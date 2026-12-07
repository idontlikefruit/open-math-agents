import OMAStatements.S_mo_467391
import Mathlib

/-! The function vanishes outside the null set `{0}`, so every integral is zero; it is not continuous
at `0`, since `f 0 = 1` while `f (δ / 2) = 0` for every `δ > 0`. -/

open MeasureTheory in
theorem OMA.solution : type_of% @OMA.S_mo_467391.main := by
  intro f
  constructor
  · intro ξ
    refine integral_eq_zero_of_ae ?_
    have h : ({0} : Set ℝ)ᶜ ∈ ae (volume : Measure ℝ) := compl_mem_ae_iff.2 (measure_singleton 0)
    filter_upwards [h] with x hx
    have fx : f x = 0 := if_neg (Set.mem_compl_singleton_iff.1 hx)
    simp [fx]
  · intro hc
    obtain ⟨δ, hδ, h⟩ := Metric.continuous_iff.1 hc 0 (1 / 2) (by norm_num)
    have hne : δ / 2 ≠ 0 := ne_of_gt (by linarith)
    have f0 : f 0 = 1 := if_pos rfl
    have fe : f (δ / 2) = 0 := if_neg hne
    have h2 := h (δ / 2) (by
      rw [Real.dist_eq, sub_zero, abs_of_pos (by linarith)]
      linarith)
    rw [fe, f0, Real.dist_eq] at h2
    norm_num at h2
