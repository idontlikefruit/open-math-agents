import OMAStatements.S_arxiv_2606_07875
import Mathlib

namespace OMA.P_arxiv_2606_07875

theorem lower_bound {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (S S₀ : EuclideanSpace ℝ (Fin 2) →L[ℝ] H) (ρ η : ℝ)
    (h0 : 0 < ρ) (hS0 : ∀ v, ρ * ‖v‖ ^ 2 ≤ ‖S₀ v‖ ^ 2) (hη : ‖S - S₀‖ ≤ η)
    (v : EuclideanSpace ℝ (Fin 2)) :
    max (Real.sqrt ρ - η) 0 * ‖v‖ ≤ ‖S v‖ := by
  have h1 : Real.sqrt ρ * ‖v‖ ≤ ‖S₀ v‖ := by
    have h := Real.sqrt_le_sqrt (hS0 v)
    rw [Real.sqrt_mul h0.le, Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (norm_nonneg _)] at h
    exact h
  have h2 : ‖(S - S₀) v‖ ≤ η * ‖v‖ :=
    ((S - S₀).le_opNorm v).trans (mul_le_mul_of_nonneg_right hη (norm_nonneg _))
  have h3 : ‖S₀ v‖ - ‖(S - S₀) v‖ ≤ ‖S v‖ := by
    have e : S₀ v = S v - (S - S₀) v := by simp
    have := norm_sub_le (S v) ((S - S₀) v)
    rw [← e] at this
    linarith
  rcases le_total (Real.sqrt ρ - η) 0 with h | h
  · rw [max_eq_right h, zero_mul]
    exact norm_nonneg _
  · rw [max_eq_left h]
    nlinarith

theorem solution_main : type_of% @OMA.S_arxiv_2606_07875.main := by
  intro H _ _ _ S S₀ ρ η h0 hS0 hη
  refine ⟨fun v => ?_, fun hlt => ?_⟩
  · have hm : 0 ≤ max (Real.sqrt ρ - η) 0 * ‖v‖ :=
      mul_nonneg (le_max_right _ _) (norm_nonneg _)
    have := pow_le_pow_left₀ hm (lower_bound S S₀ ρ η h0 hS0 hη v) 2
    rw [mul_pow] at this
    exact this
  · rw [injective_iff_map_eq_zero]
    intro v hv
    have hb := lower_bound S S₀ ρ η h0 hS0 hη v
    rw [hv, norm_zero, max_eq_left (by linarith)] at hb
    have hp : 0 < Real.sqrt ρ - η := by linarith
    have hn : ‖v‖ ≤ 0 := by
      by_contra hc
      have := mul_pos hp (not_le.mp hc)
      linarith
    exact norm_le_zero_iff.mp hn

end OMA.P_arxiv_2606_07875

theorem OMA.solution : type_of% @OMA.S_arxiv_2606_07875.main :=
  OMA.P_arxiv_2606_07875.solution_main
