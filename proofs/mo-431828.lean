import OMAStatements.S_mo_431828
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_431828.main := by
  intro ε κ t hε hεκ ht
  have hκ : 0 < κ := lt_of_lt_of_le hε hεκ
  have hden : 0 < 1 + t * κ := by positivity
  have hden_ne : 1 + t * κ ≠ 0 := ne_of_gt hden
  refine ⟨?_, ?_⟩
  · have hd : HasDerivAt (fun x : ℝ => 1 + x * κ) κ t := by
      simpa using ((hasDerivAt_id t).mul_const κ).const_add 1
    have hdiv := (hasDerivAt_const t κ).div hd hden_ne
    have hderiv_eq : (0 * (1 + t * κ) - κ * κ) / (1 + t * κ) ^ 2 = -(OMA.S_mo_431828.parallel κ t) ^ 2 := by
      dsimp [OMA.S_mo_431828.parallel]
      field_simp
      ring
    rw [hderiv_eq] at hdiv
    exact hdiv
  · have hε_ne : ε ≠ 0 := ne_of_gt hε
    have htε : 0 < t + 1 / ε := by positivity
    dsimp [OMA.S_mo_431828.parallel]
    rw [inv_eq_one_div, div_le_div_iff₀ htε hden]
    have h2 : 1 ≤ κ / ε := (one_le_div hε).mpr hεκ
    have h3 : 1 ≤ κ * (1 / ε) := by rw [mul_one_div]; exact h2
    linarith
