import OMAStatements.S_arxiv_2503_11847
import Mathlib

namespace OMA.P_arxiv_2503_11847
open OMA.S_arxiv_2503_11847

lemma hasDerivAt_rearRadius (t : ℝ) (ht : 0 < t) :
    HasDerivAt rearRadius ((1 / (2 * Real.pi)) / (2 * rearRadius t)) t := by
  have hpi := Real.pi_pos
  have h1 : HasDerivAt (fun y : ℝ => y / (2 * Real.pi)) (1 / (2 * Real.pi)) t :=
    (hasDerivAt_id t).div_const _
  exact h1.sqrt (div_pos ht (by positivity)).ne'

theorem solution_main : type_of% @OMA.S_arxiv_2503_11847.main := by
  intro t ht
  have hpi := Real.pi_pos
  have htpos : 0 < t := lt_of_lt_of_le (by positivity) ht
  have hR := hasDerivAt_rearRadius t htpos
  have hX : HasDerivAt rearX ((1 / (2 * Real.pi)) / (2 * rearRadius t) * Real.cos t
      + rearRadius t * (-Real.sin t)) t := hR.mul (Real.hasDerivAt_cos t)
  have hY : HasDerivAt rearY ((1 / (2 * Real.pi)) / (2 * rearRadius t) * Real.sin t
      + rearRadius t * Real.cos t) t := hR.mul (Real.hasDerivAt_sin t)
  have hxt : rearX t = rearRadius t * Real.cos t := rfl
  have hyt : rearY t = rearRadius t * Real.sin t := rfl
  have hr2 : rearRadius t ^ 2 = t / (2 * Real.pi) := Real.sq_sqrt (div_pos htpos (by positivity)).le
  have hrpos : 0 < rearRadius t := Real.sqrt_pos.mpr (div_pos htpos (by positivity))
  unfold frontRadius
  simp only [hX.deriv, hY.deriv, hxt, hyt]
  generalize rearRadius t = r at hr2 hrpos ⊢
  have hcs := Real.sin_sq_add_cos_sq t
  generalize Real.cos t = c at hcs ⊢
  generalize Real.sin t = s at hcs ⊢
  set r' := (1 / (2 * Real.pi)) / (2 * r) with hr'
  have hsum : (r' * c + r * -s) ^ 2 + (r' * s + r * c) ^ 2 = r' ^ 2 + r ^ 2 := by
    linear_combination (r' ^ 2 + r ^ 2) * hcs
  rw [hsum]
  have hSpos : 0 < r' ^ 2 + r ^ 2 := by positivity
  have hq2 : Real.sqrt (r' ^ 2 + r ^ 2) ^ 2 = r' ^ 2 + r ^ 2 := Real.sq_sqrt hSpos.le
  have hqpos : 0 < Real.sqrt (r' ^ 2 + r ^ 2) := Real.sqrt_pos.mpr hSpos
  generalize Real.sqrt (r' ^ 2 + r ^ 2) = q at hq2 hqpos ⊢
  have hrr : 2 * r * r' = 1 / (2 * Real.pi) := by
    rw [hr']; field_simp
  have hkey : Real.sqrt (2 * t / Real.pi) / Real.sqrt (1 + 4 * t ^ 2) = 1 / (2 * Real.pi * q) := by
    rw [← pow_left_inj₀ (by positivity) (by positivity) (two_ne_zero)]
    rw [div_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity), div_pow, mul_pow, hq2]
    have hr'2 : r' ^ 2 = 1 / (8 * Real.pi * t) := by
      rw [hr', div_pow, mul_pow, hr2]; field_simp; ring
    rw [hr'2, hr2]
    field_simp
    ring
  congr 1
  rw [hkey]
  have e1 : (r * c + (r' * c + r * -s) / q) ^ 2 + (r * s + (r' * s + r * c) / q) ^ 2
      = r ^ 2 * (s ^ 2 + c ^ 2) + 2 * r * r' * (s ^ 2 + c ^ 2) / q
        + (r' ^ 2 + r ^ 2) * (s ^ 2 + c ^ 2) / q ^ 2 := by
    field_simp
    ring
  rw [e1, hcs, hrr, ← hq2, hr2]
  field_simp
  ring

end OMA.P_arxiv_2503_11847

theorem OMA.solution : type_of% @OMA.S_arxiv_2503_11847.main :=
  OMA.P_arxiv_2503_11847.solution_main
