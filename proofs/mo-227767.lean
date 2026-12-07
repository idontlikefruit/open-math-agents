import OMAStatements.S_mo_227767
import Mathlib

open MeasureTheory Set
open scoped unitInterval

theorem OMA.solution : type_of% @OMA.S_mo_227767.main := by
  rintro ⟨c, hc, h⟩
  have hdiam : Metric.diam (Icc (0 : ℝ) 1) = 1 := by simp [Real.diam_Icc]
  have hc0 : 0 < c := by linarith
  set r : ℝ := (1 / (2 * c) + 1 / 2) / 2 with hr
  have hlow : 1 / (2 * c) < 1 / 2 := by
    rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; linarith
  have hr1 : 1 / (2 * c) < r := by rw [hr]; linarith
  have hr2 : r < 1 / 2 := by rw [hr]; linarith
  have hr0 : 0 < r := lt_trans (by positivity) hr1
  let x : I := ⟨1 / 2, by constructor <;> norm_num⟩
  have h1 := h x r hr0 (by rw [hdiam]; linarith)
  have himg : Subtype.val '' Metric.ball x r = Ioo (1 / 2 - r) (1 / 2 + r) := by
    ext y
    simp only [mem_image, Metric.mem_ball, Subtype.exists, mem_Ioo]
    constructor
    · rintro ⟨y, _, hd, rfl⟩
      rw [Subtype.dist_eq, Real.dist_eq, abs_lt] at hd
      simp only [x] at hd
      constructor <;> linarith [hd.1, hd.2]
    · rintro ⟨h1, h2⟩
      refine ⟨y, ⟨by linarith, by linarith⟩, ?_, rfl⟩
      rw [Subtype.dist_eq, Real.dist_eq, abs_lt]
      simp only [x]
      constructor <;> linarith
  have hv1 : (volume (Metric.ball x r)).toReal = 2 * r := by
    rw [unitInterval.volume_apply, himg, Real.volume_Ioo, ENNReal.toReal_ofReal (by linarith)]
    ring
  have hv2 : (volume (Metric.ball x (2 * r))).toReal ≤ 1 := by
    have := prob_le_one (μ := (volume : Measure I)) (s := Metric.ball x (2 * r))
    exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using this)
  rw [hv1] at h1
  have : 1 < c * (2 * r) := by
    have := mul_lt_mul_of_pos_left hr1 (by positivity : (0 : ℝ) < 2 * c)
    rw [mul_one_div_cancel (by positivity)] at this
    linarith
  linarith
