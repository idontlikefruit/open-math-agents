import OMAStatements.S_mo_441351
import Mathlib

open MeasureTheory Set OMA.S_mo_441351

theorem OMA.solution : type_of% @OMA.S_mo_441351.main := by
  refine ⟨fun x => -x, 0, measurable_neg, ?_⟩
  rintro ⟨K, hK⟩
  have hobs : observation (fun x => -x) 0 = fun _ => (0 : ℝ) := by
    funext g; simp [observation]
  obtain ⟨_, h⟩ := hK (Icc 0 1) measurableSet_Icc
  rw [hobs, Measure.map_const, lintegral_smul_measure, lintegral_dirac] at h
  simp only [Real.volume_Icc, sub_zero, ENNReal.ofReal_one] at h
  rw [Real.volume_univ, smul_eq_mul] at h
  by_cases h0 : K 0 (Icc 0 1) = 0
  · rw [h0, mul_zero] at h; exact one_ne_zero h
  · rw [ENNReal.top_mul h0] at h; exact ENNReal.one_ne_top h
