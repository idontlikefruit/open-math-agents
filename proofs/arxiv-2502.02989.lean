import OMAStatements.S_arxiv_2502_02989
import Mathlib

namespace OMA.P_arxiv_2502_02989

open Filter Set MeasureTheory Asymptotics
open scoped Topology

theorem scale_littleO (f : ℝ → ℝ) (a z M : ℝ) (hz : 0 < z)
    (h : Tendsto (fun r : ℝ => f r / r ^ a) (𝓝[>] 0) (𝓝 M)) :
    (fun r => f (z * r) - z ^ a * f r) =o[𝓝[>] 0] (fun r => r ^ a) := by
  have hmap : Tendsto (fun r : ℝ => z * r) (𝓝[>] 0) (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
    · have : Tendsto (fun r : ℝ => z * r) (𝓝 0) (𝓝 (z * 0)) :=
        (continuous_const.mul continuous_id).tendsto 0
      rw [mul_zero] at this
      exact this.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with r hr
      exact mul_pos hz hr
  have h1 : Tendsto (fun r : ℝ => z ^ a * (f (z * r) / (z * r) ^ a)) (𝓝[>] 0)
      (𝓝 (z ^ a * M)) := (h.comp hmap).const_mul _
  have h2 : Tendsto (fun r : ℝ => z ^ a * (f r / r ^ a)) (𝓝[>] 0)
      (𝓝 (z ^ a * M)) := h.const_mul _
  have h3 := h1.sub h2
  rw [sub_self] at h3
  rw [isLittleO_iff_tendsto']
  · refine h3.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with r hr
    have hr' : (0 : ℝ) < r := hr
    have hpos : 0 < r ^ a := Real.rpow_pos_of_pos hr' a
    have hzpos : 0 < z ^ a := Real.rpow_pos_of_pos hz a
    rw [Real.mul_rpow hz.le hr'.le]
    field_simp
  · filter_upwards [self_mem_nhdsWithin] with r hr
    intro h0
    exact absurd h0 (Real.rpow_pos_of_pos hr a).ne'

theorem solution_main : type_of% @OMA.S_arxiv_2502_02989.main := by
  intro n Ω d z M _ _ _ _ _ hz _ h
  exact scale_littleO _ _ z M hz h

end OMA.P_arxiv_2502_02989

theorem OMA.solution : type_of% @OMA.S_arxiv_2502_02989.main :=
  OMA.P_arxiv_2502_02989.solution_main
