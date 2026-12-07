import OMAStatements.S_mo_458817
import Mathlib

open OMA.S_mo_458817


theorem OMA.solution : type_of% @OMA.S_mo_458817.main := by
  intro F
  have hF : ∀ t, F t = if t = 0 then 1 else 0 := by
    intro t
    simp only [F]
    split_ifs <;> simp
  refine ⟨by rw [hF]; simp, fun h => ?_⟩
  have hseq : Filter.Tendsto (fun n : ℕ => (1:ℝ) / (n + 1)) Filter.atTop (nhds 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have h2 := h.tendsto.comp hseq
  rw [hF 0, if_pos rfl] at h2
  have h3 : (F ∘ fun n : ℕ => (1:ℝ) / (n + 1)) = fun _ => 0 := by
    ext n
    simp only [Function.comp_apply, hF]
    rw [if_neg (by positivity)]
  rw [h3] at h2
  have := tendsto_nhds_unique h2 tendsto_const_nhds
  norm_num at this
