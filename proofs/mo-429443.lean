import OMAStatements.S_mo_429443
import Mathlib

open Filter Topology Uniformity

theorem OMA.solution : type_of% @OMA.S_mo_429443.main := by
  dsimp only
  refine ⟨?_, ?_⟩
  · exact (UniformSpace.toTopologicalSpace_comap (f := Real.exp) (u := inferInstance)).trans
      Real.isOpenEmbedding_exp.isEmbedding.eq_induced.symm
  · intro h
    have hU : 𝓤 ℝ = Filter.comap (Prod.map Real.exp Real.exp) (𝓤 ℝ) := by
      have := congrArg (fun u : UniformSpace ℝ => @uniformity ℝ u) h
      simp only [uniformity_comap] at this
      exact this.symm
    have hs : {p : ℝ × ℝ | dist p.1 p.2 < 1 / 2} ∈ 𝓤 ℝ := Metric.dist_mem_uniformity (ε := 1 / 2) (by norm_num)
    rw [hU, Filter.mem_comap] at hs
    obtain ⟨t, ht, hts⟩ := hs
    obtain ⟨ε, hε, hεt⟩ := Metric.mem_uniformity_dist.mp ht
    set a : ℝ := Real.log ε - 1 with ha
    have hea : Real.exp a < ε := by
      rw [ha, Real.exp_sub, Real.exp_log hε]
      exact div_lt_self hε (by simpa using Real.add_one_lt_exp (one_ne_zero))
    have hmem : (Real.exp a, Real.exp (a - 1)) ∈ t := by
      apply hεt
      rw [Real.dist_eq, abs_of_nonneg (by linarith [Real.exp_lt_exp.mpr (show a - 1 < a by linarith)])]
      linarith [Real.exp_pos (a - 1)]
    have : (a, a - 1) ∈ {p : ℝ × ℝ | dist p.1 p.2 < 1 / 2} := hts hmem
    simp only [Set.mem_setOf_eq, Real.dist_eq] at this
    norm_num at this
