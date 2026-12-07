import OMAStatements.S_mo_401631

open Filter Set
open scoped Topology

theorem OMA.solution : type_of% @OMA.S_mo_401631.main := by
  dsimp only
  let v : ℝ → ℝ := fun x => 1 / (1 + if 0 < Real.sin x then 1 else 0)
  change LipschitzWith 1 Real.sin ∧ (∀ x, |Real.sin x| ≤ 1) ∧ v 0 = 1 ∧
    Tendsto v (𝓝[>] (0:ℝ)) (𝓝 (1/2:ℝ)) ∧ ¬ ContinuousAt v 0
  have hvzero : v 0 = 1 := by simp [v]
  have heq : (fun _ : ℝ => (1/2:ℝ)) =ᶠ[𝓝[>] (0:ℝ)] v := by
    have hpos : ∀ᶠ x in 𝓝[>] (0:ℝ), x ∈ Ioi (0 : ℝ) := self_mem_nhdsWithin
    have hlt : ∀ᶠ x in 𝓝[>] (0:ℝ), x ∈ Iio Real.pi :=
      mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds Real.pi_pos)
    filter_upwards [hpos, hlt] with x hx hπ
    simp only [v, if_pos (Real.sin_pos_of_pos_of_lt_pi hx hπ)]
    norm_num
  have hlim : Tendsto v (𝓝[>] (0:ℝ)) (𝓝 (1/2:ℝ)) := tendsto_const_nhds.congr' heq
  refine ⟨Real.lipschitzWith_sin, Real.abs_sin_le_one, hvzero, hlim, ?_⟩
  intro hc
  have hlim' : Tendsto v (𝓝[>] (0:ℝ)) (𝓝 (v 0)) := hc.continuousWithinAt
  rw [hvzero] at hlim'
  haveI : (𝓝[>] (0:ℝ)).NeBot := nhdsWithin_Ioi_neBot le_rfl
  have absurd_eq := tendsto_nhds_unique hlim hlim'
  norm_num at absurd_eq
