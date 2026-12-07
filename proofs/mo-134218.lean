import OMAStatements.S_mo_134218

open Filter Topology

theorem OMA.solution : type_of% @OMA.S_mo_134218.main := by
  refine ⟨?_, continuous_abs, ?_⟩
  · intro x
    calc |(|x| : ℝ)| = 1 * |x| := by simp
      _ ≤ Real.exp |x| * |x| := by
        gcongr
        exact Real.one_le_exp (abs_nonneg x)
  · intro hd
    have hf := hasDerivAt_iff_tendsto_slope.mp hd.hasDerivAt
    have h1 : Tendsto (slope (abs : ℝ → ℝ) 0) (𝓝[>] 0) (𝓝 (deriv (abs : ℝ → ℝ) 0)) :=
      hf.mono_left (nhdsWithin_mono 0 fun _ hx => ne_of_gt hx)
    have h2 : Tendsto (slope (abs : ℝ → ℝ) 0) (𝓝[<] 0) (𝓝 (deriv (abs : ℝ → ℝ) 0)) :=
      hf.mono_left (nhdsWithin_mono 0 fun _ hx => ne_of_lt hx)
    have heq1 : slope (abs : ℝ → ℝ) 0 =ᶠ[𝓝[>] 0] fun _ => (1 : ℝ) :=
      eventually_nhdsWithin_of_forall fun t (ht : 0 < t) => by
        simp [slope_def_field, abs_of_pos ht, ht.ne']
    have heq2 : slope (abs : ℝ → ℝ) 0 =ᶠ[𝓝[<] 0] fun _ => (-1 : ℝ) :=
      eventually_nhdsWithin_of_forall fun t (ht : t < 0) => by
        simp [slope_def_field, abs_of_neg ht, ht.ne]
    have d1 : deriv (abs : ℝ → ℝ) 0 = 1 :=
      tendsto_nhds_unique h1 (tendsto_const_nhds.congr' heq1.symm)
    have d2 : deriv (abs : ℝ → ℝ) 0 = -1 :=
      tendsto_nhds_unique h2 (tendsto_const_nhds.congr' heq2.symm)
    linarith
