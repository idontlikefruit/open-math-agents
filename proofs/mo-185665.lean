import OMAStatements.S_mo_185665

/-!
Proof of `mo-185665`: `W(r) = r^2 + k` satisfies `W''(r) - (1/r) W'(r) = 0` for
`r ≠ 0`, and `W(r) / r^2 → 1` as `r → ∞`.
-/

open Filter Topology

theorem OMA.solution : type_of% @OMA.S_mo_185665.main := by
  intro k
  have h : deriv (fun x : ℝ => x^2+k) = fun x => 2*x := by
    ext x
    simp [((hasDerivAt_pow 2 x).add_const k).deriv]
  constructor
  · intro r hr
    rw [h]
    simp [field]
  · have lim : Tendsto (fun r : ℝ => k / r^2) atTop (𝓝 0) := tendsto_const_nhds.div_atTop (tendsto_pow_atTop (α := ℝ) (by decide : 2 ≠ 0))
    apply (show Tendsto (fun r : ℝ => 1 + k/r^2) atTop (𝓝 1) by
      simpa using tendsto_const_nhds.add lim).congr'
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
    field_simp [hr.ne']
