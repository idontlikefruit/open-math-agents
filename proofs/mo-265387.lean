import OMAStatements.S_mo_265387
import Mathlib

/-!
# Vanishing of bounded linear functionals for the discrete bornology (Proof)

We prove `OMA.S_mo_265387.main`. When every subset of `V` has bounded image in `R`,
`f '' Set.univ` lies in a closed ball `[-r, r]`; if `f v != 0`, scaling `v` by
`(max r 0 + 1) / f v` yields a value strictly exceeding `r`, a contradiction.
-/

theorem OMA.solution : type_of% @OMA.S_mo_265387.main := by
  intro V _ _ f hbd
  obtain ⟨r, hr⟩ := (Metric.isBounded_iff_subset_closedBall 0).mp (hbd Set.univ)
  ext v
  simp only [LinearMap.zero_apply]
  by_contra hv
  let t : ℝ := (|r| + 1) / f v
  have hmem : f (t • v) ∈ Metric.closedBall (0 : ℝ) r := hr ⟨t • v, Set.mem_univ _, rfl⟩
  rw [Metric.mem_closedBall, Real.dist_eq, sub_zero, map_smul, smul_eq_mul] at hmem
  have hval : t * f v = |r| + 1 := by
    dsimp only [t]
    field_simp [hv]
  rw [hval, abs_of_pos (by positivity)] at hmem
  linarith [le_abs_self r]
