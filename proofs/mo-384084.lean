import OMAStatements.S_mo_384084
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_384084.main := by
  intro d ι F s hcard hconv hinter
  have hd : Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) = d := finrank_euclideanSpace_fin
  apply Convex.helly_theorem (𝕜 := ℝ) (by rw [hd]; exact hcard) hconv
  intro I hI hIc
  exact hinter I hI (by rw [hIc, hd])
