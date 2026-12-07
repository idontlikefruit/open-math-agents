import OMAStatements.S_mo_63949

open Filter Set
open scoped Topology

theorem OMA.solution : type_of% @OMA.S_mo_63949.main := by
  intro p x h
  have hd (y : ℝ) (hy : p < y) : deriv (fun z : ℝ => |z-p|) y = 1 := by
    have he : (fun z : ℝ => |z-p|) =ᶠ[𝓝 y] fun z : ℝ => z-p := by
      filter_upwards [Ioi_mem_nhds hy] with z hz
      exact abs_of_pos (sub_pos.mpr hz)
    exact (((hasDerivAt_id y).sub_const p).congr_of_eventuallyEq he).deriv
  refine ⟨hd x h, ?_⟩
  have he : deriv (fun z : ℝ => |z-p|) =ᶠ[𝓝 x] fun _ : ℝ => (1 : ℝ) := by
    filter_upwards [Ioi_mem_nhds h] with y hy
    exact hd y hy
  exact ((hasDerivAt_const x (1 : ℝ)).congr_of_eventuallyEq he).deriv
