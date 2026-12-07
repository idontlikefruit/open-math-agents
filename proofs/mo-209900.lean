import OMAStatements.S_mo_209900
import Mathlib
open Filter in
theorem OMA.solution : type_of% @OMA.S_mo_209900.main := by
  intro F D g hD hF hU
  have := hasDerivAt_of_tendstoUniformlyOnFilter (f := F) (f' := D) (g := fun x => |x|) (g' := g)
    (l := atTop) (x := (0 : ℝ)) hU (Eventually.of_forall fun n => hD n.1 n.2) (Eventually.of_forall hF)
  exact not_differentiableAt_abs_zero this.differentiableAt
