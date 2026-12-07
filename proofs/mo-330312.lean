import OMAStatements.S_mo_330312
import Mathlib

/-!
The (j, j) entry of uᴴ u = 1 is the sum over i of star (u i j) * u i j, and each summand equals u i j
because the entries are self-adjoint idempotents.
-/

theorem OMA.solution : type_of% @OMA.S_mo_330312.main := by
  intro n R _ _ u hu h j
  have hjj := congrFun (congrFun h j) j
  rw [Matrix.mul_apply, Matrix.one_apply_eq] at hjj
  simp only [Matrix.conjTranspose_apply] at hjj
  rw [← hjj]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [(hu i j).1, (hu i j).2]
