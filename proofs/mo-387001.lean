import OMAStatements.S_mo_387001
import Mathlib

open OMA.S_mo_387001


theorem OMA.solution : type_of% @OMA.S_mo_387001.main := by
  intro X Y Z
  have hs : ∀ a b c : V, (columns b a c).det = -(columns a b c).det := by
    intro a b c
    have e : columns b a c = (columns a b c).submatrix id (Equiv.swap 0 1) := by
      ext i j; fin_cases j <;> first | rfl | simp [columns, Equiv.swap_apply_def]
    rw [e, Matrix.det_permute']
    simp [Equiv.Perm.sign_swap]
  have hz : ∀ a c : V, (columns a a c).det = 0 := fun a c =>
    Matrix.det_zero_of_column_eq (i := 0) (j := 1) (by decide) (fun k => rfl)
  refine ⟨?_, ?_⟩
  · unfold F
    have e2 : ∀ p, (columns (Y p) (X p) (Z p)).det = -(columns (X p) (Y p) (Z p)).det := fun p => hs _ _ _
    simp_rw [e2]
    rw [MeasureTheory.integral_neg, neg_neg]
  · unfold F; simp_rw [hz]; simp
