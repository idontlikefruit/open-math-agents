import OMAStatements.S_mo_371771
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_371771.main := by
  intro k _ _ X Y E F G L M N _ hΔ Δ a b c d e f u v w z A B hzc
  have h01 := hzc 0 1
  have h11 := hzc 1 1
  simp only [A, B, Matrix.mul_apply, Fin.sum_univ_three, Matrix.of_apply, Matrix.cons_val',
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.empty_val',
    Matrix.cons_val_fin_one, Matrix.head_cons, Matrix.tail_cons, Matrix.vecHead] at h01 h11
  have hΔ' : Δ ≠ 0 := hΔ
  have hu : E * u + F * v = L := by
    simp only [u, v]; field_simp; simp only [Δ]; ring
  have hw : E * w + F * z = M := by
    simp only [w, z]; field_simp; simp only [Δ]; ring
  have key : E * (X e - Y c + a * e + c * f - c * c - e * d) +
      F * (X f - Y d + b * e + d * f - d * c - f * d) = L * N - M ^ 2 := by
    linear_combination E * h01 + F * h11 + N * hu - M * hw
  rw [key]
