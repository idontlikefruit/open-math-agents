import OMAStatements.S_mo_71813

open Polynomial hiding hermite
open scoped BigOperators
open OMA.S_mo_71813

noncomputable section

private def slopeCoefficient (c : Fin 4 → ℚ) (p : Fin 3) : ℚ :=
  (p.val + 1 : ℕ) * c p.succ

private theorem evalSlope (c : Fin 4 → ℚ) (s : ℝ) :
    (cubic c).derivative.eval s =
      ∑ p : Fin 3, (slopeCoefficient c p : ℝ) * s ^ p.val := by
  norm_num [cubic, slopeCoefficient, derivative_add, derivative_mul, derivative_C,
    derivative_pow, Fin.sum_univ_succ, Fin.val_succ, pow_succ]
  rw [show (2 : Fin 3).succ = (3 : Fin 4) by rfl]
  ring

private def moment (p : ℕ) : ℚ :=
  (1 - (-1 : ℚ) ^ (p + 1)) / (p + 1 : ℕ) +
    100 * ((1 - (-1 : ℚ) ^ (p + 7)) / (p + 7 : ℕ))

private theorem moment_integral (p : ℕ) :
    (∫ s in (-1 : ℝ)..1, localDiffusion s * s ^ p) = (moment p : ℝ) := by
  simp only [localDiffusion, add_mul, one_mul, mul_assoc, ← pow_add]
  have h₁ : IntervalIntegrable (fun s : ℝ => s ^ p) MeasureTheory.volume (-1) 1 :=
    (continuous_id.pow _).intervalIntegrable _ _
  have h₂ : IntervalIntegrable (fun s : ℝ => 100 * s ^ (6 + p)) MeasureTheory.volume (-1) 1 :=
    (continuous_const.mul (continuous_id.pow _)).intervalIntegrable _ _
  rw [intervalIntegral.integral_add h₁ h₂, intervalIntegral.integral_const_mul,
    integral_pow, integral_pow]
  push_cast [moment]
  rw [show 6 + p + 1 = p + 7 by omega]
  ring_nf

private def rationalStiffness (basis : CubicBasis) : Matrix (Fin 4) (Fin 4) ℚ :=
  fun i j => ∑ e : Fin 2, ∑ p : Fin 3, ∑ q : Fin 3,
    4 * (slopeCoefficient (basis e i) p * slopeCoefficient (basis e j) q) *
      moment (p.val + q.val)

private theorem stiffness_apply (basis : CubicBasis) (i j : Fin 4) :
    stiffness basis i j = (rationalStiffness basis i j : ℝ) := by
  simp only [stiffness, rationalStiffness, Rat.cast_sum]
  apply Finset.sum_congr rfl
  intro e he
  simp_rw [evalSlope]
  have h (s : ℝ) :
      4 * (localDiffusion s *
          (∑ p : Fin 3, (slopeCoefficient (basis e i) p : ℝ) * s ^ p.val) *
          (∑ q : Fin 3, (slopeCoefficient (basis e j) q : ℝ) * s ^ q.val)) =
        ∑ p : Fin 3, ∑ q : Fin 3,
          (4 * ((slopeCoefficient (basis e i) p : ℝ) * (slopeCoefficient (basis e j) q : ℝ))) *
            (localDiffusion s * s ^ (p.val + q.val)) := by
    simp_rw [Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro p hp
    apply Finset.sum_congr rfl
    intro q hq
    rw [pow_add]
    ring
  simp_rw [h]
  rw [intervalIntegral.integral_finsetSum]
  · apply Finset.sum_congr rfl
    intro p hp
    rw [intervalIntegral.integral_finsetSum]
    · apply Finset.sum_congr rfl
      intro q hq
      rw [intervalIntegral.integral_const_mul, moment_integral]
      push_cast
      rfl
    · intro q hq
      apply Continuous.intervalIntegrable
      unfold localDiffusion
      fun_prop
  · intro p hp
    apply Continuous.intervalIntegrable
    unfold localDiffusion
    fun_prop

private def hermiteMatrix : Matrix (Fin 4) (Fin 4) ℝ :=
  ![![(5848 / 385), (2269 / 2310), 0, (-2269 / 2310)],
  ![(2269 / 2310), (8231 / 3465), (-6731 / 13860), 0],
  ![0, (-6731 / 13860), (16462 / 3465), (-6731 / 13860)],
  ![(-2269 / 2310), 0, (-6731 / 13860), (8231 / 3465)]]

private def hermiteInverse : Matrix (Fin 4) (Fin 4) ℝ :=
  ![![(16462 / 236679), (-2269 / 78893), 0, (2269 / 78893)],
  ![(-2269 / 78893), (31362035184 / 70947922649), (40386 / 899293), (-192357600 / 70947922649)],
  ![0, (40386 / 899293), (197544 / 899293), (40386 / 899293)],
  ![(2269 / 78893), (-192357600 / 70947922649), (40386 / 899293), (31362035184 / 70947922649)]]

private def bsplineMatrix : Matrix (Fin 4) (Fin 4) ℝ :=
  ![![(32924 / 385), (900 / 77), (-2231 / 385), 0],
  ![(900 / 77), (17924 / 385), (-3000 / 77), (-2231 / 385)],
  ![(-2231 / 385), (-3000 / 77), (17924 / 385), (900 / 77)],
  ![0, (-2231 / 385), (900 / 77), (32924 / 385)]]

private def bsplineInverse : Matrix (Fin 4) (Fin 4) ℝ :=
  ![![(871167644 / 70947922649), (-1285762300 / 212843767947), (-251577839 / 70947922649), (16029800 / 212843767947)],
  ![(-1285762300 / 212843767947), (5367632644 / 70947922649), (13505424800 / 212843767947), (-251577839 / 70947922649)],
  ![(-251577839 / 70947922649), (13505424800 / 212843767947), (5367632644 / 70947922649), (-1285762300 / 212843767947)],
  ![(16029800 / 212843767947), (-251577839 / 70947922649), (-1285762300 / 212843767947), (871167644 / 70947922649)]]

set_option maxHeartbeats 1500000 in
private theorem hermite_entries : stiffness hermite = hermiteMatrix := by
  ext i j
  rw [stiffness_apply]
  fin_cases i <;> fin_cases j <;>
    norm_num [rationalStiffness, slopeCoefficient, moment, hermite, hermiteMatrix,
      Fin.sum_univ_succ, Matrix.of_apply, Matrix.cons_val_zero', Matrix.cons_val_succ', Matrix.cons_val_succ, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Fin.succ_zero_eq_one, Fin.val_succ]

private theorem hermite_inverse : hermiteMatrix * hermiteInverse = 1 := by
  ext i j
  rw [Matrix.mul_apply, Matrix.one_apply]
  fin_cases i <;> fin_cases j <;>
    norm_num [hermiteMatrix, hermiteInverse, Matrix.mul_apply, Matrix.one_apply,
      Matrix.of_apply, Matrix.cons_val_zero', Matrix.cons_val_succ', Matrix.cons_val_succ, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Fin.succ_zero_eq_one, Fin.sum_univ_succ]

set_option maxHeartbeats 1500000 in
private theorem bspline_entries : stiffness bspline = bsplineMatrix := by
  ext i j
  rw [stiffness_apply]
  fin_cases i <;> fin_cases j <;>
    norm_num [rationalStiffness, slopeCoefficient, moment, bspline, bsplineMatrix,
      Fin.sum_univ_succ, Matrix.of_apply, Matrix.cons_val_zero', Matrix.cons_val_succ', Matrix.cons_val_succ, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Fin.succ_zero_eq_one, Fin.val_succ]

private theorem bspline_inverse : bsplineMatrix * bsplineInverse = 1 := by
  ext i j
  rw [Matrix.mul_apply, Matrix.one_apply]
  fin_cases i <;> fin_cases j <;>
    norm_num [bsplineMatrix, bsplineInverse, Matrix.mul_apply, Matrix.one_apply,
      Matrix.of_apply, Matrix.cons_val_zero', Matrix.cons_val_succ', Matrix.cons_val_succ, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Fin.succ_zero_eq_one, Fin.sum_univ_succ]

private theorem det_ne_zero_of_mul_eq_one
    (A B : Matrix (Fin 4) (Fin 4) ℝ) (h : A * B = 1) : A.det ≠ 0 := by
  have hd : A.det * B.det = 1 := by rw [← Matrix.det_mul, h, Matrix.det_one]
  intro hz
  simp [hz] at hd

theorem OMA.solution : type_of% @OMA.S_mo_71813.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h (s : ℝ) : 1 ≤ localDiffusion s := by
      unfold localDiffusion
      linarith [show 0 ≤ 100 * s ^ 6 by positivity]
    intro x
    unfold diffusion
    split <;> exact h _
  · rw [hermite_entries]
    exact det_ne_zero_of_mul_eq_one _ _ hermite_inverse
  · rw [bspline_entries]
    exact det_ne_zero_of_mul_eq_one _ _ bspline_inverse
  · rw [hermite_entries, bspline_entries]
    unfold conditionInf
    rw [Matrix.inv_eq_right_inv hermite_inverse, Matrix.inv_eq_right_inv bspline_inverse]
    norm_num [normInf, rowSum, hermiteMatrix, bsplineMatrix, hermiteInverse, bsplineInverse,
      Fin.sum_univ_succ, Matrix.of_apply, Matrix.cons_val_zero', Matrix.cons_val_succ', Matrix.cons_val_succ, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Fin.succ_zero_eq_one, max_def]
