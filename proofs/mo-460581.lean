import OMAStatements.S_mo_460581
import Mathlib

/-!
# Proof of rank-one 2×2 projection solutions (`mo-460581`)

For any `(a, b) : ℝ × ℝ` satisfying `a^2 + b^2 = 1`, the matrix
`P = !![a^2, a*b; a*b, b^2]` is symmetric, idempotent (`P * P = P`, hence
`P * P * P - P = 0`), and positive semidefinite with quadratic form
`(a * v 0 + b * v 1)^2 ≥ 0`.
-/

namespace OMA.P_mo_460581

open scoped Matrix

private lemma solve_main :
    ∀ (a b : ℝ), a ^ 2 + b ^ 2 = 1 →
      let P : Matrix (Fin 2) (Fin 2) ℝ := !![a ^ 2, a * b; a * b, b ^ 2]
      P.transpose = P ∧ P * P * P - P = 0 ∧
      ∀ v : Fin 2 → ℝ, 0 ≤ ∑ i, ∑ j, v i * P i j * v j := by
  intro a b h
  intro P
  have hsymm : P.transpose = P := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [P]
  have hP2 : P * P = P := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [P, Matrix.mul_apply, Fin.sum_univ_two]
    · linear_combination a ^ 2 * h
    · linear_combination (a * b) * h
    · linear_combination (a * b) * h
    · linear_combination b ^ 2 * h
  refine ⟨hsymm, ?_, ?_⟩
  · rw [hP2, hP2, sub_self]
  · intro v
    have heq :
        (∑ i : Fin 2, ∑ j : Fin 2, v i * P i j * v j) = (a * v 0 + b * v 1) ^ 2 := by
      simp [P, Fin.sum_univ_two]
      ring
    rw [heq]
    exact sq_nonneg _

end OMA.P_mo_460581

theorem OMA.solution : type_of% @OMA.S_mo_460581.main :=
  OMA.P_mo_460581.solve_main
