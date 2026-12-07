import OMAStatements.S_mo_159779
import Mathlib

open Matrix Polynomial

namespace OMA.P_mo_159779

variable {n : Type*} [Fintype n] [DecidableEq n] {R : Type*} [CommRing R]

/-- `det [[P, Q], [Q, P]] = det (P + Q) * det (P - Q)` over any commutative ring. -/
lemma det_fromBlocks_symm (P Q : Matrix n n R) :
    (fromBlocks P Q Q P).det = (P + Q).det * (P - Q).det := by
  have hL : (fromBlocks (1 : Matrix n n R) (1 : Matrix n n R) (0 : Matrix n n R) 1).det = 1 := by
    rw [det_fromBlocks_zero₂₁]; simp
  have hR : (fromBlocks (1 : Matrix n n R) (-1 : Matrix n n R) (0 : Matrix n n R) 1).det = 1 := by
    rw [det_fromBlocks_zero₂₁]; simp
  have key : fromBlocks (1 : Matrix n n R) (1 : Matrix n n R) (0 : Matrix n n R) 1 * fromBlocks P Q Q P *
      fromBlocks (1 : Matrix n n R) (-1 : Matrix n n R) (0 : Matrix n n R) 1 =
      fromBlocks (P + Q) 0 Q (P - Q) := by
    simp only [fromBlocks_multiply, Matrix.one_mul, Matrix.mul_one, Matrix.zero_mul,
      Matrix.mul_neg, Matrix.mul_zero, add_zero, zero_add]
    congr 1 <;> abel
  have := congrArg det key
  rw [det_mul, det_mul, hL, hR, one_mul, mul_one, det_fromBlocks_zero₁₂] at this
  exact this

lemma charmatrix_add (A B : Matrix n n R) :
    charmatrix A + -B.map C = charmatrix (A + B) := by
  ext i j; by_cases h : i = j <;> simp [h] <;> ring

lemma charmatrix_sub (A B : Matrix n n R) :
    charmatrix A - -B.map C = charmatrix (A - B) := by
  ext i j; by_cases h : i = j <;> simp [h] <;> ring

end OMA.P_mo_159779

open OMA.P_mo_159779 in
theorem OMA.solution : type_of% @OMA.S_mo_159779.main := by
  intro n A B
  have hc : (Matrix.fromBlocks A B B A).charpoly = (A + B).charpoly * (A - B).charpoly := by
    unfold Matrix.charpoly
    rw [Matrix.charmatrix_fromBlocks, det_fromBlocks_symm, charmatrix_add, charmatrix_sub]
  refine ⟨hc, fun μ => ?_⟩
  rw [hc, Polynomial.root_mul]
