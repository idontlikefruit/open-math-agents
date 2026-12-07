import OMAStatements.S_mo_150708
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_150708.main := by
  refine ⟨?_, ?_⟩
  · intro z
    have h1 : deriv (fun w : ℂ => w ^ 4) = fun w : ℂ => 4 * w ^ 3 := by
      ext w
      simp
    rw [h1]
    have h2 : HasDerivAt (fun w : ℂ => 4 * w ^ 3) (12 * z ^ 2) z := by
      simpa using ((hasDerivAt_pow 3 z).const_mul (4 : ℂ)).congr_deriv (by ring)
    exact h2.deriv
  · intro x
    rw [Matrix.det_diagonal]
    simp [Fin.prod_univ_four]
    ring
