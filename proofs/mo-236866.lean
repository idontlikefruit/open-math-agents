import OMAStatements.S_mo_236866
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_236866.main := by
  have hd (n : ℕ) : Polynomial.derivative ((Polynomial.X : Polynomial (ZMod 2)) ^ (2 * n)) = 0 := by
    simp [Polynomial.derivative_X_pow, show (2 : ZMod 2) = 0 by decide]
  refine ⟨hd, ?_⟩
  intro h
  letI := h
  let f : ℕ → LinearMap.ker (Polynomial.derivative (R := ZMod 2)) :=
    fun n => ⟨Polynomial.X ^ (2*n), hd n⟩
  letI : Finite (LinearMap.ker (Polynomial.derivative (R := ZMod 2))) := Module.finite_of_finite (ZMod 2)
  have : Finite ℕ := Finite.of_injective f (by
    intro a b hab
    simpa [f] using congrArg (fun p : Polynomial (ZMod 2) => p.natDegree) (congrArg Subtype.val hab))
  exact Infinite.false (inferInstance : Infinite ℕ)
