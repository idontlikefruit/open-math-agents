import OMAStatements.S_mo_311826
import Mathlib

/-!
A group homomorphism from a finite group to the integers is trivial.
-/

theorem OMA.solution : type_of% @OMA.S_mo_311826.main := by
  intro G _ _ f h g
  have hone : f 1 = 0 := by
    have := h 1 1
    simpa using this
  have hpow : ∀ n : ℕ, f (g ^ n) = n * f g := by
    intro n
    induction n with
    | zero => simpa using hone
    | succ k ih => rw [pow_succ, h, ih]; push_cast; ring
  have ho := hpow (orderOf g)
  rw [pow_orderOf_eq_one, hone] at ho
  have hpos : (0 : ℤ) < (orderOf g : ℤ) := by exact_mod_cast orderOf_pos g
  rcases mul_eq_zero.mp ho.symm with hz | hz
  · omega
  · exact hz
