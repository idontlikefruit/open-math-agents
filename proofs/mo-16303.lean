import OMAStatements.S_mo_16303
import Mathlib

open OMA.S_mo_16303


theorem OMA.solution : type_of% @OMA.S_mo_16303.main := by
  intro n k a T hT
  have e : ∑ i, ((k i)^2 + (k i + a i)^2) = 2 * ∑ i, (k i + a i/2)^2 + (∑ i, (a i)^2) / 2 := by
    rw [Finset.mul_sum, Finset.sum_div, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [e, ← Real.exp_add]
  congr 1
  field_simp
  ring
