import OMAStatements.S_mo_72039
import Mathlib

open OMA.S_mo_72039


theorem OMA.solution : type_of% @OMA.S_mo_72039.main := by
  intro t z u ht hz h
  set w := z - (1 - u) / t with hw_def
  have hw : w ≠ 0 := by
    intro hw; rw [hw, inv_zero, neg_zero] at h; exact ht h
  have h1 : t * w = -1 := by rw [h, neg_mul, inv_mul_cancel₀ hw]
  have h2 : t * w = t * z - (1 - u) := by rw [hw_def]; field_simp
  have h3 : t * z = -u := by linear_combination h2.symm.trans h1 + 0
  rw [eq_div_iff hz]
  linear_combination t * h3
