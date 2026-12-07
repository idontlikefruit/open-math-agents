import OMAStatements.S_mo_199245
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_199245.main := by
  intro x y
  constructor
  · rintro ⟨h1, h2⟩
    subst h1
    have h : (y - 2) * (y + 1) ^ 2 = 0 := by linear_combination h2
    rcases mul_eq_zero.1 h with h | h
    · have hy : y = 2 := by linear_combination h
      subst hy
      left
      norm_num
    · have hy : y + 1 = 0 := pow_eq_zero_iff (by norm_num) |>.1 h
      have hy' : y = -1 := by linear_combination hy
      subst hy'
      right
      norm_num
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> norm_num
