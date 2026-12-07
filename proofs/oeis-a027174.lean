import OMAStatements.S_oeis_a027174
import Mathlib

open OMA.S_oeis_a027174 in
theorem OMA.solution : type_of% @OMA.S_oeis_a027174.main := by
  have hr : ∀ j : ℕ, ((2*(j+1)+4).choose (j+1) : ℚ) = (2*j+6)*(2*j+5)/((j+1)*(j+5)) * (2*j+4).choose j := by
    intro j
    have h1 := Nat.add_one_mul_choose_eq (2*j+5) j
    have h2 := Nat.choose_mul_succ_eq (2*j+4) j
    rw [show 2*j+4+1-j = j+5 by omega] at h2
    rw [div_mul_eq_mul_div, eq_div_iff (by positivity)]
    qify at h1 h2
    ring_nf at h1 h2 ⊢
    linear_combination -(j+5)*h1 - (2*j+6)*h2
  have ha : ∀ n : ℕ, (a n : ℚ) = 2*((2*(n+1)+4).choose (n+1) : ℚ) + (2*n+4).choose n - 4 := by
    intro n
    simp only [a]
    rw [show 2*(n+1)+4 = 2*n+5+1 by ring, Nat.choose_succ_succ' (2*n+5) n]
    push_cast
    ring
  intro n
  simp only
  qify
  rw [ha, ha, ha, hr (n+2), hr (n+1), hr n]
  push_cast
  field_simp
  ring
