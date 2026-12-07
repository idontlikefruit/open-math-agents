import OMAStatements.S_mo_210266
import Mathlib

open PowerSeries Finset
open scoped PowerSeries.WithPiTopology

lemma P210_key (n j : ℕ) (hj : j ≤ n) :
    ((n - j + 1).ascFactorial j : ℚ) / ((j + 1).factorial : ℚ) =
      (n.choose j : ℚ) / ((j : ℚ) + 1) := by
  have h1 : (n - j).factorial * (n - j + 1).ascFactorial j = n.factorial := by
    rw [Nat.factorial_mul_ascFactorial, Nat.sub_add_cancel hj]
  have h2 : n.choose j * j.factorial * (n - j).factorial = n.factorial :=
    Nat.choose_mul_factorial_mul_factorial hj
  have h1' : ((n - j).factorial : ℚ) * ((n - j + 1).ascFactorial j : ℚ) = n.factorial := by
    exact_mod_cast h1
  have h2' : (n.choose j : ℚ) * j.factorial * (n - j).factorial = n.factorial := by
    exact_mod_cast h2
  have h3 : ((j + 1).factorial : ℚ) = ((j : ℚ) + 1) * j.factorial := by
    rw [Nat.factorial_succ]; push_cast; ring
  have hf : ((n - j).factorial : ℚ) ≠ 0 := by positivity
  have hjf : (j.factorial : ℚ) ≠ 0 := by positivity
  rw [h3, div_eq_div_iff (by positivity) (by positivity)]
  apply mul_left_cancel₀ hf
  linear_combination ((j : ℚ) + 1) * h1' - ((j : ℚ) + 1) * h2'

theorem OMA.solution : type_of% @OMA.S_mo_210266.main := by
  intro f g hg
  rw [PowerSeries.WithPiTopology.hasSum_iff_hasSum_coeff]
  intro n
  have htarget : coeff n (OMA.S_mo_210266.krewerasOGF f g - C (coeff 0 f)) =
      ∑ j ∈ range n, coeff (j+1) f * (n.choose j : ℚ) / (j+1 : ℚ) * coeff n (g^(j+1)) := by
    simp [OMA.S_mo_210266.krewerasOGF]
  rw [htarget]
  have hterm : ∀ j, coeff n (C (coeff (j+1) f / ((j+1).factorial : ℚ)) *
      (X^j * ((derivative ℚ)^[j]) (g^(j+1)))) =
      if j ≤ n then coeff (j+1) f / ((j+1).factorial : ℚ) *
        ((n - j + 1).ascFactorial j * coeff n (g^(j+1))) else 0 := by
    intro j
    rw [coeff_C_mul, coeff_X_pow_mul']
    split_ifs with h
    · rw [coeff_iterate_derivative, Nat.sub_add_cancel h]
    · rw [mul_zero]
  simp only [hterm]
  have hsum : ∑ j ∈ range n, coeff (j+1) f * (n.choose j : ℚ) / (j+1 : ℚ) * coeff n (g^(j+1)) =
      ∑ j ∈ range n, (if j ≤ n then coeff (j+1) f / ((j+1).factorial : ℚ) *
        ((n - j + 1).ascFactorial j * coeff n (g^(j+1))) else 0) := by
    refine sum_congr rfl fun j hj => ?_
    simp only [mem_range] at hj
    rw [if_pos hj.le]
    have := P210_key n j hj.le
    rw [show coeff (j + 1) f / ((j+1).factorial : ℚ) * (((n - j + 1).ascFactorial j : ℚ) *
      coeff n (g^(j+1))) = coeff (j+1) f * (((n - j + 1).ascFactorial j : ℚ) /
      ((j+1).factorial : ℚ)) * coeff n (g^(j+1)) by ring, this]
    ring
  rw [hsum]
  apply hasSum_sum_of_ne_finset_zero
  intro j hj
  simp only [mem_range, not_lt] at hj
  split_ifs with h
  · have hjn : j = n := le_antisymm h hj
    subst hjn
    have hord : ((j + 1 : ℕ) : ℕ∞) ≤ (g ^ (j + 1)).order := by
      have := le_order_pow_of_constantCoeff_eq_zero (j + 1) hg
      simpa using this
    rw [coeff_of_lt_order j (lt_of_lt_of_le (by exact_mod_cast Nat.lt_succ_self j) hord)]
    simp
  · rfl
