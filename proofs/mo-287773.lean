import OMAStatements.S_mo_287773
import Mathlib
open Polynomial

theorem OMA.solution : type_of% @OMA.S_mo_287773.main := by
  have hs : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs0 : 0 < Real.sqrt 2 := by positivity
  have r0 : OMA.S_mo_287773.rts 0 = Real.sqrt 2 := rfl
  have r1 : OMA.S_mo_287773.rts 1 = Real.sqrt 2 := rfl
  have r2 : OMA.S_mo_287773.rts 2 = -Real.sqrt 2 := rfl
  have r3 : OMA.S_mo_287773.rts 3 = -Real.sqrt 2 := rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hC : (C (Real.sqrt 2) : ℝ[X]) ^ 2 = 2 := by
      rw [← C_pow, hs]; rfl
    rw [Fin.prod_univ_four, r0, r1, r2, r3]
    simp only [Polynomial.map_pow, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_ofNat,
      C_neg]
    linear_combination (-(2 * X ^ 2 - (C (Real.sqrt 2)) ^ 2 - 2)) * hC
  · intro i
    fin_cases i <;> simp [OMA.S_mo_287773.rts, irrational_sqrt_two, irrational_sqrt_two.neg]
  · apply Finset.prod_eq_zero (Finset.mem_univ 0)
    apply Finset.prod_eq_zero (i := 1) (by decide)
    simp [OMA.S_mo_287773.rts]
  · rintro ⟨c, hc, hall⟩
    have pell : ∀ k : ℕ, ∃ m n : ℕ, k ≤ n ∧ 0 < n ∧ (m : ℝ) ^ 2 = 2 * (n : ℝ) ^ 2 + 1 := by
      intro k
      induction k with
      | zero => exact ⟨3, 2, by norm_num, by norm_num, by norm_num⟩
      | succ k ih =>
        obtain ⟨m, n, hk, hn, h⟩ := ih
        refine ⟨3 * m + 4 * n, 2 * m + 3 * n, by omega, by omega, ?_⟩
        push_cast
        linear_combination h
    obtain ⟨K, hK⟩ := exists_nat_gt ((3 / c) ^ 3)
    obtain ⟨m, n, hKn, hn, hmn⟩ := pell K
    have hnR : (0 : ℝ) < n := by exact_mod_cast hn
    have hm0 : (0 : ℝ) ≤ m := by positivity
    -- distance estimate
    have hd : |Real.sqrt 2 * n - m| ≤ 1 / (Real.sqrt 2 * n) := by
      have hprod : (Real.sqrt 2 * n - m) * (Real.sqrt 2 * n + m) = -1 := by
        linear_combination (n : ℝ) ^ 2 * hs - hmn
      have hpos : 0 < Real.sqrt 2 * n + m := by positivity
      have habs : |Real.sqrt 2 * n - m| * (Real.sqrt 2 * n + m) = 1 := by
        rw [← abs_of_pos hpos, ← abs_mul, hprod]; norm_num
      rw [le_div_iff₀ (by positivity)]
      nlinarith [abs_nonneg (Real.sqrt 2 * n - m)]
    have hsum : ∑ i, |OMA.S_mo_287773.rts i * n - round (OMA.S_mo_287773.rts i * n)| ≤
        4 * |Real.sqrt 2 * n - m| := by
      have h1 := round_le (Real.sqrt 2 * n) m
      have h2 := round_le (-Real.sqrt 2 * n) (-(m : ℤ))
      have e : |-Real.sqrt 2 * n - ((-(m : ℤ) : ℤ) : ℝ)| = |Real.sqrt 2 * n - m| := by
        rw [show -Real.sqrt 2 * n - ((-(m : ℤ) : ℤ) : ℝ) = -(Real.sqrt 2 * n - m) by
          push_cast; ring, abs_neg]
      rw [e] at h2
      rw [Fin.sum_univ_four, r0, r1, r2, r3]
      push_cast at h1
      linarith
    have key := hall n hn
    -- c * n^(-1/3) ≤ 4 / (√2 n)
    set t : ℝ := (n : ℝ) ^ (1 / 3 : ℝ) with ht
    have ht0 : 0 < t := Real.rpow_pos_of_pos hnR _
    have ht3 : t ^ 3 = n := by
      rw [ht, ← Real.rpow_natCast, ← Real.rpow_mul hnR.le]; norm_num
    have hneg : (n : ℝ) ^ (-(1 / 3 : ℝ)) = 1 / t := by
      rw [Real.rpow_neg hnR.le, ← ht, one_div]
    rw [hneg] at key
    have hbound : c * (1 / t) ≤ 4 * (1 / (Real.sqrt 2 * n)) := by
      have := mul_le_mul_of_nonneg_left hd (by norm_num : (0:ℝ) ≤ 4)
      linarith
    -- t > 3 / c
    have hKR : (3 / c) ^ 3 < (n : ℝ) := lt_of_lt_of_le hK (by exact_mod_cast hKn)
    have ht3c : 3 / c < t := by
      by_contra hle
      push Not at hle
      have : t ^ 3 ≤ (3 / c) ^ 3 := pow_le_pow_left₀ ht0.le hle 3
      linarith
    have ht1 : 1 ≤ t := by
      rw [← Real.one_rpow (1 / 3 : ℝ), ht]
      exact Real.rpow_le_rpow (by norm_num) (by exact_mod_cast hn) (by norm_num)
    have hs1 : 1 < Real.sqrt 2 := by
      rw [show (1:ℝ) = Real.sqrt 1 by simp]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    -- from hbound: c * t^2 * √2 ≤ 4
    have h3 : c * t ^ 2 * Real.sqrt 2 ≤ 4 := by
      rw [← ht3] at hbound
      have hden : 0 < Real.sqrt 2 * t ^ 3 := by positivity
      rw [mul_one_div, mul_one_div, div_le_div_iff₀ ht0 hden] at hbound
      nlinarith
    have hct : 3 < c * t := by
      rw [div_lt_iff₀ hc] at ht3c
      linarith
    nlinarith [mul_le_mul_of_nonneg_left ht1 (le_of_lt (lt_trans (by norm_num) hct))]
