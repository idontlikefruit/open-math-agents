import OMAStatements.S_arxiv_2208_10595
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2208_10595.main := by
  intro a b c ha hab hbc h hc
  by_contra hcon
  push Not at hcon
  have hb2 : 2 ≤ b := by
    by_contra hb
    push Not at hb
    have hb1 : b = 1 := by omega
    have ha1 : a = 1 := by omega
    subst hb1; subst ha1
    have : c * c + 2 = 3 * c := by nlinarith
    nlinarith
  -- in ℤ: c * (3ab - c) = a^2 + b^2 with b ≤ c ≤ ab + 1
  have hz : ((a:ℤ) ^ 2 + (b:ℤ) ^ 2 + (c:ℤ) ^ 2 = 3 * a * b * c) := by exact_mod_cast h
  have h1 : (b:ℤ) ≤ c := by exact_mod_cast hbc
  have h2 : (c:ℤ) ≤ a * b + 1 := by exact_mod_cast hcon
  have h3 : (a:ℤ) ≤ b := by exact_mod_cast hab
  have h4 : (1:ℤ) ≤ a := by exact_mod_cast ha
  have h5 : (2:ℤ) ≤ b := by exact_mod_cast hb2
  -- c' = 3ab - c ≥ 2ab - 1 and c * c' = a^2 + b^2
  have hcc : (c:ℤ) * (3 * a * b - c) = a ^ 2 + b ^ 2 := by linear_combination (-1 : ℤ) * hz
  have hc' : (2:ℤ) * a * b - 1 ≤ 3 * a * b - c := by linarith
  have hpos : (0:ℤ) ≤ 2 * a * b - 1 := by nlinarith
  have k1 : (b:ℤ) * (2 * a * b - 1) ≤ c * (3 * a * b - c) :=
    mul_le_mul h1 hc' hpos (by linarith)
  nlinarith [mul_nonneg (by linarith : (0:ℤ) ≤ b - 2) (by linarith : (0:ℤ) ≤ b), mul_nonneg (by linarith : (0:ℤ) ≤ a - 1) (by nlinarith : (0:ℤ) ≤ b * b), mul_le_mul_of_nonneg_left h3 (by linarith : (0:ℤ) ≤ a),
    mul_le_mul_of_nonneg_left h3 (by linarith : (0:ℤ) ≤ b)]
