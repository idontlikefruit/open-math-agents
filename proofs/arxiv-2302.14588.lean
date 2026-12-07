import OMAStatements.S_arxiv_2302_14588
import Mathlib

namespace OMA.P_arxiv_2302_14588

open OMA.S_arxiv_2302_14588

/-- Real core: bound on the vertical gap. -/
lemma abs_gap_le (lam m d fx fy a b : ℝ) (hlam : 0 < lam) (hm : 0 ≤ m)
    (hd : 0 ≤ d) (hlip : |fx - fy| ≤ m * d) (ha : fx < a) (hb : fy < b) :
    |a - b| ≤ (lam + 2 + (lam + 1) * m) * (d + |fx + (fx - a) / lam - b|) := by
  set s' := (a - fx) / lam with hs'
  have hs'pos : 0 < s' := div_pos (by linarith) hlam
  have hsa : a - fx = lam * s' := by rw [hs']; field_simp
  have hv : fx + (fx - a) / lam - b = fx - s' - b := by
    rw [hs']; ring
  rw [hv]
  set v := fx - s' - b
  have hvabs : -|v| ≤ v ∧ v ≤ |v| := ⟨neg_abs_le v, le_abs_self v⟩
  have hdel := abs_le.mp hlip
  have hs'le : s' ≤ m * d + |v| := by
    have : v = (fx - fy) - (b - fy) - s' := by simp only [v]; ring
    linarith [hdel.1, hvabs.1]
  have hu : a - b = v + (lam + 1) * s' := by
    have : a = fx + lam * s' := by linarith
    simp only [v]; rw [this]; ring
  have hk : (lam + 1) * s' ≤ (lam + 1) * (m * d + |v|) :=
    mul_le_mul_of_nonneg_left hs'le (by linarith)
  have hmd : 0 ≤ m * d := mul_nonneg hm hd
  have habsv : 0 ≤ |v| := abs_nonneg v
  rw [abs_le]
  constructor
  · nlinarith [mul_pos (show (0:ℝ) < lam + 1 by linarith) hs'pos,
      mul_nonneg (show (0:ℝ) ≤ lam + 2 + (lam + 1) * m by positivity) hd,
      mul_nonneg (show (0:ℝ) ≤ lam + 1 + (lam + 1) * m by positivity) habsv]
  · nlinarith [mul_nonneg (show (0:ℝ) ≤ lam + 1 by linarith) hd,
      mul_nonneg (show (0:ℝ) ≤ lam + 1 by linarith) habsv, hm, hd]

/-- Squared form. -/
lemma sq_bound (K d u v : ℝ) (hu : |u| ≤ K * (d + |v|)) :
    d ^ 2 + u ^ 2 ≤ (1 + 2 * K ^ 2) ^ 2 * (d ^ 2 + v ^ 2) := by
  have h0 : 0 ≤ |u| := abs_nonneg u
  have h1 : u ^ 2 ≤ (K * (d + |v|)) ^ 2 := by
    rw [← sq_abs u]; exact pow_le_pow_left₀ h0 hu 2
  have h2 : (d + |v|) ^ 2 ≤ 2 * (d ^ 2 + v ^ 2) := by
    have := sq_abs v
    nlinarith [sq_nonneg (d - |v|)]
  have h3 : u ^ 2 ≤ 2 * K ^ 2 * (d ^ 2 + v ^ 2) := by
    have : (K * (d + |v|)) ^ 2 = K ^ 2 * (d + |v|) ^ 2 := by ring
    nlinarith [sq_nonneg K]
  have hY : 0 ≤ d ^ 2 + v ^ 2 := by positivity
  have hC : 1 + 2 * K ^ 2 ≤ (1 + 2 * K ^ 2) ^ 2 := by nlinarith [sq_nonneg K]
  nlinarith [mul_le_mul_of_nonneg_right hC hY]

theorem solution_main : type_of% @OMA.S_arxiv_2302_14588.main := by
  intro lam hlam M
  set K : ℝ := lam + 2 + (lam + 1) * (M : ℝ) with hKdef
  have hM : (0 : ℝ) ≤ (M : ℝ) := M.2
  have hK : 0 ≤ K := by rw [hKdef]; positivity
  refine ⟨1 + 2 * K ^ 2, by positivity, ?_⟩
  intro n f hf x y a b ha hb
  have hlip : |f x - f y| ≤ (M : ℝ) * dist x y := by
    have := hf.dist_le_mul x y
    rwa [Real.dist_eq] at this
  have hd : 0 ≤ dist x y := dist_nonneg
  have hgap := abs_gap_le lam (M : ℝ) (dist x y) (f x) (f y) a b hlam hM hd hlip ha hb
  have hsq := sq_bound K (dist x y) (a - b) (f x + (f x - a) / lam - b) hgap
  unfold separation
  have hCpos : (0 : ℝ) ≤ 1 + 2 * K ^ 2 := by positivity
  calc Real.sqrt (dist x y ^ 2 + (a - b) ^ 2)
      ≤ Real.sqrt ((1 + 2 * K ^ 2) ^ 2 *
          (dist x y ^ 2 + (f x + (f x - a) / lam - b) ^ 2)) := Real.sqrt_le_sqrt hsq
    _ = (1 + 2 * K ^ 2) * Real.sqrt (dist x y ^ 2 + (f x + (f x - a) / lam - b) ^ 2) := by
        rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hCpos]

end OMA.P_arxiv_2302_14588

theorem OMA.solution : type_of% @OMA.S_arxiv_2302_14588.main :=
  OMA.P_arxiv_2302_14588.solution_main
