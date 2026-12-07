import OMAStatements.S_mo_24049
import Mathlib

/-!
Write Z_b = b X + (1 - b) Y. Since u z + u (-z) = (1 - β) z ^ 2 and the law is invariant under
negation, 2 ∫ u (Z_b) = ∫ (1 - β) Z_b ^ 2, and these functions are integrable. Pointwise,
(1 - β) Z_a ^ 2 ≤ (1 - β) Z_{1/2} ^ 2 + (a - 1/2) ((1 - β) X ^ 2 - (1 - β) Y ^ 2), and the last
term integrates to zero by swap invariance.
-/

open MeasureTheory in
theorem OMA.solution : type_of% @OMA.S_mo_24049.main := by
  intro Ω _ μ _ X Y swap neg β hs hn hXY hneg hβ u hint a
  have hu : ∀ z : ℝ, u z + u (-z) = (1 - β) * z ^ 2 := by
    intro z
    simp only [u]
    rcases lt_trichotomy z 0 with h | h | h
    · rw [if_neg (not_lt.2 h.le), if_pos (neg_pos.2 h)]
      ring
    · subst h
      simp
    · rw [if_pos h, if_neg (not_lt.2 (neg_nonpos.2 h.le))]
      ring
  have hnegZ : ∀ (b : ℝ) (w : Ω),
      b * X (neg w) + (1 - b) * Y (neg w) = -(b * X w + (1 - b) * Y w) := by
    intro b w
    rw [(hneg w).1, (hneg w).2]
    ring
  have hcomp : ∀ b : ℝ,
      Integrable (fun w => u (b * X (neg w) + (1 - b) * Y (neg w))) μ := fun b =>
    (hn.integrable_comp_emb neg.measurableEmbedding).2 (hint b)
  have hpt : ∀ (b : ℝ) (w : Ω), (1 - β) * (b * X w + (1 - b) * Y w) ^ 2 =
      u (b * X w + (1 - b) * Y w) + u (b * X (neg w) + (1 - b) * Y (neg w)) := by
    intro b w
    rw [hnegZ, hu]
  have hF : ∀ b : ℝ, Integrable (fun w => (1 - β) * (b * X w + (1 - b) * Y w) ^ 2) μ := by
    intro b
    refine ((hint b).add (hcomp b)).congr (Filter.Eventually.of_forall fun w => ?_)
    exact (hpt b w).symm
  have h2 : ∀ b : ℝ, 2 * ∫ w, u (b * X w + (1 - b) * Y w) ∂μ =
      ∫ w, (1 - β) * (b * X w + (1 - b) * Y w) ^ 2 ∂μ := by
    intro b
    have e1 : ∫ w, u (b * X (neg w) + (1 - b) * Y (neg w)) ∂μ =
        ∫ w, u (b * X w + (1 - b) * Y w) ∂μ :=
      hn.integral_comp' (fun w => u (b * X w + (1 - b) * Y w))
    have e2 : ∫ w, (1 - β) * (b * X w + (1 - b) * Y w) ^ 2 ∂μ =
        ∫ w, (u (b * X w + (1 - b) * Y w) + u (b * X (neg w) + (1 - b) * Y (neg w))) ∂μ := by
      congr 1
      funext w
      exact hpt b w
    rw [e2, integral_add (hint b) (hcomp b), e1]
    ring
  have hX : ∀ w, X (swap w) = Y w := fun w => (hXY w).1
  have hsw : ∫ w, (1 - β) * (1 * X w + (1 - 1) * Y w) ^ 2 ∂μ =
      ∫ w, (1 - β) * (0 * X w + (1 - 0) * Y w) ^ 2 ∂μ := by
    calc ∫ w, (1 - β) * (1 * X w + (1 - 1) * Y w) ^ 2 ∂μ
        = ∫ w, (1 - β) * (X w) ^ 2 ∂μ := by
          congr 1
          funext w
          ring
      _ = ∫ w, (1 - β) * (X (swap w)) ^ 2 ∂μ :=
          (hs.integral_comp' (fun w => (1 - β) * (X w) ^ 2)).symm
      _ = ∫ w, (1 - β) * (Y w) ^ 2 ∂μ := by
          congr 1
          funext w
          rw [hX]
      _ = ∫ w, (1 - β) * (0 * X w + (1 - 0) * Y w) ^ 2 ∂μ := by
          congr 1
          funext w
          ring
  have hI : Integrable (fun w => (1 - β) * ((1 / 2 : ℝ) * X w + (1 - 1 / 2 : ℝ) * Y w) ^ 2 +
      (a - 1 / 2) * ((1 - β) * (1 * X w + (1 - 1) * Y w) ^ 2 -
        (1 - β) * (0 * X w + (1 - 0) * Y w) ^ 2)) μ :=
    (hF (1 / 2)).add (((hF 1).sub (hF 0)).const_mul (a - 1 / 2))
  have hle := integral_mono (hF a) hI (fun w => by
    show (1 - β) * (a * X w + (1 - a) * Y w) ^ 2 ≤
      (1 - β) * ((1 / 2 : ℝ) * X w + (1 - 1 / 2 : ℝ) * Y w) ^ 2 +
      (a - 1 / 2) * ((1 - β) * (1 * X w + (1 - 1) * Y w) ^ 2 -
        (1 - β) * (0 * X w + (1 - 0) * Y w) ^ 2)
    nlinarith [mul_nonneg (sub_nonneg.2 hβ) (sq_nonneg ((a - 1 / 2) * (X w - Y w)))])
  have e : ∫ w, ((1 - β) * ((1 / 2 : ℝ) * X w + (1 - 1 / 2 : ℝ) * Y w) ^ 2 +
      (a - 1 / 2) * ((1 - β) * (1 * X w + (1 - 1) * Y w) ^ 2 -
        (1 - β) * (0 * X w + (1 - 0) * Y w) ^ 2)) ∂μ =
      ∫ w, (1 - β) * ((1 / 2 : ℝ) * X w + (1 - 1 / 2 : ℝ) * Y w) ^ 2 ∂μ := by
    have hJ : Integrable (fun w => (a - 1 / 2) * ((1 - β) * (1 * X w + (1 - 1) * Y w) ^ 2 -
        (1 - β) * (0 * X w + (1 - 0) * Y w) ^ 2)) μ :=
      ((hF 1).sub (hF 0)).const_mul (a - 1 / 2)
    rw [integral_add (hF (1 / 2)) hJ, integral_const_mul (a - 1 / 2),
      integral_sub (hF 1) (hF 0), hsw]
    ring
  linarith [h2 a, h2 (1 / 2), hle, e]
