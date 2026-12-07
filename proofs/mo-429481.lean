import OMAStatements.S_mo_429481
import Mathlib

/-!
# Proof for MathOverflow 429481: Polynomial global frame of `TS² ⊕ TS²`

We prove `OMA.S_mo_429481.main`:
1. Every entry of `frame` is a polynomial in `x 0, x 1, x 2`, hence `ContDiff ℝ ⊤`.
2. For `x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 = 1`, every column of `frame x` lies in `tangentPair x`.
3. Symbolically `(frame x)ᵀ * (frame x) = (1 + x 2 ^ 2) • I₄` and
   `frame x * (frame x)ᵀ = (1 + x 2 ^ 2) • P_{tangentPair x}`, giving existence and uniqueness
   of `v` with `frame x *ᵥ v = w` for every `w` satisfying `tangentPair x w`.
-/

namespace OMA.P_mo_429481

open OMA.S_mo_429481
open Matrix

private lemma frame_mulVec_0 (x : Fin 3 → ℝ) (v : Fin 4 → ℝ) :
    (frame x *ᵥ v) 0 = (1 - x 0 * x 0) * v 0 + (x 0 * x 1) * v 1 - x 2 * v 3 := by
  simp [frame, mulVec, dotProduct, Fin.sum_univ_four]; ring

private lemma frame_mulVec_1 (x : Fin 3 → ℝ) (v : Fin 4 → ℝ) :
    (frame x *ᵥ v) 1 = -(x 0 * x 1) * v 0 + (x 1 * x 1 - 1) * v 1 + x 2 * v 2 := by
  simp [frame, mulVec, dotProduct, Fin.sum_univ_four]

private lemma frame_mulVec_2 (x : Fin 3 → ℝ) (v : Fin 4 → ℝ) :
    (frame x *ᵥ v) 2 = -(x 0 * x 2) * v 0 + (x 1 * x 2) * v 1 - x 1 * v 2 + x 0 * v 3 := by
  simp [frame, mulVec, dotProduct, Fin.sum_univ_four]; ring

private lemma frame_mulVec_3 (x : Fin 3 → ℝ) (v : Fin 4 → ℝ) :
    (frame x *ᵥ v) 3 = -(x 0 * x 1) * v 0 + (1 - x 0 * x 0) * v 1 + x 2 * v 2 := by
  simp [frame, mulVec, dotProduct, Fin.sum_univ_four]

private lemma frame_mulVec_4 (x : Fin 3 → ℝ) (v : Fin 4 → ℝ) :
    (frame x *ᵥ v) 4 = (1 - x 1 * x 1) * v 0 - (x 0 * x 1) * v 1 + x 2 * v 3 := by
  simp [frame, mulVec, dotProduct, Fin.sum_univ_four]; ring

private lemma frame_mulVec_5 (x : Fin 3 → ℝ) (v : Fin 4 → ℝ) :
    (frame x *ᵥ v) 5 = -(x 1 * x 2) * v 0 - (x 0 * x 2) * v 1 - x 0 * v 2 - x 1 * v 3 := by
  simp [frame, mulVec, dotProduct, Fin.sum_univ_four]; ring

private lemma frame_contDiff (i : Fin 6) (j : Fin 4) :
    ContDiff ℝ ⊤ (fun x : Fin 3 → ℝ => frame x i j) := by
  have h0 : ContDiff ℝ ⊤ (fun x : Fin 3 → ℝ => x 0) := contDiff_apply ℝ ℝ 0
  have h1 : ContDiff ℝ ⊤ (fun x : Fin 3 → ℝ => x 1) := contDiff_apply ℝ ℝ 1
  have h2 : ContDiff ℝ ⊤ (fun x : Fin 3 → ℝ => x 2) := contDiff_apply ℝ ℝ 2
  have hi : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 := by revert i; decide
  have hj : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by revert j; decide
  rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases hj with rfl | rfl | rfl | rfl
  · rw [show (fun x => frame x 0 0) = fun x => 1 - x 0 * x 0 from rfl]
    exact contDiff_const.sub (h0.mul h0)
  · rw [show (fun x => frame x 0 1) = fun x => x 0 * x 1 from rfl]
    exact h0.mul h1
  · rw [show (fun x => frame x 0 2) = fun _ => 0 from rfl]
    exact contDiff_const
  · rw [show (fun x => frame x 0 3) = fun x => -x 2 from rfl]
    exact h2.neg
  · rw [show (fun x => frame x 1 0) = fun x => -x 0 * x 1 from rfl]
    exact h0.neg.mul h1
  · rw [show (fun x => frame x 1 1) = fun x => x 1 * x 1 - 1 from rfl]
    exact (h1.mul h1).sub contDiff_const
  · rw [show (fun x => frame x 1 2) = fun x => x 2 from rfl]
    exact h2
  · rw [show (fun x => frame x 1 3) = fun _ => 0 from rfl]
    exact contDiff_const
  · rw [show (fun x => frame x 2 0) = fun x => -x 0 * x 2 from rfl]
    exact h0.neg.mul h2
  · rw [show (fun x => frame x 2 1) = fun x => x 1 * x 2 from rfl]
    exact h1.mul h2
  · rw [show (fun x => frame x 2 2) = fun x => -x 1 from rfl]
    exact h1.neg
  · rw [show (fun x => frame x 2 3) = fun x => x 0 from rfl]
    exact h0
  · rw [show (fun x => frame x 3 0) = fun x => -x 0 * x 1 from rfl]
    exact h0.neg.mul h1
  · rw [show (fun x => frame x 3 1) = fun x => 1 - x 0 * x 0 from rfl]
    exact contDiff_const.sub (h0.mul h0)
  · rw [show (fun x => frame x 3 2) = fun x => x 2 from rfl]
    exact h2
  · rw [show (fun x => frame x 3 3) = fun _ => 0 from rfl]
    exact contDiff_const
  · rw [show (fun x => frame x 4 0) = fun x => 1 - x 1 * x 1 from rfl]
    exact contDiff_const.sub (h1.mul h1)
  · rw [show (fun x => frame x 4 1) = fun x => -x 0 * x 1 from rfl]
    exact h0.neg.mul h1
  · rw [show (fun x => frame x 4 2) = fun _ => 0 from rfl]
    exact contDiff_const
  · rw [show (fun x => frame x 4 3) = fun x => x 2 from rfl]
    exact h2
  · rw [show (fun x => frame x 5 0) = fun x => -x 1 * x 2 from rfl]
    exact h1.neg.mul h2
  · rw [show (fun x => frame x 5 1) = fun x => -x 0 * x 2 from rfl]
    exact h0.neg.mul h2
  · rw [show (fun x => frame x 5 2) = fun x => -x 0 from rfl]
    exact h0.neg
  · rw [show (fun x => frame x 5 3) = fun x => -x 1 from rfl]
    exact h1.neg

private lemma main_body :
    (∀ i j, ContDiff ℝ ⊤ (fun x : Fin 3 → ℝ => frame x i j)) ∧
    ∀ x : Fin 3 → ℝ, x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 = 1 →
      (∀ v, tangentPair x (frame x *ᵥ v)) ∧
      (∀ w, tangentPair x w → ∃! v, frame x *ᵥ v = w) := by
  refine ⟨frame_contDiff, fun x hx => ⟨fun v => ?_, fun w hw => ?_⟩⟩
  · refine ⟨?_, ?_⟩
    · rw [frame_mulVec_0, frame_mulVec_1, frame_mulVec_2]
      linear_combination (-(x 0 * v 0) + x 1 * v 1) * hx
    · rw [frame_mulVec_3, frame_mulVec_4, frame_mulVec_5]
      linear_combination -(x 1 * v 0 + x 0 * v 1) * hx
  · let d : ℝ := 1 + x 2 ^ 2
    have hd_pos : 0 < d := by positivity
    have hd_ne : d ≠ 0 := hd_pos.ne'
    let rhs : Fin 4 → ℝ := ![
      (1 - x 0 * x 0) * w 0 - x 0 * x 1 * w 1 - x 0 * x 2 * w 2 -
        x 0 * x 1 * w 3 + (1 - x 1 * x 1) * w 4 - x 1 * x 2 * w 5,
      x 0 * x 1 * w 0 + (x 1 * x 1 - 1) * w 1 + x 1 * x 2 * w 2 +
        (1 - x 0 * x 0) * w 3 - x 0 * x 1 * w 4 - x 0 * x 2 * w 5,
      x 2 * w 1 - x 1 * w 2 + x 2 * w 3 - x 0 * w 5,
      -(x 2 * w 0) + x 0 * w 2 + x 2 * w 4 - x 1 * w 5]
    let v : Fin 4 → ℝ := fun j => rhs j / d
    have hw1 : x 0 * w 0 + x 1 * w 1 + x 2 * w 2 = 0 := hw.1
    have hw2 : x 0 * w 3 + x 1 * w 4 + x 2 * w 5 = 0 := hw.2
    refine ⟨v, ?_, fun u hu => ?_⟩
    · ext i
      have hi : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 := by revert i; decide
      rcases hi with rfl | rfl | rfl | rfl | rfl | rfl
      · rw [frame_mulVec_0]
        dsimp [v, rhs]
        field_simp [hd_ne]
        dsimp [d]
        linear_combination (-w 4) * hx + (x 0 * (x 0 ^ 2 + x 1 ^ 2 - 2)) * hw1
      · rw [frame_mulVec_1]
        dsimp [v, rhs]
        field_simp [hd_ne]
        dsimp [d]
        linear_combination (w 3) * hx + (x 1 * (x 0 ^ 2 + x 1 ^ 2 - 2)) * hw1
      · rw [frame_mulVec_2]
        dsimp [v, rhs]
        field_simp [hd_ne]
        dsimp [d]
        linear_combination (w 2) * hx + (x 2 * (x 0 ^ 2 + x 1 ^ 2 - 2)) * hw1
      · rw [frame_mulVec_3]
        dsimp [v, rhs]
        field_simp [hd_ne]
        dsimp [d]
        linear_combination (w 1) * hx + (x 0 * (x 0 ^ 2 + x 1 ^ 2 - 2)) * hw2
      · rw [frame_mulVec_4]
        dsimp [v, rhs]
        field_simp [hd_ne]
        dsimp [d]
        linear_combination (-w 0) * hx + (x 1 * (x 0 ^ 2 + x 1 ^ 2 - 2)) * hw2
      · rw [frame_mulVec_5]
        dsimp [v, rhs]
        field_simp [hd_ne]
        dsimp [d]
        linear_combination (w 5) * hx + (x 2 * (x 0 ^ 2 + x 1 ^ 2 - 2)) * hw2
    · have h0 := congrFun hu 0
      have h1 := congrFun hu 1
      have h2 := congrFun hu 2
      have h3 := congrFun hu 3
      have h4 := congrFun hu 4
      have h5 := congrFun hu 5
      rw [frame_mulVec_0] at h0
      rw [frame_mulVec_1] at h1
      rw [frame_mulVec_2] at h2
      rw [frame_mulVec_3] at h3
      rw [frame_mulVec_4] at h4
      rw [frame_mulVec_5] at h5
      ext j
      have hj : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by revert j; decide
      rcases hj with rfl | rfl | rfl | rfl
      · apply mul_right_cancel₀ hd_ne
        dsimp [v, rhs, d]
        rw [div_mul_cancel₀ _ hd_ne]
        linear_combination (1 - x 0 * x 0) * h0 - (x 0 * x 1) * h1 - (x 0 * x 2) * h2 -
          (x 0 * x 1) * h3 + (1 - x 1 * x 1) * h4 - (x 1 * x 2) * h5 -
          ((x 0 ^ 2 + x 1 ^ 2 - 1) * u 0) * hx
      · apply mul_right_cancel₀ hd_ne
        dsimp [v, rhs, d]
        rw [div_mul_cancel₀ _ hd_ne]
        linear_combination (x 0 * x 1) * h0 + (x 1 * x 1 - 1) * h1 + (x 1 * x 2) * h2 +
          (1 - x 0 * x 0) * h3 - (x 0 * x 1) * h4 - (x 0 * x 2) * h5 -
          ((x 0 ^ 2 + x 1 ^ 2 - 1) * u 1) * hx
      · apply mul_right_cancel₀ hd_ne
        dsimp [v, rhs, d]
        rw [div_mul_cancel₀ _ hd_ne]
        linear_combination x 2 * h1 - x 1 * h2 + x 2 * h3 - x 0 * h5 - u 2 * hx
      · apply mul_right_cancel₀ hd_ne
        dsimp [v, rhs, d]
        rw [div_mul_cancel₀ _ hd_ne]
        linear_combination -(x 2) * h0 + x 0 * h2 + x 2 * h4 - x 1 * h5 - u 3 * hx

end OMA.P_mo_429481

theorem OMA.solution : type_of% @OMA.S_mo_429481.main :=
  OMA.P_mo_429481.main_body
