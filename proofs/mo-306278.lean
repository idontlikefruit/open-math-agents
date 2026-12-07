import OMAStatements.S_mo_306278
import Mathlib

/-!
# Proof of mo-306278: Failure of Palais-Smale for F on R^2

We choose critical base coordinates `x₁, x₂` via `Real.arccos` where `gradF (x₁, x₂) = (0, 0)`,
and shift along integer periods `x n = (x₁ - ⌊√2 * (n + 1)⌋, x₂ + (n + 1))`. By periodicity of
`cos`, `gradF (x n) = 0` for all `n`; by the fractional-part identity `√2*(n+1) - ⌊√2*(n+1)⌋ ∈ [0, 1)`,
`|F (x n)|` remains uniformly bounded; yet `(x n).2 → ∞`, precluding any convergent subsequence.
-/

namespace OMA.P_mo_306278

open OMA.S_mo_306278 Filter
open scoped Topology

theorem main_proof : type_of% @OMA.S_mo_306278.main := by
  intro hps
  have hpi0 : (0 : ℝ) < 2 * Real.pi := by positivity
  have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hsq2_nn : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
  have hsq2_lt : Real.sqrt 2 < 2 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  have h1_lo : -1 ≤ -1 / (2 * Real.pi) := by
    rw [neg_div, neg_le_neg_iff, div_le_one hpi0]
    linarith
  have h1_hi : -1 / (2 * Real.pi) ≤ 1 := by
    have : -1 / (2 * Real.pi) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by norm_num) hpi0.le
    linarith
  have h2_lo : -1 ≤ -Real.sqrt 2 / (2 * Real.pi) := by
    rw [neg_div, neg_le_neg_iff, div_le_one hpi0]
    linarith
  have h2_hi : -Real.sqrt 2 / (2 * Real.pi) ≤ 1 := by
    have : -Real.sqrt 2 / (2 * Real.pi) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hsq2_nn) hpi0.le
    linarith
  let x₁ : ℝ := Real.arccos (-1 / (2 * Real.pi)) / (2 * Real.pi)
  let x₂ : ℝ := Real.arccos (-Real.sqrt 2 / (2 * Real.pi)) / (2 * Real.pi)
  have hx₁ : Real.cos (2 * Real.pi * x₁) = -1 / (2 * Real.pi) := by
    have heq : 2 * Real.pi * x₁ = Real.arccos (-1 / (2 * Real.pi)) := by
      dsimp [x₁]
      field_simp [hpi0.ne']
    rw [heq, Real.cos_arccos h1_lo h1_hi]
  have hx₂ : Real.cos (2 * Real.pi * x₂) = -Real.sqrt 2 / (2 * Real.pi) := by
    have heq : 2 * Real.pi * x₂ = Real.arccos (-Real.sqrt 2 / (2 * Real.pi)) := by
      dsimp [x₂]
      field_simp [hpi0.ne']
    rw [heq, Real.cos_arccos h2_lo h2_hi]
  let x : ℕ → ℝ × ℝ := fun n =>
    (x₁ - (⌊Real.sqrt 2 * (n + 1 : ℝ)⌋ : ℝ), x₂ + (n + 1 : ℝ))
  have hbdd : ∃ C : ℝ, ∀ n : ℕ, |F (x n)| ≤ C := by
    refine ⟨|x₁ + Real.sqrt 2 * x₂| + 3, fun n => ?_⟩
    have hlin : (x n).1 + Real.sqrt 2 * (x n).2 =
        (x₁ + Real.sqrt 2 * x₂) + Int.fract (Real.sqrt 2 * (n + 1 : ℝ)) := by
      dsimp [x]
      rw [Int.fract]
      ring
    have hfr0 : 0 ≤ Int.fract (Real.sqrt 2 * (n + 1 : ℝ)) := Int.fract_nonneg _
    have hfr1 : Int.fract (Real.sqrt 2 * (n + 1 : ℝ)) < 1 := Int.fract_lt_one _
    have hs1 : |Real.sin (2 * Real.pi * (x n).1)| ≤ 1 := Real.abs_sin_le_one _
    have hs2 : |Real.sin (2 * Real.pi * (x n).2)| ≤ 1 := Real.abs_sin_le_one _
    dsimp [F]
    rw [show (x n).1 + Real.sqrt 2 * (x n).2 + Real.sin (2 * Real.pi * (x n).1) +
        Real.sin (2 * Real.pi * (x n).2) =
        (x₁ + Real.sqrt 2 * x₂) + (Int.fract (Real.sqrt 2 * (n + 1 : ℝ)) +
          Real.sin (2 * Real.pi * (x n).1) + Real.sin (2 * Real.pi * (x n).2)) by
      rw [hlin]; ring]
    calc |(x₁ + Real.sqrt 2 * x₂) + (Int.fract (Real.sqrt 2 * (n + 1 : ℝ)) +
            Real.sin (2 * Real.pi * (x n).1) + Real.sin (2 * Real.pi * (x n).2))|
        ≤ |x₁ + Real.sqrt 2 * x₂| + |Int.fract (Real.sqrt 2 * (n + 1 : ℝ)) +
            Real.sin (2 * Real.pi * (x n).1) + Real.sin (2 * Real.pi * (x n).2)| :=
            abs_add_le _ _
      _ ≤ |x₁ + Real.sqrt 2 * x₂| + (|Int.fract (Real.sqrt 2 * (n + 1 : ℝ))| +
            |Real.sin (2 * Real.pi * (x n).1)| + |Real.sin (2 * Real.pi * (x n).2)|) := by
            gcongr
            calc |Int.fract (Real.sqrt 2 * (n + 1 : ℝ)) + Real.sin (2 * Real.pi * (x n).1) +
                    Real.sin (2 * Real.pi * (x n).2)|
                ≤ |Int.fract (Real.sqrt 2 * (n + 1 : ℝ)) + Real.sin (2 * Real.pi * (x n).1)| +
                    |Real.sin (2 * Real.pi * (x n).2)| := abs_add_le _ _
              _ ≤ |Int.fract (Real.sqrt 2 * (n + 1 : ℝ))| + |Real.sin (2 * Real.pi * (x n).1)| +
                    |Real.sin (2 * Real.pi * (x n).2)| := by gcongr; exact abs_add_le _ _
      _ ≤ |x₁ + Real.sqrt 2 * x₂| + 3 := by
            rw [abs_of_nonneg hfr0]
            linarith
  have hgrad0 : ∀ n : ℕ, gradF (x n) = (0, 0) := by
    intro n
    have hc1 : Real.cos (2 * Real.pi * (x n).1) = -1 / (2 * Real.pi) := by
      have heq : 2 * Real.pi * (x n).1 =
          2 * Real.pi * x₁ + ((-⌊Real.sqrt 2 * (n + 1 : ℝ)⌋ : ℤ) : ℝ) * (2 * Real.pi) := by
        dsimp [x]
        push_cast
        ring
      rw [heq, Real.cos_add_int_mul_two_pi, hx₁]
    have hc2 : Real.cos (2 * Real.pi * (x n).2) = -Real.sqrt 2 / (2 * Real.pi) := by
      have heq : 2 * Real.pi * (x n).2 =
          2 * Real.pi * x₂ + (((n + 1 : ℕ) : ℤ) : ℝ) * (2 * Real.pi) := by
        dsimp [x]
        push_cast
        ring
      rw [heq, Real.cos_add_int_mul_two_pi, hx₂]
    dsimp [gradF]
    rw [hc1, hc2]
    ext <;> dsimp <;> field_simp [hpi0.ne'] <;> ring
  have hgrad_lim : Tendsto (fun n : ℕ => gradF (x n)) atTop (𝓝 0) := by
    simp_rw [hgrad0]
    exact tendsto_const_nhds
  rcases hps x hbdd hgrad_lim with ⟨φ, hφ_mono, y, hy⟩
  have hy2 : Tendsto (fun n : ℕ => (x (φ n)).2) atTop (𝓝 y.2) :=
    continuous_snd.continuousAt.tendsto.comp hy
  have hev_le : ∀ᶠ n : ℕ in atTop, (x (φ n)).2 < y.2 + 1 :=
    (tendsto_order.mp hy2).2 (y.2 + 1) (by linarith)
  rcases eventually_atTop.mp hev_le with ⟨N, hN⟩
  obtain ⟨M, hM⟩ := exists_nat_gt (y.2 + 1 - x₂)
  let k := max N M
  have hk_le : (x (φ k)).2 < y.2 + 1 := hN k (le_max_left _ _)
  have hφk : k ≤ φ k := hφ_mono.id_le k
  have hk_ge : (M : ℝ) ≤ (φ k : ℝ) := by
    exact_mod_cast (le_trans (le_max_right N M) hφk)
  dsimp [x] at hk_le
  linarith

end OMA.P_mo_306278

theorem OMA.solution : type_of% @OMA.S_mo_306278.main := OMA.P_mo_306278.main_proof
