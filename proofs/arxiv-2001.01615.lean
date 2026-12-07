import OMAStatements.S_arxiv_2001_01615
import Mathlib

namespace OMA.P_arxiv_2001_01615

open Filter
open scoped Topology
open OMA.S_arxiv_2001_01615

lemma g_tendsto : Tendsto (fun θ : ℝ => Real.sinc (θ / 2)) (𝓝[≠] 0) (𝓝 1) := by
  have h : Tendsto (fun θ : ℝ => Real.sinc (θ / 2)) (𝓝 0) (𝓝 (Real.sinc (0 / 2))) :=
    ((Real.continuous_sinc.comp (continuous_id.div_const 2)).tendsto 0)
  simp only [zero_div, Real.sinc_zero] at h
  exact h.mono_left nhdsWithin_le_nhds

lemma g_ne : ∀ᶠ θ : ℝ in 𝓝[≠] 0, Real.sinc (θ / 2) ≠ 0 :=
  g_tendsto.eventually_ne one_ne_zero

lemma ne0 : ∀ᶠ θ : ℝ in 𝓝[≠] 0, θ ≠ 0 := self_mem_nhdsWithin

lemma sin_half (θ : ℝ) (hθ : θ ≠ 0) : Real.sin (θ / 2) = θ / 2 * Real.sinc (θ / 2) := by
  have h2 : θ / 2 ≠ 0 := by positivity
  rw [Real.sinc_of_ne_zero h2]
  field_simp

lemma cube_bound (θ : ℝ) (hθ : θ ≠ 0) (h1 : |θ| ≤ 1) :
    |(θ - Real.sin θ) / θ ^ 2| ≤ |θ| := by
  have hb := Real.sin_bound h1
  have ha : 0 < |θ| := abs_pos.mpr hθ
  have key : |θ - Real.sin θ| ≤ |θ| ^ 3 := by
    have e : θ - Real.sin θ = -(Real.sin θ - (θ - θ ^ 3 / 6)) + θ ^ 3 / 6 := by ring
    rw [e]
    calc |-(Real.sin θ - (θ - θ ^ 3 / 6)) + θ ^ 3 / 6|
        ≤ |-(Real.sin θ - (θ - θ ^ 3 / 6))| + |θ ^ 3 / 6| := abs_add_le _ _
      _ = |Real.sin θ - (θ - θ ^ 3 / 6)| + |θ| ^ 3 / 6 := by
          rw [abs_neg, abs_div, abs_pow]; norm_num
      _ ≤ |θ| ^ 5 / 100 + |θ| ^ 3 / 6 := by linarith
      _ ≤ |θ| ^ 3 := by
          have : |θ| ^ 5 ≤ |θ| ^ 3 := pow_le_pow_of_le_one ha.le h1 (by norm_num)
          have : 0 ≤ |θ| ^ 3 := by positivity
          linarith
  rw [abs_div, abs_pow, div_le_iff₀ (by positivity)]
  calc |θ - Real.sin θ| ≤ |θ| ^ 3 := key
    _ = |θ| * |θ| ^ 2 := by ring

lemma h_tendsto : Tendsto (fun θ : ℝ => (θ - Real.sin θ) / θ ^ 2) (𝓝[≠] 0) (𝓝 0) := by
  have habs : Tendsto (fun θ : ℝ => |θ|) (𝓝[≠] 0) (𝓝 0) := by
    have : Tendsto (fun θ : ℝ => |θ|) (𝓝 0) (𝓝 |(0:ℝ)|) := continuous_abs.tendsto 0
    rw [abs_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  apply squeeze_zero_norm' _ habs
  have h1 : ∀ᶠ θ : ℝ in 𝓝[≠] 0, |θ| ≤ 1 := by
    apply eventually_nhdsWithin_of_eventually_nhds
    have : ∀ᶠ θ : ℝ in 𝓝 0, |θ| < 1 := by
      have := (continuous_abs.tendsto (0:ℝ)).eventually (eventually_lt_nhds (show |(0:ℝ)| < 1 by simp))
      exact this
    exact this.mono fun x hx => hx.le
  filter_upwards [h1, ne0] with θ h1 hθ
  rw [Real.norm_eq_abs]
  exact cube_bound θ hθ h1

theorem solution_main : type_of% @OMA.S_arxiv_2001_01615.main := by
  intro a ε p q
  set D := (q - p) ^ 2 + (topEdge a ε p) ^ 2 with hD
  have hD0 : 0 ≤ D := by positivity
  constructor
  · have lim : Tendsto (fun θ : ℝ => D / (2 * Real.sinc (θ / 2) ^ 2) * ((θ - Real.sin θ) / θ ^ 2))
        (𝓝[≠] 0) (𝓝 (D / (2 * 1 ^ 2) * 0)) :=
      ((tendsto_const_nhds.div ((g_tendsto.pow 2).const_mul 2) (by norm_num)).mul h_tendsto)
    rw [mul_zero] at lim
    apply lim.congr'
    filter_upwards [ne0, g_ne] with θ hθ hg
    have hs := sin_half θ hθ
    have hs0 : Real.sin (θ / 2) ≠ 0 := by rw [hs]; positivity
    have h2 : Real.sin θ = 2 * Real.sin (θ / 2) * Real.cos (θ / 2) := by
      rw [← Real.sin_two_mul]; ring_nf
    simp only [radius, ← hD]
    rw [div_pow, mul_pow, Real.sq_sqrt hD0, Real.cot_eq_cos_div_sin, h2, hs]
    field_simp
    ring
  · have lim : Tendsto (fun θ : ℝ => √D / Real.sinc (θ / 2)) (𝓝[≠] 0) (𝓝 (√D / 1)) :=
      tendsto_const_nhds.div g_tendsto one_ne_zero
    rw [div_one] at lim
    apply lim.congr'
    filter_upwards [ne0, g_ne] with θ hθ hg
    simp only [radius, ← hD]
    rw [sin_half θ hθ]
    field_simp

end OMA.P_arxiv_2001_01615

theorem OMA.solution : type_of% @OMA.S_arxiv_2001_01615.main :=
  OMA.P_arxiv_2001_01615.solution_main
