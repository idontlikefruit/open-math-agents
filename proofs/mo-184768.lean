import OMAStatements.S_mo_184768
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_184768.main := by
  intro Φ hΦ hgerm f g h0
  let φ : ℕ → ℝ → ℝ := fun n x => max 0 (min 1 (2 - ((n:ℝ)+1) * |x|))
  have hφc : ∀ n, Continuous (φ n) := fun n => by fun_prop
  let h : ℕ → C(ℝ, ℝ) := fun n => ⟨fun x => g x + φ n x * (f x - g x), by
    have := hφc n; fun_prop⟩
  have hφ0 : ∀ n x, 0 ≤ φ n x := fun n x => le_max_left _ _
  have hφ1 : ∀ n x, φ n x ≤ 1 := fun n x => max_le zero_le_one (min_le_left _ _)
  have hφbig : ∀ (n : ℕ) (x : ℝ), 2 / ((n:ℝ)+1) ≤ |x| → φ n x = 0 := by
    intro n x hx
    have hn : (0:ℝ) < (n:ℝ)+1 := by positivity
    have : 2 ≤ ((n:ℝ)+1) * |x| := by rw [div_le_iff₀ hn] at hx; linarith
    simp only [φ]; apply max_eq_left; exact min_le_of_right_le (by linarith)
  have hφsmall : ∀ (n : ℕ) (x : ℝ), |x| ≤ 1 / ((n:ℝ)+1) → φ n x = 1 := by
    intro n x hx
    have hn : (0:ℝ) < (n:ℝ)+1 := by positivity
    have : ((n:ℝ)+1) * |x| ≤ 1 := by rw [le_div_iff₀ hn] at hx; linarith
    simp only [φ]; rw [min_eq_left (by linarith)]; exact max_eq_right zero_le_one
  have hev : ∀ n, Φ (h n) = Φ f := by
    intro n
    apply hgerm
    have hn : (0:ℝ) < 1 / ((n:ℝ)+1) := by positivity
    filter_upwards [Metric.ball_mem_nhds (0:ℝ) hn] with x hx
    rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hx
    show g x + φ n x * (f x - g x) = f x
    rw [hφsmall n x hx.le]; ring
  have hlim : Filter.Tendsto h Filter.atTop (nhds g) := by
    rw [ContinuousMap.tendsto_iff_tendstoLocallyUniformly]
    apply TendstoUniformly.tendstoLocallyUniformly
    rw [Metric.tendstoUniformly_iff]
    intro ε hε
    have hc : Continuous (fun x => f x - g x) := by fun_prop
    obtain ⟨δ, hδ, hδ'⟩ := Metric.continuous_iff.mp hc 0 ε hε
    obtain ⟨N, hN⟩ := exists_nat_gt (2 / δ)
    filter_upwards [Filter.eventually_ge_atTop N] with n hn x
    show dist (g x) (g x + φ n x * (f x - g x)) < ε
    rw [Real.dist_eq]
    by_cases hx : 2 / ((n:ℝ)+1) ≤ |x|
    · rw [hφbig n x hx]; simpa using hε
    · push Not at hx
      have hxδ : |x| < δ := by
        have hn' : (2:ℝ)/δ < (n:ℝ)+1 := by
          have : (N:ℝ) ≤ n := by exact_mod_cast hn
          linarith
        have : 2 / ((n:ℝ)+1) < δ := by
          rw [div_lt_iff₀ (by positivity)]; rw [div_lt_iff₀ hδ] at hn'; linarith
        linarith
      have := hδ' x (by rw [Real.dist_eq, sub_zero]; exact hxδ)
      rw [Real.dist_eq, h0, sub_self, sub_zero] at this
      have e : g x - (g x + φ n x * (f x - g x)) = -(φ n x * (f x - g x)) := by ring
      rw [e, abs_neg, abs_mul, abs_of_nonneg (hφ0 n x)]
      calc φ n x * |f x - g x| ≤ 1 * |f x - g x| := by gcongr; exact hφ1 n x
        _ < ε := by rw [one_mul]; exact this
  have t1 : Filter.Tendsto (fun n => Φ (h n)) Filter.atTop (nhds (Φ g)) := (hΦ.tendsto g).comp hlim
  simp only [hev] at t1
  exact tendsto_nhds_unique tendsto_const_nhds t1
