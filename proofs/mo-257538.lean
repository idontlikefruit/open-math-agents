import OMAStatements.S_mo_257538
import Mathlib

/-!
# Positive-coefficient power series on a smooth arc meeting the boundary of convergence

Proves `OMA.S_mo_257538.main`:
1. Pointwise convergent sums of continuous nonnegative functions on `[0, 1]` are
   lower semicontinuous (`{x | c < ∑' k, f k x}` is a union of finite-partial-sum preimages).
2. `gamma t = (1 - t, t * Real.smoothTransition (4 * t - 1))` is `ContDiff ℝ ∞`,
   a topological embedding (with continuous left inverse `p ↦ 1 - p.1`), and has nonzero
   derivative everywhere since `(gamma ·).1 = 1 - ·`.
3. On `[0, 1]`, `gamma` stays in `absDomain` with `0 ≤ along t < 1`, meets
   `interior absDomain` on `[0, 1)` (where `|y| < 1`), misses `interior absDomain` at `t = 1`
   (where `gamma 1 = (0, 1)`), equals `0` on `[0, 1/4]` and `t` on `[1/2, 1)`, and has
   `along 1 = 0` with left limit `1`, refuting continuity within `[0, 1]` at `1`.
-/

open OMA.S_mo_257538

namespace OMA.P_mo_257538

open Set Filter
open scoped ContDiff Topology

private lemma lsc_tsum :
    ∀ (f : ℕ → (Icc (0 : ℝ) 1) → ℝ), (∀ k, Continuous (f k)) →
      (∀ k x, 0 ≤ f k x) → (∀ x, Summable fun k => f k x) →
      LowerSemicontinuous (fun x => ∑' k, f k x) := by
  intro f hf hpos hsum x c hc
  have htend : Tendsto (fun N : ℕ => ∑ k ∈ Finset.range N, f k x) atTop (𝓝 (∑' k, f k x)) :=
    (hsum x).hasSum.tendsto_sum_nat
  obtain ⟨N, hN⟩ := (htend.eventually (lt_mem_nhds hc)).exists
  have hopen : IsOpen {y : Icc (0 : ℝ) 1 | c < ∑ k ∈ Finset.range N, f k y} :=
    isOpen_lt continuous_const (continuous_finsetSum _ fun k _ => hf k)
  filter_upwards [hopen.mem_nhds hN] with y hy
  exact lt_of_lt_of_le hy ((hsum y).sum_le_tsum (Finset.range N) (fun k _ => hpos k y))

private lemma contDiff_eta : ContDiff ℝ ∞ PowerCurve.eta := by
  have hlin : ContDiff ℝ ∞ (fun t : ℝ => 4 * t - 1) :=
    (contDiff_const.mul contDiff_id).sub contDiff_const
  exact Real.smoothTransition.contDiff.comp hlin

private lemma contDiff_gamma : ContDiff ℝ ∞ PowerCurve.gamma := by
  have h1 : ContDiff ℝ ∞ (fun t : ℝ => 1 - t) := contDiff_const.sub contDiff_id
  have h2 : ContDiff ℝ ∞ (fun t : ℝ => t * PowerCurve.eta t) := contDiff_id.mul contDiff_eta
  exact h1.prodMk h2

private lemma embedding_gamma : Topology.IsEmbedding PowerCurve.gamma := by
  have hcont : Continuous PowerCurve.gamma := contDiff_gamma.continuous
  refine ⟨⟨le_antisymm (continuous_iff_le_induced.mp hcont) ?_⟩, ?_⟩
  · intro s hs
    rw [isOpen_induced_iff]
    refine ⟨(fun p : ℝ × ℝ => 1 - p.1) ⁻¹' s,
      (continuous_const.sub continuous_fst).isOpen_preimage s hs, ?_⟩
    ext t
    simp [PowerCurve.gamma]
  · intro t₁ t₂ h
    have h1 := congr_arg Prod.fst h
    dsimp [PowerCurve.gamma] at h1
    linarith

private lemma deriv_gamma_ne_zero (t : ℝ) : deriv PowerCurve.gamma t ≠ 0 := by
  intro h0
  have hdiff : DifferentiableAt ℝ PowerCurve.gamma t :=
    (contDiff_gamma.differentiable (by simp)).differentiableAt
  have hfst : HasDerivAt (fun s : ℝ => (PowerCurve.gamma s).1)
      ((ContinuousLinearMap.fst ℝ ℝ ℝ) (deriv PowerCurve.gamma t)) t :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t hdiff.hasDerivAt
  rw [h0, map_zero] at hfst
  have hlin : HasDerivAt (fun s : ℝ => 1 - s) (-1) t := by
    simpa using (hasDerivAt_id t).const_sub (1 : ℝ)
  have heq : (fun s : ℝ => (PowerCurve.gamma s).1) = fun s : ℝ => 1 - s := rfl
  rw [heq] at hfst
  have := hfst.unique hlin
  norm_num at this

private lemma eta_mem_Icc (t : ℝ) : PowerCurve.eta t ∈ Icc (0 : ℝ) 1 :=
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

private lemma eta_eq_zero_of_le (t : ℝ) (ht : t ≤ 1 / 4) : PowerCurve.eta t = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

private lemma eta_eq_one_of_le (t : ℝ) (ht : 1 / 2 ≤ t) : PowerCurve.eta t = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

private lemma value_eq_of_abs_lt_one {x y : ℝ} (hy : |y| < 1) :
    PowerSeriesEdge.value x y = x * y / (1 - y) ∧ (x, y) ∈ PowerSeriesEdge.absDomain := by
  have hsum_abs : Summable fun k : ℕ => |PowerSeriesEdge.term x y k| := by
    have hgeom := (summable_geometric_of_lt_one (abs_nonneg y) hy).mul_left (|x| * |y|)
    refine hgeom.congr fun k => ?_
    simp only [PowerSeriesEdge.term, abs_mul, abs_pow, pow_succ']
    ring
  have hval : PowerSeriesEdge.value x y = x * y / (1 - y) := by
    have hg := (hasSum_geometric_of_abs_lt_one hy).mul_left (x * y)
    rw [PowerSeriesEdge.value]
    have hcongr : (fun k => PowerSeriesEdge.term x y k) = fun k => x * y * y ^ k := by
      ext k
      simp only [PowerSeriesEdge.term, pow_succ']
      ring
    rw [hcongr, hg.tsum_eq]
    ring
  exact ⟨hval, hsum_abs⟩

private lemma value_zero_right (x : ℝ) :
    PowerSeriesEdge.value x 0 = 0 ∧ (x, (0 : ℝ)) ∈ PowerSeriesEdge.absDomain := by
  have h := value_eq_of_abs_lt_one (x := x) (y := 0) (by norm_num)
  simpa using h

private lemma value_zero_left (y : ℝ) :
    PowerSeriesEdge.value 0 y = 0 ∧ ((0 : ℝ), y) ∈ PowerSeriesEdge.absDomain := by
  have h0 : ∀ k, PowerSeriesEdge.term 0 y k = 0 := fun k => by simp [PowerSeriesEdge.term]
  refine ⟨?_, ?_⟩
  · simp [PowerSeriesEdge.value, h0]
  · change Summable fun k => |PowerSeriesEdge.term 0 y k|
    simp [h0, summable_zero]

private lemma gamma_one_eq : PowerCurve.gamma 1 = (0, 1) := by
  simp [PowerCurve.gamma, eta_eq_one_of_le 1 (by norm_num)]

private lemma along_eq_t_of_mem_Ico {t : ℝ} (ht1 : 1 / 2 ≤ t) (ht2 : t < 1) :
    along t = t := by
  have heta : PowerCurve.eta t = 1 := eta_eq_one_of_le t ht1
  have hgam : PowerCurve.gamma t = (1 - t, t) := by simp [PowerCurve.gamma, heta]
  have hy : |t| < 1 := by
    rw [abs_of_nonneg (by linarith)]
    exact ht2
  rw [along, hgam, (value_eq_of_abs_lt_one hy).1]
  exact mul_div_cancel_left₀ t (sub_ne_zero.mpr ht2.ne')

private lemma along_one_eq : along 1 = 0 := by
  rw [along, gamma_one_eq]
  exact (value_zero_left 1).1

private lemma tendsto_along_nhdsLT_one : Tendsto along (𝓝[<] (1 : ℝ)) (𝓝 1) := by
  have hev : ∀ᶠ t in 𝓝[<] (1 : ℝ), along t = t := by
    filter_upwards [Ico_mem_nhdsLT (by norm_num : (1 / 2 : ℝ) < 1)] with t ht
    exact along_eq_t_of_mem_Ico ht.1 ht.2
  exact (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id).congr' (hev.mono fun _ h => h.symm)

end OMA.P_mo_257538

open OMA.S_mo_257538 OMA.P_mo_257538 Set Filter
open scoped ContDiff Topology

theorem OMA.solution : type_of% @OMA.S_mo_257538.main := by
  refine ⟨lsc_tsum, contDiff_gamma, embedding_gamma, deriv_gamma_ne_zero, ?_, gamma_one_eq,
    ?_, ?_, ?_, ?_, ?_, ?_, along_one_eq, tendsto_along_nhdsLT_one, ?_⟩
  · simp [PowerCurve.gamma]
  · intro t ht
    rcases ht with ⟨ht0, ht1⟩
    obtain ⟨h0, h1⟩ := eta_mem_Icc t
    dsimp [PowerCurve.gamma]
    refine ⟨⟨by linarith, by linarith⟩, ⟨mul_nonneg ht0.le h0, ?_⟩⟩
    nlinarith
  · intro t ht
    rcases ht with ⟨ht0, ht1⟩
    rcases eq_or_lt_of_le ht1 with rfl | htlt
    · have h0 := value_zero_left 1
      change PowerCurve.gamma 1 ∈ PowerSeriesEdge.absDomain ∧ 0 ≤ along 1 ∧ along 1 < 1
      rw [along, gamma_one_eq, h0.1]
      exact ⟨h0.2, le_rfl, zero_lt_one⟩
    · obtain ⟨h0, h1⟩ := eta_mem_Icc t
      have hy0 : 0 ≤ (PowerCurve.gamma t).2 := mul_nonneg ht0 h0
      have hyt : (PowerCurve.gamma t).2 ≤ t := by
        dsimp [PowerCurve.gamma]
        nlinarith
      have hy1 : |(PowerCurve.gamma t).2| < 1 := by
        rw [abs_of_nonneg hy0]
        linarith
      obtain ⟨hval, hdom⟩ := value_eq_of_abs_lt_one (x := (PowerCurve.gamma t).1) hy1
      refine ⟨?_, ?_, ?_⟩
      · simpa [PowerCurve.gamma] using hdom
      · rw [along, hval]
        refine div_nonneg (mul_nonneg ?_ hy0) (by linarith [abs_of_nonneg hy0])
        dsimp [PowerCurve.gamma]
        linarith
      · rw [along, hval]
        have hy_lt : (PowerCurve.gamma t).2 < 1 := by linarith [abs_of_nonneg hy0]
        rw [div_lt_one (by linarith)]
        dsimp [PowerCurve.gamma] at hy_lt ⊢
        nlinarith
  · intro t ht
    rcases ht with ⟨ht0, ht1⟩
    obtain ⟨h0, h1⟩ := eta_mem_Icc t
    let U : Set (ℝ × ℝ) := {z | |z.2| < 1}
    have hU_open : IsOpen U := isOpen_lt (continuous_abs.comp continuous_snd) continuous_const
    have hU_sub : U ⊆ PowerSeriesEdge.absDomain := fun z hz => (value_eq_of_abs_lt_one hz).2
    have hmem : PowerCurve.gamma t ∈ U := by
      change |t * PowerCurve.eta t| < 1
      rw [abs_of_nonneg (mul_nonneg ht0 h0)]
      nlinarith
    exact interior_maximal hU_sub hU_open hmem
  · intro hmem
    have hnhds : PowerSeriesEdge.absDomain ∈ 𝓝 (PowerCurve.gamma 1) :=
      mem_interior_iff_mem_nhds.mp hmem
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hnhds
    rw [gamma_one_eq] at hball
    have hz : ((δ / 2 : ℝ), (1 : ℝ)) ∈ Metric.ball ((0 : ℝ), (1 : ℝ)) δ := by
      rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
      refine ⟨?_, ?_⟩
      · rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity)]
        linarith
      · simp [hδ]
    have hmem_abs : ((δ / 2 : ℝ), (1 : ℝ)) ∈ PowerSeriesEdge.absDomain := hball hz
    change Summable fun k : ℕ => |PowerSeriesEdge.term (δ / 2) 1 k| at hmem_abs
    have hconst : (fun k : ℕ => |PowerSeriesEdge.term (δ / 2) 1 k|) = fun _ => δ / 2 := by
      ext k
      simp only [PowerSeriesEdge.term, one_pow, mul_one]
      exact abs_of_pos (by positivity)
    rw [hconst] at hmem_abs
    have htend : Tendsto (fun _ : ℕ => δ / 2) atTop (𝓝 0) := hmem_abs.tendsto_atTop_zero
    have heq : δ / 2 = 0 := tendsto_const_nhds_iff.mp htend
    linarith
  · intro t ht
    have heta : PowerCurve.eta t = 0 := eta_eq_zero_of_le t ht.2
    have hgam : (PowerCurve.gamma t).2 = 0 := by simp [PowerCurve.gamma, heta]
    rw [along, hgam]
    exact (value_zero_right (PowerCurve.gamma t).1).1
  · intro t ht
    exact along_eq_t_of_mem_Ico ht.1 ht.2
  · intro hcont
    have hlim0 : Tendsto along (𝓝[Ioo (0 : ℝ) 1] (1 : ℝ)) (𝓝 0) := by
      have h0 : Tendsto along (𝓝[Ioo (0 : ℝ) 1] (1 : ℝ)) (𝓝 (along 1)) :=
        hcont.tendsto.mono_left (nhdsWithin_mono 1 Ioo_subset_Icc_self)
      rwa [along_one_eq] at h0
    have hlim1 : Tendsto along (𝓝[Ioo (0 : ℝ) 1] (1 : ℝ)) (𝓝 1) :=
      tendsto_along_nhdsLT_one.mono_left (nhdsWithin_mono 1 Ioo_subset_Iio_self)
    have hne : (𝓝[Ioo (0 : ℝ) 1] (1 : ℝ)).NeBot := by
      rw [← mem_closure_iff_nhdsWithin_neBot, closure_Ioo (by norm_num : (0 : ℝ) ≠ 1)]
      simp
    have heq := tendsto_nhds_unique hlim1 hlim0
    norm_num at heq
