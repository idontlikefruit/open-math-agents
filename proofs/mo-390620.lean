import OMAStatements.S_mo_390620
import Mathlib

namespace OMA.X_mo_390620

open Set Filter Function Metric
open scoped Topology

structure Regular (v : ℂ → ℂ) (γ : ℝ → ℂ) : Prop where
  period : ∃ T : ℝ, 0 < T ∧ Periodic γ T ∧ InjOn γ (Ico 0 T)
  deriv : ∀ t, HasDerivAt γ (v (γ t)) t
  nonzero : ∀ t, v (γ t) ≠ 0
  analytic : ∀ t, AnalyticAt ℂ v (γ t)

theorem Regular.cont {v : ℂ → ℂ} {γ : ℝ → ℂ} (h : Regular v γ) :
    Continuous γ := continuous_iff_continuousAt.mpr fun t => (h.deriv t).continuousAt

theorem Regular.compact {v : ℂ → ℂ} {γ : ℝ → ℂ} (h : Regular v γ) :
    IsCompact (range γ) := by
  obtain ⟨T, hT, hper, _⟩ := h.period
  rw [← hper.image_Icc hT 0]
  exact isCompact_Icc.image h.cont

theorem eq_of_close_param {γ : ℝ → ℂ} {T x y : ℝ} (hT : 0 < T) (hp : Periodic γ T)
    (hi : InjOn γ (Ico 0 T)) (h : γ x = γ y) (hxy : |y - x| < T) : x = y := by
  have hpmod (z : ℝ) : γ (toIcoMod hT 0 z) = γ z := by
    conv_rhs => rw [← toIcoMod_add_toIcoDiv_zsmul hT 0 z]
    exact (hp.zsmul (toIcoDiv hT 0 z) _).symm
  have hmod := hi (by simpa using toIcoMod_mem_Ico hT 0 x)
    (by simpa using toIcoMod_mem_Ico hT 0 y) ((hpmod x).trans (h.trans (hpmod y).symm))
  obtain ⟨n, hn⟩ := (toIcoMod_eq_toIcoMod hT).mp hmod
  rw [hn, zsmul_eq_mul, abs_mul, abs_of_pos hT, mul_lt_iff_lt_one_left hT] at hxy
  have hni : |n| < 1 := by exact_mod_cast hxy
  have hn0 : n = 0 := by rw [abs_lt] at hni; omega
  simp only [hn0, zero_smul] at hn
  linarith

theorem local_range_subset {v : ℂ → ℂ} {γ : ℝ → ℂ} (h : Regular v γ) (t : ℝ)
    {ε : ℝ} (hε : 0 < ε) : ∀ᶠ z in 𝓝 (γ t), z ∈ range γ → z ∈ γ '' Ioo (t - ε) (t + ε) := by
  obtain ⟨T, hT, hper, hinj⟩ := h.period
  let I := Icc (t - T / 2) (t + T / 2)
  let J := Ioo (t - ε) (t + ε)
  have hit : γ '' I = range γ := by
    have hT' : t - T / 2 + T = t + T / 2 := by ring
    simpa only [hT'] using hper.image_Icc hT (t - T / 2)
  have hc : IsCompact (γ '' (I \ J)) := (isCompact_Icc.diff isOpen_Ioo).image h.cont
  have hp : γ t ∉ γ '' (I \ J) := by
    rintro ⟨a, ⟨ha, hna⟩, he⟩
    have habs : |t - a| < T := abs_lt.mpr ⟨by linarith [ha.2], by linarith [ha.1]⟩
    have := eq_of_close_param hT hper hinj he habs
    subst a
    exact hna ⟨by linarith, by linarith⟩
  filter_upwards [hc.isClosed.isOpen_compl.mem_nhds hp] with z hz hzr
  rw [← hit] at hzr
  rcases hzr with ⟨a, ha, rfl⟩
  exact ⟨a, by by_contra hn; exact hz ⟨a, ⟨ha, hn⟩, rfl⟩, rfl⟩

/-- A local primitive of the reciprocal field straightens the orbit to a real diameter. -/
structure FlatChart (S : Set ℂ) (v : ℂ → ℂ) (p : ℂ) where
  e : OpenPartialHomeomorph ℂ ℂ
  r : ℝ
  r_pos : 0 < r
  mem_source : p ∈ e.source
  center : e p = 0
  target_ball : ball 0 r ⊆ e.target
  line : ∀ z ∈ ball 0 r, e.symm z ∈ S ↔ z.im = 0
  deriv : ∀ z ∈ ball 0 r, HasDerivAt (e : ℂ → ℂ) (v (e.symm z))⁻¹ (e.symm z)

theorem Regular.exists_chart {v : ℂ → ℂ} {γ : ℝ → ℂ} (h : Regular v γ) (t : ℝ) :
    Nonempty (FlatChart (range γ) v (γ t)) := by
  have hnb : {z | DifferentiableAt ℂ v z ∧ v z ≠ 0} ∈ 𝓝 (γ t) := by
    filter_upwards [(h.analytic t).eventually_analyticAt,
      (h.analytic t).continuousAt.eventually_ne (h.nonzero t)] with z hza hzn
    exact ⟨hza.differentiableAt, hzn⟩
  obtain ⟨R, hR, hball⟩ := Metric.mem_nhds_iff.mp hnb
  have hd : DifferentiableOn ℂ (fun z => (v z)⁻¹) (ball (γ t) R) :=
    fun z hz => ((hball hz).1.inv (hball hz).2).differentiableWithinAt
  obtain ⟨F, hF0, hFd⟩ := hd.isExactOn_ball.with_val_at (γ t) (0 : ℂ)
  have hFdiff : DifferentiableOn ℂ F (ball (γ t) R) :=
    fun z hz => (hFd z hz).differentiableAt.differentiableWithinAt
  have hFana := hFdiff.analyticAt (isOpen_ball.mem_nhds (mem_ball_self hR))
  let F' := (hFana.hasStrictDerivAt.hasStrictFDerivAt_equiv (by
    rw [(hFd (γ t) (mem_ball_self hR)).deriv]
    exact inv_ne_zero (h.nonzero t)))
  let e := F'.toOpenPartialHomeomorph F
  have he : (e : ℂ → ℂ) = F := F'.toOpenPartialHomeomorph_coe
  have hes : γ t ∈ e.source := F'.mem_toOpenPartialHomeomorph_source
  have het : 0 ∈ e.target := by simpa [hF0] using F'.image_mem_toOpenPartialHomeomorph_target
  have hεevent : ∀ᶠ a in 𝓝 t, γ a ∈ e.source ∩ ball (γ t) R :=
    h.cont.continuousAt (e.open_source.inter isOpen_ball |>.mem_nhds ⟨hes, mem_ball_self hR⟩)
  obtain ⟨ε, hε, hεb⟩ := Metric.mem_nhds_iff.mp hεevent
  have hεJ : MapsTo γ (Ioo (t - ε) (t + ε)) (e.source ∩ ball (γ t) R) := by
    intro a ha
    apply hεb
    rw [mem_ball, Real.dist_eq, abs_lt]
    exact ⟨by linarith [ha.1], by linarith [ha.2]⟩
  have hFparam : EqOn (F ∘ γ) (fun a : ℝ => ((a - t : ℝ) : ℂ)) (Ioo (t - ε) (t + ε)) := by
    let J := Ioo (t - ε) (t + ε)
    have H (a) (ha : a ∈ J) : HasDerivAt (F ∘ γ) (1 : ℂ) a := by
      simpa only [smul_apply, one_apply_eq_self, smul_eq_mul,
        inv_mul_cancel₀ (h.nonzero a)] using
        ((hFd (γ a) (hεJ ha).2).complexToReal_fderiv.comp_hasDerivAt a (h.deriv a))
    have H' (a) : HasDerivAt (fun a : ℝ => ((a - t : ℝ) : ℂ)) (1 : ℂ) a := by
      simpa using ((hasDerivAt_id a).sub_const t).ofReal_comp
    exact isOpen_Ioo.eqOn_of_deriv_eq (convex_Ioo _ _).isPreconnected
      (fun a ha => (H a ha).differentiableAt.differentiableWithinAt)
      (fun a _ => (H' a).differentiableAt.differentiableWithinAt)
      (fun a ha => (H a ha).deriv.trans (H' a).deriv.symm)
      (x := t) ⟨by linarith, by linarith⟩ (by simp [hF0])
  have hinv0 : e.symm 0 = γ t := by
    rw [← hF0, ← he]
    exact e.left_inv hes
  have hevent : ∀ᶠ z in 𝓝 (0 : ℂ), z ∈ e.target ∧ ‖z‖ < ε ∧
      e.symm z ∈ ball (γ t) R ∧ (e.symm z ∈ range γ → e.symm z ∈ γ '' Ioo (t-ε) (t+ε)) := by
    have htend : Tendsto e.symm (𝓝 0) (𝓝 (γ t)) :=
      hinv0 ▸ e.continuousAt_symm het
    filter_upwards [e.open_target.mem_nhds het, continuous_norm.continuousAt.eventually_lt
      continuousAt_const (by simpa using hε : ‖(0 : ℂ)‖ < ε),
      htend (isOpen_ball.mem_nhds (mem_ball_self hR)), htend (local_range_subset h t hε)]
      with z hzt hze hzb hzloc
    exact ⟨hzt, hze, hzb, hzloc⟩
  obtain ⟨r, hr, hrb⟩ := Metric.mem_nhds_iff.mp hevent
  refine ⟨⟨e, r, hr, hes, he ▸ hF0, fun z hz => (hrb hz).1, ?_, ?_⟩⟩
  · intro z hz
    have hz' := hrb hz
    constructor
    · intro hm
      obtain ⟨x, hx, hxz⟩ := hz'.2.2.2 hm
      have H := hFparam hx
      change F (γ x) = _ at H
      rw [← he, hxz, e.right_inv hz'.1] at H
      exact congrArg Complex.im H |>.trans (Complex.ofReal_im _)
    · intro him
      have hzreal : (z.re : ℂ) = z := by apply Complex.ext <;> simp [him]
      have hre : |z.re| < ε := (Complex.abs_re_le_norm z).trans_lt hz'.2.1
      have hx : t + z.re ∈ Ioo (t - ε) (t + ε) := by
        rcases abs_lt.mp hre with ⟨a,b⟩
        exact ⟨by linarith, by linarith⟩
      refine ⟨t + z.re, e.injOn (hεJ hx).1 (e.map_target hz'.1) ?_⟩
      rw [e.right_inv hz'.1, he]
      simpa [hzreal] using hFparam hx
  · intro z hz
    rw [he]
    exact hFd _ (hrb hz).2.2.1

theorem eventually_pos_of_pos_deriv {f : ℝ → ℝ} {x d : ℝ} (h : HasDerivAt f d x)
    (hd : 0 < d) : ∀ᶠ y in 𝓝[>] x, f x < f y := by
  filter_upwards [(tendsto_order.1 (h.tendsto_slope.mono_left (nhdsGT_le_nhdsNE x))).1 _ hd,
    self_mem_nhdsWithin (a := x) (s := Ioi x)] with y hy hxy
  rw [slope_def_field] at hy
  have hy' := (lt_div_iff₀ (sub_pos.mpr hxy)).mp hy
  simpa only [zero_mul, sub_pos] using hy'

namespace FlatChart

variable {S : Set ℂ} {v : ℂ → ℂ} {p : ℂ} (A : FlatChart S v p)

def near : Set ℂ := A.e.source ∩ A.e ⁻¹' ball 0 A.r

def half (s : ℝ) : Set ℂ := ball 0 A.r ∩ { z | 0 < s * z.im }

def side (s : ℝ) : Set ℂ := A.e.symm '' A.half s

theorem isOpen_near : IsOpen A.near := A.e.isOpen_inter_preimage isOpen_ball

theorem mem_near : p ∈ A.near := ⟨A.mem_source, by
  change A.e p ∈ ball 0 A.r
  rw [A.center]
  exact mem_ball_self A.r_pos⟩

theorem mem_range_iff {w : ℂ} (hw : w ∈ A.near) : w ∈ S ↔ (A.e w).im = 0 := by
  simpa only [A.e.left_inv hw.1] using A.line _ hw.2

theorem mem_side_iff {w : ℂ} {s : ℝ} :
    w ∈ A.side s ↔ w ∈ A.near ∧ 0 < s * (A.e w).im := by
  constructor
  · rintro ⟨z, ⟨hz, hsz⟩, rfl⟩
    exact ⟨⟨A.e.map_target (A.target_ball hz), by
      change A.e (A.e.symm z) ∈ ball 0 A.r
      rwa [A.e.right_inv (A.target_ball hz)]⟩, by rwa [A.e.right_inv (A.target_ball hz)]⟩
  · rintro ⟨⟨hws, hwb⟩, hsi⟩
    exact ⟨A.e w, ⟨hwb, hsi⟩, A.e.left_inv hws⟩

theorem side_compl (s : ℝ) : A.side s ⊆ Sᶜ := by
  intro w hw hS
  obtain ⟨hn, hs⟩ := A.mem_side_iff.mp hw
  simp [(A.mem_range_iff hn).mp hS] at hs

theorem side_open (s : ℝ) : IsOpen (A.side s) := by
  apply A.e.isOpen_image_symm_of_subset_target
  · exact isOpen_ball.inter (isOpen_lt continuous_const (continuous_const.mul Complex.continuous_im))
  · exact fun z hz => A.target_ball hz.1

theorem side_preconnected (s : ℝ) : IsPreconnected (A.side s) := by
  have hlin : IsLinearMap ℝ (fun x : ℂ => s * x.im) :=
    (s • Complex.imCLM).toLinearMap.isLinear
  have hc := (convex_ball (0 : ℂ) A.r).inter (convex_halfSpace_gt hlin 0)
  exact hc.isPreconnected.image _ (A.e.continuousOn_symm.mono fun z hz => A.target_ball hz.1)

theorem cover_sides {w : ℂ} (hw : w ∈ A.near) (hs : w ∉ S) :
    w ∈ A.side 1 ∨ w ∈ A.side (-1) := by
  have hi : (A.e w).im ≠ 0 := fun h => hs ((A.mem_range_iff hw).mpr h)
  rcases lt_or_gt_of_ne hi with hi | hi
  · exact Or.inr (A.mem_side_iff.mpr ⟨hw, by simpa using neg_pos.mpr hi⟩)
  · exact Or.inl (A.mem_side_iff.mpr ⟨hw, by simpa using hi⟩)

theorem line_in_closure {w : ℂ} (hw : w ∈ A.near) (hS : w ∈ S)
    {s : ℝ} (hs : s ≠ 0) : w ∈ closure (A.side s) := by
  let g : ℝ → ℂ := fun h => A.e w + (h : ℂ) * ((s : ℂ) * Complex.I)
  have hg : Continuous g := by fun_prop
  have hg0 : g 0 = A.e w := by simp [g]
  have ht : Tendsto g (𝓝[>] 0) (𝓝 (A.e w)) := hg0 ▸ hg.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hi := (A.mem_range_iff hw).mp hS
  have hgood : ∀ᶠ h in 𝓝[>] (0 : ℝ), g h ∈ A.half s := by
    filter_upwards [ht (isOpen_ball.mem_nhds hw.2), self_mem_nhdsWithin (a := (0:ℝ)) (s := Ioi 0)]
      with h hb hh
    refine ⟨hb, ?_⟩
    change 0 < s * (g h).im
    have hh' : 0 < h := hh
    dsimp [g]
    simp only [Complex.mul_im, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, hi, mul_one, mul_zero,
      add_zero, zero_add, sub_zero]
    nlinarith [mul_pos hh' (sq_pos_of_ne_zero hs)]
  have hinv : Tendsto (A.e.symm ∘ g) (𝓝[>] 0) (𝓝 w) :=
    A.e.left_inv hw.1 ▸ (A.e.continuousAt_symm (A.target_ball hw.2)).tendsto.comp ht
  exact mem_closure_of_tendsto hinv (hgood.mono fun h hh => ⟨g h, hh, rfl⟩)

theorem derivative_at {w : ℂ} (hw : w ∈ A.near) :
    HasDerivAt (A.e : ℂ → ℂ) (v w)⁻¹ w := by
  simpa only [A.e.left_inv hw.1] using A.deriv _ hw.2

theorem ray_into_side {w d : ℂ} (hw : w ∈ A.near) (hS : w ∈ S) {s : ℝ}
    (hd : 0 < s * (d / v w).im) :
    ∀ᶠ h in 𝓝[>] (0 : ℝ), w + (↑(h : ℝ) : ℂ) * d ∈ A.side s := by
  let g : ℝ → ℂ := fun h => w + (h : ℂ) * d
  have hg : Continuous g := by fun_prop
  have hg0 : g 0 = w := by simp [g]
  have hgd : HasDerivAt g d 0 := by
    simpa [g] using ((hasDerivAt_id (0 : ℝ)).ofReal_comp.mul_const d).const_add w
  have he := (A.derivative_at hw).complexToReal_fderiv
  rw [← hg0] at he
  have hv := he.comp_hasDerivAt 0 hgd
  have hd' : HasDerivAt ((A.e : ℂ → ℂ) ∘ g) (d / v w) 0 := by
    simpa only [smul_apply, one_apply_eq_self, smul_eq_mul,
      div_eq_mul_inv, mul_comm, hg0] using hv
  have hd'' : HasDerivAt (fun h => s * (A.e (g h)).im) (s * (d / v w).im) 0 :=
    (Complex.imCLM.hasFDerivAt.comp_hasDerivAt 0 hd').const_mul s
  have H := eventually_pos_of_pos_deriv hd'' hd
  have hz : s * (A.e (g 0)).im = 0 := by simp [hg0, (A.mem_range_iff hw).mp hS]
  rw [hz] at H
  have ht : Tendsto g (𝓝[>] 0) (𝓝 w) := hg0 ▸ hg.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  filter_upwards [ht (A.isOpen_near.mem_nhds hw), H] with h hh hn
  exact A.mem_side_iff.mpr ⟨hh, hn⟩

end FlatChart

def interiorOf (S : Set ℂ) : Set ℂ :=
  {z | z ∉ S ∧ Bornology.IsBounded (connectedComponentIn Sᶜ z)}

theorem eq_component {F : Set ℂ} {x y z : ℂ}
    (hx : z ∈ connectedComponentIn F x) (hy : z ∈ connectedComponentIn F y) :
    connectedComponentIn F x = connectedComponentIn F y :=
  (connectedComponentIn_eq hx).trans (connectedComponentIn_eq hy).symm

theorem component_frontier_subset {S : Set ℂ} (hS : IsClosed S) (x : ℂ) :
    frontier (connectedComponentIn Sᶜ x) ⊆ S := by
  intro z hz
  by_contra hzs
  let V := connectedComponentIn Sᶜ z
  have hzV : z ∈ V := mem_connectedComponentIn hzs
  obtain ⟨y, hyV, hyX⟩ := mem_closure_iff_nhds.mp
    (frontier_subset_closure hz) V ((hS.isOpen_compl.connectedComponentIn).mem_nhds hzV)
  have heq := eq_component hyX hyV
  rw [frontier, (hS.isOpen_compl.connectedComponentIn (x := x)).interior_eq] at hz
  exact hz.2 (heq ▸ hzV)

theorem FlatChart.component_choices {S : Set ℂ} {v : ℂ → ℂ} {p x : ℂ}
    (A : FlatChart S v p) (hp : p ∈ closure (connectedComponentIn Sᶜ x)) :
    A.side 1 ⊆ connectedComponentIn Sᶜ x ∨ A.side (-1) ⊆ connectedComponentIn Sᶜ x := by
  obtain ⟨y, hyn, hy⟩ := mem_closure_iff_nhds.mp hp A.near (A.isOpen_near.mem_nhds A.mem_near)
  have hh (s : ℝ) (hs : y ∈ A.side s) : A.side s ⊆ connectedComponentIn Sᶜ x :=
    (A.side_preconnected s).subset_connectedComponentIn hs (A.side_compl s) |>.trans
      (connectedComponentIn_eq hy).ge
  exact (A.cover_sides hyn (connectedComponentIn_subset _ _ hy)).imp (hh 1) (hh (-1))

/-- A component of the complement has the entire trace as its frontier. -/
theorem Regular.component_frontier {v : ℂ → ℂ} {γ : ℝ → ℂ} (h : Regular v γ)
    {x : ℂ} (hx : x ∉ range γ) : frontier (connectedComponentIn (range γ)ᶜ x) = range γ := by
  let S := range γ
  let W := connectedComponentIn Sᶜ x
  have hsub : frontier W ⊆ S := component_frontier_subset h.compact.isClosed x
  have hWo : IsOpen W := h.compact.isClosed.isOpen_compl.connectedComponentIn
  have hfne : (frontier W).Nonempty := by
    by_contra hn
    have he := not_nonempty_iff_eq_empty.mp hn
    have hcl := isClopen_iff_frontier_eq_empty.mpr he
    have hall := hcl.eq_univ ⟨x, mem_connectedComponentIn hx⟩
    have hw : γ 0 ∈ W := by rw [hall]; exact mem_univ _
    exact connectedComponentIn_subset Sᶜ x hw (mem_range_self 0)
  have : PreconnectedSpace S :=
    isPreconnected_iff_preconnectedSpace.mp (isPreconnected_range h.cont)
  let f : S → ℂ := Subtype.val
  have hopen : IsOpen (f ⁻¹' frontier W) := by
    rw [isOpen_iff_mem_nhds]
    rintro ⟨p, hpS⟩ hp
    obtain ⟨t, rfl⟩ := hpS
    obtain ⟨A⟩ := h.exists_chart t
    have hn : IsOpen (f ⁻¹' A.near) := A.isOpen_near.preimage continuous_subtype_val
    apply mem_of_superset (hn.mem_nhds A.mem_near)
    intro q hq
    have help (s : ℝ) (hs : s ≠ 0) (hside : A.side s ⊆ W) : f q ∈ frontier W := by
      rw [frontier, hWo.interior_eq]
      exact ⟨closure_mono hside (A.line_in_closure hq q.property hs),
        fun hqW => connectedComponentIn_subset Sᶜ x hqW q.property⟩
    rcases A.component_choices (frontier_subset_closure hp) with hpos | hneg
    · exact help 1 one_ne_zero hpos
    · exact help (-1) (neg_ne_zero.mpr one_ne_zero) hneg
  have hcl : IsClopen (f ⁻¹' frontier W) :=
    ⟨isClosed_frontier.preimage continuous_subtype_val, hopen⟩
  obtain ⟨z, hz⟩ := hfne
  have hall := hcl.eq_univ ⟨⟨z, hsub hz⟩, hz⟩
  exact hsub.antisymm fun p hp => show (⟨p, hp⟩ : S) ∈ f ⁻¹' frontier W from hall.symm ▸ mem_univ _

theorem complex_unbounded : ¬ Bornology.IsBounded (univ : Set ℂ) := by
  intro h
  obtain ⟨r, hr⟩ := (Metric.isBounded_iff_subset_closedBall (0 : ℂ)).mp h
  have hle := hr (mem_univ (((|r| + 1 : ℝ) : ℂ)))
  rw [mem_closedBall, dist_zero_right, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)] at hle
  linarith [le_abs_self r]

structure Regions (S : Set ℂ) where
  boundedPoint : ℂ
  unboundedPoint : ℂ
  boundedOff : boundedPoint ∉ S
  unboundedOff : unboundedPoint ∉ S
  bounded : Bornology.IsBounded (connectedComponentIn Sᶜ boundedPoint)
  unbounded : ¬ Bornology.IsBounded (connectedComponentIn Sᶜ unboundedPoint)
  cover : ∀ {z}, z ∉ S →
    z ∈ connectedComponentIn Sᶜ boundedPoint ∨ z ∈ connectedComponentIn Sᶜ unboundedPoint

namespace Regions

variable {S : Set ℂ} (G : Regions S)

def inside : Set ℂ := connectedComponentIn Sᶜ G.boundedPoint

def outside : Set ℂ := connectedComponentIn Sᶜ G.unboundedPoint

theorem disjoint : Disjoint G.inside G.outside := by
  rw [Set.disjoint_left]
  intro z hz hz'
  exact G.unbounded (eq_component hz hz' ▸ G.bounded)

theorem union_compl : G.inside ∪ G.outside = Sᶜ :=
  subset_antisymm (union_subset (connectedComponentIn_subset _ _) (connectedComponentIn_subset _ _))
    (fun _ hz => G.cover hz)

theorem inside_eq : G.inside = interiorOf S := by
  ext z
  constructor
  · intro hz
    exact ⟨connectedComponentIn_subset _ _ hz, connectedComponentIn_eq hz ▸ G.bounded⟩
  · intro hz
    rcases G.cover hz.1 with hi | ho
    · exact hi
    · exact False.elim (G.unbounded ((connectedComponentIn_eq ho).symm ▸ hz.2))

theorem choose_sides {v : ℂ → ℂ} {p : ℂ} (A : FlatChart S v p) (hpS : p ∈ S)
    (hW : p ∈ closure G.inside) (hZ : p ∈ closure G.outside) :
    ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ A.side s ⊆ G.inside ∧ A.side (-s) ⊆ G.outside := by
  have distinguish {s : ℝ} (hs : s ≠ 0) (hw : A.side s ⊆ G.inside) (hz : A.side s ⊆ G.outside) :
      False := by
    have hsn : (A.side s).Nonempty := by
      by_contra hn
      simpa [not_nonempty_iff_eq_empty.mp hn] using A.line_in_closure A.mem_near hpS hs
    obtain ⟨z, hz'⟩ := hsn
    exact Set.disjoint_left.mp G.disjoint (hw hz') (hz hz')
  rcases A.component_choices hW with hWpos | hWneg <;>
    rcases A.component_choices hZ with hZpos | hZneg
  · exact (distinguish one_ne_zero hWpos hZpos).elim
  · exact ⟨1, Or.inl rfl, hWpos, hZneg⟩
  · exact ⟨-1, Or.inr rfl, hWneg, by simpa only [neg_neg, outside] using hZpos⟩
  · exact (distinguish (by norm_num) hWneg hZneg).elim

end Regions

/-- The two local sides identify the bounded and unbounded components globally. -/
theorem Regular.exists_regions {v : ℂ → ℂ} {γ : ℝ → ℂ} (h : Regular v γ)
    (hne : (interiorOf (range γ)).Nonempty) : Nonempty (Regions (range γ)) := by
  let S := range γ
  obtain ⟨a, haS, hab⟩ := hne
  let W := connectedComponentIn Sᶜ a
  have ht : (S ∪ W)ᶜ.Nonempty := by
    by_contra hEmpty
    have heq : S ∪ W = univ := eq_univ_of_forall fun z =>
      Classical.byContradiction fun hz => hEmpty ⟨z, hz⟩
    exact complex_unbounded (heq ▸ h.compact.isBounded.union hab)
  obtain ⟨b, hb⟩ := ht
  have hb' : b ∉ S ∧ b ∉ W := by simpa only [mem_compl_iff, mem_union, not_or] using hb
  let Z := connectedComponentIn Sᶜ b
  have hneWZ : W ≠ Z := fun he => hb'.2 (he ▸ mem_connectedComponentIn hb'.1)
  have hna : γ 0 ∈ closure W := frontier_subset_closure (h.component_frontier haS ▸ mem_range_self 0)
  have hnb : γ 0 ∈ closure Z := frontier_subset_closure (h.component_frontier hb'.1 ▸ mem_range_self 0)
  obtain ⟨A⟩ := h.exists_chart 0
  have H {s : ℝ} (hs : s ≠ 0) {u w : ℂ}
      (hu : A.side s ⊆ connectedComponentIn Sᶜ u) (hw : A.side s ⊆ connectedComponentIn Sᶜ w) :
      connectedComponentIn Sᶜ u = connectedComponentIn Sᶜ w := by
    have hsn : (A.side s).Nonempty := by
      by_contra hn
      simpa [not_nonempty_iff_eq_empty.mp hn] using A.line_in_closure A.mem_near (mem_range_self 0) hs
    obtain ⟨z, hz⟩ := hsn
    exact eq_component (hu hz) (hw hz)
  have hcover {z : ℂ} (hz : z ∉ S) : z ∈ W ∨ z ∈ Z := by
    have hzc : γ 0 ∈ closure (connectedComponentIn Sᶜ z) :=
      frontier_subset_closure (h.component_frontier hz ▸ mem_range_self 0)
    have hzself := mem_connectedComponentIn (F := Sᶜ) (x := z) hz
    rcases A.component_choices hna with hWp | hWm <;>
      rcases A.component_choices hnb with hZp | hZm
    · exact (hneWZ (H one_ne_zero hWp hZp)).elim
    · rcases A.component_choices hzc with hzp | hzm
      · exact Or.inl (show z ∈ connectedComponentIn Sᶜ a by rw [H one_ne_zero hWp hzp]; exact hzself)
      · exact Or.inr (show z ∈ connectedComponentIn Sᶜ b by rw [H (by norm_num) hZm hzm]; exact hzself)
    · rcases A.component_choices hzc with hzp | hzm
      · exact Or.inr (show z ∈ connectedComponentIn Sᶜ b by rw [H one_ne_zero hZp hzp]; exact hzself)
      · exact Or.inl (show z ∈ connectedComponentIn Sᶜ a by rw [H (by norm_num) hWm hzm]; exact hzself)
    · exact (hneWZ (H (by norm_num) hWm hZm)).elim
  refine ⟨⟨a, b, haS, hb'.1, hab, ?_, hcover⟩⟩
  intro hZb
  have hall : (S ∪ W) ∪ Z = univ := by
    refine eq_univ_of_forall fun z => ?_
    by_cases hz : z ∈ S
    · exact Or.inl (Or.inl hz)
    · rcases hcover hz with hw | hZ
      · exact Or.inl (Or.inr hw)
      · exact Or.inr hZ
  exact complex_unbounded (hall ▸ (h.compact.isBounded.union hab).union hZb)

namespace Regions

variable {v : ℂ → ℂ} {γ : ℝ → ℂ} (G : Regions (range γ))

theorem isOpen_inside (h : Regular v γ) : IsOpen G.inside := h.compact.isClosed.isOpen_compl.connectedComponentIn

theorem isOpen_outside (h : Regular v γ) : IsOpen G.outside := h.compact.isClosed.isOpen_compl.connectedComponentIn

theorem frontier_inside (h : Regular v γ) : frontier G.inside = range γ := h.component_frontier G.boundedOff

theorem frontier_outside (h : Regular v γ) : frontier G.outside = range γ := h.component_frontier G.unboundedOff

theorem closure_inside (h : Regular v γ) : closure G.inside = G.inside ∪ range γ := by
  rw [closure_eq_interior_union_frontier, (G.isOpen_inside h).interior_eq, G.frontier_inside h]

theorem closure_outside (h : Regular v γ) : closure G.outside = G.outside ∪ range γ := by
  rw [closure_eq_interior_union_frontier, (G.isOpen_outside h).interior_eq, G.frontier_outside h]

theorem outside_not_closure (h : Regular v γ) {z : ℂ} (hz : z ∈ G.outside) : z ∉ closure G.inside := by
  rw [G.closure_inside h]
  rintro (hU | hS)
  · exact Set.disjoint_left.mp G.disjoint hU hz
  · exact connectedComponentIn_subset _ _ hz hS

theorem interior_closure_inside (h : Regular v γ) : interior (closure G.inside) = G.inside := by
  have hs : G.outsideᶜ = closure G.inside := by
    ext z
    rw [G.closure_inside h]
    constructor
    · intro hz
      by_cases hS : z ∈ range γ
      · exact Or.inr hS
      · exact Or.inl ((G.cover hS).resolve_right hz)
    · intro hz hz'
      exact G.outside_not_closure h hz' (G.closure_inside h ▸ hz)
  rw [← hs, interior_compl, G.closure_outside h]
  ext z
  constructor
  · intro hz
    exact (G.cover (fun hS => hz (Or.inr hS))).resolve_right (fun ho => hz (Or.inl ho))
  · intro hz
    rintro (ho | hS)
    · exact Set.disjoint_left.mp G.disjoint hz ho
    · exact connectedComponentIn_subset _ _ hz hS

def LeftAt (v : ℂ → ℂ) (t : ℝ) : Prop :=
  ∀ᶠ a in 𝓝[>] (0 : ℝ), γ t + (↑(a : ℝ) : ℂ) * (Complex.I * v (γ t)) ∈ G.inside

theorem chart_orientation (h : Regular v γ) (t : ℝ) (A : FlatChart (range γ) v (γ t)) :
    ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ A.side s ⊆ G.inside ∧ A.side (-s) ⊆ G.outside ∧
      ∀ u, γ u ∈ A.near → (G.LeftAt v u ↔ s = 1) := by
  have hpS : γ t ∈ range γ := mem_range_self t
  have hpW : γ t ∈ closure G.inside := by
    rw [G.closure_inside h]
    exact Or.inr hpS
  have hpZ : γ t ∈ closure G.outside := by
    rw [G.closure_outside h]
    exact Or.inr hpS
  obtain ⟨s, hs, hsW, hsZ⟩ := G.choose_sides A hpS hpW hpZ
  refine ⟨s, hs, hsW, hsZ, ?_⟩
  intro u hu
  have hI : ((Complex.I * v (γ u)) / v (γ u)).im = 1 := by
    simp [mul_div_cancel_right₀ _ (h.nonzero u)]
  rcases hs with rfl | rfl
  · refine ⟨fun _ => rfl, fun _ => ?_⟩
    exact ((A.ray_into_side hu (mem_range_self u) (s := 1)
      (by rw [hI]; norm_num)).mono fun _ hx => hsW hx)
  · refine ⟨fun hin => ?_, fun he => (by norm_num at he)⟩
    exfalso
    have hout := (A.ray_into_side hu (mem_range_self u) (s := -(-1 : ℝ))
      (by rw [hI]; norm_num)).mono fun _ hx => hsZ hx
    obtain ⟨_, hU, hZ⟩ := (hin.and hout).exists
    exact Set.disjoint_left.mp G.disjoint hU hZ

/-- Continuity of the orbit makes the choice of inward side constant. -/
theorem orientation (h : Regular v γ) :
    ∃ s : ℝ, (s = 1 ∨ s = -1) ∧
      (∀ (t : ℝ) (d : ℂ), 0 < s * (d / v (γ t)).im →
        ∀ᶠ a in 𝓝[>] (0 : ℝ), γ t + (↑(a : ℝ) : ℂ) * d ∈ G.inside) ∧
      (∀ (t : ℝ) (d : ℂ), s * (d / v (γ t)).im < 0 →
        ∀ᶠ a in 𝓝[>] (0 : ℝ), γ t + (↑(a : ℝ) : ℂ) * d ∈ G.outside) := by
  classical
  let L := {t | G.LeftAt v t}
  have H (t : ℝ) : ∀ᶠ u in 𝓝 t, G.LeftAt v u ↔ G.LeftAt v t := by
    obtain ⟨A⟩ := h.exists_chart t
    obtain ⟨s, _, _, _, hs⟩ := G.chart_orientation h t A
    filter_upwards [h.cont.continuousAt (A.isOpen_near.mem_nhds A.mem_near)] with u hu
    exact (hs u hu).trans (hs t A.mem_near).symm
  have Hcl : IsClopen L := by
    constructor
    · apply isOpen_compl_iff.mp
      rw [isOpen_iff_mem_nhds]
      exact fun t ht => (H t).mono fun u hu (hl : G.LeftAt v u) => ht (hu.mp hl)
    · rw [isOpen_iff_mem_nhds]
      exact fun t ht => (H t).mono fun _ hu => hu.mpr ht
  have hs (s : ℝ) (hs' : s = 1 ∨ s = -1) (hL : ∀ t, G.LeftAt v t ↔ s = 1) :
      (∀ (t : ℝ) (d : ℂ), 0 < s * (d / v (γ t)).im →
        ∀ᶠ a in 𝓝[>] (0 : ℝ), γ t + (↑(a : ℝ) : ℂ) * d ∈ G.inside) ∧
      (∀ (t : ℝ) (d : ℂ), s * (d / v (γ t)).im < 0 →
        ∀ᶠ a in 𝓝[>] (0 : ℝ), γ t + (↑(a : ℝ) : ℂ) * d ∈ G.outside) := by
    have Hs (t : ℝ) : ∃ A : FlatChart (range γ) v (γ t),
        A.side s ⊆ G.inside ∧ A.side (-s) ⊆ G.outside := by
      obtain ⟨A⟩ := h.exists_chart t
      obtain ⟨a, ha, haW, haZ, haL⟩ := G.chart_orientation h t A
      have heq := (hL t).symm.trans (haL t A.mem_near)
      have : s = a := by rcases hs' with rfl | rfl <;> rcases ha with rfl | rfl <;> norm_num at *
      exact ⟨A, this ▸ haW, this ▸ haZ⟩
    constructor
    · intro t d hd
      obtain ⟨A, hAW, _⟩ := Hs t
      exact (A.ray_into_side A.mem_near (mem_range_self t) hd).mono fun _ hx => hAW hx
    · intro t d hd
      obtain ⟨A, _, hAZ⟩ := Hs t
      have hd' : 0 < -s * (d / v (γ t)).im := by rwa [neg_mul, neg_pos]
      exact (A.ray_into_side A.mem_near (mem_range_self t) hd').mono fun _ hx => hAZ hx
  rcases isClopen_iff.mp Hcl with hEmpty | hAll
  · refine ⟨-1, Or.inr rfl, hs (-1) (Or.inr rfl) fun t => ?_⟩
    have E : ¬ G.LeftAt v t := by
      intro ht
      have ht' : t ∈ L := ht
      rw [hEmpty] at ht'
      exact ht'
    exact ⟨fun ht => (E ht).elim, fun he => (by norm_num at he)⟩
  · refine ⟨1, Or.inl rfl, hs 1 (Or.inl rfl) fun t => ?_⟩
    exact ⟨fun _ => rfl, fun _ => (show t ∈ L by rw [hAll]; exact mem_univ t)⟩

end Regions


noncomputable def field (B : Finset ℝ) (c : ℝ → ℝ) (α : ℝ) (z : ℂ) : ℂ :=
  (α : ℂ) * Complex.I * z + ∑ r ∈ B, (c r : ℂ) / (z - (r : ℂ))

noncomputable def fieldD (B : Finset ℝ) (c : ℝ → ℝ) (α : ℝ) (z : ℂ) : ℂ :=
  (α : ℂ) * Complex.I + ∑ r ∈ B, -(c r : ℂ) / (z - (r : ℂ)) ^ 2

theorem field_deriv {B : Finset ℝ} {c : ℝ → ℝ} {α : ℝ} {z : ℂ}
    (hz : ∀ r ∈ B, z ≠ (r : ℂ)) : HasDerivAt (field B c α) (fieldD B c α z) z := by
  unfold field fieldD
  have H (r) (hr : r ∈ B) :
      HasDerivAt (fun x : ℂ => (c r : ℂ) / (x - (r : ℂ))) (-(c r : ℂ) / (z - (r : ℂ)) ^ 2) z := by
    simpa using (hasDerivAt_const z (c r : ℂ)).fun_div
      ((hasDerivAt_id z).sub_const (r : ℂ)) (sub_ne_zero.mpr (hz r hr))
  simpa using ((hasDerivAt_id z).const_mul ((α : ℂ) * Complex.I)).fun_add (HasDerivAt.fun_sum H)

def invDomain (o : ℂ) (B : Finset ℝ) : Set ℂ :=
  {w | ∀ r ∈ B, 1 + (o - (r : ℂ)) * w ≠ 0}

noncomputable def invD (o : ℂ) (B : Finset ℝ) (c : ℝ → ℝ) (α : ℝ) (w : ℂ) : ℂ :=
  (α : ℂ) * Complex.I +
    ∑ r ∈ B, -(c r : ℂ) * w ^ 2 / (1 + (o - (r : ℂ)) * w) ^ 2

theorem invD_zero (o : ℂ) (B : Finset ℝ) (c : ℝ → ℝ) (α : ℝ) :
    invD o B c α 0 = (α : ℂ) * Complex.I := by simp [invD]

theorem invD_diff {o : ℂ} {B : Finset ℝ} {c : ℝ → ℝ} {α : ℝ} {w : ℂ}
    (hw : w ∈ invDomain o B) : DifferentiableAt ℂ (invD o B c α) w := by
  unfold invD
  have H : DifferentiableAt ℂ (fun _ : ℂ => (α : ℂ) * Complex.I) w := differentiableAt_const _
  refine H.fun_add (DifferentiableAt.fun_sum fun r hr => ?_)
  exact ((differentiableAt_const _).fun_mul (differentiableAt_id.pow 2)).div
    (((differentiableAt_const _).fun_add ((differentiableAt_const _).fun_mul differentiableAt_id)).pow 2)
    (pow_ne_zero _ (hw r hr))

theorem invDomain_open (o : ℂ) (B : Finset ℝ) : IsOpen (invDomain o B) := by
  have hQ : invDomain o B = ⋂ r ∈ B, {w | 1 + (o - (r : ℂ)) * w ≠ 0} := by
    ext w; simp [invDomain]
  rw [hQ]
  refine isOpen_biInter_finset fun r _ => ?_
  change IsOpen ((fun w : ℂ => 1 + (o - (r : ℂ)) * w) ⁻¹' {x | x ≠ 0})
  exact isOpen_ne.preimage (by fun_prop)

theorem invDomain_preconnected (o : ℂ) (B : Finset ℝ) : IsPreconnected (invDomain o B) := by
  let bad : Set ℂ := (fun r : ℝ => -(o - (r : ℂ))⁻¹) '' (↑(B.filter (fun r : ℝ => o ≠ (r : ℂ))) : Set ℝ)
  have heq : invDomain o B = badᶜ := by
    ext w
    change (∀ r ∈ B, 1 + (o - (r : ℂ)) * w ≠ 0) ↔ w ∉ bad
    constructor
    · rintro hw ⟨r, hr, rfl⟩
      obtain ⟨hB, ho⟩ := Finset.mem_filter.mp hr
      apply hw r hB
      rw [mul_neg, mul_inv_cancel₀ (sub_ne_zero.mpr ho), add_neg_cancel]
    · intro hw r hr hzero
      have ho : o ≠ (r : ℂ) := by
        intro ho; simp [ho] at hzero
      have H : -(o - (r : ℂ))⁻¹ = w := by
        apply (mul_left_cancel₀ (sub_ne_zero.mpr ho))
        rw [mul_neg, mul_inv_cancel₀ (sub_ne_zero.mpr ho)]
        linear_combination -hzero
      exact hw ⟨r, Finset.mem_filter.mpr ⟨hr, ho⟩, H⟩
  rw [heq]
  have hf : bad.Finite := (B.filter (fun r : ℝ => o ≠ (r : ℂ))).finite_toSet.image _
  exact (hf.countable.isPathConnected_compl_of_one_lt_rank
    (Complex.rank_real_complex ▸ Nat.one_lt_ofNat)).isConnected.isPreconnected

theorem inv_mul_identity {o w : ℂ} {r : ℝ} (hw : w ≠ 0) :
    (o + w⁻¹ - (r : ℂ)) * w = 1 + (o - (r : ℂ)) * w := by
  calc
    _ = (o - (r : ℂ)) * w + w⁻¹ * w := by ring
    _ = _ := by rw [inv_mul_cancel₀ hw, add_comm]

theorem invD_agrees {o w : ℂ} {B : Finset ℝ} {c : ℝ → ℝ} {α : ℝ}
    (hw : w ≠ 0) (_hz : ∀ r ∈ B, o + w⁻¹ ≠ (r : ℂ)) :
    invD o B c α w = fieldD B c α (o + w⁻¹) := by
  unfold invD fieldD
  congr 1
  apply Finset.sum_congr rfl
  intro r hr
  rw [← inv_mul_identity hw, mul_pow]
  field_simp [hw, sub_ne_zero.mpr (_hz r hr)]


def exteriorInv (o : ℂ) (U : Set ℂ) : Set ℂ :=
  {w | w = 0 ∨ o + w⁻¹ ∉ U}

theorem exteriorInv_closed {o : ℂ} {U : Set ℂ} (hu : IsOpen U) :
    IsClosed (exteriorInv o U) := by
  apply isOpen_compl_iff.mp
  rw [isOpen_iff_mem_nhds]
  intro w hw
  change ¬(w = 0 ∨ o + w⁻¹ ∉ U) at hw
  push Not at hw
  have hg : ContinuousAt (fun x : ℂ => o + x⁻¹) w :=
    continuousAt_const.add (continuousAt_id.inv₀ hw.1)
  filter_upwards [isOpen_ne.mem_nhds hw.1, hg (hu.mem_nhds hw.2)] with x hx hxu
  exact fun hh => hh.elim hx (fun hn => hn hxu)

theorem exteriorInv_bounded {o : ℂ} {U : Set ℂ} (hu : IsOpen U) (ho : o ∈ U) :
    Bornology.IsBounded (exteriorInv o U) := by
  obtain ⟨ε, hε, hεu⟩ := Metric.mem_nhds_iff.mp (hu.mem_nhds ho)
  refine (Metric.isBounded_iff_subset_closedBall (0 : ℂ)).mpr ⟨ε⁻¹, ?_⟩
  intro w hw
  rw [mem_closedBall, dist_zero_right]
  rcases hw with rfl | hw
  · simp [inv_nonneg.mpr hε.le]
  · by_cases hw0 : w = 0
    · simp [hw0, inv_nonneg.mpr hε.le]
    · apply (le_inv_comm₀ (norm_pos_iff.mpr hw0) hε).mpr
      rw [← norm_inv]
      by_contra! hh
      apply hw
      apply hεu
      simpa [dist_eq_norm] using hh

theorem exteriorInv_nhds {o w : ℂ} {U : Set ℂ} (hb : Bornology.IsBounded U)
    (hw : w = 0 ∨ o + w⁻¹ ∉ closure U) : exteriorInv o U ∈ 𝓝 w := by
  by_cases hw0 : w = 0
  · subst w
    obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_closedBall o).mp hb
    let M : ℝ := max R 0 + 1
    have hM : 0 < M := by dsimp [M]; positivity
    apply mem_of_superset (isOpen_ball.mem_nhds (mem_ball_self (inv_pos.mpr hM)))
    intro w hw
    by_cases hw0 : w = 0
    · exact Or.inl hw0
    · refine Or.inr fun hu => ?_
      have hle := hR hu
      rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_inv] at hle
      have hn : ‖w‖ < M⁻¹ := by simpa [mem_ball] using hw
      have hlt := (lt_inv_comm₀ (norm_pos_iff.mpr hw0) hM).mp hn
      have hRM : R < M := lt_add_one (max R 0) |>.trans_le' (le_max_left _ _)
      linarith
  · have hn := hw.resolve_left hw0
    have : o + w⁻¹ ∉ U := fun h => hn (subset_closure h)
    have hg : ContinuousAt (fun z : ℂ => o + z⁻¹) w :=
      continuousAt_const.add (continuousAt_id.inv₀ hw0)
    exact mem_of_superset (hg (isClosed_closure.isOpen_compl.mem_nhds hn))
      fun z hz => Or.inr fun h => hz (subset_closure h)

/-- Inversion turns the exterior into a bounded set while preserving analyticity at infinity. -/
theorem fieldD_sign {U : Set ℂ} {o : ℂ} (ho : o ∈ U) (hU : IsOpen U)
    (hb : Bornology.IsBounded U) (hne : (frontier U).Nonempty)
    {B : Finset ℝ} {c : ℝ → ℝ} {α s : ℝ} (hs : s ≠ 0)
    (hB : ∀ r ∈ B, (r : ℂ) ∈ U) (hsign : ∀ z ∈ frontier U, 0 ≤ s * (fieldD B c α z).im) :
    (∀ z ∉ closure U, 0 < s * (fieldD B c α z).im) ∨
    (∀ z ∉ closure U, fieldD B c α z = 0) := by
  let H := invD o B c α
  let Q := invDomain o B
  let E := exteriorInv o U
  let F : ℂ → ℂ := fun w => Complex.exp ((s : ℂ) * Complex.I * H w)
  have hnF (w : ℂ) : ‖F w‖ = Real.exp (-s * (H w).im) := by
    change ‖Complex.exp ((s : ℂ) * Complex.I * H w)‖ = _
    rw [Complex.norm_exp]
    congr 1
    simp [Complex.mul_re, Complex.mul_im]
  have hE0 : 0 ∈ E := Or.inl rfl
  have hEQ : E ⊆ Q := by
    intro w hw r hr
    rcases hw with rfl | hw
    · simp
    · by_cases hw0 : w = 0
      · simp [hw0]
      · rw [← inv_mul_identity hw0]
        exact mul_ne_zero (sub_ne_zero.mpr fun he => hw (he ▸ hB r hr)) hw0
  have Qopen : IsOpen Q := invDomain_open o B
  have Qpre : IsPreconnected Q := invDomain_preconnected o B
  have Hdiff : ∀ w ∈ Q, DifferentiableAt ℂ H w := fun _ hw => invD_diff hw
  have Fdiff : ∀ w ∈ Q, DifferentiableAt ℂ F w := fun w hw =>
    (Complex.differentiableAt_exp.comp w
      ((differentiableAt_const (c := (s : ℂ) * Complex.I)).fun_mul (Hdiff w hw)))
  have Fana : AnalyticOnNhd ℂ F Q :=
    (show DifferentiableOn ℂ F Q from fun w hw => (Fdiff w hw).differentiableWithinAt).analyticOnNhd Qopen
  have eq_max {w : ℂ} (hw : w ∈ E) (hwn : E ∈ 𝓝 w) (hmax : IsMaxOn (norm ∘ F) E w) :
      EqOn F (fun _ => F w) Q := by
    have hd : ∀ᶠ u in 𝓝 w, DifferentiableAt ℂ F u :=
      Filter.Eventually.mono (Qopen.mem_nhds (hEQ hw)) fun u hu => Fdiff u hu
    exact Fana.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const Qpre
      (hEQ hw) (Complex.eventually_eq_of_isLocalMax_norm hd (hmax.isLocalMax hwn))
  have outside_eval (z : ℂ) (hz : z ∉ U) :
      ∃ w : ℂ, w ∈ E ∧ w ≠ 0 ∧ o + w⁻¹ = z ∧ H w = fieldD B c α z := by
    have hz0 : z ≠ o := fun he => hz (he ▸ ho)
    let w := (z - o)⁻¹
    have hw0 : w ≠ 0 := inv_ne_zero (sub_ne_zero.mpr hz0)
    have hwz : o + w⁻¹ = z := by simp [w]
    refine ⟨w, Or.inr (hwz.symm ▸ hz), hw0, hwz, ?_⟩
    rw [← hwz]
    exact invD_agrees hw0 (fun r hr he => hz (hwz ▸ (he.symm ▸ hB r hr)))
  have hboundary (w : ℂ) (hw : w ≠ 0) (hz : o + w⁻¹ ∈ frontier U) : ‖F w‖ ≤ 1 := by
    have hNot : o + w⁻¹ ∉ U := by
      rw [frontier, hU.interior_eq] at hz
      exact hz.2
    have hD : H w = fieldD B c α (o + w⁻¹) :=
      invD_agrees hw (fun r hr he => hNot (he ▸ hB r hr))
    rw [hnF, hD, Real.exp_le_one_iff]
    simpa only [neg_mul, neg_nonpos] using hsign _ hz
  obtain ⟨w, hw, hmax⟩ := (isCompact_of_isClosed_isBounded (exteriorInv_closed hU)
    (exteriorInv_bounded hU ho)).exists_isMaxOn ⟨0, hE0⟩
      (fun z hz => (Fdiff z (hEQ hz)).continuousAt.norm.continuousWithinAt)
  have hbound (x : ℂ) (hx : x ∈ E) : ‖F x‖ ≤ 1 := by
    refine (hmax hx).trans ?_
    by_contra! hh
    have hwin : E ∈ 𝓝 w := by
      by_cases hw0 : w = 0
      · exact exteriorInv_nhds hb (Or.inl hw0)
      · apply exteriorInv_nhds hb
        right
        intro hwu
        have hfr : o + w⁻¹ ∈ frontier U := by
          rw [frontier, hU.interior_eq]
          exact ⟨hwu, hw.resolve_left hw0⟩
        exact (not_le_of_gt hh) (hboundary w hw0 hfr)
    have he := eq_max hw hwin hmax
    obtain ⟨z, hz⟩ := hne
    have hzu : z ∉ U := by rw [frontier, hU.interior_eq] at hz; exact hz.2
    obtain ⟨y, hy, hy0, hyz, _⟩ := outside_eval z hzu
    exact (not_le_of_gt hh) (by
      have hEq : F y = F w := he (hEQ hy)
      rw [← hEq]
      exact hboundary y hy0 (hyz.symm ▸ hz))
  by_cases hstrict : ∀ z ∉ closure U, 0 < s * (fieldD B c α z).im
  · exact Or.inl hstrict
  · push Not at hstrict
    obtain ⟨z, hz, hsign'⟩ := hstrict
    obtain ⟨y, hy, hy0, hyz, hyH⟩ := outside_eval z (fun hm => hz (subset_closure hm))
    have hynorm : ‖F y‖ = 1 := by
      apply le_antisymm (hbound y hy)
      rw [hnF, hyH, Real.one_le_exp_iff]
      simpa only [neg_mul, neg_nonneg] using hsign'
    have hymax : IsMaxOn (norm ∘ F) E y := fun x hx => by
      change ‖F x‖ ≤ ‖F y‖
      rw [hynorm]
      exact hbound x hx
    have he := eq_max hy (exteriorInv_nhds hb (Or.inr (hyz.symm ▸ hz))) hymax
    have hHder (w : ℂ) (hw : w ∈ Q) : deriv H w = 0 := by
      have hFw : HasDerivAt F 0 w :=
        (hasDerivAt_const w (F y)).congr_of_eventuallyEq
          (Filter.Eventually.mono (Qopen.mem_nhds hw) fun x hx => he hx)
      have hu : HasDerivAt (fun x => (s : ℂ) * Complex.I * H x)
          ((s : ℂ) * Complex.I * deriv H w) w :=
        (Hdiff w hw).hasDerivAt.const_mul _
      have hm := hu.cexp.deriv
      have hzero : F w * ((s : ℂ) * Complex.I * deriv H w) = 0 :=
        hm.symm.trans hFw.deriv
      exact (mul_eq_zero.mp ((mul_eq_zero.mp hzero).resolve_left (Complex.exp_ne_zero _))).resolve_left
        (mul_ne_zero (Complex.ofReal_ne_zero.mpr hs) Complex.I_ne_zero)
    have hH (w : ℂ) (hw : w ∈ Q) : H w = 0 := by
      have hα : (α : ℝ) = 0 := by
        have hn : ‖F 0‖ = 1 := (congrArg norm (he (hEQ hE0))).trans hynorm
        rw [hnF, show H 0 = (α : ℂ) * Complex.I from invD_zero _ _ _ _, Real.exp_eq_one_iff] at hn
        have hmul : -s * α = 0 := by simpa [Complex.mul_im] using hn
        exact (mul_eq_zero.mp hmul).resolve_left (neg_ne_zero.mpr hs)
      have hh := Qopen.is_const_of_deriv_eq_zero Qpre
        (fun v hv => (Hdiff v hv).differentiableWithinAt) (fun v hv => hHder v hv)
        hw (hEQ hE0)
      simpa [H, invD_zero, hα] using hh
    right
    intro z hz
    obtain ⟨y, hy, _, _, hyH⟩ := outside_eval z (fun hm => hz (subset_closure hm))
    exact hyH.symm.trans (hH y (hEQ hy))


structure Inward {γ : ℝ → ℂ} (G : Regions (range γ)) (v : ℂ → ℂ) where
  sign : ℝ
  sign_cases : sign = 1 ∨ sign = -1
  inside_ray : ∀ (t : ℝ) (d : ℂ), 0 < sign * (d / v (γ t)).im →
    ∀ᶠ a in 𝓝[>] (0 : ℝ), γ t + (↑(a : ℝ) : ℂ) * d ∈ G.inside
  outside_ray : ∀ (t : ℝ) (d : ℂ), sign * (d / v (γ t)).im < 0 →
    ∀ᶠ a in 𝓝[>] (0 : ℝ), γ t + (↑(a : ℝ) : ℂ) * d ∈ G.outside

theorem Inward.sign_ne_zero {v : ℂ → ℂ} {γ : ℝ → ℂ} {G : Regions (range γ)} (I : Inward G v) :
    I.sign ≠ 0 := by rcases I.sign_cases with H | H <;> rw [H] <;> norm_num

theorem Regular.exists_inward {v : ℂ → ℂ} {γ : ℝ → ℂ} (h : Regular v γ) (G : Regions (range γ)) :
    Nonempty (Inward G v) := by
  obtain ⟨s, hs, hl, hr⟩ := G.orientation h
  exact ⟨⟨s, hs, hl, hr⟩⟩

theorem second_nonneg {f g : ℝ → ℝ} {x a : ℝ} (hmin : IsMinOn f univ x)
    (hf : ∀ y, HasDerivAt f (g y) y) (hg : HasDerivAt g a x) : 0 ≤ a := by
  by_contra! ha
  have hg0 : g x = 0 := (hf x).deriv.symm.trans (hmin.isLocalMin univ_mem).deriv_eq_zero
  have hgneg : ∀ᶠ y in 𝓝[>] x, g y < 0 := by
    simpa [hg0] using eventually_pos_of_pos_deriv hg.neg (neg_pos.mpr ha)
  obtain ⟨b, hb, hgb⟩ := (nhdsGT_basis x).eventually_iff.mp hgneg
  have hanti : StrictAntiOn f (Icc x b) :=
    strictAntiOn_of_deriv_neg (convex_Icc _ _) (fun y _ => (hf y).continuousAt.continuousWithinAt)
      (fun y hy => by rw [(hf y).deriv]; exact hgb (by simpa using hy))
  exact not_lt_of_ge (hmin (show b ∈ univ from trivial)) (hanti ⟨le_rfl, hb.le⟩ ⟨hb.le, le_rfl⟩ hb)

theorem Regular.velocity_deriv {v : ℂ → ℂ} {γ : ℝ → ℂ} (h : Regular v γ)
    {t : ℝ} {d : ℂ} (hv : HasDerivAt v d (γ t)) :
    HasDerivAt (v ∘ γ) (d * v (γ t)) t := by
  simpa only [smul_apply, one_apply_eq_self, smul_eq_mul] using
    hv.complexToReal_fderiv.comp_hasDerivAt t (h.deriv t)

theorem convex_param {S : Set ℂ} (hc : Convex ℝ S) {x y : ℂ} (hx : x ∈ S) (hy : y ∈ S)
    {a : ℝ} (ha : a ∈ Icc 0 1) : x + (a : ℂ) * (y - x) ∈ S := by
  have hh := hc hx hy (a := 1 - a) (b := a) (sub_nonneg.mpr ha.2) ha.1 (by ring)
  have he : (1 - a) • x + a • y = x + (a : ℂ) * (y - x) := by
    simp only [Complex.real_smul, Complex.ofReal_sub, Complex.ofReal_one]
    ring
  exact he ▸ hh

theorem Inward.curvature_of_convex {v : ℂ → ℂ} {γ : ℝ → ℂ} {G : Regions (range γ)}
    (I : Inward G v) (h : Regular v γ) (hc : Convex ℝ G.inside)
    (vD : ℂ → ℂ) (hD : ∀ t, HasDerivAt v (vD (γ t)) (γ t)) :
    ∀ t, 0 ≤ I.sign * (vD (γ t)).im := by
  intro t
  have hcurve : range γ ⊆ closure G.inside := by
    rw [G.closure_inside h]
    exact subset_union_right
  have hsupport (y : ℂ) (hy : y ∈ closure G.inside) :
      0 ≤ I.sign * ((y - γ t) / v (γ t)).im := by
    by_contra! hn
    obtain ⟨a, haZ, ha⟩ := ((I.outside_ray t _ hn).and (Ioo_mem_nhdsGT zero_lt_one)).exists
    have hm := convex_param hc.closure (hcurve (mem_range_self t)) hy
      (show a ∈ Icc (0:ℝ) 1 from ⟨ha.1.le, ha.2.le⟩)
    exact G.outside_not_closure h haZ hm
  let f : ℝ → ℝ := fun u => I.sign * ((γ u - γ t) / v (γ t)).im
  let g : ℝ → ℝ := fun u => I.sign * (v (γ u) / v (γ t)).im
  have hmin : IsMinOn f univ t := by
    intro u _
    change f t ≤ f u
    simpa [f] using hsupport (γ u) (hcurve (mem_range_self u))
  have hf (u) : HasDerivAt f (g u) u :=
    (Complex.imCLM.hasFDerivAt.comp_hasDerivAt u
      (((h.deriv u).sub_const (γ t)).div_const (v (γ t)))).const_mul I.sign
  have hg : HasDerivAt g (I.sign * (vD (γ t)).im) t := by
    have H := ((h.velocity_deriv (hD t)).div_const (v (γ t))).congr_deriv
      (mul_div_cancel_right₀ _ (h.nonzero t))
    exact (Complex.imCLM.hasFDerivAt.comp_hasDerivAt t H).const_mul I.sign
  exact second_nonneg hmin hf hg

theorem Inward.sign_matches_curvature {v : ℂ → ℂ} {γ : ℝ → ℂ} {G : Regions (range γ)}
    (I : Inward G v) (h : Regular v γ) (vD : ℂ → ℂ)
    (hD : ∀ t, HasDerivAt v (vD (γ t)) (γ t)) {s : ℝ} (hs : s = 1 ∨ s = -1)
    (hcurv : ∀ t, 0 < s * (vD (γ t)).im) : I.sign = s := by
  have hC : IsCompact (closure G.inside) := G.bounded.isCompact_closure
  have hnon : (closure G.inside).Nonempty := ⟨_, subset_closure (mem_connectedComponentIn G.boundedOff)⟩
  obtain ⟨p, hp, hmax⟩ := hC.exists_isMaxOn hnon Complex.continuous_re.continuousOn
  have hpOff : p ∉ G.inside := by
    intro hpi
    let q : ℝ → ℂ := fun a => p + (a : ℂ)
    have hq : Continuous q := by fun_prop
    have hq0 : q 0 = p := by simp [q]
    have ht : Tendsto q (𝓝[>] (0 : ℝ)) (𝓝 p) :=
      hq0 ▸ hq.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have hev : ∀ᶠ a in 𝓝[>] (0 : ℝ), q a ∈ G.inside := ht ((G.isOpen_inside h).mem_nhds hpi)
    obtain ⟨a, ha, ha0⟩ := (hev.and (self_mem_nhdsWithin (s := Ioi (0:ℝ)))).exists
    have hle : (q a).re ≤ p.re := hmax (subset_closure ha)
    have : 0 < a := ha0
    simp [q] at hle
    linarith
  obtain ⟨t, rfl⟩ : p ∈ range γ := by
    rw [G.closure_inside h] at hp
    exact hp.resolve_left hpOff
  have hmax' : IsMaxOn (fun u => (γ u).re) univ t := by
    intro u _
    apply hmax
    rw [G.closure_inside h]
    exact Or.inr (mem_range_self u)
  have hder (u) : HasDerivAt (fun u => (γ u).re) (v (γ u)).re u :=
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt u (h.deriv u)
  have hvr : (v (γ t)).re = 0 :=
    (hder t).deriv.symm.trans (hmax'.isLocalMax univ_mem).deriv_eq_zero
  have hvi : (v (γ t)).im ≠ 0 := fun hi => h.nonzero t (Complex.ext hvr hi)
  have hsign : I.sign * (1 / v (γ t)).im ≤ 0 := by
    by_contra! hi
    obtain ⟨a, ha, ha0⟩ := ((I.inside_ray t 1 hi).and
      (self_mem_nhdsWithin (s := Ioi (0:ℝ)))).exists
    have hle : (γ t + (a : ℂ) * 1).re ≤ (γ t).re := hmax (subset_closure ha)
    have : 0 < a := ha0
    simp at hle
    linarith
  have hsig : 0 < I.sign * (v (γ t)).im := by
    rw [one_div, Complex.inv_im, ← mul_div_assoc] at hsign
    have hh := (div_le_iff₀ (Complex.normSq_pos.mpr (h.nonzero t))).mp hsign
    rw [zero_mul, mul_neg, neg_nonpos] at hh
    exact lt_of_le_of_ne hh (Ne.symm (mul_ne_zero I.sign_ne_zero hvi))
  have hmin : IsMinOn (fun u => -(γ u).re) univ t := by
    intro u hu
    have hh : (γ u).re ≤ (γ t).re := hmax' hu
    exact neg_le_neg hh
  have hh := second_nonneg hmin (fun u => (hder u).neg)
    ((Complex.reCLM.hasFDerivAt.comp_hasDerivAt t (h.velocity_deriv (hD t))).neg)
  have hprod : 0 ≤ (vD (γ t)).im * (v (γ t)).im := by
    simpa [Complex.mul_re, hvr] using hh
  have hcv := hcurv t
  rcases I.sign_cases with hI | hI <;> rcases hs with hs | hs
  · exact hI.trans hs.symm
  · rw [hI, one_mul] at hsig
    rw [hs, neg_one_mul, neg_pos] at hcv
    exact False.elim (not_lt_of_ge hprod (mul_neg_of_neg_of_pos hcv hsig))
  · rw [hI, neg_one_mul, neg_pos] at hsig
    rw [hs, one_mul] at hcv
    exact False.elim (not_lt_of_ge hprod (mul_neg_of_pos_of_neg hcv hsig))
  · exact hI.trans hs.symm

theorem Regular.nonzero_deriv_somewhere {v : ℂ → ℂ} {γ : ℝ → ℂ} (h : Regular v γ)
    (vD : ℂ → ℂ) (hD : ∀ t, HasDerivAt v (vD (γ t)) (γ t)) :
    ¬ (∀ t, vD (γ t) = 0) := by
  intro hz
  have hv (t : ℝ) : HasDerivAt (v ∘ γ) 0 t := by
    simpa [hz t] using h.velocity_deriv (hD t)
  have hvC (t : ℝ) : v (γ t) = v (γ 0) :=
    isOpen_univ.is_const_of_deriv_eq_zero isPreconnected_univ
      (fun u _ => (hv u).differentiableAt.differentiableWithinAt)
      (fun u _ => (hv u).deriv) (mem_univ t) (mem_univ 0)
  let η : ℝ → ℂ := fun t => γ 0 + (t : ℂ) * v (γ 0)
  have hη (t : ℝ) : HasDerivAt η (v (γ 0)) t := by
    simpa [η] using ((hasDerivAt_id t).ofReal_comp.mul_const (v (γ 0))).const_add (γ 0)
  have heq : EqOn γ η univ := isOpen_univ.eqOn_of_deriv_eq isPreconnected_univ
    (fun u _ => (h.deriv u).differentiableAt.differentiableWithinAt) (fun u _ => (hη u).differentiableAt.differentiableWithinAt)
    (fun u _ => (h.deriv u).deriv.trans ((hvC u).trans (hη u).deriv.symm))
    (mem_univ 0) (by simp [η])
  obtain ⟨T, hT, hper, _⟩ := h.period
  have he := (heq (mem_univ T)).symm.trans hper.eq
  have hzero : (T : ℂ) * v (γ 0) = 0 := by
    change γ 0 + (T : ℂ) * v (γ 0) = γ 0 at he
    exact add_left_cancel (he.trans (add_zero _).symm)
  exact (mul_ne_zero (Complex.ofReal_ne_zero.mpr hT.ne') (h.nonzero 0)) hzero


theorem Inward.boundary_gap {v : ℂ → ℂ} {γ : ℝ → ℂ} {G : Regions (range γ)}
    (I : Inward G v) (h : Regular v γ) {x d : ℂ}
    (hx : x ∈ closure G.inside)
    (hgap : ∀ᶠ a in 𝓝[>] (0 : ℝ), x + (↑(a : ℝ) : ℂ) * d ∉ closure G.inside) :
    x ∈ range γ ∧ I.sign * (d / v x).im ≤ 0 := by
  have hxS : x ∈ range γ := by
    rw [G.closure_inside h] at hx
    refine hx.resolve_left fun hxi => ?_
    let q : ℝ → ℂ := fun a => x + (a : ℂ) * d
    have hq : Continuous q := by fun_prop
    have hq0 : q 0 = x := by simp [q]
    have ht : Tendsto q (𝓝[>] (0 : ℝ)) (𝓝 x) :=
      hq0 ▸ hq.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have hv : ∀ᶠ a in 𝓝[>] (0 : ℝ), q a ∈ G.inside := ht ((G.isOpen_inside h).mem_nhds hxi)
    obtain ⟨_, ha, ha'⟩ := (hv.and hgap).exists
    exact ha' (subset_closure ha)
  refine ⟨hxS, ?_⟩
  obtain ⟨t, rfl⟩ := hxS
  by_contra! hn
  obtain ⟨_, hU, hN⟩ := ((I.inside_ray t d hn).and hgap).exists
  exact hN (subset_closure hU)

theorem div_im_flip_le {v d : ℂ} (hv : v ≠ 0) (hd : d ≠ 0) (s : ℝ) :
    s * (d / v).im ≤ 0 ↔ 0 ≤ s * (v / d).im := by
  simp only [Complex.div_im, ← sub_div, ← mul_div_assoc,
    div_le_iff₀ (Complex.normSq_pos.mpr hv), le_div_iff₀ (Complex.normSq_pos.mpr hd), zero_mul]
  have he : s * (v.im * d.re - v.re * d.im) = -(s * (d.im * v.re - d.re * v.im)) := by ring
  rw [he, neg_nonneg]

/-- On a gap in a chord, the normal velocity would increase between incompatible endpoint signs. -/
theorem Inward.convex_of_rays {v : ℂ → ℂ} {γ : ℝ → ℂ} {G : Regions (range γ)}
    (I : Inward G v) (h : Regular v γ) (vD : ℂ → ℂ)
    (hD : ∀ z ∉ G.inside, HasDerivAt v (vD z) z)
    (hpos : ∀ z ∉ G.inside, 0 < I.sign * (vD z).im) :
    Convex ℝ G.inside := by
  suffices hC : Convex ℝ (closure G.inside) by
    rw [← G.interior_closure_inside h]
    exact hC.interior
  let C := closure G.inside
  change Convex ℝ C
  rw [convex_iff_segment_subset]
  intro x hx y hy u hu
  obtain ⟨r, hr, hru⟩ := (segment_eq_image ℝ x y ▸ hu)
  let d := y - x
  let P : ℝ → ℂ := fun t => x + (t : ℂ) * d
  have CP : Continuous P := by fun_prop
  have P0 : P 0 = x := by simp [P]
  have P1 : P 1 = y := by simp [P, d]
  have huP : P r = u := by
    calc
      P r = (1 - r) • x + r • y := by
        simp only [P, d, Complex.real_smul, Complex.ofReal_sub, Complex.ofReal_one]
        ring
      _ = u := hru
  by_contra hcu
  have hrn : P r ∉ C := huP.symm ▸ hcu
  have hdl : d ≠ 0 := by
    intro hdz
    apply hrn
    simpa [P, hdz] using hx
  have hpre : IsClosed (P ⁻¹' C) := isClosed_closure.preimage CP
  have Ac : IsCompact (Icc 0 r ∩ P ⁻¹' C) := isCompact_Icc.inter_right hpre
  have Bc : IsCompact (Icc r 1 ∩ P ⁻¹' C) := isCompact_Icc.inter_right hpre
  obtain ⟨a, ha, hamax⟩ := Ac.exists_isMaxOn
    ⟨0, ⟨⟨le_rfl, hr.1⟩, (show P 0 ∈ C by rwa [P0])⟩⟩ continuous_id.continuousOn
  obtain ⟨b, hb, hbmin⟩ := Bc.exists_isMinOn
    ⟨1, ⟨⟨hr.2, le_rfl⟩, (show P 1 ∈ C by rwa [P1])⟩⟩ continuous_id.continuousOn
  have har : a < r := lt_of_le_of_ne ha.1.2 (fun he => hrn (he ▸ (show P a ∈ C from ha.2)))
  have hrb : r < b := lt_of_le_of_ne hb.1.1 (fun he => hrn (he.symm ▸ (show P b ∈ C from hb.2)))
  have gap (t : ℝ) (hta : a < t) (htb : t < b) : P t ∉ C := by
    intro ht
    by_cases htr : t ≤ r
    · exact not_lt_of_ge (hamax ⟨⟨ha.1.1.trans hta.le, htr⟩, ht⟩) hta
    · exact not_lt_of_ge (hbmin ⟨⟨le_of_lt (lt_of_not_ge htr), htb.le.trans hb.1.2⟩, ht⟩) htb
  have hab : a < b := har.trans hrb
  have ga : ∀ᶠ e in 𝓝[>] (0 : ℝ), P a + (↑(e : ℝ) : ℂ) * d ∉ C := by
    filter_upwards [Ioo_mem_nhdsGT (sub_pos.mpr hab)] with e he
    change 0 < e ∧ e < b-a at he
    have hd : P a + (e : ℂ) * d = P (a + e) := by simp only [P, Complex.ofReal_add]; ring
    rw [hd]
    exact gap _ (by linarith [he.1]) (by linarith [he.2])
  have gb : ∀ᶠ e in 𝓝[>] (0 : ℝ), P b + (↑(e : ℝ) : ℂ) * (-d) ∉ C := by
    filter_upwards [Ioo_mem_nhdsGT (sub_pos.mpr hab)] with e he
    change 0 < e ∧ e < b-a at he
    have hd : P b + (e : ℂ) * (-d) = P (b - e) := by simp only [P, Complex.ofReal_sub]; ring
    rw [hd]
    exact gap _ (by linarith [he.2]) (by linarith [he.1])
  obtain ⟨haS, haSign⟩ := I.boundary_gap h ha.2 ga
  obtain ⟨hbS, hbSign⟩ := I.boundary_gap h hb.2 gb
  have hnv (t : ℝ) (ht : P t ∈ range γ) : v (P t) ≠ 0 := by
    obtain ⟨u, hu⟩ := ht
    exact hu ▸ h.nonzero u
  let f : ℝ → ℝ := fun t => I.sign * (v (P t) / d).im
  have fa : 0 ≤ f a := (div_im_flip_le (hnv a haS) hdl _).mp haSign
  have fb : f b ≤ 0 := by
    rw [neg_div, Complex.neg_im, mul_neg, neg_nonpos] at hbSign
    have hf := (div_im_flip_le (hnv b hbS) hdl (-I.sign)).mp (by
      rw [neg_mul, neg_nonpos]; exact hbSign)
    simpa only [f, neg_mul, neg_nonneg] using hf
  have hOut (t : ℝ) (ht : t ∈ Icc a b) : P t ∉ G.inside := by
    rcases ht.1.eq_or_lt with he | hlt
    · exact he ▸ fun hm => connectedComponentIn_subset _ _ hm haS
    · rcases ht.2.eq_or_lt with he | hlt'
      · exact he.symm ▸ fun hm => connectedComponentIn_subset _ _ hm hbS
      · exact fun hm => gap t hlt hlt' (subset_closure hm)
  have df (t : ℝ) (ht : t ∈ Icc a b) : HasDerivAt f (I.sign * (vD (P t)).im) t := by
    have hp : HasDerivAt P d t := by
      simpa [P] using ((hasDerivAt_id t).ofReal_comp.mul_const d).const_add x
    have hv := (hD (P t) (hOut t ht)).complexToReal_fderiv.comp_hasDerivAt t hp
    have hv' : HasDerivAt (v ∘ P) (vD (P t) * d) t := by
      simpa only [smul_apply, one_apply_eq_self, smul_eq_mul] using hv
    have hh := (hv'.div_const d).congr_deriv (mul_div_cancel_right₀ _ hdl)
    exact (Complex.imCLM.hasFDerivAt.comp_hasDerivAt t hh).const_mul I.sign
  have hfmono : StrictMonoOn f (Icc a b) :=
    strictMonoOn_of_deriv_pos (convex_Icc _ _) (fun t ht => (df t ht).continuousAt.continuousWithinAt)
      fun t ht => by rw [(df t (interior_subset ht)).deriv]; exact hpos _ (hOut t (interior_subset ht))
  have hlt := hfmono ⟨le_rfl, hab.le⟩ ⟨hab.le, le_rfl⟩ hab
  linarith

theorem nested_regions {v : ℂ → ℂ} {γ η : ℝ → ℂ} (h : Regular v γ) (hη : Regular v η)
    (G : Regions (range γ)) (K : Regions (range η)) (hs : range η ⊆ G.inside) :
    closure K.inside ⊆ G.inside := by
  have hdis : closure G.outside ⊆ (range η)ᶜ := by
    rw [G.closure_outside h]
    rintro z (hz | hz) hηz
    · exact Set.disjoint_left.mp G.disjoint (hs hηz) hz
    · exact connectedComponentIn_subset _ _ (hs hηz) hz
  have hnot (z : ℂ) (hz : z ∈ closure G.outside) : z ∉ K.inside := by
    intro hzi
    have hwc : closure G.outside ⊆ connectedComponentIn (range η)ᶜ z :=
      isPreconnected_connectedComponentIn.closure.subset_connectedComponentIn hz hdis
    have hbc : Bornology.IsBounded (connectedComponentIn (range η)ᶜ z) :=
      connectedComponentIn_eq hzi ▸ K.bounded
    exact G.unbounded (hbc.subset (subset_closure.trans hwc))
  rw [K.closure_inside hη]
  intro z hz
  rcases hz with hz | hz
  · by_contra hn
    apply hnot z _ hz
    rw [G.closure_outside h]
    by_cases hS : z ∈ range γ
    · exact Or.inr hS
    · exact Or.inl ((G.cover hS).resolve_left hn)
  · exact hs hz


open OMA.S_mo_390620

theorem regularPoints_iff {k : ℕ} {c r : Fin k → ℝ} {z : ℂ} :
    z ∈ regularPoints c r ↔ ∀ u ∈ poleLocations c r, z ≠ (u : ℂ) := by
  constructor
  · intro h u hu he
    apply h
    exact ⟨u, hu, he.symm⟩
  · rintro h ⟨u, hu, he⟩
    exact h u hu he.symm

theorem isOpen_regularPoints {k : ℕ} (c r : Fin k → ℝ) : IsOpen (regularPoints c r) := by
  have heq : regularPoints c r = ⋂ u ∈ poleLocations c r, {z : ℂ | z ≠ (u : ℂ)} := by
    ext z
    simp [regularPoints_iff]
  rw [heq]
  exact isOpen_biInter_finset fun _ _ => isOpen_ne

theorem enclosing_regular {k : ℕ} {c r : Fin k → ℝ} {α : ℝ} {γ : ℝ → ℂ}
    (h : IsEnclosingOrbit α c r γ) :
    Regular (field (poleLocations c r) (totalResidue c r) α) γ := by
  let v := field (poleLocations c r) (totalResidue c r) α
  have hv : DifferentiableOn ℂ v (regularPoints c r) :=
    fun z hz => (field_deriv (regularPoints_iff.mp hz)).differentiableAt.differentiableWithinAt
  refine ⟨h.1, ?_, ?_, ?_⟩
  · intro t
    obtain ⟨_, hd⟩ := h.2.1 t
    exact hd
  · intro t ht
    obtain ⟨hz, _⟩ := h.2.1 t
    exact (h.2.2.2 ⟨γ t, hz⟩ ht).1 (mem_range_self t)
  · intro t
    obtain ⟨hz, _⟩ := h.2.1 t
    exact hv.analyticAt ((isOpen_regularPoints c r).mem_nhds hz)

theorem enclosing_nonempty {k : ℕ} {c r : Fin k → ℝ} {α : ℝ} {γ : ℝ → ℂ}
    (h : IsEnclosingOrbit α c r γ) : (interiorOf (range γ)).Nonempty := by
  by_cases hB : (poleLocations c r).Nonempty
  · obtain ⟨u, hu⟩ := hB
    exact ⟨(u : ℂ), h.2.2.1 _ (fun hp => regularPoints_iff.mp hp u hu rfl)⟩
  · have hempty := Finset.not_nonempty_iff_eq_empty.mp hB
    have h0 : (0 : ℂ) ∈ regularPoints c r := by simp [regularPoints_iff, hempty]
    have hz : vectorField α c r ⟨0, h0⟩ = 0 := by simp [vectorField, hempty]
    exact ⟨0, h.2.2.2 _ hz⟩

theorem convex_enclosing_outer {k : ℕ} {c r : Fin k → ℝ} {α : ℝ} {γ η : ℝ → ℂ}
    (hout : IsEnclosingOrbit α c r γ) (hin : IsEnclosingOrbit α c r η)
    (hnest : range η ⊆ enclosedRegion γ) (hconv : Convex ℝ (enclosedRegion η)) :
    Convex ℝ (enclosedRegion γ) := by
  let B := poleLocations c r
  let v := field B (totalResidue c r) α
  let vD := fieldD B (totalResidue c r) α
  have hg := enclosing_regular hout
  have hh := enclosing_regular hin
  obtain ⟨G⟩ := hg.exists_regions (enclosing_nonempty hout)
  obtain ⟨K⟩ := hh.exists_regions (enclosing_nonempty hin)
  obtain ⟨J⟩ := hg.exists_inward G
  obtain ⟨I⟩ := hh.exists_inward K
  have hGo : G.inside = enclosedRegion γ := G.inside_eq
  have hKi : K.inside = enclosedRegion η := K.inside_eq
  have hsub : closure K.inside ⊆ G.inside := nested_regions hg hh G K (hGo.symm ▸ hnest)
  have hD (z : ℂ) (hz : z ∈ regularPoints c r) : HasDerivAt v (vD z) z :=
    field_deriv (regularPoints_iff.mp hz)
  have hgD (t : ℝ) : HasDerivAt v (vD (γ t)) (γ t) := hD _ (hout.2.1 t).choose
  have hhD (t : ℝ) : HasDerivAt v (vD (η t)) (η t) := hD _ (hin.2.1 t).choose
  have hpoles (u : ℝ) (hu : u ∈ B) : (u : ℂ) ∈ K.inside :=
    hKi.symm ▸ hin.2.2.1 _ (fun hz => regularPoints_iff.mp hz u hu rfl)
  have hsign (z : ℂ) (hz : z ∈ frontier K.inside) : 0 ≤ I.sign * (vD z).im := by
    rw [K.frontier_inside hh] at hz
    obtain ⟨t, rfl⟩ := hz
    exact I.curvature_of_convex hh (hKi.symm ▸ hconv) vD hhD t
  have hKne : (frontier K.inside).Nonempty := by
    rw [K.frontier_inside hh]
    exact ⟨η 0, mem_range_self 0⟩
  have hstrict (z : ℂ) (hz : z ∉ closure K.inside) : 0 < I.sign * (vD z).im := by
    rcases fieldD_sign (mem_connectedComponentIn K.boundedOff) (K.isOpen_inside hh)
      K.bounded hKne I.sign_ne_zero hpoles hsign with hs | hzall
    · exact hs z hz
    · exact (hg.nonzero_deriv_somewhere vD hgD fun t => hzall _ fun ht =>
        connectedComponentIn_subset _ _ (hsub ht) (mem_range_self t)).elim
  have hJ : J.sign = I.sign :=
    J.sign_matches_curvature hg vD hgD I.sign_cases fun t =>
      hstrict _ fun ht => connectedComponentIn_subset _ _ (hsub ht) (mem_range_self t)
  rw [← hGo]
  apply J.convex_of_rays hg vD
  · intro z hz
    apply field_deriv
    intro u hu he
    exact hz (he.symm ▸ hsub (subset_closure (hpoles u hu)))
  · intro z hz
    rw [hJ]
    exact hstrict _ fun ht => hz (hsub ht)

end OMA.X_mo_390620

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_390620.main) := by
  rintro ⟨k, α, c, r, γ, hout, hnon, η, hin, hnest, hconv⟩
  exact hnon (OMA.X_mo_390620.convex_enclosing_outer hout hin hnest hconv)
