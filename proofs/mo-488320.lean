import OMAStatements.S_mo_488320

namespace OMA.S_mo_488320

open MeasureTheory Set Filter intervalIntegral
open scoped Topology NNReal

/-- Bounds the average deviation from a constant on each interval. For locally
integrable functions this is equivalent to centering at the interval average,
with a factor of at most two. -/
def oscBound (f : ℝ → ℝ) (M : ℝ) : Prop :=
  0 ≤ M ∧ ∀ a b : ℝ, a < b → ∃ c : ℝ, (∫ x in a..b, |f x-c|) ≤ M*(b-a)

/-- Ordinary BMO oscillation uses axis-parallel squares of every positive side
length. The independent local Lᵖ hypotheses ensure the indicated integrals
exist for the functions under consideration. -/
def squareBMO (F : ℝ → ℝ → ℝ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ a b l : ℝ, 0 < l → ∃ c : ℝ,
    (∫ x in a..a+l, ∫ y in b..b+l, |F x y - c|) ≤ C*l^2

/-- Uniform oscillation on all coordinate rectangles, with independent sides. -/
def rectangleBMO (F : ℝ → ℝ → ℝ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ a b s l : ℝ, 0 < s → 0 < l → ∃ c : ℝ,
    (∫ x in a..a+s, ∫ y in b..b+l, |F x y - c|) ≤ C*s*l

/-- The additional one-dimensional BMO and essential-supremum bounds suggested
in the question, together with preservation of local Lᵖ by the tensor extension. -/
def operatorBounds (T : (ℝ → ℝ) → ℝ → ℝ) : Prop :=
  (∀ p : ℝ, 1 ≤ p → LocalOperator p T ∧
    ∀ F, PlaneP p F → PlaneP p (tensor T F) ∧ ∀ a b c d : ℝ,
      eLpNorm (fun z : ℝ × ℝ => tensor T F z.1 z.2) (ENNReal.ofReal p)
        ((volume.restrict (Icc a b)).prod (volume.restrict (Icc c d))) ≤
        (volume (Icc c d)) ^ (1/p) * (4 *
          eLpNorm (fun z : ℝ × ℝ => F z.1 z.2) (ENNReal.ofReal p)
            ((volume.restrict (Icc a b)).prod (volume.restrict (Icc (0:ℝ) 2))))) ∧
  (∀ f M, LocalP 1 f → oscBound f M → oscBound (T f) (4*M)) ∧
  (∀ f M, (∀ᵐ x ∂volume, |f x| ≤ M) → ∀ y, |T f y| ≤ 4*M)

/- The truncated logarithm multiplied by a bounded Lipschitz profile has bounded square oscillation. -/
noncomputable def sing (x : ℝ) : ℝ := max 0 (-Real.log |x|)
def cut (y : ℝ) : ℝ := max 0 (1-|y|)

private theorem sing_single {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) :
    (∫ x in a..b, |Real.log x - Real.log b|) ≤ b-a := by
  have hsub : (∫ x in a..b, |Real.log x - Real.log b|) =
      ∫ x in a..b, Real.log b - Real.log x := by
    apply intervalIntegral.integral_congr_Ioo_of_le hab.le
    intro x hx
    dsimp only
    rw [abs_of_nonpos (sub_nonpos.mpr (Real.log_le_log (ha.trans_lt hx.1) hx.2.le))]
    ring
  rw [hsub, intervalIntegral.integral_sub intervalIntegrable_const intervalIntegrable_log',
    intervalIntegral.integral_const, integral_log, smul_eq_mul]
  by_cases h : a = 0
  · simp [h]
  have hlog := Real.log_le_log (lt_of_le_of_ne ha (Ne.symm h)) hab.le
  nlinarith [mul_nonneg ha (sub_nonneg.mpr hlog)]

private theorem sing_log_reflect (a b c : ℝ) :
    (∫ x in a..b, |Real.log x-c|) = ∫ x in -b..-a, |Real.log x-c| := by
  simpa only [Real.log_neg_eq_log] using intervalIntegral.integral_comp_neg
    (a := a) (b := b) (fun x : ℝ => |Real.log x-c|)

private theorem sing_log_osc (a l : ℝ) (hl : 0 < l) :
    ∃ c : ℝ, (∫ x in a..a+l, |Real.log x-c|) ≤ 2*l := by
  by_cases ha : 0 ≤ a
  · refine ⟨Real.log (a+l),?_⟩
    linarith [sing_single ha (show a < a+l by linarith)]
  by_cases hb : a+l ≤ 0
  · refine ⟨Real.log (-a),?_⟩
    rw [sing_log_reflect]
    linarith [sing_single (show 0 ≤ -(a+l) by linarith) (show -(a+l) < -a by linarith)]
  let c := Real.log l
  refine ⟨c,?_⟩
  have hi (u v : ℝ) : IntervalIntegrable (fun x => |Real.log x-c|) volume u v :=
    (intervalIntegrable_log'.sub intervalIntegrable_const).abs
  have hhalf : (∫ x in 0..l, |Real.log x-c|) ≤ l := by
    simpa [c] using sing_single (a := 0) (by norm_num) hl
  have htwo : (∫ x in -l..l, |Real.log x-c|) ≤ 2*l := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (hi (-l) 0) (hi 0 l),
      sing_log_reflect (-l) 0 c, neg_zero, neg_neg]
    linarith
  apply le_trans _ htwo
  exact intervalIntegral.integral_mono_interval (by linarith) (by linarith) (by linarith)
    (Eventually.of_forall fun _ => abs_nonneg _) (hi _ _)

private theorem sing_indicator :
    sing = (Ioc (-1 : ℝ) 1).indicator (fun x => -Real.log x) := by
  funext x
  by_cases h : x ∈ Ioc (-1 : ℝ) 1
  · rw [indicator_of_mem h, sing, Real.log_abs, max_eq_right]
    by_cases hx : x = 0
    · simp [hx]
    have habs : |x| ≤ 1 := abs_le.mpr ⟨h.1.le,h.2⟩
    have hp : 0 < |x| := abs_pos.mpr hx
    simpa [Real.log_abs] using (neg_nonneg.mpr (Real.log_nonpos hp.le habs))
  · rw [indicator_of_notMem h, sing, max_eq_left]
    apply neg_nonpos.mpr
    apply Real.log_nonneg
    by_contra! hlt
    have hx := abs_lt.mp hlt
    exact h ⟨hx.1,hx.2.le⟩

theorem sing_integrable : Integrable sing := by
  rw [sing_indicator, integrable_indicator_iff measurableSet_Ioc]
  exact (intervalIntegrable_log' (a := -1) (b := 1)).1.neg

theorem sing_mass : ∫ x : ℝ, sing x = 2 := by
  rw [sing_indicator, MeasureTheory.integral_indicator measurableSet_Ioc,
    ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1),
    intervalIntegral.integral_neg, integral_log]
  norm_num [Real.log_neg_eq_log]

private theorem nonexp_pos (u v : ℝ) : |max 0 u - max 0 v| ≤ |u-v| := by
  rw [max_comm 0 u,max_comm 0 v]
  exact abs_max_sub_max_le_abs u v 0

theorem sing_bmo {a l : ℝ} (hl : 0 < l) :
    ∃ e : ℝ, (∫ x in a..a+l, |sing x-e|) ≤ 2*l := by
  obtain ⟨c,hc⟩ := sing_log_osc a l hl
  refine ⟨max 0 (-c),le_trans ?_ hc⟩
  apply intervalIntegral.integral_mono (by linarith)
    ((sing_integrable.intervalIntegrable.sub intervalIntegrable_const).abs)
    ((intervalIntegrable_log'.sub intervalIntegrable_const).abs)
  intro x
  have h := nonexp_pos (-Real.log x) (-c)
  rw [show -Real.log x - -c = -(Real.log x-c) by ring, abs_neg] at h
  simpa only [sing,Real.log_abs] using h

theorem cut_continuous : Continuous cut := by unfold cut; fun_prop

private theorem cut_lip (b y : ℝ) : |cut y-cut b| ≤ |y-b| := by
  have h := nonexp_pos (1-|y|) (1-|b|)
  have he : (1-|y|)-(1-|b|) = |b|-|y| := by ring
  rw [he,abs_sub_comm |b| |y|] at h
  exact h.trans (abs_abs_sub_abs_le_abs_sub _ _)

theorem singular_lipschitz_bmo (k : ℝ → ℝ) (hk : Continuous k)
    {M L : ℝ} (hM : 0 ≤ M) (hL : 0 ≤ L) (hkM : ∀ y, |k y| ≤ M)
    (hkL : ∀ y b, |k y-k b| ≤ L*|y-b|) :
    squareBMO (fun x y => sing x * k y) := by
  refine ⟨2*L+2*M, by positivity, ?_⟩
  intro a b l hl
  obtain ⟨e,he⟩ := sing_bmo (a := a) hl
  refine ⟨e*k b,?_⟩
  have sl (x : ℝ) : 0 ≤ sing x := le_max_left _ _
  have bound (x : ℝ) : (∫ y in b..b+l, |sing x * k y-e*k b|) ≤
      l * (sing x*(L*l) + |sing x-e| * M) := by
    calc
      _ ≤ ∫ _ in b..b+l, sing x*(L*l)+|sing x-e| * M := by
        apply intervalIntegral.integral_mono_on (by linarith)
          (((continuous_const.mul hk).sub continuous_const).abs.intervalIntegrable _ _)
          intervalIntegrable_const
        intro y hy
        have hh : |k y-k b| ≤ L*l := (hkL y b).trans (mul_le_mul_of_nonneg_left
          (by rw [abs_of_nonneg (sub_nonneg.mpr hy.1)]; linarith [hy.2]) hL)
        change |sing x * k y-e*k b| ≤ _
        rw [show sing x*k y-e*k b = sing x*(k y-k b) + (sing x-e)*k b by ring]
        calc
          _ ≤ |sing x*(k y-k b)| + |(sing x-e)*k b| := abs_add_le _ _
          _ = sing x*|k y-k b| + |sing x-e| * |k b| := by simp [abs_mul,abs_of_nonneg (sl x)]
          _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left hh (sl x))
            (mul_le_mul_of_nonneg_left (hkM b) (abs_nonneg _))
      _ = _ := by rw [intervalIntegral.integral_const,smul_eq_mul]; ring
  have hi (u v : ℝ) : IntervalIntegrable (fun x => l * (sing x*(L*l)+|sing x-e| * M)) volume u v :=
    ((sing_integrable.intervalIntegrable.mul_const (L*l)).add
      (((sing_integrable.intervalIntegrable.sub intervalIntegrable_const).abs).mul_const M)).const_mul l
  have mle : (∫ x in a..a+l, sing x) ≤ 2 := by
    rw [intervalIntegral.integral_of_le (by linarith), ← sing_mass]
    exact setIntegral_le_integral sing_integrable (Eventually.of_forall sl)
  apply le_trans (b := ∫ x in a..a+l, l * (sing x*(L*l)+|sing x-e| * M))
  · rw [intervalIntegral.integral_of_le (by linarith),intervalIntegral.integral_of_le (by linarith)]
    apply integral_mono_of_nonneg _ (hi a (a+l)).1 (Eventually.of_forall bound)
    exact Eventually.of_forall fun x => intervalIntegral.integral_nonneg (by linarith) (fun _ _ => abs_nonneg _)
  · rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_add
      (sing_integrable.intervalIntegrable.mul_const (L*l))
      (((sing_integrable.intervalIntegrable.sub intervalIntegrable_const).abs).mul_const M),
      intervalIntegral.integral_mul_const, intervalIntegral.integral_mul_const]
    calc
      _ ≤ l*(2*(L*l)+(2*l)*M) := mul_le_mul_of_nonneg_left
        (add_le_add (mul_le_mul_of_nonneg_right mle (mul_nonneg hL hl.le))
          (mul_le_mul_of_nonneg_right he hM)) hl.le
      _ = _ := by ring

theorem singular_cut_bmo : squareBMO (fun x y => sing x * cut y) := by
  apply singular_lipschitz_bmo cut cut_continuous (M := 1) (L := 1) (by norm_num) (by norm_num)
  · intro b
    unfold cut
    rw [abs_of_nonneg (le_max_left _ _)]
    exact max_le (by norm_num) (by linarith [abs_nonneg b])
  · intro y b
    simpa using cut_lip b y

theorem sing_measurable : Measurable sing := by unfold sing; fun_prop

private theorem sing_rpow_le (p : ℝ) (hp : 0 < p) {x : ℝ} (hx : 0 < x) :
    sing x ^ p ≤ (2*p)^p * x ^ (-(1/2 : ℝ)) := by
  let a := -1/(2*p)
  have hf : 2*p * a = -1 := by dsimp [a]; field_simp
  have he : a * p = -(1/2 : ℝ) := by dsimp [a]; field_simp
  have hlog := Real.log_le_self (Real.rpow_nonneg hx.le a)
  rw [Real.log_rpow hx] at hlog
  have harg : sing x ≤ (2*p) * x^a := by
    unfold sing
    rw [abs_of_pos hx]
    apply max_le (by positivity)
    calc
      -Real.log x = 2*p*(a*Real.log x) := by rw [← mul_assoc,hf]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hlog (by positivity)
  calc
    _ ≤ ((2*p)*x^a)^p := Real.rpow_le_rpow (le_max_left _ _) harg hp.le
    _ = _ := by rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hx.le, he]

theorem sing_memLp_Icc (p a b : ℝ) (hp : 0 < p) :
    MemLp sing (ENNReal.ofReal p) (volume.restrict (Icc a b)) := by
  have hint (u v : ℝ) : IntervalIntegrable (fun x : ℝ => sing x ^ p) volume u v := by
    apply intervalIntegrable_of_even (fun x => by simp [sing])
    intro t ht
    apply (intervalIntegrable_iff_integrableOn_Ioc_of_le ht.le).2
    have hbound := ((intervalIntegrable_rpow' (a := 0) (b := t)
      (by norm_num : (-1 : ℝ) < -(1/2 : ℝ))).1.const_mul ((2*p)^p))
    apply hbound.mono' (sing_measurable.pow_const p).aestronglyMeasurable
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    have hpos : 0 ≤ sing x ^ p := Real.rpow_nonneg (le_max_left _ _) _
    rw [Real.norm_eq_abs, abs_of_nonneg hpos]
    exact sing_rpow_le p hp hx.1
  apply (integrable_norm_rpow_iff sing_measurable.aestronglyMeasurable
    (by simpa using hp) (by simp)).1
  rw [ENNReal.toReal_ofReal hp.le]
  have hcc : IntegrableOn (fun x : ℝ => sing x^p) (Icc a b) :=
    (integrableOn_Icc_iff_integrableOn_Ioc).2 (hint a b).1
  simpa only [IntegrableOn, Real.norm_eq_abs, show ∀ x : ℝ, |sing x| = sing x from fun x => abs_of_nonneg (le_max_left _ _)] using hcc

/- A rank-one operator obtained by subtracting two adjacent unit averages. -/
noncomputable def cancelOp (g f : ℝ → ℝ) (y : ℝ) : ℝ :=
  2 * ((∫ x in (0:ℝ)..1, f x) - (∫ x in (1:ℝ)..2, f x)) * g y

theorem cancelOp_continuous {g : ℝ → ℝ} (hg : Continuous g) (f : ℝ → ℝ) :
    Continuous (cancelOp g f) := continuous_const.mul hg

theorem cancelOp_compact {g : ℝ → ℝ} (hg : HasCompactSupport g) (f : ℝ → ℝ) :
    HasCompactSupport (cancelOp g f) :=
  HasCompactSupport.mul_left (f := fun _ => _) hg

theorem cancelOp_vanishes {g : ℝ → ℝ} (hg : HasCompactSupport g) (f : ℝ → ℝ) :
    Tendsto (cancelOp g f) (cocompact ℝ) (nhds 0) := by
  have h := cancelOp_compact hg f
  rw [hasCompactSupport_iff_eventuallyEq, Filter.coclosedCompact_eq_cocompact] at h
  exact tendsto_const_nhds.congr' h.symm

private theorem cancel_prob_unit (a b : ℝ) (hab : b-a=1) :
    IsProbabilityMeasure (volume.restrict (Icc a b)) := ⟨by simp [Real.volume_Icc, hab]⟩

private theorem cancel_unit_integrable {a b p : ℝ} {f : ℝ → ℝ} (hab : b-a=1)
    (hp : 1 ≤ p) (hf : LocalP p f) : IntervalIntegrable f volume a b := by
  have : IsProbabilityMeasure (volume.restrict (Icc a b)) := cancel_prob_unit a b hab
  exact (intervalIntegrable_iff_integrableOn_Icc_of_le (by linarith)).2
    ((hf a b).integrable (ENNReal.one_le_ofReal.mpr hp))

private theorem cancel_unit_bound {a b p : ℝ} {f : ℝ → ℝ} (hab : b-a=1)
    (hp : 1 ≤ p) (hf : LocalP p f) :
    |∫ x in a..b, f x| ≤ (eLpNorm f (ENNReal.ofReal p) (volume.restrict (Icc a b))).toReal := by
  let μ := volume.restrict (Icc a b)
  have : IsProbabilityMeasure μ := cancel_prob_unit a b hab
  have hF : MemLp f (ENNReal.ofReal p) μ := hf a b
  have hmono := eLpNorm_le_eLpNorm_of_exponent_le (ENNReal.one_le_ofReal.mpr hp) hF.aestronglyMeasurable
  have hb : ‖∫ x, f x ∂μ‖ₑ ≤ eLpNorm f (ENNReal.ofReal p) μ := by
    rw [eLpNorm_one_eq_lintegral_enorm] at hmono
    exact (enorm_integral_le_lintegral_enorm f).trans hmono
  rw [intervalIntegral.integral_of_le (by linarith : a ≤ b), ← integral_Icc_eq_integral_Ioc]
  simpa [μ, Real.norm_eq_abs] using ENNReal.toReal_mono hF.eLpNorm_lt_top.ne hb

private theorem cancel_abs_le (a b w : ℝ) (hw : |w| ≤ 1) :
    |2 * (a-b) * w| ≤ 2 * (|a|+|b|) := by
  rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
  calc
    _ ≤ (2 * |a-b|) * 1 := by gcongr
    _ ≤ _ := by rw [mul_one]; gcongr; exact abs_sub a b

theorem cancelOp_bound {g f : ℝ → ℝ} {p : ℝ} (hp : 1 ≤ p) (hf : LocalP p f)
    (hg : ∀ y, |g y| ≤ 1) (y : ℝ) :
    |cancelOp g f y| ≤ 2 * ((eLpNorm f (ENNReal.ofReal p) (volume.restrict (Icc (0:ℝ) 1))).toReal
      + (eLpNorm f (ENNReal.ofReal p) (volume.restrict (Icc (1:ℝ) 2))).toReal) := by
  apply (cancel_abs_le _ _ _ (hg y)).trans
  gcongr <;> exact cancel_unit_bound (by norm_num) hp hf

theorem cancelOp_add {g f h : ℝ → ℝ} {p : ℝ} (hp : 1 ≤ p) (hf : LocalP p f)
    (hh : LocalP p h) : cancelOp g (f+h) = cancelOp g f + cancelOp g h := by
  funext y
  simp only [cancelOp, Pi.add_apply, intervalIntegral.integral_add
    (cancel_unit_integrable (a := 0) (b := 1) (by norm_num) hp hf)
    (cancel_unit_integrable (by norm_num) hp hh), intervalIntegral.integral_add
    (cancel_unit_integrable (a := 1) (b := 2) (by norm_num) hp hf)
    (cancel_unit_integrable (by norm_num) hp hh)]
  ring

theorem cancelOp_smul (g : ℝ → ℝ) (c : ℝ) (f : ℝ → ℝ) :
    cancelOp g (c • f) = c • cancelOp g f := by
  funext y
  simp only [cancelOp, Pi.smul_apply, smul_eq_mul, intervalIntegral.integral_const_mul]
  ring

theorem cancelOp_ae (g : ℝ → ℝ) {f h : ℝ → ℝ} (hfh : f =ᵐ[volume] h) :
    cancelOp g f = cancelOp g h := by
  have he (a b : ℝ) (hab : a ≤ b) : (∫ x in a..b, f x) = (∫ x in a..b, h x) := by
    rw [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hab]
    exact integral_congr_ae (ae_restrict_of_ae hfh)
  funext y
  rw [cancelOp, cancelOp, he 0 1 (by norm_num), he 1 2 (by norm_num)]

theorem cancelOp_Linfty {g f : ℝ → ℝ} {M : ℝ} (hg : ∀ y, |g y| ≤ 1)
    (hf : ∀ᵐ x, |f x| ≤ M) (y : ℝ) : |cancelOp g f y| ≤ 4 * M := by
  have unit (a b : ℝ) (hab : b-a=1) : |∫ x in a..b, f x| ≤ M := by
    have h := intervalIntegral.norm_integral_le_of_norm_le_const_ae (a := a) (b := b)
      (f := f) (C := M) (hf.mono fun x hx _ => by simpa [Real.norm_eq_abs] using hx)
    simpa [Real.norm_eq_abs, hab] using h
  exact (cancel_abs_le _ _ _ (hg y)).trans (by linarith [unit 0 1 (by norm_num), unit 1 2 (by norm_num)])

theorem cancelOp_BMO {g f : ℝ → ℝ} {C : ℝ}
    (hg : ∀ y, |g y| ≤ 1) (hf : ∀ a b, IntervalIntegrable f volume a b)
    (hC : ∀ a l : ℝ, 0 < l → ∃ c : ℝ, (∫ x in a..a+l, |f x-c|) ≤ C*l)
    (y : ℝ) : |cancelOp g f y| ≤ 4 * C := by
  obtain ⟨c, hc⟩ := hC 0 2 (by norm_num)
  rw [zero_add] at hc
  let F := fun x => f x-c
  have hF (a b : ℝ) : IntervalIntegrable F volume a b :=
    (hf a b).sub intervalIntegrable_const
  have hsub (a b : ℝ) (hab : b-a=1) :
      (∫ x in a..b, F x) = (∫ x in a..b, f x) - c := by
    simp [F, intervalIntegral.integral_sub (hf a b) intervalIntegrable_const,
      intervalIntegral.integral_const, hab]
  have he : cancelOp g f y = cancelOp g F y := by
    unfold cancelOp
    rw [hsub 0 1 (by norm_num), hsub 1 2 (by norm_num)]
    ring
  have hj : (∫ x in (0:ℝ)..1, |F x|) + (∫ x in (1:ℝ)..2, |F x|) = ∫ x in (0:ℝ)..2, |F x| :=
    intervalIntegral.integral_add_adjacent_intervals (hF 0 1).abs (hF 1 2).abs
  have h01 := intervalIntegral.abs_integral_le_integral_abs (μ := volume) (f := F) (by norm_num : (0:ℝ) ≤ 1)
  have h12 := intervalIntegral.abs_integral_le_integral_abs (μ := volume) (f := F) (by norm_num : (1:ℝ) ≤ 2)
  rw [he]
  apply (cancel_abs_le _ _ _ (hg y)).trans
  change (∫ x in (0:ℝ)..2, |F x|) ≤ C * 2 at hc
  linarith

theorem cancelOp_tensor (g h : ℝ → ℝ) (x y : ℝ) :
    cancelOp g (fun z => h x * cut z) y = h x * g y := by
  have cut01 : (∫ t in (0:ℝ)..1, cut t) = 1 / 2 := by
    calc
      _ = ∫ t in (0:ℝ)..1, 1-t := by
        apply intervalIntegral.integral_congr
        intro t ht
        rw [uIcc_of_le (by norm_num)] at ht
        simp [cut, abs_of_nonneg ht.1, max_eq_right (sub_nonneg.mpr ht.2)]
      _ = _ := by
        have hi : IntervalIntegrable (fun t : ℝ => t) volume 0 1 := continuous_id.intervalIntegrable 0 1
        have hone : IntervalIntegrable (fun _ : ℝ => (1:ℝ)) volume 0 1 := intervalIntegrable_const
        rw [intervalIntegral.integral_sub hone hi, intervalIntegral.integral_const, integral_id]
        norm_num
  have cut12 : (∫ t in (1:ℝ)..2, cut t) = 0 := by
    calc
      _ = ∫ _ in (1:ℝ)..2, (0:ℝ) := by
        apply intervalIntegral.integral_congr
        intro t ht
        rw [uIcc_of_le (by norm_num)] at ht
        simp [cut, abs_of_nonneg (by linarith [ht.1] : 0 ≤ t), max_eq_left (sub_nonpos.mpr ht.1)]
      _ = 0 := by simp
  rw [cancelOp, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, cut01, cut12]
  ring

theorem planeP_tensor_bounded {p M : ℝ} {h k : ℝ → ℝ} (hh : LocalP p h)
    (hk : Continuous k) (hM : ∀ y, |k y| ≤ M) : PlaneP p (fun x y => h x * k y) := by
  intro a b c d
  have hfst := (hh a b).comp_fst (volume.restrict (Icc c d))
  apply hfst.of_le_mul (c := M)
  · exact hfst.aestronglyMeasurable.mul (hk.comp continuous_snd).aestronglyMeasurable
  · filter_upwards with z
    simp only [Real.norm_eq_abs, abs_mul]
    calc |h z.1| * |k z.2| ≤ |h z.1| * M := mul_le_mul_of_nonneg_left (hM _) (abs_nonneg _)
         _ = _ := mul_comm _ _

theorem planeP_tensor_cut {p : ℝ} {h : ℝ → ℝ} (hh : LocalP p h) :
    PlaneP p (fun x y => h x * cut y) := by
  apply planeP_tensor_bounded (M := 1) hh (by unfold cut; fun_prop)
  intro y
  rw [cut, abs_of_nonneg (le_max_left _ _)]
  exact max_le (by norm_num) (by linarith [abs_nonneg y])

theorem cancelOp_bound_single {g f : ℝ → ℝ} {p : ℝ} (hp : 1 ≤ p) (hf : LocalP p f)
    (hg : ∀ y, |g y| ≤ 1) (y : ℝ) :
    |cancelOp g f y| ≤ 4 * (eLpNorm f (ENNReal.ofReal p) (volume.restrict (Icc (-2:ℝ) 2))).toReal := by
  have hh (a b : ℝ) (h₁ : -2 ≤ a) (h₂ : b ≤ 2) :
      (eLpNorm f (ENNReal.ofReal p) (volume.restrict (Icc a b))).toReal ≤
      (eLpNorm f (ENNReal.ofReal p) (volume.restrict (Icc (-2:ℝ) 2))).toReal := by
    apply ENNReal.toReal_mono (hf (-2) 2).eLpNorm_lt_top.ne
    exact eLpNorm_mono_measure _ (Measure.restrict_mono (Icc_subset_Icc h₁ h₂) le_rfl)
  linarith [cancelOp_bound hp hf hg y, hh 0 1 (by norm_num) (by norm_num),
    hh 1 2 (by norm_num) (by norm_num)]

theorem localP_intervalIntegrable {p : ℝ} {f : ℝ → ℝ} (hp : 1 ≤ p) (hf : LocalP p f) (a b : ℝ) :
    IntervalIntegrable f volume a b := by
  rw [intervalIntegrable_iff', ← Icc_min_max]
  exact (hf (min a b) (max a b)).integrable (ENNReal.one_le_ofReal.mpr hp)

theorem cancelOp_oscBound {g f : ℝ → ℝ} {p C : ℝ} (hp : 1 ≤ p) (hf : LocalP p f)
    (hgc : Continuous g) (hg : ∀ y, |g y| ≤ 1) (hC : oscBound f C) :
    oscBound (cancelOp g f) (4*C) := by
  have hb (y : ℝ) : |cancelOp g f y| ≤ 4*C := by
    apply cancelOp_BMO hg (localP_intervalIntegrable hp hf)
    intro a l hl
    simpa using hC.2 a (a+l) (by linarith)
  refine ⟨mul_nonneg (by norm_num) hC.1, ?_⟩
  intro a b hab
  refine ⟨0, ?_⟩
  simp only [sub_zero]
  calc
    _ ≤ ∫ _ in a..b, (4*C) := by
      apply intervalIntegral.integral_mono_on hab.le
        ((cancelOp_continuous hgc f).abs.intervalIntegrable _ _) intervalIntegrable_const
      exact fun y _ => hb y
    _ = _ := by rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm]

theorem odd_interval_lower (g : ℝ → ℝ) (hg : Continuous g)
    (ho : ∀ y, g (-y) = -g y) {r : ℝ} (hr : 0 ≤ r) (u c : ℝ) :
    2 * (∫ y in (0:ℝ)..r, |u * g y|) ≤ ∫ y in (-r)..r, |u * g y - c| := by
  have hc : Continuous (fun y => |u*g y-c|) := ((continuous_const.mul hg).sub continuous_const).abs
  have hm : Continuous (fun y => |u*g (-y)-c|) := hc.comp continuous_neg
  have hp : Continuous (fun y => |u*g y|) := (continuous_const.mul hg).abs
  have sub : (∫ y in (0:ℝ)..r, |u*g (-y)-c|) = ∫ y in (-r)..0, |u*g y-c| := by
    simpa using intervalIntegral.integral_comp_neg (fun y => |u*g y-c|) (a := 0) (b := r)
  rw [← intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable (-r) 0)
      (hc.intervalIntegrable 0 r), ← sub,
      ← intervalIntegral.integral_add (hm.intervalIntegrable 0 r) (hc.intervalIntegrable 0 r),
      ← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_mono_on hr ((continuous_const.mul hp).intervalIntegrable 0 r)
    ((hm.add hc).intervalIntegrable 0 r)
  intro y _
  change 2*|u*g y| ≤ |u*g (-y)-c| + |u*g y-c|
  rw [ho]
  have h := abs_sub (u*g y-c) (u * -g y-c)
  have he : (u*g y-c) - (u * -g y-c) = 2*(u*g y) := by ring
  rw [he, abs_mul, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)] at h
  linarith

/- An odd, compactly supported profile with a logarithmic modulus of continuity. -/
noncomputable def badProfileMag (y : ℝ) : ℝ :=
  max 0 (1-|y|) / Real.sqrt (1+|Real.log y|)

noncomputable def badProfile (y : ℝ) : ℝ :=
  if 0 < y then badProfileMag y else if y < 0 then -badProfileMag y else 0

theorem badProfile_odd (y : ℝ) : badProfile (-y) = -badProfile y := by
  have hh : badProfileMag (-y) = badProfileMag y := by simp [badProfileMag, Real.log_neg_eq_log]
  rcases lt_trichotomy y 0 with h|h|h
  · simp [badProfile, h, h.not_gt, hh]
  · simp [h, badProfile]
  · simp [badProfile, h, h.not_gt, hh]

theorem badProfile_abs_le (y : ℝ) : |badProfile y| ≤ 1 := by
  have hN : max 0 (1-|y|) ≤ 1 := by exact max_le (by norm_num) (by linarith [abs_nonneg y])
  have hD : 1 ≤ Real.sqrt (1+|Real.log y|) := by
    exact Real.one_le_sqrt.mpr (by linarith [abs_nonneg (Real.log y)])
  have hM : 0 ≤ badProfileMag y := by unfold badProfileMag; positivity
  have hm : badProfileMag y ≤ 1 := by
    apply (div_le_iff₀ (by linarith : 0 < Real.sqrt (1+|Real.log y|))).mpr
    simpa using hN.trans hD
  unfold badProfile
  split <;> (first | simp only [abs_of_nonneg hM]; exact hm | split <;> simp [abs_of_nonneg hM, hm])

theorem badProfile_zero {y : ℝ} (hy : 1 ≤ |y|) : badProfile y = 0 := by
  simp [badProfile, badProfileMag, max_eq_left (sub_nonpos.mpr hy)]

theorem badProfile_continuous : Continuous badProfile := by
  rw [continuous_iff_continuousAt]
  intro y
  by_cases hy : y = 0
  · subst y
    rw [continuousAt_iff_punctured_nhds]
    have hzero : badProfile 0 = 0 := by simp [badProfile]
    rw [hzero, tendsto_zero_iff_abs_tendsto_zero]
    have hlog : Tendsto (fun y : ℝ => |Real.log y|) (𝓝[≠] 0) atTop :=
      tendsto_abs_atBot_atTop.comp Real.tendsto_log_nhdsNE_zero
    have hD : Tendsto (fun y : ℝ => Real.sqrt (1+|Real.log y|)) (𝓝[≠] 0) atTop :=
      Real.tendsto_sqrt_atTop.comp (tendsto_atTop_add_const_left _ _ hlog)
    refine squeeze_zero (fun _ => abs_nonneg _) (fun y => ?_) hD.inv_tendsto_atTop
    have hpos : 0 < Real.sqrt (1+|Real.log y|) := Real.sqrt_pos.2 (by linarith [abs_nonneg (Real.log y)])
    have hn : max 0 (1-|y|) ≤ 1 := by exact max_le (by norm_num) (by linarith [abs_nonneg y])
    have hM : 0 ≤ badProfileMag y := by unfold badProfileMag; positivity
    have hu : badProfileMag y ≤ (Real.sqrt (1+|Real.log y|))⁻¹ := by
      simpa [badProfileMag, one_div] using div_le_div_of_nonneg_right hn hpos.le
    change |badProfile y| ≤ (Real.sqrt (1+|Real.log y|))⁻¹
    unfold badProfile
    split <;> (first | simp only [abs_of_nonneg hM]; exact hu | split <;> simp [abs_of_nonneg hM, hu, hpos.le])
  have hM : ContinuousAt badProfileMag y := by
    apply ContinuousAt.div
    · fun_prop
    · exact (continuousAt_const.add ((Real.continuousAt_log hy).abs)).sqrt
    · exact (Real.sqrt_pos.2 (by linarith [abs_nonneg (Real.log y)])).ne'
  rcases lt_or_gt_of_ne hy with hn|hp
  · apply hM.neg.congr_of_eventuallyEq
    filter_upwards [gt_mem_nhds hn] with z hz
    simp [badProfile, hz, hz.not_gt]
  · apply hM.congr_of_eventuallyEq
    filter_upwards [lt_mem_nhds hp] with z hz
    simp [badProfile, hz]

theorem badProfile_compact : HasCompactSupport badProfile := by
  rw [hasCompactSupport_iff_eventuallyEq, Filter.coclosedCompact_eq_cocompact]
  filter_upwards [(isCompact_Icc (a := (-1:ℝ)) (b := 1)).compl_mem_cocompact] with x hx
  apply badProfile_zero
  by_contra! h
  exact hx ⟨(abs_lt.mp h).1.le, (abs_lt.mp h).2.le⟩

private theorem badProfile_inner {k r y : ℝ} (hk : 3 ≤ k) (hr : r = Real.exp (-(k^2)) / 4)
    (hy : y ∈ Icc (r/2) r) : 1 / (4*k) ≤ badProfile y := by
  have hk0 : 0 < k := by linarith
  have hr0 : 0 < r := by rw [hr]; positivity
  have hy0 : 0 < y := by linarith [hy.1]
  have hre : r ≤ 1/4 := by
    rw [hr]
    have h : Real.exp (-(k^2)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg k])
    linarith
  have hy1 : y ≤ 1 := by linarith [hy.2]
  have hl8 : Real.log (8:ℝ) ≤ 7 := by
    linarith [Real.log_le_sub_one_of_pos (show 0 < (8:ℝ) by norm_num)]
  have hlow := Real.log_le_log (by positivity : 0 < Real.exp (-(k^2))/8)
    (show Real.exp (-(k^2))/8 ≤ y by rw [hr] at hy; linarith [hy.1])
  rw [Real.log_div (Real.exp_pos _).ne' (by norm_num), Real.log_exp] at hlow
  have hD : Real.sqrt (1+|Real.log y|) ≤ 2*k := by
    rw [Real.sqrt_le_iff, abs_of_nonpos (Real.log_nonpos hy0.le hy1)]
    constructor
    · linarith
    · nlinarith [sq_nonneg (k-3)]
  have dpos : 0 < Real.sqrt (1+|Real.log y|) := Real.sqrt_pos.2 (by linarith [abs_nonneg (Real.log y)])
  rw [badProfile, if_pos hy0, badProfileMag, abs_of_pos hy0, max_eq_right (by linarith : 0 ≤ 1-y)]
  apply (div_le_div_iff₀ (by positivity) dpos).mpr
  nlinarith [mul_nonneg (show 0 ≤ 1/2-y by linarith [hy.2]) hk0.le]

theorem bad_output_not_bmo
    (odd_lower : ∀ (g : ℝ → ℝ), Continuous g → (∀ y, g (-y) = -g y) →
      ∀ {r : ℝ}, 0 ≤ r → ∀ u c : ℝ,
      2 * (∫ y in (0:ℝ)..r, |u * g y|) ≤ ∫ y in (-r)..r, |u * g y - c|) :
    ¬ squareBMO (fun x y => sing x * badProfile y) := by
  rintro ⟨C,hC,hB⟩
  let k := 32*(C+1)
  have hk : 3 ≤ k := by dsimp [k]; linarith
  have hk0 : 0 < k := by linarith
  let r := Real.exp (-(k^2))/4
  have hr : 0 < r := by dsimp [r]; positivity
  obtain ⟨c,hc⟩ := hB r (-r) (2*r) (by positivity)
  dsimp only at hc
  rw [show r+2*r=3*r by ring, show -r+2*r=r by ring] at hc
  have point (x : ℝ) (hx : x ∈ Icc r (3*r)) :
      r * k / 4 ≤ ∫ y in -r..r, |sing x * badProfile y-c| := by
    have hx0 : 0 < x := hr.trans_le hx.1
    have hlog := Real.log_le_log hx0 (show x ≤ Real.exp (-(k^2)) by
      have h : 3*r ≤ Real.exp (-(k^2)) := by dsimp [r]; linarith [Real.exp_pos (-(k^2))]
      exact hx.2.trans h)
    rw [Real.log_exp] at hlog
    have hs : k^2 ≤ sing x := by
      rw [sing,abs_of_pos hx0]
      exact le_trans (by linarith) (le_max_right _ _)
    have hf : Continuous (fun y => |sing x * badProfile y|) :=
      (continuous_const.mul badProfile_continuous).abs
    have hsmall : (r-r/2)*(k/4) ≤ ∫ y in r/2..r, |sing x * badProfile y| := by
      have h := intervalIntegral.integral_mono_on (μ := volume) (f := fun _ : ℝ => k/4)
        (a := r/2) (b := r) (by linarith) intervalIntegrable_const (hf.intervalIntegrable _ _) (fun y hy => ?_)
      · simpa only [intervalIntegral.integral_const, smul_eq_mul] using h
      · have hp := badProfile_inner hk (r := r) rfl hy
        have hb := mul_le_mul hs hp (by positivity : 0 ≤ 1/(4*k)) (le_max_left 0 _)
        refine (le_abs_self _).trans' (hb.trans' ?_)
        field_simp
        nlinarith [sq_nonneg k]
    have hsub := intervalIntegral.integral_mono_interval (μ := volume) (f := fun y => |sing x * badProfile y|)
      (show 0 ≤ r/2 by positivity) (show r/2 ≤ r by linarith) (le_refl r)
      (Eventually.of_forall fun _ => abs_nonneg _) (hf.intervalIntegrable 0 r)
    have hsym := odd_lower badProfile badProfile_continuous badProfile_odd hr.le (sing x) c
    linarith
  have hparam : Continuous (fun u : ℝ => ∫ y in -r..r, |u*badProfile y-c|) := by
    apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    exact ((continuous_fst.mul (badProfile_continuous.comp continuous_snd)).sub continuous_const).abs
  have hsg : ContinuousOn sing (Icc r (3*r)) := by
    unfold sing
    apply ContinuousOn.sup continuousOn_const
    apply ContinuousOn.neg
    apply continuous_abs.continuousOn.log
    intro x hx
    exact abs_ne_zero.mpr (hr.trans_le hx.1).ne'
  have hi := intervalIntegral.integral_mono_on (μ := volume) (f := fun _ : ℝ => r*k/4)
    (a := r) (b := 3*r) (show r ≤ 3*r by linarith) intervalIntegrable_const
    ((hparam.comp_continuousOn hsg).intervalIntegrable_of_Icc (by linarith)) point
  simp only [intervalIntegral.integral_const, smul_eq_mul] at hi
  have hf : (3*r-r) * (r*k/4) ≤ C*(2*r)^2 := hi.trans hc
  have hf' : (r^2)*(k/2) ≤ (r^2)*(4*C) := by nlinarith only [hf]
  have hbad := (mul_le_mul_iff_right₀ (sq_pos_of_pos hr)).mp hf'
  dsimp [k] at hbad
  linarith

/- Fubini estimates for the tensor extension on local Lebesgue spaces. -/
private theorem slice_integrable {F : ℝ → ℝ → ℝ} (hF : PlaneP 1 F) (a b c d : ℝ) :
    Integrable (fun z : ℝ × ℝ => F z.1 z.2)
      ((volume.restrict (Icc a b)).prod (volume.restrict (Icc c d))) :=
  (hF a b c d).integrable (by norm_num)

theorem slice_interval_int {F : ℝ → ℝ → ℝ} (hF : PlaneP 1 F) {a b c d : ℝ}
    (hab : a ≤ b) (hcd : c ≤ d) : IntervalIntegrable (fun x => ∫ y in c..d, F x y) volume a b := by
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le hab]
  simp_rw [intervalIntegral.integral_of_le hcd, ← integral_Icc_eq_integral_Ioc]
  exact (slice_integrable hF a b c d).integral_prod_left

theorem slice_interval_ae {F : ℝ → ℝ → ℝ} (hF : PlaneP 1 F) {a b c d : ℝ}
    (_hab : a ≤ b) (hcd : c ≤ d) :
    ∀ᵐ x ∂volume.restrict (Ioc a b), IntervalIntegrable (F x) volume c d := by
  have h := (slice_integrable hF a b c d).prod_right_ae
  filter_upwards [ae_mono (Measure.restrict_mono Ioc_subset_Icc_self le_rfl) h] with x hx
  exact (intervalIntegrable_iff_integrableOn_Icc_of_le hcd).2 hx

theorem slice_abs_sub_planeP {F : ℝ → ℝ → ℝ} (hF : PlaneP 1 F) (m : ℝ) :
    PlaneP 1 (fun x y => |F x y-m|) := by
  intro a b c d
  simpa only [Real.norm_eq_abs, Pi.sub_apply] using ((hF a b c d).sub (memLp_const m)).norm

theorem slice_integral_prod {F : ℝ → ℝ → ℝ} (hF : PlaneP 1 F) {a b c d : ℝ}
    (hab : a ≤ b) (hcd : c ≤ d) :
    (∫ x in a..b, ∫ y in c..d, F x y) =
      ∫ z : ℝ × ℝ, F z.1 z.2 ∂((volume.restrict (Icc a b)).prod (volume.restrict (Icc c d))) := by
  simp_rw [intervalIntegral.integral_of_le hcd, intervalIntegral.integral_of_le hab,
    ← integral_Icc_eq_integral_Ioc]
  exact integral_integral (slice_integrable hF a b c d)

theorem slice_coeff_int {F : ℝ → ℝ → ℝ} (hF : PlaneP 1 F) {a b : ℝ} (hab : a ≤ b) :
    IntervalIntegrable (fun x => 2*((∫ y in (0:ℝ)..1, F x y)-(∫ y in (1:ℝ)..2, F x y))) volume a b :=
  ((slice_interval_int hF hab (by norm_num : (0:ℝ) ≤ 1)).sub
    (slice_interval_int hF hab (by norm_num : (1:ℝ) ≤ 2))).const_mul 2

theorem slice_unit_localP {p c d : ℝ} {F : ℝ → ℝ → ℝ} (hp : 1 ≤ p)
    (hF : PlaneP p F) (hcd : d-c=1) : LocalP p (fun x => ∫ y in c..d, F x y) := by
  intro a b
  let μ := volume.restrict (Icc a b)
  let ν := volume.restrict (Icc c d)
  have : IsProbabilityMeasure ν := ⟨by simp [ν, Real.volume_Icc, hcd]⟩
  have H : MemLp (fun z : ℝ × ℝ => F z.1 z.2) (ENNReal.ofReal p) (μ.prod ν) := hF a b c d
  simp_rw [intervalIntegral.integral_of_le (by linarith : c ≤ d), ← integral_Icc_eq_integral_Ioc]
  change MemLp (fun x => ∫ y, F x y ∂ν) (ENNReal.ofReal p) μ
  refine ⟨H.1.integral_prod_right', ?_⟩
  have hp' : 0 < p := by linarith
  have hp0 := ENNReal.ofReal_ne_zero_iff.mpr hp'
  have htop := (eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top hp0 ENNReal.ofReal_ne_top).1 H.2
  rw [eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top hp0 ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal hp'.le]
  rw [ENNReal.toReal_ofReal hp'.le, lintegral_prod _ (H.1.enorm.pow_const _)] at htop
  apply lt_of_le_of_lt (lintegral_mono_ae ?_) htop
  filter_upwards [H.1.prodMk_left] with x hx
  have hmono := eLpNorm_le_eLpNorm_of_exponent_le (ENNReal.one_le_ofReal.mpr hp) hx
  rw [eLpNorm_one_eq_lintegral_enorm, eLpNorm_eq_lintegral_rpow_enorm_toReal hp0 ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal hp'.le, one_div] at hmono
  have hpow := ENNReal.rpow_le_rpow ((enorm_integral_le_lintegral_enorm (F x)).trans hmono) hp'.le
  simpa [ENNReal.rpow_inv_rpow hp'.ne'] using hpow

theorem slice_coeff_localP {p : ℝ} {F : ℝ → ℝ → ℝ} (hp : 1 ≤ p) (hF : PlaneP p F) :
    LocalP p (fun x => 2*((∫ y in (0:ℝ)..1, F x y)-(∫ y in (1:ℝ)..2, F x y))) := by
  intro a b
  exact (((slice_unit_localP hp hF (by norm_num : (1:ℝ)-0=1)) a b).sub
    ((slice_unit_localP hp hF (by norm_num : (2:ℝ)-1=1)) a b)).const_mul 2

theorem planeP_cancelOp {p M : ℝ} {F : ℝ → ℝ → ℝ} {g : ℝ → ℝ} (hp : 1 ≤ p)
    (hF : PlaneP p F) (hg : Continuous g) (hM : ∀ y, |g y| ≤ M) :
    PlaneP p (tensor (cancelOp g) F) :=
  planeP_tensor_bounded (slice_coeff_localP hp hF) hg hM

/- Testing on bounded Lipschitz functions suffices by local Lᵖ approximation. -/
theorem localP_operator_zero_of_lipschitz {p : ℝ} (hp : 1 ≤ p)
    (T : (ℝ → ℝ) → ℝ → ℝ)
    (hadd : ∀ f g, LocalP p f → LocalP p g → T (f+g) = T f + T g)
    {a b C : ℝ} (hC : 0 ≤ C)
    (hbound : ∀ f, LocalP p f → ∀ y, |T f y| ≤
      C * (eLpNorm f (ENNReal.ofReal p) (volume.restrict (Icc a b))).toReal)
    (hzero : ∀ k : ℝ → ℝ, (∃ L : ℝ≥0, LipschitzWith L k) →
      (∃ B : ℝ, ∀ x, |k x| ≤ B) → T k = 0)
    {f : ℝ → ℝ} (hf : LocalP p f) : T f = 0 := by
  funext y
  change T f y = 0
  by_contra hn
  have hy := abs_pos.mpr hn
  let ε := |T f y| / (2*(C+1))
  have he : 0 < ε := div_pos hy (by linarith)
  obtain ⟨k,hks,hkd,happrox⟩ := MemLp.exist_eLpNorm_sub_le
    ENNReal.ofReal_ne_top (ENNReal.one_le_ofReal.mpr hp) (hf a b) he
  have hk : LocalP p k := fun u v => hkd.continuous.memLp_of_hasCompactSupport hks
  have hfk : LocalP p (f-k) := fun u v => (hf u v).sub (hk u v)
  have hzero' := hzero k (ContDiff.lipschitzWith_of_hasCompactSupport hks hkd (by simp))
    (by simpa only [Real.norm_eq_abs] using hks.exists_bound_of_continuous hkd.continuous)
  have hEq := hadd (f-k) k hfk hk
  rw [sub_add_cancel, hzero', add_zero] at hEq
  have hle := hbound (f-k) hfk y
  rw [← hEq] at hle
  have hnrm := ENNReal.toReal_mono ENNReal.ofReal_ne_top happrox
  rw [ENNReal.toReal_ofReal he.le] at hnrm
  have h := hle.trans (mul_le_mul_of_nonneg_left hnrm hC)
  have hε : ε * (2*(C+1)) = |T f y| := by
    exact div_mul_cancel₀ _ (by linarith : 2*(C+1) ≠ 0)
  nlinarith [mul_nonneg hC he.le]

/- Shrinking the horizontal side of a rectangle forces the vertical profile to be constant. -/
private theorem centered_lower (g : ℝ → ℝ) (hg : Continuous g)
    (a l : ℝ) (hl : 0 < l) (u c : ℝ) :
    |u| * (∫ y in a..a+l, |g y - (∫ z in a..a+l, g z) / l|) ≤
      2 * (∫ y in a..a+l, |u*g y - c|) := by
  let m := (∫ z in a..a+l, g z) / l
  have ham : a ≤ a+l := by linarith
  have hc : Continuous (fun y => u*g y-c) := (continuous_const.mul hg).sub continuous_const
  have hmean : l*(u*m-c) = ∫ y in a..a+l, u*g y-c := by
    rw [intervalIntegral.integral_sub (f := fun y => u*g y) (g := fun _ => c) ((continuous_const.mul hg).intervalIntegrable _ _)
      intervalIntegrable_const, intervalIntegral.integral_const_mul, intervalIntegral.integral_const]
    dsimp [m]
    field_simp
    all_goals ring
  have hmeanle : l * |u*m-c| ≤ ∫ y in a..a+l, |u*g y-c| := by
    rw [← abs_of_pos hl, ← abs_mul, abs_of_pos hl, hmean]
    exact intervalIntegral.abs_integral_le_integral_abs ham
  have hle : (∫ y in a..a+l, |u| * |g y-m|) ≤
      ∫ y in a..a+l, |u*g y-c| + |u*m-c| := by
    apply intervalIntegral.integral_mono_on ham
      ((continuous_const.mul (hg.sub continuous_const).abs).intervalIntegrable _ _)
      ((hc.abs.add continuous_const).intervalIntegrable _ _)
    intro y _
    change |u| * |g y-m| ≤ |u*g y-c| + |u*m-c|
    rw [← abs_mul]
    rw [show u*(g y-m) = (u*g y-c)-(u*m-c) by ring]
    exact abs_sub _ _
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add (hc.abs.intervalIntegrable _ _)
    intervalIntegrable_const, intervalIntegral.integral_const] at hle
  simp only [smul_eq_mul, add_sub_cancel_left] at hle
  change |u| * (∫ y in a..a+l, |g y-m|) ≤ _
  linarith

private theorem constant_of_no_osc (g : ℝ → ℝ) (hg : Continuous g)
    (hz : ∀ a l : ℝ, 0 < l →
      (∫ y in a..a+l, |g y - (∫ z in a..a+l, g z) / l|) = 0) :
    ∀ y, g y = g 0 := by
  intro y
  let a := min 0 y - 1
  let b := max 0 y + 1
  have ha0 : a < 0 := by dsimp [a]; linarith [min_le_left (0:ℝ) y]
  have hay : a < y := by dsimp [a]; linarith [min_le_right (0:ℝ) y]
  have hb0 : 0 < b := by dsimp [b]; linarith [le_max_left (0:ℝ) y]
  have hby : y < b := by dsimp [b]; linarith [le_max_right (0:ℝ) y]
  let m := (∫ z in a..b, g z) / (b-a)
  have H := hz a (b-a) (by linarith)
  rw [show a+(b-a)=b by ring] at H
  have hev (z : ℝ) (hz₁ : a < z) (hz₂ : z < b) : g z = m := by
    by_contra hn
    have hh := intervalIntegral.integral_pos (a := a) (b := b)
      (f := fun t => |g t - m|) (by linarith) ((hg.sub continuous_const).abs.continuousOn)
      (fun t _ => abs_nonneg _) ⟨z, ⟨hz₁.le,hz₂.le⟩, abs_pos.mpr (sub_ne_zero.mpr hn)⟩
    change (∫ z in a..b, |g z - m|) = 0 at H
    linarith
  rw [hev y hay hby, hev 0 ha0 hb0]

private theorem rectangle_forces_constant {g : ℝ → ℝ} (hg : Continuous g)
    (hb : rectangleBMO (fun x y => sing x * g y)) : ∀ y, g y = g 0 := by
  obtain ⟨C,hC,hB⟩ := hb
  apply constant_of_no_osc g hg
  intro a l hl
  let J := ∫ y in a..a+l, |g y - (∫ z in a..a+l, g z) / l|
  have hJ : 0 ≤ J := intervalIntegral.integral_nonneg_of_forall (by linarith) (fun _ => abs_nonneg _)
  change J = 0
  by_contra hz
  have hj : 0 < J := lt_of_le_of_ne hJ (Ne.symm hz)
  let t := 1 + (2*C*l)/J
  have ht : 0 < t := by dsimp [t]; positivity
  let r := Real.exp (-t)/2
  have hr : 0 < r := by dsimp [r]; positivity
  obtain ⟨c,hc⟩ := hB r a r l hr hl
  have hr2 : r+r=Real.exp (-t) := by dsimp [r]; ring
  have hparam : Continuous (fun u : ℝ => ∫ y in a..a+l, |u*g y-c|) := by
    apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    exact ((continuous_fst.mul (hg.comp continuous_snd)).sub continuous_const).abs
  have hs : ContinuousOn sing (Icc r (r+r)) := by
    unfold sing
    apply ContinuousOn.sup continuousOn_const
    apply ContinuousOn.neg
    exact continuous_abs.continuousOn.log (fun x hx => abs_ne_zero.mpr (hr.trans_le hx.1).ne')
  have point (x : ℝ) (hx : x ∈ Icc r (r+r)) :
      t*J ≤ 2*(∫ y in a..a+l, |sing x * g y-c|) := by
    have hlog := Real.log_le_log (hr.trans_le hx.1) (hx.2.trans_eq hr2)
    rw [Real.log_exp] at hlog
    have hsx : t ≤ sing x := by
      rw [sing, abs_of_pos (hr.trans_le hx.1)]
      exact (show t ≤ -Real.log x by linarith).trans (le_max_right _ _)
    exact (mul_le_mul_of_nonneg_right (hsx.trans (le_abs_self _)) hJ).trans
      (centered_lower g hg a l hl (sing x) c)
  have hle := intervalIntegral.integral_mono_on (μ := volume) (f := fun _ : ℝ => t*J)
    (a := r) (b := r+r) (by linarith) intervalIntegrable_const
    (((hparam.comp_continuousOn hs).intervalIntegrable_of_Icc (by linarith)).const_mul 2) point
  dsimp only at hc
  rw [intervalIntegral.integral_const, intervalIntegral.integral_const_mul] at hle
  simp only [smul_eq_mul, add_sub_cancel_left] at hle
  change r*(t*J) ≤ 2*(∫ x in r..r+r, ∫ y in a..a+l, |sing x*g y-c|) at hle
  have hf : r*(t*J) ≤ r*(2*C*l) := hle.trans ((mul_le_mul_of_nonneg_left hc (by norm_num : (0:ℝ) ≤ 2)).trans_eq (by ring))
  have hbad := (mul_le_mul_iff_right₀ hr).mp hf
  dsimp [t] at hbad
  field_simp at hbad
  nlinarith

private theorem eNorm_unit_slice {p a b c d : ℝ} {F : ℝ → ℝ → ℝ} (hp : 1 ≤ p)
    (hF : PlaneP p F) (hcd : d-c=1) :
    eLpNorm (fun x => ∫ y in c..d, F x y) (ENNReal.ofReal p) (volume.restrict (Icc a b)) ≤
    eLpNorm (fun z : ℝ × ℝ => F z.1 z.2) (ENNReal.ofReal p)
      ((volume.restrict (Icc a b)).prod (volume.restrict (Icc c d))) := by
  let μ := volume.restrict (Icc a b)
  let ν := volume.restrict (Icc c d)
  have : IsProbabilityMeasure ν := ⟨by simp [ν,Real.volume_Icc,hcd]⟩
  have H : MemLp (fun z : ℝ × ℝ => F z.1 z.2) (ENNReal.ofReal p) (μ.prod ν) := hF a b c d
  have hp' : 0 < p := by linarith
  have hp0 := ENNReal.ofReal_ne_zero_iff.mpr hp'
  simp_rw [intervalIntegral.integral_of_le (by linarith : c ≤ d), ← integral_Icc_eq_integral_Ioc]
  change eLpNorm (fun x => ∫ y, F x y ∂ν) _ μ ≤ eLpNorm _ _ (μ.prod ν)
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hp0 ENNReal.ofReal_ne_top,
    eLpNorm_eq_lintegral_rpow_enorm_toReal hp0 ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal hp'.le,lintegral_prod _ (H.1.enorm.pow_const _)]
  apply ENNReal.rpow_le_rpow _ (by positivity)
  apply lintegral_mono_ae
  filter_upwards [H.1.prodMk_left] with x hx
  have hmono := eLpNorm_le_eLpNorm_of_exponent_le (ENNReal.one_le_ofReal.mpr hp) hx
  rw [eLpNorm_one_eq_lintegral_enorm,eLpNorm_eq_lintegral_rpow_enorm_toReal hp0 ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal hp'.le,one_div] at hmono
  have hpow := ENNReal.rpow_le_rpow ((enorm_integral_le_lintegral_enorm (F x)).trans hmono) hp'.le
  simpa [ENNReal.rpow_inv_rpow hp'.ne'] using hpow

theorem plane_cancel_bound {p : ℝ} {F : ℝ → ℝ → ℝ} {g : ℝ → ℝ} (hp : 1 ≤ p)
    (hF : PlaneP p F) (hg : ∀ y, |g y| ≤ 1) (a b c d : ℝ) :
    eLpNorm (fun z : ℝ × ℝ => tensor (cancelOp g) F z.1 z.2) (ENNReal.ofReal p)
      ((volume.restrict (Icc a b)).prod (volume.restrict (Icc c d))) ≤
      (volume (Icc c d)) ^ (1/p) * (4 *
        eLpNorm (fun z : ℝ × ℝ => F z.1 z.2) (ENNReal.ofReal p)
          ((volume.restrict (Icc a b)).prod (volume.restrict (Icc (0:ℝ) 2)))) := by
  let μ := volume.restrict (Icc a b)
  let ν := volume.restrict (Icc c d)
  let P := ENNReal.ofReal p
  let U (x : ℝ) := ∫ y in (0:ℝ)..1, F x y
  let V (x : ℝ) := ∫ y in (1:ℝ)..2, F x y
  let A (x : ℝ) := 2*(U x-V x)
  let B := eLpNorm (fun z : ℝ × ℝ => F z.1 z.2) P (μ.prod (volume.restrict (Icc (0:ℝ) 2)))
  have hp' : 0 < p := by linarith
  have hstrip {s t : ℝ} (h : t-s=1) (hs : 0 ≤ s) (ht : t ≤ 2) :
      eLpNorm (fun x => ∫ y in s..t, F x y) P μ ≤ B := by
    apply (eNorm_unit_slice hp hF h).trans
    exact eLpNorm_mono_measure _ (Measure.prod_mono le_rfl
      (Measure.restrict_mono (Icc_subset_Icc hs ht) le_rfl))
  have hu := (slice_unit_localP hp hF (by norm_num : (1:ℝ)-0=1)) a b
  have hv := (slice_unit_localP hp hF (by norm_num : (2:ℝ)-1=1)) a b
  have hA : eLpNorm A P μ ≤ 4*B := by
    change eLpNorm ((2:ℝ) • (U-V)) P μ ≤ _
    rw [eLpNorm_const_smul]
    have ht := eLpNorm_sub_le hu.1 hv.1 (ENNReal.one_le_ofReal.mpr hp)
    have hUV : eLpNorm (U-V) P μ ≤ B+B := ht.trans (add_le_add
      (hstrip (by norm_num : (1:ℝ)-0=1) (by norm_num) (by norm_num))
      (hstrip (by norm_num : (2:ℝ)-1=1) (by norm_num) (by norm_num)))
    have htwo : ‖(2:ℝ)‖ₑ = 2 := by rw [Real.enorm_of_nonneg (by norm_num)]; norm_num
    rw [htwo]
    exact (mul_le_mul_right hUV 2).trans_eq (by ring)
  have ha := (slice_coeff_localP hp hF a b).1
  have hmap : AEStronglyMeasurable A (Measure.map Prod.fst (μ.prod ν)) := by
    rw [Measure.map_fst_prod]
    exact ha.smul_measure (ν univ)
  change eLpNorm (fun z : ℝ × ℝ => A z.1*g z.2) P (μ.prod ν) ≤ _
  calc
    _ ≤ eLpNorm (A ∘ Prod.fst) P (μ.prod ν) := by
      apply eLpNorm_mono
      intro z
      simp only [Real.norm_eq_abs,abs_mul,Function.comp_apply]
      exact mul_le_of_le_one_right (abs_nonneg _) (hg _)
    _ = (ν univ) ^ (1/p) * eLpNorm A P μ := by
      rw [← eLpNorm_map_measure hmap measurable_fst.aemeasurable,
        Measure.map_fst_prod,eLpNorm_smul_measure_of_ne_top ENNReal.ofReal_ne_top]
      simp [P, ENNReal.toReal_ofReal hp'.le,one_div,smul_eq_mul]
    _ ≤ _ := by
      simpa [ν,B,P,μ] using mul_le_mul_right hA ((ν univ)^(1/p))

private theorem operatorBounds_cancel {g : ℝ → ℝ} (hc : Continuous g)
    (hs : HasCompactSupport g) (hb : ∀ y, |g y| ≤ 1) : operatorBounds (cancelOp g) := by
  refine ⟨?_, fun _ _ hf h => cancelOp_oscBound (p := 1) le_rfl hf hc hb h,
    fun _ _ hf y => cancelOp_Linfty hb hf y⟩
  intro p hp
  refine ⟨⟨fun _ _ hf hh => cancelOp_add hp hf hh, fun c f _ => cancelOp_smul g c f,
    fun _ _ _ _ h => cancelOp_ae g h, fun f _ => ⟨cancelOp_continuous hc f,
      cancelOp_vanishes hs f⟩, -2, 2, 4, by norm_num,
    fun _ hf y => cancelOp_bound_single hp hf hb y⟩,
    fun _ hF => ⟨planeP_cancelOp hp hF hc hb, plane_cancel_bound hp hF hb⟩⟩

private theorem sing_localP {p : ℝ} (hp : 1 ≤ p) : LocalP p sing :=
  fun a b => sing_memLp_Icc p a b (by linarith)

private theorem strong_implies_zero (p : ℝ) (hp : 1 ≤ p)
    (T : (ℝ → ℝ) → ℝ → ℝ) (hT : LocalOperator p T)
    (hstrong : ∀ F, PlaneP p F → squareBMO F → rectangleBMO (tensor T F))
    (f : ℝ → ℝ) (hf : LocalP p f) : T f = 0 := by
  obtain ⟨hadd,hsmul,_,hrange,a,b,C,hC,hbound⟩ := hT
  apply localP_operator_zero_of_lipschitz hp T hadd hC hbound _ hf
  rintro k ⟨L,hL⟩ ⟨M,hM⟩
  have hk := hL.continuous
  have hkp : LocalP p k := fun a b => MemLp.of_bound hk.aestronglyMeasurable M
    (Eventually.of_forall fun x => by simpa only [Real.norm_eq_abs] using hM x)
  have hin := singular_lipschitz_bmo k hk (M := M) (L := (L : ℝ)) ((abs_nonneg _).trans (hM 0)) L.2 hM
    (fun y z => by simpa only [Real.dist_eq] using hL.dist_le_mul y z)
  have hout := hstrong _ (planeP_tensor_bounded (sing_localP hp) hk hM) hin
  have heq : tensor T (fun x y => sing x * k y) = fun x y => sing x * T k y := by
    funext x y
    exact congrFun (hsmul (sing x) k hkp) y
  rw [heq] at hout
  obtain ⟨hcont,hvan⟩ := hrange k hkp
  have he : T k = fun _ => T k 0 := funext (rectangle_forces_constant hcont hout)
  rw [he] at hvan
  have hz : T k 0 = 0 := tendsto_nhds_unique tendsto_const_nhds hvan
  funext x
  exact (congrFun he x).trans hz

private theorem bad_example : ∃ T F, operatorBounds T ∧ (∀ p : ℝ, 1 ≤ p → PlaneP p F) ∧
      squareBMO F ∧ ¬ squareBMO (tensor T F) := by
  refine ⟨cancelOp badProfile, fun x y => sing x * cut y,
    operatorBounds_cancel badProfile_continuous badProfile_compact badProfile_abs_le,
    fun _ hp => planeP_tensor_cut (sing_localP hp), singular_cut_bmo, ?_⟩
  have he : tensor (cancelOp badProfile) (fun x y => sing x * cut y) =
      fun x y => sing x * badProfile y := funext fun x => funext (cancelOp_tensor _ _ x)
  rw [he]
  exact bad_output_not_bmo odd_interval_lower

open MeasureTheory Set Filter

/- Averaging over adjacent strips controls small-interval oscillation of the coefficient. -/
private noncomputable abbrev eStrip (F : ℝ → ℝ → ℝ) (u v x : ℝ) := ∫ y in u..v, F x y

private theorem eMono {a b : ℝ} {f g : ℝ → ℝ} (hab : a ≤ b)
    (hg : IntervalIntegrable g volume a b) (hf : ∀ x, 0 ≤ f x)
    (h : ∀ᵐ x ∂volume.restrict (Ioc a b), f x ≤ g x) :
    (∫ x in a..b, f x) ≤ ∫ x in a..b, g x := by
  rw [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hab]
  exact integral_mono_of_nonneg (Eventually.of_forall hf) hg.1 h

section
variable {F : ℝ → ℝ → ℝ}
    (si : ∀ {a b u v : ℝ}, a ≤ b → u ≤ v → IntervalIntegrable (eStrip F u v) volume a b)
    (sabs : ∀ (c : ℝ) {a b u v : ℝ}, a ≤ b → u ≤ v →
      IntervalIntegrable (fun x => ∫ y in u..v, |F x y-c|) volume a b)
    (sAE : ∀ {a b u v : ℝ}, a ≤ b → u ≤ v →
      ∀ᵐ x ∂volume.restrict (Ioc a b), IntervalIntegrable (F x) volume u v)

include sabs sAE in
private theorem extract_cell {a l s z u v c C : ℝ} (hl : 0 < l) (hls : l ≤ s)
    (hzu : z ≤ u) (huv : u ≤ v) (hvz : v ≤ z+s)
    (hh : (∫ x in a..a+s, ∫ y in z..z+s, |F x y-c|) ≤ C) :
    (∫ x in a..a+l, |eStrip F u v x - (v-u)*c|) ≤ C := by
  have hs : 0 ≤ s := hl.le.trans hls
  have hal : a ≤ a+l := by linarith
  have has : a ≤ a+s := by linarith
  have hzs : z ≤ z+s := by linarith
  apply le_trans _ hh
  calc
    _ ≤ ∫ x in a..a+l, ∫ y in z..z+s, |F x y-c| := by
      apply eMono hal (sabs c hal hzs) (fun _ => abs_nonneg _)
      filter_upwards [sAE hal huv,sAE hal hzs] with x hx hx'
      have id : eStrip F u v x-(v-u)*c = ∫ y in u..v, F x y-c := by
        rw [intervalIntegral.integral_sub hx intervalIntegrable_const,
          intervalIntegral.integral_const,smul_eq_mul]
      rw [id]
      apply (intervalIntegral.abs_integral_le_integral_abs huv).trans
      exact intervalIntegral.integral_mono_interval hzu huv hvz
        (Eventually.of_forall fun _ => abs_nonneg _) ((hx'.sub intervalIntegrable_const).abs)
    _ ≤ _ := intervalIntegral.integral_mono_interval le_rfl hal (by linarith)
      (Eventually.of_forall fun x => intervalIntegral.integral_nonneg hzs fun _ _ => abs_nonneg _)
      (sabs c has hzs)

include si sabs sAE in
private theorem extract_tiles {a l h C : ℝ} (hl : 0 < l) (hh : 0 < h) (hhl : h ≤ l)
    (square : ∀ u : ℝ, ∃ c : ℝ, (∫ x in a..a+l, ∫ y in u..u+l, |F x y-c|) ≤ C*l^2)
    (u : ℝ) (n : ℕ) :
    ∃ e : ℝ, (∫ x in a..a+l, |eStrip F u (u+n*h) x-e|) ≤ n*(C*l^2) := by
  have hal : a ≤ a+l := by linarith
  induction n with
  | zero => exact ⟨0,by simp [eStrip]⟩
  | succ n ih =>
    let t := u+(n:ℝ)*h
    have hut : u ≤ t := by
      dsimp [t]
      exact le_add_of_nonneg_right (by positivity)
    have htt : t ≤ t+h := by linarith
    obtain ⟨e,he⟩ := ih
    obtain ⟨c,hc⟩ := square t
    have hcell := extract_cell sabs sAE hl (le_refl l) (le_refl t) htt
      (show t+h ≤ t+l by linarith) hc
    let d := ((t+h)-t)*c
    refine ⟨e+d,?_⟩
    have heq : u+((n+1:ℕ):ℝ)*h = t+h := by dsimp [t]; push_cast; ring
    rw [heq]
    have hf := ((si hal hut).sub (intervalIntegrable_const (c := e))).abs
    have hg := ((si hal htt).sub (intervalIntegrable_const (c := d))).abs
    calc
      _ ≤ ∫ x in a..a+l, |eStrip F u t x-e| + |eStrip F t (t+h) x-d| := by
        apply eMono hal (hf.add hg) (fun _ => abs_nonneg _)
        filter_upwards [sAE hal hut,sAE hal htt] with x hx hx'
        change |(∫ y in u..t+h, F x y)-(e+d)| ≤ _
        rw [← intervalIntegral.integral_add_adjacent_intervals hx hx']
        calc
          _ = |(eStrip F u t x-e)+(eStrip F t (t+h) x-d)| := by congr 1; unfold eStrip; ring
          _ ≤ _ := abs_add_le _ _
      _ = _ := intervalIntegral.integral_add hf hg
      _ ≤ _ := by
        change (∫ x in a..a+l, |eStrip F u t x-e|) + (∫ x in a..a+l, |eStrip F t (t+h) x-d|) ≤ _
        change (∫ x in a..a+l, |eStrip F u t x-e|) ≤ _ at he
        change (∫ x in a..a+l, |eStrip F t (t+h) x-d|) ≤ _ at hcell
        push_cast
        linarith

include si in
private theorem extract_diff {a l c d U V : ℝ} (hl : 0 < l)
    (h0 : (∫ x in a..a+l, |eStrip F 0 1 x-c|) ≤ U)
    (h1 : (∫ x in a..a+l, |eStrip F 1 2 x-d|) ≤ V) :
    (∫ x in a..a+l, |2*(eStrip F 0 1 x - eStrip F 1 2 x)-2*(c-d)|) ≤ 2*(U+V) := by
  have hal : a ≤ a+l := by linarith
  have hf := ((si hal (by norm_num : (0:ℝ) ≤ 1)).sub (intervalIntegrable_const (c := c))).abs
  have hg := ((si hal (by norm_num : (1:ℝ) ≤ 2)).sub (intervalIntegrable_const (c := d))).abs
  calc
    _ ≤ ∫ x in a..a+l, 2*(|eStrip F 0 1 x-c|+|eStrip F 1 2 x-d|) := by
      apply eMono hal ((hf.add hg).const_mul 2) (fun _ => abs_nonneg _)
      apply Eventually.of_forall
      intro x
      rw [show 2*(eStrip F 0 1 x-eStrip F 1 2 x)-2*(c-d) =
        2*((eStrip F 0 1 x-c)-(eStrip F 1 2 x-d)) by ring, abs_mul, abs_of_pos (by norm_num : (0:ℝ)<2)]
      exact mul_le_mul_of_nonneg_left (abs_sub _ _) (by norm_num)
    _ = _ := by rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_add hf hg]
    _ ≤ _ := mul_le_mul_of_nonneg_left (add_le_add h0 h1) (by norm_num)

include si sabs sAE in
private theorem extract_master {C : ℝ} (hC : 0 ≤ C)
    (hcell : ∀ a b l : ℝ, 0 < l → ∃ c : ℝ,
      (∫ x in a..a+l, ∫ y in b..b+l, |F x y-c|) ≤ C*l^2) :
      (∀ a l : ℝ, 0 < l → l ≤ 1 → ∃ c : ℝ,
        (∫ x in a..a+l, |2*(eStrip F 0 1 x-eStrip F 1 2 x)-c|) ≤ (16*C)*l) ∧
      (∀ a : ℝ, (∫ x in a..a+1, |2*(eStrip F 0 1 x-eStrip F 1 2 x)|) ≤ 16*C) := by
  constructor
  · intro a l hl hl1
    let n : ℕ := ⌈1/l⌉₊
    have lower : 1/l ≤ (n:ℝ) := Nat.le_ceil _
    have upper : (n:ℝ) < 1/l+1 := Nat.ceil_lt_add_one (by positivity)
    have hn : 0 < (n:ℝ) := lt_of_lt_of_le (by positivity) lower
    have hnl : 1 ≤ (n:ℝ)*l := (div_le_iff₀ hl).1 lower
    have hnh : 1/(n:ℝ) ≤ l := (div_le_iff₀ hn).2 (by linarith)
    have hNh : (n:ℝ)*(1/(n:ℝ)) = 1 := by field_simp
    have tail : (n:ℝ)*l ≤ 2 := by
      have hm := mul_lt_mul_of_pos_right upper hl
      have haux : (1/l+1)*l = 1+l := by field_simp
      linarith
    have strips (u : ℝ) : ∃ c : ℝ, (∫ x in a..a+l, |eStrip F u (u+1) x-c|) ≤ n*(C*l^2) := by
      simpa only [hNh] using extract_tiles si sabs sAE hl (by positivity : 0 < 1/(n:ℝ)) hnh
        (fun z => hcell a z l hl) u n
    obtain ⟨c,h0⟩ := strips 0
    obtain ⟨d,h1⟩ := strips 1
    norm_num at h0 h1
    refine ⟨2*(c-d),(extract_diff si hl h0 h1).trans ?_⟩
    nlinarith [mul_le_mul_of_nonneg_right tail (mul_nonneg hC hl.le),mul_nonneg hC hl.le]
  · intro a
    obtain ⟨c,h⟩ := hcell a 0 2 (by norm_num)
    have h0 := extract_cell sabs sAE (a:=a) (l:=1) (s:=2) (z:=0) (u:=0) (v:=1)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h
    have h1 := extract_cell sabs sAE (a:=a) (l:=1) (s:=2) (z:=0) (u:=1) (v:=2)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h
    norm_num at h0 h1
    have ht := extract_diff si (by norm_num : (0:ℝ)<1) h0 h1
    simp only [sub_self, mul_zero, sub_zero] at ht
    exact ht.trans_eq (by ring)
end

theorem extract_local_bmo {F : ℝ → ℝ → ℝ} (hF : PlaneP 1 F) {C : ℝ} (hC : 0 ≤ C)
    (hcell : ∀ a b l : ℝ, 0 < l → ∃ c : ℝ,
      (∫ x in a..a+l, ∫ y in b..b+l, |F x y-c|) ≤ C*l^2) :
    (∀ a l : ℝ, 0 < l → l ≤ 1 → ∃ c : ℝ,
      (∫ x in a..a+l, |2*((∫ y in (0:ℝ)..1, F x y)-(∫ y in (1:ℝ)..2, F x y))-c|) ≤ (16*C)*l) ∧
    (∀ a : ℝ, (∫ x in a..a+1, |2*((∫ y in (0:ℝ)..1, F x y)-(∫ y in (1:ℝ)..2, F x y))|) ≤ 16*C) :=
  extract_master (fun {_ _ _ _} hab hcd => slice_interval_int hF hab hcd)
    (fun c {_ _ _ _} hab hcd => slice_interval_int (slice_abs_sub_planeP hF c) hab hcd)
    (fun {_ _ _ _} hab hcd => slice_interval_ae hF hab hcd) hC hcell

/- Multiplying the coefficient by the tent gives a bounded ordinary BMO extension. -/
private theorem long_mass_of_unit {a : ℝ → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (ha : ∀ u v, IntervalIntegrable a volume u v)
    (hunit : ∀ u : ℝ, (∫ x in u..u+1, |a x|) ≤ M) {u l : ℝ} (hl : 1 ≤ l) :
    (∫ x in u..u+l, |a x|) ≤ 2*l*M := by
  have step (n : ℕ) : (∫ x in u..u+n, |a x|) ≤ n*M := by
    induction n with
    | zero => simp
    | succ n ih =>
      push_cast
      rw [← add_assoc, ← intervalIntegral.integral_add_adjacent_intervals
        (b := u+n) (ha _ _).abs (ha _ _).abs]
      linarith [hunit (u+n)]
  have hsub := intervalIntegral.integral_mono_interval (μ := volume) (f := fun x => |a x|)
    (le_refl u) (show u ≤ u+l by linarith) (add_le_add_right (Nat.le_ceil l) u)
    (Eventually.of_forall fun _ => abs_nonneg _) (ha u (u+⌈l⌉₊)).abs
  exact hsub.trans ((step ⌈l⌉₊).trans (mul_le_mul_of_nonneg_right
    (by linarith [Nat.ceil_lt_add_one (by linarith : 0 ≤ l)]) hM))

private theorem iterated_upper {F : ℝ → ℝ → ℝ} {H : ℝ → ℝ} {u v l : ℝ} (hl : 0 < l)
    (hn : ∀ x y, 0 ≤ F x y)
    (hbound : ∀ x, (∫ y in v..v+l, F x y) ≤ H x)
    (hH : IntervalIntegrable H volume u (u+l)) :
    (∫ x in u..u+l, ∫ y in v..v+l, F x y) ≤ ∫ x in u..u+l, H x := by
  rw [intervalIntegral.integral_of_le (by linarith), intervalIntegral.integral_of_le (by linarith)]
  apply integral_mono_of_nonneg _ hH.1 (Eventually.of_forall hbound)
  exact Eventually.of_forall fun x => intervalIntegral.integral_nonneg (by linarith) (fun y _ => hn x y)

theorem product_squareOsc_of_local_control {a g : ℝ → ℝ} {D M G L : ℝ}
    (ha : ∀ u v, IntervalIntegrable a volume u v)
    (hD : 0 ≤ D) (hM : 0 ≤ M) (hG : 0 ≤ G) (hL : 0 ≤ L)
    (hsmall : ∀ u l : ℝ, 0 < l → l ≤ 1 → ∃ c : ℝ, (∫ x in u..u+l, |a x-c|) ≤ D*l)
    (hunit : ∀ u : ℝ, (∫ x in u..u+1, |a x|) ≤ M)
    (hg : Continuous g) (hbounded : ∀ y, |g y| ≤ G)
    (hlip : ∀ y z, |g y-g z| ≤ L*|y-z|) :
    squareOsc (fun x y => a x*g y) (D*G+L*M+2*G*M) := by
  intro u v l hl
  by_cases hlen : l ≤ 1
  · obtain ⟨c,hc⟩ := hsmall u l hl hlen
    refine ⟨c*g v, ?_⟩
    have point (x : ℝ) : (∫ y in v..v+l, |a x*g y-c*g v|) ≤
        l*(|a x| *(L*l)+|a x-c| *G) := by
      calc
        _ ≤ ∫ _ in v..v+l, |a x| *(L*l)+|a x-c| *G := by
          apply intervalIntegral.integral_mono_on (by linarith)
            (((continuous_const.mul hg).sub continuous_const).abs.intervalIntegrable _ _)
            intervalIntegrable_const
          intro y hy
          have hd : |y-v| ≤ l := by rw [abs_of_nonneg (sub_nonneg.mpr hy.1)]; linarith [hy.2]
          have hdiff := (hlip y v).trans (mul_le_mul_of_nonneg_left hd hL)
          change |a x*g y-c*g v| ≤ _
          rw [show a x*g y-c*g v = a x*(g y-g v)+(a x-c)*g v by ring]
          refine (abs_add_le _ _).trans ?_
          simp only [abs_mul]
          exact add_le_add (mul_le_mul_of_nonneg_left hdiff (abs_nonneg _))
            (mul_le_mul_of_nonneg_left (hbounded v) (abs_nonneg _))
        _ = _ := by simp [smul_eq_mul]; ring
    have ha0 := (ha u (u+l)).abs
    have ha1 : IntervalIntegrable (fun x => |a x-c|) volume u (u+l) :=
      ((ha u (u+l)).sub intervalIntegrable_const).abs
    have h := iterated_upper hl (fun x y => abs_nonneg (a x*g y-c*g v)) point
      (((ha0.mul_const (L*l)).add (ha1.mul_const G)).const_mul l)
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add
      (ha0.mul_const (L*l)) (ha1.mul_const G), intervalIntegral.integral_mul_const,
      intervalIntegral.integral_mul_const] at h
    have hm : (∫ x in u..u+l, |a x|) ≤ M := (intervalIntegral.integral_mono_interval
      (le_refl u) (show u ≤ u+l by linarith) (show u+l ≤ u+1 by linarith)
      (Eventually.of_forall fun _ => abs_nonneg _) (ha u (u+1)).abs).trans (hunit u)
    have h₁ := mul_le_mul_of_nonneg_right hm (mul_nonneg hL hl.le)
    have h₂ := mul_le_mul_of_nonneg_right hc hG
    refine h.trans ?_
    calc
      _ ≤ l*(M*(L*l)+(D*l)*G) := mul_le_mul_of_nonneg_left (add_le_add h₁ h₂) hl.le
      _ ≤ _ := by nlinarith only [mul_nonneg (mul_nonneg (mul_nonneg (by norm_num : 0 ≤ (2:ℝ)) hG) hM) (sq_nonneg l)]
  · have hlen' : 1 ≤ l := le_of_not_ge hlen
    refine ⟨0, ?_⟩
    simp only [sub_zero]
    have point (x : ℝ) : (∫ y in v..v+l, |a x * g y|) ≤ (|a x| * G)*l := by
      calc
        _ ≤ ∫ _ in v..v+l, |a x| *G := by
          apply intervalIntegral.integral_mono (by linarith)
            ((continuous_const.mul hg).abs.intervalIntegrable _ _) intervalIntegrable_const
          intro y
          change |a x * g y| ≤ |a x| * G
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_left (hbounded y) (abs_nonneg _)
        _ = _ := by simp [smul_eq_mul]; ring
    have h := iterated_upper hl (fun x y => abs_nonneg (a x*g y)) point
      (((ha u (u+l)).abs.mul_const G).mul_const l)
    rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_mul_const] at h
    have hm := long_mass_of_unit hM ha hunit (u := u) hlen'
    refine h.trans ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hm hG) hl.le).trans ?_)
    nlinarith only [mul_nonneg (mul_nonneg hD hG) (sq_nonneg l), mul_nonneg (mul_nonneg hL hM) (sq_nonneg l)]

theorem cut_compact : HasCompactSupport cut := by
  rw [hasCompactSupport_iff_eventuallyEq, Filter.coclosedCompact_eq_cocompact]
  filter_upwards [(isCompact_Icc (a := (-1:ℝ)) (b := 1)).compl_mem_cocompact] with y hy
  have h : 1 ≤ |y| := by
    by_contra! h
    exact hy ⟨(abs_lt.mp h).1.le, (abs_lt.mp h).2.le⟩
  exact max_eq_left (sub_nonpos.mpr h)

theorem cut_abs_le_one (y : ℝ) : |cut y| ≤ 1 := by
  unfold cut
  rw [abs_of_nonneg (le_max_left _ _)]
  exact max_le (by norm_num) (by linarith [abs_nonneg y])

theorem cut_not_rect :
    ¬ rectangleBMO (tensor (cancelOp cut) (fun x y => sing x * cut y)) := by
  intro hb
  have eqn : tensor (cancelOp cut) (fun x y => sing x * cut y) =
      (fun x y => sing x*cut y) := by
    funext x y
    exact cancelOp_tensor cut sing x y
  rw [eqn] at hb
  have hh := rectangle_forces_constant cut_continuous hb 1
  norm_num [cut] at hh

theorem regular_example :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (F : ℝ → ℝ → ℝ) (C : ℝ), PlaneP 1 F → 0 ≤ C →
      squareOsc F C → squareOsc (tensor (cancelOp cut) F) (K*C) := by
  refine ⟨64, by norm_num, ?_⟩
  intro F C hF hC hosc
  let A := fun x => 2*((∫ y in (0:ℝ)..1, F x y)-(∫ y in (1:ℝ)..2, F x y))
  have ha (u v : ℝ) : IntervalIntegrable A volume u v := by
    rcases le_total u v with h|h
    · exact slice_coeff_int hF h
    · exact (slice_coeff_int hF h).symm
  have ⟨hsmall,hunit⟩ := extract_local_bmo hF hC hosc
  have hb := product_squareOsc_of_local_control (a:=A) (g:=cut)
    (D:=16*C) (M:=16*C) (G:=1) (L:=1) ha (by positivity) (by positivity)
    (by norm_num) (by norm_num) hsmall hunit cut_continuous cut_abs_le_one
    (fun y z => by simpa using cut_lip z y)
  change squareOsc (fun x y => A x*cut y) (64*C)
  convert hb using 1
  ring

/-- Both additional one-dimensional estimates can hold for every finite p.
A different operator has a bounded ordinary BMO extension and still fails the
strong BMO test. Universal improvement to strong BMO forces the zero map. -/
theorem tensor_extension_answers :
    (∃ T F, operatorBounds T ∧ (∀ p : ℝ, 1 ≤ p → PlaneP p F) ∧
      squareBMO F ∧ ¬ squareBMO (tensor T F)) ∧
    (∃ T F, operatorBounds T ∧
      (∃ K : ℝ, 0 ≤ K ∧ ∀ G C, PlaneP 1 G → 0 ≤ C → squareOsc G C →
        squareOsc (tensor T G) (K*C)) ∧
      (∀ p : ℝ, 1 ≤ p → PlaneP p F) ∧ squareBMO F ∧ ¬ rectangleBMO (tensor T F)) ∧
    (∀ (p : ℝ), 1 ≤ p → ∀ T, LocalOperator p T →
      (∀ F, PlaneP p F → squareBMO F → rectangleBMO (tensor T F)) →
      ∀ f, LocalP p f → T f = 0) := by
  refine ⟨bad_example, ?_, strong_implies_zero⟩
  exact ⟨cancelOp cut, fun x y => sing x * cut y,
    operatorBounds_cancel cut_continuous cut_compact cut_abs_le_one, regular_example,
    fun _ hp => planeP_tensor_cut (sing_localP hp), singular_cut_bmo, cut_not_rect⟩

/-- The proposed conclusion fails at every finite exponent p ≥ 1. -/
theorem failure_at_each_exponent (p : ℝ) (hp : 1 ≤ p) :
    ¬ (∀ T, LocalOperator p T →
      ∃ K : ℝ, 0 ≤ K ∧ ∀ (F : ℝ → ℝ → ℝ) (C : ℝ),
        PlaneP p F → 0 ≤ C → squareOsc F C →
        PlaneP p (tensor T F) ∧ squareOsc (tensor T F) (K*C)) := by
  intro h
  obtain ⟨T,F,hT,hF,⟨C,hC,hcell⟩,hbad⟩ := tensor_extension_answers.1
  obtain ⟨K,hK,hbound⟩ := h T (hT.1 p hp).1
  exact hbad ⟨K*C, mul_nonneg hK hC, (hbound F C (hF p hp) hC hcell).2⟩

end OMA.S_mo_488320

open OMA.S_mo_488320

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_488320.main) := by
  intro h
  exact failure_at_each_exponent 2 (by norm_num) (h 2 (by norm_num))
