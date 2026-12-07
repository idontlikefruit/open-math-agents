import OMAReductions.R_mo_117478_R1

/-!
# The lower bound for the sharp exterior Gagliardo–Nirenberg constant

The original problem is MathOverflow 117478. This proves H3 of @RGerhardt-Pressmind's
reduction. Its tangent caps arise by dilating around a boundary point. We obtain a
half-space test from any ambient near-optimizer by bisecting its gradient energy.
Cauchy–Schwarz controls the two square masses, so one half improves the quotient by
a factor of at least two. All transfers work for any differentiability order at least
one, including the smooth class specified by the original variational problem.
-/

open MeasureTheory OMA.S_mo_117478

namespace ExteriorOrder

/-- GN constants tested on compactly supported functions of the specified differentiability order. -/
def admissibleAt (q : WithTop ℕ∞) (s : Set Space) : Set ℝ := {C | 0 ≤ C ∧
  ∀ u : Space → ℝ, ContDiff ℝ q u → HasCompactSupport u →
    (∫ x in s, (u x)^4) ≤ C * den (∫ x in s, (u x)^2) (∫ x in s, ‖fderiv ℝ u x‖^2)}


private theorem pow_integrable (f : Space → ℝ) (cont : Continuous f) (cpt : HasCompactSupport f)
    (n : ℕ) (hn : n≠0) : Integrable (fun x => (f x)^n) := by
  have support : HasCompactSupport ((fun z : ℝ => z^n) ∘ f) :=
    cpt.comp_left (g:=fun z : ℝ => z^n) (zero_pow hn)
  exact (cont.pow n).integrable_of_hasCompactSupport support

/-- The three ambient moment densities of a smooth compact test are integrable. -/
theorem test_integrable {q : WithTop ℕ∞} (hq : 1 ≤ q) (u : Space → ℝ) (hu : ContDiff ℝ q u) (hc : HasCompactSupport u) :
    Integrable (fun x => (u x)^4) ∧ Integrable (fun x => (u x)^2) ∧
    Integrable (fun x => ‖fderiv ℝ u x‖^2) := by
  have der : Continuous (fderiv ℝ u) := hu.continuous_fderiv (ne_of_gt (lt_of_lt_of_le zero_lt_one hq))
  exact ⟨pow_integrable u hu.continuous hc 4 (by decide),
    pow_integrable u hu.continuous hc 2 (by decide),
    pow_integrable _ der.norm (hc.fderiv ℝ).norm 2 (by decide)⟩

/-- Positivity of the fourth moment forces positivity of the second on every restricted set. -/
theorem square_pos_of_fourth_pos {q : WithTop ℕ∞} (hq : 1 ≤ q) (u : Space → ℝ) (hu : ContDiff ℝ q u)
    (hc : HasCompactSupport u) (s : Set Space) (h : 0 < ∫ x in s, (u x)^4) :
    0 < ∫ x in s, (u x)^2 := by
  obtain ⟨i4,i2,_⟩ := test_integrable hq u hu hc
  have h4 := (integral_pos_iff_support_of_nonneg (f:=fun x => (u x)^4)
    (fun x => by positivity) (i4.integrableOn (s:=s))).mp h
  apply (integral_pos_iff_support_of_nonneg (f:=fun x => (u x)^2)
    (fun x => by positivity) (i2.integrableOn (s:=s))).mpr
  have same : Function.support (fun x => (u x)^4) = Function.support (fun x => (u x)^2) := by
    ext x
    simp [Function.mem_support]
  rwa [← same]

private theorem pullback {q : WithTop ℕ∞} (u : Space → ℝ) (hu : ContDiff ℝ q u) (hc : HasCompactSupport u)
    (s : Set Space) (e : Space ≃ₜ Space) (smooth : ContDiff ℝ q e)
    (pres : MeasurePreserving e volume volume) (domain : e ⁻¹' s = half)
    (energy : ∀ x, ‖fderiv ℝ (u ∘ e) x‖ = ‖fderiv ℝ u (e x)‖) :
    ∃ v : Space → ℝ, ContDiff ℝ q v ∧ HasCompactSupport v ∧
      (∫ x in half, (v x)^4) = (∫ x in s, (u x)^4) ∧
      (∫ x in half, (v x)^2) = (∫ x in s, (u x)^2) ∧
      (∫ x in half, ‖fderiv ℝ v x‖^2) = (∫ x in s, ‖fderiv ℝ u x‖^2) := by
  have change (g : Space → ℝ) : (∫ x in half, g (e x)) = ∫ x in s, g x := by
    rw [← domain]
    exact pres.setIntegral_preimage_emb e.measurableEmbedding g s
  refine ⟨u ∘ e, hu.comp smooth, hc.comp_homeomorph e, change (fun x => (u x)^4),
    change (fun x => (u x)^2), ?_⟩
  simpa only [energy] using change (fun x => ‖fderiv ℝ u x‖^2)

/-- Both sides of an arbitrary coordinate plane are isometric copies of the fixed half-space. -/
theorem translated_test {q : WithTop ℕ∞} (hq : 1 ≤ q) (u : Space → ℝ) (hu : ContDiff ℝ q u) (hc : HasCompactSupport u)
    (t : ℝ) (right : Bool) :
    let s : Set Space := if right then {x | t < x 0} else {x | x 0 < t}
    ∃ v : Space → ℝ, ContDiff ℝ q v ∧ HasCompactSupport v ∧
      (∫ x in half, (v x)^4) = (∫ x in s, (u x)^4) ∧
      (∫ x in half, (v x)^2) = (∫ x in s, (u x)^2) ∧
      (∫ x in half, ‖fderiv ℝ v x‖^2) = (∫ x in s, ‖fderiv ℝ u x‖^2) := by
  let a : Space := EuclideanSpace.single 0 t
  have ha : a 0=t := by simp [a]
  cases right with
  | false =>
    let e := (Homeomorph.neg Space).trans (Homeomorph.addLeft a)
    apply pullback u hu hc {x | x 0 < t} e
    · change ContDiff ℝ _ (fun x : Space => a + -x)
      fun_prop
    · exact (measurePreserving_add_left volume a).comp (Measure.measurePreserving_neg volume)
    · ext x
      change (a + -x) 0 < t ↔ 0 < x 0
      simp [PiLp.add_apply,PiLp.neg_apply,ha]
    · intro x
      have inner : HasFDerivAt (fun y : Space => a + -y) (-(ContinuousLinearMap.id ℝ Space)) x := by
        simpa using ((hasFDerivAt_id (𝕜:=ℝ) x).neg.const_add a)
      have du := ((hu.differentiable (ne_of_gt (lt_of_lt_of_le zero_lt_one hq))).differentiableAt (x:=a + -x)).hasFDerivAt.comp x inner
      change ‖fderiv ℝ (u ∘ (fun y : Space => a + -y)) x‖ = _
      rw [du.fderiv, ContinuousLinearMap.comp_neg, ContinuousLinearMap.comp_id, norm_neg]
      rfl
  | true =>
    apply pullback u hu hc {x | t < x 0} (Homeomorph.addLeft a)
    · change ContDiff ℝ _ (fun x : Space => a + x)
      fun_prop
    · exact measurePreserving_add_left volume a
    · ext x
      change t < (a+x) 0 ↔ 0 < x 0
      simp [PiLp.add_apply,ha]
    · intro x
      exact congrArg _ (fderiv_comp_add_left (𝕜:=ℝ) (f:=u) (x:=x) a)

/-- A constant admissible on the fixed half-space works on either side of any parallel plane. -/
theorem translated_admissible {q : WithTop ℕ∞} (hq : 1 ≤ q) {C : ℝ} (hC : C ∈ admissibleAt q half) (t : ℝ) (right : Bool) :
    C ∈ admissibleAt q (if right then {x | t < x 0} else {x | x 0 < t}) := by
  refine ⟨hC.1, fun u hu hc => ?_⟩
  obtain ⟨v,hv,vc,e4,e2,ed⟩ := translated_test hq u hu hc t right
  simpa only [e4,e2,ed] using hC.2 v hv vc

end ExteriorOrder

/-! Dilating at a point of the unit sphere transfers the exterior inequality to its tangent caps. -/
namespace ExteriorOrder
open MeasureTheory OMA.S_mo_117478
open scoped ENNReal

noncomputable def pole : Space := EuclideanSpace.single 0 1
noncomputable def scale (n : ℕ) : ℝ := (n:ℝ)+1
noncomputable def pull (n : ℕ) (x : Space) : Space := scale n • (x-pole)

lemma scale_pos (n : ℕ) : 0 < scale n := by unfold scale; positivity

lemma cap_iff (n : ℕ) (y : Space) : pole+(scale n)⁻¹ • y ∈ exterior ↔ y∈cap n := by
  let a := (scale n)⁻¹
  have ha : 0<a := inv_pos.mpr (scale_pos n)
  have e := norm_add_sq_real pole (a • y)
  have unit : ‖pole‖=1 := by simp [pole]
  have inner : inner ℝ pole (a • y)=a*y 0 := by
    rw [real_inner_smul_right]
    simp [pole,EuclideanSpace.inner_single_left]
  rw [unit,inner,norm_smul,Real.norm_eq_abs,abs_of_pos ha] at e
  change 1 < ‖pole+a • y‖ ↔ 0 < 2*y 0 + (1/((n:ℝ)+1))*‖y‖^2
  rw [one_div]
  change 1 < ‖pole+a • y‖ ↔ 0 < 2*y 0 + a*‖y‖^2
  have norm0 := norm_nonneg (pole+a • y)
  constructor
  · intro h
    have hsq : 1 < ‖pole+a • y‖^2 := by nlinarith [sq_nonneg (‖pole+a • y‖-1)]
    apply (mul_pos_iff_of_pos_left ha).mp
    nlinarith
  · intro h
    have pos := mul_pos ha h
    by_contra! no
    nlinarith [mul_nonneg (by linarith : 0≤1-‖pole+a • y‖) (by linarith : 0≤1+‖pole+a • y‖)]

lemma exterior_iff (n : ℕ) (x : Space) : x∈exterior ↔ pull n x∈cap n := by
  have e := cap_iff n (pull n x)
  simpa [pull,smul_smul,(scale_pos n).ne',add_comm] using e

lemma measurable_cap (n : ℕ) : MeasurableSet (cap n) := by
  apply (isOpen_lt (f:=fun _:Space=> (0:ℝ)) continuous_const _).measurableSet
  fun_prop

theorem integral_pull (n : ℕ) (f : Space→ℝ) :
    (∫ x in exterior, f (pull n x)) = ((scale n)⁻¹)^3 * ∫ y in cap n, f y := by
  classical
  have extM : MeasurableSet exterior := (isOpen_lt continuous_const continuous_norm).measurableSet
  rw [←integral_indicator extM,←integral_indicator (measurable_cap n)]
  have ind (x : Space) :
      exterior.indicator (fun z=>f (pull n z)) x=(cap n).indicator f (pull n x) := by
    by_cases h : x∈exterior
    · rw [Set.indicator_of_mem h,Set.indicator_of_mem ((exterior_iff n x).mp h)]
    · rw [Set.indicator_of_notMem h,Set.indicator_of_notMem (fun z=>h ((exterior_iff n x).mpr z))]
  simp_rw [ind]
  unfold pull
  rw [integral_sub_right_eq_self (fun z : Space=>(cap n).indicator f (scale n • z)) pole]
  simpa [Space,smul_eq_mul,inv_pow] using
    Measure.integral_comp_smul_of_nonneg (volume : Measure Space) ((cap n).indicator f) (scale n)
      (hR:=(scale_pos n).le)

lemma pull_fderiv_norm {q : WithTop ℕ∞} (hq : 1 ≤ q) (n : ℕ) (u : Space→ℝ) (hu : ContDiff ℝ q u) (x : Space) :
    ‖fderiv ℝ (fun z=>u (pull n z)) x‖=scale n*‖fderiv ℝ u (pull n x)‖ := by
  have lin : HasFDerivAt (pull n) (scale n • ContinuousLinearMap.id ℝ Space) x :=
    ((hasFDerivAt_id x).sub_const pole).const_smul (scale n)
  have der := ((hu.differentiable (ne_of_gt (lt_of_lt_of_le zero_lt_one hq))).differentiableAt (x:=pull n x)).hasFDerivAt.comp x lin
  change ‖fderiv ℝ (u ∘ pull n) x‖=_
  rw [der.fderiv,ContinuousLinearMap.comp_smul,ContinuousLinearMap.comp_id,norm_smul,
    Real.norm_eq_abs,abs_of_pos (scale_pos n)]

lemma den_scale {a : ℝ} (ha : 0≤a) (M E : ℝ) :
    den (a^3*M) (a*E)=a^3*den M E := by
  have root : Real.sqrt (a^3)=a*Real.sqrt a := by
    rw [show a^3=a^2*a by ring,Real.sqrt_mul (sq_nonneg a),Real.sqrt_sq ha]
  unfold den
  rw [Real.sqrt_mul (pow_nonneg ha 3),Real.sqrt_mul ha,root]
  calc _ = (a*(Real.sqrt a)^2*(Real.sqrt a)^2) * (Real.sqrt M*(Real.sqrt E)^3) := by ring
       _ = _ := by rw [Real.sq_sqrt ha]; ring

/-- Every admissible exterior constant controls the restriction to every rescaled tangent cap. -/
theorem cap_bound {q : WithTop ℕ∞} (hq : 1 ≤ q) {C : ℝ} (hc : C∈admissibleAt q exterior) (n : ℕ) (u : Space→ℝ)
    (hu : ContDiff ℝ q u) (compact : HasCompactSupport u) :
    (∫ y in cap n, (u y)^4) ≤ C*den (∫ y in cap n, (u y)^2) (∫ y in cap n, ‖fderiv ℝ u y‖^2) := by
  let v := fun x=>u (pull n x)
  have hv : ContDiff ℝ q v := by
    apply hu.comp
    unfold pull
    fun_prop
  have hvc : HasCompactSupport v :=
    (compact.comp_smul ((scale_pos n).ne')).comp_homeomorph (Homeomorph.subRight pole)
  have b := hc.2 v hv hvc
  let a := (scale n)⁻¹
  have ha : 0<a := inv_pos.mpr (scale_pos n)
  have fourth : (∫ x in exterior, (v x)^4)=a^3*∫ y in cap n, (u y)^4 :=
    integral_pull n (fun y=>(u y)^4)
  have mass : (∫ x in exterior, (v x)^2)=a^3*∫ y in cap n, (u y)^2 :=
    integral_pull n (fun y=>(u y)^2)
  have energy : (∫ x in exterior, ‖fderiv ℝ v x‖^2)=a*∫ y in cap n, ‖fderiv ℝ u y‖^2 := by
    change (∫ x in exterior, ‖fderiv ℝ (fun z=>u (pull n z)) x‖^2)=_
    simp_rw [pull_fderiv_norm hq n u hu,mul_pow]
    rw [integral_const_mul,integral_pull n (fun y=>‖fderiv ℝ u y‖^2),←mul_assoc]
    congr 1
    dsimp [a]
    field_simp [(scale_pos n).ne']
  rw [fourth,mass,energy,den_scale ha.le] at b
  rw [←mul_left_comm] at b
  by_contra! no
  exact (not_lt_of_ge b) (mul_lt_mul_of_pos_left no (pow_pos ha 3))

theorem admissible_cap {q : WithTop ℕ∞} (hq : 1 ≤ q) {C : ℝ} (hc : C∈admissibleAt q exterior) (n : ℕ) : C∈admissibleAt q (cap n) :=
  ⟨hc.1,cap_bound hq hc n⟩

end ExteriorOrder

namespace ExteriorRescaling
open MeasureTheory OMA.S_mo_117478

/-- A compact positive density in the half-space handles every negative lower test ratio. -/
theorem negative_test {C r : ℝ} (hC : 0 ≤ C) (hr : r < 0) :
    ∃ f m e : Space → ℝ,
      Integrable f ∧ Integrable m ∧ Integrable e ∧
      0 < den (∫ x in half, m x) (∫ x in half, e x) ∧
      (2*r)*den (∫ x in half, m x) (∫ x in half, e x) < (∫ x in half, f x) ∧
      ∀ n : ℕ, (∫ x in cap n, f x) ≤ C*den (∫ x in cap n, m x) (∫ x in cap n, e x) := by
  classical
  let p : Space := EuclideanSpace.single 0 1
  have po : p∈half := by simp [p,half]
  have op : IsOpen half := by
    apply isOpen_lt (f:=fun _:Space=> (0:ℝ)) continuous_const
    fun_prop
  obtain ⟨ε,hε,inside⟩ := Metric.isOpen_iff.mp op p po
  let S := Metric.closedBall p (ε/2)
  have sub : S⊆half := (Metric.closedBall_subset_ball (by linarith : ε/2<ε)).trans inside
  have meas : MeasurableSet S := Metric.isClosed_closedBall.measurableSet
  have fin : volume S ≠ ⊤ := (isCompact_closedBall p (ε/2)).measure_lt_top.ne
  have pos : 0 < volume S := Metric.measure_closedBall_pos volume p (by linarith : 0<ε/2)
  let m : Space→ℝ := S.indicator (fun _=>1)
  have intM : Integrable m := (integrable_indicator_iff meas).mpr (integrableOn_const fin)
  have I : 0 < ∫ x in half, m x := by
    change 0 < ∫ x in half, S.indicator (fun _=> (1:ℝ)) x
    rw [integral_indicator_const _ meas,measureReal_restrict_apply meas,Set.inter_eq_left.mpr sub,
      smul_eq_mul,mul_one]
    exact ENNReal.toReal_pos pos.ne' fin
  have dpos : 0 < den (∫ x in half, m x) (∫ x in half, m x) := by
    unfold den; positivity
  refine ⟨0,m,m,?_,intM,intM,dpos,?_,?_⟩
  · simp
  · simpa using mul_neg_of_neg_of_pos (by linarith : 2*r<0) dpos
  · intro n
    simp only [Pi.zero_apply,integral_zero]
    exact mul_nonneg hC (mul_nonneg (Real.sqrt_nonneg _) (pow_nonneg (Real.sqrt_nonneg _) 3))

end ExteriorRescaling

namespace ExteriorMedian
open Set Filter MeasureTheory
open scoped Topology
abbrev Space := EuclideanSpace ℝ (Fin 3)
def left (t : ℝ) := {x : Space | x 0 < t}
def right (t : ℝ) := {x : Space | t < x 0}

lemma coordinate : Continuous (fun x : Space => x 0) :=
  (PiLp.proj (𝕜:=ℝ) 2 (fun _ : Fin 3=>ℝ) 0).continuous

lemma null_slice (t : ℝ) : volume {x : Space | x 0=t}=0 := by
  let plane : AffineSubspace ℝ Space := ⟨{x | x 0=t}, by
    intro s a b c ha hb hc
    change a 0=t at ha
    change b 0=t at hb
    change c 0=t at hc
    change s*(a 0-b 0)+c 0=t
    rw [ha,hb,hc]; ring⟩
  apply Measure.addHaar_affineSubspace volume plane
  intro eq
  let y : Space := WithLp.toLp 2 (fun _ : Fin 3=>t+1)
  have mem : y∈plane := by rw [eq]; trivial
  change t+1=t at mem
  linarith

lemma left_measurable (t : ℝ) : MeasurableSet (left t) := measurableSet_lt coordinate.measurable measurable_const

lemma a.e_split (t : ℝ) : (left t)ᶜ =ᵐ[volume] right t := by
  have ne : ∀ᵐ x : Space, x 0 ≠ t := ae_iff.mpr (by simpa using null_slice t)
  filter_upwards [ne] with x hx
  change (¬ x 0 < t) = (t < x 0)
  exact propext ⟨fun h=>lt_of_le_of_ne (le_of_not_gt h) hx.symm,fun h=>not_lt.mpr h.le⟩

theorem split_integral {f : Space→ℝ} (hf : Integrable f) (t : ℝ) :
    (∫ x in left t,f x)+(∫ x in right t,f x)=∫ x,f x := by
  rw [← setIntegral_congr_set (f:=f) (a.e_split t)]
  exact integral_add_compl (left_measurable t) hf

theorem continuous_left_integral {f : Space→ℝ} (hf : Integrable f) :
    Continuous (fun t=>∫ x in left t,f x) := by
  classical
  simp_rw [←integral_indicator (left_measurable _)]
  apply continuous_iff_continuousAt.mpr
  intro t
  apply tendsto_integral_filter_of_dominated_convergence (fun x=>‖f x‖)
  · exact Eventually.of_forall fun z=>hf.aestronglyMeasurable.indicator (left_measurable z)
  · exact Eventually.of_forall fun z=>ae_of_all _ fun x=>by
      by_cases h : x∈left z <;> simp [Set.indicator,h]
  · exact hf.norm
  · have ne : ∀ᵐ x : Space, x 0 ≠ t := ae_iff.mpr (by simpa using null_slice t)
    filter_upwards [ne] with x hx
    apply tendsto_const_nhds.congr'
    rcases lt_or_gt_of_ne hx with less|greater
    · filter_upwards [eventually_gt_nhds less] with z hz
      simp only [Set.indicator_of_mem (show x∈left t from less),Set.indicator_of_mem (show x∈left z from hz)]
    · filter_upwards [eventually_lt_nhds greater] with z hz
      simp only [Set.indicator_of_notMem (show x∉left t from not_lt.mpr greater.le),
        Set.indicator_of_notMem (show x∉left z from not_lt.mpr hz.le)]

theorem median {f : Space→ℝ} (hf : Integrable f) (hc : HasCompactSupport f) (pos : 0 ≤ ∫ x,f x) :
    ∃ t : ℝ, (∫ x in left t,f x)=(∫ x,f x)/2 ∧ (∫ x in right t,f x)=(∫ x,f x)/2 := by
  classical
  have compact := hc.image coordinate
  obtain ⟨a,ha⟩ := compact.bddBelow
  obtain ⟨b,hb⟩ := compact.bddAbove
  let low := min a b-1
  let high := max a b+1
  have outsideLow (x : Space) (hx : x∈left low) : f x=0 := by
    by_contra bad
    have mem := subset_tsupport f (show x∈Function.support f from bad)
    have h := ha (mem_image_of_mem (fun y : Space=>y 0) mem)
    change x 0 < min a b-1 at hx
    have := min_le_left a b
    linarith
  have outsideHi (x : Space) (hx : x∈right high) : f x=0 := by
    by_contra bad
    have mem := subset_tsupport f (show x∈Function.support f from bad)
    have h := hb (mem_image_of_mem (fun y : Space=>y 0) mem)
    change max a b+1 < x 0 at hx
    have := le_max_right a b
    linarith
  have start : (∫ x in left low,f x)=0 := setIntegral_eq_zero_of_forall_eq_zero outsideLow
  have stopR : (∫ x in right high,f x)=0 := setIntegral_eq_zero_of_forall_eq_zero outsideHi
  have stop := split_integral hf high
  rw [stopR,add_zero] at stop
  have order : low≤high := by
    dsimp [low,high]
    linarith [min_le_left a b, le_max_left a b]
  have mid : (∫ x,f x)/2∈ Set.Icc (∫ x in left low,f x) (∫ x in left high,f x) := by
    rw [start,stop]; constructor <;> linarith
  obtain ⟨t,_,ht⟩ := intermediate_value_Icc order (continuous_left_integral hf).continuousOn mid
  refine ⟨t,ht,?_⟩
  have sum := split_integral hf t
  change (∫ x in left t,f x)=(∫ x,f x)/2 at ht
  linarith

end ExteriorMedian

open MeasureTheory OMA.S_mo_117478 ExteriorMedian
namespace ExteriorSharpness

/-- An energy bisection costs at most half of the whole-space denominator, irrespective
of how the plane divides the square mass. -/
theorem denominator_halves (a b e : ℝ) (ha : 0≤a) (hb : 0≤b) (_he : 0≤e) :
    2*(den a e + den b e) ≤ den (a+b) (2*e) := by
  have one := Real.sq_sqrt ha
  have two := Real.sq_sqrt hb
  have sum := Real.sq_sqrt (add_nonneg ha hb)
  have root := Real.sq_sqrt (by norm_num : (0:ℝ)≤2)
  have cs : Real.sqrt a + Real.sqrt b ≤ Real.sqrt 2 * Real.sqrt (a+b) := by
    have hs : (Real.sqrt a+Real.sqrt b)^2 ≤ (Real.sqrt 2*Real.sqrt (a+b))^2 := by
      rw [mul_pow,root,sum]
      nlinarith [sq_nonneg (Real.sqrt a-Real.sqrt b)]
    exact le_of_sq_le_sq hs (by positivity)
  have scale : (Real.sqrt 2)^3=2*Real.sqrt 2 := by
    calc _ = (Real.sqrt 2)^2 * Real.sqrt 2 := by ring
         _ = _ := by rw [root]
  unfold den
  rw [Real.sqrt_mul (by norm_num : (0:ℝ)≤2),mul_pow,scale]
  calc
    _ = (Real.sqrt a+Real.sqrt b)*(2*(Real.sqrt e)^3) := by ring
    _ ≤ (Real.sqrt 2*Real.sqrt (a+b))*(2*(Real.sqrt e)^3) :=
      mul_le_mul_of_nonneg_right cs (by positivity)
    _ = _ := by ring

/-- If a nonnegative multiple of the whole denominator is exceeded, at least
one side of an energy-bisecting plane exceeds twice that multiple. -/
theorem favorable_side (F M E : ExteriorMedian.Space→ℝ)
    (iF : Integrable F) (iM : Integrable M) (iE : Integrable E) (sE : HasCompactSupport E)
    (hm : ∀ x,0≤M x) (he : ∀ x,0≤E x) {r : ℝ} (hr : 0≤r)
    (beats : r*den (∫ x,M x) (∫ x,E x) < ∫ x,F x) :
    ∃ (t : ℝ) (positiveSide : Bool),
      let s := if positiveSide then right t else left t
      ((2*r)*den (∫ x in s,M x) (∫ x in s,E x) < ∫ x in s,F x) ∧
      (∫ x in s,E x)=(∫ x,E x)/2 := by
  have en : 0 ≤ ∫ x,E x := integral_nonneg he
  obtain ⟨t,el,er⟩ := median iE sE en
  have l := split_integral iF t
  have m := split_integral iM t
  have dl := denominator_halves (∫ x in left t,M x) (∫ x in right t,M x) ((∫ x,E x)/2)
    (integral_nonneg hm) (integral_nonneg hm) (by linarith)
  rw [m,show 2*((∫ x,E x)/2)=∫ x,E x by ring,←el] at dl
  have eqLR := er.trans el.symm
  by_cases h : (2*r)*den (∫ x in left t,M x) (∫ x in left t,E x) < ∫ x in left t,F x
  · exact ⟨t,false,h,el⟩
  · refine ⟨t,true,?_,er⟩
    change (2*r)*den (∫ x in right t,M x) (∫ x in right t,E x) < ∫ x in right t,F x
    rw [eqLR]
    linarith [mul_le_mul_of_nonneg_left dl hr]

end ExteriorSharpness

namespace ExteriorSharpness
open MeasureTheory OMA.S_mo_117478 ExteriorOrder ExteriorMedian
open scoped Topology

/-- The sharpness test obtained by bisecting gradient energy. This theorem holds for
every test-function class of differentiability order at least one. -/
theorem lower_test {q : WithTop ℕ∞} (hq : 1 ≤ q) {c C r : ℝ}
    (least : IsLeast (admissibleAt q Set.univ) c)
    (ext : C∈admissibleAt q exterior) (below : r<c) :
    ∃ f m e : OMA.S_mo_117478.Space → ℝ,
    Integrable f ∧ Integrable m ∧ Integrable e ∧
    0 < den (∫ x in half, m x) (∫ x in half, e x) ∧
    (2*r)*den (∫ x in half, m x) (∫ x in half, e x) < (∫ x in half, f x) ∧
    ∀ n : ℕ, (∫ x in cap n, f x) ≤ C*den (∫ x in cap n, m x) (∫ x in cap n, e x) := by
  by_cases hr : r<0
  · exact ExteriorRescaling.negative_test ext.1 hr
  have nonnegative := le_of_not_gt hr
  have exists_test : ∃ u : OMA.S_mo_117478.Space→ℝ, ContDiff ℝ q u ∧ HasCompactSupport u ∧
      r*den (∫ x, (u x)^2) (∫ x, ‖fderiv ℝ u x‖^2) < ∫ x, (u x)^4 := by
    by_contra! none
    have admiss : r ∈ admissibleAt q Set.univ := by
      refine ⟨nonnegative,?_⟩
      simpa only [MeasureTheory.setIntegral_univ] using none
    exact (not_le_of_gt below) (least.2 admiss)
  obtain ⟨u,hu,hc,large⟩ := exists_test
  let F := fun x=> (u x)^4
  let M := fun x=> (u x)^2
  let E := fun x=> ‖fderiv ℝ u x‖^2
  obtain ⟨iF,iM,iE⟩ := test_integrable hq u hu hc
  have sE : HasCompactSupport E := ((hc.fderiv ℝ).norm).comp_left (g:=fun t : ℝ=>t^2) (by norm_num)
  have energyPos : 0 < ∫ x,E x := by
    have en : 0 ≤ ∫ x,E x := integral_nonneg fun x=>sq_nonneg _
    by_contra! bad
    have z : (∫ x,E x)=0 := le_antisymm bad en
    have admiss := least.1.2 u hu hc
    simp only [MeasureTheory.setIntegral_univ] at admiss
    change (∫ x,F x) ≤ c*den (∫ x,M x) (∫ x,E x) at admiss
    change r*den (∫ x,M x) (∫ x,E x) < ∫ x,F x at large
    simp [z,den] at admiss large
    linarith
  obtain ⟨t,b,select,part⟩ := favorable_side F M E iF iM iE sE
    (fun x=>sq_nonneg _) (fun x=>sq_nonneg _) nonnegative large
  let s := if b then right t else left t
  change 2*r*den (∫ x in s,M x) (∫ x in s,E x) < ∫ x in s,F x at select
  change (∫ x in s,E x) = (∫ x,E x)/2 at part
  obtain ⟨v,hv,vc,v4,v2,ve⟩ := translated_test hq u hu hc t b
  change (∫ x in half,(v x)^4) = ∫ x in s,F x at v4
  change (∫ x in half,(v x)^2) = ∫ x in s,M x at v2
  change (∫ x in half,‖fderiv ℝ v x‖^2) = ∫ x in s,E x at ve
  have D : 0 ≤ den (∫ x in s,M x) (∫ x in s,E x) := by unfold den; positivity
  have mPos := square_pos_of_fourth_pos hq u hu hc s
    ((mul_nonneg (mul_nonneg (by norm_num) nonnegative) D).trans_lt select)
  have ePos : 0 < ∫ x in s,E x := by linarith
  obtain ⟨j4,j2,jE⟩ := test_integrable hq v hv vc
  refine ⟨_,_,_,j4,j2,jE,?_,?_,fun n=>cap_bound hq ext n v hv vc⟩
  · rw [v2,ve]
    unfold den
    exact mul_pos (Real.sqrt_pos.mpr mPos) (pow_pos (Real.sqrt_pos.mpr ePos) 3)
  · simpa only [v2,ve,v4] using select

end ExteriorSharpness

theorem OMA.solution : OMA.R_mo_117478_R1.H3 := by
  intro c least C ext r below
  exact ExteriorSharpness.lower_test (by simp) least ext below
