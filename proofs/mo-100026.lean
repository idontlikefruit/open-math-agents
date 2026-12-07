import OMAStatements.S_mo_100026
import Mathlib

open scoped ContDiff Manifold Topology
open Set Filter Function OnePoint
open OMA.S_mo_100026

namespace OMA_Helpers

abbrev V := Coordinates 2
abbrev P := OnePoint ℂ
abbrev A := V × P

noncomputable def turn : P → P :=
  OnePoint.rec ((0 : ℂ) : P) (fun t => if t = 0 then OnePoint.infty else ((t⁻¹ : ℂ) : P))

@[simp] theorem turn_infty : turn OnePoint.infty = ((0 : ℂ) : P) := rfl
@[simp] theorem turn_zero : turn ((0 : ℂ) : P) = OnePoint.infty := by simp [turn, OnePoint.rec]
theorem turn_coe {t : ℂ} (ht : t ≠ 0) : turn (t : P) = ((t⁻¹ : ℂ) : P) := by
  simp [turn, OnePoint.rec, ht]

theorem turn_turn (p : P) : turn (turn p) = p := by
  induction p using OnePoint.rec with
  | infty => simp
  | coe t =>
    by_cases h : t = 0
    · subst t
      simp
    · rw [turn_coe h, turn_coe (inv_ne_zero h), inv_inv]

theorem turn_cont : Continuous turn := by
  rw [OnePoint.continuous_iff]
  constructor
  · rw [turn_infty, coclosedCompact_eq_cocompact, ← Metric.cobounded_eq_cocompact]
    apply (OnePoint.continuous_coe.continuousAt.tendsto.comp tendsto_inv₀_cobounded).congr'
    have h : ({(0 : ℂ)}ᶜ : Set ℂ) ∈ Bornology.cobounded ℂ := by
      rw [Metric.cobounded_eq_cocompact]
      exact isCompact_singleton.compl_mem_cocompact
    filter_upwards [h] with t ht
    exact (turn_coe ht).symm
  · rw [continuous_iff_continuousAt]
    intro t
    by_cases h : t = 0
    · subst t
      rw [continuousAt_iff_punctured_nhds, turn_zero]
      have hh : Tendsto (fun z : ℂ => z⁻¹) (𝓝[≠] 0) (coclosedCompact ℂ) := by
        rw [coclosedCompact_eq_cocompact, ← Metric.cobounded_eq_cocompact]
        exact tendsto_inv₀_nhdsNE_zero
      apply (OnePoint.tendsto_coe_infty.comp hh).congr'
      filter_upwards [self_mem_nhdsWithin] with t ht
      exact (turn_coe ht).symm
    · have he : ∀ᶠ z : ℂ in 𝓝 t, z ∈ ({0}ᶜ : Set ℂ) :=
        isClosed_singleton.isOpen_compl.mem_nhds h
      change ContinuousAt (fun z : ℂ => turn (z : P)) t
      exact (OnePoint.continuous_coe.continuousAt.comp (continuousAt_inv₀ h)).congr
        (by filter_upwards [he] with z hz using (turn_coe hz).symm)

noncomputable def affine : P → ℂ := OnePoint.rec 0 id

@[simp] theorem affine_coe (t : ℂ) : affine (t : P) = t := rfl

theorem affine_cont {p : P} (hp : p ≠ OnePoint.infty) : ContinuousAt affine p := by
  obtain ⟨t, rfl⟩ := ne_infty_iff_exists.mp hp
  exact continuousAt_coe.mpr continuousAt_id

def swap (v : V) : V := ![v 1, v 0]

@[simp] theorem swap_zero_coord (v : V) : swap v 0 = v 1 := rfl
@[simp] theorem swap_one_coord (v : V) : swap v 1 = v 0 := rfl

@[simp] theorem swap_swap (v : V) : swap (swap v) = v := by
  ext i
  fin_cases i <;> rfl

theorem swap_cont : Continuous swap := by
  apply continuous_pi
  intro i
  fin_cases i
  · exact continuous_apply 1
  · exact continuous_apply 0

noncomputable def flip (p : A) : A := (swap p.1, turn p.2)

@[simp] theorem flip_flip (p : A) : flip (flip p) = p := by
  simp [flip, turn_turn]

theorem flip_cont : Continuous flip :=
  (swap_cont.comp continuous_fst).prodMk (turn_cont.comp continuous_snd)

def incidence (p : A) : Prop :=
  OnePoint.rec (p.1 0 = 0) (fun t => p.1 1 = p.1 0 * t) p.2

@[simp] theorem inc_infty (v : V) : incidence (v, OnePoint.infty) ↔ v 0 = 0 := Iff.rfl
@[simp] theorem inc_coe (v : V) (t : ℂ) : incidence (v, (t : P)) ↔ v 1 = v 0 * t := Iff.rfl

theorem inc_flip (p : A) : incidence (flip p) ↔ incidence p := by
  obtain ⟨v, t⟩ := p
  induction t using OnePoint.rec with
  | infty => simp [flip]
  | coe t =>
    by_cases ht : t = 0
    · subst t
      simp [flip]
    · simp only [flip, turn_coe ht, inc_coe, swap_zero_coord, swap_one_coord,
        ← div_eq_mul_inv]
      exact eq_comm.trans (div_eq_iff ht)

theorem incidence_closed : IsClosed {p : A | incidence p} := by
  rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
  have near (p : A) (hp : ¬ incidence p) (h : p.2 ≠ OnePoint.infty) :
      ∀ᶠ z in 𝓝 p, ¬ incidence z := by
    have hu : ∀ᶠ z : A in 𝓝 p, z.2 ≠ OnePoint.infty :=
      continuous_snd.continuousAt.preimage_mem_nhds (isClosed_infty.isOpen_compl.mem_nhds h)
    have eq (z : A) (hz : z.2 ≠ OnePoint.infty) :
        incidence z ↔ z.1 1 = z.1 0 * affine z.2 := by
      obtain ⟨v, t⟩ := z
      obtain ⟨t, rfl⟩ := ne_infty_iff_exists.mp hz
      simp
    have hc (i : Fin 2) : Continuous (fun z : A => z.1 i) :=
      (continuous_apply i).comp continuous_fst
    have hd := ((hc 1).continuousAt.ne_iff_eventually_ne
      ((hc 0).continuousAt.mul ((affine_cont h).comp continuous_snd.continuousAt))).mp
      (mt (eq p h).mpr hp)
    filter_upwards [hu, hd] with z hz hh
    exact mt (eq z hz).mp hh
  intro p hp
  change ¬ incidence p at hp
  by_cases h : p.2 = OnePoint.infty
  · have hh : (flip p).2 ≠ OnePoint.infty := by simp [flip, h]
    have he := flip_cont.continuousAt.preimage_mem_nhds
      (near (flip p) (mt (inc_flip p).mp hp) hh)
    filter_upwards [he] with z hz
    exact mt (inc_flip z).mpr hz
  · exact near p hp h

abbrev X := {p : A // incidence p}

def blow (x : X) : V := x.val.1

theorem blow_cont : Continuous blow := continuous_fst.comp continuous_subtype_val

theorem blow_proper : IsProperMap blow :=
  isProperMap_fst_of_compactSpace.restrict incidence_closed

noncomputable def flipX (x : X) : X := ⟨flip x.val, (inc_flip x.val).mpr x.property⟩

@[simp] theorem flipX_flipX (x : X) : flipX (flipX x) = x := Subtype.ext (flip_flip x.val)

theorem flipX_cont : Continuous flipX :=
  (flip_cont.comp continuous_subtype_val).subtype_mk _

noncomputable def orient (b : Bool) (x : X) : X := if b then flipX x else x

@[simp] theorem orient_orient (b : Bool) (x : X) : orient b (orient b x) = x := by
  cases b <;> simp [orient]

theorem orient_cont (b : Bool) : Continuous (orient b) := by
  cases b
  · exact continuous_id
  · exact flipX_cont

def poly (v : V) : V := ![v 0, v 0 * v 1]

@[simp] theorem poly_zero_coord (v : V) : poly v 0 = v 0 := rfl
@[simp] theorem poly_one_coord (v : V) : poly v 1 = v 0 * v 1 := rfl

def param (v : V) : X := ⟨(poly v, (v 1 : P)), by simp⟩

theorem param_cont : Continuous param := by
  apply Continuous.subtype_mk
  apply Continuous.prodMk
  · apply continuous_pi
    intro i
    fin_cases i
    · exact continuous_apply 0
    · exact (continuous_apply 0).mul (continuous_apply 1)
  · exact OnePoint.continuous_coe.comp (continuous_apply 1)

noncomputable def coord (x : X) : V := ![blow x 0, affine x.val.2]

@[simp] theorem coord_param (v : V) : coord (param v) = v := by
  ext i
  fin_cases i <;> rfl

theorem param_coord (x : X) (h : x.val.2 ≠ OnePoint.infty) : param (coord x) = x := by
  obtain ⟨⟨v, p⟩, hx⟩ := x
  obtain ⟨t, rfl⟩ := ne_infty_iff_exists.mp h
  have hh := (inc_coe v t).mp hx
  apply Subtype.ext
  apply Prod.ext
  · ext i
    fin_cases i
    · rfl
    · exact hh.symm
  · rfl

noncomputable def patch (b : Bool) : OpenPartialHomeomorph X V where
  toPartialEquiv :=
    { toFun := coord ∘ orient b
      invFun := orient b ∘ param
      source := {x | (orient b x).val.2 ≠ OnePoint.infty}
      target := univ
      map_source' := fun _ _ => mem_univ _
      map_target' := by intro v hv; simp [param]
      left_inv' := by intro x h; exact (congrArg (orient b) (param_coord _ h)).trans (orient_orient b x)
      right_inv' := by intro v hv; simp }
  open_source := isClosed_infty.isOpen_compl.preimage
    (continuous_snd.comp (continuous_subtype_val.comp (orient_cont b)))
  open_target := isOpen_univ
  continuousOn_toFun := by
    intro x hx
    apply ContinuousAt.continuousWithinAt
    apply continuousAt_pi.mpr
    intro i
    fin_cases i
    · exact ((continuous_apply 0).comp (blow_cont.comp (orient_cont b))).continuousAt
    · change ContinuousAt (fun z : X => affine (orient b z).val.2) x
      have hc : Continuous (fun z : X => (orient b z).val.2) :=
        continuous_snd.comp (continuous_subtype_val.comp (orient_cont b))
      exact ContinuousAt.comp' (affine_cont (p := (orient b x).val.2) hx) hc.continuousAt
  continuousOn_invFun := ((orient_cont b).comp param_cont).continuousOn

noncomputable def side (x : X) : Bool := by
  classical
  exact if x.val.2 = OnePoint.infty then true else false

noncomputable instance : ChartedSpace V X where
  atlas := range patch
  chartAt x := patch (side x)
  mem_chart_source x := by
    by_cases h : x.val.2 = OnePoint.infty <;> simp [patch, side, orient, flipX, flip, h]
  chart_mem_atlas x := mem_range_self _

theorem patch_at (x : X) : chartAt V x = patch (side x) := rfl

theorem patch_inv (b : Bool) (v : V) : (patch b).symm v = orient b (param v) := rfl

theorem side_center (b : Bool) : side ((patch b).symm 0) = b := by
  cases b <;> simp [patch_inv, side, orient, flipX, flip, param]

instance : SecondCountableTopology X := by
  refine ChartedSpace.secondCountable_of_countable_cover (H := V)
    (s := range (fun b => (patch b).symm 0)) (eq_univ_of_forall fun x => ?_) (countable_range _)
  have hx := mem_chart_source V x
  rw [patch_at] at hx
  refine mem_iUnion.mpr ⟨(patch (side x)).symm 0, mem_iUnion.mpr ⟨mem_range_self _, ?_⟩⟩
  simpa only [patch_at, side_center] using hx

theorem patch_apply (b : Bool) (x : X) : patch b x = coord (orient b x) := rfl

theorem patch_target (b : Bool) : (patch b).target = univ := rfl

noncomputable def transition (v : V) : V := ![v 0 * v 1, (v 1)⁻¹]

theorem transition_contDiff {v : V} (hv : v 1 ≠ 0) : ContDiffAt ℂ ω transition v := by
  apply contDiffAt_pi.mpr
  intro i
  fin_cases i
  · change ContDiffAt ℂ ω (fun w : V => w 0 * w 1) v
    fun_prop
  · change ContDiffAt ℂ ω (fun w : V => (w 1)⁻¹) v
    have h : ContDiffAt ℂ ω (fun w : V => w 1) v := by fun_prop
    exact h.inv hv

theorem cross_formula (b : Bool) {v : V}
    (hv : v ∈ ((patch b).symm.trans (patch (!b))).source) :
    v 1 ≠ 0 ∧ patch (!b) ((patch b).symm v) = transition v := by
  have he (z : X) : orient (!b) (orient b z) = flipX z := by
    cases b <;> rfl
  have hs : (flipX (param v)).val.2 ≠ OnePoint.infty := by
    rw [OpenPartialHomeomorph.trans_source] at hv
    have hh := hv.2
    change (orient (!b) ((patch b).symm v)).val.2 ≠ OnePoint.infty at hh
    rwa [patch_inv, he] at hh
  have hn : v 1 ≠ 0 := by
    intro hz
    exact hs (by simp [flipX, flip, param, hz])
  refine ⟨hn, ?_⟩
  rw [patch_inv, patch_apply, he]
  change ![poly v 1, affine (turn (v 1 : P))] = transition v
  rw [turn_coe hn]
  rfl

instance : IsManifold 𝓘(ℂ, V) ω X := by
  apply isManifold_of_contDiffOn
  rintro _ _ ⟨b, rfl⟩ ⟨c, rfl⟩
  simp only [mfld_simps]
  by_cases h : c = b
  · subst c
    apply contDiff_id.contDiffOn.congr
    intro v hv
    exact (patch b).right_inv (by rw [patch_target]; trivial)
  · have hc : c = !b := by cases b <;> cases c <;> simp_all
    subst c
    intro v hv
    have he : ContDiffOn ℂ ω transition (((patch b).symm.trans (patch (!b))).source) :=
      fun w hw => (transition_contDiff (cross_formula b hw).1).contDiffWithinAt
    exact (he.congr (fun w hw => (cross_formula b hw).2)) v hv

def modelBlow (b : Bool) (v : V) : V := if b then swap (poly v) else poly v

theorem blow_patch_inv (b : Bool) (v : V) :
    blow ((patch b).symm v) = modelBlow b v := by
  cases b <;> rfl

theorem chart_comp (x : X) {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (g : X → E) :
    extChartAt 𝓘(ℂ, E) (g x) ∘ g ∘ (extChartAt 𝓘(ℂ, V) x).symm =
      g ∘ (patch (side x)).symm := by
  simp only [mfld_simps, patch_at, chartAt_self_eq, id_comp]

theorem analytic_from_model (x : X) {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {g : X → E} (hc : ContinuousAt g x)
    (hg : ContDiffAt ℂ ω (g ∘ (patch (side x)).symm) (patch (side x) x)) :
    ContMDiffAt 𝓘(ℂ, V) 𝓘(ℂ, E) ω g x := by
  rw [contMDiffAt_iff, chart_comp]
  refine ⟨hc, ?_⟩
  simpa only [mfld_simps, patch_at] using hg.contDiffWithinAt (s := (univ : Set V))

theorem deriv_from_model (x : X) {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {g : X → E} {D : V →L[ℂ] E} (hc : ContinuousAt g x)
    (hg : HasFDerivAt (g ∘ (patch (side x)).symm) D (patch (side x) x)) :
    mfderiv 𝓘(ℂ, V) 𝓘(ℂ, E) g x = D := by
  apply HasMFDerivAt.mfderiv
  refine ⟨hc, ?_⟩
  rw [writtenInExtChartAt, chart_comp]
  simp only [mfld_simps, patch_at]
  change HasFDerivWithinAt (g ∘ (patch (side x)).symm) D univ (patch (side x) x)
  exact hg.hasFDerivWithinAt

theorem modelBlow_analytic (b : Bool) : ContDiff ℂ ω (modelBlow b) := by
  apply contDiff_pi.mpr
  intro i
  cases b <;> fin_cases i
  · change ContDiff ℂ ω (fun w : V => w 0)
    fun_prop
  · change ContDiff ℂ ω (fun w : V => w 0 * w 1)
    fun_prop
  · change ContDiff ℂ ω (fun w : V => w 0 * w 1)
    fun_prop
  · change ContDiff ℂ ω (fun w : V => w 0)
    fun_prop

theorem blow_analytic : ContMDiff 𝓘(ℂ, V) 𝓘(ℂ, V) ω blow := by
  intro x
  apply analytic_from_model x blow_cont.continuousAt
  have he : blow ∘ (patch (side x)).symm = modelBlow (side x) :=
    funext (blow_patch_inv (side x))
  rw [he]
  exact (modelBlow_analytic _).contDiffAt

noncomputable def proj (i : Fin 2) : V →L[ℂ] ℂ := ContinuousLinearMap.proj i

noncomputable def modelDeriv (b : Bool) (v : V) : V →L[ℂ] V :=
  let d := v 0 • proj 1 + v 1 • proj 0
  ContinuousLinearMap.pi (if b then ![d, proj 0] else ![proj 0, d])

theorem modelBlow_deriv (b : Bool) (v : V) :
    HasFDerivAt (modelBlow b) (modelDeriv b v) v := by
  have hh : HasFDerivAt (fun w : V => w 0 * w 1)
      (v 0 • proj 1 + v 1 • proj 0) v :=
    (proj 0).hasFDerivAt.mul (proj 1).hasFDerivAt
  apply hasFDerivAt_pi'.mpr
  intro i
  cases b <;> fin_cases i
  · exact (proj 0).hasFDerivAt
  · exact hh
  · exact hh
  · exact (proj 0).hasFDerivAt

theorem modelDeriv_surj (b : Bool) {v : V} (hv : v 0 ≠ 0) :
    Surjective (modelDeriv b v) := by
  have h (a c : ℂ) : v 0 * ((c - v 1 * a) / v 0) + v 1 * a = c := by
    field_simp
    ring
  intro w
  cases b
  · refine ⟨![w 0, (w 1 - v 1 * w 0) / v 0], ?_⟩
    ext i
    fin_cases i
    · rfl
    · exact h (w 0) (w 1)
  · refine ⟨![w 1, (w 0 - v 1 * w 1) / v 0], ?_⟩
    ext i
    fin_cases i
    · exact h (w 1) (w 0)
    · rfl

theorem blow_regular (x : X) (hx : blow x ≠ 0) :
    Surjective (mfderiv 𝓘(ℂ, V) 𝓘(ℂ, V) blow x) := by
  let b := side x
  let v := patch b x
  have hs : (patch b).symm v = x := (patch b).left_inv (mem_chart_source V x)
  have he : blow ∘ (patch b).symm = modelBlow b := funext (blow_patch_inv b)
  have hv : v 0 ≠ 0 := by
    intro hv
    apply hx
    rw [← hs, blow_patch_inv]
    cases b <;> ext i <;> fin_cases i <;> simp [modelBlow, hv]
  have hd : HasFDerivAt (blow ∘ (patch b).symm) (modelDeriv b v) v :=
    he ▸ modelBlow_deriv b v
  rw [deriv_from_model x blow_cont.continuousAt hd]
  exact modelDeriv_surj b hv

theorem patch_model_comp (x : X) {E : Type} (h : V → E) :
    (h ∘ patch (side x)) ∘ (patch (side x)).symm = h := by
  funext v
  change h (patch (side x) ((patch (side x)).symm v)) = h v
  rw [(patch (side x)).right_inv (by rw [patch_target]; trivial)]

theorem analytic_on_patch (x : X) {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {h : V → E} (hh : ContDiff ℂ ω h) :
    ContMDiffAt 𝓘(ℂ, V) 𝓘(ℂ, E) ω (h ∘ patch (side x)) x := by
  have hc := (patch (side x)).continuousOn.continuousAt
    ((patch (side x)).open_source.mem_nhds (mem_chart_source V x))
  apply analytic_from_model x (hh.continuous.continuousAt.comp hc)
  rw [patch_model_comp]
  exact hh.contDiffAt

theorem fiber_eq (x z : X) :
    fiberEquations (n := 2) blow x z = blow z - blow x := rfl

theorem germs_self (x : X) (g : X → V) :
    germsGeneratedBy (m := 2) x g g := by
  classical
  intro i
  refine ⟨fun j _ => if j = i then 1 else 0, fun _ => contMDiffAt_const, ?_⟩
  exact Eventually.of_forall fun z => by simp [ite_mul]

theorem reduced_nonzero (x : X) (hx : blow x ≠ 0) :
    smoothReducedFiberAt (m := 2) (n := 2) blow x := by
  let g : X → V := fun z => blow z - blow x
  have he : g = fiberEquations (n := 2) blow x := funext (fun z => (fiber_eq x z).symm)
  refine ⟨2, g, sub_self _, (blow_analytic.contMDiffAt).sub contMDiffAt_const, ?_, ?_, ?_⟩
  · let b := side x
    let v := patch b x
    have hg : g ∘ (patch b).symm = fun w => modelBlow b w - blow x :=
      funext (fun w => congrArg (fun y : V => y - blow x) (blow_patch_inv b w))
    have hf : blow ∘ (patch b).symm = modelBlow b :=
      funext (blow_patch_inv b)
    have hdg : HasFDerivAt (g ∘ (patch b).symm) (modelDeriv b v) v :=
      hg ▸ (modelBlow_deriv b v).sub_const (blow x)
    have hdf : HasFDerivAt (blow ∘ (patch b).symm) (modelDeriv b v) v :=
      hf ▸ modelBlow_deriv b v
    rw [deriv_from_model (g := g) x (blow_cont.continuousAt.sub continuousAt_const) hdg,
      ← deriv_from_model x blow_cont.continuousAt hdf]
    exact blow_regular x hx
  · rw [he]
    exact germs_self _ _
  · rw [he]
    exact germs_self _ _

def firstIndex (b : Bool) : Fin 2 := if b then 1 else 0

theorem model_first (b : Bool) (v : V) : modelBlow b v (firstIndex b) = v 0 := by
  cases b <;> rfl

theorem model_factor (b : Bool) (v : V) (i : Fin 2) :
    modelBlow b v i = (if i = firstIndex b then 1 else v 1) * v 0 := by
  cases b <;> fin_cases i
  · change v 0 = (if (0 : Fin 2) = 0 then 1 else v 1) * v 0
    simp
  · change v 0 * v 1 = (if (1 : Fin 2) = 0 then 1 else v 1) * v 0
    simp [mul_comm]
  · change v 0 * v 1 = (if (0 : Fin 2) = 1 then 1 else v 1) * v 0
    simp [mul_comm]
  · change v 0 = (if (1 : Fin 2) = 1 then 1 else v 1) * v 0
    simp

theorem blow_on_patch {b : Bool} {z : X} (hz : z ∈ (patch b).source) :
    blow z = modelBlow b (patch b z) := by
  rw [← blow_patch_inv, (patch b).left_inv hz]

theorem reduced_zero (x : X) (hx : blow x = 0) :
    smoothReducedFiberAt (m := 2) (n := 2) blow x := by
  classical
  let b := side x
  let L : V →L[ℂ] Coordinates 1 := ContinuousLinearMap.pi (fun _ => proj 0)
  let g : X → Coordinates 1 := L ∘ patch b
  have hL (v : V) (i : Fin 1) : L v i = v 0 := rfl
  have hs : (patch b).source ∈ 𝓝 x :=
    (patch b).open_source.mem_nhds (mem_chart_source V x)
  have he (z : X) : fiberEquations (n := 2) blow x z = blow z := by
    simp only [fiber_eq, hx, sub_zero]
  have hg : ContMDiffAt 𝓘(ℂ, V) 𝓘(ℂ, Coordinates 1) ω g x :=
    analytic_on_patch x L.contDiff
  refine ⟨1, g, ?_, hg, ?_, ?_, ?_⟩
  · ext i
    change patch b x 0 = 0
    rw [← model_first b (patch b x), ← blow_on_patch (mem_chart_source V x), hx]
    rfl
  · have hd : HasFDerivAt (g ∘ (patch b).symm) L (patch b x) := by
      change HasFDerivAt ((L ∘ patch b) ∘ (patch b).symm) L (patch b x)
      rw [patch_model_comp x (L : V → Coordinates 1)]
      exact L.hasFDerivAt
    rw [deriv_from_model x hg.continuousAt hd]
    intro w
    refine ⟨![w 0, 0], ?_⟩
    change (L ![w 0, 0] : Coordinates 1) = w
    ext i
    fin_cases i
    rfl
  · intro i
    refine ⟨fun j _ => if j = firstIndex b then 1 else 0, fun _ => contMDiffAt_const, ?_⟩
    filter_upwards [hs] with z hz
    change patch b z 0 = ∑ j : Fin 2,
      (if j = firstIndex b then 1 else 0) * fiberEquations (n := 2) blow x z j
    simp only [he, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    rw [blow_on_patch hz, model_first]
  · intro i
    let h : V → ℂ := fun v => if i = firstIndex b then 1 else v 1
    have hh : ContDiff ℂ ω h := by
      by_cases hi : i = firstIndex b
      · simpa only [h, hi, if_true] using (contDiff_const (c := (1 : ℂ)) :
          ContDiff ℂ ω (fun _ : V => (1 : ℂ)))
      · simp only [h, hi, if_false]
        fun_prop
    refine ⟨fun _ => h ∘ patch b, fun _ => analytic_on_patch x hh, ?_⟩
    filter_upwards [hs] with z hz
    simp only [he, Fin.sum_univ_one, Function.comp_apply, g, hL, h]
    rw [blow_on_patch hz, model_factor]

theorem zero_inc (p : P) : incidence (0, p) := by
  induction p using OnePoint.rec <;> simp

def zeroPoint (p : P) : X := ⟨(0, p), zero_inc p⟩

theorem zeroPoint_cont : Continuous zeroPoint :=
  (continuous_const.prodMk continuous_id).subtype_mk _

theorem fiber_zero_range : blow ⁻¹' ({0} : Set V) = range zeroPoint := by
  ext x
  constructor
  · intro hx
    refine ⟨x.val.2, Subtype.ext (Prod.ext ?_ rfl)⟩
    exact (show blow x = 0 from hx).symm
  · rintro ⟨p, rfl⟩
    rfl

theorem nonzero_fiber (y : V) (hy : y ≠ 0) :
    ∃ a : X, blow ⁻¹' ({y} : Set V) = {a} := by
  have hspec (t : P) : incidence (y, t) ↔
      t = (if y 0 = 0 then OnePoint.infty else ((y 1 / y 0 : ℂ) : P)) := by
    classical
    by_cases h : y 0 = 0
    · have h₁ : y 1 ≠ 0 := by
        intro h₁
        apply hy
        ext i
        fin_cases i
        · exact h
        · exact h₁
      induction t using OnePoint.rec <;> simp [h, h₁]
    · induction t using OnePoint.rec with
      | infty => simp [h]
      | coe t =>
        simp only [h, if_false, inc_coe, OnePoint.coe_eq_coe]
        rw [eq_div_iff h, mul_comm t, eq_comm]
  classical
  let t : P := if y 0 = 0 then OnePoint.infty else ((y 1 / y 0 : ℂ) : P)
  let a : X := ⟨(y, t), (hspec _).mpr rfl⟩
  refine ⟨a, ?_⟩
  ext x
  constructor
  · intro hx
    have h : x.val.1 = y := hx
    have ht : incidence (y, x.val.2) := h ▸ x.property
    exact mem_singleton_iff.mpr (Subtype.ext (Prod.ext h ((hspec _).mp ht)))
  · intro hx
    rw [mem_singleton_iff.mp hx]
    rfl

theorem blow_surj : Surjective blow := by
  intro y
  by_cases hy : y = 0
  · subst y
    exact ⟨zeroPoint OnePoint.infty, rfl⟩
  · obtain ⟨a, ha⟩ := nonzero_fiber y hy
    refine ⟨a, ?_⟩
    exact (ha.symm ▸ (show a ∈ ({a} : Set X) from mem_singleton a) :
      a ∈ blow ⁻¹' ({y} : Set V))

theorem blow_connected (y : V) : IsConnected (blow ⁻¹' ({y} : Set V)) := by
  by_cases hy : y = 0
  · subst y
    rw [fiber_zero_range]
    exact isConnected_range zeroPoint_cont
  · obtain ⟨a, ha⟩ := nonzero_fiber y hy
    rw [ha]
    exact isConnected_singleton

def regularValue : V := ![1, 0]

theorem regularValue_ne : regularValue ≠ 0 := by
  intro h
  have hh : (1 : ℂ) = 0 := congrFun h 0
  exact one_ne_zero hh

theorem fibers_distinct :
    ¬ Nonempty ({x : X // blow x = 0} ≃ₜ {x : X // blow x = regularValue}) := by
  rintro ⟨e⟩
  obtain ⟨a, ha⟩ := nonzero_fiber regularValue regularValue_ne
  have eq (z : {x : X // blow x = regularValue}) : z.val = a :=
    mem_singleton_iff.mp (ha ▸ (show z.val ∈ blow ⁻¹' ({regularValue} : Set V) from z.property))
  let p : {x : X // blow x = 0} := ⟨zeroPoint OnePoint.infty, rfl⟩
  let q : {x : X // blow x = 0} := ⟨zeroPoint ((0 : ℂ) : P), rfl⟩
  have hpq : e p = e q := Subtype.ext ((eq (e p)).trans (eq (e q)).symm)
  exact infty_ne_coe 0 (congrArg (fun z : {x : X // blow x = 0} => z.val.val.2)
    (e.injective hpq))

end OMA_Helpers

open OMA_Helpers in
theorem OMA.solution : type_of% @OMA.S_mo_100026.main := by
  refine ⟨2, 2, X, V, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, blow, blow_analytic, blow_proper, blow_surj, ?_, ?_, ?_⟩
  · intro y
    exact ⟨blow_proper.isCompact_preimage isCompact_singleton, blow_connected y⟩
  · intro x
    by_cases hx : blow x = 0
    · exact reduced_zero x hx
    · exact reduced_nonzero x hx
  · exact ⟨0, regularValue, fun x hx => blow_regular x (hx ▸ regularValue_ne), fibers_distinct⟩
