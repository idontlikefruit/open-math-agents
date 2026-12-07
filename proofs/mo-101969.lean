import OMAStatements.S_mo_101969
import Mathlib

namespace OMA.P_mo_101969

open Filter MeasureTheory Set Topology
open scoped BigOperators Convolution ENNReal NNReal

/-! ### Part 1: The commutative Banach algebra L^1(ℝ, ℂ) and its L^1-unitization -/

/-- Wrapper for L^1(ℝ, ℂ) with convolution multiplication. -/
structure L1Conv where
  val : Lp ℂ 1 (volume : Measure ℝ)

namespace L1Conv

lemma ext {f g : L1Conv} (h : f.val = g.val) : f = g := by
  cases f; cases g; congr

noncomputable def toLpEquiv : L1Conv ≃ Lp ℂ 1 (volume : Measure ℝ) where
  toFun := L1Conv.val
  invFun := L1Conv.mk
  left_inv _ := rfl
  right_inv _ := rfl

noncomputable instance : AddCommGroup L1Conv :=
  toLpEquiv.addCommGroup

noncomputable instance : NormedAddCommGroup L1Conv :=
  NormedAddCommGroup.induced L1Conv (Lp ℂ 1 (volume : Measure ℝ))
    (AddEquiv.mk toLpEquiv (fun _ _ => rfl)) toLpEquiv.injective

noncomputable instance : Module ℂ L1Conv :=
  toLpEquiv.module ℂ

noncomputable instance : NormedSpace ℂ L1Conv where
  norm_smul_le c f := by
    change ‖c • f.val‖ ≤ ‖c‖ * ‖f.val‖
    exact norm_smul_le c f.val

noncomputable def toLpUniformEquiv : L1Conv ≃ᵤ Lp ℂ 1 (volume : Measure ℝ) where
  toEquiv := toLpEquiv
  uniformContinuous_toFun := Isometry.uniformContinuous (fun _ _ => rfl)
  uniformContinuous_invFun := Isometry.uniformContinuous (fun _ _ => rfl)

instance : CompleteSpace L1Conv :=
  (completeSpace_congr toLpUniformEquiv.isUniformEmbedding).mpr inferInstance

@[simp] lemma val_zero : (0 : L1Conv).val = 0 := rfl
@[simp] lemma val_add (f g : L1Conv) : (f + g).val = f.val + g.val := rfl
@[simp] lemma val_sub (f g : L1Conv) : (f - g).val = f.val - g.val := rfl
@[simp] lemma val_neg (f : L1Conv) : (-f).val = -f.val := rfl
@[simp] lemma val_smul (c : ℂ) (f : L1Conv) : (c • f).val = c • f.val := rfl
@[simp] lemma norm_def (f : L1Conv) : ‖f‖ = ‖f.val‖ := rfl

lemma integrable_val (f : L1Conv) : Integrable (f.val : ℝ → ℂ) :=
  L1.integrable_coeFn f.val

lemma norm_eq_integral (f : L1Conv) : ‖f‖ = ∫ x : ℝ, ‖(f.val : ℝ → ℂ) x‖ :=
  L1.norm_eq_integral_norm f.val

/-- Embed an integrable function into `L1Conv`. -/
noncomputable def ofIntegrable {f : ℝ → ℂ} (hf : Integrable f) : L1Conv :=
  ⟨(memLp_one_iff_integrable.mpr hf).toLp f⟩

lemma coeFn_ofIntegrable {f : ℝ → ℂ} (hf : Integrable f) :
    ((ofIntegrable hf).val : ℝ → ℂ) =ᵐ[volume] f :=
  MemLp.coeFn_toLp (memLp_one_iff_integrable.mpr hf)

lemma norm_ofIntegrable {f : ℝ → ℂ} (hf : Integrable f) :
    ‖ofIntegrable hf‖ = ∫ x : ℝ, ‖f x‖ := by
  rw [norm_eq_integral]
  exact integral_congr_ae ((coeFn_ofIntegrable hf).mono fun x hx => by simp [hx])

lemma ofIntegrable_eq_of_ae {f g : ℝ → ℂ} (hf : Integrable f) (hg : Integrable g)
    (h : f =ᵐ[volume] g) : ofIntegrable hf = ofIntegrable hg := by
  apply ext; apply Lp.ext
  exact (coeFn_ofIntegrable hf).trans (h.trans (coeFn_ofIntegrable hg).symm)

lemma ofIntegrable_val (f : L1Conv) : ofIntegrable (integrable_val f) = f := by
  apply ext; apply Lp.ext
  exact coeFn_ofIntegrable (integrable_val f)

lemma ofIntegrable_add {f g : ℝ → ℂ} (hf : Integrable f) (hg : Integrable g) :
    ofIntegrable (hf.add hg) = ofIntegrable hf + ofIntegrable hg := by
  apply ext; apply Lp.ext
  rw [val_add]
  filter_upwards [coeFn_ofIntegrable (hf.add hg),
    Lp.coeFn_add (ofIntegrable hf).val (ofIntegrable hg).val,
    coeFn_ofIntegrable hf, coeFn_ofIntegrable hg] with x h1 h2 h3 h4
  simp only [Pi.add_apply] at h1 h2
  rw [h1, h2, h3, h4]

lemma ofIntegrable_smul (c : ℂ) {f : ℝ → ℂ} (hf : Integrable f) :
    ofIntegrable (hf.const_mul c) = c • ofIntegrable hf := by
  apply ext; apply Lp.ext
  rw [val_smul]
  filter_upwards [coeFn_ofIntegrable (hf.const_mul c),
    Lp.coeFn_smul c (ofIntegrable hf).val, coeFn_ofIntegrable hf] with x h1 h2 h3
  simp only [Pi.smul_apply, smul_eq_mul] at h2
  rw [h1, h2, h3]

lemma ofIntegrable_zero : ofIntegrable (integrable_zero ℝ ℂ volume) = 0 := by
  apply ext; apply Lp.ext
  rw [val_zero]
  filter_upwards [coeFn_ofIntegrable (integrable_zero ℝ ℂ volume),
    Lp.coeFn_zero ℂ 1 (volume : Measure ℝ)] with x h1 h2
  rw [h1, h2]

/-- Convolution multiplication on `L1Conv`. -/
noncomputable def mul (f g : L1Conv) : L1Conv :=
  ofIntegrable ((integrable_val f).integrable_convolution
    (ContinuousLinearMap.mul ℝ ℂ) (integrable_val g))

noncomputable instance : Mul L1Conv := ⟨mul⟩

lemma coeFn_mul (f g : L1Conv) :
    ((f * g).val : ℝ → ℂ) =ᵐ[volume]
      fun x => ∫ t : ℝ, (f.val : ℝ → ℂ) t * (g.val : ℝ → ℂ) (x - t) := by
  change ((mul f g).val : ℝ → ℂ) =ᵐ[volume] _
  filter_upwards [coeFn_ofIntegrable ((integrable_val f).integrable_convolution
    (ContinuousLinearMap.mul ℝ ℂ) (integrable_val g))] with x hx
  exact hx

lemma coeFn_mul_swap (f g : L1Conv) :
    ((f * g).val : ℝ → ℂ) =ᵐ[volume]
      fun x => ∫ t : ℝ, (f.val : ℝ → ℂ) (x - t) * (g.val : ℝ → ℂ) t := by
  filter_upwards [coeFn_mul f g] with x hx
  rw [hx]
  exact convolution_mul_swap (f := (f.val : ℝ → ℂ)) (g := (g.val : ℝ → ℂ)) (μ := volume) (x := x)

lemma norm_mul_le' (f g : L1Conv) : ‖f * g‖ ≤ ‖f‖ * ‖g‖ := by
  have hf := integrable_val f
  have hg := integrable_val g
  rw [norm_eq_integral, norm_eq_integral, norm_eq_integral]
  have h1 : (∫ x : ℝ, ‖((f * g).val : ℝ → ℂ) x‖) =
      ∫ x : ℝ, ‖∫ t : ℝ, (f.val : ℝ → ℂ) t * (g.val : ℝ → ℂ) (x - t)‖ := by
    refine integral_congr_ae ?_
    filter_upwards [coeFn_mul f g] with x hx
    simp only [hx]
  rw [h1]
  have hint : Integrable (fun p : ℝ × ℝ => ‖(f.val : ℝ → ℂ) p.2‖ * ‖(g.val : ℝ → ℂ) (p.1 - p.2)‖)
      (volume.prod volume) :=
    hf.norm.convolution_integrand (ContinuousLinearMap.mul ℝ ℝ) hg.norm
  have hle : ∀ x : ℝ, ‖∫ t : ℝ, (f.val : ℝ → ℂ) t * (g.val : ℝ → ℂ) (x - t)‖ ≤
      ∫ t : ℝ, ‖(f.val : ℝ → ℂ) t‖ * ‖(g.val : ℝ → ℂ) (x - t)‖ := by
    intro x
    calc ‖∫ t : ℝ, (f.val : ℝ → ℂ) t * (g.val : ℝ → ℂ) (x - t)‖
        ≤ ∫ t : ℝ, ‖(f.val : ℝ → ℂ) t * (g.val : ℝ → ℂ) (x - t)‖ := norm_integral_le_integral_norm _
      _ = ∫ t : ℝ, ‖(f.val : ℝ → ℂ) t‖ * ‖(g.val : ℝ → ℂ) (x - t)‖ := by
          simp_rw [norm_mul]
  have hint_lhs : Integrable (fun x => ‖∫ t : ℝ, (f.val : ℝ → ℂ) t * (g.val : ℝ → ℂ) (x - t)‖) :=
    (hf.integrable_convolution (ContinuousLinearMap.mul ℝ ℂ) hg).norm
  calc ∫ x : ℝ, ‖∫ t : ℝ, (f.val : ℝ → ℂ) t * (g.val : ℝ → ℂ) (x - t)‖
      ≤ ∫ x : ℝ, ∫ t : ℝ, ‖(f.val : ℝ → ℂ) t‖ * ‖(g.val : ℝ → ℂ) (x - t)‖ :=
        integral_mono hint_lhs hint.integral_prod_left hle
    _ = ∫ t : ℝ, ∫ x : ℝ, ‖(f.val : ℝ → ℂ) t‖ * ‖(g.val : ℝ → ℂ) (x - t)‖ :=
        integral_integral_swap hint
    _ = ∫ t : ℝ, ‖(f.val : ℝ → ℂ) t‖ * ∫ x : ℝ, ‖(g.val : ℝ → ℂ) (x - t)‖ := by
        simp_rw [integral_const_mul]
    _ = ∫ t : ℝ, ‖(f.val : ℝ → ℂ) t‖ * ∫ x : ℝ, ‖(g.val : ℝ → ℂ) x‖ := by
        congr 1; ext t; congr 1
        exact integral_sub_right_eq_self (fun x => ‖(g.val : ℝ → ℂ) x‖) t
    _ = (∫ t : ℝ, ‖(f.val : ℝ → ℂ) t‖) * (∫ x : ℝ, ‖(g.val : ℝ → ℂ) x‖) :=
        integral_mul_const _ _

lemma mul_comm' (f g : L1Conv) : f * g = g * f := by
  apply ext; apply Lp.ext
  filter_upwards [coeFn_mul f g, coeFn_mul_swap g f] with x hx1 hx2
  rw [hx1, hx2]
  congr 1; ext t; exact mul_comm _ _

lemma left_distrib' (f g k : L1Conv) : f * (g + k) = f * g + f * k := by
  apply ext; apply Lp.ext
  rw [val_add]
  have hf := integrable_val f
  have hg := integrable_val g
  have hk := integrable_val k
  have hgk : ((g + k).val : ℝ → ℂ) =ᵐ[volume] fun x => (g.val : ℝ → ℂ) x + (k.val : ℝ → ℂ) x :=
    Lp.coeFn_add g.val k.val
  have hconv_add :=
    convolution_congr (ContinuousLinearMap.mul ℝ ℂ) (μ := volume)
      (EventuallyEq.rfl (f := (f.val : ℝ → ℂ))) hgk
  have haeg := hf.ae_convolution_exists (ContinuousLinearMap.mul ℝ ℂ) hg
  have haek := hf.ae_convolution_exists (ContinuousLinearMap.mul ℝ ℂ) hk
  filter_upwards [coeFn_mul f (g + k), Lp.coeFn_add (f * g).val (f * k).val,
    coeFn_mul f g, coeFn_mul f k, haeg, haek] with x h1 h2 h3 h4 hxg hxk
  simp only [Pi.add_apply] at h2
  rw [h1, h2, h3, h4]
  change ((f.val : ℝ → ℂ) ⋆[ContinuousLinearMap.mul ℝ ℂ, volume] ((g + k).val : ℝ → ℂ)) x = _
  rw [hconv_add]
  exact hxg.distrib_add hxk

lemma right_distrib' (f g k : L1Conv) : (f + g) * k = f * k + g * k := by
  rw [mul_comm' (f + g) k, left_distrib', mul_comm' k f, mul_comm' k g]

lemma zero_mul' (f : L1Conv) : 0 * f = 0 := by
  apply ext; apply Lp.ext
  have h0 : ((0 : L1Conv).val : ℝ → ℂ) =ᵐ[volume] 0 := Lp.coeFn_zero ℂ 1 volume
  have hc : (((0 : L1Conv).val : ℝ → ℂ) ⋆[ContinuousLinearMap.mul ℝ ℂ, volume] (f.val : ℝ → ℂ)) = 0 := by
    rw [convolution_congr (ContinuousLinearMap.mul ℝ ℂ) h0 EventuallyEq.rfl, zero_convolution]
  filter_upwards [coeFn_mul 0 f, h0] with x hx1 hx2
  rw [hx1, hx2]
  exact congr_fun hc x

lemma mul_zero' (f : L1Conv) : f * 0 = 0 := by
  rw [mul_comm', zero_mul']

lemma smul_mul_assoc' (c : ℂ) (f g : L1Conv) : (c • f) * g = c • (f * g) := by
  apply ext; apply Lp.ext
  rw [val_smul]
  have hcf : ((c • f).val : ℝ → ℂ) =ᵐ[volume] fun x => c * (f.val : ℝ → ℂ) x :=
    Lp.coeFn_smul c f.val
  have hc : (((c • f).val : ℝ → ℂ) ⋆[ContinuousLinearMap.mul ℝ ℂ, volume] (g.val : ℝ → ℂ)) =
      c • ((f.val : ℝ → ℂ) ⋆[ContinuousLinearMap.mul ℝ ℂ, volume] (g.val : ℝ → ℂ)) := by
    rw [convolution_congr (ContinuousLinearMap.mul ℝ ℂ) hcf EventuallyEq.rfl]
    ext x
    change (∫ t, (c * (f.val : ℝ → ℂ) t) * (g.val : ℝ → ℂ) (x - t)) =
      c * ∫ t, (f.val : ℝ → ℂ) t * (g.val : ℝ → ℂ) (x - t)
    simp_rw [mul_assoc]
    exact integral_const_mul c _
  filter_upwards [coeFn_mul (c • f) g, Lp.coeFn_smul c (f * g).val, coeFn_mul f g] with x h1 h2 h3
  simp only [Pi.smul_apply, smul_eq_mul] at h2
  rw [h1, h2, h3]
  exact congr_fun hc x

lemma mul_smul_comm' (c : ℂ) (f g : L1Conv) : f * (c • g) = c • (f * g) := by
  rw [mul_comm', smul_mul_assoc', mul_comm']

/-- Triple-integral associativity via strongly measurable representatives and Tonelli. -/
lemma mul_assoc' (f g k : L1Conv) : f * g * k = f * (g * k) := by
  apply ext; apply Lp.ext
  have hf := integrable_val f
  have hg := integrable_val g
  have hk := integrable_val k
  set f' := hf.aestronglyMeasurable.mk (f.val : ℝ → ℂ)
  set g' := hg.aestronglyMeasurable.mk (g.val : ℝ → ℂ)
  set k' := hk.aestronglyMeasurable.mk (k.val : ℝ → ℂ)
  have hf'_eq : (f.val : ℝ → ℂ) =ᵐ[volume] f' := hf.aestronglyMeasurable.ae_eq_mk
  have hg'_eq : (g.val : ℝ → ℂ) =ᵐ[volume] g' := hg.aestronglyMeasurable.ae_eq_mk
  have hk'_eq : (k.val : ℝ → ℂ) =ᵐ[volume] k' := hk.aestronglyMeasurable.ae_eq_mk
  have hf'_sm : StronglyMeasurable f' := hf.aestronglyMeasurable.stronglyMeasurable_mk
  have hg'_sm : StronglyMeasurable g' := hg.aestronglyMeasurable.stronglyMeasurable_mk
  have hk'_sm : StronglyMeasurable k' := hk.aestronglyMeasurable.stronglyMeasurable_mk
  have hf' : Integrable f' := hf.congr hf'_eq
  have hg' : Integrable g' := hg.congr hg'_eq
  have hk' : Integrable k' := hk.congr hk'_eq
  have h1 : ((f * g * k).val : ℝ → ℂ) =ᵐ[volume]
      fun x => ∫ u : ℝ, (∫ t : ℝ, f' t * g' (u - t)) * k' (x - u) := by
    have hfg_eq : ((f * g).val : ℝ → ℂ) =ᵐ[volume] (f' ⋆[ContinuousLinearMap.mul ℝ ℂ, volume] g') := by
      have hc := convolution_congr (ContinuousLinearMap.mul ℝ ℂ) (μ := volume) hf'_eq hg'_eq
      filter_upwards [coeFn_mul f g] with x hx
      rw [hx]; exact congr_fun hc x
    have hc2 := convolution_congr (ContinuousLinearMap.mul ℝ ℂ) (μ := volume) hfg_eq hk'_eq
    filter_upwards [coeFn_mul (f * g) k] with x hx
    rw [hx]; exact congr_fun hc2 x
  have h2 : ((f * (g * k)).val : ℝ → ℂ) =ᵐ[volume]
      fun x => ∫ t : ℝ, f' t * (∫ s : ℝ, g' s * k' ((x - t) - s)) := by
    have hgk_eq : ((g * k).val : ℝ → ℂ) =ᵐ[volume] (g' ⋆[ContinuousLinearMap.mul ℝ ℂ, volume] k') := by
      have hc := convolution_congr (ContinuousLinearMap.mul ℝ ℂ) (μ := volume) hg'_eq hk'_eq
      filter_upwards [coeFn_mul g k] with x hx
      rw [hx]; exact congr_fun hc x
    have hc2 := convolution_congr (ContinuousLinearMap.mul ℝ ℂ) (μ := volume) hf'_eq hgk_eq
    filter_upwards [coeFn_mul f (g * k)] with x hx
    rw [hx]; exact congr_fun hc2 x
  have hsm3 : StronglyMeasurable (fun q : ℝ × (ℝ × ℝ) =>
      f' q.2.1 * g' (q.2.2 - q.2.1) * k' (q.1 - q.2.2)) :=
    ((hf'_sm.comp_measurable (measurable_fst.comp measurable_snd)).mul
      (hg'_sm.comp_measurable ((measurable_snd.comp measurable_snd).sub
        (measurable_fst.comp measurable_snd)))).mul
      (hk'_sm.comp_measurable (measurable_fst.sub (measurable_snd.comp measurable_snd)))
  have htriple : Integrable (fun q : ℝ × (ℝ × ℝ) =>
      f' q.2.1 * g' (q.2.2 - q.2.1) * k' (q.1 - q.2.2))
      (volume.prod (volume.prod volume)) := by
    refine ⟨hsm3.aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral, lintegral_prod _ hsm3.enorm.aemeasurable]
    have hmeas_enorm : Measurable (fun q : ℝ × (ℝ × ℝ) =>
        ‖f' q.2.1 * g' (q.2.2 - q.2.1) * k' (q.1 - q.2.2)‖ₑ) := hsm3.enorm
    rw [lintegral_lintegral_swap hmeas_enorm.aemeasurable]
    have hinner : ∀ p : ℝ × ℝ,
        (∫⁻ x : ℝ, ‖f' p.1 * g' (p.2 - p.1) * k' (x - p.2)‖ₑ) =
          ‖f' p.1‖ₑ * ‖g' (p.2 - p.1)‖ₑ * ∫⁻ x : ℝ, ‖k' x‖ₑ := by
      intro p
      simp_rw [enorm_mul]
      have hm_k : Measurable (fun x : ℝ => ‖k' (x - p.2)‖ₑ) :=
        hk'_sm.enorm.comp (measurable_id.sub measurable_const)
      rw [lintegral_const_mul (‖f' p.1‖ₑ * ‖g' (p.2 - p.1)‖ₑ) hm_k,
        lintegral_sub_right_eq_self (fun x => ‖k' x‖ₑ) p.2]
    simp_rw [hinner]
    have hm_fg : Measurable (fun y : ℝ × ℝ => ‖f' y.1‖ₑ * ‖g' (y.2 - y.1)‖ₑ) :=
      (hf'_sm.enorm.comp measurable_fst).mul (hg'_sm.enorm.comp (measurable_snd.sub measurable_fst))
    rw [lintegral_mul_const (∫⁻ x : ℝ, ‖k' x‖ₑ) hm_fg]
    rw [lintegral_prod _ hm_fg.aemeasurable]
    have hmid : ∀ t : ℝ, (∫⁻ u : ℝ, ‖f' t‖ₑ * ‖g' (u - t)‖ₑ) =
        ‖f' t‖ₑ * ∫⁻ u : ℝ, ‖g' u‖ₑ := by
      intro t
      have hm_g : Measurable (fun u : ℝ => ‖g' (u - t)‖ₑ) :=
        hg'_sm.enorm.comp (measurable_id.sub measurable_const)
      rw [lintegral_const_mul (‖f' t‖ₑ) hm_g,
        lintegral_sub_right_eq_self (fun u => ‖g' u‖ₑ) t]
    simp_rw [hmid]
    rw [lintegral_mul_const _ hf'_sm.enorm]
    exact ENNReal.mul_lt_top (ENNReal.mul_lt_top hf'.2 hg'.2) hk'.2
  have hslice := htriple.prod_right_ae
  filter_upwards [h1, h2, hslice] with x hx1 hx2 hxs
  rw [hx1, hx2]
  have hswap := integral_integral_swap (f := fun t u => f' t * g' (u - t) * k' (x - u)) hxs
  calc ∫ u : ℝ, (∫ t : ℝ, f' t * g' (u - t)) * k' (x - u)
      = ∫ u : ℝ, ∫ t : ℝ, f' t * g' (u - t) * k' (x - u) := by
          congr 1; ext u; exact (integral_mul_const _ _).symm
    _ = ∫ t : ℝ, ∫ u : ℝ, f' t * g' (u - t) * k' (x - u) := hswap.symm
    _ = ∫ t : ℝ, f' t * ∫ u : ℝ, g' (u - t) * k' (x - u) := by
          congr 1; ext t; simp_rw [mul_assoc]; exact integral_const_mul _ _
    _ = ∫ t : ℝ, f' t * ∫ s : ℝ, g' s * k' ((x - t) - s) := by
          congr 1; ext t; congr 1
          have hsub := integral_sub_right_eq_self (μ := (volume : Measure ℝ))
            (fun u => g' u * k' ((x - t) - u)) t
          have heq : (fun u => g' (u - t) * k' (x - t - (u - t))) = (fun u => g' (u - t) * k' (x - u)) := by
            ext u; congr 2; ring
          exact (heq ▸ hsub)

noncomputable instance : NonUnitalNormedCommRing L1Conv where
  left_distrib := left_distrib'
  right_distrib := right_distrib'
  zero_mul := zero_mul'
  mul_zero := mul_zero'
  mul_assoc := mul_assoc'
  mul_comm := mul_comm'
  norm_mul_le := norm_mul_le'
  dist_eq _ _ := rfl

instance : IsScalarTower ℂ L1Conv L1Conv := ⟨smul_mul_assoc'⟩
instance : SMulCommClass ℂ L1Conv L1Conv := ⟨fun c f g => (mul_smul_comm' c f g).symm⟩

end L1Conv

/-- The unital commutative complex Banach algebra `ℂ ⊕ L^1(ℝ, ℂ)` with the L^1 norm. -/
abbrev BAlg := WithLp 1 (Unitization ℂ L1Conv)

noncomputable instance : NormedCommRing BAlg where
  __ := (inferInstance : NormedRing BAlg)
  mul_comm a b := WithLp.ofLp_injective 1 (mul_comm (WithLp.ofLp a) (WithLp.ofLp b))

/-! ### Part 2: Character classification of `BAlg` -/

/-- Construct an element of `BAlg` from `(c, f)`. -/
noncomputable def mkBAlg (c : ℂ) (f : L1Conv) : BAlg :=
  WithLp.toLp 1 (Unitization.inl c + Unitization.inr f)

lemma mkBAlg_eq (x : BAlg) :
    x = mkBAlg (WithLp.ofLp x).fst (WithLp.ofLp x).snd := by
  apply WithLp.ofLp_injective 1
  simpa [mkBAlg] using (Unitization.inl_fst_add_inr_snd_eq (WithLp.ofLp x)).symm

/-- The translation operator `(translate y f)(x) = f(x - y)` on `L1Conv`. -/
noncomputable def translate (y : ℝ) (f : L1Conv) : L1Conv :=
  L1Conv.ofIntegrable ((L1Conv.integrable_val f).comp_sub_right y)

lemma coeFn_translate (y : ℝ) (f : L1Conv) :
    ((translate y f).val : ℝ → ℂ) =ᵐ[volume] fun x => (f.val : ℝ → ℂ) (x - y) :=
  L1Conv.coeFn_ofIntegrable _

lemma norm_translate (y : ℝ) (f : L1Conv) : ‖translate y f‖ = ‖f‖ := by
  rw [translate, L1Conv.norm_ofIntegrable, L1Conv.norm_eq_integral]
  exact integral_sub_right_eq_self (fun x => ‖(f.val : ℝ → ℂ) x‖) y

lemma translate_zero (f : L1Conv) : translate 0 f = f := by
  apply L1Conv.ext; apply Lp.ext
  filter_upwards [coeFn_translate 0 f] with x hx
  simp [hx]

lemma translate_add (x y : ℝ) (f : L1Conv) :
    translate (x + y) f = translate x (translate y f) := by
  apply L1Conv.ext; apply Lp.ext
  have h1 : (fun t => ((translate y f).val : ℝ → ℂ) (t - x)) =ᵐ[volume]
      (fun t => (f.val : ℝ → ℂ) (t - x - y)) :=
    (measurePreserving_sub_right volume x).quasiMeasurePreserving.ae_eq_comp (coeFn_translate y f)
  filter_upwards [coeFn_translate (x + y) f, coeFn_translate x (translate y f), h1] with t ht1 ht2 ht3
  rw [ht1, ht2, ht3, sub_add_eq_sub_sub]

lemma translate_mul (y : ℝ) (f g : L1Conv) :
    translate y f * g = translate y (f * g) := by
  apply L1Conv.ext; apply Lp.ext
  have h1 := convolution_congr (ContinuousLinearMap.mul ℝ ℂ) (μ := volume)
    (coeFn_translate y f) (EventuallyEq.rfl (f := (g.val : ℝ → ℂ)))
  have h2 : (fun x => ((f * g).val : ℝ → ℂ) (x - y)) =ᵐ[volume]
      (fun x => ∫ t : ℝ, (f.val : ℝ → ℂ) (x - y - t) * (g.val : ℝ → ℂ) t) :=
    (measurePreserving_sub_right volume y).quasiMeasurePreserving.ae_eq_comp (L1Conv.coeFn_mul_swap f g)
  filter_upwards [L1Conv.coeFn_mul (translate y f) g, coeFn_translate y (f * g), h2] with x hx1 hx2 hx3
  rw [hx1, hx2, hx3]
  change (((translate y f).val : ℝ → ℂ) ⋆[ContinuousLinearMap.mul ℝ ℂ, volume] (g.val : ℝ → ℂ)) x = _
  rw [h1]
  have hsw := convolution_eq_swap (L := ContinuousLinearMap.mul ℝ ℂ)
    (f := fun z => (f.val : ℝ → ℂ) (z - y)) (g := (g.val : ℝ → ℂ)) (μ := volume) (x := x)
  rw [hsw]
  congr 1; ext t; simp [sub_right_comm]

lemma continuous_translate_of_compact_continuous {f : ℝ → ℂ} (hfc : Continuous f)
    (hfs : HasCompactSupport f) :
    Continuous (fun y : ℝ => translate y (L1Conv.ofIntegrable (hfc.integrable_of_hasCompactSupport (μ := volume) hfs))) := by
  have hf : Integrable f volume := hfc.integrable_of_hasCompactSupport hfs
  rw [continuous_iff_continuousAt]
  intro y₀
  rw [Metric.continuousAt_iff]
  intro ε hε
  obtain ⟨R, hR⟩ := hfs.isCompact.isBounded.subset_closedBall (0 : ℝ)
  set M := max R 1
  have huc : UniformContinuous f := hfs.uniformContinuous_of_continuous hfc
  rw [Metric.uniformContinuous_iff] at huc
  obtain ⟨δ, hδpos, hδ⟩ := huc (ε / (4 * M + 4)) (by positivity)
  refine ⟨min δ 1, lt_min hδpos one_pos, fun y hy => ?_⟩
  have hyδ : dist y y₀ < δ := lt_of_lt_of_le hy (min_le_left _ _)
  have hy1 : |y - y₀| < 1 := by simpa [Real.dist_eq] using lt_of_lt_of_le hy (min_le_right _ _)
  rw [dist_eq_norm]
  have hdiff : translate y (L1Conv.ofIntegrable hf) - translate y₀ (L1Conv.ofIntegrable hf) =
      L1Conv.ofIntegrable ((hf.comp_sub_right y).sub (hf.comp_sub_right y₀)) := by
    apply L1Conv.ext; apply Lp.ext
    rw [L1Conv.val_sub]
    have ha1 := (measurePreserving_sub_right volume y).quasiMeasurePreserving.ae_eq_comp
      (L1Conv.coeFn_ofIntegrable hf)
    have ha2 := (measurePreserving_sub_right volume y₀).quasiMeasurePreserving.ae_eq_comp
      (L1Conv.coeFn_ofIntegrable hf)
    filter_upwards [Lp.coeFn_sub (translate y (L1Conv.ofIntegrable hf)).val
      (translate y₀ (L1Conv.ofIntegrable hf)).val,
      coeFn_translate y (L1Conv.ofIntegrable hf),
      coeFn_translate y₀ (L1Conv.ofIntegrable hf),
      ha1, ha2,
      L1Conv.coeFn_ofIntegrable ((hf.comp_sub_right y).sub (hf.comp_sub_right y₀))]
      with x h1 h2 h3 h4 h5 h6
    simp only [Pi.sub_apply, Function.comp_apply] at h1 h4 h5 h6
    rw [h1, h2, h3, h4, h5, ← h6]
  rw [hdiff, L1Conv.norm_ofIntegrable]
  let S : Set ℝ := Metric.closedBall y₀ (M + 1)
  have hsupp : ∀ x ∉ S, ‖f (x - y) - f (x - y₀)‖ = 0 := by
    intro x hx
    have hx' : M + 1 < |x - y₀| := by
      simpa [S, Metric.mem_closedBall, Real.dist_eq, not_le] using hx
    have h1 : f (x - y₀) = 0 := by
      by_contra hne
      have hmem := hR (subset_tsupport f hne)
      simp only [Metric.mem_closedBall, Real.dist_eq, sub_zero] at hmem
      have : |x - y₀| ≤ M := le_trans hmem (le_max_left R 1)
      linarith
    have h2 : f (x - y) = 0 := by
      by_contra hne
      have hmem := hR (subset_tsupport f hne)
      simp only [Metric.mem_closedBall, Real.dist_eq, sub_zero] at hmem
      have htri : |x - y₀| ≤ |x - y| + |y - y₀| := by
        simpa [sub_add_sub_cancel] using abs_add_le (x - y) (y - y₀)
      have : |x - y| ≤ M := le_trans hmem (le_max_left R 1)
      linarith
    simp [h1, h2]
  have hpt : ∀ x ∈ S, ‖f (x - y) - f (x - y₀)‖ ≤ ε / (4 * M + 4) := by
    intro x _
    have hd : dist (x - y) (x - y₀) < δ := by
      rw [Real.dist_eq]
      have : (x - y) - (x - y₀) = -(y - y₀) := by ring
      rw [this, abs_neg]
      simpa [Real.dist_eq] using hyδ
    exact le_of_lt (by simpa [dist_eq_norm] using hδ hd)
  have hint_sub : Integrable (fun x => ‖f (x - y) - f (x - y₀)‖) :=
    ((hf.comp_sub_right y).sub (hf.comp_sub_right y₀)).norm
  calc ∫ x : ℝ, ‖f (x - y) - f (x - y₀)‖
      = ∫ x in S, ‖f (x - y) - f (x - y₀)‖ := by
          rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hsupp]
    _ ≤ ∫ _ in S, (ε / (4 * M + 4)) := by
          have hvol_lt : volume S < ⊤ := by
            rw [Real.volume_closedBall]
            finiteness
          refine setIntegral_mono_on hint_sub.integrableOn
            (integrableOn_const (hs := hvol_lt.ne)) measurableSet_closedBall hpt
    _ = (volume S).toReal * (ε / (4 * M + 4)) := by
          rw [setIntegral_const, smul_eq_mul, Measure.real]
    _ = (2 * (M + 1)) * (ε / (4 * M + 4)) := by
          have hM0 : 0 ≤ M + 1 := by
            have : (1 : ℝ) ≤ M := le_max_right R 1
            linarith
          rw [Real.volume_closedBall, ENNReal.toReal_ofReal (by linarith)]
    _ = ε / 2 := by
          have hM0 : 0 < M + 1 := by
            have : (1 : ℝ) ≤ M := le_max_right R 1
            linarith
          have h4 : (4 * M + 4 : ℝ) = 4 * (M + 1) := by ring
          rw [h4]
          field_simp
          ring
    _ < ε := half_lt_self hε

/-- Every continuous multiplicative homomorphism `χ : ℝ → ℂ` with `‖χ y‖ = 1` is `exp(i t y)`. -/
lemma continuous_hom_unit_circle_eq_exp {χ : ℝ → ℂ} (hcont : Continuous χ)
    (h0 : χ 0 = 1) (hmul : ∀ x y, χ (x + y) = χ x * χ y) (hnorm : ∀ y, ‖χ y‖ = 1) :
    ∃ t : ℝ, ∀ y : ℝ, χ y = Complex.exp (Complex.I * (t : ℂ) * (y : ℂ)) := by
  have hcont0 : ContinuousAt χ 0 := hcont.continuousAt
  have h1 : ∀ᶠ s in 𝓝 (0 : ℝ), ‖χ s - 1‖ < 1 / 2 := by
    have hmem : Metric.ball (χ 0) (1 / 2) ∈ 𝓝 (χ 0) :=
      Metric.ball_mem_nhds (χ 0) (by norm_num)
    filter_upwards [hcont0.eventually hmem] with s hs
    simpa [h0, Metric.mem_ball, dist_eq_norm] using hs
  rw [Metric.eventually_nhds_iff] at h1
  obtain ⟨δ0, hδ0pos, hδ0⟩ := h1
  set δ := δ0 / 2
  have hδpos : 0 < δ := half_pos hδ0pos
  let I : ℂ := ∫ s in (0 : ℝ)..δ, χ s
  have hI_ne : I ≠ 0 := by
    intro hI0
    have hdiff : ‖I - (δ : ℂ)‖ ≤ (δ : ℝ) * (1 / 2) := by
      have hsub : I - (δ : ℂ) = ∫ s in (0 : ℝ)..δ, (χ s - 1) := by
        simp only [I, intervalIntegral.integral_sub (hcont.intervalIntegrable 0 δ)
          intervalIntegrable_const, intervalIntegral.integral_const, sub_zero,
          mul_one, Complex.real_smul]
      rw [hsub]
      calc ‖∫ s in (0 : ℝ)..δ, (χ s - 1)‖
          ≤ (1 / 2 : ℝ) * |δ - 0| :=
            intervalIntegral.norm_integral_le_of_norm_le_const fun s hs => by
              rw [Set.uIoc_of_le hδpos.le] at hs
              have hsd : dist s 0 < δ0 := by
                rw [Real.dist_eq, sub_zero, abs_of_pos hs.1]
                have hle : s ≤ δ0 / 2 := hs.2
                linarith
              exact le_of_lt (hδ0 hsd)
        _ = δ * (1 / 2) := by rw [sub_zero, abs_of_pos hδpos, mul_comm]
    rw [hI0, zero_sub, norm_neg, Complex.norm_real, Real.norm_of_nonneg hδpos.le] at hdiff
    linarith
  have hshift : ∀ y : ℝ, χ y * I = ∫ s in y..(y + δ), χ s := by
    intro y
    calc χ y * I = ∫ s in (0 : ℝ)..δ, χ y * χ s :=
          (intervalIntegral.integral_const_mul _ _).symm
      _ = ∫ s in (0 : ℝ)..δ, χ (y + s) := by
          congr 1; ext s; exact (hmul y s).symm
      _ = ∫ s in (0 + y)..(δ + y), χ s := by
          have := intervalIntegral.integral_comp_add_right χ y (a := (0 : ℝ)) (b := δ)
          simp only [add_comm] at this ⊢
          exact this
      _ = ∫ s in y..(y + δ), χ s := by rw [zero_add, add_comm δ y]
  let c : ℂ := (χ δ - 1) / I
  have hderiv : ∀ y : ℝ, HasDerivAt χ (c * χ y) y := by
    intro y
    have hd1 : HasDerivAt (fun x : ℝ => ∫ s in (0 : ℝ)..(x + δ), χ s) (χ (y + δ)) y := by
      have h0d : HasDerivAt (fun u : ℝ => ∫ s in (0 : ℝ)..u, χ s) (χ (y + δ)) (y + δ) :=
        intervalIntegral.integral_hasDerivAt_right
          (hcont.intervalIntegrable 0 (y + δ)) (hcont.stronglyMeasurableAtFilter _ _) hcont.continuousAt
      have hlin : HasDerivAt (fun x : ℝ => x + δ) 1 y := by
        simpa using (hasDerivAt_id y).add_const δ
      have hcomp := HasDerivAt.scomp y h0d hlin
      simpa [Function.comp_def] using hcomp
    have hd2 : HasDerivAt (fun x : ℝ => ∫ s in (0 : ℝ)..x, χ s) (χ y) y :=
      intervalIntegral.integral_hasDerivAt_right
        (hcont.intervalIntegrable 0 y) (hcont.stronglyMeasurableAtFilter _ _) hcont.continuousAt
    have hd_sub : HasDerivAt (fun x : ℝ => (∫ s in (0 : ℝ)..(x + δ), χ s) - ∫ s in (0 : ℝ)..x, χ s)
        (χ (y + δ) - χ y) y := hd1.sub hd2
    have heq : (fun x : ℝ => (∫ s in (0 : ℝ)..(x + δ), χ s) - (∫ s in (0 : ℝ)..x, χ s)) =
        fun x => χ x * I := by
      ext x
      rw [hshift x, ← intervalIntegral.integral_add_adjacent_intervals
        (hcont.intervalIntegrable 0 x) (hcont.intervalIntegrable x (x + δ))]
      ring
    have hd_mul : HasDerivAt (fun x : ℝ => χ x * I) (χ (y + δ) - χ y) y := by
      rwa [heq] at hd_sub
    have hd3 := hd_mul.div_const I
    have heq2 : (fun x : ℝ => χ x * I / I) = χ := by ext x; exact mul_div_cancel_right₀ _ hI_ne
    have hd4 : HasDerivAt χ ((χ (y + δ) - χ y) / I) y := by
      rwa [heq2] at hd3
    convert hd4 using 1
    rw [hmul y δ]
    simp only [c]; ring
  have hexp : ∀ y : ℝ, χ y = Complex.exp (c * (y : ℂ)) := by
    intro y
    let g : ℝ → ℂ := fun x => Complex.exp (-(c * (x : ℂ))) * χ x
    have hg_deriv : ∀ x : ℝ, HasDerivAt g 0 x := by
      intro x
      have h1 : HasDerivAt (fun x : ℝ => -(c * (x : ℂ))) (-c) x := by
        have hmul_c : HasDerivAt (fun x : ℝ => c * (x : ℂ)) c x := by
          simpa using (Complex.ofRealCLM.hasDerivAt (x := x)).const_mul c
        exact hmul_c.neg
      have h2 : HasDerivAt (fun x : ℝ => Complex.exp (-(c * (x : ℂ))))
          (Complex.exp (-(c * (x : ℂ))) * (-c)) x :=
        (Complex.hasDerivAt_exp _).comp x h1
      have h3 := h2.mul (hderiv x)
      have h0eq : Complex.exp (-(c * (x : ℂ))) * (-c) * χ x +
          Complex.exp (-(c * (x : ℂ))) * (c * χ x) = 0 := by ring
      rwa [h0eq] at h3
    have hg_const : g y = g 0 := is_const_of_deriv_eq_zero
      (fun x => (hg_deriv x).differentiableAt) (fun x => (hg_deriv x).deriv) y 0
    simp only [g, Complex.ofReal_zero, mul_zero, neg_zero, Complex.exp_zero, one_mul, h0] at hg_const
    calc χ y = Complex.exp (c * (y : ℂ)) * (Complex.exp (-(c * (y : ℂ))) * χ y) := by
          rw [← mul_assoc, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, one_mul]
      _ = Complex.exp (c * (y : ℂ)) * 1 := by rw [hg_const]
      _ = Complex.exp (c * (y : ℂ)) := mul_one _
  have hre : c.re = 0 := by
    have h1 := hnorm 1
    rw [hexp 1, Complex.ofReal_one, mul_one, Complex.norm_exp] at h1
    exact Real.exp_injective (by simpa [Real.exp_zero] using h1)
  refine ⟨c.im, fun y => ?_⟩
  rw [hexp y]
  have hc : c = Complex.I * (c.im : ℂ) := by
    apply Complex.ext <;> simp [hre]
  conv_lhs => rw [hc]

/-- Bochner integral identity: `g * f₀ = ∫ y, g(y) • translate y f₀` in `L1Conv`
when `y ↦ translate y f₀` is continuous. -/
lemma mul_eq_bochner_integral_translate (g f₀ : L1Conv)
    (hcont : Continuous (fun y : ℝ => translate y f₀)) :
    g * f₀ = ∫ y : ℝ, ((g.val : ℝ → ℂ) y) • translate y f₀ := by
  have hg := L1Conv.integrable_val g
  have hf₀ := L1Conv.integrable_val f₀
  have hint_boch : Integrable (fun y : ℝ => ((g.val : ℝ → ℂ) y) • translate y f₀) := by
    refine Integrable.mono' (hg.norm.mul_const ‖f₀‖) ?_ ?_
    · exact hg.aestronglyMeasurable.smul hcont.aestronglyMeasurable
    · exact ae_of_all _ fun y => by rw [norm_smul, norm_translate]
  apply L1Conv.ext
  apply Lp.ext
  refine Lp.ae_eq_of_forall_setIntegral_eq (g * f₀).val
    (∫ y : ℝ, ((g.val : ℝ → ℂ) y) • translate y f₀).val
    one_ne_zero ENNReal.coe_ne_top
    (fun s _ _ => (L1Conv.integrable_val (g * f₀)).integrableOn)
    (fun s _ _ => (L1Conv.integrable_val _).integrableOn) ?_
  intro s hs hμs
  -- Continuous linear functional Λ_s(u) = ∫ x in s, u(x) on L1Conv
  let Λ : L1Conv →L[ℂ] ℂ :=
    LinearMap.mkContinuous
      { toFun := fun u => ∫ x in s, (u.val : ℝ → ℂ) x
        map_add' := fun u v => by
          rw [← integral_add (L1Conv.integrable_val u).integrableOn (L1Conv.integrable_val v).integrableOn]
          exact setIntegral_congr_ae hs ((Lp.coeFn_add u.val v.val).mono fun x hx _ => by
            simp only [L1Conv.val_add, Pi.add_apply] at hx ⊢; exact hx)
        map_smul' := fun c u => by
          rw [RingHom.id_apply, smul_eq_mul, ← integral_const_mul]
          exact setIntegral_congr_ae hs ((Lp.coeFn_smul c u.val).mono fun x hx _ => by
            simp only [L1Conv.val_smul, Pi.smul_apply, smul_eq_mul] at hx ⊢; exact hx) }
      1
      (fun u => by
        rw [one_mul, L1Conv.norm_eq_integral]
        calc ‖∫ x in s, (u.val : ℝ → ℂ) x‖
            ≤ ∫ x in s, ‖(u.val : ℝ → ℂ) x‖ := norm_integral_le_integral_norm _
          _ ≤ ∫ x : ℝ, ‖(u.val : ℝ → ℂ) x‖ :=
              setIntegral_le_integral (L1Conv.integrable_val u).norm (ae_of_all _ fun _ => norm_nonneg _))
  change Λ (g * f₀) = Λ (∫ y : ℝ, ((g.val : ℝ → ℂ) y) • translate y f₀)
  rw [← ContinuousLinearMap.integral_comp_comm Λ hint_boch]
  have h1 : Λ (g * f₀) =
      ∫ x in s, ∫ y : ℝ, (g.val : ℝ → ℂ) y * (f₀.val : ℝ → ℂ) (x - y) :=
    setIntegral_congr_ae hs ((L1Conv.coeFn_mul g f₀).mono fun x hx _ => hx)
  rw [h1]
  have h2 : (∫ y : ℝ, Λ (((g.val : ℝ → ℂ) y) • translate y f₀)) =
      ∫ y : ℝ, ∫ x in s, (g.val : ℝ → ℂ) y * (f₀.val : ℝ → ℂ) (x - y) := by
    congr 1; ext y
    refine setIntegral_congr_ae hs ?_
    filter_upwards [Lp.coeFn_smul ((g.val : ℝ → ℂ) y) (translate y f₀).val,
      coeFn_translate y f₀] with x hx1 hx2 _
    simp only [L1Conv.val_smul, Pi.smul_apply, smul_eq_mul] at hx1 ⊢
    rw [hx1, hx2]
  rw [h2]
  have hprod : Integrable (fun p : ℝ × ℝ => (g.val : ℝ → ℂ) p.2 * (f₀.val : ℝ → ℂ) (p.1 - p.2))
      ((volume.restrict s).prod volume) := by
    have hci := hg.convolution_integrand (ContinuousLinearMap.mul ℝ ℂ) hf₀
    exact hci.mono_measure (Measure.prod_mono Measure.restrict_le_self le_rfl)
  exact integral_integral_swap hprod

/-- Every character of `BAlg` is either `χ_∞ : (c, f) ↦ c` or `χ_t : (c, f) ↦ c + ∫ e^{i t x} f(x)`. -/
theorem characterSpace_BAlg (φ : WeakDual.characterSpace ℂ BAlg) :
    (∀ (c : ℂ) (f : L1Conv), φ (mkBAlg c f) = c) ∨
    ∃ t : ℝ, ∀ (c : ℂ) (f : L1Conv),
      φ (mkBAlg c f) = c + ∫ x : ℝ, Complex.exp (Complex.I * (t : ℂ) * (x : ℂ)) * (f.val : ℝ → ℂ) x := by
  let ψ : L1Conv →L[ℂ] ℂ :=
    { toFun := fun f => φ (WithLp.toLp 1 (Unitization.inr f))
      map_add' := fun f g => by
        have h : WithLp.toLp 1 (Unitization.inr (f + g) : Unitization ℂ L1Conv) =
            WithLp.toLp 1 (Unitization.inr f) + WithLp.toLp 1 (Unitization.inr g) := by
          apply WithLp.ofLp_injective 1; simp
        rw [h, map_add]
      map_smul' := fun c f => by
        have h : WithLp.toLp 1 (Unitization.inr (c • f) : Unitization ℂ L1Conv) =
            c • WithLp.toLp 1 (Unitization.inr f) := by
          apply WithLp.ofLp_injective 1; simp
        rw [h, map_smul]; rfl
      cont := φ.1.continuous.comp (WithLp.unitization_isometry_inr (𝕜 := ℂ) (A := L1Conv)).continuous }
  have hψ_mul : ∀ f g : L1Conv, ψ (f * g) = ψ f * ψ g := by
    intro f g
    have h : WithLp.toLp 1 (Unitization.inr (f * g) : Unitization ℂ L1Conv) =
        WithLp.toLp 1 (Unitization.inr f) * WithLp.toLp 1 (Unitization.inr g) := by
      apply WithLp.ofLp_injective 1; simp
    change φ (WithLp.toLp 1 (Unitization.inr (f * g))) =
      φ (WithLp.toLp 1 (Unitization.inr f)) * φ (WithLp.toLp 1 (Unitization.inr g))
    rw [h, map_mul]
  have hφ_mk : ∀ c f, φ (mkBAlg c f) = c + ψ f := by
    intro c f
    have h : mkBAlg c f = algebraMap ℂ BAlg c + WithLp.toLp 1 (Unitization.inr f) := by
      apply WithLp.ofLp_injective 1
      change (Unitization.inl c + Unitization.inr f : Unitization ℂ L1Conv) =
        WithLp.ofLp (algebraMap ℂ BAlg c) + Unitization.inr f
      rw [WithLp.unitization_algebraMap]
      rfl
    rw [h, map_add]
    have hc : φ (algebraMap ℂ BAlg c) = c := by
      change (WeakDual.CharacterSpace.equivAlgHom φ) (algebraMap ℂ BAlg c) = c
      exact (WeakDual.CharacterSpace.equivAlgHom φ).commutes c
    rw [hc]; rfl
  by_cases hzero : ∀ f : L1Conv, ψ f = 0
  · left; intro c f; rw [hφ_mk, hzero f, add_zero]
  · right
    push Not at hzero
    obtain ⟨f₁, hf₁⟩ := hzero
    have hψ_cont : Continuous ψ := ψ.continuous
    obtain ⟨g0, hg0_supp, hg0_close, hg0_cont_all⟩ :=
      (L1Conv.integrable_val f₁).exists_hasCompactSupport_integral_sub_le
        (by
          have hpos : 0 < ‖ψ f₁‖ := norm_pos_iff.mpr hf₁
          have hnorm_pos : 0 < ‖ψ‖ + 1 := by positivity
          exact div_pos hpos (mul_pos two_pos hnorm_pos))
    have hg0_cont : Continuous g0 := hg0_cont_all.1
    let f₀ := L1Conv.ofIntegrable (hg0_cont.integrable_of_hasCompactSupport (μ := volume) hg0_supp)
    have hf₀_ne : ψ f₀ ≠ 0 := by
      intro h0
      have hdist : ‖f₁ - f₀‖ ≤ ‖ψ f₁‖ / (2 * (‖ψ‖ + 1)) := by
        have hdiff : f₁ - f₀ = L1Conv.ofIntegrable
            ((L1Conv.integrable_val f₁).sub (hg0_cont.integrable_of_hasCompactSupport (μ := volume) hg0_supp)) := by
          apply L1Conv.ext; apply Lp.ext; rw [L1Conv.val_sub]
          filter_upwards [Lp.coeFn_sub f₁.val f₀.val,
            L1Conv.coeFn_ofIntegrable (hg0_cont.integrable_of_hasCompactSupport (μ := volume) hg0_supp),
            L1Conv.coeFn_ofIntegrable ((L1Conv.integrable_val f₁).sub (hg0_cont.integrable_of_hasCompactSupport (μ := volume) hg0_supp))]
            with x h1 h2 h3
          simp only [Pi.sub_apply] at h1 h3
          rw [h1, h2, ← h3]
        rw [hdiff, L1Conv.norm_ofIntegrable]
        exact hg0_close
      have hle : ‖ψ f₁‖ ≤ ‖ψ‖ * ‖f₁ - f₀‖ := by
        calc ‖ψ f₁‖ = ‖ψ (f₁ - f₀)‖ := by rw [map_sub, h0, sub_zero]
          _ ≤ ‖ψ‖ * ‖f₁ - f₀‖ := ψ.le_opNorm _
      have hlt : ‖ψ‖ * ‖f₁ - f₀‖ < ‖ψ f₁‖ := by
        have hpos : 0 < ‖ψ f₁‖ := norm_pos_iff.mpr hf₁
        calc ‖ψ‖ * ‖f₁ - f₀‖ ≤ ‖ψ‖ * (‖ψ f₁‖ / (2 * (‖ψ‖ + 1))) :=
              mul_le_mul_of_nonneg_left hdist (norm_nonneg _)
          _ < (‖ψ‖ + 1) * (‖ψ f₁‖ / (2 * (‖ψ‖ + 1))) := by
              nlinarith [div_pos hpos (mul_pos two_pos (show (0 : ℝ) < ‖ψ‖ + 1 by positivity))]
          _ = ‖ψ f₁‖ / 2 := by field_simp
          _ < ‖ψ f₁‖ := half_lt_self hpos
      linarith
    have hcont_tr : Continuous (fun y : ℝ => translate y f₀) :=
      continuous_translate_of_compact_continuous hg0_cont hg0_supp
    let χ : ℝ → ℂ := fun y => ψ (translate y f₀) / ψ f₀
    have hχ_cont : Continuous χ := (hψ_cont.comp hcont_tr).div_const _
    have hχ_0 : χ 0 = 1 := by simp [χ, translate_zero, div_self hf₀_ne]
    have hχ_tr : ∀ y g, ψ (translate y g) = χ y * ψ g := by
      intro y g
      have h1 : ψ (translate y f₀) * ψ g = ψ f₀ * ψ (translate y g) := by
        calc ψ (translate y f₀) * ψ g = ψ (translate y f₀ * g) := (hψ_mul _ _).symm
          _ = ψ (translate y (f₀ * g)) := by rw [translate_mul]
          _ = ψ (translate y (g * f₀)) := by rw [mul_comm]
          _ = ψ (translate y g * f₀) := by rw [translate_mul]
          _ = ψ (f₀ * translate y g) := by rw [mul_comm]
          _ = ψ f₀ * ψ (translate y g) := hψ_mul _ _
      simp only [χ]
      field_simp [hf₀_ne]
      rw [mul_comm, h1]
    have hχ_mul : ∀ x y, χ (x + y) = χ x * χ y := by
      intro x y
      simp only [χ, translate_add, hχ_tr x (translate y f₀)]
      field_simp [hf₀_ne]
    have hχ_norm : ∀ y, ‖χ y‖ = 1 := by
      have hbdd : ∀ y, ‖χ y‖ ≤ ‖ψ‖ * ‖f₀‖ / ‖ψ f₀‖ := by
        intro y
        rw [norm_div]
        refine div_le_div_of_nonneg_right ?_ (norm_nonneg _)
        calc ‖ψ (translate y f₀)‖ ≤ ‖ψ‖ * ‖translate y f₀‖ := ψ.le_opNorm _
          _ = ‖ψ‖ * ‖f₀‖ := by rw [norm_translate]
      have hle1 : ∀ y, ‖χ y‖ ≤ 1 := by
        intro y
        by_contra hgt
        push Not at hgt
        set C := ‖ψ‖ * ‖f₀‖ / ‖ψ f₀‖
        have hpow_all : ∀ k : ℕ, ‖χ ((k : ℝ) * y)‖ = ‖χ y‖ ^ k := by
          intro k
          induction k with
          | zero => simp [hχ_0]
          | succ n ih =>
            rw [Nat.cast_succ, add_mul, one_mul, hχ_mul, norm_mul, ih, pow_succ]
        obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (show (0 : ℝ) < 1 / (max C 0 + 1) by positivity)
          (inv_lt_one_of_one_lt₀ hgt)
        have hleC := hbdd ((k : ℝ) * y)
        rw [hpow_all k] at hleC
        have hpos : 0 < ‖χ y‖ ^ k := pow_pos (lt_trans zero_lt_one hgt) k
        have hmaxpos : 0 < max C 0 + 1 := by positivity
        have hk' : (‖χ y‖ ^ k)⁻¹ < (max C 0 + 1)⁻¹ := by
          simpa [inv_pow, one_div] using hk
        have hgtC : max C 0 + 1 < ‖χ y‖ ^ k :=
          (inv_lt_inv₀ hpos hmaxpos).mp hk'
        linarith [le_max_left C 0]
      intro y
      have h1 := hle1 y
      have h2 := hle1 (-y)
      have hprod : ‖χ y‖ * ‖χ (-y)‖ = 1 := by
        rw [← norm_mul, ← hχ_mul, add_neg_cancel, hχ_0, norm_one]
      nlinarith [norm_nonneg (χ y), norm_nonneg (χ (-y))]
    obtain ⟨t, ht⟩ := continuous_hom_unit_circle_eq_exp hχ_cont hχ_0 hχ_mul hχ_norm
    refine ⟨t, fun c f => ?_⟩
    rw [hφ_mk]
    congr 1
    have hint_boch : Integrable (fun y : ℝ => ((f.val : ℝ → ℂ) y) • translate y f₀) := by
      refine Integrable.mono' ((L1Conv.integrable_val f).norm.mul_const ‖f₀‖) ?_ ?_
      · exact (L1Conv.integrable_val f).aestronglyMeasurable.smul hcont_tr.aestronglyMeasurable
      · exact ae_of_all _ fun y => by rw [norm_smul, norm_translate]
    have hboch := mul_eq_bochner_integral_translate f f₀ hcont_tr
    have happ : ψ (f * f₀) = ∫ y : ℝ, ψ (((f.val : ℝ → ℂ) y) • translate y f₀) := by
      rw [hboch, ContinuousLinearMap.integral_comp_comm ψ hint_boch]
    rw [hψ_mul] at happ
    have hrhs : (∫ y : ℝ, ψ (((f.val : ℝ → ℂ) y) • translate y f₀)) =
        (∫ y : ℝ, Complex.exp (Complex.I * (t : ℂ) * (y : ℂ)) * (f.val : ℝ → ℂ) y) * ψ f₀ := by
      rw [← integral_mul_const]
      congr 1; ext y
      rw [map_smul, smul_eq_mul, hχ_tr y f₀, ht y]
      ring
    rw [hrhs] at happ
    exact mul_right_cancel₀ hf₀_ne happ

/-! ### Part 3: Matrix Banach algebra over `BAlg` and exponential spectral decay -/

section MatrixDecay

noncomputable local instance (priority := high) instMatrixLinftyOpNormedRing {n : ℕ} {α : Type*}
    [NormedRing α] : NormedRing (Matrix (Fin n) (Fin n) α) :=
  Matrix.linftyOpNormedRing

noncomputable local instance (priority := high) instMatrixLinftyOpNormedAlgebra {n : ℕ} {𝕜 α : Type*}
    [NormedField 𝕜] [NormedRing α] [NormedAlgebra 𝕜 α] :
    NormedAlgebra 𝕜 (Matrix (Fin n) (Fin n) α) :=
  Matrix.linftyOpNormedAlgebra

/-- Completeness of `Matrix (Fin n) (Fin n) α` with the `linftyOp` norm when `α` is complete. -/
local instance (priority := high) instCompleteSpaceMatrixLinftyOp {n : ℕ} {α : Type*} [NormedRing α] [CompleteSpace α] :
    @CompleteSpace (Matrix (Fin n) (Fin n) α) Matrix.linftyOpNormedRing.toUniformSpace := by
  have h1 : ∀ M : Matrix (Fin n) (Fin n) α, ∀ i j : Fin n, ‖M i j‖ ≤ ‖M‖ := by
    intro M i j
    rw [Matrix.linfty_opNorm_def]
    have hnn : ‖M i j‖₊ ≤ Finset.univ.sup (fun r : Fin n => ∑ k : Fin n, ‖M r k‖₊) :=
      le_trans (Finset.single_le_sum (f := fun k : Fin n => ‖M i k‖₊) (fun _ _ => bot_le) (Finset.mem_univ j))
        (Finset.le_sup (f := fun r : Fin n => ∑ k : Fin n, ‖M r k‖₊) (Finset.mem_univ i))
    exact_mod_cast hnn
  have hbound : ∀ M : Matrix (Fin n) (Fin n) α, ∀ ε : ℝ, 0 < ε →
      (∀ i j : Fin n, ‖M i j‖ < ε / ((n : ℝ) + 1)) → ‖M‖ < ε := by
    intro M ε hε hM
    rw [Matrix.linfty_opNorm_def]
    have hnn : (Finset.univ.sup (fun i : Fin n => ∑ j : Fin n, ‖M i j‖₊) : ℝ≥0) ≤
        ⟨(n : ℝ) * (ε / ((n : ℝ) + 1)), by positivity⟩ := by
      refine Finset.sup_le fun i _ => ?_
      change ((∑ j : Fin n, ‖M i j‖₊ : ℝ≥0) : ℝ) ≤ (n : ℝ) * (ε / ((n : ℝ) + 1))
      rw [NNReal.coe_sum]
      calc ∑ j : Fin n, (‖M i j‖₊ : ℝ)
          ≤ ∑ _j : Fin n, (ε / ((n : ℝ) + 1)) :=
            Finset.sum_le_sum fun j _ => (hM i j).le
        _ = (n : ℝ) * (ε / ((n : ℝ) + 1)) := by simp
    have hsup : ((Finset.univ.sup (fun i : Fin n => ∑ j : Fin n, ‖M i j‖₊) : ℝ≥0) : ℝ) ≤
        (n : ℝ) * (ε / ((n : ℝ) + 1)) := hnn
    have hlt2 : (n : ℝ) * (ε / ((n : ℝ) + 1)) < ((n : ℝ) + 1) * (ε / ((n : ℝ) + 1)) := by
      nlinarith [div_pos hε (show (0 : ℝ) < (n : ℝ) + 1 by positivity)]
    rw [mul_div_cancel₀ ε (by positivity)] at hlt2
    linarith
  refine Metric.complete_of_cauchySeq_tendsto fun u hu => ?_
  have hentry : ∀ i j : Fin n, CauchySeq (fun k => u k i j) := by
    intro i j
    rw [Metric.cauchySeq_iff] at hu ⊢
    intro ε hε
    obtain ⟨N, hN⟩ := hu ε hε
    refine ⟨N, fun m hm k hk => ?_⟩
    rw [dist_eq_norm]
    exact lt_of_le_of_lt (h1 (u m - u k) i j) (by simpa [dist_eq_norm] using hN m hm k hk)
  choose L hL using fun i j => cauchySeq_tendsto_of_complete (hentry i j)
  refine ⟨Matrix.of L, ?_⟩
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hN_all : ∀ i j : Fin n, ∃ N : ℕ, ∀ k ≥ N, ‖u k i j - L i j‖ < ε / ((n : ℝ) + 1) := by
    intro i j
    have := Metric.tendsto_atTop.mp (hL i j) (ε / ((n : ℝ) + 1)) (by positivity)
    simpa [dist_eq_norm] using this
  choose N hN using hN_all
  refine ⟨Finset.univ.sup fun p : Fin n × Fin n => N p.1 p.2, fun k hk => ?_⟩
  rw [dist_eq_norm]
  refine hbound (u k - Matrix.of L) ε hε fun i j => ?_
  have hkij : N i j ≤ k :=
    le_trans (Finset.le_sup (f := fun p : Fin n × Fin n => N p.1 p.2) (Finset.mem_univ (i, j))) hk
  simpa using hN i j k hkij

noncomputable local instance instNormedAlgebraRatMatrixLinftyOp {n : ℕ} {α : Type*}
    [NormedRing α] [NormedAlgebra ℂ α] :
    NormedAlgebra ℚ (Matrix (Fin n) (Fin n) α) :=
  NormedAlgebra.restrictScalars ℚ ℂ (Matrix (Fin n) (Fin n) α)

/-- For a complex square matrix `C`, every eigenvalue of `exp C` is `exp λ` for some `λ ∈ spectrum ℂ C`. -/
lemma norm_le_exp_of_mem_spectrum_exp_matrix {n : ℕ} [NeZero n]
    (C : Matrix (Fin n) (Fin n) ℂ) {ε : ℝ}
    (hspec : ∀ z ∈ spectrum ℂ C, z.re ≤ -ε) :
    ∀ w ∈ spectrum ℂ (NormedSpace.exp C), ‖w‖ ≤ Real.exp (-ε) := by
  intro w hw
  set E := NormedSpace.exp C
  have hdet0 : (algebraMap ℂ (Matrix (Fin n) (Fin n) ℂ) w - E).det = 0 := by
    by_contra hne
    have hu : IsUnit (algebraMap ℂ (Matrix (Fin n) (Fin n) ℂ) w - E) :=
      (Matrix.isUnit_iff_isUnit_det _).mpr (Ne.isUnit hne)
    exact hw hu
  let T_C : Module.End ℂ (Fin n → ℂ) := Matrix.toLin' C
  let T_E : Module.End ℂ (Fin n → ℂ) := Matrix.toLin' E
  let V : Submodule ℂ (Fin n → ℂ) := LinearMap.ker (T_E - w • LinearMap.id)
  have hV_nontriv : Nontrivial V := by
    have hdet' : (E - w • (1 : Matrix (Fin n) (Fin n) ℂ)).det = 0 := by
      have : E - w • (1 : Matrix (Fin n) (Fin n) ℂ) = -(algebraMap ℂ _ w - E) := by
        simp [Algebra.algebraMap_eq_smul_one]
      rw [this, Matrix.det_neg, hdet0, mul_zero]
    obtain ⟨v, hv_ne, hv_eq⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet'
    refine ⟨⟨⟨v, ?_⟩, 0, ?_⟩⟩
    · simp only [V, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply,
        LinearMap.id_apply, T_E, Matrix.toLin'_apply]
      have hmv : (E - w • (1 : Matrix (Fin n) (Fin n) ℂ)).mulVec v = 0 := hv_eq
      rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec] at hmv
      exact hmv
    · intro h; apply hv_ne; exact congr_arg Subtype.val h
  have hcomm : C * E = E * C :=
    (Commute.exp_right (Commute.refl C)).eq
  have hinv : ∀ v ∈ V, T_C v ∈ V := by
    intro v hv
    simp only [V, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply,
      LinearMap.id_apply, sub_eq_zero, T_E, T_C, Matrix.toLin'_apply] at hv ⊢
    calc E.mulVec (C.mulVec v) = (E * C).mulVec v := Matrix.mulVec_mulVec v E C
      _ = (C * E).mulVec v := by rw [hcomm]
      _ = C.mulVec (E.mulVec v) := (Matrix.mulVec_mulVec v C E).symm
      _ = C.mulVec (w • v) := by rw [hv]
      _ = w • C.mulVec v := Matrix.mulVec_smul C w v
  let T_res : Module.End ℂ V := T_C.restrict hinv
  obtain ⟨μ, hμ⟩ := T_res.exists_eigenvalue
  obtain ⟨⟨v, hvV⟩, hv_eig⟩ := hμ.exists_hasEigenvector
  have hv_ne0 : (⟨v, hvV⟩ : V) ≠ 0 := hv_eig.2
  have hv_ne : v ≠ 0 := fun h => hv_ne0 (Subtype.ext h)
  have hCv : C.mulVec v = μ • v := by
    have := congr_arg Subtype.val hv_eig.apply_eq_smul
    simpa [T_res, T_C, Matrix.toLin'_apply] using this
  have hEv : E.mulVec v = w • v := by
    simp only [V, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply,
      LinearMap.id_apply, sub_eq_zero, T_E, Matrix.toLin'_apply] at hvV
    exact hvV
  have hpow : ∀ k : ℕ, (C ^ k).mulVec v = (μ ^ k) • v := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_smul, hCv, smul_smul, pow_succ', mul_comm]
  have hEv_exp : E.mulVec v = Complex.exp μ • v := by
    have hsum : HasSum (fun k : ℕ => ((k.factorial : ℂ)⁻¹ • C ^ k)) E := by
      have hs := NormedSpace.expSeries_hasSum_exp (𝕂 := ℚ) C
      refine hs.congr_fun fun k => ?_
      rw [NormedSpace.expSeries_apply_eq]
      ext i j; simp [Rat.smul_def]
    let evalV : Matrix (Fin n) (Fin n) ℂ →L[ℂ] (Fin n → ℂ) :=
      LinearMap.toContinuousLinearMap
        { toFun := fun M => M.mulVec v
          map_add' := fun M₁ M₂ => Matrix.add_mulVec M₁ M₂ v
          map_smul' := fun c M => by simp [Matrix.smul_mulVec] }
    have hsum1 : HasSum (fun k : ℕ => (((k.factorial : ℂ)⁻¹ * μ ^ k) • v)) (E.mulVec v) := by
      have := hsum.map evalV evalV.continuous
      refine this.congr_fun fun k => ?_
      simp only [Function.comp_apply, evalV, LinearMap.coe_toContinuousLinearMap',
        LinearMap.coe_mk, AddHom.coe_mk, Matrix.smul_mulVec, hpow k, smul_smul]
    have hsum2 : HasSum (fun k : ℕ => (((k.factorial : ℂ)⁻¹ * μ ^ k) • v)) (Complex.exp μ • v) := by
      have hexp_sum : HasSum (fun k : ℕ => (k.factorial : ℂ)⁻¹ * μ ^ k) (Complex.exp μ) := by
        simpa [Complex.exp_eq_exp_ℂ, div_eq_inv_mul] using
          (NormedSpace.expSeries_div_hasSum_exp μ)
      exact hexp_sum.smul_const v
    exact hsum1.unique hsum2
  have hw_eq : w = Complex.exp μ := by
    have hdiff : (w - Complex.exp μ) • v = 0 := by
      rw [sub_smul, ← hEv, ← hEv_exp, sub_self]
    exact sub_eq_zero.mp ((smul_eq_zero.mp hdiff).resolve_right hv_ne)
  have hμ_spec : μ ∈ spectrum ℂ C := by
    intro hu
    have hdet_ne : (algebraMap ℂ (Matrix (Fin n) (Fin n) ℂ) μ - C).det ≠ 0 :=
      (Matrix.isUnit_iff_isUnit_det _).mp hu |>.ne_zero
    have hmv : (algebraMap ℂ (Matrix (Fin n) (Fin n) ℂ) μ - C).mulVec v = 0 := by
      rw [Algebra.algebraMap_eq_smul_one, Matrix.sub_mulVec, Matrix.smul_mulVec,
        Matrix.one_mulVec, hCv, sub_self]
    exact hdet_ne (Matrix.exists_mulVec_eq_zero_iff.mp ⟨v, hv_ne, hmv⟩)
  rw [hw_eq, Complex.norm_exp]
  exact Real.exp_le_exp.mpr (hspec μ hμ_spec)

/-- Main Banach algebra decay theorem: if `L : Matrix (Fin n) (Fin n) BAlg` has
`Re σ(χ(L)) ≤ -ε` for every character `χ` of `BAlg`, then `‖exp(τ • L)‖ → 0` as `τ → ∞`. -/
theorem tendsto_norm_exp_matrix_BAlg {n : ℕ} [NeZero n]
    (L : Matrix (Fin n) (Fin n) BAlg) {ε : ℝ} (hε : 0 < ε)
    (hspec : ∀ (φ : WeakDual.characterSpace ℂ BAlg),
      ∀ z ∈ spectrum ℂ (L.map (φ : BAlg → ℂ)), z.re ≤ -ε) :
    Tendsto (fun τ : ℝ => ‖NormedSpace.exp ((τ : ℂ) • L)‖) atTop (𝓝 0) := by
  have hE_spec : ∀ w ∈ spectrum ℂ (NormedSpace.exp L), ‖w‖ ≤ Real.exp (-ε) := by
    intro w hw
    have hdet_nu : ¬ IsUnit (algebraMap ℂ (Matrix (Fin n) (Fin n) BAlg) w - NormedSpace.exp L).det := by
      intro hu
      exact hw ((Matrix.isUnit_iff_isUnit_det _).mpr hu)
    obtain ⟨φ, hφ0⟩ := WeakDual.CharacterSpace.exists_apply_eq_zero hdet_nu
    let Φ : Matrix (Fin n) (Fin n) BAlg →ₐ[ℂ] Matrix (Fin n) (Fin n) ℂ :=
      { toFun := fun M => M.map (φ : BAlg → ℂ)
        map_one' := by
          ext i j; simp only [Matrix.map_apply, Matrix.one_apply]
          split_ifs <;> simp
        map_mul' := fun M N => by
          ext i j; simp [Matrix.map_apply, Matrix.mul_apply, map_sum, map_mul]
        map_zero' := by ext i j; simp
        map_add' := fun M N => by ext i j; simp
        commutes' := fun c => by
          ext i j
          simp only [Algebra.algebraMap_eq_smul_one, Matrix.map_apply, Matrix.smul_apply,
            Matrix.one_apply, smul_eq_mul]
          split_ifs with h
          · subst h; simp
          · simp }
    have hΦ_cont : Continuous Φ := by
      let φCLM : BAlg →L[ℂ] ℂ := φ.1
      have hlip : ∀ M : Matrix (Fin n) (Fin n) BAlg, ‖Φ M‖ ≤ ‖φCLM‖ * ‖M‖ := by
        intro M
        rw [Matrix.linfty_opNorm_def, Matrix.linfty_opNorm_def]
        have hnn : Finset.univ.sup (fun i : Fin n => ∑ j : Fin n, ‖φCLM (M i j)‖₊) ≤
            ‖φCLM‖₊ * Finset.univ.sup (fun i : Fin n => ∑ j : Fin n, ‖M i j‖₊) := by
          refine Finset.sup_le fun i _ => ?_
          calc ∑ j : Fin n, ‖φCLM (M i j)‖₊
              ≤ ∑ j : Fin n, ‖φCLM‖₊ * ‖M i j‖₊ :=
                Finset.sum_le_sum fun j _ => φCLM.le_opNNNorm (M i j)
            _ = ‖φCLM‖₊ * ∑ j : Fin n, ‖M i j‖₊ := (Finset.mul_sum _ _ _).symm
            _ ≤ ‖φCLM‖₊ * Finset.univ.sup (fun r : Fin n => ∑ j : Fin n, ‖M r j‖₊) :=
                mul_le_mul_of_nonneg_left
                  (Finset.le_sup (f := fun r : Fin n => ∑ j : Fin n, ‖M r j‖₊) (Finset.mem_univ i))
                  bot_le
        exact_mod_cast hnn
      exact (LinearMap.mkContinuous Φ.toLinearMap ‖φCLM‖ hlip).continuous
    have hΦ_exp : Φ (NormedSpace.exp L) = NormedSpace.exp (Φ L) :=
      NormedSpace.map_exp Φ hΦ_cont L
    have hw_in : w ∈ spectrum ℂ (NormedSpace.exp (Φ L)) := by
      intro hu
      have hdet_ne : (algebraMap ℂ (Matrix (Fin n) (Fin n) ℂ) w - NormedSpace.exp (Φ L)).det ≠ 0 :=
        (Matrix.isUnit_iff_isUnit_det _).mp hu |>.ne_zero
      have hdet_eq : (algebraMap ℂ (Matrix (Fin n) (Fin n) ℂ) w - NormedSpace.exp (Φ L)).det =
          φ (algebraMap ℂ (Matrix (Fin n) (Fin n) BAlg) w - NormedSpace.exp L).det := by
        have hsub : algebraMap ℂ (Matrix (Fin n) (Fin n) ℂ) w - NormedSpace.exp (Φ L) =
            (algebraMap ℂ (Matrix (Fin n) (Fin n) BAlg) w - NormedSpace.exp L).map
              (WeakDual.CharacterSpace.equivAlgHom φ).toRingHom := by
          rw [← hΦ_exp]
          ext i j
          simp only [Matrix.sub_apply, Matrix.map_apply, Algebra.algebraMap_eq_smul_one,
            Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, Φ, AlgHom.coe_mk, RingHom.coe_mk,
            MonoidHom.coe_mk, OneHom.coe_mk, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
            WeakDual.CharacterSpace.equivAlgHom_coe]
          split_ifs <;> simp
        rw [hsub]
        exact (RingHom.map_det (WeakDual.CharacterSpace.equivAlgHom φ).toRingHom _).symm
      rw [hdet_eq, hφ0] at hdet_ne
      exact hdet_ne rfl
    exact norm_le_exp_of_mem_spectrum_exp_matrix (Φ L) (hspec φ) w hw_in
  have hr_le : spectralRadius ℂ (NormedSpace.exp L) ≤ ENNReal.ofReal (Real.exp (-ε)) := by
    rw [spectralRadius]
    refine iSup₂_le fun w hw => ?_
    rw [← ENNReal.ofReal_coe_nnreal]
    exact ENNReal.ofReal_le_ofReal (hE_spec w hw)
  set r : ℝ := (Real.exp (-ε) + 1) / 2
  have hexp_lt1 : Real.exp (-ε) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hr_pos : 0 < r := by positivity
  have hr_lt1 : r < 1 := by simp only [r]; linarith
  have hsr_lt : spectralRadius ℂ (NormedSpace.exp L) < ENNReal.ofReal r := by
    refine lt_of_le_of_lt hr_le ?_
    exact (ENNReal.ofReal_lt_ofReal_iff hr_pos).mpr (by simp only [r]; linarith)
  have hgelf := spectrum.pow_nnnorm_pow_one_div_tendsto_nhds_spectralRadius (NormedSpace.exp L)
  have hev : ∀ᶠ k : ℕ in atTop, ((‖(NormedSpace.exp L) ^ k‖₊ : ℝ≥0∞) ^ (1 / (k : ℝ))) < ENNReal.ofReal r :=
    hgelf.eventually (Iio_mem_nhds hsr_lt)
  have hev_pow : ∀ᶠ k : ℕ in atTop, ‖(NormedSpace.exp L) ^ k‖ ≤ r ^ k := by
    filter_upwards [hev, eventually_gt_atTop 0] with k hk hk0
    have hkR : (0 : ℝ) < k := Nat.cast_pos.mpr hk0
    have hnn : (‖(NormedSpace.exp L) ^ k‖₊ : ℝ) ^ (1 / (k : ℝ)) < r := by
      have h1 : ENNReal.ofReal ((‖(NormedSpace.exp L) ^ k‖₊ : ℝ) ^ (1 / (k : ℝ))) < ENNReal.ofReal r := by
        rw [← ENNReal.ofReal_rpow_of_nonneg (NNReal.coe_nonneg _) (by positivity),
          ENNReal.ofReal_coe_nnreal]
        exact hk
      exact (ENNReal.ofReal_lt_ofReal_iff hr_pos).mp h1
    have h2 : ((‖(NormedSpace.exp L) ^ k‖₊ : ℝ) ^ (1 / (k : ℝ))) ^ (k : ℝ) ≤ r ^ (k : ℝ) :=
      Real.rpow_le_rpow (Real.rpow_nonneg (NNReal.coe_nonneg _) _) hnn.le hkR.le
    rw [← Real.rpow_mul (NNReal.coe_nonneg _), one_div_mul_cancel hkR.ne', Real.rpow_one,
      Real.rpow_natCast] at h2
    exact h2
  obtain ⟨N, hN⟩ := eventually_atTop.mp hev_pow
  have hbound : ∀ᶠ τ : ℝ in atTop, ‖NormedSpace.exp ((τ : ℂ) • L)‖ ≤
      r ^ ⌊τ⌋₊ * Real.exp ‖L‖ := by
    filter_upwards [eventually_ge_atTop (N : ℝ)] with τ hτ
    have hτ0 : 0 ≤ τ := le_trans (Nat.cast_nonneg N) hτ
    set k := ⌊τ⌋₊
    set s := τ - (k : ℝ)
    have hkN : N ≤ k := Nat.le_floor hτ
    have hs0 : 0 ≤ s := sub_nonneg.mpr (Nat.floor_le hτ0)
    have hs1 : s ≤ 1 := by
      have := Nat.lt_floor_add_one τ
      linarith
    have hsplit : (τ : ℂ) • L = (k : ℂ) • L + (s : ℂ) • L := by
      rw [← add_smul]; congr 1; norm_cast; ring
    have hcomm : Commute ((k : ℂ) • L) ((s : ℂ) • L) :=
      (Commute.refl L).smul_left _ |>.smul_right _
    have hexp_add : NormedSpace.exp ((k : ℂ) • L + (s : ℂ) • L) =
        NormedSpace.exp ((k : ℂ) • L) * NormedSpace.exp ((s : ℂ) • L) :=
      NormedSpace.exp_add_of_commute hcomm
    rw [hsplit, hexp_add]
    have hpow_eq : NormedSpace.exp ((k : ℂ) • L) = (NormedSpace.exp L) ^ k := by
      clear hkN hs0 hs1 hsplit hcomm hexp_add
      induction k with
      | zero => simp [NormedSpace.exp_zero]
      | succ m ih =>
        rw [Nat.cast_succ, add_smul, one_smul]
        have hc : Commute ((m : ℂ) • L) L := (Commute.refl L).smul_left _
        have ha : NormedSpace.exp ((m : ℂ) • L + L) = NormedSpace.exp ((m : ℂ) • L) * NormedSpace.exp L :=
          NormedSpace.exp_add_of_commute hc
        rw [ha, ih, pow_succ]
    have h1_le : ‖(1 : Matrix (Fin n) (Fin n) BAlg)‖ ≤ 1 := by
      rw [Matrix.linfty_opNorm_def]
      have hnn : Finset.univ.sup (fun i : Fin n => ∑ j : Fin n, ‖(1 : Matrix (Fin n) (Fin n) BAlg) i j‖₊) ≤ 1 := by
        refine Finset.sup_le fun i _ => ?_
        have : ∑ j : Fin n, ‖(1 : Matrix (Fin n) (Fin n) BAlg) i j‖₊ = ‖(1 : BAlg)‖₊ := by
          rw [Finset.sum_eq_single i]
          · simp
          · intro j _ hji; simp [Ne.symm hji]
          · intro hi; exact absurd (Finset.mem_univ i) hi
        rw [this]
        have h1B : ‖(1 : BAlg)‖ ≤ 1 := by
          have h1eq : (1 : BAlg) = WithLp.toLp 1 (Unitization.inl 1) := by
            apply WithLp.ofLp_injective 1; rfl
          rw [h1eq, WithLp.unitization_norm_def]
          simp
        exact_mod_cast h1B
      exact_mod_cast hnn
    have hs_bound : ‖NormedSpace.exp ((s : ℂ) • L)‖ ≤ Real.exp ‖L‖ := by
      have hsum_s := NormedSpace.expSeries_hasSum_exp (𝕂 := ℚ) ((s : ℂ) • L)
      have htend := hsum_s.tendsto_sum_nat.norm
      have hmaj : Summable (fun m : ℕ => ‖L‖ ^ m / (m.factorial : ℝ)) :=
        Real.summable_pow_div_factorial ‖L‖
      refine le_of_tendsto htend (Eventually.of_forall fun N => ?_)
      calc ‖∑ m ∈ Finset.range N, (NormedSpace.expSeries ℚ (Matrix (Fin n) (Fin n) BAlg) m) (fun _ => (s : ℂ) • L)‖
          ≤ ∑ m ∈ Finset.range N, ‖(NormedSpace.expSeries ℚ (Matrix (Fin n) (Fin n) BAlg) m) (fun _ => (s : ℂ) • L)‖ :=
            norm_sum_le _ _
        _ ≤ ∑ m ∈ Finset.range N, ‖L‖ ^ m / (m.factorial : ℝ) := by
            refine Finset.sum_le_sum fun m _ => ?_
            rw [NormedSpace.expSeries_apply_eq]
            have hsmul : ((m.factorial : ℚ)⁻¹ : ℚ) • ((s : ℂ) • L) ^ m =
                ((m.factorial : ℂ)⁻¹ : ℂ) • ((s : ℂ) • L) ^ m := by
              rw [← IsScalarTower.algebraMap_smul ℂ ((m.factorial : ℚ)⁻¹) (((s : ℂ) • L) ^ m)]
              simp
            rw [hsmul, norm_smul, norm_inv, Complex.norm_natCast, ← div_eq_inv_mul]
            refine div_le_div_of_nonneg_right ?_ (by positivity)
            cases m with
            | zero => simpa using h1_le
            | succ m =>
              calc ‖((s : ℂ) • L) ^ (m + 1)‖ ≤ ‖(s : ℂ) • L‖ ^ (m + 1) := norm_pow_le' _ (Nat.succ_pos m)
                _ = (s * ‖L‖) ^ (m + 1) := by rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hs0]
                _ ≤ (1 * ‖L‖) ^ (m + 1) := pow_le_pow_left₀ (mul_nonneg hs0 (norm_nonneg _))
                    (mul_le_mul_of_nonneg_right hs1 (norm_nonneg _)) (m + 1)
                _ = ‖L‖ ^ (m + 1) := by rw [one_mul]
        _ ≤ ∑' m : ℕ, ‖L‖ ^ m / (m.factorial : ℝ) :=
            hmaj.sum_le_tsum (Finset.range N) (fun m _ => by positivity)
        _ = Real.exp ‖L‖ := by rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
    calc ‖NormedSpace.exp ((k : ℂ) • L) * NormedSpace.exp ((s : ℂ) • L)‖
        ≤ ‖NormedSpace.exp ((k : ℂ) • L)‖ * ‖NormedSpace.exp ((s : ℂ) • L)‖ := norm_mul_le _ _
      _ ≤ r ^ k * Real.exp ‖L‖ := by
          rw [hpow_eq]
          exact mul_le_mul (hN k hkN) hs_bound (norm_nonneg _) (pow_nonneg hr_pos.le k)
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) hbound ?_
  have hrk : Tendsto (fun k : ℕ => r ^ k) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hr_pos.le hr_lt1
  have hfl : Tendsto (fun τ : ℝ => ⌊τ⌋₊) atTop atTop :=
    Filter.tendsto_atTop_atTop.mpr fun m => ⟨(m : ℝ), fun τ hτ => Nat.le_floor hτ⟩
  simpa using (hrk.comp hfl).mul_const (Real.exp ‖L‖)

end MatrixDecay

end OMA.P_mo_101969


namespace OMA.P_mo_101969

open Filter MeasureTheory Set Topology
open scoped BigOperators Convolution ENNReal NNReal

/-! ### Part 4: Concrete real convolution semigroup `E_t = exp(t A) δ_0 + K_t` -/

section ElementwiseHelper
open scoped Matrix.Norms.Elementwise

lemma exists_entry_bound_of_isBounded {n : ℕ} {h : ℝ → Matrix (Fin n) (Fin n) ℝ}
    (hh_bdd_range : Bornology.IsBounded (Set.range h)) :
    ∃ Mh : ℝ, 0 ≤ Mh ∧ ∀ x i j, |h x i j| ≤ Mh := by
  obtain ⟨C, hC⟩ := hh_bdd_range.subset_closedBall (0 : Matrix (Fin n) (Fin n) ℝ)
  refine ⟨max C 0, le_max_right C 0, fun x i j => ?_⟩
  have hx : h x ∈ Metric.closedBall (0 : Matrix (Fin n) (Fin n) ℝ) C := hC ⟨x, rfl⟩
  rw [Metric.mem_closedBall, dist_zero_right] at hx
  have hle : |h x i j| ≤ C := by
    have hC0 : 0 ≤ C := le_trans (norm_nonneg (h x)) hx
    have h1 := (Matrix.norm_le_iff hC0).mp hx i j
    rwa [Real.norm_eq_abs] at h1
  exact le_trans hle (le_max_left C 0)

end ElementwiseHelper

section RealKernel

noncomputable local instance (priority := high) instMatrixLinftyOpNormedRing' {n : ℕ} {α : Type*}
    [NormedRing α] : NormedRing (Matrix (Fin n) (Fin n) α) :=
  Matrix.linftyOpNormedRing

noncomputable local instance (priority := high) instMatrixLinftyOpNormedAlgebra' {n : ℕ} {𝕜 α : Type*}
    [NormedField 𝕜] [NormedRing α] [NormedAlgebra 𝕜 α] :
    NormedAlgebra 𝕜 (Matrix (Fin n) (Fin n) α) :=
  Matrix.linftyOpNormedAlgebra

local instance (priority := high) instCompleteSpaceMatrixLinftyOp' {n : ℕ} {α : Type*}
    [NormedRing α] [CompleteSpace α] :
    @CompleteSpace (Matrix (Fin n) (Fin n) α) Matrix.linftyOpNormedRing.toUniformSpace :=
  instCompleteSpaceMatrixLinftyOp

noncomputable local instance instNormedAlgebraRatMatrixLinftyOpC {n : ℕ} {α : Type*}
    [NormedRing α] [NormedAlgebra ℂ α] :
    NormedAlgebra ℚ (Matrix (Fin n) (Fin n) α) :=
  NormedAlgebra.restrictScalars ℚ ℂ (Matrix (Fin n) (Fin n) α)

noncomputable local instance instNormedAlgebraRatMatrixLinftyOpR {n : ℕ} :
    NormedAlgebra ℚ (Matrix (Fin n) (Fin n) ℝ) :=
  NormedAlgebra.restrictScalars ℚ ℝ (Matrix (Fin n) (Fin n) ℝ)

lemma integrable_tsum_real {f : ℕ → ℝ → ℝ}
    (hf_meas : ∀ k, AEStronglyMeasurable (f k) volume)
    (hf_int : ∀ k, Integrable (f k) volume)
    (hsum : Summable (fun k => ∫ x : ℝ, ‖f k x‖)) :
    Integrable (fun x : ℝ => ∑' k : ℕ, f k x) volume := by
  refine ⟨AEStronglyMeasurable.tsum hf_meas, ?_⟩
  rw [HasFiniteIntegral]
  have hle : ∀ x : ℝ, ‖∑' k : ℕ, f k x‖ₑ ≤ ∑' k : ℕ, ‖f k x‖ₑ := by
    intro x
    by_cases hs : Summable (fun k => f k x)
    · by_cases hns : Summable (fun k => ‖f k x‖)
      · have h1 := norm_tsum_le_tsum_norm hns
        have h2 : ENNReal.ofReal ‖∑' k, f k x‖ ≤ ENNReal.ofReal (∑' k, ‖f k x‖) :=
          ENNReal.ofReal_le_ofReal h1
        rw [ofReal_norm, ENNReal.ofReal_tsum_of_nonneg (fun _ => norm_nonneg _) hns] at h2
        simpa only [ofReal_norm] using h2
      · have htop : (∑' k : ℕ, ‖f k x‖ₑ) = ⊤ := by
          by_contra hne
          have hfin : Summable (fun k => (‖f k x‖ₑ).toReal) :=
            ENNReal.summable_toReal hne
          exact hns (hfin.congr fun k => by simp)
        rw [htop]; exact le_top
    · rw [tsum_eq_zero_of_not_summable hs, enorm_zero]; exact bot_le
  calc ∫⁻ x : ℝ, ‖∑' k : ℕ, f k x‖ₑ
      ≤ ∫⁻ x : ℝ, ∑' k : ℕ, ‖f k x‖ₑ := lintegral_mono hle
    _ = ∑' k : ℕ, ∫⁻ x : ℝ, ‖f k x‖ₑ := lintegral_tsum fun k => (hf_meas k).enorm
    _ = ∑' k : ℕ, ENNReal.ofReal (∫ x : ℝ, ‖f k x‖) := by
        congr 1; ext k; exact (ofReal_integral_norm_eq_lintegral_enorm (hf_int k)).symm
    _ = ENNReal.ofReal (∑' k : ℕ, ∫ x : ℝ, ‖f k x‖) :=
        (ENNReal.ofReal_tsum_of_nonneg (fun k => integral_nonneg fun _ => norm_nonneg _) hsum).symm
    _ < ⊤ := ENNReal.ofReal_lt_top

lemma norm_exp_matrix_le {n : ℕ} {α : Type*} [NormedRing α] [NormedAlgebra ℝ α] [CompleteSpace α]
    (h1α : ‖(1 : α)‖ ≤ 1) (M : Matrix (Fin n) (Fin n) α) :
    ‖NormedSpace.exp M‖ ≤ Real.exp ‖M‖ := by
  have : NormedAlgebra ℚ (Matrix (Fin n) (Fin n) α) :=
    NormedAlgebra.restrictScalars ℚ ℝ (Matrix (Fin n) (Fin n) α)
  have h1M : ‖(1 : Matrix (Fin n) (Fin n) α)‖ ≤ 1 := by
    rw [Matrix.linfty_opNorm_def]
    have hnn : Finset.univ.sup (fun i : Fin n => ∑ j : Fin n, ‖(1 : Matrix (Fin n) (Fin n) α) i j‖₊) ≤ 1 := by
      refine Finset.sup_le fun i _ => ?_
      have : ∑ j : Fin n, ‖(1 : Matrix (Fin n) (Fin n) α) i j‖₊ = ‖(1 : α)‖₊ := by
        rw [Finset.sum_eq_single i]
        · simp
        · intro j _ hji; simp [Ne.symm hji]
        · intro hi; exact absurd (Finset.mem_univ i) hi
      rw [this]; exact_mod_cast h1α
    exact_mod_cast hnn
  have hsum := NormedSpace.expSeries_hasSum_exp (𝕂 := ℚ) M
  have htend := hsum.tendsto_sum_nat.norm
  have hmaj : Summable (fun m : ℕ => ‖M‖ ^ m / (m.factorial : ℝ)) :=
    Real.summable_pow_div_factorial ‖M‖
  refine le_of_tendsto htend (Eventually.of_forall fun N => ?_)
  calc ‖∑ m ∈ Finset.range N, (NormedSpace.expSeries ℚ (Matrix (Fin n) (Fin n) α) m) (fun _ => M)‖
      ≤ ∑ m ∈ Finset.range N, ‖(NormedSpace.expSeries ℚ (Matrix (Fin n) (Fin n) α) m) (fun _ => M)‖ :=
        norm_sum_le _ _
    _ ≤ ∑ m ∈ Finset.range N, ‖M‖ ^ m / (m.factorial : ℝ) := by
        refine Finset.sum_le_sum fun m _ => ?_
        rw [NormedSpace.expSeries_apply_eq]
        have hsmul : ((m.factorial : ℚ)⁻¹ : ℚ) • M ^ m = ((m.factorial : ℝ)⁻¹ : ℝ) • M ^ m := by
          rw [← IsScalarTower.algebraMap_smul ℝ ((m.factorial : ℚ)⁻¹) (M ^ m)]
          simp
        rw [hsmul, norm_smul, Real.norm_eq_abs, abs_inv, Nat.abs_cast, ← div_eq_inv_mul]
        refine div_le_div_of_nonneg_right ?_ (by positivity)
        cases m with
        | zero => simpa using h1M
        | succ m => exact norm_pow_le' _ (Nat.succ_pos m)
    _ ≤ ∑' m : ℕ, ‖M‖ ^ m / (m.factorial : ℝ) :=
        hmaj.sum_le_tsum (Finset.range N) (fun m _ => by positivity)
    _ = Real.exp ‖M‖ := by rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]

/-- Real matrix convolution `(F * G)(x) = ∫ u, F(x - u) * G(u) du` (entrywise). -/
noncomputable def matConv {n : ℕ} (F G : ℝ → Matrix (Fin n) (Fin n) ℝ) (x : ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => ∑ k : Fin n, ∫ u : ℝ, F (x - u) i k * G u k j

/-- Iterated convolution kernels `H k` corresponding to the L^1 part of `L^k = (A δ_0 + h)^k`. -/
noncomputable def HKernel {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (h : ℝ → Matrix (Fin n) (Fin n) ℝ) : ℕ → ℝ → Matrix (Fin n) (Fin n) ℝ
  | 0, _ => 0
  | k + 1, x => A * HKernel A h k x + h x * A ^ k + matConv h (HKernel A h k) x

/-- Helper: convolution of a continuous bounded function and an integrable function is continuous. -/
lemma continuous_real_conv {f g : ℝ → ℝ} (hfc : Continuous f)
    {Mf : ℝ} (hfb : ∀ x, |f x| ≤ Mf) (hg : Integrable g) :
    Continuous (fun x : ℝ => ∫ u : ℝ, f (x - u) * g u) := by
  refine continuous_of_dominated (bound := fun u => Mf * |g u|) ?_ ?_ (hg.norm.const_mul Mf) ?_
  · intro x
    exact ((hfc.comp (continuous_const.sub continuous_id)).aestronglyMeasurable).mul hg.aestronglyMeasurable
  · intro x
    exact ae_of_all _ fun u => by
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul_of_nonneg_right (hfb (x - u)) (abs_nonneg _)
  · exact ae_of_all _ fun u => (hfc.comp (continuous_id.sub continuous_const)).mul continuous_const

/-- Helper: convolution of two integrable real functions is integrable with L^1 norm ≤ ‖f‖₁ * ‖g‖₁. -/
lemma integrable_real_conv {f g : ℝ → ℝ} (hf : Integrable f) (hg : Integrable g) :
    Integrable (fun x : ℝ => ∫ u : ℝ, f (x - u) * g u) ∧
      (∫ x : ℝ, |∫ u : ℝ, f (x - u) * g u|) ≤ (∫ x : ℝ, |f x|) * (∫ x : ℝ, |g x|) := by
  have heq : (fun x : ℝ => ∫ u : ℝ, f (x - u) * g u) =
      (f ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] g) := by
    ext x
    exact (convolution_eq_swap (L := ContinuousLinearMap.mul ℝ ℝ) (f := f) (g := g) (μ := volume) (x := x)).symm
  have hint : Integrable (fun x : ℝ => ∫ u : ℝ, f (x - u) * g u) := by
    rw [heq]; exact hf.integrable_convolution (ContinuousLinearMap.mul ℝ ℝ) hg
  refine ⟨hint, ?_⟩
  have hprod : Integrable (fun p : ℝ × ℝ => |f (p.1 - p.2)| * |g p.2|) (volume.prod volume) := by
    have hci := hg.norm.convolution_integrand (ContinuousLinearMap.mul ℝ ℝ) hf.norm
    exact hci.congr (ae_of_all _ fun p => by
      simp [ContinuousLinearMap.mul_apply', Real.norm_eq_abs, mul_comm])
  have hle : ∀ x : ℝ, |∫ u : ℝ, f (x - u) * g u| ≤ ∫ u : ℝ, |f (x - u)| * |g u| := fun x => by
    calc |∫ u : ℝ, f (x - u) * g u|
        ≤ ∫ u : ℝ, |f (x - u) * g u| := by
          simpa [Real.norm_eq_abs] using norm_integral_le_integral_norm (fun u : ℝ => f (x - u) * g u)
      _ = ∫ u : ℝ, |f (x - u)| * |g u| := by simp_rw [abs_mul]
  calc ∫ x : ℝ, |∫ u : ℝ, f (x - u) * g u|
      ≤ ∫ x : ℝ, ∫ u : ℝ, |f (x - u)| * |g u| :=
        integral_mono hint.norm hprod.integral_prod_left hle
    _ = ∫ u : ℝ, ∫ x : ℝ, |f (x - u)| * |g u| := integral_integral_swap hprod
    _ = ∫ u : ℝ, (∫ x : ℝ, |f (x - u)|) * |g u| := by simp_rw [integral_mul_const]
      _ = ∫ u : ℝ, (∫ x : ℝ, |f x|) * |g u| := by
        congr 1; ext u; congr 1
        exact integral_sub_right_eq_self (μ := (volume : Measure ℝ)) (fun x => |f x|) u
    _ = (∫ x : ℝ, |f x|) * (∫ u : ℝ, |g u|) := integral_const_mul _ _

/-- Geometric constant controlling both sup and L^1 norms of `A^k` and `HKernel A h k`. -/
noncomputable def geomConst {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (h : ℝ → Matrix (Fin n) (Fin n) ℝ) (Mh : ℝ) : ℝ :=
  (n : ℝ) * ((∑ i : Fin n, ∑ j : Fin n, |A i j|) + 2 * Mh +
    2 * (∑ i : Fin n, ∑ j : Fin n, ∫ x : ℝ, |h x i j|)) + 1

lemma one_le_geomConst {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (h : ℝ → Matrix (Fin n) (Fin n) ℝ) {Mh : ℝ} (hMh : 0 ≤ Mh) :
    1 ≤ geomConst A h Mh := by
  unfold geomConst
  have h1 : 0 ≤ ∑ i : Fin n, ∑ j : Fin n, |A i j| :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
  have h2 : 0 ≤ ∑ i : Fin n, ∑ j : Fin n, ∫ x : ℝ, |h x i j| :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
      integral_nonneg fun _ => abs_nonneg _
  nlinarith [Nat.cast_nonneg (α := ℝ) n]

lemma abs_entry_pow_le {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (h : ℝ → Matrix (Fin n) (Fin n) ℝ) {Mh : ℝ} (hMh : 0 ≤ Mh) :
    ∀ (k : ℕ) (i j : Fin n), |(A ^ k) i j| ≤ (geomConst A h Mh) ^ k := by
  set C := geomConst A h Mh
  set MA := ∑ i : Fin n, ∑ j : Fin n, |A i j|
  have hC1 : 1 ≤ C := one_le_geomConst A h hMh
  have hMA : ∀ i j : Fin n, |A i j| ≤ MA := fun i j =>
    le_trans (Finset.single_le_sum (f := fun r : Fin n => |A i r|) (fun _ _ => abs_nonneg _) (Finset.mem_univ j))
      (Finset.single_le_sum (f := fun r : Fin n => ∑ c : Fin n, |A r c|)
        (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ i))
  have hIh_nonneg : 0 ≤ ∑ i : Fin n, ∑ j : Fin n, ∫ x : ℝ, |h x i j| :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => abs_nonneg _
  have hnMA : (n : ℝ) * MA ≤ C := by
    simp only [C, geomConst, MA]
    nlinarith [Nat.cast_nonneg (α := ℝ) n]
  intro k
  induction k with
  | zero =>
    intro i j
    simp only [pow_zero, Matrix.one_apply]
    split_ifs <;> norm_num
  | succ k ih =>
    intro i j
    rw [pow_succ', Matrix.mul_apply]
    calc |∑ m : Fin n, A i m * (A ^ k) m j|
        ≤ ∑ m : Fin n, |A i m * (A ^ k) m j| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ m : Fin n, |A i m| * |(A ^ k) m j| := by simp_rw [abs_mul]
      _ ≤ ∑ _m : Fin n, MA * C ^ k := Finset.sum_le_sum fun m _ =>
          mul_le_mul (hMA i m) (ih m j) (abs_nonneg _) (le_trans (abs_nonneg _) (hMA i m))
      _ = (n : ℝ) * MA * C ^ k := by simp [mul_assoc]
      _ ≤ C * C ^ k := mul_le_mul_of_nonneg_right hnMA (pow_nonneg (by linarith) k)
      _ = C ^ (k + 1) := (pow_succ' C k).symm

/-- Simultaneous continuity, sup bound, and L^1 bound for `HKernel A h k`. -/
lemma hKernel_props {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (h : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (hh_cont : Continuous h) {Mh : ℝ} (hMh0 : 0 ≤ Mh) (hh_bdd : ∀ x i j, |h x i j| ≤ Mh)
    (hh_int : ∀ i j, Integrable (fun x => h x i j)) :
    ∀ k : ℕ,
      (∀ i j, Continuous (fun x => HKernel A h k x i j)) ∧
      (∀ x i j, |HKernel A h k x i j| ≤ (geomConst A h Mh) ^ k) ∧
      (∀ i j, Integrable (fun x => HKernel A h k x i j) ∧
        (∫ x : ℝ, |HKernel A h k x i j|) ≤ (geomConst A h Mh) ^ k) := by
  set C := geomConst A h Mh
  set MA := ∑ i : Fin n, ∑ j : Fin n, |A i j|
  set Ih := ∑ i : Fin n, ∑ j : Fin n, ∫ x : ℝ, |h x i j|
  have hC1 : 1 ≤ C := one_le_geomConst A h hMh0
  have hMA : ∀ i j : Fin n, |A i j| ≤ MA := fun i j =>
    le_trans (Finset.single_le_sum (f := fun r : Fin n => |A i r|) (fun _ _ => abs_nonneg _) (Finset.mem_univ j))
      (Finset.single_le_sum (f := fun r : Fin n => ∑ c : Fin n, |A r c|)
        (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ i))
  have hIh : ∀ i j : Fin n, (∫ x : ℝ, |h x i j|) ≤ Ih := fun i j =>
    le_trans (Finset.single_le_sum (f := fun r : Fin n => ∫ x : ℝ, |h x i r|)
        (fun _ _ => integral_nonneg fun _ => abs_nonneg _) (Finset.mem_univ j))
      (Finset.single_le_sum (f := fun r : Fin n => ∑ c : Fin n, ∫ x : ℝ, |h x r c|)
        (fun _ _ => Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => abs_nonneg _) (Finset.mem_univ i))
  have hMA0 : 0 ≤ MA := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hIh0 : 0 ≤ Ih := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => abs_nonneg _
  have hC_sup : (n : ℝ) * (MA + Mh + Mh) ≤ C := by
    simp only [C, geomConst, MA]; nlinarith [Nat.cast_nonneg (α := ℝ) n]
  have hC_int : (n : ℝ) * (MA + Ih + Ih) ≤ C := by
    simp only [C, geomConst, MA, Ih]; nlinarith [Nat.cast_nonneg (α := ℝ) n]
  have hh_entry_cont : ∀ i j, Continuous (fun x => h x i j) := fun i j =>
    ((continuous_apply j).comp ((continuous_apply i).comp hh_cont))
  intro k
  induction k with
  | zero =>
    refine ⟨fun _ _ => continuous_const, fun _ _ _ => by simp [HKernel], fun _ _ => ?_⟩
    exact ⟨integrable_zero _ _ _, by simp [HKernel]⟩
  | succ k ih =>
    rcases ih with ⟨hcont_k, hbdd_k, hint_k⟩
    have hpow := abs_entry_pow_le A h hMh0 k
    have hconv_cont : ∀ i j, Continuous (fun x => matConv h (HKernel A h k) x i j) := by
      intro i j
      simp only [matConv, Matrix.of_apply]
      exact continuous_finsetSum _ fun m _ =>
        continuous_real_conv (hh_entry_cont i m) (fun x => hh_bdd x i m) (hint_k m j).1
    have hconv_int : ∀ i j, Integrable (fun x => matConv h (HKernel A h k) x i j) ∧
        (∫ x : ℝ, |matConv h (HKernel A h k) x i j|) ≤ (n : ℝ) * Ih * C ^ k := by
      intro i j
      simp only [matConv, Matrix.of_apply]
      have hterm : ∀ m : Fin n, Integrable (fun x => ∫ u, h (x - u) i m * HKernel A h k u m j) ∧
          (∫ x, |∫ u, h (x - u) i m * HKernel A h k u m j|) ≤ Ih * C ^ k := by
        intro m
        have ⟨hi, hle⟩ := integrable_real_conv (hh_int i m) (hint_k m j).1
        refine ⟨hi, le_trans hle (mul_le_mul (hIh i m) (hint_k m j).2
          (integral_nonneg fun _ => abs_nonneg _) hIh0)⟩
      refine ⟨integrable_finsetSum _ fun m _ => (hterm m).1, ?_⟩
      calc ∫ x, |∑ m : Fin n, ∫ u, h (x - u) i m * HKernel A h k u m j|
          ≤ ∫ x, ∑ m : Fin n, |∫ u, h (x - u) i m * HKernel A h k u m j| :=
            integral_mono (integrable_finsetSum _ fun m _ => (hterm m).1).norm
              (integrable_finsetSum _ fun m _ => (hterm m).1.norm)
              (fun x => Finset.abs_sum_le_sum_abs _ _)
        _ = ∑ m : Fin n, ∫ x, |∫ u, h (x - u) i m * HKernel A h k u m j| :=
            integral_finsetSum _ fun m _ => (hterm m).1.norm
        _ ≤ ∑ _m : Fin n, Ih * C ^ k := Finset.sum_le_sum fun m _ => (hterm m).2
        _ = (n : ℝ) * Ih * C ^ k := by simp [mul_assoc]
    refine ⟨?_, ?_, ?_⟩
    · intro i j
      simp only [HKernel, Matrix.add_apply, Matrix.mul_apply]
      refine ((continuous_finsetSum _ fun m _ => continuous_const.mul (hcont_k m j)).add
        (continuous_finsetSum _ fun m _ => (hh_entry_cont i m).mul continuous_const)).add
        (hconv_cont i j)
    · intro x i j
      simp only [HKernel, Matrix.add_apply, Matrix.mul_apply, matConv, Matrix.of_apply]
      have h1 : |∑ m : Fin n, A i m * HKernel A h k x m j| ≤ (n : ℝ) * MA * C ^ k := by
        calc |∑ m : Fin n, A i m * HKernel A h k x m j|
            ≤ ∑ m : Fin n, |A i m| * |HKernel A h k x m j| := by
              simpa [abs_mul] using Finset.abs_sum_le_sum_abs (fun m => A i m * HKernel A h k x m j) Finset.univ
          _ ≤ ∑ _m : Fin n, MA * C ^ k := Finset.sum_le_sum fun m _ =>
              mul_le_mul (hMA i m) (hbdd_k x m j) (abs_nonneg _) hMA0
          _ = (n : ℝ) * MA * C ^ k := by simp [mul_assoc]
      have h2 : |∑ m : Fin n, h x i m * (A ^ k) m j| ≤ (n : ℝ) * Mh * C ^ k := by
        calc |∑ m : Fin n, h x i m * (A ^ k) m j|
            ≤ ∑ m : Fin n, |h x i m| * |(A ^ k) m j| := by
              simpa [abs_mul] using Finset.abs_sum_le_sum_abs (fun m => h x i m * (A ^ k) m j) Finset.univ
          _ ≤ ∑ _m : Fin n, Mh * C ^ k := Finset.sum_le_sum fun m _ =>
              mul_le_mul (hh_bdd x i m) (hpow m j) (abs_nonneg _) hMh0
          _ = (n : ℝ) * Mh * C ^ k := by simp [mul_assoc]
      have h3 : |∑ m : Fin n, ∫ u, h (x - u) i m * HKernel A h k u m j| ≤ (n : ℝ) * Mh * C ^ k := by
        calc |∑ m : Fin n, ∫ u, h (x - u) i m * HKernel A h k u m j|
            ≤ ∑ m : Fin n, |∫ u, h (x - u) i m * HKernel A h k u m j| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ m : Fin n, ∫ u, |h (x - u) i m| * |HKernel A h k u m j| := Finset.sum_le_sum fun m _ => by
              calc |∫ u, h (x - u) i m * HKernel A h k u m j|
                  ≤ ∫ u, |h (x - u) i m * HKernel A h k u m j| := by
                    simpa [Real.norm_eq_abs] using norm_integral_le_integral_norm (fun u : ℝ => h (x - u) i m * HKernel A h k u m j)
                _ = ∫ u, |h (x - u) i m| * |HKernel A h k u m j| := by simp_rw [abs_mul]
          _ ≤ ∑ m : Fin n, ∫ u, Mh * |HKernel A h k u m j| := Finset.sum_le_sum fun m _ => by
              refine integral_mono ?_ ((hint_k m j).1.norm.const_mul Mh)
                (fun u => mul_le_mul_of_nonneg_right (hh_bdd (x - u) i m) (abs_nonneg _))
              exact Integrable.mono' ((hint_k m j).1.norm.const_mul Mh)
                (((hh_entry_cont i m).comp (continuous_const.sub continuous_id)).norm.aestronglyMeasurable.mul
                  (hint_k m j).1.norm.aestronglyMeasurable)
                (ae_of_all _ fun u => by
                  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _))]
                  exact mul_le_mul_of_nonneg_right (hh_bdd (x - u) i m) (abs_nonneg _))
          _ = ∑ m : Fin n, Mh * ∫ u, |HKernel A h k u m j| := by simp_rw [integral_const_mul]
          _ ≤ ∑ _m : Fin n, Mh * C ^ k := Finset.sum_le_sum fun m _ =>
              mul_le_mul_of_nonneg_left (hint_k m j).2 hMh0
          _ = (n : ℝ) * Mh * C ^ k := by simp [mul_assoc]
      calc |(∑ m, A i m * HKernel A h k x m j) + (∑ m, h x i m * (A ^ k) m j) +
              (∑ m, ∫ u, h (x - u) i m * HKernel A h k u m j)|
          ≤ |∑ m, A i m * HKernel A h k x m j| + |∑ m, h x i m * (A ^ k) m j| +
              |∑ m, ∫ u, h (x - u) i m * HKernel A h k u m j| :=
            le_trans (abs_add_le _ _) (add_le_add (abs_add_le _ _) le_rfl)
        _ ≤ (n : ℝ) * MA * C ^ k + (n : ℝ) * Mh * C ^ k + (n : ℝ) * Mh * C ^ k := by linarith
        _ = (n : ℝ) * (MA + Mh + Mh) * C ^ k := by ring
        _ ≤ C * C ^ k := mul_le_mul_of_nonneg_right hC_sup (pow_nonneg (by linarith) k)
        _ = C ^ (k + 1) := (pow_succ' C k).symm
    · intro i j
      have hi1 : Integrable (fun x => (A * HKernel A h k x) i j) := by
        simp only [Matrix.mul_apply]
        exact integrable_finsetSum _ fun m _ => (hint_k m j).1.const_mul (A i m)
      have hi2 : Integrable (fun x => (h x * A ^ k) i j) := by
        simp only [Matrix.mul_apply]
        exact integrable_finsetSum _ fun m _ => (hh_int i m).mul_const ((A ^ k) m j)
      have hi3 := (hconv_int i j).1
      refine ⟨(hi1.add hi2).add hi3, ?_⟩
      have hb1 : (∫ x, |(A * HKernel A h k x) i j|) ≤ (n : ℝ) * MA * C ^ k := by
        simp only [Matrix.mul_apply]
        have him : ∀ m : Fin n, Integrable (fun x => |A i m| * |HKernel A h k x m j|) := fun m =>
          (hint_k m j).1.norm.const_mul |A i m|
        calc ∫ x, |∑ m : Fin n, A i m * HKernel A h k x m j|
            ≤ ∫ x, ∑ m : Fin n, |A i m| * |HKernel A h k x m j| :=
              integral_mono hi1.norm
                (integrable_finsetSum _ fun m _ => him m)
                (fun x => by simpa [abs_mul] using Finset.abs_sum_le_sum_abs (fun m => A i m * HKernel A h k x m j) Finset.univ)
          _ = ∑ m : Fin n, |A i m| * ∫ x, |HKernel A h k x m j| := by
              rw [integral_finsetSum _ fun m _ => him m]
              simp_rw [integral_const_mul]
          _ ≤ ∑ _m : Fin n, MA * C ^ k := Finset.sum_le_sum fun m _ =>
              mul_le_mul (hMA i m) (hint_k m j).2 (integral_nonneg fun _ => abs_nonneg _) hMA0
          _ = (n : ℝ) * MA * C ^ k := by simp [mul_assoc]
      have hb2 : (∫ x, |(h x * A ^ k) i j|) ≤ (n : ℝ) * Ih * C ^ k := by
        simp only [Matrix.mul_apply]
        have him : ∀ m : Fin n, Integrable (fun x => |h x i m| * |(A ^ k) m j|) := fun m =>
          (hh_int i m).norm.mul_const |(A ^ k) m j|
        calc ∫ x, |∑ m : Fin n, h x i m * (A ^ k) m j|
            ≤ ∫ x, ∑ m : Fin n, |h x i m| * |(A ^ k) m j| :=
              integral_mono hi2.norm
                (integrable_finsetSum _ fun m _ => him m)
                (fun x => by simpa [abs_mul] using Finset.abs_sum_le_sum_abs (fun m => h x i m * (A ^ k) m j) Finset.univ)
          _ = ∑ m : Fin n, (∫ x, |h x i m|) * |(A ^ k) m j| := by
              rw [integral_finsetSum _ fun m _ => him m]
              simp_rw [integral_mul_const]
          _ ≤ ∑ _m : Fin n, Ih * C ^ k := Finset.sum_le_sum fun m _ =>
              mul_le_mul (hIh i m) (hpow m j) (abs_nonneg _) hIh0
          _ = (n : ℝ) * Ih * C ^ k := by simp [mul_assoc]
      have hb3 := (hconv_int i j).2
      have hi1n : Integrable (fun x => |(A * HKernel A h k x) i j|) := hi1.norm
      have hi2n : Integrable (fun x => |(h x * A ^ k) i j|) := hi2.norm
      have hi3n : Integrable (fun x => |matConv h (HKernel A h k) x i j|) := hi3.norm
      have hi12n : Integrable (fun x => |(A * HKernel A h k x) i j| + |(h x * A ^ k) i j|) := hi1n.add hi2n
      calc ∫ x, |HKernel A h (k + 1) x i j|
          ≤ ∫ x, (|(A * HKernel A h k x) i j| + |(h x * A ^ k) i j| + |matConv h (HKernel A h k) x i j|) := by
            refine integral_mono ((hi1.add hi2).add hi3).norm (hi12n.add hi3n) fun x => ?_
            simp only [HKernel, Matrix.add_apply]
            exact le_trans (abs_add_le _ _) (add_le_add (abs_add_le _ _) le_rfl)
        _ = (∫ x, |(A * HKernel A h k x) i j|) + (∫ x, |(h x * A ^ k) i j|) +
              (∫ x, |matConv h (HKernel A h k) x i j|) := by
            rw [integral_add hi12n hi3n, integral_add hi1n hi2n]
        _ ≤ (n : ℝ) * MA * C ^ k + (n : ℝ) * Ih * C ^ k + (n : ℝ) * Ih * C ^ k := by linarith
        _ = (n : ℝ) * (MA + Ih + Ih) * C ^ k := by ring
        _ ≤ C * C ^ k := mul_le_mul_of_nonneg_right hC_int (pow_nonneg (by linarith) k)
        _ = C ^ (k + 1) := (pow_succ' C k).symm

/-- The matrix element `L = A δ_0 + h` in `Matrix (Fin n) (Fin n) BAlg`. -/
noncomputable def LMat {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (h : ℝ → Matrix (Fin n) (Fin n) ℝ) (hh_int : ∀ i j, Integrable (fun x => h x i j)) :
    Matrix (Fin n) (Fin n) BAlg :=
  Matrix.of fun i j => mkBAlg (A i j : ℂ) (L1Conv.ofIntegrable (hh_int i j).ofReal)

lemma mkBAlg_zero : mkBAlg 0 0 = (0 : BAlg) := by
  apply WithLp.ofLp_injective 1; simp [mkBAlg]

lemma mkBAlg_one : mkBAlg 1 0 = (1 : BAlg) := by
  apply WithLp.ofLp_injective 1; change Unitization.inl 1 + Unitization.inr 0 = 1; simp

lemma mkBAlg_add (c₁ c₂ : ℂ) (f₁ f₂ : L1Conv) :
    mkBAlg c₁ f₁ + mkBAlg c₂ f₂ = mkBAlg (c₁ + c₂) (f₁ + f₂) := by
  apply WithLp.ofLp_injective 1; simp [mkBAlg]; abel

lemma mkBAlg_smul (a c : ℂ) (f : L1Conv) :
    a • mkBAlg c f = mkBAlg (a * c) (a • f) := by
  apply WithLp.ofLp_injective 1
  change a • (Unitization.inl c + Unitization.inr f) = Unitization.inl (a * c) + Unitization.inr (a • f)
  apply Unitization.ext <;> simp

lemma mkBAlg_mul (c₁ c₂ : ℂ) (f₁ f₂ : L1Conv) :
    mkBAlg c₁ f₁ * mkBAlg c₂ f₂ = mkBAlg (c₁ * c₂) (c₁ • f₂ + c₂ • f₁ + f₁ * f₂) := by
  apply WithLp.ofLp_injective 1
  simp only [mkBAlg, WithLp.unitization_mul, WithLp.ofLp_toLp]
  simp only [mul_add, add_mul, Unitization.inl_mul_inl, Unitization.inl_mul_inr,
    Unitization.inr_mul_inl, Unitization.inr_mul, Unitization.inr_add]
  abel

lemma mkBAlg_sum {ι : Type*} (s : Finset ι) (c : ι → ℂ) (f : ι → L1Conv) :
    (∑ m ∈ s, mkBAlg (c m) (f m)) = mkBAlg (∑ m ∈ s, c m) (∑ m ∈ s, f m) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [mkBAlg_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, ih, mkBAlg_add, Finset.sum_insert ha, Finset.sum_insert ha]

lemma L1Conv_ofIntegrable_real_mul {f g : ℝ → ℝ} (hf : Integrable f) (hg : Integrable g) :
    L1Conv.ofIntegrable hf.ofReal * L1Conv.ofIntegrable hg.ofReal =
      L1Conv.ofIntegrable ((integrable_real_conv hf hg).1.ofReal) := by
  apply L1Conv.ext; apply Lp.ext
  have hc := convolution_congr (ContinuousLinearMap.mul ℝ ℂ) (μ := volume)
    (L1Conv.coeFn_ofIntegrable hf.ofReal) (L1Conv.coeFn_ofIntegrable hg.ofReal)
  filter_upwards [L1Conv.coeFn_mul (L1Conv.ofIntegrable hf.ofReal) (L1Conv.ofIntegrable hg.ofReal),
    L1Conv.coeFn_ofIntegrable ((integrable_real_conv hf hg).1.ofReal)] with x hx1 hx2
  rw [hx1, hx2]
  change ((L1Conv.ofIntegrable hf.ofReal).val ⋆[ContinuousLinearMap.mul ℝ ℂ, volume]
    (L1Conv.ofIntegrable hg.ofReal).val) x = _
  rw [hc, convolution_eq_swap]
  have hcast : (∫ t : ℝ, ((f (x - t) : ℂ) * (g t : ℂ))) =
      ((∫ t : ℝ, f (x - t) * g t : ℝ) : ℂ) := by
    have hre := integral_ofReal (μ := (volume : Measure ℝ)) (𝕜 := ℂ) (f := fun t : ℝ => f (x - t) * g t)
    simpa [Complex.ofReal_mul] using hre
  simpa [ContinuousLinearMap.mul_apply'] using hcast

lemma L1Conv_ofIntegrable_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ)
    (hf : ∀ m ∈ s, Integrable (f m)) :
    (∑ m ∈ s.attach, L1Conv.ofIntegrable (hf m.1 m.2).ofReal) =
      L1Conv.ofIntegrable ((integrable_finsetSum s hf).ofReal) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.attach_empty, Finset.sum_empty]
    apply L1Conv.ext; apply Lp.ext
    filter_upwards [Lp.coeFn_zero ℂ 1 (volume : Measure ℝ),
      L1Conv.coeFn_ofIntegrable ((integrable_finsetSum ∅ hf).ofReal)] with x h1 h2
    exact (by simpa [L1Conv.val_zero] using h1 : ((0 : L1Conv).val : ℝ → ℂ) x = 0).trans
      (by simpa using h2.symm)
  | insert a s ha ih =>
    have hsum_ins : (∑ m ∈ (insert a s).attach, L1Conv.ofIntegrable (hf m.1 m.2).ofReal) =
        L1Conv.ofIntegrable (hf a (Finset.mem_insert_self a s)).ofReal +
        ∑ m ∈ s.attach, L1Conv.ofIntegrable (hf m.1 (Finset.mem_insert_of_mem m.2)).ofReal := by
      rw [Finset.attach_insert, Finset.sum_insert (by simp [ha]),
        Finset.sum_image (by
          intro x _ y _ h
          exact Subtype.ext (congr_arg (Subtype.val : {m // m ∈ insert a s} → ι) h))]
    rw [hsum_ins, ih (fun m hm => hf m (Finset.mem_insert_of_mem hm)), ← L1Conv.ofIntegrable_add]
    apply L1Conv.ofIntegrable_eq_of_ae
    refine ae_of_all _ fun x => ?_
    simp [Finset.sum_insert ha]

/-- Powers of `LMat`: `(LMat^k) i j = mkBAlg ((A^k) i j) (HKernel A h k · i j)`. -/
lemma LMat_pow {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (h : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (hh_cont : Continuous h) {Mh : ℝ} (hMh0 : 0 ≤ Mh) (hh_bdd : ∀ x i j, |h x i j| ≤ Mh)
    (hh_int : ∀ i j, Integrable (fun x => h x i j)) :
    ∀ (k : ℕ) (i j : Fin n),
      (LMat A h hh_int ^ k) i j =
        mkBAlg (((A ^ k) i j : ℝ) : ℂ)
          (L1Conv.ofIntegrable ((hKernel_props A h hh_cont hMh0 hh_bdd hh_int k).2.2 i j).1.ofReal) := by
  intro k
  induction k with
  | zero =>
    intro i j
    simp only [pow_zero, Matrix.one_apply]
    have h0eq : (0 : L1Conv) =
        L1Conv.ofIntegrable ((hKernel_props A h hh_cont hMh0 hh_bdd hh_int 0).2.2 i j).1.ofReal := by
      apply L1Conv.ext; apply Lp.ext
      filter_upwards [Lp.coeFn_zero ℂ 1 (volume : Measure ℝ),
        L1Conv.coeFn_ofIntegrable ((hKernel_props A h hh_cont hMh0 hh_bdd hh_int 0).2.2 i j).1.ofReal] with x h1 h2
      rw [L1Conv.val_zero, h1, h2]; simp [HKernel]
    split_ifs with hij
    · rw [← mkBAlg_one, h0eq]; simp
    · rw [← mkBAlg_zero, h0eq]; simp
  | succ k ih =>
    intro i j
    rw [pow_succ', Matrix.mul_apply]
    have hmul_term : ∀ m : Fin n,
        LMat A h hh_int i m * (LMat A h hh_int ^ k) m j =
          mkBAlg (((A i m * (A ^ k) m j : ℝ) : ℂ))
            (L1Conv.ofIntegrable (((((hKernel_props A h hh_cont hMh0 hh_bdd hh_int k).2.2 m j).1.const_mul (A i m)).add
              ((hh_int i m).const_mul ((A ^ k) m j))).add
                (integrable_real_conv (hh_int i m) ((hKernel_props A h hh_cont hMh0 hh_bdd hh_int k).2.2 m j).1).1).ofReal) := by
      intro m
      rw [ih m j]
      simp only [LMat, Matrix.of_apply]
      rw [mkBAlg_mul]
      congr 1
      · push_cast; rfl
      · rw [← L1Conv.ofIntegrable_smul, ← L1Conv.ofIntegrable_smul,
            L1Conv_ofIntegrable_real_mul (hh_int i m) ((hKernel_props A h hh_cont hMh0 hh_bdd hh_int k).2.2 m j).1,
            ← L1Conv.ofIntegrable_add, ← L1Conv.ofIntegrable_add]
        apply L1Conv.ofIntegrable_eq_of_ae
        refine ae_of_all _ fun x => ?_
        exact (congrArg₂ (· + ·)
          ((congrArg₂ (· + ·) (Complex.ofReal_mul _ _).symm (Complex.ofReal_mul _ _).symm).trans
            (Complex.ofReal_add _ _).symm) rfl).trans (Complex.ofReal_add _ _).symm
    simp_rw [hmul_term]
    rw [mkBAlg_sum]
    congr 1
    · simp [pow_succ', Matrix.mul_apply]
    · have hsum_eq := L1Conv_ofIntegrable_sum Finset.univ
        (fun m x => A i m * HKernel A h k x m j + (A ^ k) m j * h x i m + ∫ u, h (x - u) i m * HKernel A h k u m j)
        (fun m _ => ((((hKernel_props A h hh_cont hMh0 hh_bdd hh_int k).2.2 m j).1.const_mul (A i m)).add
          ((hh_int i m).const_mul ((A ^ k) m j))).add
            (integrable_real_conv (hh_int i m) ((hKernel_props A h hh_cont hMh0 hh_bdd hh_int k).2.2 m j).1).1)
      rw [← Finset.sum_attach (s := Finset.univ)]
      rw [hsum_eq]
      apply L1Conv.ofIntegrable_eq_of_ae
      refine ae_of_all _ fun x => ?_
      apply congrArg Complex.ofReal
      simp only [HKernel, Matrix.add_apply, Matrix.mul_apply, matConv, Matrix.of_apply,
        Finset.sum_add_distrib]
      congr 1; congr 1; congr 1
      exact Finset.sum_congr rfl fun m _ => mul_comm (G := ℝ) _ _

/-- Right-multiplication identity for `HKernel`, obtained from `LMat^(k+1) = LMat^k * LMat` + continuity. -/
lemma hKernel_right_rec {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (h : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (hh_cont : Continuous h) {Mh : ℝ} (hMh0 : 0 ≤ Mh) (hh_bdd : ∀ x i j, |h x i j| ≤ Mh)
    (hh_int : ∀ i j, Integrable (fun x => h x i j))
    (k : ℕ) (x : ℝ) :
    HKernel A h (k + 1) x = HKernel A h k x * A + A ^ k * h x + matConv (HKernel A h k) h x := by
  have hk_props := hKernel_props A h hh_cont hMh0 hh_bdd hh_int k
  have hk1_props := hKernel_props A h hh_cont hMh0 hh_bdd hh_int (k + 1)
  have hh_entry_cont : ∀ i j, Continuous (fun y => h y i j) := fun i j =>
    (continuous_apply j).comp ((continuous_apply i).comp hh_cont)
  ext i j
  have hL_eq : (LMat A h hh_int ^ (k + 1)) i j = (LMat A h hh_int ^ k * LMat A h hh_int) i j := by
    rw [pow_succ]
  rw [LMat_pow A h hh_cont hMh0 hh_bdd hh_int (k + 1) i j, Matrix.mul_apply] at hL_eq
  have hmul_r : ∀ m : Fin n,
      (LMat A h hh_int ^ k) i m * LMat A h hh_int m j =
        mkBAlg ((((A ^ k) i m * A m j : ℝ) : ℂ))
          (L1Conv.ofIntegrable (((((hh_int m j).const_mul ((A ^ k) i m)).add
            ((hk_props.2.2 i m).1.const_mul (A m j))).add
              (integrable_real_conv (hk_props.2.2 i m).1 (hh_int m j)).1).ofReal)) := by
    intro m
    rw [LMat_pow A h hh_cont hMh0 hh_bdd hh_int k i m]
    simp only [LMat, Matrix.of_apply]
    rw [mkBAlg_mul]
    congr 1
    · push_cast; rfl
    · rw [← L1Conv.ofIntegrable_smul, ← L1Conv.ofIntegrable_smul,
          L1Conv_ofIntegrable_real_mul (hk_props.2.2 i m).1 (hh_int m j),
          ← L1Conv.ofIntegrable_add, ← L1Conv.ofIntegrable_add]
      apply L1Conv.ofIntegrable_eq_of_ae
      refine ae_of_all _ fun y => ?_
      exact (congrArg₂ (· + ·)
        ((congrArg₂ (· + ·) (Complex.ofReal_mul _ _).symm (Complex.ofReal_mul _ _).symm).trans
          (Complex.ofReal_add _ _).symm) rfl).trans (Complex.ofReal_add _ _).symm
  simp_rw [hmul_r] at hL_eq
  rw [mkBAlg_sum] at hL_eq
  have hsum_r : (∑ m : Fin n, L1Conv.ofIntegrable
      (((((hh_int m j).const_mul ((A ^ k) i m)).add
        ((hk_props.2.2 i m).1.const_mul (A m j))).add
          (integrable_real_conv (hk_props.2.2 i m).1 (hh_int m j)).1).ofReal)) =
      L1Conv.ofIntegrable ((integrable_finsetSum Finset.univ fun m _ =>
        ((((hh_int m j).const_mul ((A ^ k) i m)).add
          ((hk_props.2.2 i m).1.const_mul (A m j))).add
            (integrable_real_conv (hk_props.2.2 i m).1 (hh_int m j)).1)).ofReal) := by
    rw [← Finset.sum_attach (s := Finset.univ)]
    exact L1Conv_ofIntegrable_sum Finset.univ
      (fun m y => (A ^ k) i m * h y m j + A m j * HKernel A h k y i m + ∫ u, HKernel A h k (y - u) i m * h u m j)
      (fun m _ => ((((hh_int m j).const_mul ((A ^ k) i m)).add
        ((hk_props.2.2 i m).1.const_mul (A m j))).add
          (integrable_real_conv (hk_props.2.2 i m).1 (hh_int m j)).1))
  rw [hsum_r] at hL_eq
  have hsnd : L1Conv.ofIntegrable (hk1_props.2.2 i j).1.ofReal =
      L1Conv.ofIntegrable ((integrable_finsetSum Finset.univ fun m _ =>
        ((((hh_int m j).const_mul ((A ^ k) i m)).add
          ((hk_props.2.2 i m).1.const_mul (A m j))).add
            (integrable_real_conv (hk_props.2.2 i m).1 (hh_int m j)).1)).ofReal) := by
    have hof := congr_arg (fun z : BAlg => (WithLp.ofLp z).snd) hL_eq
    simpa [mkBAlg] using hof
  have hae : (fun y : ℝ => (HKernel A h (k + 1) y i j : ℂ)) =ᵐ[volume]
      (fun y : ℝ => ((HKernel A h k y * A + A ^ k * h y + matConv (HKernel A h k) h y) i j : ℂ)) := by
    have h1 := L1Conv.coeFn_ofIntegrable (hk1_props.2.2 i j).1.ofReal
    have h2 := L1Conv.coeFn_ofIntegrable ((integrable_finsetSum Finset.univ fun m _ =>
      ((((hh_int m j).const_mul ((A ^ k) i m)).add
        ((hk_props.2.2 i m).1.const_mul (A m j))).add
          (integrable_real_conv (hk_props.2.2 i m).1 (hh_int m j)).1)).ofReal)
    rw [hsnd] at h1
    filter_upwards [h1.symm.trans h2] with y hy
    refine hy.trans (congrArg Complex.ofReal ?_)
    change (∑ m : Fin n, ((A ^ k) i m * h y m j + A m j * HKernel A h k y i m +
        ∫ u : ℝ, HKernel A h k (y - u) i m * h u m j)) = _
    simp only [Matrix.add_apply, Matrix.mul_apply, matConv, Matrix.of_apply,
      Finset.sum_add_distrib]
    congr 1
    rw [add_comm]
    congr 1
    exact Finset.sum_congr rfl fun m _ => mul_comm (G := ℝ) _ _
  have hae_real : (fun y : ℝ => HKernel A h (k + 1) y i j) =ᵐ[volume]
      (fun y : ℝ => (HKernel A h k y * A + A ^ k * h y + matConv (HKernel A h k) h y) i j) :=
    hae.mono fun y hy => Complex.ofReal_injective hy
  have hcont_lhs : Continuous (fun y : ℝ => HKernel A h (k + 1) y i j) := hk1_props.1 i j
  have hcont_rhs : Continuous (fun y : ℝ =>
      (HKernel A h k y * A + A ^ k * h y + matConv (HKernel A h k) h y) i j) := by
    simp only [Matrix.add_apply, Matrix.mul_apply, matConv, Matrix.of_apply]
    refine ((continuous_finsetSum _ fun m _ => (hk_props.1 i m).mul continuous_const).add
      (continuous_finsetSum _ fun m _ => continuous_const.mul (hh_entry_cont m j))).add
      (continuous_finsetSum _ fun m _ =>
        continuous_real_conv (hk_props.1 i m) (fun y => hk_props.2.1 y i m) (hh_int m j))
  exact congr_fun (Continuous.ae_eq_iff_eq volume hcont_lhs hcont_rhs |>.mp hae_real) x

/-- The real convolution kernel `K(t, x) = ∑_{k=0}^∞ (t^k / k!) H_k(x)`. -/
noncomputable def KKernel {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (h : ℝ → Matrix (Fin n) (Fin n) ℝ) (t x : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => ∑' k : ℕ, (t ^ k / (k.factorial : ℝ)) * HKernel A h k x i j

/-- Time derivative `K'(t, x) = ∑_{k=0}^∞ (t^k / k!) H_{k+1}(x)`. -/
noncomputable def KKernelDeriv {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (h : ℝ → Matrix (Fin n) (Fin n) ℝ) (t x : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => ∑' k : ℕ, (t ^ k / (k.factorial : ℝ)) * HKernel A h (k + 1) x i j

/-- Uniform L^1 majorant for `|K(t, y) i j|` over `|t| ≤ T`. -/
noncomputable def GMaj {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (h : ℝ → Matrix (Fin n) (Fin n) ℝ) (T y : ℝ) : ℝ :=
  ∑' k : ℕ, (T ^ k / (k.factorial : ℝ)) * ∑ i : Fin n, ∑ j : Fin n, |HKernel A h k y i j|

/-- Uniform L^1 majorant for `|K'(t, y) i j|` over `|t| ≤ T`. -/
noncomputable def GDerivMaj {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (h : ℝ → Matrix (Fin n) (Fin n) ℝ) (T y : ℝ) : ℝ :=
  ∑' k : ℕ, (T ^ k / (k.factorial : ℝ)) * ∑ i : Fin n, ∑ j : Fin n, |HKernel A h (k + 1) y i j|

lemma summable_geom_exp (a : ℝ) : Summable (fun k : ℕ => a ^ k / (k.factorial : ℝ)) := by
  simpa [div_eq_mul_inv] using Real.summable_pow_div_factorial a

lemma kKernel_props {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (h : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (hh_cont : Continuous h) {Mh : ℝ} (hMh0 : 0 ≤ Mh) (hh_bdd : ∀ x i j, |h x i j| ≤ Mh)
    (hh_int : ∀ i j, Integrable (fun x => h x i j))
    (t : ℝ) :
    (∀ i j, Continuous (fun x => KKernel A h t x i j)) ∧
    (∀ x i j, |KKernel A h t x i j| ≤ Real.exp (|t| * geomConst A h Mh)) ∧
    (∀ i j, Integrable (fun x => KKernel A h t x i j)) := by
  set C := geomConst A h Mh
  have hC0 : 0 ≤ C := by linarith [one_le_geomConst A h hMh0]
  have hp := hKernel_props A h hh_cont hMh0 hh_bdd hh_int
  have hsum_maj : Summable (fun k : ℕ => (|t| * C) ^ k / (k.factorial : ℝ)) :=
    Real.summable_pow_div_factorial (|t| * C)
  have hterm_le : ∀ k x i j, ‖(t ^ k / (k.factorial : ℝ)) * HKernel A h k x i j‖ ≤
      (|t| * C) ^ k / (k.factorial : ℝ) := by
    intro k x i j
    rw [Real.norm_eq_abs, abs_mul, abs_div, abs_pow, Nat.abs_cast, mul_pow, mul_div_right_comm]
    exact mul_le_mul_of_nonneg_left ((hp k).2.1 x i j) (div_nonneg (pow_nonneg (abs_nonneg _) _) (Nat.cast_nonneg _))
  refine ⟨?_, ?_, ?_⟩
  · intro i j
    simp only [KKernel, Matrix.of_apply]
    exact continuous_tsum (fun k => continuous_const.mul ((hp k).1 i j)) hsum_maj
      (fun k x => hterm_le k x i j)
  · intro x i j
    simp only [KKernel, Matrix.of_apply]
    have hnorm := norm_tsum_le_tsum_norm (hsum_maj.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => hterm_le k x i j))
    calc |∑' k : ℕ, (t ^ k / (k.factorial : ℝ)) * HKernel A h k x i j|
        ≤ ∑' k : ℕ, ‖(t ^ k / (k.factorial : ℝ)) * HKernel A h k x i j‖ := hnorm
      _ ≤ ∑' k : ℕ, (|t| * C) ^ k / (k.factorial : ℝ) :=
          Summable.tsum_le_tsum (fun k => hterm_le k x i j)
            (hsum_maj.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => hterm_le k x i j)) hsum_maj
      _ = Real.exp (|t| * C) := by rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
  · intro i j
    simp only [KKernel, Matrix.of_apply]
    have hterm_int : ∀ k : ℕ, Integrable (fun x => (t ^ k / (k.factorial : ℝ)) * HKernel A h k x i j) :=
      fun k => ((hp k).2.2 i j).1.const_mul _
    have hsum_int : Summable (fun k : ℕ => ∫ x : ℝ, ‖(t ^ k / (k.factorial : ℝ)) * HKernel A h k x i j‖) := by
      refine hsum_maj.of_nonneg_of_le (fun k => integral_nonneg fun _ => norm_nonneg _) fun k => ?_
      simp_rw [Real.norm_eq_abs, abs_mul, abs_div, abs_pow, Nat.abs_cast, integral_const_mul]
      rw [mul_pow, mul_div_right_comm]
      exact mul_le_mul_of_nonneg_left ((hp k).2.2 i j).2 (div_nonneg (pow_nonneg (abs_nonneg _) _) (Nat.cast_nonneg _))
    exact integrable_tsum_real (fun k => (hterm_int k).aestronglyMeasurable) hterm_int hsum_int

/-- Uniform L^1 majorant bounds for `K(t, y)` and `K'(t, y)` over `|t| ≤ T`. -/
lemma gMaj_props {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (h : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (hh_cont : Continuous h) {Mh : ℝ} (hMh0 : 0 ≤ Mh) (hh_bdd : ∀ x i j, |h x i j| ≤ Mh)
    (hh_int : ∀ i j, Integrable (fun x => h x i j))
    {T : ℝ} (hT0 : 0 ≤ T) :
    (∀ y, 0 ≤ GMaj A h T y ∧ GMaj A h T y ≤ (n : ℝ) ^ 2 * Real.exp (T * geomConst A h Mh)) ∧
    Integrable (GMaj A h T) ∧
    (∀ t, |t| ≤ T → ∀ y i j, |KKernel A h t y i j| ≤ GMaj A h T y) ∧
    (∀ y, 0 ≤ GDerivMaj A h T y ∧ GDerivMaj A h T y ≤ (n : ℝ) ^ 2 * geomConst A h Mh * Real.exp (T * geomConst A h Mh)) ∧
    Integrable (GDerivMaj A h T) ∧
    (∀ t, |t| ≤ T → ∀ y i j, |KKernelDeriv A h t y i j| ≤ GDerivMaj A h T y) := by
  set C := geomConst A h Mh
  have hC0 : 0 ≤ C := by linarith [one_le_geomConst A h hMh0]
  have hp := hKernel_props A h hh_cont hMh0 hh_bdd hh_int
  have hsum_TC : Summable (fun k : ℕ => (T * C) ^ k / (k.factorial : ℝ)) :=
    Real.summable_pow_div_factorial (T * C)
  have hsum_n2 : Summable (fun k : ℕ => (n : ℝ) ^ 2 * ((T * C) ^ k / (k.factorial : ℝ))) :=
    hsum_TC.mul_left _
  have hsum_n2C : Summable (fun k : ℕ => (n : ℝ) ^ 2 * C * ((T * C) ^ k / (k.factorial : ℝ))) :=
    hsum_TC.mul_left _
  have hS_le : ∀ k y, (∑ i : Fin n, ∑ j : Fin n, |HKernel A h k y i j|) ≤ (n : ℝ) ^ 2 * C ^ k := by
    intro k y
    calc ∑ i : Fin n, ∑ j : Fin n, |HKernel A h k y i j|
        ≤ ∑ _i : Fin n, ∑ _j : Fin n, C ^ k :=
          Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => (hp k).2.1 y i j
      _ = (n : ℝ) ^ 2 * C ^ k := by simp [sq, mul_assoc]
  have hS_int : ∀ k, Integrable (fun y => ∑ i : Fin n, ∑ j : Fin n, |HKernel A h k y i j|) ∧
      (∫ y, ∑ i : Fin n, ∑ j : Fin n, |HKernel A h k y i j|) ≤ (n : ℝ) ^ 2 * C ^ k := by
    intro k
    have hi_inner : ∀ i : Fin n, Integrable (fun y => ∑ j : Fin n, |HKernel A h k y i j|) := fun i =>
      integrable_finsetSum _ fun j _ => ((hp k).2.2 i j).1.norm
    refine ⟨integrable_finsetSum _ fun i _ => hi_inner i, ?_⟩
    rw [integral_finset_sum _ fun i _ => hi_inner i]
    calc ∑ i : Fin n, ∫ y, ∑ j : Fin n, |HKernel A h k y i j|
        = ∑ i : Fin n, ∑ j : Fin n, ∫ y, |HKernel A h k y i j| := by
          congr 1; ext i; exact integral_finset_sum _ fun j _ => ((hp k).2.2 i j).1.norm
      _ ≤ ∑ _i : Fin n, ∑ _j : Fin n, C ^ k :=
          Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ((hp k).2.2 i j).2
      _ = (n : ℝ) ^ 2 * C ^ k := by simp [sq, mul_assoc]
  have hG_term_le : ∀ k y, (T ^ k / (k.factorial : ℝ)) * (∑ i : Fin n, ∑ j : Fin n, |HKernel A h k y i j|) ≤
      (n : ℝ) ^ 2 * ((T * C) ^ k / (k.factorial : ℝ)) := by
    intro k y
    calc (T ^ k / (k.factorial : ℝ)) * (∑ i : Fin n, ∑ j : Fin n, |HKernel A h k y i j|)
        ≤ (T ^ k / (k.factorial : ℝ)) * ((n : ℝ) ^ 2 * C ^ k) :=
          mul_le_mul_of_nonneg_left (hS_le k y) (by positivity)
      _ = (n : ℝ) ^ 2 * ((T * C) ^ k / (k.factorial : ℝ)) := by rw [mul_pow]; ring
  have hGd_term_le : ∀ k y, (T ^ k / (k.factorial : ℝ)) * (∑ i : Fin n, ∑ j : Fin n, |HKernel A h (k + 1) y i j|) ≤
      (n : ℝ) ^ 2 * C * ((T * C) ^ k / (k.factorial : ℝ)) := by
    intro k y
    calc (T ^ k / (k.factorial : ℝ)) * (∑ i : Fin n, ∑ j : Fin n, |HKernel A h (k + 1) y i j|)
        ≤ (T ^ k / (k.factorial : ℝ)) * ((n : ℝ) ^ 2 * C ^ (k + 1)) :=
          mul_le_mul_of_nonneg_left (hS_le (k + 1) y) (by positivity)
      _ = (n : ℝ) ^ 2 * C * ((T * C) ^ k / (k.factorial : ℝ)) := by rw [pow_succ, mul_pow]; ring
  have hG_sum : ∀ y, Summable (fun k : ℕ => (T ^ k / (k.factorial : ℝ)) * ∑ i : Fin n, ∑ j : Fin n, |HKernel A h k y i j|) :=
    fun y => hsum_n2.of_nonneg_of_le (fun k => mul_nonneg (by positivity)
      (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _)) (fun k => hG_term_le k y)
  have hGd_sum : ∀ y, Summable (fun k : ℕ => (T ^ k / (k.factorial : ℝ)) * ∑ i : Fin n, ∑ j : Fin n, |HKernel A h (k + 1) y i j|) :=
    fun y => hsum_n2C.of_nonneg_of_le (fun k => mul_nonneg (by positivity)
      (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _)) (fun k => hGd_term_le k y)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro y
    refine ⟨tsum_nonneg fun k => mul_nonneg (by positivity)
      (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _), ?_⟩
    calc GMaj A h T y ≤ ∑' k : ℕ, (n : ℝ) ^ 2 * ((T * C) ^ k / (k.factorial : ℝ)) :=
          Summable.tsum_le_tsum (fun k => hG_term_le k y) (hG_sum y) hsum_n2
      _ = (n : ℝ) ^ 2 * ∑' k : ℕ, (T * C) ^ k / (k.factorial : ℝ) := tsum_mul_left
      _ = (n : ℝ) ^ 2 * Real.exp (T * C) := by rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
  · refine integrable_tsum_real (fun k => ((hS_int k).1.const_mul _).aestronglyMeasurable)
      (fun k => (hS_int k).1.const_mul _) ?_
    refine hsum_n2.of_nonneg_of_le (fun k => integral_nonneg fun _ => norm_nonneg _) fun k => ?_
    have hnn : ∀ y, ‖(T ^ k / (k.factorial : ℝ)) * ∑ i : Fin n, ∑ j : Fin n, |HKernel A h k y i j|‖ =
        (T ^ k / (k.factorial : ℝ)) * ∑ i : Fin n, ∑ j : Fin n, |HKernel A h k y i j| := fun y => by
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (by positivity)
        (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _))]
    simp_rw [hnn, integral_const_mul]
    calc (T ^ k / (k.factorial : ℝ)) * ∫ y, ∑ i : Fin n, ∑ j : Fin n, |HKernel A h k y i j|
        ≤ (T ^ k / (k.factorial : ℝ)) * ((n : ℝ) ^ 2 * C ^ k) :=
          mul_le_mul_of_nonneg_left (hS_int k).2 (by positivity)
      _ = (n : ℝ) ^ 2 * ((T * C) ^ k / (k.factorial : ℝ)) := by rw [mul_pow]; ring
  · intro t ht y i j
    simp only [KKernel, Matrix.of_apply, GMaj]
    have hle : ∀ k : ℕ, ‖(t ^ k / (k.factorial : ℝ)) * HKernel A h k y i j‖ ≤
        (T ^ k / (k.factorial : ℝ)) * ∑ i' : Fin n, ∑ j' : Fin n, |HKernel A h k y i' j'| := by
      intro k
      rw [Real.norm_eq_abs, abs_mul, abs_div, abs_pow, Nat.abs_cast]
      refine mul_le_mul (div_le_div_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) ht k) (by positivity))
        (le_trans (Finset.single_le_sum (f := fun j' : Fin n => |HKernel A h k y i j'|)
            (fun _ _ => abs_nonneg _) (Finset.mem_univ j))
          (Finset.single_le_sum (f := fun i' : Fin n => ∑ j' : Fin n, |HKernel A h k y i' j'|)
            (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ i)))
        (abs_nonneg _) (by positivity)
    calc |∑' k : ℕ, (t ^ k / (k.factorial : ℝ)) * HKernel A h k y i j|
        ≤ ∑' k : ℕ, ‖(t ^ k / (k.factorial : ℝ)) * HKernel A h k y i j‖ :=
          norm_tsum_le_tsum_norm ((hG_sum y).of_nonneg_of_le (fun _ => norm_nonneg _) hle)
      _ ≤ ∑' k : ℕ, (T ^ k / (k.factorial : ℝ)) * ∑ i' : Fin n, ∑ j' : Fin n, |HKernel A h k y i' j'| :=
          Summable.tsum_le_tsum hle ((hG_sum y).of_nonneg_of_le (fun _ => norm_nonneg _) hle) (hG_sum y)
  · intro y
    refine ⟨tsum_nonneg fun k => mul_nonneg (by positivity)
      (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _), ?_⟩
    calc GDerivMaj A h T y ≤ ∑' k : ℕ, (n : ℝ) ^ 2 * C * ((T * C) ^ k / (k.factorial : ℝ)) :=
          Summable.tsum_le_tsum (fun k => hGd_term_le k y) (hGd_sum y) hsum_n2C
      _ = (n : ℝ) ^ 2 * C * ∑' k : ℕ, (T * C) ^ k / (k.factorial : ℝ) := tsum_mul_left
      _ = (n : ℝ) ^ 2 * C * Real.exp (T * C) := by rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
  · refine integrable_tsum_real (fun k => ((hS_int (k + 1)).1.const_mul _).aestronglyMeasurable)
      (fun k => (hS_int (k + 1)).1.const_mul _) ?_
    refine hsum_n2C.of_nonneg_of_le (fun k => integral_nonneg fun _ => norm_nonneg _) fun k => ?_
    have hnn : ∀ y, ‖(T ^ k / (k.factorial : ℝ)) * ∑ i : Fin n, ∑ j : Fin n, |HKernel A h (k + 1) y i j|‖ =
        (T ^ k / (k.factorial : ℝ)) * ∑ i : Fin n, ∑ j : Fin n, |HKernel A h (k + 1) y i j| := fun y => by
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (by positivity)
        (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _))]
    simp_rw [hnn, integral_const_mul]
    calc (T ^ k / (k.factorial : ℝ)) * ∫ y, ∑ i : Fin n, ∑ j : Fin n, |HKernel A h (k + 1) y i j|
        ≤ (T ^ k / (k.factorial : ℝ)) * ((n : ℝ) ^ 2 * C ^ (k + 1)) :=
          mul_le_mul_of_nonneg_left (hS_int (k + 1)).2 (by positivity)
      _ = (n : ℝ) ^ 2 * C * ((T * C) ^ k / (k.factorial : ℝ)) := by rw [pow_succ, mul_pow]; ring
  · intro t ht y i j
    simp only [KKernelDeriv, Matrix.of_apply, GDerivMaj]
    have hle : ∀ k : ℕ, ‖(t ^ k / (k.factorial : ℝ)) * HKernel A h (k + 1) y i j‖ ≤
        (T ^ k / (k.factorial : ℝ)) * ∑ i' : Fin n, ∑ j' : Fin n, |HKernel A h (k + 1) y i' j'| := by
      intro k
      rw [Real.norm_eq_abs, abs_mul, abs_div, abs_pow, Nat.abs_cast]
      refine mul_le_mul (div_le_div_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) ht k) (by positivity))
        (le_trans (Finset.single_le_sum (f := fun j' : Fin n => |HKernel A h (k + 1) y i j'|)
            (fun _ _ => abs_nonneg _) (Finset.mem_univ j))
          (Finset.single_le_sum (f := fun i' : Fin n => ∑ j' : Fin n, |HKernel A h (k + 1) y i' j'|)
            (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ i)))
        (abs_nonneg _) (by positivity)
    calc |∑' k : ℕ, (t ^ k / (k.factorial : ℝ)) * HKernel A h (k + 1) y i j|
        ≤ ∑' k : ℕ, ‖(t ^ k / (k.factorial : ℝ)) * HKernel A h (k + 1) y i j‖ :=
          norm_tsum_le_tsum_norm ((hGd_sum y).of_nonneg_of_le (fun _ => norm_nonneg _) hle)
      _ ≤ ∑' k : ℕ, (T ^ k / (k.factorial : ℝ)) * ∑ i' : Fin n, ∑ j' : Fin n, |HKernel A h (k + 1) y i' j'| :=
          Summable.tsum_le_tsum hle ((hGd_sum y).of_nonneg_of_le (fun _ => norm_nonneg _) hle) (hGd_sum y)

/-- Time derivative of `KKernel A h t x i j` is `KKernelDeriv A h t x i j`. -/
lemma hasDerivAt_kKernel {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (h : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (hh_cont : Continuous h) {Mh : ℝ} (hMh0 : 0 ≤ Mh) (hh_bdd : ∀ x i j, |h x i j| ≤ Mh)
    (hh_int : ∀ i j, Integrable (fun x => h x i j))
    (t x : ℝ) (i j : Fin n) :
    HasDerivAt (fun s => KKernel A h s x i j) (KKernelDeriv A h t x i j) t := by
  set C := geomConst A h Mh
  have hC0 : 0 ≤ C := by linarith [one_le_geomConst A h hMh0]
  have hp := hKernel_props A h hh_cont hMh0 hh_bdd hh_int
  set R := |t| + 1
  have hRpos : 0 < R := by positivity
  let f : ℕ → ℝ → ℝ := fun k s => (s ^ k / (k.factorial : ℝ)) * HKernel A h k x i j
  let f' : ℕ → ℝ → ℝ := fun k s =>
    match k with
    | 0 => 0
    | m + 1 => (s ^ m / (m.factorial : ℝ)) * HKernel A h (m + 1) x i j
  let u : ℕ → ℝ := fun k =>
    match k with
    | 0 => 0
    | m + 1 => (R * C) ^ m * C / (m.factorial : ℝ)
  have hu : Summable u := by
    rw [← summable_nat_add_iff 1]
    have hs := (Real.summable_pow_div_factorial (R * C)).mul_right C
    refine hs.congr fun m => ?_
    simp only [u]; ring
  have hf_sum : Summable (fun k => f k t) := by
    have hmaj := Real.summable_pow_div_factorial (|t| * C)
    refine Summable.of_norm_bounded hmaj fun k => ?_
    simp only [f, Real.norm_eq_abs, abs_mul, abs_div, abs_pow, Nat.abs_cast]
    rw [mul_pow, mul_div_right_comm]
    exact mul_le_mul_of_nonneg_left ((hp k).2.1 x i j) (div_nonneg (pow_nonneg (abs_nonneg _) _) (Nat.cast_nonneg _))
  have hderiv_k : ∀ k : ℕ, ∀ s ∈ Metric.ball t 1, HasDerivAt (f k) (f' k s) s := by
    intro k s _
    cases k with
    | zero =>
      simpa [f, f'] using hasDerivAt_const s (HKernel A h 0 x i j)
    | succ m =>
      have hd : HasDerivAt (fun s : ℝ => s ^ (m + 1)) (((m + 1 : ℕ) : ℝ) * s ^ m) s :=
        hasDerivAt_pow (m + 1) s
      have hd2 := (hd.div_const ((m + 1).factorial : ℝ)).mul_const (HKernel A h (m + 1) x i j)
      have heq_d : (((m + 1 : ℕ) : ℝ) * s ^ m / ((m + 1).factorial : ℝ)) * HKernel A h (m + 1) x i j =
          f' (m + 1) s := by
        simp only [f', Nat.factorial_succ, Nat.cast_mul]
        have hm1 : ((m + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
        field_simp [hm1]
      rw [heq_d] at hd2
      exact hd2
  have hbound_k : ∀ k : ℕ, ∀ s ∈ Metric.ball t 1, ‖f' k s‖ ≤ u k := by
    intro k s hs
    cases k with
    | zero => simp [f', u]
    | succ m =>
      have hsR : |s| ≤ R := by
        rw [Metric.mem_ball, Real.dist_eq] at hs
        have htri := abs_sub_abs_le_abs_sub s t
        linarith
      simp only [f', u, Real.norm_eq_abs, abs_mul, abs_div, abs_pow, Nat.abs_cast]
      calc |s| ^ m / (m.factorial : ℝ) * |HKernel A h (m + 1) x i j|
          ≤ R ^ m / (m.factorial : ℝ) * C ^ (m + 1) :=
            mul_le_mul (div_le_div_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) hsR m) (by positivity))
              ((hp (m + 1)).2.1 x i j) (abs_nonneg _) (by positivity)
        _ = (R * C) ^ m * C / (m.factorial : ℝ) := by rw [pow_succ, mul_pow]; ring
  have hmain := hasDerivAt_tsum_of_isPreconnected hu Metric.isOpen_ball (convex_ball t 1).isPreconnected
    hderiv_k hbound_k (Metric.mem_ball_self one_pos) hf_sum (Metric.mem_ball_self one_pos)
  have htsum_eq : (∑' k : ℕ, f' k t) = KKernelDeriv A h t x i j := by
    rw [(Summable.of_norm_bounded hu fun k => hbound_k k t (Metric.mem_ball_self one_pos)).tsum_eq_zero_add]
    simp [f', KKernelDeriv]
  simpa [f, KKernel, htsum_eq] using hmain

/-- Bridge: `(exp ((t : ℂ) • LMat)) i j = mkBAlg ((exp (t • A)) i j) (KKernel A h t · i j)`. -/
lemma exp_LMat_eq {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (h : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (hh_cont : Continuous h) {Mh : ℝ} (hMh0 : 0 ≤ Mh) (hh_bdd : ∀ x i j, |h x i j| ≤ Mh)
    (hh_int : ∀ i j, Integrable (fun x => h x i j))
    (t : ℝ) (i j : Fin n) :
    (NormedSpace.exp ((t : ℂ) • LMat A h hh_int)) i j =
      mkBAlg (((NormedSpace.exp (t • A)) i j : ℝ) : ℂ)
        (L1Conv.ofIntegrable ((kKernel_props A h hh_cont hMh0 hh_bdd hh_int t).2.2 i j).ofReal) := by
  have hp := hKernel_props A h hh_cont hMh0 hh_bdd hh_int
  have hk_int := (kKernel_props A h hh_cont hMh0 hh_bdd hh_int t).2.2 i j
  -- Series for exp ((t : ℂ) • LMat) in Matrix (Fin n) (Fin n) BAlg via tendsto_sum_nat
  have hsumL := NormedSpace.expSeries_hasSum_exp (𝕂 := ℚ) ((t : ℂ) • LMat A h hh_int)
  -- Project to entry (i, j) : BAlg (continuous linear map)
  let projIJ : Matrix (Fin n) (Fin n) BAlg →L[ℂ] BAlg :=
    LinearMap.mkContinuous
      { toFun := fun M => M i j
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
      1
      (fun M => by
        rw [one_mul, Matrix.linfty_opNorm_def]
        have hnn : ‖M i j‖₊ ≤ Finset.univ.sup (fun r : Fin n => ∑ k : Fin n, ‖M r k‖₊) :=
          le_trans (Finset.single_le_sum (f := fun k : Fin n => ‖M i k‖₊) (fun _ _ => bot_le) (Finset.mem_univ j))
            (Finset.le_sup (f := fun r : Fin n => ∑ k : Fin n, ‖M r k‖₊) (Finset.mem_univ i))
        exact_mod_cast hnn)
  have htend_entry : Tendsto
      (fun N : ℕ => ∑ k ∈ Finset.range N, ((t : ℂ) ^ k / (k.factorial : ℂ)) • (LMat A h hh_int ^ k) i j)
      atTop (𝓝 ((NormedSpace.exp ((t : ℂ) • LMat A h hh_int)) i j)) := by
    have h1 := projIJ.continuous.continuousAt.tendsto.comp hsumL.tendsto_sum_nat
    refine h1.congr fun N => ?_
    rw [Function.comp_apply, map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    change ((NormedSpace.expSeries ℚ (Matrix (Fin n) (Fin n) BAlg) k) (fun _ => (t : ℂ) • LMat A h hh_int)) i j = _
    rw [NormedSpace.expSeries_apply_eq, smul_pow,
      ← IsScalarTower.algebraMap_smul ℂ ((k.factorial : ℚ)⁻¹), smul_smul]
    simp [div_eq_inv_mul]
  -- Show the same partial sums converge to mkBAlg ((exp (t • A)) i j) (L1Conv.ofIntegrable (K t · i j))
  have htend_fst : Tendsto
      (fun N : ℕ => ∑ k ∈ Finset.range N, (((t ^ k / (k.factorial : ℝ)) * (A ^ k) i j : ℝ) : ℂ))
      atTop (𝓝 (((NormedSpace.exp (t • A)) i j : ℝ) : ℂ)) := by
    have hsA := NormedSpace.expSeries_hasSum_exp (𝕂 := ℚ) (t • A)
    let projR : Matrix (Fin n) (Fin n) ℝ →L[ℝ] ℝ :=
      LinearMap.mkContinuous
        { toFun := fun M => M i j
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
        1
        (fun M => by
          rw [one_mul, Matrix.linfty_opNorm_def]
          have hnn : ‖M i j‖₊ ≤ Finset.univ.sup (fun r : Fin n => ∑ k : Fin n, ‖M r k‖₊) :=
            le_trans (Finset.single_le_sum (f := fun k : Fin n => ‖M i k‖₊) (fun _ _ => bot_le) (Finset.mem_univ j))
              (Finset.le_sup (f := fun r : Fin n => ∑ k : Fin n, ‖M r k‖₊) (Finset.mem_univ i))
          exact_mod_cast hnn)
    have hR := (Complex.ofRealCLM.continuous.comp projR.continuous).continuousAt.tendsto.comp hsA.tendsto_sum_nat
    refine hR.congr fun N => ?_
    rw [Function.comp_apply, Function.comp_apply, map_sum, map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    change (((NormedSpace.expSeries ℚ (Matrix (Fin n) (Fin n) ℝ) k) (fun _ => t • A)) i j : ℂ) = _
    rw [NormedSpace.expSeries_apply_eq, smul_pow,
      ← IsScalarTower.algebraMap_smul ℝ ((k.factorial : ℚ)⁻¹), smul_smul]
    simp [div_eq_inv_mul]
  have hsum_snd : HasSum
      (fun k : ℕ => ((t : ℂ) ^ k / (k.factorial : ℂ)) •
        L1Conv.ofIntegrable ((hp k).2.2 i j).1.ofReal)
      (L1Conv.ofIntegrable hk_int.ofReal) := by
    set C := geomConst A h Mh
    have hC0 : 0 ≤ C := by linarith [one_le_geomConst A h hMh0]
    have hnorm_sum : Summable (fun k : ℕ =>
        ‖((t : ℂ) ^ k / (k.factorial : ℂ)) • L1Conv.ofIntegrable ((hp k).2.2 i j).1.ofReal‖) := by
      refine (Real.summable_pow_div_factorial (|t| * C)).of_nonneg_of_le (fun _ => norm_nonneg _) fun k => ?_
      rw [norm_smul, norm_div, norm_pow, Complex.norm_real, Real.norm_eq_abs,
        Complex.norm_natCast, L1Conv.norm_ofIntegrable]
      have habs : (∫ x : ℝ, ‖(HKernel A h k x i j : ℂ)‖) = ∫ x : ℝ, |HKernel A h k x i j| :=
        integral_congr_ae (ae_of_all _ fun x => (Complex.norm_real _).trans (Real.norm_eq_abs _))
      calc |t| ^ k / (k.factorial : ℝ) * ∫ x : ℝ, ‖(HKernel A h k x i j : ℂ)‖
          = |t| ^ k / (k.factorial : ℝ) * ∫ x : ℝ, |HKernel A h k x i j| := by rw [habs]
        _ ≤ |t| ^ k / (k.factorial : ℝ) * C ^ k :=
            mul_le_mul_of_nonneg_left ((hp k).2.2 i j).2 (div_nonneg (pow_nonneg (abs_nonneg _) _) (Nat.cast_nonneg _))
        _ = (|t| * C) ^ k / (k.factorial : ℝ) := by rw [mul_pow, mul_div_right_comm]
    have hS_sum : Summable (fun k : ℕ => ((t : ℂ) ^ k / (k.factorial : ℂ)) •
        L1Conv.ofIntegrable ((hp k).2.2 i j).1.ofReal) := hnorm_sum.of_norm
    set S := ∑' k : ℕ, ((t : ℂ) ^ k / (k.factorial : ℂ)) •
        L1Conv.ofIntegrable ((hp k).2.2 i j).1.ofReal
    have hS : HasSum (fun k : ℕ => ((t : ℂ) ^ k / (k.factorial : ℂ)) •
        L1Conv.ofIntegrable ((hp k).2.2 i j).1.ofReal) S := hS_sum.hasSum
    have hSeq : S = L1Conv.ofIntegrable hk_int.ofReal := by
      apply L1Conv.ext; apply Lp.ext
      refine Lp.ae_eq_of_forall_setIntegral_eq S.val (L1Conv.ofIntegrable hk_int.ofReal).val
        one_ne_zero ENNReal.coe_ne_top
        (fun s _ _ => (L1Conv.integrable_val S).integrableOn)
        (fun s _ _ => (L1Conv.integrable_val _).integrableOn) ?_
      intro s hs _
      let Λ : L1Conv →L[ℂ] ℂ :=
        LinearMap.mkContinuous
          { toFun := fun u => ∫ x in s, (u.val : ℝ → ℂ) x
            map_add' := fun u v => by
              rw [← integral_add (L1Conv.integrable_val u).integrableOn (L1Conv.integrable_val v).integrableOn]
              exact setIntegral_congr_ae hs ((Lp.coeFn_add u.val v.val).mono fun x hx _ => by
                simp only [L1Conv.val_add, Pi.add_apply] at hx ⊢; exact hx)
            map_smul' := fun c u => by
              rw [RingHom.id_apply, smul_eq_mul, ← integral_const_mul]
              exact setIntegral_congr_ae hs ((Lp.coeFn_smul c u.val).mono fun x hx _ => by
                simp only [L1Conv.val_smul, Pi.smul_apply, smul_eq_mul] at hx ⊢; exact hx) }
          1
          (fun u => by
            rw [one_mul, L1Conv.norm_eq_integral]
            calc ‖∫ x in s, (u.val : ℝ → ℂ) x‖
                ≤ ∫ x in s, ‖(u.val : ℝ → ℂ) x‖ := norm_integral_le_integral_norm _
              _ ≤ ∫ x : ℝ, ‖(u.val : ℝ → ℂ) x‖ :=
                  setIntegral_le_integral (L1Conv.integrable_val u).norm (ae_of_all _ fun _ => norm_nonneg _))
      have hΛS : HasSum (fun k : ℕ => Λ (((t : ℂ) ^ k / (k.factorial : ℂ)) •
          L1Conv.ofIntegrable ((hp k).2.2 i j).1.ofReal)) (Λ S) := hS.map Λ Λ.continuous
      have hΛK : HasSum (fun k : ℕ => Λ (((t : ℂ) ^ k / (k.factorial : ℂ)) •
          L1Conv.ofIntegrable ((hp k).2.2 i j).1.ofReal)) (Λ (L1Conv.ofIntegrable hk_int.ofReal)) := by
        have hterm_eq : ∀ k : ℕ, Λ (((t : ℂ) ^ k / (k.factorial : ℂ)) •
            L1Conv.ofIntegrable ((hp k).2.2 i j).1.ofReal) =
            ∫ x in s, (((t ^ k / (k.factorial : ℝ)) * HKernel A h k x i j : ℝ) : ℂ) := by
          intro k
          rw [map_smul, smul_eq_mul]
          change ((t : ℂ) ^ k / (k.factorial : ℂ)) * (∫ x in s, ((L1Conv.ofIntegrable ((hp k).2.2 i j).1.ofReal).val : ℝ → ℂ) x) = _
          rw [← integral_const_mul]
          refine setIntegral_congr_ae hs ((L1Conv.coeFn_ofIntegrable ((hp k).2.2 i j).1.ofReal).mono fun x hx _ => ?_)
          rw [hx]
          simp only [Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_pow, Complex.ofReal_natCast]
          rfl
        have hΛ_rhs : Λ (L1Conv.ofIntegrable hk_int.ofReal) =
            ∫ x in s, (KKernel A h t x i j : ℂ) := by
          change (∫ x in s, ((L1Conv.ofIntegrable hk_int.ofReal).val : ℝ → ℂ) x) = _
          exact setIntegral_congr_ae hs ((L1Conv.coeFn_ofIntegrable hk_int.ofReal).mono fun x hx _ => hx)
        rw [hΛ_rhs]
        simp_rw [hterm_eq]
        have hgm_t := gMaj_props A h hh_cont hMh0 hh_bdd hh_int (abs_nonneg t)
        refine hasSum_integral_of_dominated_convergence
          (bound := fun k x => (|t| ^ k / (k.factorial : ℝ)) * ∑ i' : Fin n, ∑ j' : Fin n, |HKernel A h k x i' j'|)
          (fun k => (((hp k).2.2 i j).1.const_mul _).ofReal.aestronglyMeasurable.restrict)
          (fun k => ae_of_all _ fun x => by
            rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_div, abs_pow, Nat.abs_cast]
            exact mul_le_mul_of_nonneg_left
              (le_trans (Finset.single_le_sum (f := fun j' : Fin n => |HKernel A h k x i j'|)
                  (fun _ _ => abs_nonneg _) (Finset.mem_univ j))
                (Finset.single_le_sum (f := fun i' : Fin n => ∑ j' : Fin n, |HKernel A h k x i' j'|)
                  (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ i)))
              (div_nonneg (pow_nonneg (abs_nonneg _) _) (Nat.cast_nonneg _)))
          (ae_of_all _ fun x => by
            have hmaj := (Real.summable_pow_div_factorial (|t| * C)).mul_left ((n : ℝ) ^ 2)
            refine hmaj.of_nonneg_of_le (fun k => mul_nonneg (by positivity)
              (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _)) fun k => ?_
            have hS_le : (∑ i' : Fin n, ∑ j' : Fin n, |HKernel A h k x i' j'|) ≤ (n : ℝ) ^ 2 * C ^ k := by
              calc ∑ i' : Fin n, ∑ j' : Fin n, |HKernel A h k x i' j'|
                  ≤ ∑ _i' : Fin n, ∑ _j' : Fin n, C ^ k :=
                    Finset.sum_le_sum fun i' _ => Finset.sum_le_sum fun j' _ => (hp k).2.1 x i' j'
                _ = (n : ℝ) ^ 2 * C ^ k := by simp [sq, mul_assoc]
            calc (|t| ^ k / (k.factorial : ℝ)) * (∑ i' : Fin n, ∑ j' : Fin n, |HKernel A h k x i' j'|)
                ≤ (|t| ^ k / (k.factorial : ℝ)) * ((n : ℝ) ^ 2 * C ^ k) :=
                  mul_le_mul_of_nonneg_left hS_le (by positivity)
              _ = (n : ℝ) ^ 2 * ((|t| * C) ^ k / (k.factorial : ℝ)) := by rw [mul_pow]; ring)
          hgm_t.2.1.integrableOn
          (ae_of_all _ fun x => by
            have hsr : Summable (fun k : ℕ => (t ^ k / (k.factorial : ℝ)) * HKernel A h k x i j) := by
              refine (Real.summable_pow_div_factorial (|t| * C)).of_norm_bounded fun k => ?_
              rw [Real.norm_eq_abs, abs_mul, abs_div, abs_pow, Nat.abs_cast, mul_pow, mul_div_right_comm]
              exact mul_le_mul_of_nonneg_left ((hp k).2.1 x i j) (div_nonneg (pow_nonneg (abs_nonneg _) _) (Nat.cast_nonneg _))
            exact hsr.hasSum.map Complex.ofRealCLM Complex.ofRealCLM.continuous)
      exact hΛS.unique hΛK
    rwa [← hSeq]
  let inlCLM : ℂ →L[ℂ] BAlg :=
    LinearMap.mkContinuous
      { toFun := fun c => WithLp.toLp 1 (Unitization.inl c)
        map_add' := fun a b => by apply WithLp.ofLp_injective 1; simp
        map_smul' := fun a b => by
          apply WithLp.ofLp_injective 1
          change Unitization.inl (a • b) = a • Unitization.inl b
          apply Unitization.ext <;> simp }
      1
      (fun c => by rw [one_mul]; change ‖WithLp.toLp 1 (Unitization.inl c : Unitization ℂ L1Conv)‖ ≤ ‖c‖; rw [WithLp.unitization_norm_def]; simp)
  let inrCLM : L1Conv →L[ℂ] BAlg :=
    LinearMap.mkContinuous
      { toFun := fun f => WithLp.toLp 1 (Unitization.inr f)
        map_add' := fun a b => by apply WithLp.ofLp_injective 1; simp
        map_smul' := fun a b => by
          apply WithLp.ofLp_injective 1
          change Unitization.inr (a • b) = a • Unitization.inr b
          simp }
      1
      (fun f => by rw [one_mul]; change ‖WithLp.toLp 1 (Unitization.inr f : Unitization ℂ L1Conv)‖ ≤ ‖f‖; rw [WithLp.unitization_norm_inr])
  have htend_comb : Tendsto
      (fun N : ℕ => ∑ k ∈ Finset.range N, ((t : ℂ) ^ k / (k.factorial : ℂ)) • (LMat A h hh_int ^ k) i j)
      atTop (𝓝 (mkBAlg (((NormedSpace.exp (t • A)) i j : ℝ) : ℂ) (L1Conv.ofIntegrable hk_int.ofReal))) := by
    have ht1 := inlCLM.continuous.continuousAt.tendsto.comp htend_fst
    have ht2 := inrCLM.continuous.continuousAt.tendsto.comp hsum_snd.tendsto_sum_nat
    have ht12 := ht1.add ht2
    have htarget : inlCLM (((NormedSpace.exp (t • A)) i j : ℝ) : ℂ) +
        inrCLM (L1Conv.ofIntegrable hk_int.ofReal) =
        mkBAlg (((NormedSpace.exp (t • A)) i j : ℝ) : ℂ) (L1Conv.ofIntegrable hk_int.ofReal) := by
      apply WithLp.ofLp_injective 1; rfl
    rw [htarget] at ht12
    refine ht12.congr fun N => ?_
    simp only [Function.comp_apply, map_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [LMat_pow A h hh_cont hMh0 hh_bdd hh_int k i j, mkBAlg_smul]
    apply WithLp.ofLp_injective 1
    simp only [inlCLM, inrCLM, mkBAlg, LinearMap.mkContinuous_apply, LinearMap.coe_mk,
      AddHom.coe_mk, WithLp.ofLp_add, WithLp.ofLp_toLp, Complex.ofReal_mul, Complex.ofReal_div,
      Complex.ofReal_pow, Complex.ofReal_natCast]
  exact tendsto_nhds_unique htend_entry htend_comb

/-- Norm bound from `exp ((t : ℂ) • LMat)` to real `exp (t • A)` and `∫ |KKernel A h t x i j|`. -/
lemma entry_norm_le_exp_LMat {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (h : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (hh_cont : Continuous h) {Mh : ℝ} (hMh0 : 0 ≤ Mh) (hh_bdd : ∀ x i j, |h x i j| ≤ Mh)
    (hh_int : ∀ i j, Integrable (fun x => h x i j))
    (t : ℝ) (i j : Fin n) :
    |(NormedSpace.exp (t • A)) i j| + (∫ x : ℝ, |KKernel A h t x i j|) ≤
      ‖NormedSpace.exp ((t : ℂ) • LMat A h hh_int)‖ := by
  have heq := exp_LMat_eq A h hh_cont hMh0 hh_bdd hh_int t i j
  have h1 : ‖(NormedSpace.exp ((t : ℂ) • LMat A h hh_int)) i j‖ ≤
      ‖NormedSpace.exp ((t : ℂ) • LMat A h hh_int)‖ := by
    rw [Matrix.linfty_opNorm_def]
    have hnn : ‖(NormedSpace.exp ((t : ℂ) • LMat A h hh_int)) i j‖₊ ≤
        Finset.univ.sup (fun r : Fin n => ∑ k : Fin n, ‖(NormedSpace.exp ((t : ℂ) • LMat A h hh_int)) r k‖₊) :=
      le_trans (Finset.single_le_sum (f := fun k : Fin n => ‖(NormedSpace.exp ((t : ℂ) • LMat A h hh_int)) i k‖₊)
        (fun _ _ => bot_le) (Finset.mem_univ j))
        (Finset.le_sup (f := fun r : Fin n => ∑ k : Fin n, ‖(NormedSpace.exp ((t : ℂ) • LMat A h hh_int)) r k‖₊)
          (Finset.mem_univ i))
    exact_mod_cast hnn
  rw [heq] at h1
  have hnorm_mk : ‖mkBAlg (((NormedSpace.exp (t • A)) i j : ℝ) : ℂ)
      (L1Conv.ofIntegrable ((kKernel_props A h hh_cont hMh0 hh_bdd hh_int t).2.2 i j).ofReal)‖ =
      |(NormedSpace.exp (t • A)) i j| + ∫ x : ℝ, |KKernel A h t x i j| := by
    rw [mkBAlg, WithLp.unitization_norm_def]
    simp only [Unitization.fst_add, Unitization.fst_inl, Unitization.fst_inr, add_zero,
      Unitization.snd_add, Unitization.snd_inl, Unitization.snd_inr, zero_add,
      Complex.norm_real, Real.norm_eq_abs, L1Conv.norm_ofIntegrable]
    exact congrArg (|(NormedSpace.exp (t • A)) i j| + ·)
      (integral_congr_ae (ae_of_all _ fun x => (Complex.norm_real _).trans (Real.norm_eq_abs _)))
  linarith

/-- Semigroup identity for `KKernel` from `exp(s • LMat) * exp(t • LMat) = exp((s + t) • LMat)` + continuity. -/
lemma kKernel_add {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (h : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (hh_cont : Continuous h) {Mh : ℝ} (hMh0 : 0 ≤ Mh) (hh_bdd : ∀ x i j, |h x i j| ≤ Mh)
    (hh_int : ∀ i j, Integrable (fun x => h x i j))
    (s t x : ℝ) :
    KKernel A h (s + t) x =
      NormedSpace.exp (s • A) * KKernel A h t x +
      KKernel A h s x * NormedSpace.exp (t • A) +
      matConv (KKernel A h s) (KKernel A h t) x := by
  have hks := kKernel_props A h hh_cont hMh0 hh_bdd hh_int s
  have hkt := kKernel_props A h hh_cont hMh0 hh_bdd hh_int t
  have hkst := kKernel_props A h hh_cont hMh0 hh_bdd hh_int (s + t)
  have hcomm : Commute ((s : ℂ) • LMat A h hh_int) ((t : ℂ) • LMat A h hh_int) :=
    (Commute.refl _).smul_left _ |>.smul_right _
  have hexp_mul : NormedSpace.exp (((s + t : ℝ) : ℂ) • LMat A h hh_int) =
      NormedSpace.exp ((s : ℂ) • LMat A h hh_int) * NormedSpace.exp ((t : ℂ) • LMat A h hh_int) := by
    have ha : NormedSpace.exp ((s : ℂ) • LMat A h hh_int + (t : ℂ) • LMat A h hh_int) =
        NormedSpace.exp ((s : ℂ) • LMat A h hh_int) * NormedSpace.exp ((t : ℂ) • LMat A h hh_int) :=
      NormedSpace.exp_add_of_commute hcomm
    rw [Complex.ofReal_add, add_smul, ha]
  ext i j
  have hEntry := congr_fun (congr_fun hexp_mul i) j
  rw [exp_LMat_eq A h hh_cont hMh0 hh_bdd hh_int (s + t) i j, Matrix.mul_apply] at hEntry
  have hmul_m : ∀ m : Fin n,
      (NormedSpace.exp ((s : ℂ) • LMat A h hh_int)) i m * (NormedSpace.exp ((t : ℂ) • LMat A h hh_int)) m j =
        mkBAlg (((NormedSpace.exp (s • A) i m * NormedSpace.exp (t • A) m j : ℝ) : ℂ))
          (L1Conv.ofIntegrable (((((hkt.2.2 m j).const_mul (NormedSpace.exp (s • A) i m)).add
            ((hks.2.2 i m).const_mul (NormedSpace.exp (t • A) m j))).add
              (integrable_real_conv (hks.2.2 i m) (hkt.2.2 m j)).1).ofReal)) := by
    intro m
    rw [exp_LMat_eq A h hh_cont hMh0 hh_bdd hh_int s i m,
      exp_LMat_eq A h hh_cont hMh0 hh_bdd hh_int t m j, mkBAlg_mul]
    congr 1
    · push_cast; rfl
    · rw [← L1Conv.ofIntegrable_smul, ← L1Conv.ofIntegrable_smul,
          L1Conv_ofIntegrable_real_mul (hks.2.2 i m) (hkt.2.2 m j),
          ← L1Conv.ofIntegrable_add, ← L1Conv.ofIntegrable_add]
      apply L1Conv.ofIntegrable_eq_of_ae
      refine ae_of_all _ fun y => ?_
      exact (congrArg₂ (· + ·)
        ((congrArg₂ (· + ·) (Complex.ofReal_mul _ _).symm (Complex.ofReal_mul _ _).symm).trans
          (Complex.ofReal_add _ _).symm) rfl).trans (Complex.ofReal_add _ _).symm
  simp_rw [hmul_m] at hEntry
  rw [mkBAlg_sum] at hEntry
  have hsum_m : (∑ m : Fin n, L1Conv.ofIntegrable
      (((((hkt.2.2 m j).const_mul (NormedSpace.exp (s • A) i m)).add
        ((hks.2.2 i m).const_mul (NormedSpace.exp (t • A) m j))).add
          (integrable_real_conv (hks.2.2 i m) (hkt.2.2 m j)).1).ofReal)) =
      L1Conv.ofIntegrable ((integrable_finsetSum Finset.univ fun m _ =>
        ((((hkt.2.2 m j).const_mul (NormedSpace.exp (s • A) i m)).add
          ((hks.2.2 i m).const_mul (NormedSpace.exp (t • A) m j))).add
            (integrable_real_conv (hks.2.2 i m) (hkt.2.2 m j)).1)).ofReal) := by
    rw [← Finset.sum_attach (s := Finset.univ)]
    exact L1Conv_ofIntegrable_sum Finset.univ
      (fun m y => NormedSpace.exp (s • A) i m * KKernel A h t y m j +
        NormedSpace.exp (t • A) m j * KKernel A h s y i m + ∫ u, KKernel A h s (y - u) i m * KKernel A h t u m j)
      (fun m _ => ((((hkt.2.2 m j).const_mul (NormedSpace.exp (s • A) i m)).add
        ((hks.2.2 i m).const_mul (NormedSpace.exp (t • A) m j))).add
          (integrable_real_conv (hks.2.2 i m) (hkt.2.2 m j)).1))
  rw [hsum_m] at hEntry
  have hsnd := congr_arg (fun z : BAlg => (WithLp.ofLp z).snd) hEntry
  simp only [mkBAlg, WithLp.ofLp_toLp, Unitization.snd_add, Unitization.snd_inl,
    Unitization.snd_inr, zero_add] at hsnd
  have hae : (fun y : ℝ => KKernel A h (s + t) y i j) =ᵐ[volume]
      (fun y : ℝ => (NormedSpace.exp (s • A) * KKernel A h t y +
        KKernel A h s y * NormedSpace.exp (t • A) +
        matConv (KKernel A h s) (KKernel A h t) y) i j) := by
    have h1 := L1Conv.coeFn_ofIntegrable (hkst.2.2 i j).ofReal
    have h2 := L1Conv.coeFn_ofIntegrable ((integrable_finsetSum Finset.univ fun m _ =>
      ((((hkt.2.2 m j).const_mul (NormedSpace.exp (s • A) i m)).add
        ((hks.2.2 i m).const_mul (NormedSpace.exp (t • A) m j))).add
          (integrable_real_conv (hks.2.2 i m) (hkt.2.2 m j)).1)).ofReal)
    rw [hsnd] at h1
    filter_upwards [h1.symm.trans h2] with y hy
    apply Complex.ofReal_injective
    refine hy.trans (congrArg Complex.ofReal ?_)
    change (∑ m : Fin n, (NormedSpace.exp (s • A) i m * KKernel A h t y m j +
        NormedSpace.exp (t • A) m j * KKernel A h s y i m +
        ∫ u : ℝ, KKernel A h s (y - u) i m * KKernel A h t u m j)) = _
    simp only [Matrix.add_apply, Matrix.mul_apply, matConv, Matrix.of_apply,
      Finset.sum_add_distrib]
    congr 1; congr 1; congr 1
    ext m
    exact mul_comm (G := ℝ) _ _
  have hcont_rhs : Continuous (fun y : ℝ =>
      (NormedSpace.exp (s • A) * KKernel A h t y +
        KKernel A h s y * NormedSpace.exp (t • A) +
        matConv (KKernel A h s) (KKernel A h t) y) i j) := by
    simp only [Matrix.add_apply, Matrix.mul_apply, matConv, Matrix.of_apply]
    refine ((continuous_finsetSum _ fun m _ => continuous_const.mul (hkt.1 m j)).add
      (continuous_finsetSum _ fun m _ => (hks.1 i m).mul continuous_const)).add
      (continuous_finsetSum _ fun m _ =>
        continuous_real_conv (hks.1 i m) (fun y => hks.2.1 y i m) (hkt.2.2 m j))
  exact congr_fun ((Continuous.ae_eq_iff_eq volume (hkst.1 i j) hcont_rhs).mp hae) x

/-- Derivative identity: `K'(t, x) = K(t, x) * A + exp(t A) * h(x) + matConv (K t) h x`. -/
lemma kKernelDeriv_eq {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (h : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (hh_cont : Continuous h) {Mh : ℝ} (hMh0 : 0 ≤ Mh) (hh_bdd : ∀ x i j, |h x i j| ≤ Mh)
    (hh_int : ∀ i j, Integrable (fun x => h x i j))
    (t x : ℝ) :
    KKernelDeriv A h t x =
      KKernel A h t x * A + NormedSpace.exp (t • A) * h x + matConv (KKernel A h t) h x := by
  set C := geomConst A h Mh
  have hC0 : 0 ≤ C := by linarith [one_le_geomConst A h hMh0]
  have hp := hKernel_props A h hh_cont hMh0 hh_bdd hh_int
  have hsum_TC : Summable (fun k : ℕ => (|t| * C) ^ k / (k.factorial : ℝ)) :=
    Real.summable_pow_div_factorial (|t| * C)
  ext i j
  simp only [KKernelDeriv, Matrix.of_apply, Matrix.add_apply, Matrix.mul_apply, matConv]
  -- Rewrite HKernel (k+1) using hKernel_right_rec
  have hrec : ∀ k : ℕ, (t ^ k / (k.factorial : ℝ)) * HKernel A h (k + 1) x i j =
      (∑ m : Fin n, ((t ^ k / (k.factorial : ℝ)) * HKernel A h k x i m) * A m j) +
      (∑ m : Fin n, ((t ^ k / (k.factorial : ℝ)) * (A ^ k) i m) * h x m j) +
      (∑ m : Fin n, ∫ u : ℝ, ((t ^ k / (k.factorial : ℝ)) * HKernel A h k (x - u) i m) * h u m j) := by
    intro k
    rw [hKernel_right_rec A h hh_cont hMh0 hh_bdd hh_int k x]
    simp only [Matrix.add_apply, Matrix.mul_apply, matConv, Matrix.of_apply, mul_add,
      Finset.mul_sum]
    congr 1
    · congr 1
      · refine Finset.sum_congr rfl fun m _ => by ring
      · refine Finset.sum_congr rfl fun m _ => by ring
    · refine Finset.sum_congr rfl fun m _ => ?_
      rw [← integral_const_mul]
      congr 1; ext u; ring
  simp_rw [hrec]
  have hs1 : ∀ m : Fin n, Summable (fun k : ℕ => ((t ^ k / (k.factorial : ℝ)) * HKernel A h k x i m) * A m j) := by
    intro m
    refine Summable.of_norm_bounded (hsum_TC.mul_right |A m j|) fun k => ?_
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_div, abs_pow, Nat.abs_cast, mul_pow, mul_div_right_comm]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left ((hp k).2.1 x i m) (div_nonneg (pow_nonneg (abs_nonneg _) _) (Nat.cast_nonneg _)))
      (abs_nonneg _)
  have hs2 : ∀ m : Fin n, Summable (fun k : ℕ => ((t ^ k / (k.factorial : ℝ)) * (A ^ k) i m) * h x m j) := by
    intro m
    refine Summable.of_norm_bounded (hsum_TC.mul_right |h x m j|) fun k => ?_
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_div, abs_pow, Nat.abs_cast, mul_pow, mul_div_right_comm]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (abs_entry_pow_le A h hMh0 k i m)
        (div_nonneg (pow_nonneg (abs_nonneg _) _) (Nat.cast_nonneg _)))
      (abs_nonneg _)
  have hs3 : ∀ m : Fin n, Summable (fun k : ℕ =>
      ∫ u : ℝ, ((t ^ k / (k.factorial : ℝ)) * HKernel A h k (x - u) i m) * h u m j) := by
    intro m
    refine Summable.of_norm_bounded (hsum_TC.mul_right (∫ u : ℝ, |h u m j|)) fun k => ?_
    calc ‖∫ u : ℝ, ((t ^ k / (k.factorial : ℝ)) * HKernel A h k (x - u) i m) * h u m j‖
        ≤ ∫ u : ℝ, ‖((t ^ k / (k.factorial : ℝ)) * HKernel A h k (x - u) i m) * h u m j‖ :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ u : ℝ, ((|t| * C) ^ k / (k.factorial : ℝ)) * |h u m j| := by
          refine integral_mono ?_ ((hh_int m j).norm.const_mul _) fun u => ?_
          · exact Integrable.mono' ((hh_int m j).norm.const_mul ((|t| * C) ^ k / (k.factorial : ℝ)))
              ((continuous_const.mul (((hp k).1 i m).comp (continuous_const.sub continuous_id))).aestronglyMeasurable.mul
                (hh_int m j).aestronglyMeasurable).norm
              (ae_of_all _ fun u => by
                rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _), Real.norm_eq_abs, abs_mul, abs_mul,
                  abs_div, abs_pow, Nat.abs_cast, mul_pow, mul_div_right_comm]
                exact mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_left ((hp k).2.1 (x - u) i m)
                    (div_nonneg (pow_nonneg (abs_nonneg _) _) (Nat.cast_nonneg _))) (abs_nonneg _))
          · rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_div, abs_pow, Nat.abs_cast, mul_pow, mul_div_right_comm]
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left ((hp k).2.1 (x - u) i m)
                (div_nonneg (pow_nonneg (abs_nonneg _) _) (Nat.cast_nonneg _))) (abs_nonneg _)
      _ = ((|t| * C) ^ k / (k.factorial : ℝ)) * ∫ u : ℝ, |h u m j| := integral_const_mul _ _
  rw [Summable.tsum_add ((summable_sum fun m _ => hs1 m).add (summable_sum fun m _ => hs2 m))
      (summable_sum fun m _ => hs3 m),
    Summable.tsum_add (summable_sum fun m _ => hs1 m) (summable_sum fun m _ => hs2 m),
    Summable.tsum_finsetSum (fun m _ => hs1 m),
    Summable.tsum_finsetSum (fun m _ => hs2 m),
    Summable.tsum_finsetSum (fun m _ => hs3 m)]
  congr 1
  · congr 1
    · refine Finset.sum_congr rfl fun m _ => by rw [tsum_mul_right]; rfl
    · refine Finset.sum_congr rfl fun m _ => ?_
      rw [tsum_mul_right]
      congr 1
      have hsA := NormedSpace.expSeries_hasSum_exp (𝕂 := ℚ) (t • A)
      let projR : Matrix (Fin n) (Fin n) ℝ →L[ℝ] ℝ :=
        LinearMap.mkContinuous
          { toFun := fun M => M i m
            map_add' := fun _ _ => rfl
            map_smul' := fun _ _ => rfl }
          1
          (fun M => by
            rw [one_mul, Matrix.linfty_opNorm_def]
            have hnn : ‖M i m‖₊ ≤ Finset.univ.sup (fun r : Fin n => ∑ k : Fin n, ‖M r k‖₊) :=
              le_trans (Finset.single_le_sum (f := fun k : Fin n => ‖M i k‖₊) (fun _ _ => bot_le) (Finset.mem_univ m))
                (Finset.le_sup (f := fun r : Fin n => ∑ k : Fin n, ‖M r k‖₊) (Finset.mem_univ i))
            exact_mod_cast hnn)
      have htend : Tendsto (fun N => ∑ k ∈ Finset.range N, (t ^ k / (k.factorial : ℝ)) * (A ^ k) i m)
          atTop (𝓝 ((NormedSpace.exp (t • A)) i m)) := by
        have h1 := projR.continuous.continuousAt.tendsto.comp hsA.tendsto_sum_nat
        refine h1.congr fun N => ?_
        rw [Function.comp_apply, map_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        change ((NormedSpace.expSeries ℚ (Matrix (Fin n) (Fin n) ℝ) k) (fun _ => t • A)) i m = _
        rw [NormedSpace.expSeries_apply_eq, smul_pow,
          ← IsScalarTower.algebraMap_smul ℝ ((k.factorial : ℚ)⁻¹), smul_smul]
        simp [div_eq_inv_mul]
      have hsr : Summable (fun k : ℕ => (t ^ k / (k.factorial : ℝ)) * (A ^ k) i m) := by
        refine hsum_TC.of_norm_bounded fun k => ?_
        rw [Real.norm_eq_abs, abs_mul, abs_div, abs_pow, Nat.abs_cast, mul_pow, mul_div_right_comm]
        exact mul_le_mul_of_nonneg_left (abs_entry_pow_le A h hMh0 k i m)
          (div_nonneg (pow_nonneg (abs_nonneg _) _) (Nat.cast_nonneg _))
      exact tendsto_nhds_unique hsr.hasSum.tendsto_sum_nat htend
  · refine Finset.sum_congr rfl fun m _ => ?_
    have hint_k : ∀ k : ℕ, Integrable (fun u : ℝ => ((t ^ k / (k.factorial : ℝ)) * HKernel A h k (x - u) i m) * h u m j) := by
      intro k
      exact Integrable.mono' ((hh_int m j).norm.const_mul ((|t| * C) ^ k / (k.factorial : ℝ)))
        ((continuous_const.mul (((hp k).1 i m).comp (continuous_const.sub continuous_id))).aestronglyMeasurable.mul
          (hh_int m j).aestronglyMeasurable)
        (ae_of_all _ fun u => by
          rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_div, abs_pow, Nat.abs_cast, mul_pow, mul_div_right_comm]
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left ((hp k).2.1 (x - u) i m)
              (div_nonneg (pow_nonneg (abs_nonneg _) _) (Nat.cast_nonneg _))) (abs_nonneg _))
    have hsum_norm : Summable (fun k : ℕ =>
        ∫ u : ℝ, ‖((t ^ k / (k.factorial : ℝ)) * HKernel A h k (x - u) i m) * h u m j‖) := by
      refine (hsum_TC.mul_right (∫ u : ℝ, |h u m j|)).of_nonneg_of_le
        (fun _ => integral_nonneg fun _ => norm_nonneg _) fun k => ?_
      calc ∫ u : ℝ, ‖((t ^ k / (k.factorial : ℝ)) * HKernel A h k (x - u) i m) * h u m j‖
          ≤ ∫ u : ℝ, ((|t| * C) ^ k / (k.factorial : ℝ)) * |h u m j| :=
            integral_mono (hint_k k).norm ((hh_int m j).norm.const_mul _) fun u => by
              rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_div, abs_pow, Nat.abs_cast, mul_pow, mul_div_right_comm]
              exact mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left ((hp k).2.1 (x - u) i m)
                  (div_nonneg (pow_nonneg (abs_nonneg _) _) (Nat.cast_nonneg _))) (abs_nonneg _)
        _ = ((|t| * C) ^ k / (k.factorial : ℝ)) * ∫ u : ℝ, |h u m j| := integral_const_mul _ _
    have hlt : ∑' k : ℕ, ∫⁻ u : ℝ, ‖((t ^ k / (k.factorial : ℝ)) * HKernel A h k (x - u) i m) * h u m j‖ₑ < ⊤ := by
      have heq : ∀ k, (∫⁻ u : ℝ, ‖((t ^ k / (k.factorial : ℝ)) * HKernel A h k (x - u) i m) * h u m j‖ₑ) =
          ENNReal.ofReal (∫ u : ℝ, ‖((t ^ k / (k.factorial : ℝ)) * HKernel A h k (x - u) i m) * h u m j‖) :=
        fun k => (ofReal_integral_norm_eq_lintegral_enorm (hint_k k)).symm
      simp_rw [heq]
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => integral_nonneg fun _ => norm_nonneg _) hsum_norm]
      exact ENNReal.ofReal_lt_top
    rw [← integral_tsum (fun k => (hint_k k).aestronglyMeasurable) hlt.ne]
    congr 1; ext u
    rw [tsum_mul_right]; rfl

/-- The pointwise semigroup operator `Eop A h t f x = exp(t A) f(x) + (K(t) * f)(x)`. -/
noncomputable def Eop {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (h : ℝ → Matrix (Fin n) (Fin n) ℝ) (t : ℝ) (f : ℝ → Fin n → ℝ) (x : ℝ) : Fin n → ℝ :=
  (NormedSpace.exp (t • A)).mulVec (f x) + OMA.S_mo_101969.convolution (KKernel A h t) f x

lemma kKernel_zero {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (h : ℝ → Matrix (Fin n) (Fin n) ℝ) (x : ℝ) : KKernel A h 0 x = 0 := by
  ext i j
  simp only [KKernel, Matrix.of_apply, Matrix.zero_apply]
  have hterm : ∀ k : ℕ, ((0 : ℝ) ^ k / (k.factorial : ℝ)) * HKernel A h k x i j = 0 := by
    intro k
    cases k with
    | zero => simp [HKernel]
    | succ m => simp [zero_pow (Nat.succ_ne_zero m)]
  simp_rw [hterm, tsum_zero]

lemma Eop_zero {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (h : ℝ → Matrix (Fin n) (Fin n) ℝ) (f : ℝ → Fin n → ℝ) (x : ℝ) :
    Eop A h 0 f x = f x := by
  simp [Eop, kKernel_zero, OMA.S_mo_101969.convolution]

/-- Componentwise expansion of `OMA.S_mo_101969.convolution F f x i`. -/
lemma convolution_apply {n : ℕ} (F : ℝ → Matrix (Fin n) (Fin n) ℝ) (f : ℝ → Fin n → ℝ)
    (hF_cont : ∀ i j, Continuous (fun y => F y i j))
    {MF : ℝ} (hF_bdd : ∀ y i j, |F y i j| ≤ MF)
    (hf : Integrable f) (x : ℝ) (i : Fin n) :
    OMA.S_mo_101969.convolution F f x i = ∑ j : Fin n, ∫ u : ℝ, F (x - u) i j * f u j := by
  unfold OMA.S_mo_101969.convolution
  have hint_vec : Integrable (fun u : ℝ => (F (x - u)).mulVec (f u)) := by
    rw [integrable_pi_iff]
    intro r
    simp only [Matrix.mulVec, dotProduct]
    refine integrable_finsetSum _ fun j _ => ?_
    have hfj : Integrable (fun u => f u j) := (integrable_pi_iff.mp hf) j
    exact Integrable.mono' (hfj.norm.const_mul MF)
      (((hF_cont r j).comp (continuous_const.sub continuous_id)).aestronglyMeasurable.mul hfj.aestronglyMeasurable)
      (ae_of_all _ fun u => by
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul_of_nonneg_right (hF_bdd (x - u) r j) (abs_nonneg _))
  rw [eval_integral (integrable_pi_iff.mp hint_vec)]
  simp only [Matrix.mulVec, dotProduct]
  refine integral_finsetSum _ fun j _ => ?_
  have hfj : Integrable (fun u => f u j) := (integrable_pi_iff.mp hf) j
  exact Integrable.mono' (hfj.norm.const_mul MF)
    (((hF_cont i j).comp (continuous_const.sub continuous_id)).aestronglyMeasurable.mul hfj.aestronglyMeasurable)
    (ae_of_all _ fun u => by
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul_of_nonneg_right (hF_bdd (x - u) i j) (abs_nonneg _))

/-- `Eop A h t f` is integrable with explicit L^1 bound via `‖exp((t : ℂ) • LMat)‖`. -/
lemma integrable_Eop_and_bound {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (h : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (hh_cont : Continuous h) {Mh : ℝ} (hMh0 : 0 ≤ Mh) (hh_bdd : ∀ x i j, |h x i j| ≤ Mh)
    (hh_int : ∀ i j, Integrable (fun x => h x i j))
    (t : ℝ) {f : ℝ → Fin n → ℝ} (hf : Integrable f) :
    Integrable (Eop A h t f) ∧
      (∫ x : ℝ, ‖Eop A h t f x‖) ≤
        ((n : ℝ) ^ 2 * ‖NormedSpace.exp ((t : ℂ) • LMat A h hh_int)‖) * ∫ x : ℝ, ‖f x‖ := by
  have hkt := kKernel_props A h hh_cont hMh0 hh_bdd hh_int t
  have hfj : ∀ j : Fin n, Integrable (fun u => f u j) := fun j => (integrable_pi_iff.mp hf) j
  have hfj_le : ∀ j : Fin n, (∫ u : ℝ, |f u j|) ≤ ∫ u : ℝ, ‖f u‖ := fun j =>
    integral_mono (hfj j).norm hf.norm fun u => norm_le_pi_norm (f u) j
  have hE_entry : ∀ i : Fin n, Integrable (fun x => Eop A h t f x i) ∧
      (∫ x : ℝ, |Eop A h t f x i|) ≤
        ((n : ℝ) * ‖NormedSpace.exp ((t : ℂ) • LMat A h hh_int)‖) * ∫ x : ℝ, ‖f x‖ := by
    intro i
    have heq_pt : ∀ x : ℝ, Eop A h t f x i =
        (∑ j : Fin n, (NormedSpace.exp (t • A)) i j * f x j) +
        (∑ j : Fin n, ∫ u : ℝ, KKernel A h t (x - u) i j * f u j) := by
      intro x
      simp only [Eop, Pi.add_apply, Matrix.mulVec, dotProduct]
      rw [convolution_apply _ _ hkt.1 hkt.2.1 hf x i]
    simp_rw [heq_pt]
    have hi1 : Integrable (fun x => ∑ j : Fin n, (NormedSpace.exp (t • A)) i j * f x j) :=
      integrable_finsetSum _ fun j _ => (hfj j).const_mul _
    have hi2 : Integrable (fun x => ∑ j : Fin n, ∫ u : ℝ, KKernel A h t (x - u) i j * f u j) :=
      integrable_finsetSum _ fun j _ => (integrable_real_conv (hkt.2.2 i j) (hfj j)).1
    have hi1_abs : ∀ j : Fin n, Integrable (fun x => |(NormedSpace.exp (t • A)) i j| * |f x j|) := fun j =>
      (hfj j).norm.const_mul _
    have hi2_abs : ∀ j : Fin n, Integrable (fun x => |∫ u : ℝ, KKernel A h t (x - u) i j * f u j|) := fun j =>
      (integrable_real_conv (hkt.2.2 i j) (hfj j)).1.norm
    refine ⟨hi1.add hi2, ?_⟩
    calc ∫ x : ℝ, |(∑ j : Fin n, (NormedSpace.exp (t • A)) i j * f x j) +
            (∑ j : Fin n, ∫ u : ℝ, KKernel A h t (x - u) i j * f u j)|
        ≤ ∫ x : ℝ, (∑ j : Fin n, |(NormedSpace.exp (t • A)) i j| * |f x j|) +
            (∑ j : Fin n, |∫ u : ℝ, KKernel A h t (x - u) i j * f u j|) := by
          refine integral_mono (hi1.add hi2).norm
            ((integrable_finsetSum _ fun j _ => hi1_abs j).add
              (integrable_finsetSum _ fun j _ => hi2_abs j))
            fun x => ?_
          refine le_trans (abs_add_le _ _) (add_le_add ?_ (Finset.abs_sum_le_sum_abs _ _))
          simpa [abs_mul] using Finset.abs_sum_le_sum_abs (fun j => (NormedSpace.exp (t • A)) i j * f x j) Finset.univ
      _ = (∑ j : Fin n, |(NormedSpace.exp (t • A)) i j| * ∫ x, |f x j|) +
            (∑ j : Fin n, ∫ x, |∫ u, KKernel A h t (x - u) i j * f u j|) := by
          rw [integral_add (integrable_finsetSum _ fun j _ => hi1_abs j)
              (integrable_finsetSum _ fun j _ => hi2_abs j),
            integral_finsetSum _ fun j _ => hi1_abs j,
            integral_finsetSum _ fun j _ => hi2_abs j]
          simp_rw [integral_const_mul]
      _ ≤ (∑ j : Fin n, |(NormedSpace.exp (t • A)) i j| * ∫ x, ‖f x‖) +
            (∑ j : Fin n, (∫ x, |KKernel A h t x i j|) * ∫ x, ‖f x‖) := by
          refine add_le_add
            (Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hfj_le j) (abs_nonneg _))
            (Finset.sum_le_sum fun j _ => le_trans (integrable_real_conv (hkt.2.2 i j) (hfj j)).2
              (mul_le_mul_of_nonneg_left (hfj_le j) (integral_nonneg fun _ => abs_nonneg _)))
      _ = (∑ j : Fin n, (|(NormedSpace.exp (t • A)) i j| + ∫ x, |KKernel A h t x i j|)) * ∫ x, ‖f x‖ := by
          rw [← Finset.sum_add_distrib]
          simp_rw [← add_mul]
          rw [← Finset.sum_mul]
      _ ≤ (∑ _j : Fin n, ‖NormedSpace.exp ((t : ℂ) • LMat A h hh_int)‖) * ∫ x, ‖f x‖ :=
          mul_le_mul_of_nonneg_right
            (Finset.sum_le_sum fun j _ => entry_norm_le_exp_LMat A h hh_cont hMh0 hh_bdd hh_int t i j)
            (integral_nonneg fun _ => norm_nonneg _)
      _ = ((n : ℝ) * ‖NormedSpace.exp ((t : ℂ) • LMat A h hh_int)‖) * ∫ x, ‖f x‖ := by simp
  have hint_E : Integrable (Eop A h t f) := integrable_pi_iff.mpr fun i => (hE_entry i).1
  refine ⟨hint_E, ?_⟩
  calc ∫ x : ℝ, ‖Eop A h t f x‖
      ≤ ∫ x : ℝ, ∑ i : Fin n, |Eop A h t f x i| := by
        refine integral_mono hint_E.norm (integrable_finsetSum _ fun i _ => (hE_entry i).1.norm) fun x => ?_
        rw [pi_norm_le_iff_of_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _)]
        intro i
        exact Finset.single_le_sum (f := fun r : Fin n => |Eop A h t f x r|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i)
    _ = ∑ i : Fin n, ∫ x : ℝ, |Eop A h t f x i| :=
        integral_finsetSum _ fun i _ => (hE_entry i).1.norm
    _ ≤ ∑ _i : Fin n, ((n : ℝ) * ‖NormedSpace.exp ((t : ℂ) • LMat A h hh_int)‖) * ∫ x, ‖f x‖ :=
        Finset.sum_le_sum fun i _ => (hE_entry i).2
    _ = ((n : ℝ) ^ 2 * ‖NormedSpace.exp ((t : ℂ) • LMat A h hh_int)‖) * ∫ x, ‖f x‖ := by
        simp [sq, mul_assoc]

/-- Pointwise semigroup law: `Eop s (Eop t f) x = Eop (s + t) f x` for any `Integrable f` and all `x`. -/
lemma Eop_add {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (h : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (hh_cont : Continuous h) {Mh : ℝ} (hMh0 : 0 ≤ Mh) (hh_bdd : ∀ x i j, |h x i j| ≤ Mh)
    (hh_int : ∀ i j, Integrable (fun x => h x i j))
    (s t : ℝ) {f : ℝ → Fin n → ℝ} (hf : Integrable f) (x : ℝ) :
    Eop A h s (Eop A h t f) x = Eop A h (s + t) f x := by
  have hks := kKernel_props A h hh_cont hMh0 hh_bdd hh_int s
  have hkt := kKernel_props A h hh_cont hMh0 hh_bdd hh_int t
  have hkst := kKernel_props A h hh_cont hMh0 hh_bdd hh_int (s + t)
  have hEt := (integrable_Eop_and_bound A h hh_cont hMh0 hh_bdd hh_int t hf).1
  have hfj : ∀ j : Fin n, Integrable (fun u => f u j) := fun j => (integrable_pi_iff.mp hf) j
  have hexp_add : NormedSpace.exp ((s + t) • A) = NormedSpace.exp (s • A) * NormedSpace.exp (t • A) := by
    have hcomm : Commute (s • A) (t • A) := (Commute.refl A).smul_left s |>.smul_right t
    rw [add_smul]
    exact NormedSpace.exp_add_of_commute hcomm
  ext i
  simp only [Eop, Pi.add_apply]
  rw [convolution_apply _ _ hks.1 hks.2.1 hEt x i,
      convolution_apply _ _ hkst.1 hkst.2.1 hf x i]
  -- Expand LHS = exp(sA) (exp(tA) f(x) + (Kt * f)(x)) + (Ks * (exp(tA) f + Kt * f))(x)
  have hterm1 : ((NormedSpace.exp (s • A)).mulVec
      ((NormedSpace.exp (t • A)).mulVec (f x) + OMA.S_mo_101969.convolution (KKernel A h t) f x)) i =
      ((NormedSpace.exp ((s + t) • A)).mulVec (f x)) i +
      ∑ m : Fin n, ∑ j : Fin n, (NormedSpace.exp (s • A)) i m * ∫ u : ℝ, KKernel A h t (x - u) m j * f u j := by
    rw [Matrix.mulVec_add, Pi.add_apply, Matrix.mulVec_mulVec, ← hexp_add]
    congr 1
    simp only [Matrix.mulVec, dotProduct]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [convolution_apply _ _ hkt.1 hkt.2.1 hf x m, Finset.mul_sum]
  have hterm2 : (∑ m : Fin n, ∫ u : ℝ, KKernel A h s (x - u) i m * Eop A h t f u m) =
      (∑ m : Fin n, ∑ j : Fin n, ∫ u : ℝ, KKernel A h s (x - u) i m * ((NormedSpace.exp (t • A)) m j * f u j)) +
      (∑ m : Fin n, ∑ j : Fin n, ∫ u : ℝ, (∫ y : ℝ, KKernel A h s (x - y) i m * KKernel A h t (y - u) m j) * f u j) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m _ => ?_
    have hexp_u : ∀ u : ℝ, KKernel A h s (x - u) i m * Eop A h t f u m =
        (∑ j : Fin n, KKernel A h s (x - u) i m * ((NormedSpace.exp (t • A)) m j * f u j)) +
        (∑ j : Fin n, KKernel A h s (x - u) i m * ∫ v : ℝ, KKernel A h t (u - v) m j * f v j) := by
      intro u
      simp only [Eop, Pi.add_apply, Matrix.mulVec, dotProduct]
      rw [convolution_apply _ _ hkt.1 hkt.2.1 hf u m, mul_add, Finset.mul_sum, Finset.mul_sum]
    simp_rw [hexp_u]
    have hiA : ∀ j : Fin n, Integrable (fun u : ℝ => KKernel A h s (x - u) i m * ((NormedSpace.exp (t • A)) m j * f u j)) := by
      intro j
      exact Integrable.mono' (((hfj j).norm.const_mul |(NormedSpace.exp (t • A)) m j|).const_mul (Real.exp (|s| * geomConst A h Mh)))
        ((((hks.1 i m).comp (continuous_const.sub continuous_id)).aestronglyMeasurable).mul
          ((hfj j).aestronglyMeasurable.const_mul _))
        (ae_of_all _ fun u => by
          rw [Real.norm_eq_abs, abs_mul, abs_mul]
          exact mul_le_mul_of_nonneg_right (hks.2.1 (x - u) i m) (mul_nonneg (abs_nonneg _) (abs_nonneg _)))
    have hiB : ∀ j : Fin n, Integrable (fun u : ℝ => KKernel A h s (x - u) i m * ∫ v : ℝ, KKernel A h t (u - v) m j * f v j) := by
      intro j
      have hc := (integrable_real_conv (hkt.2.2 m j) (hfj j)).1
      exact Integrable.mono' (hc.norm.const_mul (Real.exp (|s| * geomConst A h Mh)))
        ((((hks.1 i m).comp (continuous_const.sub continuous_id)).aestronglyMeasurable).mul hc.aestronglyMeasurable)
        (ae_of_all _ fun u => by
          rw [Real.norm_eq_abs, abs_mul]
          exact mul_le_mul_of_nonneg_right (hks.2.1 (x - u) i m) (abs_nonneg _))
    rw [integral_add (integrable_finsetSum _ fun j _ => hiA j) (integrable_finsetSum _ fun j _ => hiB j),
      integral_finsetSum _ fun j _ => hiA j, integral_finsetSum _ fun j _ => hiB j]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    -- Fubini swap on (u, v) ↦ Ks(x - u) * Kt(u - v) * f(v)
    have hfub : Integrable (fun p : ℝ × ℝ => KKernel A h s (x - p.1) i m * KKernel A h t (p.1 - p.2) m j * f p.2 j)
        (volume.prod volume) := by
      have hmeas : AEStronglyMeasurable
          (fun p : ℝ × ℝ => KKernel A h s (x - p.1) i m * KKernel A h t (p.1 - p.2) m j * f p.2 j)
          (volume.prod volume) :=
        ((((hks.1 i m).comp (continuous_const.sub continuous_fst)).aestronglyMeasurable).mul
          (((hkt.1 m j).comp (continuous_fst.sub continuous_snd)).aestronglyMeasurable)).mul
          ((hfj j).aestronglyMeasurable.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd)
      have hdom : Integrable (fun p : ℝ × ℝ => Real.exp (|s| * geomConst A h Mh) * |KKernel A h t (p.1 - p.2) m j| * |f p.2 j|)
          (volume.prod volume) := by
        have hci := (hfj j).norm.convolution_integrand (ContinuousLinearMap.mul ℝ ℝ) (hkt.2.2 m j).norm
        exact (hci.const_mul (Real.exp (|s| * geomConst A h Mh))).congr (ae_of_all _ fun p => by
          simp [ContinuousLinearMap.mul_apply', Real.norm_eq_abs]; ring)
      exact hdom.mono' hmeas (ae_of_all _ fun p => by
        rw [Real.norm_eq_abs, abs_mul, abs_mul]
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (hks.2.1 (x - p.1) i m) (abs_nonneg _)) (abs_nonneg _))
    calc ∫ u : ℝ, KKernel A h s (x - u) i m * ∫ v : ℝ, KKernel A h t (u - v) m j * f v j
        = ∫ u : ℝ, ∫ v : ℝ, KKernel A h s (x - u) i m * KKernel A h t (u - v) m j * f v j := by
            congr 1; ext u; rw [← integral_const_mul]; congr 1; ext v; ring
      _ = ∫ v : ℝ, ∫ u : ℝ, KKernel A h s (x - u) i m * KKernel A h t (u - v) m j * f v j :=
            integral_integral_swap hfub
      _ = ∫ v : ℝ, (∫ u : ℝ, KKernel A h s (x - u) i m * KKernel A h t (u - v) m j) * f v j := by
            congr 1; ext v; exact integral_mul_const _ _
  rw [hterm1, hterm2, add_assoc]
  congr 1
  -- Match the convolution with kKernel_add A h ... s t (x - u)
  have hcomb : ∀ j : Fin n,
      (∫ u : ℝ, KKernel A h (s + t) (x - u) i j * f u j) =
      (∑ m : Fin n, (NormedSpace.exp (s • A)) i m * ∫ u : ℝ, KKernel A h t (x - u) m j * f u j) +
      (∑ m : Fin n, ∫ u : ℝ, KKernel A h s (x - u) i m * ((NormedSpace.exp (t • A)) m j * f u j)) +
      (∑ m : Fin n, ∫ u : ℝ, (∫ y : ℝ, KKernel A h s (x - y) i m * KKernel A h t (y - u) m j) * f u j) := by
    intro j
    have hpt : ∀ u : ℝ, KKernel A h (s + t) (x - u) i j * f u j =
        (∑ m : Fin n, (NormedSpace.exp (s • A)) i m * (KKernel A h t (x - u) m j * f u j)) +
        (∑ m : Fin n, KKernel A h s (x - u) i m * ((NormedSpace.exp (t • A)) m j * f u j)) +
        (∑ m : Fin n, (∫ y : ℝ, KKernel A h s (x - y) i m * KKernel A h t (y - u) m j) * f u j) := by
      intro u
      rw [kKernel_add A h hh_cont hMh0 hh_bdd hh_int s t (x - u)]
      simp only [Matrix.add_apply, Matrix.mul_apply, matConv, Matrix.of_apply, add_mul,
        Finset.sum_mul]
      congr 1
      · congr 1
        · refine Finset.sum_congr rfl fun m _ => by ring
        · refine Finset.sum_congr rfl fun m _ => by ring
      · refine Finset.sum_congr rfl fun m _ => ?_
        congr 1
        have hsub := integral_sub_right_eq_self (μ := volume)
          (fun w => KKernel A h s ((x - u) - w) i m * KKernel A h t w m j) u
        have heq : (fun w => KKernel A h s (x - u - (w - u)) i m * KKernel A h t (w - u) m j) =
            (fun w => KKernel A h s (x - w) i m * KKernel A h t (w - u) m j) := by
          ext w; congr 2; ring
        exact (heq ▸ hsub).symm
    simp_rw [hpt]
    have hi1 : ∀ m : Fin n, Integrable (fun u : ℝ => (NormedSpace.exp (s • A)) i m * (KKernel A h t (x - u) m j * f u j)) := by
      intro m
      exact (Integrable.mono' ((hfj j).norm.const_mul (Real.exp (|t| * geomConst A h Mh)))
        (((hkt.1 m j).comp (continuous_const.sub continuous_id)).aestronglyMeasurable.mul (hfj j).aestronglyMeasurable)
        (ae_of_all _ fun u => by
          simp only [Pi.mul_apply, Function.comp_apply, Pi.sub_apply, id_eq]
          rw [Real.norm_eq_abs, abs_mul]
          exact mul_le_mul_of_nonneg_right (hkt.2.1 (x - u) m j) (abs_nonneg _))).const_mul _
    have hi2 : ∀ m : Fin n, Integrable (fun u : ℝ => KKernel A h s (x - u) i m * ((NormedSpace.exp (t • A)) m j * f u j)) := by
      intro m
      exact Integrable.mono' (((hfj j).norm.const_mul |(NormedSpace.exp (t • A)) m j|).const_mul (Real.exp (|s| * geomConst A h Mh)))
        (((hks.1 i m).comp (continuous_const.sub continuous_id)).aestronglyMeasurable.mul
          ((hfj j).aestronglyMeasurable.const_mul _))
        (ae_of_all _ fun u => by
          rw [Real.norm_eq_abs, abs_mul, abs_mul]
          exact mul_le_mul_of_nonneg_right (hks.2.1 (x - u) i m) (mul_nonneg (abs_nonneg _) (abs_nonneg _)))
    have hi3 : ∀ m : Fin n, Integrable (fun u : ℝ => (∫ y : ℝ, KKernel A h s (x - y) i m * KKernel A h t (y - u) m j) * f u j) := by
      intro m
      have hconv_cont : Continuous (fun u : ℝ => ∫ y : ℝ, KKernel A h s (x - y) i m * KKernel A h t (y - u) m j) := by
        have hcc := continuous_real_conv (hks.1 i m) (fun y => hks.2.1 y i m) (hkt.2.2 m j)
        have heq_f : (fun u : ℝ => ∫ y : ℝ, KKernel A h s (x - y) i m * KKernel A h t (y - u) m j) =
            fun u => (fun z => ∫ w, KKernel A h s (z - w) i m * KKernel A h t w m j) (x - u) := by
          ext u
          have hsub := integral_sub_right_eq_self (μ := volume)
            (fun w => KKernel A h s ((x - u) - w) i m * KKernel A h t w m j) u
          have heq : (fun w => KKernel A h s (x - u - (w - u)) i m * KKernel A h t (w - u) m j) =
              (fun w => KKernel A h s (x - w) i m * KKernel A h t (w - u) m j) := by
            ext w; congr 2; ring
          exact heq ▸ hsub
        rw [heq_f]; exact hcc.comp (continuous_const.sub continuous_id)
      have hconv_bdd : ∀ u : ℝ, |∫ y : ℝ, KKernel A h s (x - y) i m * KKernel A h t (y - u) m j| ≤
          Real.exp (|s| * geomConst A h Mh) * ∫ w : ℝ, |KKernel A h t w m j| := by
        intro u
        calc |∫ y : ℝ, KKernel A h s (x - y) i m * KKernel A h t (y - u) m j|
            ≤ ∫ y : ℝ, |KKernel A h s (x - y) i m * KKernel A h t (y - u) m j| := by
              simpa [Real.norm_eq_abs] using norm_integral_le_integral_norm
                (fun y : ℝ => KKernel A h s (x - y) i m * KKernel A h t (y - u) m j)
          _ ≤ ∫ y : ℝ, Real.exp (|s| * geomConst A h Mh) * |KKernel A h t (y - u) m j| := by
              refine integral_mono ?_ (((hkt.2.2 m j).comp_sub_right u).norm.const_mul _) fun y => by
                rw [abs_mul]; exact mul_le_mul_of_nonneg_right (hks.2.1 (x - y) i m) (abs_nonneg _)
              exact Integrable.mono' (((hkt.2.2 m j).comp_sub_right u).norm.const_mul (Real.exp (|s| * geomConst A h Mh)))
                ((((hks.1 i m).comp (continuous_const.sub continuous_id)).aestronglyMeasurable.mul
                  ((hkt.2.2 m j).comp_sub_right u).aestronglyMeasurable)).norm
                (ae_of_all _ fun y => by
                  rw [Real.norm_eq_abs, abs_of_nonneg (abs_nonneg _), abs_mul]
                  exact mul_le_mul_of_nonneg_right (hks.2.1 (x - y) i m) (abs_nonneg _))
          _ = Real.exp (|s| * geomConst A h Mh) * ∫ y : ℝ, |KKernel A h t (y - u) m j| := integral_const_mul _ _
          _ = Real.exp (|s| * geomConst A h Mh) * ∫ w : ℝ, |KKernel A h t w m j| := by
              congr 1; exact integral_sub_right_eq_self (μ := volume) (fun w => |KKernel A h t w m j|) u
      exact Integrable.mono' ((hfj j).norm.const_mul (Real.exp (|s| * geomConst A h Mh) * ∫ w : ℝ, |KKernel A h t w m j|))
        (hconv_cont.aestronglyMeasurable.mul (hfj j).aestronglyMeasurable)
        (ae_of_all _ fun u => by
          rw [Real.norm_eq_abs, abs_mul]
          exact mul_le_mul_of_nonneg_right (hconv_bdd u) (abs_nonneg _))
    have hS1 : Integrable (fun u : ℝ => ∑ m : Fin n, (NormedSpace.exp (s • A)) i m * (KKernel A h t (x - u) m j * f u j)) :=
      integrable_finsetSum _ fun m _ => hi1 m
    have hS2 : Integrable (fun u : ℝ => ∑ m : Fin n, KKernel A h s (x - u) i m * ((NormedSpace.exp (t • A)) m j * f u j)) :=
      integrable_finsetSum _ fun m _ => hi2 m
    have hS3 : Integrable (fun u : ℝ => ∑ m : Fin n, (∫ y : ℝ, KKernel A h s (x - y) i m * KKernel A h t (y - u) m j) * f u j) :=
      integrable_finsetSum _ fun m _ => hi3 m
    have hS12 : Integrable (fun u : ℝ =>
        (∑ m : Fin n, (NormedSpace.exp (s • A)) i m * (KKernel A h t (x - u) m j * f u j)) +
        (∑ m : Fin n, KKernel A h s (x - u) i m * ((NormedSpace.exp (t • A)) m j * f u j))) := hS1.add hS2
    rw [integral_add hS12 hS3, integral_add hS1 hS2,
      integral_finsetSum _ fun m _ => hi1 m, integral_finsetSum _ fun m _ => hi2 m,
      integral_finsetSum _ fun m _ => hi3 m]
    simp_rw [integral_const_mul]
  simp_rw [hcomb, Finset.sum_add_distrib]
  rw [Finset.sum_comm (f := fun j m => (NormedSpace.exp (s • A)) i m * ∫ u, KKernel A h t (x - u) m j * f u j),
      Finset.sum_comm (f := fun j m => ∫ u, KKernel A h s (x - u) i m * ((NormedSpace.exp (t • A)) m j * f u j)),
      Finset.sum_comm (f := fun j m => ∫ u, (∫ y, KKernel A h s (x - y) i m * KKernel A h t (y - u) m j) * f u j)]
  ring

/-! ### Part 5: Pointwise ODE uniqueness via dominated differentiation and Baire category -/

/-- Uniform sup bound on `convolution h f` from `‖h‖_∞ ≤ Mh` and `∫ ‖f‖ ≤ M`. -/
lemma norm_convolution_le {n : ℕ} (h : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (hh_cont : Continuous h) {Mh : ℝ} (hMh0 : 0 ≤ Mh) (hh_bdd : ∀ x i j, |h x i j| ≤ Mh)
    {f : ℝ → Fin n → ℝ} (hf : Integrable f) {M : ℝ} (hM : (∫ x : ℝ, ‖f x‖) ≤ M) (u : ℝ) :
    ‖OMA.S_mo_101969.convolution h f u‖ ≤ (n : ℝ) * Mh * M := by
  have hh_entry_cont : ∀ i j, Continuous (fun y => h y i j) := fun i j =>
    (continuous_apply j).comp ((continuous_apply i).comp hh_cont)
  have hM0 : 0 ≤ M := le_trans (integral_nonneg fun _ => norm_nonneg _) hM
  rw [pi_norm_le_iff_of_nonneg (by positivity)]
  intro i
  rw [convolution_apply h f hh_entry_cont hh_bdd hf u i, Real.norm_eq_abs]
  have hfj : ∀ j : Fin n, Integrable (fun y => f y j) := fun j => (integrable_pi_iff.mp hf) j
  calc |∑ j : Fin n, ∫ y : ℝ, h (u - y) i j * f y j|
      ≤ ∑ j : Fin n, |∫ y : ℝ, h (u - y) i j * f y j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j : Fin n, ∫ y : ℝ, Mh * ‖f y‖ := Finset.sum_le_sum fun j _ => by
        calc |∫ y : ℝ, h (u - y) i j * f y j|
            ≤ ∫ y : ℝ, |h (u - y) i j * f y j| := by
              simpa [Real.norm_eq_abs] using norm_integral_le_integral_norm (fun y : ℝ => h (u - y) i j * f y j)
          _ ≤ ∫ y : ℝ, Mh * ‖f y‖ := by
              refine integral_mono ?_ (hf.norm.const_mul Mh) fun y => by
                rw [abs_mul]
                exact mul_le_mul (hh_bdd (u - y) i j) (norm_le_pi_norm (f y) j) (abs_nonneg _) hMh0
              exact Integrable.mono' (hf.norm.const_mul Mh)
                (((hh_entry_cont i j).comp (continuous_const.sub continuous_id)).aestronglyMeasurable.mul
                  (hfj j).aestronglyMeasurable).norm
                (ae_of_all _ fun y => by
                  rw [Real.norm_eq_abs, abs_of_nonneg (abs_nonneg _), abs_mul]
                  exact mul_le_mul (hh_bdd (u - y) i j) (norm_le_pi_norm (f y) j) (abs_nonneg _) hMh0)
    _ = ∑ _j : Fin n, Mh * ∫ y : ℝ, ‖f y‖ := by simp_rw [integral_const_mul]
    _ = (n : ℝ) * (Mh * ∫ y : ℝ, ‖f y‖) := by simp
    _ ≤ (n : ℝ) * (Mh * M) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hM hMh0) (Nat.cast_nonneg n)
    _ = (n : ℝ) * Mh * M := by ring

/-- Operator-norm bound `‖M.mulVec v‖ ≤ ‖M‖ * ‖v‖` for `Matrix.linftyOpNormedRing`. -/
lemma matrix_norm_mulVec_le {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (v : Fin n → ℝ) :
    ‖M.mulVec v‖ ≤ ‖M‖ * ‖v‖ := by
  rw [pi_norm_le_iff_of_nonneg (mul_nonneg (norm_nonneg M) (norm_nonneg v))]
  intro i
  simp only [Matrix.mulVec, dotProduct, Real.norm_eq_abs]
  calc |∑ j : Fin n, M i j * v j|
      ≤ ∑ j : Fin n, |M i j| * |v j| := by
        simpa [abs_mul] using Finset.abs_sum_le_sum_abs (fun j => M i j * v j) Finset.univ
    _ ≤ ∑ j : Fin n, |M i j| * ‖v‖ := Finset.sum_le_sum fun j _ =>
        mul_le_mul_of_nonneg_left (norm_le_pi_norm v j) (abs_nonneg _)
    _ = (∑ j : Fin n, |M i j|) * ‖v‖ := (Finset.sum_mul _ _ _).symm
    _ ≤ ‖M‖ * ‖v‖ := by
        refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg v)
        rw [Matrix.linfty_opNorm_def]
        have hnn : (∑ j : Fin n, ‖M i j‖₊) ≤ Finset.univ.sup (fun r : Fin n => ∑ j : Fin n, ‖M r j‖₊) :=
          Finset.le_sup (f := fun r : Fin n => ∑ j : Fin n, ‖M r j‖₊) (Finset.mem_univ i)
        have hnn' : ((∑ j : Fin n, ‖M i j‖₊ : ℝ≥0) : ℝ) ≤
            ((Finset.univ.sup (fun r : Fin n => ∑ j : Fin n, ‖M r j‖₊) : ℝ≥0) : ℝ) :=
          NNReal.coe_le_coe.mpr hnn
        simpa [NNReal.coe_sum, Real.norm_eq_abs] using hnn'

/-- Entrywise derivative of `s ↦ (NormedSpace.exp (s • A)) i j`. -/
lemma hasDerivAt_exp_smul_entry {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (t : ℝ) (i j : Fin n) :
    HasDerivAt (fun s : ℝ => (NormedSpace.exp (s • A)) i j) ((NormedSpace.exp (t • A) * A) i j) t := by
  let projIJ : Matrix (Fin n) (Fin n) ℝ →L[ℝ] ℝ :=
    LinearMap.mkContinuous
      { toFun := fun M => M i j
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
      1
      (fun M => by
        rw [one_mul, Matrix.linfty_opNorm_def]
        have hnn : ‖M i j‖₊ ≤ Finset.univ.sup (fun r : Fin n => ∑ k : Fin n, ‖M r k‖₊) :=
          le_trans (Finset.single_le_sum (f := fun k : Fin n => ‖M i k‖₊) (fun _ _ => bot_le) (Finset.mem_univ j))
            (Finset.le_sup (f := fun r : Fin n => ∑ k : Fin n, ‖M r k‖₊) (Finset.mem_univ i))
        exact_mod_cast hnn)
  exact projIJ.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_exp_smul_const A t)

/-- Entrywise derivative of `s ↦ (NormedSpace.exp ((c - s) • A)) i j`. -/
lemma hasDerivAt_exp_sub_smul_entry {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (c t : ℝ) (i j : Fin n) :
    HasDerivAt (fun s : ℝ => (NormedSpace.exp ((c - s) • A)) i j)
      (-((NormedSpace.exp ((c - t) • A) * A) i j)) t := by
  have hd1 := hasDerivAt_exp_smul_entry A (c - t) i j
  have hd2 : HasDerivAt (fun s : ℝ => c - s) (-1) t := by
    have h := (hasDerivAt_const t c).sub (hasDerivAt_id t)
    simpa [Pi.sub_def] using h
  simpa [Function.comp_def] using hd1.comp t hd2

/-- Product rule for `s ↦ (NormedSpace.exp ((c - s) • A)).mulVec (v s)` within a set `S`. -/
lemma hasDerivWithinAt_exp_sub_smul_mulVec {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (c : ℝ)
    {v : ℝ → Fin n → ℝ} {v' : Fin n → ℝ} {S : Set ℝ} {t : ℝ}
    (hv : HasDerivWithinAt v v' S t) :
    HasDerivWithinAt (fun s : ℝ => (NormedSpace.exp ((c - s) • A)).mulVec (v s))
      ((NormedSpace.exp ((c - t) • A)).mulVec v' - (NormedSpace.exp ((c - t) • A) * A).mulVec (v t)) S t := by
  rw [hasDerivWithinAt_pi]
  intro i
  have hvi : ∀ j : Fin n, HasDerivWithinAt (fun s => v s j) (v' j) S t := fun j =>
    hasDerivWithinAt_pi.mp hv j
  have hterm : ∀ j ∈ (Finset.univ : Finset (Fin n)),
      HasDerivWithinAt (fun s => (NormedSpace.exp ((c - s) • A)) i j * v s j)
        ((-((NormedSpace.exp ((c - t) • A) * A) i j)) * v t j + (NormedSpace.exp ((c - t) • A)) i j * v' j) S t :=
    fun j _ => (hasDerivAt_exp_sub_smul_entry A c t i j).hasDerivWithinAt.mul (hvi j)
  have hsum := HasDerivWithinAt.fun_sum hterm
  have hfun : (fun s => ((NormedSpace.exp ((c - s) • A)).mulVec (v s)) i) =
      fun s => ∑ j : Fin n, (NormedSpace.exp ((c - s) • A)) i j * v s j := by
    ext s; simp [Matrix.mulVec, dotProduct]
  have hval : (∑ j : Fin n, ((-((NormedSpace.exp ((c - t) • A) * A) i j)) * v t j +
      (NormedSpace.exp ((c - t) • A)) i j * v' j)) =
      ((NormedSpace.exp ((c - t) • A)).mulVec v' - (NormedSpace.exp ((c - t) • A) * A).mulVec (v t)) i := by
    simp only [Pi.sub_apply, Matrix.mulVec, dotProduct, Finset.sum_add_distrib, neg_mul,
      Finset.sum_neg_distrib]
    ring
  rw [hfun, ← hval]
  exact hsum

/-- Product rule for `s ↦ (NormedSpace.exp ((c - s) • A)).mulVec (v s)` at `t`. -/
lemma hasDerivAt_exp_sub_smul_mulVec {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (c : ℝ)
    {v : ℝ → Fin n → ℝ} {v' : Fin n → ℝ} {t : ℝ}
    (hv : HasDerivAt v v' t) :
    HasDerivAt (fun s : ℝ => (NormedSpace.exp ((c - s) • A)).mulVec (v s))
      ((NormedSpace.exp ((c - t) • A)).mulVec v' - (NormedSpace.exp ((c - t) • A) * A).mulVec (v t)) t := by
  have h := hasDerivWithinAt_exp_sub_smul_mulVec A c (hv.hasDerivWithinAt (s := Set.univ))
  rwa [hasDerivWithinAt_univ] at h

/-- Pointwise bounds on `q(s, u)` and `q'(s, u)` over a compact `[c, d]` where `‖q(s)‖₁ ≤ M`. -/
lemma ode_pointwise_bounds_on_Icc {n : ℕ}
    (q : ℝ → ℝ → Fin n → ℝ) (A : Matrix (Fin n) (Fin n) ℝ)
    (h : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (hq_ode : ∀ τ ∈ Set.Ici (0 : ℝ), ∀ x : ℝ,
      HasDerivWithinAt (fun s => q s x) (A.mulVec (q τ x) + OMA.S_mo_101969.convolution h (q τ) x)
        (Set.Ici 0) τ)
    (hq_int : ∀ τ ∈ Set.Ici (0 : ℝ), Integrable (q τ))
    (hh_cont : Continuous h) {Mh : ℝ} (hMh0 : 0 ≤ Mh) (hh_bdd : ∀ x i j, |h x i j| ≤ Mh)
    {c d M : ℝ} (hc0 : 0 ≤ c) (hcd : c ≤ d)
    (hM_bdd : ∀ s ∈ Icc c d, (∫ x : ℝ, ‖q s x‖) ≤ M) :
    ∃ C0 C1 C2 C3 : ℝ, 0 ≤ C0 ∧ 0 ≤ C1 ∧ 0 ≤ C2 ∧ 0 ≤ C3 ∧
      (∀ s ∈ Icc c d, ∀ u : ℝ, ‖q s u‖ ≤ C0 * ‖q c u‖ + C1) ∧
      (∀ s ∈ Icc c d, ∀ u : ℝ, ‖A.mulVec (q s u) + OMA.S_mo_101969.convolution h (q s) u‖ ≤ C2 * ‖q c u‖ + C3) := by
  have hd0 : 0 ≤ d := le_trans hc0 hcd
  have hM0 : 0 ≤ M := le_trans (integral_nonneg fun _ => norm_nonneg _) (hM_bdd c ⟨le_rfl, hcd⟩)
  set Emax := Real.exp (d * ‖A‖)
  have hEmax0 : 0 ≤ Emax := Real.exp_nonneg _
  set Bconv := (n : ℝ) * Mh * M
  have hBconv0 : 0 ≤ Bconv := by positivity
  have hq_main : ∀ s ∈ Icc c d, ∀ u : ℝ,
      ‖q s u‖ ≤ Emax * Emax * ‖q c u‖ + Emax * (Emax * Bconv * (d - c)) := by
    intro s hs u
    let v : ℝ → Fin n → ℝ := fun t => (NormedSpace.exp ((-t) • A)).mulVec (q t u)
    have hv_deriv : ∀ t ∈ Icc c d, HasDerivWithinAt v
        ((NormedSpace.exp ((-t) • A)).mulVec (OMA.S_mo_101969.convolution h (q t) u)) (Icc c d) t := by
      intro t ht
      have ht0 : t ∈ Ici (0 : ℝ) := le_trans hc0 ht.1
      have hq_d : HasDerivWithinAt (fun r => q r u)
          (A.mulVec (q t u) + OMA.S_mo_101969.convolution h (q t) u) (Icc c d) t :=
        (hq_ode t ht0 u).mono (fun r hr => le_trans hc0 hr.1)
      have hprod := hasDerivWithinAt_exp_sub_smul_mulVec A 0 hq_d
      have hsimpl :
          (NormedSpace.exp ((0 - t) • A)).mulVec (A.mulVec (q t u) + OMA.S_mo_101969.convolution h (q t) u) -
            (NormedSpace.exp ((0 - t) • A) * A).mulVec (q t u) =
          (NormedSpace.exp ((-t) • A)).mulVec (OMA.S_mo_101969.convolution h (q t) u) := by
        rw [zero_sub, Matrix.mulVec_add, Matrix.mulVec_mulVec]
        abel
      rw [hsimpl] at hprod
      simpa [v] using hprod
    have hv_bound : ∀ t ∈ Icc c d,
        ‖(NormedSpace.exp ((-t) • A)).mulVec (OMA.S_mo_101969.convolution h (q t) u)‖ ≤ Emax * Bconv := by
      intro t ht
      have ht0 : 0 ≤ t := le_trans hc0 ht.1
      have hnorm_e : ‖NormedSpace.exp ((-t) • A)‖ ≤ Emax := by
        calc ‖NormedSpace.exp ((-t) • A)‖ ≤ Real.exp ‖(-t) • A‖ := norm_exp_matrix_le (by simp) _
          _ = Real.exp (t * ‖A‖) := by rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_of_nonneg ht0]
          _ ≤ Real.exp (d * ‖A‖) := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right ht.2 (norm_nonneg _))
      exact le_trans (matrix_norm_mulVec_le _ _)
        (mul_le_mul hnorm_e (norm_convolution_le h hh_cont hMh0 hh_bdd (hq_int t ht0) (hM_bdd t ht) u)
          (norm_nonneg _) hEmax0)
    have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := v)
      (fun t ht => hv_deriv t ht) hv_bound (convex_Icc c d) ⟨le_rfl, hcd⟩ hs
    have hnorm_vc : ‖v c‖ ≤ Emax * ‖q c u‖ := by
      have hnorm_e : ‖NormedSpace.exp ((-c) • A)‖ ≤ Emax := by
        calc ‖NormedSpace.exp ((-c) • A)‖ ≤ Real.exp ‖(-c) • A‖ := norm_exp_matrix_le (by simp) _
          _ = Real.exp (c * ‖A‖) := by rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_of_nonneg hc0]
          _ ≤ Real.exp (d * ‖A‖) := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hcd (norm_nonneg _))
      exact le_trans (matrix_norm_mulVec_le _ _) (mul_le_mul_of_nonneg_right hnorm_e (norm_nonneg _))
    have hnorm_vs : ‖v s‖ ≤ Emax * ‖q c u‖ + Emax * Bconv * (d - c) := by
      have htri : ‖v s‖ - ‖v c‖ ≤ ‖v s - v c‖ := norm_sub_norm_le _ _
      have hsc : ‖s - c‖ ≤ d - c := by
        rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hs.1)]
        linarith [hs.2]
      have : ‖v s - v c‖ ≤ Emax * Bconv * (d - c) :=
        le_trans hmvt (mul_le_mul_of_nonneg_left hsc (mul_nonneg hEmax0 hBconv0))
      linarith
    have hrec : q s u = (NormedSpace.exp (s • A)).mulVec (v s) := by
      simp only [v, Matrix.mulVec_mulVec]
      have ha : NormedSpace.exp (s • A + (-s) • A) =
          NormedSpace.exp (s • A) * NormedSpace.exp ((-s) • A) :=
        NormedSpace.exp_add_of_commute ((Commute.refl A).smul_left s |>.smul_right (-s))
      rw [← ha, ← add_smul, add_neg_cancel, zero_smul, NormedSpace.exp_zero, Matrix.one_mulVec]
    have hnorm_es : ‖NormedSpace.exp (s • A)‖ ≤ Emax := by
      have hs0 : 0 ≤ s := le_trans hc0 hs.1
      calc ‖NormedSpace.exp (s • A)‖ ≤ Real.exp ‖s • A‖ := norm_exp_matrix_le (by simp) _
        _ = Real.exp (s * ‖A‖) := by rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hs0]
        _ ≤ Real.exp (d * ‖A‖) := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hs.2 (norm_nonneg _))
    rw [hrec]
    calc ‖(NormedSpace.exp (s • A)).mulVec (v s)‖
        ≤ ‖NormedSpace.exp (s • A)‖ * ‖v s‖ := matrix_norm_mulVec_le _ _
      _ ≤ Emax * (Emax * ‖q c u‖ + Emax * Bconv * (d - c)) :=
          mul_le_mul hnorm_es hnorm_vs (norm_nonneg _) hEmax0
      _ = Emax * Emax * ‖q c u‖ + Emax * (Emax * Bconv * (d - c)) := by ring
  refine ⟨Emax * Emax, Emax * (Emax * Bconv * (d - c)),
    ‖A‖ * (Emax * Emax), ‖A‖ * (Emax * (Emax * Bconv * (d - c))) + Bconv,
    by positivity, by positivity, by positivity, by positivity, hq_main, ?_⟩
  intro s hs u
  have hs0 : 0 ≤ s := le_trans hc0 hs.1
  have hq_le := hq_main s hs u
  calc ‖A.mulVec (q s u) + OMA.S_mo_101969.convolution h (q s) u‖
      ≤ ‖A.mulVec (q s u)‖ + ‖OMA.S_mo_101969.convolution h (q s) u‖ := norm_add_le _ _
    _ ≤ ‖A‖ * ‖q s u‖ + Bconv :=
        add_le_add (matrix_norm_mulVec_le A (q s u)) (norm_convolution_le h hh_cont hMh0 hh_bdd (hq_int s hs0) (hM_bdd s hs) u)
    _ ≤ ‖A‖ * (Emax * Emax * ‖q c u‖ + Emax * (Emax * Bconv * (d - c))) + Bconv := by
        have := mul_le_mul_of_nonneg_left hq_le (norm_nonneg A); linarith
    _ = ‖A‖ * (Emax * Emax) * ‖q c u‖ + (‖A‖ * (Emax * (Emax * Bconv * (d - c))) + Bconv) := by ring

/-- On any compact interval `[c, d] ⊆ [0, ∞)` where `s ↦ ∫ ‖q s x‖` is bounded,
`q s x = Eop A h (s - c) (q c) x` for all `s ∈ [c, d]` and all `x : ℝ`. -/
lemma eq_Eop_on_Icc {n : ℕ}
    (q : ℝ → ℝ → Fin n → ℝ) (A : Matrix (Fin n) (Fin n) ℝ)
    (h : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (hq_ode : ∀ τ ∈ Set.Ici (0 : ℝ), ∀ x : ℝ,
      HasDerivWithinAt (fun s => q s x) (A.mulVec (q τ x) + OMA.S_mo_101969.convolution h (q τ) x)
        (Set.Ici 0) τ)
    (hq_int : ∀ τ ∈ Set.Ici (0 : ℝ), Integrable (q τ))
    (hh_cont : Continuous h) {Mh : ℝ} (hMh0 : 0 ≤ Mh) (hh_bdd : ∀ x i j, |h x i j| ≤ Mh)
    (hh_int : ∀ i j, Integrable (fun x => h x i j))
    {c d M : ℝ} (hc0 : 0 ≤ c) (hcd : c ≤ d)
    (hM_bdd : ∀ s ∈ Icc c d, (∫ x : ℝ, ‖q s x‖) ≤ M) :
    ∀ s ∈ Icc c d, ∀ x : ℝ, q s x = Eop A h (s - c) (q c) x := by
  have hh_entry_cont : ∀ i j, Continuous (fun y => h y i j) := fun i j =>
    (continuous_apply j).comp ((continuous_apply i).comp hh_cont)
  obtain ⟨C0, C1, C2, C3, hC0, hC1, hC2, hC3, hq_bnd, hqd_bnd⟩ :=
    ode_pointwise_bounds_on_Icc q A h hq_ode hq_int hh_cont hMh0 hh_bdd hc0 hcd hM_bdd
  set T := d - c
  have hT0 : 0 ≤ T := sub_nonneg.mpr hcd
  have hgm := gMaj_props A h hh_cont hMh0 hh_bdd hh_int hT0
  -- Show w(s, x) := Eop A h (c - s) (q s) x is constant on [c, d]
  have hw_const : ∀ s ∈ Icc c d, ∀ x : ℝ, Eop A h (c - s) (q s) x = q c x := by
    intro s hs x
    rcases eq_or_lt_of_le hs.1 with rfl | hcs
    · simp [Eop_zero]
    ext i
    let w : ℝ → ℝ := fun r => Eop A h (c - r) (q r) x i
    -- 1. ContinuousOn w (Icc c s)
    have hw_cont : ContinuousOn w (Icc c s) := by
      have heq_w : ∀ r ∈ Icc c s, w r =
          ((NormedSpace.exp ((c - r) • A)).mulVec (q r x)) i +
          ∑ j : Fin n, ∫ u : ℝ, KKernel A h (c - r) (x - u) i j * q r u j := by
        intro r hr
        have hkr := kKernel_props A h hh_cont hMh0 hh_bdd hh_int (c - r)
        simp only [w, Eop, Pi.add_apply]
        rw [convolution_apply _ _ hkr.1 hkr.2.1 (hq_int r (le_trans hc0 hr.1)) x i]
      refine ContinuousOn.congr ?_ heq_w
      have hc1 : ContinuousOn (fun r => ((NormedSpace.exp ((c - r) • A)).mulVec (q r x)) i) (Icc c s) := by
        have hq_cont_x : ContinuousOn (fun r => q r x) (Icc c s) := fun r hr =>
          ((hq_ode r (le_trans hc0 hr.1) x).continuousWithinAt).mono (fun t ht => le_trans hc0 ht.1)
        have hexp_entry : ∀ j : Fin n, Continuous (fun r : ℝ => (NormedSpace.exp ((c - r) • A)) i j) :=
          fun j => continuous_iff_continuousAt.mpr fun r => (hasDerivAt_exp_sub_smul_entry A c r i j).continuousAt
        have heq_i : (fun r => ((NormedSpace.exp ((c - r) • A)).mulVec (q r x)) i) =
            fun r => ∑ j : Fin n, (NormedSpace.exp ((c - r) • A)) i j * q r x j := by
          ext r; simp [Matrix.mulVec, dotProduct]
        rw [heq_i]
        exact continuousOn_finsetSum _ fun j _ =>
          (hexp_entry j).continuousOn.mul
            (fun r hr => (continuous_apply j).continuousAt.comp_continuousWithinAt (hq_cont_x r hr))
      refine hc1.add (continuousOn_finsetSum _ fun j _ => ?_)
      -- Dominated continuity of r ↦ ∫ u, K(c - r, x - u) i j * q r u j on Icc c s
      let M_G := (n : ℝ) ^ 2 * Real.exp (T * geomConst A h Mh)
      let bound_u : ℝ → ℝ := fun u => M_G * C0 * ‖q c u‖ + C1 * GMaj A h T (x - u)
      have hbound_int : Integrable bound_u :=
        ((hq_int c hc0).norm.const_mul (M_G * C0)).add ((hgm.2.1.comp_sub_left x).const_mul C1)
      refine continuousOn_of_dominated (bound := bound_u) ?_ ?_ hbound_int ?_
      · intro r hr
        have hkr := kKernel_props A h hh_cont hMh0 hh_bdd hh_int (c - r)
        have hqrj : Integrable (fun u => q r u j) := (integrable_pi_iff.mp (hq_int r (le_trans hc0 hr.1))) j
        exact (((hkr.1 i j).comp (continuous_const.sub continuous_id)).aestronglyMeasurable).mul
          hqrj.aestronglyMeasurable
      · intro r hr
        have hr_cd : r ∈ Icc c d := ⟨hr.1, le_trans hr.2 hs.2⟩
        have hcr_le : |c - r| ≤ T := by
          rw [abs_of_nonpos (sub_nonpos.mpr hr.1)]; linarith [hr_cd.2]
        exact ae_of_all _ fun u => by
          rw [Real.norm_eq_abs, abs_mul]
          have hK_le : |KKernel A h (c - r) (x - u) i j| ≤ GMaj A h T (x - u) :=
            hgm.2.2.1 (c - r) hcr_le (x - u) i j
          have hG_le : GMaj A h T (x - u) ≤ M_G := (hgm.1 (x - u)).2
          have hq_le : |q r u j| ≤ C0 * ‖q c u‖ + C1 :=
            le_trans (norm_le_pi_norm (q r u) j) (hq_bnd r hr_cd u)
          calc |KKernel A h (c - r) (x - u) i j| * |q r u j|
              ≤ GMaj A h T (x - u) * (C0 * ‖q c u‖ + C1) :=
                mul_le_mul hK_le hq_le (abs_nonneg _) (hgm.1 (x - u)).1
            _ = GMaj A h T (x - u) * (C0 * ‖q c u‖) + C1 * GMaj A h T (x - u) := by ring
            _ ≤ M_G * (C0 * ‖q c u‖) + C1 * GMaj A h T (x - u) := by
                have := mul_le_mul_of_nonneg_right hG_le (mul_nonneg hC0 (norm_nonneg (q c u))); linarith
            _ = bound_u u := by simp only [bound_u]; ring
      · exact ae_of_all _ fun u => by
          have hKc : Continuous (fun r => KKernel A h (c - r) (x - u) i j) := by
            have h1 : Continuous (fun t => KKernel A h t (x - u) i j) :=
              continuous_iff_continuousAt.mpr fun t =>
                (hasDerivAt_kKernel A h hh_cont hMh0 hh_bdd hh_int t (x - u) i j).continuousAt
            exact h1.comp (continuous_const.sub continuous_id)
          have hqc : ContinuousOn (fun r => q r u j) (Icc c s) := fun r hr =>
            (continuous_apply j).continuousAt.comp_continuousWithinAt
              (((hq_ode r (le_trans hc0 hr.1) u).continuousWithinAt).mono (fun t ht => le_trans hc0 ht.1))
          exact hKc.continuousOn.mul hqc
    -- 2. For every r ∈ Ioo c s, HasDerivAt w 0 r
    have hw_deriv : ∀ r ∈ Ioo c s, HasDerivAt w 0 r := by
      intro r hr
      have hr_cd : r ∈ Icc c d := ⟨hr.1.le, le_trans hr.2.le hs.2⟩
      have hr0 : 0 < r := lt_of_le_of_lt hc0 hr.1
      have hIoo_mem : Ioo c s ∈ 𝓝 r := isOpen_Ioo.mem_nhds hr
      have heq_loc : w =ᶠ[𝓝 r] fun t =>
          ((NormedSpace.exp ((c - t) • A)).mulVec (q t x)) i +
          ∑ j : Fin n, ∫ u : ℝ, KKernel A h (c - t) (x - u) i j * q t u j := by
        filter_upwards [hIoo_mem] with t ht
        have hkt := kKernel_props A h hh_cont hMh0 hh_bdd hh_int (c - t)
        simp only [w, Eop, Pi.add_apply]
        rw [convolution_apply _ _ hkt.1 hkt.2.1 (hq_int t (le_trans hc0 ht.1.le)) x i]
      -- First term derivative: (exp((c - r)A) (h * q r) x) i
      have hd1 : HasDerivAt (fun t => ((NormedSpace.exp ((c - t) • A)).mulVec (q t x)) i)
          (((NormedSpace.exp ((c - r) • A)).mulVec (OMA.S_mo_101969.convolution h (q r) x)) i) r := by
        have hq_dr : HasDerivAt (fun t => q t x)
            (A.mulVec (q r x) + OMA.S_mo_101969.convolution h (q r) x) r :=
          (hq_ode r hr0.le x).hasDerivAt (Ici_mem_nhds hr0)
        have hvec_d := hasDerivAt_exp_sub_smul_mulVec A c hq_dr
        have hsimpl :
            (NormedSpace.exp ((c - r) • A)).mulVec (A.mulVec (q r x) + OMA.S_mo_101969.convolution h (q r) x) -
              (NormedSpace.exp ((c - r) • A) * A).mulVec (q r x) =
            (NormedSpace.exp ((c - r) • A)).mulVec (OMA.S_mo_101969.convolution h (q r) x) := by
          rw [Matrix.mulVec_add, Matrix.mulVec_mulVec]
          abel
        rw [hsimpl] at hvec_d
        exact hasDerivAt_pi.mp hvec_d i
      -- Second term derivative via hasDerivAt_integral_of_dominated_loc_of_deriv_le on Ioo c s
      have hd2 : ∀ j : Fin n, HasDerivAt
          (fun t => ∫ u : ℝ, KKernel A h (c - t) (x - u) i j * q t u j)
          (∫ u : ℝ, ((-KKernelDeriv A h (c - r) (x - u) i j) * q r u j +
            KKernel A h (c - r) (x - u) i j * (A.mulVec (q r u) + OMA.S_mo_101969.convolution h (q r) u) j)) r := by
        intro j
        let M_G := (n : ℝ) ^ 2 * Real.exp (T * geomConst A h Mh)
        let M_Gd := (n : ℝ) ^ 2 * geomConst A h Mh * Real.exp (T * geomConst A h Mh)
        let dom : ℝ → ℝ := fun u =>
          (M_Gd * C0 + M_G * C2) * ‖q c u‖ + C1 * GDerivMaj A h T (x - u) + C3 * GMaj A h T (x - u)
        have hdom_int : Integrable dom :=
          (((hq_int c hc0).norm.const_mul (M_Gd * C0 + M_G * C2)).add
            ((hgm.2.2.2.2.1.comp_sub_left x).const_mul C1)).add
            ((hgm.2.1.comp_sub_left x).const_mul C3)
        have hkr := kKernel_props A h hh_cont hMh0 hh_bdd hh_int (c - r)
        have hqr := hq_int r hr0.le
        have hqrj : Integrable (fun u => q r u j) := (integrable_pi_iff.mp hqr) j
        have hF_meas : ∀ᶠ t in 𝓝 r, AEStronglyMeasurable (fun u => KKernel A h (c - t) (x - u) i j * q t u j) volume := by
          filter_upwards [hIoo_mem] with t ht
          have hkt := kKernel_props A h hh_cont hMh0 hh_bdd hh_int (c - t)
          exact (((hkt.1 i j).comp (continuous_const.sub continuous_id)).aestronglyMeasurable).mul
            ((integrable_pi_iff.mp (hq_int t (le_trans hc0 ht.1.le))) j).aestronglyMeasurable
        have hF_int : Integrable (fun u => KKernel A h (c - r) (x - u) i j * q r u j) volume :=
          Integrable.mono' (hqrj.norm.const_mul (Real.exp (|c - r| * geomConst A h Mh)))
            ((((hkr.1 i j).comp (continuous_const.sub continuous_id)).aestronglyMeasurable).mul hqrj.aestronglyMeasurable)
            (ae_of_all _ fun u => by
              rw [Real.norm_eq_abs, abs_mul]
              exact mul_le_mul_of_nonneg_right (hkr.2.1 (x - u) i j) (abs_nonneg _))
        have hF'_meas : AEStronglyMeasurable
            (fun u => (-KKernelDeriv A h (c - r) (x - u) i j) * q r u j +
              KKernel A h (c - r) (x - u) i j * (A.mulVec (q r u) + OMA.S_mo_101969.convolution h (q r) u) j) volume := by
          have hKd_cont : Continuous (fun y => KKernelDeriv A h (c - r) y i j) := by
            have hp := hKernel_props A h hh_cont hMh0 hh_bdd hh_int
            have hsum_maj : Summable (fun k : ℕ => geomConst A h Mh * ((|c - r| * geomConst A h Mh) ^ k / (k.factorial : ℝ))) :=
              (Real.summable_pow_div_factorial (|c - r| * geomConst A h Mh)).mul_left _
            simp only [KKernelDeriv, Matrix.of_apply]
            refine continuous_tsum (fun k => continuous_const.mul ((hp (k + 1)).1 i j)) hsum_maj fun k y => ?_
            rw [Real.norm_eq_abs, abs_mul, abs_div, abs_pow, Nat.abs_cast]
            calc |c - r| ^ k / (k.factorial : ℝ) * |HKernel A h (k + 1) y i j|
                ≤ |c - r| ^ k / (k.factorial : ℝ) * (geomConst A h Mh) ^ (k + 1) :=
                  mul_le_mul_of_nonneg_left ((hp (k + 1)).2.1 y i j) (by positivity)
              _ = geomConst A h Mh * ((|c - r| * geomConst A h Mh) ^ k / (k.factorial : ℝ)) := by
                  rw [pow_succ, mul_pow]; ring
          have hconv_cont_j : Continuous (fun u => OMA.S_mo_101969.convolution h (q r) u j) := by
            have heq_c : (fun u => OMA.S_mo_101969.convolution h (q r) u j) =
                fun u => ∑ m : Fin n, ∫ y : ℝ, h (u - y) j m * q r y m := by
              ext u; exact convolution_apply h (q r) hh_entry_cont hh_bdd hqr u j
            rw [heq_c]
            exact continuous_finsetSum _ fun m _ =>
              continuous_real_conv (hh_entry_cont j m) (fun y => hh_bdd y j m) ((integrable_pi_iff.mp hqr) m)
          have hAq_meas : AEStronglyMeasurable (fun u => (A.mulVec (q r u)) j) volume := by
            have heq : (fun u => (A.mulVec (q r u)) j) = fun u => ∑ m : Fin n, A j m * q r u m := by
              ext u; simp [Matrix.mulVec, dotProduct]
            rw [heq]
            exact Finset.aestronglyMeasurable_fun_sum Finset.univ fun m _ =>
              ((integrable_pi_iff.mp hqr) m).aestronglyMeasurable.const_mul _
          exact (((hKd_cont.comp (continuous_const.sub continuous_id)).neg.aestronglyMeasurable).mul
              hqrj.aestronglyMeasurable).add
            ((((hkr.1 i j).comp (continuous_const.sub continuous_id)).aestronglyMeasurable).mul
              (hAq_meas.add hconv_cont_j.aestronglyMeasurable))
        have hF'_deriv : ∀ᵐ u ∂volume, ∀ t ∈ Ioo c s, HasDerivAt
            (fun y => KKernel A h (c - y) (x - u) i j * q y u j)
            ((-KKernelDeriv A h (c - t) (x - u) i j) * q t u j +
              KKernel A h (c - t) (x - u) i j * (A.mulVec (q t u) + OMA.S_mo_101969.convolution h (q t) u) j) t := by
          refine ae_of_all _ fun u t ht => ?_
          have ht0 : 0 < t := lt_of_le_of_lt hc0 ht.1
          have hK_d : HasDerivAt (fun y => KKernel A h (c - y) (x - u) i j)
              (-KKernelDeriv A h (c - t) (x - u) i j) t := by
            have hd := (hasDerivAt_kKernel A h hh_cont hMh0 hh_bdd hh_int (c - t) (x - u) i j).comp t
              ((hasDerivAt_const t c).sub (hasDerivAt_id t))
            simpa [Function.comp_def] using hd
          have hq_d : HasDerivAt (fun y => q y u j)
              ((A.mulVec (q t u) + OMA.S_mo_101969.convolution h (q t) u) j) t :=
            hasDerivAt_pi.mp ((hq_ode t ht0.le u).hasDerivAt (Ici_mem_nhds ht0)) j
          exact hK_d.mul hq_d
        have hF'_bound : ∀ᵐ u ∂volume, ∀ t ∈ Ioo c s,
            ‖(-KKernelDeriv A h (c - t) (x - u) i j) * q t u j +
              KKernel A h (c - t) (x - u) i j * (A.mulVec (q t u) + OMA.S_mo_101969.convolution h (q t) u) j‖ ≤ dom u := by
          refine ae_of_all _ fun u t ht => ?_
          have ht_cd : t ∈ Icc c d := ⟨ht.1.le, le_trans ht.2.le hs.2⟩
          have hct_le : |c - t| ≤ T := by
            rw [abs_of_nonpos (sub_nonpos.mpr ht.1.le)]; linarith [ht_cd.2]
          have h1 : |(-KKernelDeriv A h (c - t) (x - u) i j) * q t u j| ≤
              M_Gd * C0 * ‖q c u‖ + C1 * GDerivMaj A h T (x - u) := by
            rw [abs_mul, abs_neg]
            have hKd := hgm.2.2.2.2.2 (c - t) hct_le (x - u) i j
            have hGd := (hgm.2.2.2.1 (x - u)).2
            have hq_le : |q t u j| ≤ C0 * ‖q c u‖ + C1 :=
              le_trans (norm_le_pi_norm (q t u) j) (hq_bnd t ht_cd u)
            calc |KKernelDeriv A h (c - t) (x - u) i j| * |q t u j|
                ≤ GDerivMaj A h T (x - u) * (C0 * ‖q c u‖ + C1) :=
                  mul_le_mul hKd hq_le (abs_nonneg _) (hgm.2.2.2.1 (x - u)).1
              _ = GDerivMaj A h T (x - u) * (C0 * ‖q c u‖) + C1 * GDerivMaj A h T (x - u) := by ring
              _ ≤ M_Gd * (C0 * ‖q c u‖) + C1 * GDerivMaj A h T (x - u) := by
                  have := mul_le_mul_of_nonneg_right hGd (mul_nonneg hC0 (norm_nonneg (q c u))); linarith
              _ = M_Gd * C0 * ‖q c u‖ + C1 * GDerivMaj A h T (x - u) := by ring
          have h2 : |KKernel A h (c - t) (x - u) i j *
              (A.mulVec (q t u) + OMA.S_mo_101969.convolution h (q t) u) j| ≤
              M_G * C2 * ‖q c u‖ + C3 * GMaj A h T (x - u) := by
            rw [abs_mul]
            have hK := hgm.2.2.1 (c - t) hct_le (x - u) i j
            have hG := (hgm.1 (x - u)).2
            have hqd_le : |(A.mulVec (q t u) + OMA.S_mo_101969.convolution h (q t) u) j| ≤
                C2 * ‖q c u‖ + C3 :=
              le_trans (norm_le_pi_norm (A.mulVec (q t u) + OMA.S_mo_101969.convolution h (q t) u) j) (hqd_bnd t ht_cd u)
            calc |KKernel A h (c - t) (x - u) i j| * |(A.mulVec (q t u) + OMA.S_mo_101969.convolution h (q t) u) j|
                ≤ GMaj A h T (x - u) * (C2 * ‖q c u‖ + C3) :=
                  mul_le_mul hK hqd_le (abs_nonneg _) (hgm.1 (x - u)).1
              _ = GMaj A h T (x - u) * (C2 * ‖q c u‖) + C3 * GMaj A h T (x - u) := by ring
              _ ≤ M_G * (C2 * ‖q c u‖) + C3 * GMaj A h T (x - u) := by
                  have := mul_le_mul_of_nonneg_right hG (mul_nonneg hC2 (norm_nonneg (q c u))); linarith
              _ = M_G * C2 * ‖q c u‖ + C3 * GMaj A h T (x - u) := by ring
          calc ‖(-KKernelDeriv A h (c - t) (x - u) i j) * q t u j +
                KKernel A h (c - t) (x - u) i j * (A.mulVec (q t u) + OMA.S_mo_101969.convolution h (q t) u) j‖
              ≤ |(-KKernelDeriv A h (c - t) (x - u) i j) * q t u j| +
                |KKernel A h (c - t) (x - u) i j * (A.mulVec (q t u) + OMA.S_mo_101969.convolution h (q t) u) j| :=
                norm_add_le _ _
            _ ≤ (M_Gd * C0 * ‖q c u‖ + C1 * GDerivMaj A h T (x - u)) +
                (M_G * C2 * ‖q c u‖ + C3 * GMaj A h T (x - u)) := add_le_add h1 h2
            _ = dom u := by simp only [dom]; ring
        exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le hIoo_mem hF_meas hF_int hF'_meas
          hF'_bound hdom_int hF'_deriv).2
      -- Sum hd1 + ∑ hd2 and prove the total derivative is 0 using kKernelDeriv_eq!
      have hd_tot := hd1.add (HasDerivAt.fun_sum (u := Finset.univ) fun j _ => hd2 j)
      have hzero :
          ((NormedSpace.exp ((c - r) • A)).mulVec (OMA.S_mo_101969.convolution h (q r) x)) i +
          ∑ j : Fin n, ∫ u : ℝ, ((-KKernelDeriv A h (c - r) (x - u) i j) * q r u j +
            KKernel A h (c - r) (x - u) i j * (A.mulVec (q r u) + OMA.S_mo_101969.convolution h (q r) u) j) = 0 := by
        have hkr := kKernel_props A h hh_cont hMh0 hh_bdd hh_int (c - r)
        have hqr := hq_int r hr0.le
        have hqr_j : ∀ j : Fin n, Integrable (fun u => q r u j) := fun j => (integrable_pi_iff.mp hqr) j
        -- Expand KKernelDeriv using kKernelDeriv_eq and cancel term by term!
        have hcr_le : |c - r| ≤ T := by rw [abs_of_nonpos (sub_nonpos.mpr hr.1.le)]; linarith [hr_cd.2]
        have hKd_bdd : ∀ y a b, |KKernelDeriv A h (c - r) y a b| ≤
            (n : ℝ) ^ 2 * geomConst A h Mh * Real.exp (T * geomConst A h Mh) := fun y a b =>
          le_trans (hgm.2.2.2.2.2 (c - r) hcr_le y a b) (hgm.2.2.2.1 y).2
        -- Term A: ∑ j, ∫ (-K'(c-r, x-u) i j * q r u j)
        -- = - ∑ j, ∫ (∑ m, K i m * A m j) q_j - ∑ j, ∫ (∑ m, exp i m * h m j) q_j - ∑ j, ∫ (∑ m, (K * h) i m j) q_j
        -- Term B: ∑ j, ∫ K(c-r, x-u) i j * ((A q)_j + (h * q)_j)
        -- = ∑ m, ∫ K i m * (∑ j, A m j * q_j) + ∑ m, ∫ K i m * (∑ j, ∫ v, h(u-v) m j * q_j(v))
        -- And Fubini equates the double-convolution terms!
        have htermA : ∀ j : Fin n,
            (∫ u : ℝ, ((-KKernelDeriv A h (c - r) (x - u) i j) * q r u j +
              KKernel A h (c - r) (x - u) i j * (A.mulVec (q r u) + OMA.S_mo_101969.convolution h (q r) u) j)) =
            -(∑ m : Fin n, ∫ u : ℝ, KKernel A h (c - r) (x - u) i m * (A m j * q r u j)) -
            (∑ m : Fin n, (NormedSpace.exp ((c - r) • A)) i m * ∫ u : ℝ, h (x - u) m j * q r u j) -
            (∑ m : Fin n, ∫ u : ℝ, (∫ y : ℝ, KKernel A h (c - r) (x - y) i m * h (y - u) m j) * q r u j) +
            (∑ m : Fin n, ∫ u : ℝ, KKernel A h (c - r) (x - u) i j * (A j m * q r u m)) +
            (∑ m : Fin n, ∫ u : ℝ, (∫ y : ℝ, KKernel A h (c - r) (x - y) i j * h (y - u) j m) * q r u m) := by
          intro j
          have hi_t1 : Integrable (fun u => (-KKernelDeriv A h (c - r) (x - u) i j) * q r u j) := by
            have hKd_cont : Continuous (fun y => KKernelDeriv A h (c - r) y i j) := by
              have hp := hKernel_props A h hh_cont hMh0 hh_bdd hh_int
              have hsum_maj : Summable (fun k : ℕ => geomConst A h Mh * ((|c - r| * geomConst A h Mh) ^ k / (k.factorial : ℝ))) :=
                (Real.summable_pow_div_factorial (|c - r| * geomConst A h Mh)).mul_left _
              simp only [KKernelDeriv, Matrix.of_apply]
              refine continuous_tsum (fun k => continuous_const.mul ((hp (k + 1)).1 i j)) hsum_maj fun k y => ?_
              rw [Real.norm_eq_abs, abs_mul, abs_div, abs_pow, Nat.abs_cast]
              calc |c - r| ^ k / (k.factorial : ℝ) * |HKernel A h (k + 1) y i j|
                  ≤ |c - r| ^ k / (k.factorial : ℝ) * (geomConst A h Mh) ^ (k + 1) :=
                    mul_le_mul_of_nonneg_left ((hp (k + 1)).2.1 y i j) (by positivity)
                _ = geomConst A h Mh * ((|c - r| * geomConst A h Mh) ^ k / (k.factorial : ℝ)) := by
                    rw [pow_succ, mul_pow]; ring
            exact Integrable.mono' ((hqr_j j).norm.const_mul _)
              (((hKd_cont.comp (continuous_const.sub continuous_id)).neg.aestronglyMeasurable).mul (hqr_j j).aestronglyMeasurable)
              (ae_of_all _ fun u => by
                rw [Real.norm_eq_abs, abs_mul, abs_neg]
                exact mul_le_mul_of_nonneg_right (hKd_bdd (x - u) i j) (abs_nonneg _))
          have hi_t2a : Integrable (fun u => KKernel A h (c - r) (x - u) i j * (A.mulVec (q r u)) j) := by
            simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
            refine integrable_finsetSum _ fun m _ =>
              Integrable.mono' (((hqr_j m).norm.const_mul |A j m|).const_mul (Real.exp (|c - r| * geomConst A h Mh)))
                ((((hkr.1 i j).comp (continuous_const.sub continuous_id)).aestronglyMeasurable).mul
                  ((hqr_j m).aestronglyMeasurable.const_mul _))
                (ae_of_all _ fun u => by
                  rw [Real.norm_eq_abs, abs_mul, abs_mul]
                  exact mul_le_mul_of_nonneg_right (hkr.2.1 (x - u) i j) (mul_nonneg (abs_nonneg _) (abs_nonneg _)))
          have hi_t2b : Integrable (fun u => KKernel A h (c - r) (x - u) i j * OMA.S_mo_101969.convolution h (q r) u j) := by
            have heq_c : (fun u => KKernel A h (c - r) (x - u) i j * OMA.S_mo_101969.convolution h (q r) u j) =
                fun u => ∑ m : Fin n, KKernel A h (c - r) (x - u) i j * ∫ v : ℝ, h (u - v) j m * q r v m := by
              ext u
              rw [convolution_apply h (q r) hh_entry_cont hh_bdd hqr u j, Finset.mul_sum]
            rw [heq_c]
            refine integrable_finsetSum _ fun m _ => ?_
            have hc := (integrable_real_conv (hh_int j m) (hqr_j m)).1
            exact Integrable.mono' (hc.norm.const_mul (Real.exp (|c - r| * geomConst A h Mh)))
              ((((hkr.1 i j).comp (continuous_const.sub continuous_id)).aestronglyMeasurable).mul hc.aestronglyMeasurable)
              (ae_of_all _ fun u => by
                rw [Real.norm_eq_abs, abs_mul]
                exact mul_le_mul_of_nonneg_right (hkr.2.1 (x - u) i j) (abs_nonneg _))
          have hsplit_u : (fun u => (-KKernelDeriv A h (c - r) (x - u) i j) * q r u j +
              KKernel A h (c - r) (x - u) i j * (A.mulVec (q r u) + OMA.S_mo_101969.convolution h (q r) u) j) =
              fun u => (-KKernelDeriv A h (c - r) (x - u) i j) * q r u j +
                (KKernel A h (c - r) (x - u) i j * (A.mulVec (q r u)) j +
                 KKernel A h (c - r) (x - u) i j * OMA.S_mo_101969.convolution h (q r) u j) := by
            ext u; simp only [Pi.add_apply]; ring
          have hi_t2ab : Integrable (fun u => KKernel A h (c - r) (x - u) i j * (A.mulVec (q r u)) j +
              KKernel A h (c - r) (x - u) i j * OMA.S_mo_101969.convolution h (q r) u j) := hi_t2a.add hi_t2b
          rw [hsplit_u, integral_add hi_t1 hi_t2ab, integral_add hi_t2a hi_t2b]
          -- Expand each of the three integrals
          have hI1 : (∫ u : ℝ, (-KKernelDeriv A h (c - r) (x - u) i j) * q r u j) =
              -(∑ m : Fin n, ∫ u : ℝ, KKernel A h (c - r) (x - u) i m * (A m j * q r u j)) -
              (∑ m : Fin n, (NormedSpace.exp ((c - r) • A)) i m * ∫ u : ℝ, h (x - u) m j * q r u j) -
              (∑ m : Fin n, ∫ u : ℝ, (∫ y : ℝ, KKernel A h (c - r) (x - y) i m * h (y - u) m j) * q r u j) := by
            have hneg : (∫ u : ℝ, (-KKernelDeriv A h (c - r) (x - u) i j) * q r u j) =
                -(∫ u : ℝ, KKernelDeriv A h (c - r) (x - u) i j * q r u j) := by
              simp_rw [neg_mul]; exact integral_neg _
            rw [hneg]
            have hpt : ∀ u : ℝ, KKernelDeriv A h (c - r) (x - u) i j * q r u j =
                (∑ m : Fin n, KKernel A h (c - r) (x - u) i m * (A m j * q r u j)) +
                (∑ m : Fin n, (NormedSpace.exp ((c - r) • A)) i m * (h (x - u) m j * q r u j)) +
                (∑ m : Fin n, (∫ y : ℝ, KKernel A h (c - r) (x - y) i m * h (y - u) m j) * q r u j) := by
              intro u
              rw [kKernelDeriv_eq A h hh_cont hMh0 hh_bdd hh_int (c - r) (x - u)]
              simp only [Matrix.add_apply, Matrix.mul_apply, matConv, Matrix.of_apply, add_mul,
                Finset.sum_mul]
              congr 1
              · congr 1
                · refine Finset.sum_congr rfl fun m _ => by ring
                · refine Finset.sum_congr rfl fun m _ => by ring
              · refine Finset.sum_congr rfl fun m _ => ?_
                congr 1
                have hsub := integral_sub_right_eq_self (μ := volume)
                  (fun w => KKernel A h (c - r) ((x - u) - w) i m * h w m j) u
                have heq : (fun w => KKernel A h (c - r) (x - u - (w - u)) i m * h (w - u) m j) =
                    (fun w => KKernel A h (c - r) (x - w) i m * h (w - u) m j) := by
                  ext w; congr 2; ring
                exact (heq ▸ hsub).symm
            simp_rw [hpt]
            have ha1 : ∀ m : Fin n, Integrable (fun u => KKernel A h (c - r) (x - u) i m * (A m j * q r u j)) := fun m =>
              Integrable.mono' (((hqr_j j).norm.const_mul |A m j|).const_mul (Real.exp (|c - r| * geomConst A h Mh)))
                ((((hkr.1 i m).comp (continuous_const.sub continuous_id)).aestronglyMeasurable).mul
                  ((hqr_j j).aestronglyMeasurable.const_mul _))
                (ae_of_all _ fun u => by
                  rw [Real.norm_eq_abs, abs_mul, abs_mul]
                  exact mul_le_mul_of_nonneg_right (hkr.2.1 (x - u) i m) (mul_nonneg (abs_nonneg _) (abs_nonneg _)))
            have ha2 : ∀ m : Fin n, Integrable (fun u => (NormedSpace.exp ((c - r) • A)) i m * (h (x - u) m j * q r u j)) := fun m =>
              (Integrable.mono' ((hqr_j j).norm.const_mul Mh)
                (((hh_entry_cont m j).comp (continuous_const.sub continuous_id)).aestronglyMeasurable.mul
                  (hqr_j j).aestronglyMeasurable)
                (ae_of_all _ fun u => by
                  simp only [Pi.mul_apply, Function.comp_apply, Pi.sub_apply, id_eq]
                  rw [Real.norm_eq_abs, abs_mul]
                  exact mul_le_mul_of_nonneg_right (hh_bdd (x - u) m j) (abs_nonneg _))).const_mul _
            have ha3 : ∀ m : Fin n, Integrable (fun u => (∫ y : ℝ, KKernel A h (c - r) (x - y) i m * h (y - u) m j) * q r u j) := by
              intro m
              have hcc := continuous_real_conv (hkr.1 i m) (fun y => hkr.2.1 y i m) (hh_int m j)
              have hconv_cont : Continuous (fun u : ℝ => ∫ y : ℝ, KKernel A h (c - r) (x - y) i m * h (y - u) m j) := by
                have heq_f : (fun u : ℝ => ∫ y : ℝ, KKernel A h (c - r) (x - y) i m * h (y - u) m j) =
                    fun u => (fun z => ∫ w, KKernel A h (c - r) (z - w) i m * h w m j) (x - u) := by
                  ext u
                  have hsub := integral_sub_right_eq_self (μ := volume)
                    (fun w => KKernel A h (c - r) ((x - u) - w) i m * h w m j) u
                  have heq : (fun w => KKernel A h (c - r) (x - u - (w - u)) i m * h (w - u) m j) =
                      (fun w => KKernel A h (c - r) (x - w) i m * h (w - u) m j) := by
                    ext w; congr 2; ring
                  exact heq ▸ hsub
                rw [heq_f]; exact hcc.comp (continuous_const.sub continuous_id)
              have hconv_bdd : ∀ u : ℝ, |∫ y : ℝ, KKernel A h (c - r) (x - y) i m * h (y - u) m j| ≤
                  Real.exp (|c - r| * geomConst A h Mh) * ∫ w : ℝ, |h w m j| := by
                intro u
                calc |∫ y : ℝ, KKernel A h (c - r) (x - y) i m * h (y - u) m j|
                    ≤ ∫ y : ℝ, |KKernel A h (c - r) (x - y) i m * h (y - u) m j| := by
                      simpa [Real.norm_eq_abs] using norm_integral_le_integral_norm
                        (fun y : ℝ => KKernel A h (c - r) (x - y) i m * h (y - u) m j)
                  _ ≤ ∫ y : ℝ, Real.exp (|c - r| * geomConst A h Mh) * |h (y - u) m j| := by
                      refine integral_mono ?_ (((hh_int m j).comp_sub_right u).norm.const_mul _) fun y => by
                        rw [abs_mul]; exact mul_le_mul_of_nonneg_right (hkr.2.1 (x - y) i m) (abs_nonneg _)
                      exact Integrable.mono' (((hh_int m j).comp_sub_right u).norm.const_mul (Real.exp (|c - r| * geomConst A h Mh)))
                        ((((hkr.1 i m).comp (continuous_const.sub continuous_id)).aestronglyMeasurable.mul
                          ((hh_int m j).comp_sub_right u).aestronglyMeasurable)).norm
                        (ae_of_all _ fun y => by
                          rw [Real.norm_eq_abs, abs_of_nonneg (abs_nonneg _), abs_mul]
                          exact mul_le_mul_of_nonneg_right (hkr.2.1 (x - y) i m) (abs_nonneg _))
                  _ = Real.exp (|c - r| * geomConst A h Mh) * ∫ y : ℝ, |h (y - u) m j| := integral_const_mul _ _
                  _ = Real.exp (|c - r| * geomConst A h Mh) * ∫ w : ℝ, |h w m j| := by
                      congr 1; exact integral_sub_right_eq_self (μ := volume) (fun w => |h w m j|) u
              exact Integrable.mono' ((hqr_j j).norm.const_mul (Real.exp (|c - r| * geomConst A h Mh) * ∫ w : ℝ, |h w m j|))
                (hconv_cont.aestronglyMeasurable.mul (hqr_j j).aestronglyMeasurable)
                (ae_of_all _ fun u => by
                  rw [Real.norm_eq_abs, abs_mul]
                  exact mul_le_mul_of_nonneg_right (hconv_bdd u) (abs_nonneg _))
            have hA1 : Integrable (fun u : ℝ => ∑ m : Fin n, KKernel A h (c - r) (x - u) i m * (A m j * q r u j)) :=
              integrable_finsetSum _ fun m _ => ha1 m
            have hA2 : Integrable (fun u : ℝ => ∑ m : Fin n, (NormedSpace.exp ((c - r) • A)) i m * (h (x - u) m j * q r u j)) :=
              integrable_finsetSum _ fun m _ => ha2 m
            have hA3 : Integrable (fun u : ℝ => ∑ m : Fin n, (∫ y : ℝ, KKernel A h (c - r) (x - y) i m * h (y - u) m j) * q r u j) :=
              integrable_finsetSum _ fun m _ => ha3 m
            have hA12 : Integrable (fun u : ℝ =>
                (∑ m : Fin n, KKernel A h (c - r) (x - u) i m * (A m j * q r u j)) +
                (∑ m : Fin n, (NormedSpace.exp ((c - r) • A)) i m * (h (x - u) m j * q r u j))) := hA1.add hA2
            rw [integral_add hA12 hA3, integral_add hA1 hA2,
              integral_finsetSum _ fun m _ => ha1 m, integral_finsetSum _ fun m _ => ha2 m,
              integral_finsetSum _ fun m _ => ha3 m]
            simp_rw [integral_const_mul]
            ring
          have hI2a : (∫ u : ℝ, KKernel A h (c - r) (x - u) i j * (A.mulVec (q r u)) j) =
              ∑ m : Fin n, ∫ u : ℝ, KKernel A h (c - r) (x - u) i j * (A j m * q r u m) := by
            simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
            refine integral_finsetSum _ fun m _ =>
              Integrable.mono' (((hqr_j m).norm.const_mul |A j m|).const_mul (Real.exp (|c - r| * geomConst A h Mh)))
                ((((hkr.1 i j).comp (continuous_const.sub continuous_id)).aestronglyMeasurable).mul
                  ((hqr_j m).aestronglyMeasurable.const_mul _))
                (ae_of_all _ fun u => by
                  rw [Real.norm_eq_abs, abs_mul, abs_mul]
                  exact mul_le_mul_of_nonneg_right (hkr.2.1 (x - u) i j) (mul_nonneg (abs_nonneg _) (abs_nonneg _)))
          have hI2b : (∫ u : ℝ, KKernel A h (c - r) (x - u) i j * OMA.S_mo_101969.convolution h (q r) u j) =
              ∑ m : Fin n, ∫ u : ℝ, (∫ y : ℝ, KKernel A h (c - r) (x - y) i j * h (y - u) j m) * q r u m := by
            have heq_c : (fun u => KKernel A h (c - r) (x - u) i j * OMA.S_mo_101969.convolution h (q r) u j) =
                fun u => ∑ m : Fin n, KKernel A h (c - r) (x - u) i j * ∫ v : ℝ, h (u - v) j m * q r v m := by
              ext u
              rw [convolution_apply h (q r) hh_entry_cont hh_bdd hqr u j, Finset.mul_sum]
            rw [heq_c]
            rw [integral_finsetSum _ fun m _ => by
              have hc := (integrable_real_conv (hh_int j m) (hqr_j m)).1
              exact Integrable.mono' (hc.norm.const_mul (Real.exp (|c - r| * geomConst A h Mh)))
                ((((hkr.1 i j).comp (continuous_const.sub continuous_id)).aestronglyMeasurable).mul hc.aestronglyMeasurable)
                (ae_of_all _ fun u => by
                  rw [Real.norm_eq_abs, abs_mul]
                  exact mul_le_mul_of_nonneg_right (hkr.2.1 (x - u) i j) (abs_nonneg _))]
            refine Finset.sum_congr rfl fun m _ => ?_
            have hfub : Integrable (fun p : ℝ × ℝ => KKernel A h (c - r) (x - p.1) i j * h (p.1 - p.2) j m * q r p.2 m)
                (volume.prod volume) := by
              have hmeas : AEStronglyMeasurable
                  (fun p : ℝ × ℝ => KKernel A h (c - r) (x - p.1) i j * h (p.1 - p.2) j m * q r p.2 m)
                  (volume.prod volume) :=
                ((((hkr.1 i j).comp (continuous_const.sub continuous_fst)).aestronglyMeasurable).mul
                  (((hh_entry_cont j m).comp (continuous_fst.sub continuous_snd)).aestronglyMeasurable)).mul
                  ((hqr_j m).aestronglyMeasurable.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd)
              have hdom : Integrable (fun p : ℝ × ℝ => Real.exp (|c - r| * geomConst A h Mh) * |h (p.1 - p.2) j m| * |q r p.2 m|)
                  (volume.prod volume) := by
                have hci := (hqr_j m).norm.convolution_integrand (ContinuousLinearMap.mul ℝ ℝ) (hh_int j m).norm
                exact (hci.const_mul (Real.exp (|c - r| * geomConst A h Mh))).congr (ae_of_all _ fun p => by
                  simp [ContinuousLinearMap.mul_apply', Real.norm_eq_abs]; ring)
              exact hdom.mono' hmeas (ae_of_all _ fun p => by
                rw [Real.norm_eq_abs, abs_mul, abs_mul]
                exact mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_right (hkr.2.1 (x - p.1) i j) (abs_nonneg _)) (abs_nonneg _))
            calc ∫ u : ℝ, KKernel A h (c - r) (x - u) i j * ∫ v : ℝ, h (u - v) j m * q r v m
                = ∫ u : ℝ, ∫ v : ℝ, KKernel A h (c - r) (x - u) i j * h (u - v) j m * q r v m := by
                    congr 1; ext u; rw [← integral_const_mul]; congr 1; ext v; ring
              _ = ∫ v : ℝ, ∫ u : ℝ, KKernel A h (c - r) (x - u) i j * h (u - v) j m * q r v m :=
                    integral_integral_swap hfub
              _ = ∫ v : ℝ, (∫ u : ℝ, KKernel A h (c - r) (x - u) i j * h (u - v) j m) * q r v m := by
                    congr 1; ext v; exact integral_mul_const _ _
          rw [hI1, hI2a, hI2b]
          ring
        simp_rw [htermA]
        -- Expand first term ((exp((c-r)A)) (h * q r) x) i
        have hlead : ((NormedSpace.exp ((c - r) • A)).mulVec (OMA.S_mo_101969.convolution h (q r) x)) i =
            ∑ m : Fin n, ∑ j : Fin n, (NormedSpace.exp ((c - r) • A)) i m * ∫ u : ℝ, h (x - u) m j * q r u j := by
          simp only [Matrix.mulVec, dotProduct]
          refine Finset.sum_congr rfl fun m _ => ?_
          rw [convolution_apply h (q r) hh_entry_cont hh_bdd hqr x m, Finset.mul_sum]
        rw [hlead]
        simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_neg_distrib]
        rw [Finset.sum_comm (f := fun j m => ∫ u, KKernel A h (c - r) (x - u) i m * (A m j * q r u j)),
            Finset.sum_comm (f := fun j m => (NormedSpace.exp ((c - r) • A)) i m * ∫ u, h (x - u) m j * q r u j),
            Finset.sum_comm (f := fun j m => ∫ u, (∫ y, KKernel A h (c - r) (x - y) i m * h (y - u) m j) * q r u j)]
        ring
      rw [hzero] at hd_tot
      exact hd_tot.congr_of_eventuallyEq heq_loc
    -- 3. By MVT on [c, s], w s = w c = q c x i
    have hws : w s = w c := by
      by_contra hne
      obtain ⟨r, hr, hslope⟩ := exists_hasDerivAt_eq_slope w (fun _ => 0) hcs hw_cont (fun r hr => hw_deriv r hr)
      have hne0 : (w s - w c) / (s - c) ≠ 0 := div_ne_zero (sub_ne_zero.mpr hne) (sub_ne_zero.mpr hcs.ne')
      exact hne0 hslope.symm
    simpa [w, Eop_zero] using hws
  -- Apply Eop A h (s - c) to both sides of Eop A h (c - s) (q s) = q c
  intro s hs x
  have h1 : Eop A h (s - c) (Eop A h (c - s) (q s)) x = Eop A h (s - c) (q c) x := by
    have hfun : Eop A h (c - s) (q s) = q c := funext fun y => hw_const s hs y
    rw [hfun]
  rw [Eop_add A h hh_cont hMh0 hh_bdd hh_int (s - c) (c - s) (hq_int s (le_trans hc0 hs.1)) x] at h1
  have h0 : (s - c) + (c - s) = 0 := by ring
  rwa [h0, Eop_zero] at h1

/-- Lower semicontinuity of `g(s) = ∫ ‖q s x‖` on `Ici 0` via Fatou's lemma. -/
lemma isClosed_L1_sublevel {n : ℕ}
    (q : ℝ → ℝ → Fin n → ℝ)
    (hq_cont : ∀ x : ℝ, ContinuousOn (fun s => q s x) (Ici 0))
    (hq_int : ∀ τ ∈ Ici (0 : ℝ), Integrable (q τ))
    (N : ℝ) :
    IsClosed {s : Ici (0 : ℝ) | (∫ x : ℝ, ‖q s.1 x‖) ≤ N} := by
  rw [← isSeqClosed_iff_isClosed]
  intro u a hu htend
  have hu_le : ∀ k : ℕ, (∫ x : ℝ, ‖q (u k).1 x‖) ≤ N := hu
  have htend_val : Tendsto (fun k => (u k).1) atTop (𝓝 a.1) :=
    continuous_subtype_val.continuousAt.tendsto.comp htend
  have hpt : ∀ x : ℝ, Tendsto (fun k => ‖q (u k).1 x‖ₑ) atTop (𝓝 ‖q a.1 x‖ₑ) := by
    intro x
    have hqx : Tendsto (fun k => q (u k).1 x) atTop (𝓝 (q a.1 x)) :=
      (hq_cont x a.1 a.2).tendsto.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ htend_val
          (Eventually.of_forall fun k => (u k).2))
    exact (continuous_enorm.continuousAt.tendsto).comp hqx
  have hfatou : (∫⁻ x : ℝ, ‖q a.1 x‖ₑ) ≤ liminf (fun k => ∫⁻ x : ℝ, ‖q (u k).1 x‖ₑ) atTop := by
    calc ∫⁻ x : ℝ, ‖q a.1 x‖ₑ
        = ∫⁻ x : ℝ, liminf (fun k => ‖q (u k).1 x‖ₑ) atTop := by
          congr 1; ext x; exact (hpt x).liminf_eq.symm
      _ ≤ liminf (fun k => ∫⁻ x : ℝ, ‖q (u k).1 x‖ₑ) atTop :=
          lintegral_liminf_le' fun k => (hq_int (u k).1 (u k).2).aestronglyMeasurable.enorm
  have hliminf_le : liminf (fun k => ∫⁻ x : ℝ, ‖q (u k).1 x‖ₑ) atTop ≤ ENNReal.ofReal N := by
    refine liminf_le_of_frequently_le' (Frequently.of_forall fun k => ?_)
    rw [← ofReal_integral_norm_eq_lintegral_enorm (hq_int (u k).1 (u k).2)]
    exact ENNReal.ofReal_le_ofReal (hu_le k)
  have hle_enn : ENNReal.ofReal (∫ x : ℝ, ‖q a.1 x‖) ≤ ENNReal.ofReal N := by
    rw [ofReal_integral_norm_eq_lintegral_enorm (hq_int a.1 a.2)]
    exact le_trans hfatou hliminf_le
  have hN0 : 0 ≤ N := le_trans (integral_nonneg fun _ => norm_nonneg _) (hu_le 0)
  exact (ENNReal.ofReal_le_ofReal_iff hN0).mp hle_enn

/-- Global ODE uniqueness via Baire category: `q τ x = Eop A h τ (q 0) x` for ALL `τ ≥ 0, x : ℝ`. -/
lemma eq_Eop_all {n : ℕ}
    (q : ℝ → ℝ → Fin n → ℝ) (A : Matrix (Fin n) (Fin n) ℝ)
    (h : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (hq_ode : ∀ τ ∈ Set.Ici (0 : ℝ), ∀ x : ℝ,
      HasDerivWithinAt (fun s => q s x) (A.mulVec (q τ x) + OMA.S_mo_101969.convolution h (q τ) x)
        (Set.Ici 0) τ)
    (hq_int : ∀ τ ∈ Set.Ici (0 : ℝ), Integrable (q τ))
    (hh_cont : Continuous h) {Mh : ℝ} (hMh0 : 0 ≤ Mh) (hh_bdd : ∀ x i j, |h x i j| ≤ Mh)
    (hh_int : ∀ i j, Integrable (fun x => h x i j)) :
    ∀ τ ∈ Set.Ici (0 : ℝ), ∀ x : ℝ, q τ x = Eop A h τ (q 0) x := by
  have hq_cont : ∀ x : ℝ, ContinuousOn (fun s => q s x) (Ici 0) := fun x τ hτ =>
    (hq_ode τ hτ x).continuousWithinAt
  -- Open set U ⊆ Ici 0 of points with a neighborhood on which ∫ ‖q s x‖ is bounded
  let U : Set (Ici (0 : ℝ)) :=
    {t | ∃ V ∈ 𝓝 t, ∃ M : ℝ, ∀ s ∈ V, (∫ x : ℝ, ‖q s.1 x‖) ≤ M}
  have hU_open : IsOpen U := by
    rw [isOpen_iff_mem_nhds]
    intro t ⟨V, hV, M, hM⟩
    obtain ⟨W, hWV, hWopen, htW⟩ := mem_nhds_iff.mp hV
    exact Filter.mem_of_superset (hWopen.mem_nhds htW) fun s hs => ⟨W, hWopen.mem_nhds hs, M, fun r hr => hM r (hWV hr)⟩
  -- Helper: on any compact [c, d] contained in U, q s = Eop (s - c) (q c)
  have hU_Icc : ∀ {c d : ℝ} (hc0 : 0 ≤ c) (hcd : c ≤ d),
      (∀ s (hs : s ∈ Icc c d), (⟨s, le_trans hc0 hs.1⟩ : Ici (0 : ℝ)) ∈ U) →
      ∀ s ∈ Icc c d, ∀ x : ℝ, q s x = Eop A h (s - c) (q c) x := by
    intro c d hc0 hcd hsub
    have hcomp : IsCompact (Subtype.val ⁻¹' Icc c d : Set (Ici (0 : ℝ))) :=
      (IsClosed.isClosedEmbedding_subtypeVal isClosed_Ici).isCompact_preimage isCompact_Icc
    have hcov : ∀ t : Ici (0 : ℝ), ∃ W : Set (Ici (0 : ℝ)), ∃ M : ℝ, IsOpen W ∧
        (t ∈ (Subtype.val ⁻¹' Icc c d : Set (Ici (0 : ℝ))) → t ∈ W) ∧
        ∀ s ∈ W, (∫ x : ℝ, ‖q s.1 x‖) ≤ M := by
      intro t
      by_cases ht : t ∈ (Subtype.val ⁻¹' Icc c d : Set (Ici (0 : ℝ)))
      · obtain ⟨V, hV, M, hM⟩ := hsub t.1 ht
        obtain ⟨W, hWV, hWopen, htW⟩ := mem_nhds_iff.mp hV
        exact ⟨W, M, hWopen, fun _ => htW, fun s hs => hM s (hWV hs)⟩
      · exact ⟨∅, 0, isOpen_empty, fun h => absurd h ht, fun _ hs => False.elim hs⟩
    choose W Mfun hWopen hWt hWM using hcov
    obtain ⟨F, hF⟩ := hcomp.elim_finite_subcover W hWopen
      (fun t ht => Set.mem_iUnion.mpr ⟨t, hWt t ht⟩)
    have hM_all : ∃ M : ℝ, ∀ s ∈ Icc c d, (∫ x : ℝ, ‖q s x‖) ≤ M := by
      classical
      have hFne : F.Nonempty := by
        by_contra hempty
        have hFe : F = ∅ := Finset.not_nonempty_iff_eq_empty.mp hempty
        have hmem : (⟨c, hc0⟩ : Ici (0 : ℝ)) ∈ (Subtype.val ⁻¹' Icc c d : Set (Ici (0 : ℝ))) := ⟨le_rfl, hcd⟩
        have := hF hmem
        simp [hFe] at this
      refine ⟨F.sup' hFne Mfun, fun s hs => ?_⟩
      have hmem : (⟨s, le_trans hc0 hs.1⟩ : Ici (0 : ℝ)) ∈ (Subtype.val ⁻¹' Icc c d : Set (Ici (0 : ℝ))) := hs
      obtain ⟨t, htF, hst⟩ := Set.mem_iUnion₂.mp (hF hmem)
      exact le_trans (hWM t ⟨s, le_trans hc0 hs.1⟩ hst) (Finset.le_sup' Mfun htF)
    obtain ⟨M, hM⟩ := hM_all
    exact eq_Eop_on_Icc q A h hq_ode hq_int hh_cont hMh0 hh_bdd hh_int hc0 hcd hM
  -- Continuity of t ↦ Eop A h t f x for any Integrable f and fixed x
  have hEop_cont : ∀ {f : ℝ → Fin n → ℝ}, Integrable f → ∀ x : ℝ, Continuous (fun t => Eop A h t f x) := by
    intro f hf x
    rw [continuous_iff_continuousAt]
    intro t₀
    have hexp_c : Continuous (fun t : ℝ => (NormedSpace.exp (t • A)).mulVec (f x)) := by
      refine continuous_pi fun i => ?_
      simp only [Matrix.mulVec, dotProduct]
      exact continuous_finsetSum _ fun j _ =>
        (continuous_iff_continuousAt.mpr fun t => (hasDerivAt_exp_smul_entry A t i j).continuousAt).mul continuous_const
    have hconv_c : ContinuousAt (fun t => OMA.S_mo_101969.convolution (KKernel A h t) f x) t₀ := by
      rw [continuousAt_pi]
      intro i
      have heq_t : (fun t => OMA.S_mo_101969.convolution (KKernel A h t) f x i) =
          fun t => ∑ j : Fin n, ∫ u : ℝ, KKernel A h t (x - u) i j * f u j := by
        ext t
        have hkt := kKernel_props A h hh_cont hMh0 hh_bdd hh_int t
        exact convolution_apply _ _ hkt.1 hkt.2.1 hf x i
      rw [heq_t]
      refine tendsto_finset_sum Finset.univ fun j _ => ?_
      set T := |t₀| + 1
      have hT0 : 0 ≤ T := by positivity
      have hgmT := gMaj_props A h hh_cont hMh0 hh_bdd hh_int hT0
      have hfj : Integrable (fun u => f u j) := (integrable_pi_iff.mp hf) j
      refine continuousAt_of_dominated (bound := fun u => ((n : ℝ) ^ 2 * Real.exp (T * geomConst A h Mh)) * |f u j|)
        ?_ ?_ (hfj.norm.const_mul _) ?_
      · filter_upwards [Metric.ball_mem_nhds t₀ one_pos] with t _
        have hkt := kKernel_props A h hh_cont hMh0 hh_bdd hh_int t
        exact (((hkt.1 i j).comp (continuous_const.sub continuous_id)).aestronglyMeasurable).mul
          hfj.aestronglyMeasurable
      · filter_upwards [Metric.ball_mem_nhds t₀ one_pos] with t ht
        have htT : |t| ≤ T := by
          rw [Metric.mem_ball, Real.dist_eq] at ht
          linarith [abs_sub_abs_le_abs_sub t t₀]
        exact ae_of_all _ fun u => by
          rw [Real.norm_eq_abs, abs_mul]
          exact mul_le_mul_of_nonneg_right
            (le_trans (hgmT.2.2.1 t htT (x - u) i j) (hgmT.1 (x - u)).2) (abs_nonneg _)
      · exact ae_of_all _ fun u =>
          ((hasDerivAt_kKernel A h hh_cont hMh0 hh_bdd hh_int t₀ (x - u) i j).continuousAt).mul continuousAt_const
    exact hexp_c.continuousAt.add hconv_c
  -- Prove F := Uᶜ is empty by Baire category!
  let F : Set (Ici (0 : ℝ)) := Uᶜ
  have hF_closed : IsClosed F := hU_open.isClosed_compl
  have hF_empty : F = ∅ := by
    by_contra hne
    have hF_nonempty : Nonempty F := Set.nonempty_iff_ne_empty.mpr hne |>.to_subtype
    -- F is a closed subset of the complete metric space Ici 0, hence a BaireSpace
    have : CompleteSpace (Ici (0 : ℝ)) := isClosed_Ici.completeSpace_coe
    have : CompleteSpace F := hF_closed.completeSpace_coe
    let Fn : ℕ → Set F := fun N => {t : F | (∫ x : ℝ, ‖q t.1.1 x‖) ≤ (N : ℝ)}
    have hFn_closed : ∀ N : ℕ, IsClosed (Fn N) := fun N =>
      (isClosed_L1_sublevel q hq_cont hq_int (N : ℝ)).preimage continuous_subtype_val
    have hFn_cov : (⋃ N : ℕ, Fn N) = Set.univ := by
      ext t
      simp only [Set.mem_iUnion, Set.mem_univ, iff_true, Fn, Set.mem_ofPred_eq]
      exact exists_nat_ge (∫ x : ℝ, ‖q t.1.1 x‖)
    obtain ⟨N₀, hN₀_int⟩ := nonempty_interior_of_iUnion_of_closed hFn_closed hFn_cov
    obtain ⟨tstar, htstar_int⟩ := hN₀_int
    -- Open neighborhood of tstar in F where ∫ ‖q s x‖ ≤ N₀
    rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff] at htstar_int
    obtain ⟨δ, hδpos, hδsub⟩ := htstar_int
    set a₀ := max 0 (tstar.1.1 - δ / 2)
    set b₀ := tstar.1.1 + δ / 2
    -- Every point s in W := {s : Ici 0 | |s.1 - tstar.1.1| < δ / 2} has ∫ ‖q s.1 x‖ uniformly bounded!
    have hW_mem : {s : Ici (0 : ℝ) | |s.1 - tstar.1.1| < δ / 2} ∈ 𝓝 tstar.1 := by
      rw [Metric.mem_nhds_iff]
      exact ⟨δ / 2, half_pos hδpos, fun s hs => by simpa [Subtype.dist_eq, Real.dist_eq] using hs⟩
    have hF_bnd_in_W : ∀ s : Ici (0 : ℝ), |s.1 - tstar.1.1| < δ → s ∈ F → (∫ x : ℝ, ‖q s.1 x‖) ≤ (N₀ : ℝ) := by
      intro s hs hsF
      have hmem : (⟨s, hsF⟩ : F) ∈ Metric.ball tstar δ := by
        simpa [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq] using hs
      exact hδsub hmem
    -- Bound on ‖exp((τ : ℂ) • LMat)‖ for |τ| ≤ δ
    set Mexp := (n : ℝ) ^ 2 * Real.exp (δ * ‖LMat A h hh_int‖)
    have hMexp0 : 0 ≤ Mexp := by positivity
    have hEop_bnd_small : ∀ {r : ℝ} (hr : |r| ≤ δ) {f : ℝ → Fin n → ℝ}, Integrable f →
        (∫ x : ℝ, ‖Eop A h r f x‖) ≤ Mexp * ∫ x : ℝ, ‖f x‖ := by
      intro r hr f hf
      have h1 := (integrable_Eop_and_bound A h hh_cont hMh0 hh_bdd hh_int r hf).2
      have h2 : ‖NormedSpace.exp ((r : ℂ) • LMat A h hh_int)‖ ≤ Real.exp (δ * ‖LMat A h hh_int‖) := by
        have h1B : ‖(1 : BAlg)‖ ≤ 1 := by
          rw [← mkBAlg_one, mkBAlg, WithLp.unitization_norm_def]; simp
        calc ‖NormedSpace.exp ((r : ℂ) • LMat A h hh_int)‖
            ≤ Real.exp ‖(r : ℂ) • LMat A h hh_int‖ := norm_exp_matrix_le h1B _
          _ = Real.exp (|r| * ‖LMat A h hh_int‖) := by rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
          _ ≤ Real.exp (δ * ‖LMat A h hh_int‖) :=
              Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hr (norm_nonneg _))
      exact le_trans h1 (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left h2 (by positivity)) (integral_nonneg fun _ => norm_nonneg _))
    have hW_bnd : ∀ s : Ici (0 : ℝ), |s.1 - tstar.1.1| < δ / 2 →
        (∫ x : ℝ, ‖q s.1 x‖) ≤ max (N₀ : ℝ) (Mexp * (N₀ : ℝ)) := by
      intro s hs
      by_cases hsF : s ∈ F
      · exact le_trans (hF_bnd_in_W s (by linarith) hsF) (le_max_left _ _)
      · have hsU : s ∈ U := not_not.mp hsF
        rcases lt_trichotomy s.1 tstar.1.1 with hlt | heq | hgt
        · -- s.1 < tstar.1.1: let v = sInf {y ∈ Icc s.1 tstar.1.1 | ⟨y, _⟩ ∈ F}
          let S_F : Set ℝ := {y : ℝ | y ∈ Icc s.1 tstar.1.1 ∧ ∃ hy : 0 ≤ y, (⟨y, hy⟩ : Ici (0 : ℝ)) ∈ F}
          have hS_ne : S_F.Nonempty := ⟨tstar.1.1, ⟨hlt.le, le_rfl⟩, tstar.1.2, tstar.2⟩
          have hS_bdd : BddBelow S_F := ⟨s.1, fun y hy => hy.1.1⟩
          set v := sInf S_F
          have hv_in_Icc : v ∈ Icc s.1 tstar.1.1 :=
            ⟨le_csInf hS_ne (fun y hy => hy.1.1), csInf_le hS_bdd ⟨⟨hlt.le, le_rfl⟩, tstar.1.2, tstar.2⟩⟩
          have hv0 : 0 ≤ v := le_trans s.2 hv_in_Icc.1
          have hv_F : (⟨v, hv0⟩ : Ici (0 : ℝ)) ∈ F := by
            have hS_closed : IsClosed S_F := by
              have hF_real : IsClosed (Subtype.val '' F : Set ℝ) :=
                (IsClosed.isClosedEmbedding_subtypeVal isClosed_Ici).isClosedMap F hF_closed
              have heq_SF : S_F = Icc s.1 tstar.1.1 ∩ (Subtype.val '' F) := by
                ext y; simp only [S_F, Set.mem_setOf_eq, Set.mem_inter_iff, Set.mem_image]
                constructor
                · rintro ⟨hyI, hy0, hyF⟩; exact ⟨hyI, ⟨y, hy0⟩, hyF, rfl⟩
                · rintro ⟨hyI, ⟨z, hzF, rfl⟩⟩; exact ⟨hyI, z.2, hzF⟩
              rw [heq_SF]
              exact isClosed_Icc.inter hF_real
            have hv_mem := hS_closed.csInf_mem hS_ne hS_bdd
            exact hv_mem.2.choose_spec
          have hsv : s.1 < v := by
            rcases eq_or_lt_of_le hv_in_Icc.1 with hveq | hlt'
            · exfalso; apply hsF
              have : s = ⟨v, hv0⟩ := Subtype.ext hveq
              rwa [this]
            · exact hlt'
          -- Every d ∈ [s.1, v) lies in U, so q d = Eop (d - s.1) (q s.1)
          have hq_d : ∀ d ∈ Ico s.1 v, ∀ x : ℝ, q d x = Eop A h (d - s.1) (q s.1) x := by
            intro d hd
            refine hU_Icc s.2 hd.1 (fun r hr => ?_) d ⟨hd.1, le_rfl⟩
            by_contra hrF
            have hmem : r ∈ S_F := ⟨⟨hr.1, le_trans hr.2 (le_trans hd.2.le hv_in_Icc.2)⟩, le_trans s.2 hr.1, hrF⟩
            have hle := csInf_le hS_bdd hmem
            linarith [hr.2, hd.2]
          -- Let d ↑ v to get q v x = Eop (v - s.1) (q s.1) x pointwise
          have hq_v : ∀ x : ℝ, q v x = Eop A h (v - s.1) (q s.1) x := by
            intro x
            -- Use sequence d_k = v - (v - s.1) / (k + 2) ∈ [s.1, v)
            let seq : ℕ → ℝ := fun k => v - (v - s.1) / ((k : ℝ) + 2)
            have hseq_in : ∀ k : ℕ, seq k ∈ Ico s.1 v := by
              intro k
              have hpos : 0 < v - s.1 := sub_pos.mpr hsv
              have hdiv_pos : 0 < (v - s.1) / ((k : ℝ) + 2) := div_pos hpos (by positivity)
              have hdiv_le : (v - s.1) / ((k : ℝ) + 2) ≤ v - s.1 :=
                div_le_self hpos.le (by linarith [Nat.cast_nonneg (α := ℝ) k])
              exact ⟨by simp only [seq]; linarith, by simp only [seq]; linarith⟩
            have hseq_tend : Tendsto seq atTop (𝓝 v) := by
              have h0 : Tendsto (fun k : ℕ => (v - s.1) / ((k : ℝ) + 2)) atTop (𝓝 0) :=
                tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
              simpa [seq] using tendsto_const_nhds.sub h0
            have hL : Tendsto (fun k => q (seq k) x) atTop (𝓝 (q v x)) :=
              (hq_cont x v hv0).tendsto.comp
                (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hseq_tend
                  (Eventually.of_forall fun k => le_trans s.2 (hseq_in k).1))
            have hR : Tendsto (fun k => Eop A h (seq k - s.1) (q s.1) x) atTop
                (𝓝 (Eop A h (v - s.1) (q s.1) x)) :=
              ((hEop_cont (hq_int s.1 s.2) x).continuousAt.tendsto).comp (hseq_tend.sub tendsto_const_nhds)
            have heq_seq : (fun k => q (seq k) x) = fun k => Eop A h (seq k - s.1) (q s.1) x :=
              funext fun k => hq_d (seq k) (hseq_in k) x
            rw [heq_seq] at hL
            exact tendsto_nhds_unique hL hR
          -- Invert: q s.1 = Eop (s.1 - v) (q v)
          have hq_s_eq : q s.1 = Eop A h (s.1 - v) (q v) := by
            ext x
            have hfun : q v = Eop A h (v - s.1) (q s.1) := funext hq_v
            rw [hfun, Eop_add A h hh_cont hMh0 hh_bdd hh_int (s.1 - v) (v - s.1) (hq_int s.1 s.2) x]
            have h0 : (s.1 - v) + (v - s.1) = 0 := by ring
            rw [h0, Eop_zero]
          have hv_dist : |v - tstar.1.1| < δ := by
            rw [abs_of_nonpos (sub_nonpos.mpr hv_in_Icc.2)]
            have : -(s.1 - tstar.1.1) < δ / 2 := by
              rw [abs_of_neg (sub_neg.mpr hlt)] at hs; exact hs
            linarith [hv_in_Icc.1]
          have hsv_le : |s.1 - v| ≤ δ := by
            rw [abs_of_neg (sub_neg.mpr hsv)]
            have : -(s.1 - tstar.1.1) < δ / 2 := by
              rw [abs_of_neg (sub_neg.mpr hlt)] at hs; exact hs
            linarith [hv_in_Icc.2]
          rw [hq_s_eq]
          exact le_trans (hEop_bnd_small hsv_le (hq_int v hv0))
            (le_trans (mul_le_mul_of_nonneg_left (hF_bnd_in_W ⟨v, hv0⟩ hv_dist hv_F) hMexp0)
              (le_max_right _ _))
        · exfalso; exact hsF (Subtype.ext heq ▸ tstar.2)
        · -- tstar.1.1 < s.1: let u = sSup {y ∈ Icc tstar.1.1 s.1 | ⟨y, _⟩ ∈ F}
          let S_F : Set ℝ := {y : ℝ | y ∈ Icc tstar.1.1 s.1 ∧ ∃ hy : 0 ≤ y, (⟨y, hy⟩ : Ici (0 : ℝ)) ∈ F}
          have hS_ne : S_F.Nonempty := ⟨tstar.1.1, ⟨le_rfl, hgt.le⟩, tstar.1.2, tstar.2⟩
          have hS_bdd : BddAbove S_F := ⟨s.1, fun y hy => hy.1.2⟩
          set u := sSup S_F
          have hu_in_Icc : u ∈ Icc tstar.1.1 s.1 :=
            ⟨le_csSup hS_bdd ⟨⟨le_rfl, hgt.le⟩, tstar.1.2, tstar.2⟩, csSup_le hS_ne (fun y hy => hy.1.2)⟩
          have hu0 : 0 ≤ u := le_trans tstar.1.2 hu_in_Icc.1
          have hu_F : (⟨u, hu0⟩ : Ici (0 : ℝ)) ∈ F := by
            have hS_closed : IsClosed S_F := by
              have hF_real : IsClosed (Subtype.val '' F : Set ℝ) :=
                (IsClosed.isClosedEmbedding_subtypeVal isClosed_Ici).isClosedMap F hF_closed
              have heq_SF : S_F = Icc tstar.1.1 s.1 ∩ (Subtype.val '' F) := by
                ext y; simp only [S_F, Set.mem_setOf_eq, Set.mem_inter_iff, Set.mem_image]
                constructor
                · rintro ⟨hyI, hy0, hyF⟩; exact ⟨hyI, ⟨y, hy0⟩, hyF, rfl⟩
                · rintro ⟨hyI, ⟨z, hzF, rfl⟩⟩; exact ⟨hyI, z.2, hzF⟩
              rw [heq_SF]
              exact isClosed_Icc.inter hF_real
            have hu_mem := hS_closed.csSup_mem hS_ne hS_bdd
            exact hu_mem.2.choose_spec
          have hus : u < s.1 := by
            rcases eq_or_lt_of_le hu_in_Icc.2 with hueq | hlt'
            · exfalso; apply hsF
              have : s = ⟨u, hu0⟩ := Subtype.ext hueq.symm
              rwa [this]
            · exact hlt'
          -- Every c ∈ (u, s.1] lies in U, so q s.1 = Eop (s.1 - c) (q c), hence q c = Eop (c - s.1) (q s.1)
          have hq_c : ∀ c ∈ Ioc u s.1, ∀ x : ℝ, q c x = Eop A h (c - s.1) (q s.1) x := by
            intro c hc
            have hqs_eq : ∀ x, q s.1 x = Eop A h (s.1 - c) (q c) x :=
              hU_Icc (le_trans hu0 hc.1.le) hc.2 (fun r hr => by
                by_contra hrF
                have hmem : r ∈ S_F := ⟨⟨le_trans hu_in_Icc.1 (le_trans hc.1.le hr.1), hr.2⟩,
                  le_trans hu0 (le_trans hc.1.le hr.1), hrF⟩
                have hle := le_csSup hS_bdd hmem
                linarith [hr.1, hc.1]) s.1 ⟨hc.2, le_rfl⟩
            intro x
            have hfun : q s.1 = Eop A h (s.1 - c) (q c) := funext hqs_eq
            rw [hfun, Eop_add A h hh_cont hMh0 hh_bdd hh_int (c - s.1) (s.1 - c)
              (hq_int c (le_trans hu0 hc.1.le)) x]
            have h0 : (c - s.1) + (s.1 - c) = 0 := by ring
            rw [h0, Eop_zero]
          -- Let c ↓ u to get q u x = Eop (u - s.1) (q s.1) x pointwise
          have hq_u : ∀ x : ℝ, q u x = Eop A h (u - s.1) (q s.1) x := by
            intro x
            let seq : ℕ → ℝ := fun k => u + (s.1 - u) / ((k : ℝ) + 2)
            have hseq_in : ∀ k : ℕ, seq k ∈ Ioc u s.1 := by
              intro k
              have hpos : 0 < s.1 - u := sub_pos.mpr hus
              have hdiv_pos : 0 < (s.1 - u) / ((k : ℝ) + 2) := div_pos hpos (by positivity)
              have hdiv_le : (s.1 - u) / ((k : ℝ) + 2) ≤ s.1 - u :=
                div_le_self hpos.le (by linarith [Nat.cast_nonneg (α := ℝ) k])
              exact ⟨by simp only [seq]; linarith, by simp only [seq]; linarith⟩
            have hseq_tend : Tendsto seq atTop (𝓝 u) := by
              have h0 : Tendsto (fun k : ℕ => (s.1 - u) / ((k : ℝ) + 2)) atTop (𝓝 0) :=
                tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
              simpa [seq] using tendsto_const_nhds.add h0
            have hL : Tendsto (fun k => q (seq k) x) atTop (𝓝 (q u x)) :=
              (hq_cont x u hu0).tendsto.comp
                (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hseq_tend
                  (Eventually.of_forall fun k => le_trans hu0 (hseq_in k).1.le))
            have hR : Tendsto (fun k => Eop A h (seq k - s.1) (q s.1) x) atTop
                (𝓝 (Eop A h (u - s.1) (q s.1) x)) :=
              ((hEop_cont (hq_int s.1 s.2) x).continuousAt.tendsto).comp (hseq_tend.sub tendsto_const_nhds)
            have heq_seq : (fun k => q (seq k) x) = fun k => Eop A h (seq k - s.1) (q s.1) x :=
              funext fun k => hq_c (seq k) (hseq_in k) x
            rw [heq_seq] at hL
            exact tendsto_nhds_unique hL hR
          -- Invert: q s.1 = Eop (s.1 - u) (q u)
          have hq_s_eq : q s.1 = Eop A h (s.1 - u) (q u) := by
            ext x
            have hfun : q u = Eop A h (u - s.1) (q s.1) := funext hq_u
            rw [hfun, Eop_add A h hh_cont hMh0 hh_bdd hh_int (s.1 - u) (u - s.1) (hq_int s.1 s.2) x]
            have h0 : (s.1 - u) + (u - s.1) = 0 := by ring
            rw [h0, Eop_zero]
          have hu_dist : |u - tstar.1.1| < δ := by
            rw [abs_of_nonneg (sub_nonneg.mpr hu_in_Icc.1)]
            have : s.1 - tstar.1.1 < δ / 2 := by
              rw [abs_of_pos (sub_pos.mpr hgt)] at hs; exact hs
            linarith [hu_in_Icc.2]
          have hsu_le : |s.1 - u| ≤ δ := by
            rw [abs_of_pos (sub_pos.mpr hus)]
            have : s.1 - tstar.1.1 < δ / 2 := by
              rw [abs_of_pos (sub_pos.mpr hgt)] at hs; exact hs
            linarith [hu_in_Icc.1]
          rw [hq_s_eq]
          exact le_trans (hEop_bnd_small hsu_le (hq_int u hu0))
            (le_trans (mul_le_mul_of_nonneg_left (hF_bnd_in_W ⟨u, hu0⟩ hu_dist hu_F) hMexp0)
              (le_max_right _ _))
    -- Contradiction: tstar.1 ∈ U, contradicting tstar.2 : tstar.1 ∈ F = Uᶜ!
    have htstar_U : tstar.1 ∈ U :=
      ⟨{s : Ici (0 : ℝ) | |s.1 - tstar.1.1| < δ / 2}, hW_mem,
        max (N₀ : ℝ) (Mexp * (N₀ : ℝ)), hW_bnd⟩
    exact tstar.2 htstar_U
  -- Since F = ∅, every point of Ici 0 lies in U, so hU_Icc gives q τ = Eop τ (q 0)!
  intro τ hτ x
  have hU_all : ∀ s : Ici (0 : ℝ), s ∈ U := fun s => by
    by_contra hsF
    have : s ∈ F := hsF
    rw [hF_empty] at this
    exact this
  simpa using hU_Icc le_rfl hτ (fun s hs => hU_all ⟨s, hs.1⟩) τ ⟨hτ, le_rfl⟩ x

/-- Spectral hypothesis on `LMat` follows from the statement's hypotheses via `characterSpace_BAlg`. -/
lemma spectrum_LMat_character {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (h : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (hh_int : ∀ i j, Integrable (fun x => h x i j))
    {ε : ℝ}
    (hspecA : ∀ z ∈ spectrum ℂ (A.map (algebraMap ℝ ℂ)), z.re ≤ -ε)
    (hspecF : ∀ t : ℝ, ∀ z ∈ spectrum ℂ (A.map (algebraMap ℝ ℂ) + OMA.S_mo_101969.fourier h t), z.re ≤ -ε)
    (φ : WeakDual.characterSpace ℂ BAlg) :
    ∀ z ∈ spectrum ℂ ((LMat A h hh_int).map (φ : BAlg → ℂ)), z.re ≤ -ε := by
  rcases characterSpace_BAlg φ with hinf | ⟨t, ht⟩
  · have hmap : (LMat A h hh_int).map (φ : BAlg → ℂ) = A.map (algebraMap ℝ ℂ) := by
      ext i j; simp [LMat, hinf]
    rw [hmap]; exact hspecA
  · have hmap : (LMat A h hh_int).map (φ : BAlg → ℂ) =
        A.map (algebraMap ℝ ℂ) + OMA.S_mo_101969.fourier h t := by
      ext i j
      simp only [LMat, Matrix.map_apply, Matrix.of_apply, Matrix.add_apply,
        OMA.S_mo_101969.fourier, ht]
      congr 1
      refine integral_congr_ae ?_
      filter_upwards [L1Conv.coeFn_ofIntegrable (hh_int i j).ofReal] with x hx
      simp only [hx]
      rfl
    rw [hmap]; exact hspecF t

/-- Core refutation: no system satisfies all the hypotheses without an L^1 limit. -/
theorem no_counterexample (n : ℕ) (q : ℝ → ℝ → Fin n → ℝ) (A : Matrix (Fin n) (Fin n) ℝ)
    (h : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (hq_ode : ∀ τ ∈ Set.Ici (0 : ℝ), ∀ x : ℝ,
      HasDerivWithinAt (fun s => q s x) (A.mulVec (q τ x) + OMA.S_mo_101969.convolution h (q τ) x)
        (Set.Ici 0) τ)
    (hq_slice : ∀ τ ∈ Set.Ici (0 : ℝ), Bornology.IsBounded (Set.range (q τ)) ∧ Integrable (q τ))
    (hh_cont : Continuous h)
    (hh_bdd_range : @Bornology.IsBounded (Matrix (Fin n) (Fin n) ℝ)
      Matrix.seminormedAddCommGroup.toPseudoMetricSpace.toBornology (Set.range h))
    (hh_int : ∀ i j : Fin n, Integrable (fun x => h x i j))
    (ε : ℝ) (hε : 0 < ε)
    (hspecA : ∀ z ∈ spectrum ℂ (A.map (algebraMap ℝ ℂ)), z.re ≤ -ε)
    (hspecF : ∀ t : ℝ, ∀ z ∈ spectrum ℂ (A.map (algebraMap ℝ ℂ) + OMA.S_mo_101969.fourier h t), z.re ≤ -ε)
    (hno_lim : ¬ ∃ g : ℝ → Fin n → ℝ, Integrable g ∧
      Tendsto (fun τ => ∫ x, ‖q τ x - g x‖) atTop (𝓝 0)) : False := by
  -- Handle n = 0 trivially
  rcases Nat.eq_zero_or_pos n with rfl | hn_pos
  · apply hno_lim
    refine ⟨0, integrable_zero _ _ _, ?_⟩
    have h0 : (fun τ => ∫ x : ℝ, ‖q τ x - (0 : ℝ → Fin 0 → ℝ) x‖) = fun _ => 0 := by
      ext τ
      have hpt : ∀ x : ℝ, ‖q τ x - (0 : ℝ → Fin 0 → ℝ) x‖ = 0 := fun x => by
        have : q τ x - (0 : ℝ → Fin 0 → ℝ) x = 0 := Subsingleton.elim _ _
        rw [this, norm_zero]
      simp_rw [hpt, integral_zero]
    rw [h0]
    exact tendsto_const_nhds
  -- Now n > 0, so NeZero n
  have : NeZero n := ⟨hn_pos.ne'⟩
  have hq_int : ∀ τ ∈ Ici (0 : ℝ), Integrable (q τ) := fun τ hτ => (hq_slice τ hτ).2
  obtain ⟨Mh, hMh0, hh_bdd⟩ := exists_entry_bound_of_isBounded hh_bdd_range
  -- Global representation q τ = Eop A h τ (q 0) for all τ ≥ 0
  have hq_eq : ∀ τ ∈ Ici (0 : ℝ), ∀ x : ℝ, q τ x = Eop A h τ (q 0) x :=
    eq_Eop_all q A h hq_ode hq_int hh_cont hMh0 hh_bdd hh_int
  -- Spectral decay: ‖exp ((τ : ℂ) • LMat)‖ → 0 as τ → ∞
  have hdecay : Tendsto (fun τ : ℝ => ‖NormedSpace.exp ((τ : ℂ) • LMat A h hh_int)‖) atTop (𝓝 0) :=
    tendsto_norm_exp_matrix_BAlg (LMat A h hh_int) hε
      (spectrum_LMat_character A h hh_int hspecA hspecF)
  -- Conclude ∫ ‖q τ x - 0‖ → 0, contradicting hno_lim!
  apply hno_lim
  refine ⟨0, integrable_zero _ _ _, ?_⟩
  have hbound : ∀ᶠ τ : ℝ in atTop,
      (∫ x : ℝ, ‖q τ x - (0 : ℝ → Fin n → ℝ) x‖) ≤
        ((n : ℝ) ^ 2 * ‖NormedSpace.exp ((τ : ℂ) • LMat A h hh_int)‖) * ∫ x : ℝ, ‖q 0 x‖ := by
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with τ hτ
    have hfun : (fun x : ℝ => ‖q τ x - (0 : ℝ → Fin n → ℝ) x‖) = fun x => ‖Eop A h τ (q 0) x‖ := by
      ext x; simp [hq_eq τ hτ x]
    rw [hfun]
    exact (integrable_Eop_and_bound A h hh_cont hMh0 hh_bdd hh_int τ (hq_int 0 (Set.mem_Ici.mpr le_rfl))).2
  refine squeeze_zero' (Eventually.of_forall fun _ => integral_nonneg fun _ => norm_nonneg _) hbound ?_
  simpa using ((hdecay.const_mul ((n : ℝ) ^ 2)).mul_const (∫ x : ℝ, ‖q 0 x‖))

end RealKernel

end OMA.P_mo_101969

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_101969.main) := by
  rintro ⟨n, q, A, h, hq_ode, hq_slice, hh_cont, hh_bdd_range, hh_int, ⟨ε, hε, hspecA, hspecF⟩, hno_lim⟩
  exact OMA.P_mo_101969.no_counterexample n q A h hq_ode hq_slice hh_cont hh_bdd_range hh_int ε hε hspecA hspecF hno_lim


