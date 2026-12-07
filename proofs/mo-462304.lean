import OMAStatements.S_mo_462304

open scoped Manifold ContDiff Topology
open OMA.S_mo_462304

noncomputable section

namespace OMA.P_mo_462304

/-! ### Helper lemmas for open subsets of normed spaces -/

section OpensHelpers

variable {K : Type*} [NontriviallyNormedField K] {E : Type*} [NormedAddCommGroup E]
  [NormedSpace K E] {F : Type*} [NormedAddCommGroup F] [NormedSpace K F]

lemma opens_chartAt_eq (U : TopologicalSpace.Opens E) (x : U) :
    chartAt E x = (OpenPartialHomeomorph.refl E).subtypeRestr ⟨x⟩ := rfl

lemma opens_chartAt_symm_val (U : TopologicalSpace.Opens E) (x : U) {a : E}
    (ha : a ∈ (chartAt E x).target) : ((chartAt E x).symm a : E) = a := by
  have ha' : a ∈ ((OpenPartialHomeomorph.refl E).subtypeRestr ⟨x⟩).target := ha
  exact ((OpenPartialHomeomorph.refl E).subtypeRestr_symm_eqOn ⟨x⟩ ha').symm

lemma opens_chartAt_target_subset (U : TopologicalSpace.Opens E) (x : U) :
    (chartAt E x).target ⊆ (U : Set E) := by
  intro a ha
  rw [← opens_chartAt_symm_val U x ha]
  exact ((chartAt E x).symm a).2

lemma opens_chartAt_self (U : TopologicalSpace.Opens E) (x : U) : (chartAt E x) x = (x : E) := rfl

lemma opens_extChartAt_eq_val (U : TopologicalSpace.Opens E) (x : U) :
    (extChartAt 𝓘(K, E) x : U → E) = Subtype.val := rfl

lemma opens_extChartAt_symm_eventuallyEq (U : TopologicalSpace.Opens E) (x : U) {a : E}
    (ha : a ∈ (chartAt E x).target) :
    (fun y : E => ((chartAt E x).symm y : E)) =ᶠ[𝓝 a] id := by
  filter_upwards [(chartAt E x).open_target.mem_nhds ha] with y hy
  exact opens_chartAt_symm_val U x hy

lemma opens_hasMFDerivAt_val (U : TopologicalSpace.Opens E) (x : U) :
    HasMFDerivAt 𝓘(K, E) 𝓘(K, E) (Subtype.val : U → E) x
      (ContinuousLinearMap.id K E) := by
  refine ⟨continuous_subtype_val.continuousAt, ?_⟩
  have h0 : (chartAt E x) x ∈ (chartAt E x).target := (chartAt E x).map_source (mem_chart_source E x)
  have h0' : (x : E) ∈ (chartAt E x).target := by simpa [opens_chartAt_self] using h0
  have hev : (writtenInExtChartAt 𝓘(K, E) 𝓘(K, E) x (Subtype.val : U → E)) =ᶠ[𝓝 (x : E)] id := by
    filter_upwards [opens_extChartAt_symm_eventuallyEq U x h0'] with y hy
    change ((chartAt E x).symm y : E) = y
    exact hy
  refine (hasFDerivAt_id (𝕜 := K) (x : E)).hasFDerivWithinAt.congr_of_eventuallyEq
    (hev.filter_mono nhdsWithin_le_nhds) ?_
  change ((chartAt E x).symm (x : E) : E) = x.1
  exact opens_chartAt_symm_val U x h0'

lemma opens_mfderiv_val (U : TopologicalSpace.Opens E) (x : U) :
    mfderiv 𝓘(K, E) 𝓘(K, E) (Subtype.val : U → E) x = ContinuousLinearMap.id K E :=
  (opens_hasMFDerivAt_val U x).mfderiv

lemma opens_hasMFDerivAt_chartAt_symm (U : TopologicalSpace.Opens E) (p : U) {a : E}
    (ha : a ∈ (chartAt E p).target) :
    HasMFDerivAt 𝓘(K, E) 𝓘(K, E) (chartAt E p).symm a (ContinuousLinearMap.id K E) := by
  refine ⟨((chartAt E p).symm.continuousOn.continuousAt
    ((chartAt E p).open_target.mem_nhds ha)), ?_⟩
  have h2 : writtenInExtChartAt 𝓘(K, E) 𝓘(K, E) a (chartAt E p).symm =ᶠ[𝓝 a] id := by
    filter_upwards [opens_extChartAt_symm_eventuallyEq U p ha] with y hy
    change ((chartAt E p).symm y : E) = y
    exact hy
  refine (hasFDerivAt_id (𝕜 := K) a).hasFDerivWithinAt.congr_of_eventuallyEq
    (h2.filter_mono nhdsWithin_le_nhds) ?_
  change ((chartAt E p).symm a : E) = a
  exact opens_chartAt_symm_val U p ha

lemma opens_mfderiv_chartAt_symm (U : TopologicalSpace.Opens E) (p : U) {a : E}
    (ha : a ∈ (chartAt E p).target) :
    mfderiv 𝓘(K, E) 𝓘(K, E) (chartAt E p).symm a = ContinuousLinearMap.id K E :=
  (opens_hasMFDerivAt_chartAt_symm U p ha).mfderiv

lemma opens_hasMFDerivAt_of_hasFDerivAt {K' : Type*} [NontriviallyNormedField K']
    [NormedSpace K' E] [NormedSpace K' F]
    (U : TopologicalSpace.Opens E) (V : TopologicalSpace.Opens F)
    (f : U → V) (g : E → F) (x : U) (L : E →L[K'] F)
    (hfg : ∀ y : U, (f y : F) = g y.1)
    (hg : HasFDerivAt g L x.1) :
    HasMFDerivAt 𝓘(K', E) 𝓘(K', F) f x L := by
  have hcont : ContinuousAt f x := by
    rw [Topology.IsInducing.subtypeVal.continuousAt_iff]
    change ContinuousAt (fun y : U => (f y : F)) x
    have : (fun y : U => (f y : F)) = g ∘ Subtype.val := funext hfg
    rw [this]
    exact hg.continuousAt.comp continuous_subtype_val.continuousAt
  refine ⟨hcont, ?_⟩
  have h0 : (chartAt E x) x ∈ (chartAt E x).target := (chartAt E x).map_source (mem_chart_source E x)
  have h0' : (x : E) ∈ (chartAt E x).target := by simpa [opens_chartAt_self] using h0
  have hev : writtenInExtChartAt 𝓘(K', E) 𝓘(K', F) x f =ᶠ[𝓝 (x : E)] g := by
    filter_upwards [opens_extChartAt_symm_eventuallyEq U x h0'] with y hy
    change (f ((chartAt E x).symm y) : F) = g y
    rw [hfg]
    exact congrArg g hy
  refine hg.hasFDerivWithinAt.congr_of_eventuallyEq (hev.filter_mono nhdsWithin_le_nhds) ?_
  change (f ((chartAt E x).symm (x : E)) : F) = g x.1
  rw [hfg, opens_chartAt_symm_val U x h0']

lemma opens_hasMFDerivAt_from_vec {K' : Type*} [NontriviallyNormedField K']
    [NormedSpace K' E] [NormedSpace K' F]
    (V : TopologicalSpace.Opens F) (f : E → V) (g : E → F) (x : E) (L : E →L[K'] F)
    (hfg : ∀ y : E, (f y : F) = g y) (hg : HasFDerivAt g L x) :
    HasMFDerivAt 𝓘(K', E) 𝓘(K', F) f x L := by
  have hcont : ContinuousAt f x := by
    rw [Topology.IsInducing.subtypeVal.continuousAt_iff]
    change ContinuousAt (fun y : E => (f y : F)) x
    have : (fun y : E => (f y : F)) = g := funext hfg
    rw [this]
    exact hg.continuousAt
  refine ⟨hcont, ?_⟩
  have hev : writtenInExtChartAt 𝓘(K', E) 𝓘(K', F) x f =ᶠ[𝓝 x] g := by
    filter_upwards with y
    change (f y : F) = g y
    exact hfg y
  refine hg.hasFDerivWithinAt.congr_of_eventuallyEq (hev.filter_mono nhdsWithin_le_nhds) ?_
  change (f x : F) = g x
  exact hfg x

lemma opens_contMDiff_of_contDiffOn {K' : Type*} [NontriviallyNormedField K']
    [NormedSpace K' E] [NormedSpace K' F]
    (U : TopologicalSpace.Opens E) (V : TopologicalSpace.Opens F)
    (f : U → V) (g : E → F) (hfg : ∀ y : U, (f y : F) = g y.1)
    (hg : ContDiffOn K' ∞ g (U : Set E)) :
    ContMDiff 𝓘(K', E) 𝓘(K', F) ∞ f := by
  rw [← ContMDiff.subtypeVal_comp_iff V f]
  have hcomp : (Subtype.val ∘ f) = g ∘ (Subtype.val : U → E) := funext hfg
  rw [hcomp]
  intro x
  have hgx : ContDiffAt K' ∞ g x.1 := hg.contDiffAt (U.2.mem_nhds x.2)
  exact hgx.contMDiffAt.comp x (contMDiff_subtype_val (I := 𝓘(K', E)) (U := U) x)

lemma opens_tangentCoordChange_eq_id (U : TopologicalSpace.Opens E) (x x' : U) :
    tangentCoordChange 𝓘(K, E) x' x x' = ContinuousLinearMap.id K E := by
  have h0 : (chartAt E x') x' ∈ (chartAt E x').target :=
    (chartAt E x').map_source (mem_chart_source E x')
  have h0' : (x' : E) ∈ (chartAt E x').target := by simpa [opens_chartAt_self] using h0
  have hev : (extChartAt 𝓘(K, E) x ∘ (extChartAt 𝓘(K, E) x').symm) =ᶠ[𝓝 (x' : E)] id := by
    filter_upwards [opens_extChartAt_symm_eventuallyEq U x' h0'] with y hy
    change ((chartAt E x').symm y : E) = y
    exact hy
  change fderivWithin K (extChartAt 𝓘(K, E) x ∘ (extChartAt 𝓘(K, E) x').symm)
    (Set.range 𝓘(K, E)) (extChartAt 𝓘(K, E) x' x') = ContinuousLinearMap.id K E
  rw [ModelWithCorners.range_eq_univ, fderivWithin_univ]
  exact hev.fderiv_eq.trans fderiv_id

lemma opens_contMDiff_tangentSection (U : TopologicalSpace.Opens E)
    (V : (x : U) → TangentSpace 𝓘(K, E) x) (g : E → E)
    (hVg : ∀ x : U, V x = g x.1) (hg : ContDiffOn K ∞ g (U : Set E)) :
    ContMDiff 𝓘(K, E) (𝓘(K, E).prod 𝓘(K, E)) ∞
      (fun x : U => (⟨x, V x⟩ : TangentBundle 𝓘(K, E) U)) := by
  intro x
  rw [Bundle.contMDiffAt_totalSpace]
  refine ⟨contMDiffAt_id, ?_⟩
  have htriv : (fun x' : U =>
      (trivializationAt E (TangentSpace 𝓘(K, E)) x ⟨x', V x'⟩).2) = fun x' => g x'.1 := by
    ext x'
    have htc := opens_tangentCoordChange_eq_id (K := K) (E := E) U x x'
    simp only [TangentBundle.trivializationAt_apply]
    change tangentCoordChange 𝓘(K, E) x' x x' (V x') = g x'.1
    rw [htc]
    exact hVg x'
  change ContMDiffAt 𝓘(K, E) 𝓘(K, E) ∞
    (fun x' : U => (trivializationAt E (TangentSpace 𝓘(K, E)) x ⟨x', V x'⟩).2) x
  rw [htriv]
  have hcomp : (fun x' : U => g x'.1) = g ∘ (Subtype.val : U → E) := rfl
  rw [hcomp]
  exact (hg.contDiffAt (U.2.mem_nhds x.2)).contMDiffAt.comp x
    (contMDiff_subtype_val (I := 𝓘(K, E)) (U := U) x)

end OpensHelpers

/-! ### Spacetime P = (ℝ² \ {0}) × ℝ² -/

def PSet : Set (E ℝ 4) := {x | x 0 ^ 2 + x 1 ^ 2 ≠ 0}

lemma isOpen_PSet : IsOpen PSet := by
  have hc : Continuous (fun x : E ℝ 4 => x 0 ^ 2 + x 1 ^ 2) :=
    ((continuous_apply 0).pow 2).add ((continuous_apply 1).pow 2)
  exact isOpen_ne.preimage hc

def POpens : TopologicalSpace.Opens (E ℝ 4) := ⟨PSet, isOpen_PSet⟩

lemma isPathConnected_POpens : IsPathConnected (Set.univ : Set POpens) := by
  have hp0 : (![1, 0, 0, 0] : E ℝ 4) ∈ PSet := by norm_num [PSet]
  let p0 : POpens := ⟨![1, 0, 0, 0], hp0⟩
  refine ⟨p0, Set.mem_univ p0, ?_⟩
  rintro x -
  have hx : x.1 0 ^ 2 + x.1 1 ^ 2 ≠ 0 := x.2
  have seg : ∀ (a b : E ℝ 4) (ha : a ∈ PSet) (hb : b ∈ PSet), (∀ t ∈ Set.Icc (0 : ℝ) 1,
      ((1 - t) • a + t • b) 0 ^ 2 + ((1 - t) • a + t • b) 1 ^ 2 ≠ 0) →
      Joined (⟨a, ha⟩ : POpens) (⟨b, hb⟩ : POpens) := by
    intro a b ha hb hab
    refine ⟨⟨fun t => ⟨(1 - (t : ℝ)) • a + (t : ℝ) • b, hab t t.2⟩, ?_⟩, ?_, ?_⟩
    · refine Continuous.subtype_mk ?_ _
      exact (((continuous_const.sub continuous_subtype_val).smul continuous_const).add
        (continuous_subtype_val.smul continuous_const))
    · simp
    · simp
  rw [joinedIn_univ]
  by_cases h1 : x.1 1 ≠ 0
  · have h1m : (![1, x.1 1, 0, 0] : E ℝ 4) ∈ PSet := by
      simp [PSet]; positivity
    have hJ1 := seg x.1 ![1, x.1 1, 0, 0] x.2 h1m (fun t _ => by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
        Matrix.cons_val_one]
      have hsq : 0 < x.1 1 ^ 2 := sq_pos_of_ne_zero h1
      have hterm : ((1 - t) * x.1 1 + t * x.1 1) ^ 2 = x.1 1 ^ 2 := by ring
      rw [hterm]
      linarith [sq_nonneg ((1 - t) * x.1 0 + t * 1)])
    have hJ2 := seg ![1, x.1 1, 0, 0] ![1, 0, 0, 0] h1m hp0 (fun t _ => by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
        Matrix.cons_val_one]
      have hterm : ((1 - t) * 1 + t * 1) ^ 2 = (1 : ℝ) := by ring
      rw [hterm]
      linarith [sq_nonneg ((1 - t) * x.1 1 + t * 0)])
    exact (hJ1.trans hJ2).symm
  · push_neg at h1
    have h0 : x.1 0 ≠ 0 := by
      intro h00
      apply hx
      simp [h00, h1]
    have hm1 : (![x.1 0, 1, 0, 0] : E ℝ 4) ∈ PSet := by
      simp [PSet]; positivity
    have hm2 : (![1, 1, 0, 0] : E ℝ 4) ∈ PSet := by norm_num [PSet]
    have hJ1 := seg x.1 ![x.1 0, 1, 0, 0] x.2 hm1 (fun t _ => by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
        Matrix.cons_val_one]
      have hsq : 0 < x.1 0 ^ 2 := sq_pos_of_ne_zero h0
      have hterm : ((1 - t) * x.1 0 + t * x.1 0) ^ 2 = x.1 0 ^ 2 := by ring
      rw [hterm]
      linarith [sq_nonneg ((1 - t) * x.1 1 + t * 1)])
    have hJ2 := seg ![x.1 0, 1, 0, 0] ![1, 1, 0, 0] hm1 hm2 (fun t _ => by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
        Matrix.cons_val_one]
      have hterm : ((1 - t) * 1 + t * 1) ^ 2 = (1 : ℝ) := by ring
      rw [hterm]
      linarith [sq_nonneg ((1 - t) * x.1 0 + t * 1)])
    have hJ3 := seg ![1, 1, 0, 0] ![1, 0, 0, 0] hm2 hp0 (fun t _ => by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
        Matrix.cons_val_one]
      have hterm : ((1 - t) * 1 + t * 1) ^ 2 = (1 : ℝ) := by ring
      rw [hterm]
      linarith [sq_nonneg ((1 - t) * 1 + t * 0)])
    exact ((hJ1.trans hJ2).trans hJ3).symm

abbrev PMfd : R4 where
  X := POpens
  conn :=
    { toNonempty := ⟨⟨![1, 0, 0, 0], by change (![1, 0, 0, 0] : E ℝ 4) ∈ PSet; norm_num [PSet]⟩⟩
      isPreconnected_univ := isPathConnected_POpens.isConnected.isPreconnected }

def alpha (x v : E ℝ 4) : ℝ := (x 0 * v 1 - x 1 * v 0) / (x 0 ^ 2 + x 1 ^ 2)
def beta (x v : E ℝ 4) : ℝ := (x 0 * v 0 + x 1 * v 1) / (x 0 ^ 2 + x 1 ^ 2)

def mPFun (x v w : E ℝ 4) : ℝ :=
  -(alpha x v * alpha x w) + beta x v * beta x w + v 2 * w 2 + v 3 * w 3

def mPGRaw (x : E ℝ 4) : E ℝ 4 →L[ℝ] E ℝ 4 →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v => LinearMap.toContinuousLinearMap
        { toFun := fun w => mPFun x v w
          map_add' := fun w1 w2 => by
            simp only [mPFun, alpha, beta, Pi.add_apply]
            ring
          map_smul' := fun c w => by
            simp only [mPFun, alpha, beta, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
            ring }
      map_add' := fun v1 v2 => by
        ext w
        simp only [LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk,
          ContinuousLinearMap.add_apply, mPFun, alpha, beta, Pi.add_apply]
        ring
      map_smul' := fun c v => by
        ext w
        simp only [LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk,
          ContinuousLinearMap.smul_apply, smul_eq_mul, RingHom.id_apply, mPFun, alpha, beta,
          Pi.smul_apply]
        ring }

def mPG (x : PMfd.X) : TangentSpace (I ℝ 4) x →L[ℝ] TangentSpace (I ℝ 4) x →L[ℝ] ℝ :=
  mPGRaw x.1

lemma mPG_apply (x : PMfd.X) (v w : TangentSpace (I ℝ 4) x) :
    mPG x v w = mPFun x.1 v w := rfl

lemma contDiff_evalR (i : Fin 4) : ContDiff ℝ ∞ (fun x : E ℝ 4 => x i) :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) i).contDiff

lemma contDiffOn_mPFun (v w : E ℝ 4) : ContDiffOn ℝ ∞ (fun a : E ℝ 4 => mPFun a v w) PSet := by
  have hden : ContDiffOn ℝ ∞ (fun a : E ℝ 4 => a 0 ^ 2 + a 1 ^ 2) PSet :=
    (((contDiff_evalR 0).pow 2).add ((contDiff_evalR 1).pow 2)).contDiffOn
  have ha1 : ContDiffOn ℝ ∞ (fun a : E ℝ 4 => alpha a v) PSet :=
    ((((contDiff_evalR 0).mul contDiff_const).sub
      ((contDiff_evalR 1).mul contDiff_const)).contDiffOn).div hden (fun a ha => ha)
  have ha2 : ContDiffOn ℝ ∞ (fun a : E ℝ 4 => alpha a w) PSet :=
    ((((contDiff_evalR 0).mul contDiff_const).sub
      ((contDiff_evalR 1).mul contDiff_const)).contDiffOn).div hden (fun a ha => ha)
  have hb1 : ContDiffOn ℝ ∞ (fun a : E ℝ 4 => beta a v) PSet :=
    ((((contDiff_evalR 0).mul contDiff_const).add
      ((contDiff_evalR 1).mul contDiff_const)).contDiffOn).div hden (fun a ha => ha)
  have hb2 : ContDiffOn ℝ ∞ (fun a : E ℝ 4 => beta a w) PSet :=
    ((((contDiff_evalR 0).mul contDiff_const).add
      ((contDiff_evalR 1).mul contDiff_const)).contDiffOn).div hden (fun a ha => ha)
  exact ((((ha1.mul ha2).neg).add (hb1.mul hb2)).add contDiffOn_const).add contDiffOn_const

def mP : Metric PMfd where
  g := mPG
  symm := fun x v w => by
    change mPFun x.1 v w = mPFun x.1 w v
    simp only [mPFun]
    ring
  nd := fun x v hv => by
    have hT := hv ![-x.1 1, x.1 0, 0, 0]
    have hx : x.1 0 ^ 2 + x.1 1 ^ 2 ≠ 0 := x.2
    have hαT : alpha x.1 ![-x.1 1, x.1 0, 0, 0] = 1 := by
      simp only [alpha, Matrix.cons_val_zero, Matrix.cons_val_one]
      field_simp [hx]
      ring
    have hβT : beta x.1 ![-x.1 1, x.1 0, 0, 0] = 0 := by
      simp only [beta, Matrix.cons_val_zero, Matrix.cons_val_one]
      field_simp [hx]
      ring
    have hαv : alpha x.1 v = 0 := by
      have h1 : mPG x v ![-x.1 1, x.1 0, 0, 0] = -alpha x.1 v := by
        change mPFun x.1 v ![-x.1 1, x.1 0, 0, 0] = -alpha x.1 v
        simp [mPFun, hαT, hβT]
      linarith
    have hvv := hv v
    change mPFun x.1 v v = 0 at hvv
    simp only [mPFun, hαv, mul_zero, neg_zero, zero_add] at hvv
    have hb2 : 0 ≤ beta x.1 v * beta x.1 v := mul_self_nonneg _
    have h2 : 0 ≤ (v : E ℝ 4) 2 * (v : E ℝ 4) 2 := mul_self_nonneg _
    have h3 : 0 ≤ (v : E ℝ 4) 3 * (v : E ℝ 4) 3 := mul_self_nonneg _
    have hβv : beta x.1 v = 0 := by nlinarith
    have hv2 : (v : E ℝ 4) 2 = 0 := by nlinarith
    have hv3 : (v : E ℝ 4) 3 = 0 := by nlinarith
    have hnumα : x.1 0 * (v : E ℝ 4) 1 - x.1 1 * (v : E ℝ 4) 0 = 0 := by
      have := congrArg (· * (x.1 0 ^ 2 + x.1 1 ^ 2)) hαv
      simpa [alpha, hx] using this
    have hnumβ : x.1 0 * (v : E ℝ 4) 0 + x.1 1 * (v : E ℝ 4) 1 = 0 := by
      have := congrArg (· * (x.1 0 ^ 2 + x.1 1 ^ 2)) hβv
      simpa [beta, hx] using this
    have hv0 : (v : E ℝ 4) 0 = 0 := by
      have hsq : (x.1 0 ^ 2 + x.1 1 ^ 2) * (v : E ℝ 4) 0 = 0 := by
        linear_combination x.1 0 * hnumβ - x.1 1 * hnumα
      exact (mul_eq_zero.mp hsq).resolve_left hx
    have hv1 : (v : E ℝ 4) 1 = 0 := by
      have hsq : (x.1 0 ^ 2 + x.1 1 ^ 2) * (v : E ℝ 4) 1 = 0 := by
        linear_combination x.1 1 * hnumβ + x.1 0 * hnumα
      exact (mul_eq_zero.mp hsq).resolve_left hx
    have hv_eq : (fun i => (v : E ℝ 4) i) = 0 := by
      ext i
      fin_cases i
      · exact hv0
      · exact hv1
      · exact hv2
      · exact hv3
    exact hv_eq
  regular := fun p v w => by
    intro c D
    have heq : Set.EqOn (fun a => mPG (c.symm a) (D a v) (D a w)) (fun a => mPFun a v w) c.target := by
      intro a ha
      have hsub : ((c.symm a : PMfd.X) : E ℝ 4) = a := opens_chartAt_symm_val POpens p ha
      have hD : D a = ContinuousLinearMap.id ℝ (E ℝ 4) := opens_mfderiv_chartAt_symm POpens p ha
      have hDv : D a v = v := by rw [hD]; rfl
      have hDw : D a w = w := by rw [hD]; rfl
      change mPFun ((c.symm a : PMfd.X) : E ℝ 4) (D a v) (D a w) = mPFun a v w
      rw [hsub, hDv, hDw]
    exact ((contDiffOn_mPFun v w).mono (opens_chartAt_target_subset POpens p)).congr heq

def TVec (x : PMfd.X) : TangentSpace (I ℝ 4) x := ![-x.1 1, x.1 0, 0, 0]

def TRaw (x : E ℝ 4) : E ℝ 4 := ![-x 1, x 0, 0, 0]

lemma contDiff_TRaw : ContDiff ℝ ∞ TRaw := by
  rw [contDiff_pi]
  intro i
  fin_cases i
  · exact (contDiff_evalR 1).neg
  · exact contDiff_evalR 0
  · exact contDiff_const
  · exact contDiff_const

lemma alpha_TVec (x : PMfd.X) : alpha x.1 (TVec x) = 1 := by
  have hx : x.1 0 ^ 2 + x.1 1 ^ 2 ≠ 0 := x.2
  simp only [alpha, TVec, Matrix.cons_val_zero, Matrix.cons_val_one]
  field_simp [hx]
  ring

lemma beta_TVec (x : PMfd.X) : beta x.1 (TVec x) = 0 := by
  have hx : x.1 0 ^ 2 + x.1 1 ^ 2 ≠ 0 := x.2
  simp only [beta, TVec, Matrix.cons_val_zero, Matrix.cons_val_one]
  field_simp [hx]
  ring

def S_counter : Space where
  P := PMfd
  m := mP
  T := TVec
  smoothT := opens_contMDiff_tangentSection POpens TVec TRaw (fun _ => rfl) contDiff_TRaw.contDiffOn
  timelike := fun x => by
    change mPFun x.1 (TVec x) (TVec x) < 0
    simp only [mPFun, alpha_TVec, beta_TVec]
    simp [TVec]
  spaceLike := fun x v hv hTv => by
    have hαv : alpha x.1 v = 0 := by
      have h1 : mP.g x (TVec x) v = -alpha x.1 v := by
        change mPFun x.1 (TVec x) v = -alpha x.1 v
        simp only [mPFun, alpha_TVec, beta_TVec]
        simp [TVec]
      linarith
    change 0 < mPFun x.1 v v
    simp only [mPFun, hαv, mul_zero, neg_zero, zero_add]
    by_contra hle
    push_neg at hle
    have hb2 : 0 ≤ beta x.1 v * beta x.1 v := mul_self_nonneg _
    have h2 : 0 ≤ (v : E ℝ 4) 2 * (v : E ℝ 4) 2 := mul_self_nonneg _
    have h3 : 0 ≤ (v : E ℝ 4) 3 * (v : E ℝ 4) 3 := mul_self_nonneg _
    have hβv : beta x.1 v = 0 := by nlinarith
    have hv2 : (v : E ℝ 4) 2 = 0 := by nlinarith
    have hv3 : (v : E ℝ 4) 3 = 0 := by nlinarith
    have hx : x.1 0 ^ 2 + x.1 1 ^ 2 ≠ 0 := x.2
    have hnumα : x.1 0 * (v : E ℝ 4) 1 - x.1 1 * (v : E ℝ 4) 0 = 0 := by
      have := congrArg (· * (x.1 0 ^ 2 + x.1 1 ^ 2)) hαv
      simpa [alpha, hx] using this
    have hnumβ : x.1 0 * (v : E ℝ 4) 0 + x.1 1 * (v : E ℝ 4) 1 = 0 := by
      have := congrArg (· * (x.1 0 ^ 2 + x.1 1 ^ 2)) hβv
      simpa [beta, hx] using this
    have hv0 : (v : E ℝ 4) 0 = 0 := by
      have hsq : (x.1 0 ^ 2 + x.1 1 ^ 2) * (v : E ℝ 4) 0 = 0 := by
        linear_combination x.1 0 * hnumβ - x.1 1 * hnumα
      exact (mul_eq_zero.mp hsq).resolve_left hx
    have hv1 : (v : E ℝ 4) 1 = 0 := by
      have hsq : (x.1 0 ^ 2 + x.1 1 ^ 2) * (v : E ℝ 4) 1 = 0 := by
        linear_combination x.1 1 * hnumβ + x.1 0 * hnumα
      exact (mul_eq_zero.mp hsq).resolve_left hx
    apply hv
    have hv_eq : (fun i => (v : E ℝ 4) i) = 0 := by
      ext i
      fin_cases i
      · exact hv0
      · exact hv1
      · exact hv2
      · exact hv3
    exact hv_eq

/-! ### Complex manifold A = ℂˣ × ℂ³ -/

def ASet : Set (E ℂ 4) := {z | z 0 ≠ 0}

lemma isOpen_ASet : IsOpen ASet :=
  isOpen_ne.preimage (continuous_apply 0)

def AOpens : TopologicalSpace.Opens (E ℂ 4) := ⟨ASet, isOpen_ASet⟩

lemma isPathConnected_AOpens : IsPathConnected (Set.univ : Set AOpens) := by
  have ha0 : (![1, 0, 0, 0] : E ℂ 4) ∈ ASet := by norm_num [ASet]
  let a0 : AOpens := ⟨![1, 0, 0, 0], ha0⟩
  refine ⟨a0, Set.mem_univ a0, ?_⟩
  rintro z -
  have hz : z.1 0 ≠ 0 := z.2
  have seg : ∀ (a b : E ℂ 4) (ha : a ∈ ASet) (hb : b ∈ ASet), (∀ t ∈ Set.Icc (0 : ℝ) 1,
      ((1 - t) • a + t • b) 0 ≠ 0) →
      Joined (⟨a, ha⟩ : AOpens) (⟨b, hb⟩ : AOpens) := by
    intro a b ha hb hab
    refine ⟨⟨fun t => ⟨(1 - (t : ℝ)) • a + (t : ℝ) • b, hab t t.2⟩, ?_⟩, ?_, ?_⟩
    · refine Continuous.subtype_mk ?_ _
      exact (((continuous_const.sub continuous_subtype_val).smul continuous_const).add
        (continuous_subtype_val.smul continuous_const))
    · simp
    · simp
  rw [joinedIn_univ]
  by_cases him : (z.1 0).im ≠ 0
  · have hm1 : (![1 + (z.1 0).im * Complex.I, 0, 0, 0] : E ℂ 4) ∈ ASet := by
      intro h0
      have := congrArg Complex.re h0
      simp at this
    have hJ1 := seg z.1 ![1 + (z.1 0).im * Complex.I, 0, 0, 0] z.2 hm1 (fun t _ ht => by
      have him0 := congrArg Complex.im ht
      simp only [Pi.add_apply, Pi.smul_apply, Complex.real_smul, Complex.add_im, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero, Matrix.cons_val_zero,
        Complex.one_im, Complex.I_im, mul_one, Complex.I_re, mul_zero, Complex.zero_im] at him0
      apply him
      linarith)
    have hJ2 := seg ![1 + (z.1 0).im * Complex.I, 0, 0, 0] ![1, 0, 0, 0] hm1 ha0 (fun t _ ht => by
      have hre0 := congrArg Complex.re ht
      simp only [Pi.add_apply, Pi.smul_apply, Complex.real_smul, Complex.add_re, Complex.mul_re,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, Matrix.cons_val_zero,
        Complex.one_re, Complex.I_re, mul_zero, Complex.I_im, Complex.zero_re] at hre0
      linarith)
    exact (hJ1.trans hJ2).symm
  · push_neg at him
    have hre : (z.1 0).re ≠ 0 := by
      intro h0
      apply hz
      exact Complex.ext h0 him
    have hm1 : (![z.1 0 + Complex.I, 0, 0, 0] : E ℂ 4) ∈ ASet := by
      intro h0
      have := congrArg Complex.im h0
      simp [him] at this
    have hm2 : (![1 + Complex.I, 0, 0, 0] : E ℂ 4) ∈ ASet := by
      intro h0
      have := congrArg Complex.re h0
      simp at this
    have hJ1 := seg z.1 ![z.1 0 + Complex.I, 0, 0, 0] z.2 hm1 (fun t _ ht => by
      have hre0 := congrArg Complex.re ht
      simp only [Pi.add_apply, Pi.smul_apply, Complex.real_smul, Complex.add_re, Complex.mul_re,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, Matrix.cons_val_zero,
        Complex.I_re, add_zero, Complex.zero_re] at hre0
      apply hre
      linarith)
    have hJ2 := seg ![z.1 0 + Complex.I, 0, 0, 0] ![1 + Complex.I, 0, 0, 0] hm1 hm2 (fun t _ ht => by
      have him0 := congrArg Complex.im ht
      simp only [Pi.add_apply, Pi.smul_apply, Complex.real_smul, Complex.add_im, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero, Matrix.cons_val_zero,
        Complex.I_im, him, Complex.one_im, zero_add, Complex.zero_im] at him0
      linarith)
    have hJ3 := seg ![1 + Complex.I, 0, 0, 0] ![1, 0, 0, 0] hm2 ha0 (fun t _ ht => by
      have hre0 := congrArg Complex.re ht
      simp only [Pi.add_apply, Pi.smul_apply, Complex.real_smul, Complex.add_re, Complex.mul_re,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, Matrix.cons_val_zero,
        Complex.one_re, Complex.I_re, add_zero, Complex.zero_re] at hre0
      linarith)
    exact ((hJ1.trans hJ2).trans hJ3).symm

abbrev AMfd : C4 where
  X := AOpens
  conn :=
    { toNonempty := ⟨⟨![1, 0, 0, 0], by change (![1, 0, 0, 0] : E ℂ 4) ∈ ASet; norm_num [ASet]⟩⟩
      isPreconnected_univ := isPathConnected_AOpens.isConnected.isPreconnected }

def hAFun (z v w : E ℂ 4) : ℂ :=
  v 0 * w 0 / z 0 ^ 2 + v 1 * w 1 + v 2 * w 2 + v 3 * w 3

def hAGRaw (z : E ℂ 4) : E ℂ 4 →L[ℂ] E ℂ 4 →L[ℂ] ℂ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v => LinearMap.toContinuousLinearMap
        { toFun := fun w => hAFun z v w
          map_add' := fun w1 w2 => by
            simp only [hAFun, Pi.add_apply]
            ring
          map_smul' := fun c w => by
            simp only [hAFun, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
            ring }
      map_add' := fun v1 v2 => by
        ext w
        simp only [LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk,
          ContinuousLinearMap.add_apply, hAFun, Pi.add_apply]
        ring
      map_smul' := fun c v => by
        ext w
        simp only [LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk,
          ContinuousLinearMap.smul_apply, smul_eq_mul, RingHom.id_apply, hAFun, Pi.smul_apply]
        ring }

def hAG (z : AMfd.X) : TangentSpace (I ℂ 4) z →L[ℂ] TangentSpace (I ℂ 4) z →L[ℂ] ℂ :=
  hAGRaw z.1

lemma hAG_apply (z : AMfd.X) (v w : TangentSpace (I ℂ 4) z) :
    hAG z v w = hAFun z.1 v w := rfl

lemma contDiff_evalC (i : Fin 4) : ContDiff ℂ ω (fun z : E ℂ 4 => z i) :=
  (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 4 => ℂ) i).contDiff

def hA : Metric AMfd where
  g := hAG
  symm := fun z v w => by
    change hAFun z.1 v w = hAFun z.1 w v
    simp only [hAFun]
    ring
  nd := fun z v hv => by
    have hz2 : z.1 0 ^ 2 ≠ 0 := pow_ne_zero 2 z.2
    have h0 := hv ![z.1 0 ^ 2, 0, 0, 0]
    have h1 := hv ![0, 1, 0, 0]
    have h2 := hv ![0, 0, 1, 0]
    have h3 := hv ![0, 0, 0, 1]
    change hAFun z.1 v ![z.1 0 ^ 2, 0, 0, 0] = 0 at h0
    change hAFun z.1 v ![0, 1, 0, 0] = 0 at h1
    change hAFun z.1 v ![0, 0, 1, 0] = 0 at h2
    change hAFun z.1 v ![0, 0, 0, 1] = 0 at h3
    simp [hAFun] at h0 h1 h2 h3
    have hv0 : (v : E ℂ 4) 0 = 0 := h0.resolve_right z.2
    have hv_eq : (fun i => (v : E ℂ 4) i) = 0 := by
      ext i
      fin_cases i
      · exact hv0
      · exact h1
      · exact h2
      · exact h3
    exact hv_eq
  regular := fun p v w => by
    intro c D
    have heq : Set.EqOn (fun a => hAG (c.symm a) (D a v) (D a w)) (fun a => hAFun a v w) c.target := by
      intro a ha
      have hsub : ((c.symm a : AMfd.X) : E ℂ 4) = a := opens_chartAt_symm_val AOpens p ha
      have hD : D a = ContinuousLinearMap.id ℂ (E ℂ 4) := opens_mfderiv_chartAt_symm AOpens p ha
      have hDv : D a v = v := by rw [hD]; rfl
      have hDw : D a w = w := by rw [hD]; rfl
      change hAFun ((c.symm a : AMfd.X) : E ℂ 4) (D a v) (D a w) = hAFun a v w
      rw [hsub, hDv, hDw]
    have hc : ContDiffOn ℂ ω (fun a : E ℂ 4 => hAFun a v w) ASet := by
      have hden : ContDiffOn ℂ ω (fun a : E ℂ 4 => a 0 ^ 2) ASet :=
        ((contDiff_evalC 0).pow 2).contDiffOn
      have h0 : ContDiffOn ℂ ω (fun a : E ℂ 4 => v 0 * w 0 / a 0 ^ 2) ASet :=
        contDiffOn_const.div hden (fun a ha => pow_ne_zero 2 ha)
      exact ((h0.add contDiffOn_const).add contDiffOn_const).add contDiffOn_const
    exact (hc.mono (opens_chartAt_target_subset AOpens p)).congr heq

/-! ### Euclidean manifold Q = ℝ⁴ -/

abbrev QMfd : R4 where
  X := E ℝ 4

def mQFun (v w : E ℝ 4) : ℝ := v 0 * w 0 + v 1 * w 1 + v 2 * w 2 + v 3 * w 3

def mQGRaw : E ℝ 4 →L[ℝ] E ℝ 4 →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v => LinearMap.toContinuousLinearMap
        { toFun := fun w => mQFun v w
          map_add' := fun w1 w2 => by simp only [mQFun, Pi.add_apply]; ring
          map_smul' := fun c w => by
            simp only [mQFun, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring }
      map_add' := fun v1 v2 => by
        ext w
        simp only [LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk,
          ContinuousLinearMap.add_apply, mQFun, Pi.add_apply]; ring
      map_smul' := fun c v => by
        ext w
        simp only [LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk,
          ContinuousLinearMap.smul_apply, smul_eq_mul, RingHom.id_apply, mQFun, Pi.smul_apply]; ring }

def mQG (y : QMfd.X) : TangentSpace (I ℝ 4) y →L[ℝ] TangentSpace (I ℝ 4) y →L[ℝ] ℝ :=
  mQGRaw

def mQ : Metric QMfd where
  g := mQG
  symm := fun _ v w => by change mQFun v w = mQFun w v; simp only [mQFun]; ring
  nd := fun y v hv => by
    have h0 := hv ![1, 0, 0, 0]
    have h1 := hv ![0, 1, 0, 0]
    have h2 := hv ![0, 0, 1, 0]
    have h3 := hv ![0, 0, 0, 1]
    change mQFun v ![1, 0, 0, 0] = 0 at h0
    change mQFun v ![0, 1, 0, 0] = 0 at h1
    change mQFun v ![0, 0, 1, 0] = 0 at h2
    change mQFun v ![0, 0, 0, 1] = 0 at h3
    simp [mQFun] at h0 h1 h2 h3
    have hv_eq : (fun i => (v : E ℝ 4) i) = 0 := by
      ext i
      fin_cases i
      · exact h0
      · exact h1
      · exact h2
      · exact h3
    exact hv_eq
  regular := fun p v w => by
    intro c D
    have heq : Set.EqOn (fun a => mQG (c.symm a) (D a v) (D a w)) (fun _ => mQFun v w) c.target := by
      intro a _
      have hD : D a = ContinuousLinearMap.id ℝ (E ℝ 4) := by
        change mfderiv (I ℝ 4) (I ℝ 4) (chartAt (E ℝ 4) p).symm a = ContinuousLinearMap.id ℝ (E ℝ 4)
        rw [chartAt_self_eq]
        exact mfderiv_id
      have hDv : D a v = v := by rw [hD]; rfl
      have hDw : D a w = w := by rw [hD]; rfl
      change mQFun (D a v) (D a w) = mQFun v w
      rw [hDv, hDw]
    exact contDiffOn_const.congr heq

lemma mQ_pos (y : QMfd.X) (v : TangentSpace (I ℝ 4) y) (hv : v ≠ 0) : 0 < mQ.g y v v := by
  change 0 < mQFun v v
  simp only [mQFun]
  by_contra hle
  push_neg at hle
  have h0 : 0 ≤ (v : E ℝ 4) 0 * (v : E ℝ 4) 0 := mul_self_nonneg _
  have h1 : 0 ≤ (v : E ℝ 4) 1 * (v : E ℝ 4) 1 := mul_self_nonneg _
  have h2 : 0 ≤ (v : E ℝ 4) 2 * (v : E ℝ 4) 2 := mul_self_nonneg _
  have h3 : 0 ≤ (v : E ℝ 4) 3 * (v : E ℝ 4) 3 := mul_self_nonneg _
  have hv0 : (v : E ℝ 4) 0 = 0 := by nlinarith
  have hv1 : (v : E ℝ 4) 1 = 0 := by nlinarith
  have hv2 : (v : E ℝ 4) 2 = 0 := by nlinarith
  have hv3 : (v : E ℝ 4) 3 = 0 := by nlinarith
  apply hv
  have hv_eq : (fun i => (v : E ℝ 4) i) = 0 := by
    ext i
    fin_cases i
    · exact hv0
    · exact hv1
    · exact hv2
    · exact hv3
  exact hv_eq

/-! ### Slices l : P → A and r : Q → A -/

def lRaw (x : E ℝ 4) : E ℂ 4 :=
  ![((x 0 : ℂ) + Complex.I * (x 1 : ℂ)) / (Real.sqrt (x 0 ^ 2 + x 1 ^ 2) : ℂ),
    ((Real.log (x 0 ^ 2 + x 1 ^ 2) / 2 : ℝ) : ℂ),
    (x 2 : ℂ),
    (x 3 : ℂ)]

lemma lRaw_mem_ASet {x : E ℝ 4} (hx : x ∈ PSet) : lRaw x ∈ ASet := by
  change lRaw x 0 ≠ 0
  simp only [lRaw, Matrix.cons_val_zero, ne_eq, div_eq_zero_iff, Complex.ofReal_eq_zero]
  have hpos : 0 < x 0 ^ 2 + x 1 ^ 2 := lt_of_le_of_ne (by positivity) (Ne.symm hx)
  have hr : Real.sqrt (x 0 ^ 2 + x 1 ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
  refine not_or.mpr ⟨?_, hr⟩
  intro h0
  have hre := congrArg Complex.re h0
  have him := congrArg Complex.im h0
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
    Complex.ofReal_im, zero_mul, sub_zero, mul_zero, add_zero, Complex.zero_re,
    Complex.add_im, Complex.mul_im, zero_add, one_mul, Complex.zero_im] at hre him
  have h0 : x 0 = 0 := by linarith
  have h1 : x 1 = 0 := by linarith
  exact hx (by simp [h0, h1])

def lFun (x : S_counter.P.X) : AMfd.X := ⟨lRaw x.1, lRaw_mem_ASet x.2⟩

def lInv (z : AMfd.X) : E ℝ 4 :=
  ![Real.exp (z.1 1).re * (z.1 0).re / ‖z.1 0‖,
    Real.exp (z.1 1).re * (z.1 0).im / ‖z.1 0‖,
    (z.1 2).re,
    (z.1 3).re]

lemma lInv_lFun (x : S_counter.P.X) : lInv (lFun x) = x.1 := by
  have hx : x.1 0 ^ 2 + x.1 1 ^ 2 ≠ 0 := x.2
  have hpos : 0 < x.1 0 ^ 2 + x.1 1 ^ 2 := lt_of_le_of_ne (by positivity) (Ne.symm hx)
  have hrpos : 0 < Real.sqrt (x.1 0 ^ 2 + x.1 1 ^ 2) := Real.sqrt_pos.mpr hpos
  have hexp : Real.exp ((lFun x).1 1).re = Real.sqrt (x.1 0 ^ 2 + x.1 1 ^ 2) := by
    simp only [lFun, lRaw, Matrix.cons_val_one, Matrix.cons_val_zero, Complex.ofReal_re]
    rw [div_eq_mul_inv, Real.exp_mul, Real.exp_log hpos, Real.sqrt_eq_rpow]
    norm_num
  have hnorm : ‖(lFun x).1 0‖ = 1 := by
    simp only [lFun, lRaw, Matrix.cons_val_zero, norm_div, Complex.norm_real,
      Real.norm_of_nonneg hrpos.le]
    have hnum : ‖(x.1 0 : ℂ) + Complex.I * (x.1 1 : ℂ)‖ = Real.sqrt (x.1 0 ^ 2 + x.1 1 ^ 2) := by
      rw [Complex.norm_def, Complex.normSq_apply]
      simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
        Complex.ofReal_im, zero_mul, sub_zero, mul_zero, add_zero, Complex.add_im, Complex.mul_im,
        zero_add, one_mul]
      rw [← sq, ← sq]
    rw [hnum, div_self hrpos.ne']
  have hre0 : ((lFun x).1 0).re = x.1 0 / Real.sqrt (x.1 0 ^ 2 + x.1 1 ^ 2) := by
    simp only [lFun, lRaw, Matrix.cons_val_zero]
    rw [Complex.div_ofReal_re]
    simp [Complex.add_re, Complex.mul_re]
  have him0 : ((lFun x).1 0).im = x.1 1 / Real.sqrt (x.1 0 ^ 2 + x.1 1 ^ 2) := by
    simp only [lFun, lRaw, Matrix.cons_val_zero]
    rw [Complex.div_ofReal_im]
    simp [Complex.add_im, Complex.mul_im]
  ext i
  fin_cases i
  · simp [lInv, hexp, hnorm, hre0, mul_div_cancel₀ _ hrpos.ne']
  · simp [lInv, hexp, hnorm, him0, mul_div_cancel₀ _ hrpos.ne']
  · simp [lInv, lFun, lRaw]
  · simp [lInv, lFun, lRaw]

lemma continuous_lInv : Continuous lInv := by
  have hc0 : Continuous (fun z : AMfd.X => z.1 0) := (continuous_apply 0).comp continuous_subtype_val
  have hc1 : Continuous (fun z : AMfd.X => z.1 1) := (continuous_apply 1).comp continuous_subtype_val
  have hc2 : Continuous (fun z : AMfd.X => z.1 2) := (continuous_apply 2).comp continuous_subtype_val
  have hc3 : Continuous (fun z : AMfd.X => z.1 3) := (continuous_apply 3).comp continuous_subtype_val
  have hnz : ∀ z : AMfd.X, ‖z.1 0‖ ≠ 0 := fun z => norm_ne_zero_iff.mpr z.2
  rw [continuous_pi_iff]
  intro i
  fin_cases i
  · exact ((Real.continuous_exp.comp (Complex.continuous_re.comp hc1)).mul
      (Complex.continuous_re.comp hc0)).div (continuous_norm.comp hc0) hnz
  · exact ((Real.continuous_exp.comp (Complex.continuous_re.comp hc1)).mul
      (Complex.continuous_im.comp hc0)).div (continuous_norm.comp hc0) hnz
  · exact Complex.continuous_re.comp hc2
  · exact Complex.continuous_re.comp hc3

lemma contDiffOn_lRaw : ContDiffOn ℝ ∞ lRaw PSet := by
  rw [contDiffOn_pi]
  intro i
  have hsq : ContDiffOn ℝ ∞ (fun x : E ℝ 4 => x 0 ^ 2 + x 1 ^ 2) PSet :=
    (((contDiff_evalR 0).pow 2).add ((contDiff_evalR 1).pow 2)).contDiffOn
  have hsqrt : ContDiffOn ℝ ∞ (fun x : E ℝ 4 => Real.sqrt (x 0 ^ 2 + x 1 ^ 2)) PSet := by
    intro x hx
    exact ((hsq.contDiffAt (isOpen_PSet.mem_nhds hx)).sqrt hx).contDiffWithinAt
  have hlog : ContDiffOn ℝ ∞ (fun x : E ℝ 4 => Real.log (x 0 ^ 2 + x 1 ^ 2)) PSet := by
    intro x hx
    exact ((hsq.contDiffAt (isOpen_PSet.mem_nhds hx)).log hx).contDiffWithinAt
  fin_cases i
  · have hnum : ContDiffOn ℝ ∞ (fun x : E ℝ 4 => (x 0 : ℂ) + Complex.I * (x 1 : ℂ)) PSet :=
      ((Complex.ofRealCLM.contDiff.comp (contDiff_evalR 0)).add
        (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp (contDiff_evalR 1)))).contDiffOn
    have hinv : ContDiffOn ℝ ∞ (fun x : E ℝ 4 => (((Real.sqrt (x 0 ^ 2 + x 1 ^ 2))⁻¹ : ℝ) : ℂ)) PSet := by
      intro x hx
      have hpos : 0 < x 0 ^ 2 + x 1 ^ 2 := lt_of_le_of_ne (by positivity) (Ne.symm hx)
      have hsr : (Real.sqrt (x 0 ^ 2 + x 1 ^ 2)) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
      exact (Complex.ofRealCLM.contDiff.contDiffAt.comp x
        ((hsqrt.contDiffAt (isOpen_PSet.mem_nhds hx)).inv hsr)).contDiffWithinAt
    refine (hnum.mul hinv).congr (fun x _ => ?_)
    simp [lRaw, div_eq_mul_inv]
  · intro x hx
    have h1 := ((hlog.contDiffAt (isOpen_PSet.mem_nhds hx)).div_const 2)
    exact (Complex.ofRealCLM.contDiff.contDiffAt.comp x h1).contDiffWithinAt
  · exact (Complex.ofRealCLM.contDiff.comp (contDiff_evalR 2)).contDiffOn
  · exact (Complex.ofRealCLM.contDiff.comp (contDiff_evalR 3)).contDiffOn

lemma continuous_lFun : Continuous lFun :=
  Continuous.subtype_mk (contDiffOn_lRaw.continuousOn.comp_continuous continuous_subtype_val (fun x => x.2)) _

lemma isEmbedding_lFun : Topology.IsEmbedding lFun := by
  refine ⟨Topology.isInducing_iff_nhds.mpr fun x => le_antisymm
    (Filter.tendsto_iff_comap.mp continuous_lFun.continuousAt) ?_, ?_⟩
  · intro s hs
    rw [mem_nhds_iff] at hs
    rcases hs with ⟨t, hts, ht_open, hxt⟩
    rcases isOpen_induced_iff.mp ht_open with ⟨U, hUo, rfl⟩
    have hpre : lInv ⁻¹' U ∈ 𝓝 (lFun x) := by
      have hca : ContinuousAt lInv (lFun x) := continuous_lInv.continuousAt
      unfold ContinuousAt at hca
      rw [lInv_lFun] at hca
      exact hca (hUo.mem_nhds hxt)
    exact Filter.mem_comap.mpr ⟨lInv ⁻¹' U, hpre, fun y hy => by
      change lInv (lFun y) ∈ U at hy
      rw [lInv_lFun] at hy
      exact hts hy⟩
  · intro x1 x2 hfx
    apply Subtype.ext
    ext i
    have := congrFun (congrArg lInv hfx) i
    simpa [lInv_lFun] using this

def lDeriv (x : E ℝ 4) : E ℝ 4 →L[ℝ] E ℂ 4 :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v : E ℝ 4 =>
        ![(alpha x v : ℂ) * Complex.I * lRaw x 0,
          (beta x v : ℂ),
          (v 2 : ℂ),
          (v 3 : ℂ)]
      map_add' := fun v1 v2 => by
        ext i
        simp only [alpha, beta, Pi.add_apply]
        fin_cases i <;> push_cast <;> ring
      map_smul' := fun c v => by
        ext i
        simp only [alpha, beta, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Complex.real_smul]
        fin_cases i <;> push_cast <;> ring }

lemma hasFDerivAt_lRaw {x : E ℝ 4} (hx : x ∈ PSet) :
    HasFDerivAt lRaw (lDeriv x) x := by
  have hpos : 0 < x 0 ^ 2 + x 1 ^ 2 := lt_of_le_of_ne (by positivity) (Ne.symm hx)
  set R := x 0 ^ 2 + x 1 ^ 2
  set r := Real.sqrt R
  have hrpos : 0 < r := Real.sqrt_pos.mpr hpos
  have hr2 : r ^ 2 = R := Real.sq_sqrt hpos.le
  rw [hasFDerivAt_pi']
  intro i
  have hf0 : HasFDerivAt (fun y : E ℝ 4 => y 0)
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 0) x :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 0).hasFDerivAt
  have hf1 : HasFDerivAt (fun y : E ℝ 4 => y 1)
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 1) x :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 1).hasFDerivAt
  have hf2 : HasFDerivAt (fun y : E ℝ 4 => y 2)
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 2) x :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 2).hasFDerivAt
  have hf3 : HasFDerivAt (fun y : E ℝ 4 => y 3)
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 3) x :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 3).hasFDerivAt
  have hR : HasFDerivAt (fun y : E ℝ 4 => y 0 ^ 2 + y 1 ^ 2)
      ((2 * x 0) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 0 +
        (2 * x 1) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 1) x := by
    refine (hf0.pow 2).add (hf1.pow 2) |>.congr_fderiv ?_
    ext v; simp [nsmul_eq_mul]
  fin_cases i <;> dsimp
  · have hr_deriv : HasFDerivAt (fun y : E ℝ 4 => Real.sqrt (y 0 ^ 2 + y 1 ^ 2))
        ((1 / (2 * r)) • ((2 * x 0) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 0 +
          (2 * x 1) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 1)) x :=
      (hR.sqrt hx).congr_fderiv (by ext v; simp [r]; ring)
    have hnum : HasFDerivAt (fun y : E ℝ 4 => (y 0 : ℂ) + Complex.I * (y 1 : ℂ))
        (Complex.ofRealCLM.comp (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 0) +
          Complex.I • Complex.ofRealCLM.comp
            (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 1)) x := by
      have h0c := Complex.ofRealCLM.hasFDerivAt.comp x hf0
      have h1c := Complex.ofRealCLM.hasFDerivAt.comp x hf1
      exact h0c.add (h1c.const_mul Complex.I)
    have hinv := Complex.ofRealCLM.hasFDerivAt.comp x
      ((hasFDerivAt_inv hrpos.ne').comp x hr_deriv)
    have hmul0 := hnum.mul hinv
    have heq : (fun y : E ℝ 4 => lRaw y 0) =
        (fun y : E ℝ 4 => (y 0 : ℂ) + Complex.I * (y 1 : ℂ)) *
          (Complex.ofRealCLM ∘ (fun y : E ℝ 4 => (Real.sqrt (y 0 ^ 2 + y 1 ^ 2))⁻¹)) := by
      ext y; simp [lRaw, div_eq_mul_inv]
    rw [heq]
    refine hmul0.congr_fderiv ?_
    ext v
    simp only [lDeriv, ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
      LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk,
      Matrix.cons_val_zero, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
      Complex.ofRealCLM_apply, smul_eq_mul, lRaw, alpha, Function.comp_apply, Pi.mul_apply,
      neg_mul, mul_neg]
    dsimp [R, r]
    have hR0 : (x 0 : ℂ) ^ 2 + (x 1 : ℂ) ^ 2 ≠ 0 := by exact_mod_cast hx
    have hr0 : (Real.sqrt (x 0 ^ 2 + x 1 ^ 2) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hrpos.ne'
    have hrc : (Real.sqrt (x 0 ^ 2 + x 1 ^ 2) : ℂ) ^ 2 = (x 0 : ℂ) ^ 2 + (x 1 : ℂ) ^ 2 := by
      exact_mod_cast hr2
    push_cast
    field_simp [hR0, hr0]
    ring_nf
    rw [hrc, Complex.I_sq]
    ring
  · have hlog0 := ((hasFDerivAt_id (𝕜 := ℝ) (Real.log R)).const_mul (1 / 2 : ℝ)).comp x (hR.log hx)
    have hlog : HasFDerivAt (fun y : E ℝ 4 => Real.log (y 0 ^ 2 + y 1 ^ 2) / 2)
        (((1 / 2 : ℝ) • ContinuousLinearMap.id ℝ ℝ).comp
          ((R⁻¹ • ((2 * x 0) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 0 +
            (2 * x 1) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 1)))) x :=
      hlog0.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y => by simp [div_eq_inv_mul])
    refine (Complex.ofRealCLM.hasFDerivAt.comp x hlog).congr_fderiv ?_
    ext v
    simp only [lDeriv, ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
      LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk,
      Matrix.cons_val_one, Matrix.cons_val_zero, ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.add_apply, ContinuousLinearMap.id_apply,
      Complex.ofRealCLM_apply, smul_eq_mul, beta]
    dsimp [R]
    push_cast
    ring
  · exact (Complex.ofRealCLM.hasFDerivAt.comp x hf2).congr_fderiv (by ext v; rfl)
  · exact (Complex.ofRealCLM.hasFDerivAt.comp x hf3).congr_fderiv (by ext v; rfl)

def lSlice : Slice S_counter.P S_counter.m AMfd hA where
  f := lFun
  emb := isEmbedding_lFun
  smooth := opens_contMDiff_of_contDiffOn POpens AOpens lFun lRaw (fun _ => rfl) contDiffOn_lRaw
  induced := fun x v w => by
    have hd : mfderiv (I ℝ 4) IR lFun x = lDeriv x.1 :=
      (opens_hasMFDerivAt_of_hasFDerivAt POpens AOpens lFun lRaw x (lDeriv x.1) (fun _ => rfl)
        (hasFDerivAt_lRaw x.2)).mfderiv
    rw [hd]
    change hAFun (lFun x).1 (lDeriv x.1 v) (lDeriv x.1 w) = (mPFun x.1 v w : ℂ)
    simp only [hAFun, lDeriv, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk,
      AddHom.coe_mk, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.cons_val_fin_one, mPFun]
    have hz0 : (lFun x).1 0 ≠ 0 := (lFun x).2
    have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
    calc
      ((alpha x.1 v : ℂ) * Complex.I * lRaw x.1 0) *
          ((alpha x.1 w : ℂ) * Complex.I * lRaw x.1 0) / (lFun x).1 0 ^ 2 +
          (beta x.1 v : ℂ) * (beta x.1 w : ℂ) + (v 2 : ℂ) * (w 2 : ℂ) + (v 3 : ℂ) * (w 3 : ℂ)
        = (alpha x.1 v : ℂ) * (alpha x.1 w : ℂ) * (Complex.I * Complex.I) *
            ((lFun x).1 0 ^ 2 / (lFun x).1 0 ^ 2) +
            (beta x.1 v : ℂ) * (beta x.1 w : ℂ) + (v 2 : ℂ) * (w 2 : ℂ) + (v 3 : ℂ) * (w 3 : ℂ) := by
          change _
          simp only [lFun]
          ring
      _ = -((alpha x.1 v : ℂ) * (alpha x.1 w : ℂ)) +
            (beta x.1 v : ℂ) * (beta x.1 w : ℂ) + (v 2 : ℂ) * (w 2 : ℂ) + (v 3 : ℂ) * (w 3 : ℂ) := by
          rw [hI2, div_self (pow_ne_zero 2 hz0)]
          ring
      _ = ((-(alpha x.1 v * alpha x.1 w) + beta x.1 v * beta x.1 w + v 2 * w 2 + v 3 * w 3 : ℝ) : ℂ) := by
          push_cast; ring

def rRaw (y : E ℝ 4) : E ℂ 4 :=
  ![(Real.exp (y 0) : ℂ), (y 1 : ℂ), (y 2 : ℂ), (y 3 : ℂ)]

lemma rRaw_mem_ASet (y : E ℝ 4) : rRaw y ∈ ASet := by
  change rRaw y 0 ≠ 0
  simp [rRaw, Real.exp_ne_zero]

def rFun (y : QMfd.X) : AMfd.X := ⟨rRaw y, rRaw_mem_ASet y⟩

def rInv (z : AMfd.X) : E ℝ 4 :=
  ![Real.log ‖z.1 0‖, (z.1 1).re, (z.1 2).re, (z.1 3).re]

lemma rInv_rFun (y : QMfd.X) : rInv (rFun y) = y := by
  ext i
  fin_cases i
  · simp [rInv, rFun, rRaw, Real.norm_of_nonneg (Real.exp_pos _).le]
  · simp [rInv, rFun, rRaw]
  · simp [rInv, rFun, rRaw]
  · simp [rInv, rFun, rRaw]

lemma continuous_rInv : Continuous rInv := by
  have hc0 : Continuous (fun z : AMfd.X => z.1 0) := (continuous_apply 0).comp continuous_subtype_val
  have hc1 : Continuous (fun z : AMfd.X => z.1 1) := (continuous_apply 1).comp continuous_subtype_val
  have hc2 : Continuous (fun z : AMfd.X => z.1 2) := (continuous_apply 2).comp continuous_subtype_val
  have hc3 : Continuous (fun z : AMfd.X => z.1 3) := (continuous_apply 3).comp continuous_subtype_val
  have h0 : Continuous (fun z : AMfd.X => Real.log ‖z.1 0‖) := by
    rw [continuous_iff_continuousAt]
    intro z
    have hlog : ContinuousAt Real.log ‖z.1 0‖ :=
      Real.continuousOn_log.continuousAt (isOpen_ne.mem_nhds (norm_ne_zero_iff.mpr z.2))
    have hnorm : ContinuousAt (fun w : AMfd.X => ‖w.1 0‖) z :=
      (continuous_norm.comp hc0).continuousAt
    exact ContinuousAt.comp (f := fun w : AMfd.X => ‖w.1 0‖) (g := Real.log) hlog hnorm
  rw [continuous_pi_iff]
  intro i
  fin_cases i
  · exact h0
  · exact Complex.continuous_re.comp hc1
  · exact Complex.continuous_re.comp hc2
  · exact Complex.continuous_re.comp hc3

lemma contDiff_rRaw : ContDiff ℝ ∞ rRaw := by
  rw [contDiff_pi]
  intro i
  fin_cases i
  · exact Complex.ofRealCLM.contDiff.comp (Real.contDiff_exp.comp (contDiff_evalR 0))
  · exact Complex.ofRealCLM.contDiff.comp (contDiff_evalR 1)
  · exact Complex.ofRealCLM.contDiff.comp (contDiff_evalR 2)
  · exact Complex.ofRealCLM.contDiff.comp (contDiff_evalR 3)

lemma continuous_rFun : Continuous rFun :=
  Continuous.subtype_mk contDiff_rRaw.continuous _

lemma isEmbedding_rFun : Topology.IsEmbedding rFun := by
  refine ⟨Topology.isInducing_iff_nhds.mpr fun y => le_antisymm
    (Filter.tendsto_iff_comap.mp continuous_rFun.continuousAt) ?_, ?_⟩
  · intro s hs
    have hpre : rInv ⁻¹' s ∈ 𝓝 (rFun y) := by
      have hca : ContinuousAt rInv (rFun y) := continuous_rInv.continuousAt
      unfold ContinuousAt at hca
      rw [rInv_rFun] at hca
      exact hca hs
    exact Filter.mem_comap.mpr ⟨rInv ⁻¹' s, hpre, fun z hz => by simpa [rInv_rFun] using hz⟩
  · intro y1 y2 h
    have := congrArg rInv h
    simpa [rInv_rFun] using this

def rDeriv (y : E ℝ 4) : E ℝ 4 →L[ℝ] E ℂ 4 :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v : E ℝ 4 =>
        ![(Real.exp (y 0) * v 0 : ℂ), (v 1 : ℂ), (v 2 : ℂ), (v 3 : ℂ)]
      map_add' := fun v1 v2 => by
        ext i; simp only [Pi.add_apply]; fin_cases i <;> push_cast <;> ring
      map_smul' := fun c v => by
        ext i; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Complex.real_smul]
        fin_cases i <;> push_cast <;> ring }

lemma hasFDerivAt_rRaw (y : E ℝ 4) :
    HasFDerivAt rRaw (rDeriv y) y := by
  rw [hasFDerivAt_pi']
  intro i
  have hf0 : HasFDerivAt (fun u : E ℝ 4 => u 0)
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 0) y :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 0).hasFDerivAt
  have hf1 : HasFDerivAt (fun u : E ℝ 4 => u 1)
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 1) y :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 1).hasFDerivAt
  have hf2 : HasFDerivAt (fun u : E ℝ 4 => u 2)
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 2) y :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 2).hasFDerivAt
  have hf3 : HasFDerivAt (fun u : E ℝ 4 => u 3)
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 3) y :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 3).hasFDerivAt
  fin_cases i <;> dsimp
  · refine (Complex.ofRealCLM.hasFDerivAt.comp y (hf0.exp)).congr_fderiv ?_
    ext v
    simp [rDeriv, Complex.ofRealCLM_apply, Complex.ofReal_mul]
  · exact (Complex.ofRealCLM.hasFDerivAt.comp y hf1).congr_fderiv (by ext v; rfl)
  · exact (Complex.ofRealCLM.hasFDerivAt.comp y hf2).congr_fderiv (by ext v; rfl)
  · exact (Complex.ofRealCLM.hasFDerivAt.comp y hf3).congr_fderiv (by ext v; rfl)

def rSlice : Slice QMfd mQ AMfd hA where
  f := rFun
  emb := isEmbedding_rFun
  smooth := by
    rw [← ContMDiff.subtypeVal_comp_iff AOpens rFun]
    exact contDiff_rRaw.contMDiff
  induced := fun y v w => by
    have hd : mfderiv (I ℝ 4) IR rFun y = rDeriv y :=
      (opens_hasMFDerivAt_from_vec AOpens rFun rRaw y (rDeriv y) (fun _ => rfl)
        (hasFDerivAt_rRaw y)).mfderiv
    rw [hd]
    change hAFun (rFun y).1 (rDeriv y v) (rDeriv y w) = (mQFun v w : ℂ)
    simp only [hAFun, rDeriv, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk,
      AddHom.coe_mk, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.cons_val_fin_one, rFun, rRaw, mQFun]
    have hexp : (Real.exp (y 0) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.exp_ne_zero _)
    calc
      (Real.exp (y 0) : ℂ) * (v 0 : ℂ) * ((Real.exp (y 0) : ℂ) * (w 0 : ℂ)) /
          (Real.exp (y 0) : ℂ) ^ 2 +
          (v 1 : ℂ) * (w 1 : ℂ) + (v 2 : ℂ) * (w 2 : ℂ) + (v 3 : ℂ) * (w 3 : ℂ)
        = (v 0 : ℂ) * (w 0 : ℂ) * ((Real.exp (y 0) : ℂ) ^ 2 / (Real.exp (y 0) : ℂ) ^ 2) +
            (v 1 : ℂ) * (w 1 : ℂ) + (v 2 : ℂ) * (w 2 : ℂ) + (v 3 : ℂ) * (w 3 : ℂ) := by ring
      _ = ((v 0 * w 0 + v 1 * w 1 + v 2 * w 2 + v 3 * w 3 : ℝ) : ℂ) := by
          rw [div_self (pow_ne_zero 2 hexp)]
          push_cast; ring

def wickB : WickPair S_counter where
  A := AMfd
  realSmoothA := inferInstance
  h := hA
  Q := QMfd
  mQ := mQ
  pos := mQ_pos
  l := lSlice
  r := rSlice

def lDerivP : E ℝ 4 →L[ℝ] E ℂ 4 :=
  LinearMap.toContinuousLinearMap
    { toFun := fun u : E ℝ 4 =>
        ![(u 1 : ℂ) * Complex.I, (u 0 : ℂ), (u 2 : ℂ), (u 3 : ℂ)]
      map_add' := fun u1 u2 => by
        ext i; fin_cases i <;> simp; ring
      map_smul' := fun c u => by
        ext i; fin_cases i <;> simp [Complex.real_smul]; ring }

def rDerivQ : E ℝ 4 →L[ℝ] E ℂ 4 :=
  LinearMap.toContinuousLinearMap
    { toFun := fun u : E ℝ 4 => ![(u 0 : ℂ), (u 1 : ℂ), (u 2 : ℂ), (u 3 : ℂ)]
      map_add' := fun u1 u2 => by ext i; fin_cases i <;> simp
      map_smul' := fun c u => by ext i; fin_cases i <;> simp [Complex.real_smul] }

def sConj : E ℂ 4 →ₗ[ℝ] E ℂ 4 :=
  { toFun := fun z => ![-star (z 0), star (z 1), star (z 2), star (z 3)]
    map_add' := fun z1 z2 => by ext i; fin_cases i <;> simp [add_comm]
    map_smul' := fun c z => by ext i; fin_cases i <;> simp [Complex.real_smul] }

def tConj : E ℂ 4 →ₗ[ℝ] E ℂ 4 :=
  { toFun := fun z => ![star (z 0), star (z 1), star (z 2), star (z 3)]
    map_add' := fun z1 z2 => by ext i; fin_cases i <;> simp
    map_smul' := fun c z => by ext i; fin_cases i <;> simp [Complex.real_smul] }

lemma standardWick_wickB : StandardWickRotation wickB := by
  let p : S_counter.P.X := ⟨![1, 0, 0, 0], by change (![1, 0, 0, 0] : E ℝ 4) ∈ PSet; norm_num [PSet]⟩
  let q : QMfd.X := 0
  refine ⟨p, q, ?_, ?_⟩
  · apply Subtype.ext
    ext i
    dsimp [p, q]
    fin_cases i
    · simp [wickB, lSlice, lFun, lRaw, rSlice, rFun, rRaw]
      have hq0 : (0 : E ℝ 4) 0 = 0 := rfl
      rw [hq0, Complex.ofReal_zero, Complex.exp_zero]
    · simp [wickB, lSlice, lFun, lRaw, rSlice, rFun, rRaw]; rfl
    · simp [wickB, lSlice, lFun, lRaw, rSlice, rFun, rRaw]; rfl
    · simp [wickB, lSlice, lFun, lRaw, rSlice, rFun, rRaw]; rfl
  · refine ⟨sConj, tConj, ?_, ?_, ?_⟩
    · refine ⟨?_, ?_, ?_⟩
      · intro z; ext i; fin_cases i <;> simp [sConj]
      · intro z; ext i; fin_cases i <;> simp [sConj, Complex.conj_I]
      · intro z
        have hdl : ∀ u : E ℝ 4, (mfderiv (I ℝ 4) IR wickB.l.f p u : E ℂ 4) = lDerivP u := by
          intro u
          have h0 := (opens_hasMFDerivAt_of_hasFDerivAt POpens AOpens lFun lRaw p (lDeriv p.1)
            (fun _ => rfl) (hasFDerivAt_lRaw p.2)).mfderiv
          have h0u := congrArg (fun L => L u) h0
          change (mfderiv (I ℝ 4) IR wickB.l.f p u : E ℂ 4) = lDeriv p.1 u at h0u
          have h1 : (fun i => (mfderiv (I ℝ 4) IR wickB.l.f p u : E ℂ 4) i) = lDerivP u := by
            ext i
            rw [h0u]
            fin_cases i <;> simp [lDeriv, lDerivP, p, alpha, beta, lRaw]
          exact h1
        have hrange : Set.range (mfderiv (I ℝ 4) IR wickB.l.f p) = Set.range lDerivP := by
          ext w
          constructor
          · rintro ⟨u, rfl⟩; exact ⟨u, (hdl u).symm⟩
          · rintro ⟨u, rfl⟩; exact ⟨u, hdl u⟩
        change sConj z = z ↔ z ∈ Set.range (mfderiv (I ℝ 4) IR wickB.l.f p)
        rw [hrange]
        constructor
        · intro hsz
          refine ⟨![(z 1).re, (z 0).im, (z 2).re, (z 3).re], ?_⟩
          have h0 := congrFun hsz 0
          have h1 := congrFun hsz 1
          have h2 := congrFun hsz 2
          have h3 := congrFun hsz 3
          simp only [sConj, LinearMap.coe_mk, AddHom.coe_mk, Matrix.cons_val_zero,
            Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
            Matrix.cons_val_fin_one, Complex.star_def] at h0 h1 h2 h3
          ext i
          fin_cases i
          · apply Complex.ext
            · have := congrArg Complex.re h0; simp at this; simp [lDerivP]; linarith
            · simp [lDerivP]
          · apply Complex.ext
            · simp [lDerivP]
            · have := congrArg Complex.im h1; simp at this; simp [lDerivP]; linarith
          · apply Complex.ext
            · simp [lDerivP]
            · have := congrArg Complex.im h2; simp at this; simp [lDerivP]; linarith
          · apply Complex.ext
            · simp [lDerivP]
            · have := congrArg Complex.im h3; simp at this; simp [lDerivP]; linarith
        · rintro ⟨u, rfl⟩
          ext i
          fin_cases i <;> simp [sConj, lDerivP, Complex.star_def]
    · refine ⟨?_, ?_, ?_⟩
      · intro z; ext i; fin_cases i <;> simp [tConj]
      · intro z; ext i; fin_cases i <;> simp [tConj, Complex.conj_I]
      · intro z
        have hdr : ∀ u : E ℝ 4, (mfderiv (I ℝ 4) IR wickB.r.f q u : E ℂ 4) = rDerivQ u := by
          intro u
          have h0 := (opens_hasMFDerivAt_from_vec AOpens rFun rRaw q (rDeriv q)
            (fun _ => rfl) (hasFDerivAt_rRaw q)).mfderiv
          have h0u := congrArg (fun L => L u) h0
          change (mfderiv (I ℝ 4) IR wickB.r.f q u : E ℂ 4) = rDeriv q u at h0u
          have h1 : (fun i => (mfderiv (I ℝ 4) IR wickB.r.f q u : E ℂ 4) i) = rDerivQ u := by
            ext i
            rw [h0u]
            have hq0 : q 0 = 0 := rfl
            fin_cases i
            · simp [rDeriv, rDerivQ, hq0]
            · simp [rDeriv, rDerivQ]
            · simp [rDeriv, rDerivQ]
            · simp [rDeriv, rDerivQ]
          exact h1
        have hrange : Set.range (mfderiv (I ℝ 4) IR wickB.r.f q) = Set.range rDerivQ := by
          ext w
          constructor
          · rintro ⟨u, rfl⟩; exact ⟨u, (hdr u).symm⟩
          · rintro ⟨u, rfl⟩; exact ⟨u, hdr u⟩
        change tConj z = z ↔ z ∈ Set.range (mfderiv (I ℝ 4) IR wickB.r.f q)
        rw [hrange]
        constructor
        · intro htz
          refine ⟨![(z 0).re, (z 1).re, (z 2).re, (z 3).re], ?_⟩
          have h0 := congrFun htz 0
          have h1 := congrFun htz 1
          have h2 := congrFun htz 2
          have h3 := congrFun htz 3
          simp only [tConj, LinearMap.coe_mk, AddHom.coe_mk, Matrix.cons_val_zero,
            Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
            Matrix.cons_val_fin_one, Complex.star_def] at h0 h1 h2 h3
          ext i
          fin_cases i
          · apply Complex.ext
            · simp [rDerivQ]
            · have := congrArg Complex.im h0; simp at this; simp [rDerivQ]; linarith
          · apply Complex.ext
            · simp [rDerivQ]
            · have := congrArg Complex.im h1; simp at this; simp [rDerivQ]; linarith
          · apply Complex.ext
            · simp [rDerivQ]
            · have := congrArg Complex.im h2; simp at this; simp [rDerivQ]; linarith
          · apply Complex.ext
            · simp [rDerivQ]
            · have := congrArg Complex.im h3; simp at this; simp [rDerivQ]; linarith
        · rintro ⟨u, rfl⟩
          ext i
          fin_cases i <;> simp [tConj, rDerivQ, Complex.star_def]
    · intro z
      ext i
      fin_cases i
      · change -star (star (z 0)) = star (-star (z 0)); simp
      · change star (star (z 1)) = star (star (z 1)); rfl
      · change star (star (z 2)) = star (star (z 2)); rfl
      · change star (star (z 3)) = star (star (z 3)); rfl

/-! ### Failure of strong causality in S_counter -/

def rotVec (θ : ℝ) (x : E ℝ 4) : E ℝ 4 :=
  ![x 0 * Real.cos θ - x 1 * Real.sin θ,
    x 0 * Real.sin θ + x 1 * Real.cos θ,
    x 2,
    x 3]

lemma rotVec_mem_PSet (θ : ℝ) {x : E ℝ 4} (hx : x ∈ PSet) : rotVec θ x ∈ PSet := by
  change rotVec θ x 0 ^ 2 + rotVec θ x 1 ^ 2 ≠ 0
  have hsq : rotVec θ x 0 ^ 2 + rotVec θ x 1 ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
    simp only [rotVec, Matrix.cons_val_zero, Matrix.cons_val_one]
    have hcs : Real.cos θ ^ 2 + Real.sin θ ^ 2 = 1 := Real.cos_sq_add_sin_sq θ
    linear_combination (x 0 ^ 2 + x 1 ^ 2) * hcs
  rw [hsq]
  exact hx

lemma rot_chronoBefore (θ0 : ℝ) (c : ℝ → S_counter.P.X)
    (hc : ContMDiff 𝓘(ℝ, ℝ) (I ℝ 4) ∞ c)
    (hft : ∀ s ∈ Set.Icc (0 : ℝ) 1, futureTimelike S_counter c s) :
    let c' : ℝ → S_counter.P.X := fun s =>
      ⟨rotVec (θ0 + Real.pi * s) (c s).1, rotVec_mem_PSet _ (c s).2⟩
    ContMDiff 𝓘(ℝ, ℝ) (I ℝ 4) ∞ c' ∧
      ∀ s ∈ Set.Icc (0 : ℝ) 1, futureTimelike S_counter c' s := by
  intro c'
  have hc_val : ContDiff ℝ ∞ (fun s : ℝ => (c s).1) := by
    rw [contDiff_iff_contDiffAt]
    intro s
    have h1 := ((contMDiff_subtype_val (I := I ℝ 4) (U := POpens) (c s)).comp s (hc s))
    exact h1.contDiffAt
  have hc'_val : ContDiff ℝ ∞ (fun s : ℝ => (c' s).1) := by
    rw [contDiff_pi]
    intro i
    have h0 : ContDiff ℝ ∞ (fun s : ℝ => (c s).1 0) := (contDiff_evalR 0).comp hc_val
    have h1 : ContDiff ℝ ∞ (fun s : ℝ => (c s).1 1) := (contDiff_evalR 1).comp hc_val
    have h2 : ContDiff ℝ ∞ (fun s : ℝ => (c s).1 2) := (contDiff_evalR 2).comp hc_val
    have h3 : ContDiff ℝ ∞ (fun s : ℝ => (c s).1 3) := (contDiff_evalR 3).comp hc_val
    have hθ : ContDiff ℝ ∞ (fun s : ℝ => θ0 + Real.pi * s) :=
      contDiff_const.add (contDiff_const.mul contDiff_id)
    fin_cases i
    · exact (h0.mul (Real.contDiff_cos.comp hθ)).sub (h1.mul (Real.contDiff_sin.comp hθ))
    · exact (h0.mul (Real.contDiff_sin.comp hθ)).add (h1.mul (Real.contDiff_cos.comp hθ))
    · exact h2
    · exact h3
  have hc'_mdiff : ContMDiff 𝓘(ℝ, ℝ) (I ℝ 4) ∞ c' :=
    (ContMDiff.subtypeVal_comp_iff POpens (fun s => (c' s : POpens))).mp hc'_val.contMDiff
  refine ⟨hc'_mdiff, fun s hs => ?_⟩
  have hft_s := hft s hs
  dsimp only [futureTimelike] at hft_s ⊢
  have hv_eq : ∀ (f : ℝ → S_counter.P.X), ContMDiff 𝓘(ℝ, ℝ) (I ℝ 4) ∞ f →
      (mfderiv 𝓘(ℝ, ℝ) (I ℝ 4) f s 1 : E ℝ 4) = deriv (fun t => (f t).1) s := by
    intro f hf
    let d : ℝ →L[ℝ] E ℝ 4 := mfderiv 𝓘(ℝ, ℝ) (I ℝ 4) f s
    have hcomp0 := (opens_hasMFDerivAt_val POpens (f s)).comp s
      ((hf s).mdifferentiableAt (by simp)).hasMFDerivAt
    have hcomp : HasMFDerivAt 𝓘(ℝ, ℝ) (I ℝ 4) (fun t => (f t).1) s d := by
      refine hcomp0.congr_mfderiv ?_
      ext u; rfl
    have hfd : HasFDerivAt (fun t => (f t).1) d s := hasMFDerivAt_iff_hasFDerivAt.mp hcomp
    exact hfd.hasDerivAt.deriv.symm
  set v : E ℝ 4 := mfderiv 𝓘(ℝ, ℝ) (I ℝ 4) c s 1
  set v' : E ℝ 4 := mfderiv 𝓘(ℝ, ℝ) (I ℝ 4) c' s 1
  have hv_deriv : v = deriv (fun t => (c t).1) s := hv_eq c hc
  have hv'_deriv : v' = deriv (fun t => (c' t).1) s := hv_eq c' hc'_mdiff
  have hd_coord : ∀ (f : ℝ → E ℝ 4) (i : Fin 4), DifferentiableAt ℝ f s →
      (deriv f s) i = deriv (fun t => f t i) s := by
    intro f i hfd
    have hfd' : HasFDerivAt (fun t => f t i)
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) i).comp (fderiv ℝ f s)) s :=
      HasFDerivAt.comp s
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) i).hasFDerivAt
        hfd.hasFDerivAt
    have h1 := hfd'.hasDerivAt.deriv
    have h2 := hfd.hasFDerivAt.hasDerivAt.deriv
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply] at h1
    rw [h1, h2]
  have hdiff_c : DifferentiableAt ℝ (fun t => (c t).1) s := hc_val.differentiable (by simp) s
  have hdiff_c' : DifferentiableAt ℝ (fun t => (c' t).1) s := hc'_val.differentiable (by simp) s
  have hθ_d : HasDerivAt (fun t : ℝ => θ0 + Real.pi * t) Real.pi s :=
    ((hasDerivAt_const s θ0).add ((hasDerivAt_id s).const_mul Real.pi)).congr_deriv (by simp)
  have hcos_d : HasDerivAt (fun t : ℝ => Real.cos (θ0 + Real.pi * t))
      (-Real.sin (θ0 + Real.pi * s) * Real.pi) s :=
    (Real.hasDerivAt_cos _).comp s hθ_d
  have hsin_d : HasDerivAt (fun t : ℝ => Real.sin (θ0 + Real.pi * t))
      (Real.cos (θ0 + Real.pi * s) * Real.pi) s :=
    (Real.hasDerivAt_sin _).comp s hθ_d
  have hcoord_d : ∀ i : Fin 4, HasDerivAt (fun t : ℝ => (c t).1 i) (v i) s := by
    intro i
    have hdi : DifferentiableAt ℝ (fun t : ℝ => (c t).1 i) s :=
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) i).differentiableAt.comp s hdiff_c)
    have hdv : deriv (fun t : ℝ => (c t).1 i) s = v i := by
      rw [← hd_coord _ i hdiff_c, ← hv_deriv]
    rw [← hdv]
    exact hdi.hasDerivAt
  have hv'0 : v' 0 = v 0 * Real.cos (θ0 + Real.pi * s) - (c s).1 0 * Real.sin (θ0 + Real.pi * s) * Real.pi -
      (v 1 * Real.sin (θ0 + Real.pi * s) + (c s).1 1 * Real.cos (θ0 + Real.pi * s) * Real.pi) := by
    have hprod := ((hcoord_d 0).mul hcos_d).sub ((hcoord_d 1).mul hsin_d)
    change HasDerivAt (fun t : ℝ => (c' t).1 0) _ s at hprod
    rw [hv'_deriv, hd_coord _ 0 hdiff_c', hprod.deriv]
    ring
  have hv'1 : v' 1 = v 0 * Real.sin (θ0 + Real.pi * s) + (c s).1 0 * Real.cos (θ0 + Real.pi * s) * Real.pi +
      (v 1 * Real.cos (θ0 + Real.pi * s) - (c s).1 1 * Real.sin (θ0 + Real.pi * s) * Real.pi) := by
    have hprod := ((hcoord_d 0).mul hsin_d).add ((hcoord_d 1).mul hcos_d)
    change HasDerivAt (fun t : ℝ => (c' t).1 1) _ s at hprod
    rw [hv'_deriv, hd_coord _ 1 hdiff_c', hprod.deriv]
    ring
  have hv'2 : v' 2 = v 2 := by
    have hd2 := hcoord_d 2
    change HasDerivAt (fun t : ℝ => (c' t).1 2) (v 2) s at hd2
    rw [hv'_deriv, hd_coord _ 2 hdiff_c', hd2.deriv]
  have hv'3 : v' 3 = v 3 := by
    have hd3 := hcoord_d 3
    change HasDerivAt (fun t : ℝ => (c' t).1 3) (v 3) s at hd3
    rw [hv'_deriv, hd_coord _ 3 hdiff_c', hd3.deriv]
  have hcs : Real.cos (θ0 + Real.pi * s) ^ 2 + Real.sin (θ0 + Real.pi * s) ^ 2 = 1 :=
    Real.cos_sq_add_sin_sq _
  have hx : (c s).1 0 ^ 2 + (c s).1 1 ^ 2 ≠ 0 := (c s).2
  have hx' : (c' s).1 0 ^ 2 + (c' s).1 1 ^ 2 = (c s).1 0 ^ 2 + (c s).1 1 ^ 2 := by
    simp only [c', rotVec, Matrix.cons_val_zero, Matrix.cons_val_one]
    linear_combination ((c s).1 0 ^ 2 + (c s).1 1 ^ 2) * hcs
  have hα' : alpha (c' s).1 v' = alpha (c s).1 v + Real.pi := by
    simp only [alpha]
    rw [hx']
    simp only [c', rotVec, Matrix.cons_val_zero, Matrix.cons_val_one, hv'0, hv'1]
    field_simp [hx]
    linear_combination (Real.pi * ((c s).1 0 ^ 2 + (c s).1 1 ^ 2) +
      ((c s).1 0 * v 1 - (c s).1 1 * v 0)) * hcs
  have hβ' : beta (c' s).1 v' = beta (c s).1 v := by
    simp only [beta]
    rw [hx']
    simp only [c', rotVec, Matrix.cons_val_zero, Matrix.cons_val_one, hv'0, hv'1]
    field_simp [hx]
    linear_combination ((c s).1 0 * v 0 + (c s).1 1 * v 1) * hcs
  have hT_s : S_counter.m.g (c s) (S_counter.T (c s)) v = -alpha (c s).1 v := by
    change mPFun (c s).1 (TVec (c s)) v = -alpha (c s).1 v
    have hαT := alpha_TVec (c s)
    have hβT := beta_TVec (c s)
    simp only [mPFun, hαT, hβT]
    simp [TVec]
  have hT_s' : S_counter.m.g (c' s) (S_counter.T (c' s)) v' = -alpha (c' s).1 v' := by
    change mPFun (c' s).1 (TVec (c' s)) v' = -alpha (c' s).1 v'
    have hαT := alpha_TVec (c' s)
    have hβT := beta_TVec (c' s)
    simp only [mPFun, hαT, hβT]
    simp [TVec]
  have hα_pos : 0 < alpha (c s).1 v := by linarith [hft_s.2]
  have hpi : 0 < Real.pi := Real.pi_pos
  have hg_s : S_counter.m.g (c s) v v = -(alpha (c s).1 v ^ 2) + beta (c s).1 v ^ 2 + v 2 ^ 2 + v 3 ^ 2 := by
    change mPFun (c s).1 v v = _; simp only [mPFun]; ring
  have hg_s' : S_counter.m.g (c' s) v' v' = -(alpha (c' s).1 v' ^ 2) + beta (c' s).1 v' ^ 2 + v' 2 ^ 2 + v' 3 ^ 2 := by
    change mPFun (c' s).1 v' v' = _; simp only [mPFun]; ring
  constructor
  · rw [hg_s', hα', hβ', hv'2, hv'3]
    have hdiff_sq : (alpha (c s).1 v + Real.pi) ^ 2 > alpha (c s).1 v ^ 2 := by nlinarith
    linarith [hft_s.1, hg_s]
  · rw [hT_s', hα']
    linarith

lemma not_stronglyCausal_S : ¬ StronglyCausal S_counter := by
  intro hsc
  let p : S_counter.P.X := ⟨![1, 0, 0, 0], by change (![1, 0, 0, 0] : E ℝ 4) ∈ PSet; norm_num [PSet]⟩
  let U : Set S_counter.P.X := {x | 0 < x.1 0}
  have hU_open : IsOpen U :=
    isOpen_lt continuous_const ((continuous_apply 0).comp continuous_subtype_val)
  have hpU : p ∈ U := by change (0 : ℝ) < (![1, 0, 0, 0] : E ℝ 4) 0; norm_num
  obtain ⟨a, b, hap, hpb, hsub⟩ := hsc p U hU_open hpU
  let q0 : S_counter.P.X := ⟨![-1, 0, 0, 0], by change (![-1, 0, 0, 0] : E ℝ 4) ∈ PSet; norm_num [PSet]⟩
  have hq0_not : q0 ∉ U := by change ¬ ((0 : ℝ) < (![-1, 0, 0, 0] : E ℝ 4) 0); norm_num
  have haq : chronoBefore S_counter a q0 := by
    rcases hap with ⟨c1, hc1, hc1_0, hc1_1, hft1⟩
    have hrot := rot_chronoBefore 0 c1 hc1 hft1
    refine ⟨_, hrot.1, ?_, ?_, hrot.2⟩
    · apply Subtype.ext; ext i; fin_cases i <;> simp [rotVec, hc1_0]
    · apply Subtype.ext; ext i; fin_cases i <;> simp [rotVec, hc1_1, p, q0]
  have hqb : chronoBefore S_counter q0 b := by
    rcases hpb with ⟨c2, hc2, hc2_0, hc2_1, hft2⟩
    have hrot := rot_chronoBefore Real.pi c2 hc2 hft2
    refine ⟨_, hrot.1, ?_, ?_, hrot.2⟩
    · apply Subtype.ext; ext i; fin_cases i <;> simp [rotVec, hc2_0, p, q0]
    · apply Subtype.ext; ext i
      have h2pi : Real.pi + Real.pi * 1 = 2 * Real.pi := by ring
      fin_cases i <;> simp [rotVec, hc2_1, h2pi]
  exact hq0_not (hsub ⟨haq, hqb⟩)

end OMA.P_mo_462304

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_462304.main) := by
  intro h
  exact OMA.P_mo_462304.not_stronglyCausal_S
    (h OMA.P_mo_462304.S_counter ⟨OMA.P_mo_462304.wickB, OMA.P_mo_462304.standardWick_wickB⟩)
