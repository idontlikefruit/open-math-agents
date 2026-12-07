import OMAReductions.R_mo_250801_R2
import Mathlib

/-!
# Minkowski 3D short-vector bound for cyclic congruence lattices (`mo-250801.R2.H1`)

Given positive integers `a, b, c` and integers `r, s, t`, consider the open ellipsoid
`S = {v ∈ ℝ³ | a v₀² + b v₁² + c v₂² < a b c / 2}`.
Its Lebesgue volume is `(√2 * π / 3) * a b c > a b c`. Partitioning `ℝ³` into unit cubes
`u + [0, 1)³` (`u ∈ ℤ³`) and translating back to `[0, 1)³`, there exists `w ∈ [0, 1)³` such that
strictly more than `a b c` integer vectors `u ∈ ℤ³` satisfy `w + u ∈ S`. By the pigeonhole
principle applied to the congruence map `u ↦ (u₁ - r u₂ mod a, u₂ - s u₀ mod b, u₀ - t u₁ mod c)`
into `ZMod a × ZMod b × ZMod c` (cardinality `a b c`), two distinct integer vectors `u₁ ≠ u₂`
share the same residue triple. Their difference `v = u₁ - u₂ ∈ ℤ³ \ {0}` satisfies all three
congruences and, by `(x - y)² ≤ 2 x² + 2 y²`, satisfies `a v₀² + b v₁² + c v₂² < 2 a b c`.
-/

namespace Mo250801R2H1Proof

open MeasureTheory ENNReal
open scoped Pointwise

private lemma vol_ball_fin3 (R : ℝ) (hR : 0 < R) :
    volume {y : Fin 3 → ℝ | y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2 < R ^ 2} =
      ENNReal.ofReal ((4 / 3 : ℝ) * Real.pi * R ^ 3) := by
  have hpre :
      {y : Fin 3 → ℝ | y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2 < R ^ 2} =
        (@WithLp.toLp 2 (Fin 3 → ℝ)) ⁻¹' Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) R := by
    ext y
    simp only [Set.mem_setOf_eq, Set.mem_preimage, Metric.mem_ball, dist_zero_right]
    rw [EuclideanSpace.norm_eq]
    have hsum : ∑ i : Fin 3, ‖(WithLp.toLp 2 y) i‖ ^ 2 = y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2 := by
      simp [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs]
    rw [hsum]
    constructor
    · intro h
      have hsq : √(y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2) < √(R ^ 2) :=
        Real.sqrt_lt_sqrt (by positivity) h
      rwa [Real.sqrt_sq hR.le] at hsq
    · intro h
      have hsq : √(y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2) ^ 2 < R ^ 2 :=
        sq_lt_sq' (by linarith [Real.sqrt_nonneg (y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2)]) h
      rwa [Real.sq_sqrt (by positivity)] at hsq
  rw [hpre, (PiLp.volume_preserving_toLp (Fin 3)).measure_preimage
    measurableSet_ball.nullMeasurableSet, EuclideanSpace.volume_ball]
  simp only [Fintype.card_fin, Nat.cast_ofNat]
  have hgamma : Real.Gamma ((3 : ℝ) / 2 + 1) = (3 / 4 : ℝ) * Real.sqrt Real.pi := by
    have h1 : Real.Gamma ((3 : ℝ) / 2 + 1) = (3 / 2 : ℝ) * Real.Gamma (3 / 2) :=
      Real.Gamma_add_one (by norm_num)
    have h2 : Real.Gamma ((3 : ℝ) / 2) = (1 / 2 : ℝ) * Real.Gamma (1 / 2) := by
      have : (3 : ℝ) / 2 = (1 / 2 : ℝ) + 1 := by norm_num
      rw [this, Real.Gamma_add_one (by norm_num)]
    rw [h1, h2, Real.Gamma_one_half_eq]
    ring
  rw [hgamma, ← ENNReal.ofReal_pow hR.le, ← ENNReal.ofReal_mul (pow_nonneg hR.le 3)]
  congr 1
  have hpi : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  have hsq : Real.sqrt Real.pi ^ 2 = Real.pi := Real.sq_sqrt Real.pi_pos.le
  have h3 : Real.sqrt Real.pi ^ 3 = Real.pi * Real.sqrt Real.pi := by
    rw [pow_succ, hsq]
  rw [h3]
  field_simp [hpi.ne']

private lemma vol_ellipsoid_gt (a b c : ℕ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    ((a * b * c : ℕ) : ℝ≥0∞) <
      volume {v : Fin 3 → ℝ |
        (a : ℝ) * v 0 ^ 2 + (b : ℝ) * v 1 ^ 2 + (c : ℝ) * v 2 ^ 2 <
          (a : ℝ) * (b : ℝ) * (c : ℝ) / 2} := by
  have haR : (0 : ℝ) < a := Nat.cast_pos.mpr ha
  have hbR : (0 : ℝ) < b := Nat.cast_pos.mpr hb
  have hcR : (0 : ℝ) < c := Nat.cast_pos.mpr hc
  have hsqa : 0 < Real.sqrt a := Real.sqrt_pos.mpr haR
  have hsqb : 0 < Real.sqrt b := Real.sqrt_pos.mpr hbR
  have hsqc : 0 < Real.sqrt c := Real.sqrt_pos.mpr hcR
  let d : Fin 3 → ℝ := ![Real.sqrt a, Real.sqrt b, Real.sqrt c]
  let dinv : Fin 3 → ℝ := ![(Real.sqrt a)⁻¹, (Real.sqrt b)⁻¹, (Real.sqrt c)⁻¹]
  let T : (Fin 3 → ℝ) ≃ₗ[ℝ] (Fin 3 → ℝ) :=
    LinearEquiv.ofLinear (Matrix.toLin' (Matrix.diagonal d))
      (Matrix.toLin' (Matrix.diagonal dinv))
      (by
        ext i j
        simp only [LinearMap.comp_apply, LinearMap.id_apply, Matrix.toLin'_apply,
          Matrix.mulVec_diagonal, Pi.single_apply, d, dinv]
        fin_cases i <;> fin_cases j <;> simp [mul_inv_cancel₀, hsqa.ne', hsqb.ne', hsqc.ne'])
      (by
        ext i j
        simp only [LinearMap.comp_apply, LinearMap.id_apply, Matrix.toLin'_apply,
          Matrix.mulVec_diagonal, Pi.single_apply, d, dinv]
        fin_cases i <;> fin_cases j <;> simp [inv_mul_cancel₀, hsqa.ne', hsqb.ne', hsqc.ne'])
  let R : ℝ := Real.sqrt ((a : ℝ) * b * c / 2)
  have hR : 0 < R := Real.sqrt_pos.mpr (by positivity)
  have hR2 : R ^ 2 = (a : ℝ) * b * c / 2 := Real.sq_sqrt (by positivity)
  have hpre :
      {v : Fin 3 → ℝ |
        (a : ℝ) * v 0 ^ 2 + (b : ℝ) * v 1 ^ 2 + (c : ℝ) * v 2 ^ 2 <
          (a : ℝ) * b * c / 2} =
        T ⁻¹' {y : Fin 3 → ℝ | y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2 < R ^ 2} := by
    ext v
    simp only [Set.mem_setOf_eq, Set.mem_preimage, hR2, T, LinearEquiv.ofLinear_apply,
      Matrix.toLin'_apply, Matrix.mulVec_diagonal, d, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val]
    rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt haR.le, Real.sq_sqrt hbR.le, Real.sq_sqrt hcR.le]
  rw [hpre, Measure.addHaar_preimage_linearEquiv volume T, vol_ball_fin3 R hR]
  have hdet : LinearMap.det (T.symm : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ)) =
      (Real.sqrt a * Real.sqrt b * Real.sqrt c)⁻¹ := by
    change LinearMap.det (Matrix.toLin' (Matrix.diagonal dinv)) = _
    rw [LinearMap.det_toLin', Matrix.det_diagonal, Fin.prod_univ_three]
    simp [dinv, mul_inv]
    ring
  rw [hdet, abs_of_pos (by positivity : 0 < (Real.sqrt a * Real.sqrt b * Real.sqrt c)⁻¹),
    ← ENNReal.ofReal_mul (by positivity)]
  have hcast : ((a * b * c : ℕ) : ℝ≥0∞) = ENNReal.ofReal ((a : ℝ) * b * c) := by
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity)]
    simp [ENNReal.ofReal_natCast]
  rw [hcast]
  apply ENNReal.ofReal_lt_ofReal_iff (by positivity) |>.mpr
  have hR3 : R ^ 3 = ((a : ℝ) * b * c / 2) * R := by rw [pow_succ', hR2]; ring
  have hsq_prod : Real.sqrt a * Real.sqrt b * Real.sqrt c = Real.sqrt ((a : ℝ) * b * c) := by
    rw [← Real.sqrt_mul haR.le, ← Real.sqrt_mul (by positivity)]
  have hR_eq : R = Real.sqrt ((a : ℝ) * b * c) / Real.sqrt 2 := by
    dsimp [R]; exact Real.sqrt_div (by positivity) 2
  have hval : (Real.sqrt a * Real.sqrt b * Real.sqrt c)⁻¹ *
      ((4 / 3 : ℝ) * Real.pi * R ^ 3) =
      (Real.sqrt 2 * Real.pi / 3) * ((a : ℝ) * b * c) := by
    rw [hR3, hsq_prod, hR_eq]
    have hsq2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    have hsq2_2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hsqabc : Real.sqrt ((a : ℝ) * b * c) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
    field_simp [hsq2, hsqabc]
    nlinarith [hsq2_2]
  rw [hval]
  have hsq2_gt : (7 / 5 : ℝ) < Real.sqrt 2 := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  have hpi_gt : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hcoef : (1 : ℝ) < Real.sqrt 2 * Real.pi / 3 := by nlinarith
  have habc_pos : (0 : ℝ) < (a : ℝ) * b * c := by positivity
  nlinarith

private lemma exists_high_multiplicity_point {S : Set (Fin 3 → ℝ)} (hS : MeasurableSet S)
    (N : ℕ) (hvol : (N : ℝ≥0∞) < volume S) :
    ∃ (w : Fin 3 → ℝ) (T : Finset (Fin 3 → ℤ)),
      N < T.card ∧ ∀ u ∈ T, (fun i => w i + (u i : ℝ)) ∈ S := by
  classical
  let F₀ : Set (Fin 3 → ℝ) := Set.univ.pi fun _ : Fin 3 => Set.Ico (0 : ℝ) 1
  have hF₀_meas : MeasurableSet F₀ :=
    MeasurableSet.univ_pi fun _ => measurableSet_Ico
  have hF₀_vol : volume F₀ = 1 := by
    change Measure.pi (fun _ : Fin 3 => (volume : Measure ℝ)) F₀ = 1
    rw [Measure.pi_pi]
    simp [Real.volume_Ico]
  let shift (u : Fin 3 → ℤ) : Fin 3 → ℝ := fun i => (u i : ℝ)
  have hcover : (⋃ u : Fin 3 → ℤ, shift u +ᵥ F₀) = Set.univ := by
    ext x
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    refine ⟨fun i => ⌊x i⌋, fun i => x i - (⌊x i⌋ : ℝ), ?_, ?_⟩
    · intro i _
      exact ⟨Int.fract_nonneg (x i), Int.fract_lt_one (x i)⟩
    · ext i
      simp [shift, Pi.add_apply]
  have hdisj : Pairwise fun u v : Fin 3 → ℤ => Disjoint (shift u +ᵥ F₀) (shift v +ᵥ F₀) := by
    intro u v huv
    rw [Set.disjoint_left]
    rintro x ⟨w₁, hw₁, rfl⟩ ⟨w₂, hw₂, hxeq⟩
    apply huv
    ext i
    have hi : (u i : ℝ) + w₁ i = (v i : ℝ) + w₂ i := by
      have := congr_fun hxeq i
      simpa [shift, Pi.add_apply] using this.symm
    have h1 := hw₁ i (Set.mem_univ i)
    have h2 := hw₂ i (Set.mem_univ i)
    have hfl1 : ⌊(u i : ℝ) + w₁ i⌋ = u i := by
      rw [Int.floor_intCast_add, Int.floor_eq_zero_iff.mpr h1, add_zero]
    have hfl2 : ⌊(v i : ℝ) + w₂ i⌋ = v i := by
      rw [Int.floor_intCast_add, Int.floor_eq_zero_iff.mpr h2, add_zero]
    rw [← hfl1, hi, hfl2]
  have hS_eq : S = ⋃ u : Fin 3 → ℤ, (S ∩ (shift u +ᵥ F₀)) := by
    rw [← Set.inter_iUnion, hcover, Set.inter_univ]
  have hsum_eq : volume S = ∑' u : Fin 3 → ℤ, volume ((-shift u +ᵥ S) ∩ F₀) := by
    conv_lhs => rw [hS_eq]
    rw [measure_iUnion (hdisj.mono fun u v h => h.mono Set.inter_subset_right Set.inter_subset_right)
      (fun u => hS.inter (hF₀_meas.const_vadd _))]
    congr 1; ext u
    have hrew : (-shift u +ᵥ S) ∩ F₀ = -shift u +ᵥ (S ∩ (shift u +ᵥ F₀)) := by
      rw [Set.vadd_set_inter, neg_vadd_vadd]
    rw [hrew, measure_vadd]
  rw [hsum_eq, ENNReal.tsum_eq_iSup_sum] at hvol
  obtain ⟨U, hU⟩ := lt_iSup_iff.mp hvol
  let g : (Fin 3 → ℝ) → ℝ≥0∞ :=
    fun w => ∑ u ∈ U, Set.indicator ((-shift u +ᵥ S) ∩ F₀) (fun _ => (1 : ℝ≥0∞)) w
  have hint : ∫⁻ w in F₀, g w = ∑ u ∈ U, volume ((-shift u +ᵥ S) ∩ F₀) := by
    dsimp [g]
    rw [lintegral_finsetSum]
    · refine Finset.sum_congr rfl fun u _ => ?_
      have hm : MeasurableSet ((-shift u +ᵥ S) ∩ F₀) := (hS.const_vadd _).inter hF₀_meas
      rw [lintegral_indicator hm, setLIntegral_const, one_mul,
        Measure.restrict_apply hm, Set.inter_assoc, Set.inter_self]
    · intro u _
      exact measurable_const.indicator ((hS.const_vadd _).inter hF₀_meas)
  by_contra hno
  push Not at hno
  have hg_le : ∀ w ∈ F₀, g w ≤ (N : ℝ≥0∞) := by
    intro w hw
    let T := U.filter fun u => (fun i => w i + (u i : ℝ)) ∈ S
    have hT_le : T.card ≤ N := by
      by_contra hlt
      push Not at hlt
      obtain ⟨u, hu, hnot⟩ := hno w T hlt
      exact hnot (Finset.mem_filter.mp hu).2
    have hgw : g w = (T.card : ℝ≥0∞) := by
      dsimp [g]
      have hterm : ∀ u ∈ U, Set.indicator ((-shift u +ᵥ S) ∩ F₀) (fun _ => (1 : ℝ≥0∞)) w =
          if (fun i => w i + (u i : ℝ)) ∈ S then 1 else 0 := by
        intro u _
        by_cases hmem : (fun i => w i + (u i : ℝ)) ∈ S
        · have hmem' : w ∈ (-shift u +ᵥ S) ∩ F₀ := by
            refine ⟨?_, hw⟩
            refine ⟨fun i => w i + (u i : ℝ), hmem, ?_⟩
            ext i; simp [shift]
          simp [Set.indicator_of_mem hmem', hmem]
        · have hmem' : w ∉ (-shift u +ᵥ S) ∩ F₀ := by
            rintro ⟨⟨y, hy, hyw⟩, _⟩
            apply hmem
            have : (fun i => w i + (u i : ℝ)) = y := by
              ext i
              have := congr_fun hyw i
              change -(u i : ℝ) + y i = w i at this
              linarith
            rwa [this]
          simp [Set.indicator_of_notMem hmem', hmem]
      rw [Finset.sum_congr rfl hterm, Finset.sum_boole]
    rw [hgw]
    exact Nat.cast_le.mpr hT_le
  have hle : ∫⁻ w in F₀, g w ≤ (N : ℝ≥0∞) := by
    calc ∫⁻ w in F₀, g w
        ≤ ∫⁻ _ in F₀, (N : ℝ≥0∞) := setLIntegral_mono' hF₀_meas hg_le
      _ = (N : ℝ≥0∞) * volume F₀ := setLIntegral_const F₀ _
      _ = (N : ℝ≥0∞) := by rw [hF₀_vol, mul_one]
  rw [hint] at hle
  exact not_lt_of_ge hle hU

private theorem target_proof : OMA.R_mo_250801_R2.H1 := by
  intro a b c ha hb hc r s t
  haveI : NeZero a := ⟨ha.ne'⟩
  haveI : NeZero b := ⟨hb.ne'⟩
  haveI : NeZero c := ⟨hc.ne'⟩
  let S : Set (Fin 3 → ℝ) :=
    {v : Fin 3 → ℝ |
      (a : ℝ) * v 0 ^ 2 + (b : ℝ) * v 1 ^ 2 + (c : ℝ) * v 2 ^ 2 <
        (a : ℝ) * b * c / 2}
  have hS_open : IsOpen S := by
    have hcont : Continuous (fun v : Fin 3 → ℝ =>
        (a : ℝ) * v 0 ^ 2 + (b : ℝ) * v 1 ^ 2 + (c : ℝ) * v 2 ^ 2) := by
      fun_prop
    exact isOpen_lt hcont continuous_const
  have hvol := vol_ellipsoid_gt a b c ha hb hc
  obtain ⟨w, T, hTcard, hTS⟩ := exists_high_multiplicity_point hS_open.measurableSet (a * b * c) hvol
  let φ : (Fin 3 → ℤ) → ZMod a × ZMod b × ZMod c :=
    fun u => (((u 1 - r * u 2 : ℤ) : ZMod a),
              ((u 2 - s * u 0 : ℤ) : ZMod b),
              ((u 0 - t * u 1 : ℤ) : ZMod c))
  have hcard_cod : Fintype.card (ZMod a × ZMod b × ZMod c) = a * b * c := by
    simp [ZMod.card, mul_assoc]
  have hlt_card : (Finset.univ : Finset (ZMod a × ZMod b × ZMod c)).card < T.card := by
    simpa [Finset.card_univ, hcard_cod] using hTcard
  obtain ⟨u₁, hu₁, u₂, hu₂, hne, hφ⟩ :=
    Finset.exists_ne_map_eq_of_card_lt_of_maps_to (f := φ) hlt_card (fun _ _ => Finset.mem_univ _)
  let x : ℤ := u₁ 0 - u₂ 0
  let y : ℤ := u₁ 1 - u₂ 1
  let z : ℤ := u₁ 2 - u₂ 2
  refine ⟨x, y, z, ?_, ?_, ?_, ?_, ?_⟩
  · by_contra hall
    push Not at hall
    apply hne
    ext i
    fin_cases i
    · exact sub_eq_zero.mp hall.1
    · exact sub_eq_zero.mp hall.2.1
    · exact sub_eq_zero.mp hall.2.2
  · rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    have h1 : ((u₁ 1 - r * u₁ 2 : ℤ) : ZMod a) = ((u₂ 1 - r * u₂ 2 : ℤ) : ZMod a) :=
      congr_arg Prod.fst hφ
    have : ((y - r * z : ℤ) : ZMod a) =
        ((u₁ 1 - r * u₁ 2 : ℤ) : ZMod a) - ((u₂ 1 - r * u₂ 2 : ℤ) : ZMod a) := by
      dsimp [y, z]; push_cast; ring
    rw [this, h1, sub_self]
  · rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    have h2 : ((u₁ 2 - s * u₁ 0 : ℤ) : ZMod b) = ((u₂ 2 - s * u₂ 0 : ℤ) : ZMod b) :=
      congr_arg (fun p => p.2.1) hφ
    have : ((z - s * x : ℤ) : ZMod b) =
        ((u₁ 2 - s * u₁ 0 : ℤ) : ZMod b) - ((u₂ 2 - s * u₂ 0 : ℤ) : ZMod b) := by
      dsimp [z, x]; push_cast; ring
    rw [this, h2, sub_self]
  · rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    have h3 : ((u₁ 0 - t * u₁ 1 : ℤ) : ZMod c) = ((u₂ 0 - t * u₂ 1 : ℤ) : ZMod c) :=
      congr_arg (fun p => p.2.2) hφ
    have : ((x - t * y : ℤ) : ZMod c) =
        ((u₁ 0 - t * u₁ 1 : ℤ) : ZMod c) - ((u₂ 0 - t * u₂ 1 : ℤ) : ZMod c) := by
      dsimp [x, y]; push_cast; ring
    rw [this, h3, sub_self]
  · have hmem1 := hTS u₁ hu₁
    have hmem2 := hTS u₂ hu₂
    simp only [S, Set.mem_setOf_eq] at hmem1 hmem2
    have hreal : (a : ℝ) * (x : ℝ) ^ 2 + (b : ℝ) * (y : ℝ) ^ 2 + (c : ℝ) * (z : ℝ) ^ 2 <
        2 * ((a : ℝ) * b * c) := by
      have ha0 : (0 : ℝ) ≤ a := Nat.cast_nonneg a
      have hb0 : (0 : ℝ) ≤ b := Nat.cast_nonneg b
      have hc0 : (0 : ℝ) ≤ c := Nat.cast_nonneg c
      have hx : (x : ℝ) ^ 2 ≤ 2 * (w 0 + (u₁ 0 : ℝ)) ^ 2 + 2 * (w 0 + (u₂ 0 : ℝ)) ^ 2 := by
        dsimp [x]; push_cast; nlinarith [sq_nonneg ((w 0 + (u₁ 0 : ℝ)) + (w 0 + (u₂ 0 : ℝ)))]
      have hy : (y : ℝ) ^ 2 ≤ 2 * (w 1 + (u₁ 1 : ℝ)) ^ 2 + 2 * (w 1 + (u₂ 1 : ℝ)) ^ 2 := by
        dsimp [y]; push_cast; nlinarith [sq_nonneg ((w 1 + (u₁ 1 : ℝ)) + (w 1 + (u₂ 1 : ℝ)))]
      have hz : (z : ℝ) ^ 2 ≤ 2 * (w 2 + (u₁ 2 : ℝ)) ^ 2 + 2 * (w 2 + (u₂ 2 : ℝ)) ^ 2 := by
        dsimp [z]; push_cast; nlinarith [sq_nonneg ((w 2 + (u₁ 2 : ℝ)) + (w 2 + (u₂ 2 : ℝ)))]
      nlinarith
    exact_mod_cast hreal

end Mo250801R2H1Proof

theorem OMA.solution : OMA.R_mo_250801_R2.H1 :=
  Mo250801R2H1Proof.target_proof
