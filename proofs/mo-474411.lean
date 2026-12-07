import OMAStatements.S_mo_474411
import Mathlib

namespace IeAux
open MeasureTheory Set

theorem G_deriv (g : ℝ → ℝ) (hg : Continuous g) (t : ℝ) :
    HasDerivAt (fun u => ∫ s in (0 : ℝ)..u, g s) (g t) t :=
  (hg.integral_hasStrictDerivAt 0 t).hasDerivAt

theorem G_cont (g : ℝ → ℝ) (hg : Continuous g) :
    Continuous (fun u => ∫ s in (0 : ℝ)..u, g s) :=
  continuous_iff_continuousAt.2 fun t => (G_deriv g hg t).continuousAt

theorem phi (g : ℝ → ℝ) (hg : Continuous g) (t : ℝ) :
    ∫ s in (0 : ℝ)..t, (s * g s + ∫ r in (0 : ℝ)..s, g r) = t * ∫ s in (0 : ℝ)..t, g s := by
  have hd : ∀ s ∈ uIcc (0 : ℝ) t, HasDerivAt (fun u => u * ∫ r in (0 : ℝ)..u, g r)
      (s * g s + ∫ r in (0 : ℝ)..s, g r) s := by
    intro s _
    exact ((hasDerivAt_id s).mul (G_deriv g hg s)).congr_deriv (by simp only [id, one_mul]; ring)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd]
  · simp
  · exact ((continuous_id.mul hg).add (G_cont g hg)).intervalIntegrable _ _

end IeAux

open MeasureTheory Set in
theorem OMA.solution : type_of% @OMA.S_mo_474411.main := by
  intro g x hg
  have hGc := IeAux.G_cont g hg
  constructor
  · rintro ⟨hxc, ⟨M, hM⟩, heq⟩
    have hint : IntegrableOn x (Ioc 0 1) := by
      refine IntegrableOn.of_bound (by simp) (hxc.aestronglyMeasurable measurableSet_Ioc) M ?_
      rw [ae_restrict_iff' measurableSet_Ioc]
      exact Filter.Eventually.of_forall fun t ht => by rw [Real.norm_eq_abs]; exact hM t ht
    have hintIcc : IntegrableOn x (Icc 0 1) := (integrableOn_Icc_iff_integrableOn_Ioc (f := x) (a := 0) (b := 1) (μ := volume)).2 hint
    have hXc : ContinuousOn (fun u => ∫ s in (0 : ℝ)..u, x s) (Icc 0 1) := by
      have := intervalIntegral.continuousOn_primitive_interval (μ := volume) (a := 0) (b := 1)
        (f := x) (by rw [uIcc_of_le zero_le_one]; exact hintIcc)
      rwa [uIcc_of_le zero_le_one] at this
    have hXd : ∀ s ∈ Ioo (0 : ℝ) 1, HasDerivAt (fun u => ∫ r in (0 : ℝ)..u, x r) (x s) s := by
      intro s hs
      apply intervalIntegral.integral_hasDerivAt_right
      · exact (hintIcc.mono_set (uIcc_subset_Icc ⟨le_refl 0, zero_le_one⟩
          ⟨hs.1.le, hs.2.le⟩)).intervalIntegrable
      · exact (hxc.mono Ioo_subset_Ioc_self).stronglyMeasurableAtFilter isOpen_Ioo s hs
      · exact hxc.continuousAt (Ioc_mem_nhds hs.1 hs.2)
    have hid : ∀ t ∈ Ioc (0 : ℝ) 1, x t - t * g t - (∫ s in (0 : ℝ)..t, g s) =
        ((∫ s in (0 : ℝ)..t, x s) - t * ∫ s in (0 : ℝ)..t, g s) / t := by
      intro t ht
      have ht0 : t ≠ 0 := ht.1.ne'
      have h := heq t ht
      have hXt : (∫ s in (0 : ℝ)..t, x s) / t = x t - t * g t := by linarith
      have hX : (∫ s in (0 : ℝ)..t, x s) = (x t - t * g t) * t := by
        rw [← hXt]; field_simp
      rw [eq_div_iff ht0, hX]
      ring
    have hW : ∀ s ∈ Ioo (0 : ℝ) 1, HasDerivAt
        (fun u => ((∫ r in (0 : ℝ)..u, x r) - u * ∫ r in (0 : ℝ)..u, g r) / u) 0 s := by
      intro s hs
      have hs0 : s ≠ 0 := hs.1.ne'
      have hZ := (hXd s hs).sub ((hasDerivAt_id s).mul (IeAux.G_deriv g hg s))
      have hq := hZ.div (hasDerivAt_id s) hs0
      refine hq.congr_deriv ?_
      have e := hid s ⟨hs.1, hs.2.le⟩
      simp only [Pi.sub_apply, Pi.mul_apply, id, one_mul, mul_one]
      have e2 : (∫ r in (0 : ℝ)..s, x r) - s * (∫ r in (0 : ℝ)..s, g r) =
          (x s - s * g s - ∫ r in (0 : ℝ)..s, g r) * s := by
        rw [e]; field_simp
      rw [e2]
      ring
    refine ⟨((∫ r in (0 : ℝ)..1, x r) - 1 * ∫ r in (0 : ℝ)..1, g r) / 1, fun t ht => ?_⟩
    have hconst := constant_of_has_deriv_right_zero
      (f := fun u => ((∫ r in (0 : ℝ)..u, x r) - u * ∫ r in (0 : ℝ)..u, g r) / u)
      (a := t) (b := 1) ?_ ?_ 1 ⟨ht.2, le_refl 1⟩
    · have e := hid t ht
      rw [hconst, ← e]
      ring
    · apply ContinuousOn.div
      · exact (hXc.mono (Icc_subset_Icc ht.1.le le_rfl)).sub
          (continuous_id.mul hGc).continuousOn
      · exact continuousOn_id
      · intro u hu
        exact (lt_of_lt_of_le ht.1 hu.1).ne'
    · intro s hs
      exact (hW s ⟨lt_of_lt_of_le ht.1 hs.1, hs.2⟩).hasDerivWithinAt
  · rintro ⟨b, hb⟩
    have hrc : Continuous (fun t => t * g t + (∫ s in (0 : ℝ)..t, g s) + b) :=
      ((continuous_id.mul hg).add hGc).add continuous_const
    refine ⟨hrc.continuousOn.congr (fun t ht => hb t ht), ?_, ?_⟩
    · obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
        (hrc.continuousOn (s := Icc (0 : ℝ) 1))
      exact ⟨C, fun t ht => by
        rw [hb t ht, ← Real.norm_eq_abs]; exact hC t (Ioc_subset_Icc_self ht)⟩
    · intro t ht
      have ht0 : t ≠ 0 := ht.1.ne'
      have hI : ∫ s in (0 : ℝ)..t, x s =
          ∫ s in (0 : ℝ)..t, ((s * g s + ∫ r in (0 : ℝ)..s, g r) + b) := by
        apply intervalIntegral.integral_congr_ae
        refine Filter.Eventually.of_forall fun s hs => ?_
        rw [uIoc_of_le ht.1.le] at hs
        rw [hb s ⟨hs.1, hs.2.trans ht.2⟩]
      rw [hI, intervalIntegral.integral_add, IeAux.phi g hg t, intervalIntegral.integral_const,
        hb t ht]
      · simp only [smul_eq_mul, sub_zero]
        field_simp
        ring
      · exact ((continuous_id.mul hg).add hGc).intervalIntegrable _ _
      · exact continuous_const.intervalIntegrable _ _
