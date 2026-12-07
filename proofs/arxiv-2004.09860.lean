import OMAStatements.S_arxiv_2004_09860

open scoped NNReal
open MeasureTheory Set

theorem OMA.solution : type_of% @OMA.S_arxiv_2004_09860.main := by
  intro S L hMono hLip _hRange oldCapillary newNonwet newWet dt hdt
  dsimp only
  refine ⟨?_, ?_⟩
  · ring
  · rw [div_le_iff₀ hdt]
    set a := oldCapillary
    set b := newNonwet - newWet
    have hmul_div : (b * ((S b - S a) / dt)) * dt = b * (S b - S a) := by
      field_simp
    rw [hmul_div]
    have hAC_0a : AbsolutelyContinuousOnInterval S 0 a :=
      (hLip.lipschitzOnWith (s := Set.uIcc 0 a)).absolutelyContinuousOnInterval
    have hAC_0b : AbsolutelyContinuousOnInterval S 0 b :=
      (hLip.lipschitzOnWith (s := Set.uIcc 0 b)).absolutelyContinuousOnInterval
    have hAC_ab : AbsolutelyContinuousOnInterval S a b :=
      (hLip.lipschitzOnWith (s := Set.uIcc a b)).absolutelyContinuousOnInterval
    have hint_0a : IntervalIntegrable (fun z => z * deriv S z) volume 0 a :=
      hAC_0a.intervalIntegrable_deriv.continuousOn_mul continuousOn_id
    have hint_0b : IntervalIntegrable (fun z => z * deriv S z) volume 0 b :=
      hAC_0b.intervalIntegrable_deriv.continuousOn_mul continuousOn_id
    have hsub : OMA.S_arxiv_2004_09860.capillaryEnergy S b -
        OMA.S_arxiv_2004_09860.capillaryEnergy S a = ∫ z in a..b, z * deriv S z := by
      unfold OMA.S_arxiv_2004_09860.capillaryEnergy
      rw [sub_eq_neg_add, ← intervalIntegral.integral_symm]
      exact intervalIntegral.integral_add_adjacent_intervals hint_0a.symm hint_0b
    rw [hsub]
    have hderiv_nonneg : ∀ z : ℝ, 0 ≤ deriv S z := fun z => hMono.deriv_nonneg
    rcases le_total a b with hab | hba
    · have hint_ab_id : IntervalIntegrable (fun z => z * deriv S z) volume a b :=
        hAC_ab.intervalIntegrable_deriv.continuousOn_mul continuousOn_id
      have hint_ab_b : IntervalIntegrable (fun z => b * deriv S z) volume a b :=
        hAC_ab.intervalIntegrable_deriv.const_mul b
      have hmono_int := intervalIntegral.integral_mono_on hab hint_ab_id hint_ab_b
        (fun z hz => mul_le_mul_of_nonneg_right hz.2 (hderiv_nonneg z))
      rw [intervalIntegral.integral_const_mul, hAC_ab.integral_deriv_eq_sub] at hmono_int
      exact hmono_int
    · have hAC_ba : AbsolutelyContinuousOnInterval S b a := hAC_ab.symm
      have hint_ba_b : IntervalIntegrable (fun z => b * deriv S z) volume b a :=
        hAC_ba.intervalIntegrable_deriv.const_mul b
      have hint_ba_id : IntervalIntegrable (fun z => z * deriv S z) volume b a :=
        hAC_ba.intervalIntegrable_deriv.continuousOn_mul continuousOn_id
      have hmono_int := intervalIntegral.integral_mono_on hba hint_ba_b hint_ba_id
        (fun z hz => mul_le_mul_of_nonneg_right hz.1 (hderiv_nonneg z))
      rw [intervalIntegral.integral_const_mul, hAC_ba.integral_deriv_eq_sub] at hmono_int
      rw [intervalIntegral.integral_symm]
      linarith
