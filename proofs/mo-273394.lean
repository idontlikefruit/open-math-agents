import OMAStatements.S_mo_273394
import Mathlib

open MeasureTheory ProbabilityTheory in
theorem OMA.solution : type_of% @OMA.S_mo_273394.main := by
  intro φ hφ β hβ hint
  set h : ℝ → ℝ := fun x => x * φ (β * x) with hh
  have hmap : (gaussianReal 0 1).map (fun x : ℝ => -x) = gaussianReal 0 1 := by
    rw [gaussianReal_map_neg]; simp
  have hmeas : Measurable (fun x : ℝ => -x) := measurable_neg
  have hint' : Integrable (fun x => h (-x)) (gaussianReal 0 1) := by
    have : Integrable h ((gaussianReal 0 1).map (fun x : ℝ => -x)) := by rw [hmap]; exact hint
    exact this.comp_measurable hmeas
  have hsym : ∫ x, h (-x) ∂(gaussianReal 0 1) = ∫ x, h x ∂(gaussianReal 0 1) := by
    have := integral_map (μ := gaussianReal 0 1) hmeas.aemeasurable (f := h)
      (by rw [hmap]; exact hint.aestronglyMeasurable)
    rw [hmap] at this
    exact this.symm
  set k : ℝ → ℝ := fun x => h x + h (-x) with hk
  have hkint : Integrable k (gaussianReal 0 1) := hint.add hint'
  have hkpos : ∀ x : ℝ, x ≠ 0 → 0 < k x := by
    intro x hx
    simp only [hk, hh]
    rcases lt_or_gt_of_ne hx with hlt | hgt
    · have hy : 0 < -x := neg_pos.mpr hlt
      have := hφ (β * -x) (mul_pos hβ hy)
      have e1 : β * x = -(β * -x) := by ring
      rw [e1]
      have e2 : β * -x = β * -x := rfl
      nlinarith
    · have := hφ (β * x) (mul_pos hβ hgt)
      have e1 : β * -x = -(β * x) := by ring
      rw [e1]
      nlinarith
  have hknn : 0 ≤ k := by
    intro x
    by_cases hx : x = 0
    · simp [hk, hh, hx]
    · exact (hkpos x hx).le
  have hk0 : 0 < ∫ x, k x ∂(gaussianReal 0 1) := by
    rw [integral_pos_iff_support_of_nonneg hknn hkint]
    have hsub : (Set.univ : Set ℝ) ⊆ Function.support k ∪ {0} := by
      intro x _
      by_cases hx : x = 0
      · exact Or.inr hx
      · exact Or.inl (hkpos x hx).ne'
    have h0 : gaussianReal 0 1 ({0} : Set ℝ) = 0 :=
      gaussianReal_absolutelyContinuous 0 one_ne_zero Real.volume_singleton
    rw [pos_iff_ne_zero]
    intro hz
    have := (measure_mono hsub).trans (measure_union_le (μ := gaussianReal 0 1) _ _)
    rw [hz, h0, measure_univ] at this
    simp at this
  have hsplit : ∫ x, k x ∂(gaussianReal 0 1) =
      ∫ x, h x ∂(gaussianReal 0 1) + ∫ x, h (-x) ∂(gaussianReal 0 1) :=
    integral_add hint hint'
  rw [hsplit, hsym] at hk0
  show 0 < ∫ x, h x ∂(gaussianReal 0 1)
  linarith
