import OMAStatements.S_mo_310284
import Mathlib

open MeasureTheory in
theorem OMA.solution : type_of% @OMA.S_mo_310284.main := by
  intro D ι _ _ _ _ _ μ _ w hw u f hf
  have hint : ∀ g : C(D, ℝ), Integrable (fun y => g y) μ := by
    intro g
    exact Integrable.mono' (integrable_const ‖g‖) g.continuous.aestronglyMeasurable
      (Filter.Eventually.of_forall (fun y => g.norm_coe_le_norm y))
  have hint2 : ∀ i, Integrable (fun y => u i y * f y) μ := fun i => hint (u i * f)
  obtain ⟨c, hc⟩ : ∃ c : ι → ℝ, ∀ i, c i = ∫ y, u i y * f y ∂μ := ⟨_, fun _ => rfl⟩
  have key : ∀ x, ∫ y, (∑ i, w i * u i x * u i y) * f y ∂μ = ∑ i, w i * u i x * c i := by
    intro x
    have h1 : (fun y => (∑ i, w i * u i x * u i y) * f y) =
        fun y => ∑ i, (w i * u i x) * (u i y * f y) := by
      funext y
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i _
      ring
    rw [h1, integral_finset_sum _ (fun i _ => (hint2 i).const_mul _)]
    apply Finset.sum_congr rfl
    intro i _
    rw [integral_const_mul, hc i]
  have hfx : ∀ x, f x = -∑ i, w i * u i x * c i := by
    intro x
    have h := hf x
    rw [key x] at h
    linarith
  have hff : ∀ y, f y * f y = ∑ i, (-(w i * c i)) * (u i y * f y) := by
    intro y
    calc f y * f y = (-∑ i, w i * u i y * c i) * f y := by rw [← hfx y]
      _ = ∑ i, (-(w i * c i)) * (u i y * f y) := by
        rw [neg_mul, Finset.sum_mul, ← Finset.sum_neg_distrib]
        apply Finset.sum_congr rfl
        intro i _
        ring
  have hI : ∫ y, f y * f y ∂μ = ∑ i, (-(w i * c i)) * c i := by
    rw [show (fun y => f y * f y) = fun y => ∑ i, (-(w i * c i)) * (u i y * f y) from funext hff]
    rw [integral_finset_sum _ (fun i _ => (hint2 i).const_mul _)]
    apply Finset.sum_congr rfl
    intro i _
    rw [integral_const_mul, hc i]
  have hI0 : 0 ≤ ∫ y, f y * f y ∂μ := integral_nonneg (fun y => mul_self_nonneg (f y))
  have hneg : ∑ i, (-(w i * c i)) * c i = -∑ i, w i * c i * c i := by
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro i _
    ring
  have hterm : ∀ i, 0 ≤ w i * c i * c i := fun i => by
    rw [mul_assoc]
    exact mul_nonneg (hw i) (mul_self_nonneg _)
  have hsum : ∑ i, w i * c i * c i = 0 := by
    apply le_antisymm
    · linarith
    · exact Finset.sum_nonneg (fun i _ => hterm i)
  have hzero : ∀ i, w i * c i * c i = 0 := fun i =>
    (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => hterm i)).mp hsum i (Finset.mem_univ i)
  have hwc : ∀ i, w i * c i = 0 := by
    intro i
    rcases mul_eq_zero.mp (hzero i) with h | h
    · exact h
    · rw [h, mul_zero]
  apply ContinuousMap.ext
  intro x
  have h0 : ∑ i, w i * u i x * c i = 0 := by
    apply Finset.sum_eq_zero
    intro i _
    calc w i * u i x * c i = u i x * (w i * c i) := by ring
      _ = 0 := by rw [hwc i, mul_zero]
  rw [hfx x, h0, neg_zero]
  rfl
