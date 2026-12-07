import OMAStatements.S_mo_203075
import Mathlib

open Set MeasureTheory OMA.S_mo_203075 in
theorem OMA.solution : type_of% @OMA.S_mo_203075.main := by
  intro d V hvol
  constructor
  · obtain ⟨t, htV, hspan, hind⟩ := exists_affineIndependent ℝ (EuclideanSpace ℝ (Fin d)) V
    have htop : affineSpan ℝ V = ⊤ := by
      by_contra hne
      have h0 := Measure.addHaar_affineSubspace (volume : Measure (EuclideanSpace ℝ (Fin d)))
        (affineSpan ℝ V) hne
      have hle : volume (convexHull ℝ V) ≤ volume ((affineSpan ℝ V : Set _)) :=
        measure_mono (convexHull_subset_affineSpan V)
      rw [h0] at hle
      exact absurd (le_antisymm hle (zero_le)) hvol.ne'
    have hspan' : affineSpan ℝ (range ((↑) : t → EuclideanSpace ℝ (Fin d))) = ⊤ := by
      rw [Subtype.range_coe, hspan, htop]
    exact ⟨t, htV, ⟨(↑), hind, hspan'⟩, rfl⟩
  · intro ι _ b hb
    have hne : Nonempty ι := b.nonempty
    set N : ℝ := (Fintype.card ι : ℝ) with hN
    have hNpos : 0 < N := by rw [hN]; exact_mod_cast Fintype.card_pos
    set S : ℝ := ∑ i, ‖LinearMap.toContinuousLinearMap (b.coord i).linear‖ with hS
    have hS0 : 0 ≤ S := Finset.sum_nonneg (fun i _ => norm_nonneg _)
    have hrad : simplexRadius b = (N * (1 + S))⁻¹ := rfl
    have hpos : 0 < simplexRadius b := by
      rw [hrad]; positivity
    refine ⟨hpos, ?_⟩
    intro x hx
    rw [Metric.mem_closedBall] at hx
    apply convexHull_mono hb
    rw [b.convexHull_eq_nonneg_coord]
    intro i
    set c := Finset.univ.centroid ℝ b
    have hc : b.coord i c = N⁻¹ := by
      rw [b.coord_apply_centroid (Finset.mem_univ i), Finset.card_univ]
    have hlin : b.coord i x = b.coord i c + (b.coord i).linear (x - c) := by
      have := (b.coord i).linearMap_vsub x c
      simp only [vsub_eq_sub] at this
      rw [this]; ring
    set L := LinearMap.toContinuousLinearMap (b.coord i).linear
    have hLx : (b.coord i).linear (x - c) = L (x - c) := rfl
    have hbound : |L (x - c)| ≤ ‖L‖ * simplexRadius b := by
      have h1 := L.le_opNorm (x - c)
      rw [Real.norm_eq_abs] at h1
      refine h1.trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
      rw [← dist_eq_norm]; exact hx
    have hLS : ‖L‖ ≤ S := by
      rw [hS]
      exact Finset.single_le_sum (f := fun j => ‖LinearMap.toContinuousLinearMap (b.coord j).linear‖)
        (fun j _ => norm_nonneg _) (Finset.mem_univ i)
    have hkey : ‖L‖ * simplexRadius b ≤ N⁻¹ := by
      rw [hrad]
      have hden : 0 < N * (1 + S) := by positivity
      rw [mul_inv, ← mul_assoc]
      calc ‖L‖ * N⁻¹ * (1 + S)⁻¹ ≤ (1 + S) * N⁻¹ * (1 + S)⁻¹ := by
            gcongr; linarith
        _ = N⁻¹ := by field_simp
    rw [hlin, hc, hLx]
    have := neg_abs_le (L (x - c))
    linarith
