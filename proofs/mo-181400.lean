import OMAStatements.S_mo_181400
import Mathlib

open scoped InnerProductSpace
open ContinuousLinearMap

theorem OMA.solution : type_of% @OMA.S_mo_181400.main := by
  intro V H _ _ _ _ _ _ i hd
  have key : ∀ x y : V, ⟪(i.adjoint ∘L i) x, y⟫_ℝ = ⟪i x, i y⟫_ℝ := by
    intro x y
    rw [comp_apply, adjoint_inner_left]
  have normsq : ∀ x : V, ⟪i x, i x⟫_ℝ = ⟪x, x⟫_ℝ → ‖i x‖ = ‖x‖ := by
    intro x hx
    rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at hx
    exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 hx
  refine ⟨?_, ?_, ?_⟩
  · intro u du
    unfold OMA.S_mo_181400.weakTimeDerivative
    simp only [key]
  · constructor
    · intro h
      apply AddMonoidHomClass.isometry_of_norm i
      intro x
      apply normsq
      rw [← key, h, ContinuousLinearMap.one_apply]
    · intro h
      ext x
      apply ext_inner_right ℝ
      intro y
      rw [key, ContinuousLinearMap.one_apply]
      let L : V →ₗᵢ[ℝ] H :=
        { i.toLinearMap with norm_map' := fun x => (AddMonoidHomClass.isometry_iff_norm i).1 h x }
      exact L.inner_map_map x y
  · intro hns
    by_contra hall
    push_neg at hall
    apply hns
    have hiso : Isometry i := AddMonoidHomClass.isometry_of_norm i (fun x => normsq x (hall x x))
    have hc : IsClosed (Set.range i) := hiso.isClosedEmbedding.isClosed_range
    rw [← Set.range_eq_univ, ← hc.closure_eq]
    exact hd.closure_eq
