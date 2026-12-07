import OMAStatements.S_mo_510048
import Mathlib

open scoped ComplexOrder InnerProductSpace

theorem OMA.solution : type_of% @OMA.S_mo_510048.main := by
  intro A H _ _ _ _ _ _ π φ h1
  constructor
  · rintro ⟨v, hv⟩
    let T0 : φ.PreGNS →ₗ[ℂ] H :=
      { toFun := fun b => π (φ.ofPreGNS b) v
        map_add' := fun x y => by simp
        map_smul' := fun c x => by simp }
    have hnorm : ∀ b, ‖T0 b‖ = ‖b‖ := by
      intro b
      have e1 : ⟪T0 b, T0 b⟫_ℂ = φ (star (φ.ofPreGNS b) * φ.ofPreGNS b) := by
        rw [hv]
        show ⟪π _ v, π _ v⟫_ℂ = ⟪v, π _ v⟫_ℂ
        rw [map_mul, map_star, ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.mul_apply,
          ContinuousLinearMap.adjoint_inner_right]
      have e2 : ‖T0 b‖ ^ 2 = ‖b‖ ^ 2 := by
        rw [@norm_sq_eq_re_inner ℂ, e1, ← PositiveLinearMap.preGNS_norm_sq]
        norm_cast
      exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 e2
    refine ⟨{ T0 with norm_map' := hnorm }, fun a b => ?_⟩
    show π (a * φ.ofPreGNS b) v = π a (π (φ.ofPreGNS b) v)
    rw [map_mul]; rfl
  · rintro ⟨T, hT⟩
    refine ⟨T (φ.toPreGNS 1), fun a => ?_⟩
    have := hT a (φ.toPreGNS 1)
    rw [← this, LinearIsometry.inner_map_map, PositiveLinearMap.preGNS_inner_def]
    simp
