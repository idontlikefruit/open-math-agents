import OMAStatements.S_mo_343394
import Mathlib

namespace OMA.P343394
open OMA.S_mo_343394

noncomputable def N : Mat 2 := !![0, 1; 0, 0]

theorem N_sq : N * N = 0 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [N, Matrix.mul_apply, Fin.sum_univ_two]

theorem N_ne : N ≠ 0 := by
  intro h
  have := congrFun (congrFun h 0) 1
  simp [N] at this

noncomputable def E1 : Tuple 2 := fun i => if i = 0 then N else 0

theorem gen_zero : generated (0 : Tuple 2) = ⊥ := by
  unfold generated
  apply le_antisymm _ bot_le
  rw [Algebra.adjoin_le_iff]
  rintro _ ⟨i, rfl⟩
  exact Subalgebra.zero_mem _

theorem semi_zero : IsSemisimpleRing (generated (0 : Tuple 2)) := by
  rw [gen_zero]
  exact (Algebra.botEquiv ℝ (Mat 2)).toRingEquiv.symm.isSemisimpleRing

theorem adm (δ : ℝ) (hδ : δ ≠ 0) : admissible (0 : Tuple 2) (δ • E1) := by
  unfold admissible
  intro hsemi
  set S := generated ((0 : Tuple 2) + δ • E1) with hS
  have hmem : δ • N ∈ S := by
    apply Algebra.subset_adjoin
    refine ⟨0, ?_⟩
    simp [E1]
  have hNmem : N ∈ S := by
    have := S.smul_mem hmem δ⁻¹
    rwa [smul_smul, inv_mul_cancel₀ hδ, one_smul] at this
  have hcomm : ∀ a ∈ Set.range ((0 : Tuple 2) + δ • E1),
      ∀ b ∈ Set.range ((0 : Tuple 2) + δ • E1), a * b = b * a := by
    rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩
    simp only [Pi.add_apply, Pi.zero_apply, zero_add, Pi.smul_apply, E1]
    split_ifs <;> simp [smul_mul_smul_comm]
  have hred : IsReduced S :=
    @instIsReducedOfIsSemisimpleRing S (Algebra.adjoinCommRingOfComm ℝ hcomm) hsemi
  have hnil : IsNilpotent (⟨N, hNmem⟩ : S) := ⟨2, Subtype.ext (by
    show N ^ 2 = 0
    rw [sq, N_sq])⟩
  have := hred.eq_zero _ hnil
  exact N_ne (congrArg Subtype.val this)

noncomputable def L : Tuple 2 ≃ₗ[ℝ] (Fin 2 → Fin 2 → Fin 2 → ℝ) :=
  LinearEquiv.piCongrRight (fun _ => (Matrix.ofLinearEquiv ℝ).symm)

noncomputable def p : Seminorm ℝ (Tuple 2) :=
  (normSeminorm ℝ (Fin 2 → Fin 2 → Fin 2 → ℝ)).comp L.toLinearMap

theorem p_def (v : Tuple 2) : p v = ‖L v‖ := rfl

theorem p_zero (v : Tuple 2) (h : p v = 0) : v = 0 := by
  rw [p_def, norm_eq_zero] at h
  exact L.injective (by rw [h, map_zero])

end OMA.P343394

open OMA.S_mo_343394 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_343394.main) := by
  intro h
  obtain ⟨E, hE, hmin⟩ := h 2 0 (fun i j => Commute.zero_left _) OMA.P343394.semi_zero
    OMA.P343394.p OMA.P343394.p_zero ⟨1 • OMA.P343394.E1, OMA.P343394.adm 1 one_ne_zero⟩
  have hE0 : E ≠ 0 := by
    intro h0; subst h0
    apply hE
    rw [add_zero]; exact OMA.P343394.semi_zero
  have hpE : 0 < OMA.P343394.p E := by
    rcases (apply_nonneg OMA.P343394.p E).lt_or_eq with h1 | h1
    · exact h1
    · exact absurd (OMA.P343394.p_zero E h1.symm) hE0
  have hE1ne : OMA.P343394.E1 ≠ 0 := by
    intro h0
    have := congrFun h0 0
    simp [OMA.P343394.E1] at this
    exact OMA.P343394.N_ne this
  have hp1 : 0 < OMA.P343394.p OMA.P343394.E1 := by
    rcases (apply_nonneg OMA.P343394.p OMA.P343394.E1).lt_or_eq with h1 | h1
    · exact h1
    · exact absurd (OMA.P343394.p_zero _ h1.symm) hE1ne
  set δ := OMA.P343394.p E / (2 * OMA.P343394.p OMA.P343394.E1) with hδ
  have hδ0 : 0 < δ := by positivity
  have := hmin (δ • OMA.P343394.E1) (OMA.P343394.adm δ hδ0.ne')
  rw [map_smul_eq_mul, Real.norm_eq_abs, abs_of_pos hδ0, hδ] at this
  have h2 : OMA.P343394.p E / (2 * OMA.P343394.p OMA.P343394.E1) * OMA.P343394.p OMA.P343394.E1
      = OMA.P343394.p E / 2 := by field_simp
  rw [h2] at this
  linarith
