import OMAStatements.S_mo_491013
import Mathlib

namespace OMA_mo_491013_proof

private lemma perm_fin2_eq_of_apply_zero {σ τ : Equiv.Perm (Fin 2)} (h0 : τ 0 = σ 0) : τ = σ := by
  ext i
  fin_cases i
  · exact congrArg Fin.val h0
  · have hτ : τ 1 ≠ τ 0 := fun h => by
      have := τ.injective h
      exact absurd this (by decide)
    have hσ : σ 1 ≠ σ 0 := fun h => by
      have := σ.injective h
      exact absurd this (by decide)
    rw [h0] at hτ
    have hval : τ 1 = σ 1 := by
      have ha := (τ 1).isLt
      have hb := (σ 1).isLt
      have hc := (σ 0).isLt
      have h1 : (τ 1).val ≠ (σ 0).val := fun h => hτ (Fin.ext h)
      have h2 : (σ 1).val ≠ (σ 0).val := fun h => hσ (Fin.ext h)
      exact Fin.ext (by omega)
    exact congrArg Fin.val hval

private lemma linearIndependent_P_2_1 : LinearIndependent ℚ (OMA.S_mo_491013.P 2 1) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg σ
  have hval := congrFun (congrFun hg (fun _ : Fin 1 => σ 0)) (fun _ : Fin 1 => (0 : Fin 2))
  simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.zero_apply, smul_eq_mul,
    OMA.S_mo_491013.P] at hval
  have hsum :
      (∑ τ : Equiv.Perm (Fin 2),
        g τ * if (fun _ : Fin 1 => σ 0) = τ ∘ (fun _ : Fin 1 => (0 : Fin 2)) then (1 : ℚ) else 0) =
      g σ := by
    rw [Finset.sum_eq_single σ]
    · simp [Function.comp_def]
    · intro τ _ hne
      have hcond : ¬ ((fun _ : Fin 1 => σ 0) = τ ∘ (fun _ : Fin 1 => (0 : Fin 2))) := by
        intro heq
        have h0 : τ 0 = σ 0 := (congrFun heq 0).symm
        exact hne (perm_fin2_eq_of_apply_zero h0)
      simp [hcond]
    · intro h
      exact absurd (Finset.mem_univ σ) h
  rw [hsum] at hval
  exact hval

end OMA_mo_491013_proof

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_491013.main) := by
  intro h
  have hiff := h 2 1 (by norm_num)
  have hle : 2 ≤ 1 := hiff.mp OMA_mo_491013_proof.linearIndependent_P_2_1
  omega
