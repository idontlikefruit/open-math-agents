import OMAStatements.S_mo_291030
import Mathlib

open MvPolynomial

namespace OMA_mo_291030_proof

private lemma eval_normForm {d n p : ℕ} (hp_even : Even p)
    (A : (Fin d → ℝ) →ₗ[ℝ] (Fin n → ℝ)) (v : Fin d → ℝ) :
    eval v (OMA.S_mo_291030.normForm p A) = ∑ i : Fin n, |A v i| ^ p := by
  unfold OMA.S_mo_291030.normForm
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_pow, map_sum]
  have hlin : (∑ j : Fin d, eval v (C (A (Pi.single j 1) i) * X j)) = A v i := by
    have hv : v = ∑ j : Fin d, v j • Pi.single j (1 : ℝ) := by
      ext k
      simp [Finset.sum_apply, Pi.single_apply]
    conv_rhs => rw [hv, map_sum]
    simp only [map_mul, eval_C, eval_X, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun j _ => mul_comm _ _
  rw [hlin, hp_even.pow_abs]

end OMA_mo_291030_proof

theorem OMA.solution : type_of% @OMA.S_mo_291030.main := by
  intro d n p _ hp_even A B hA hB
  let eA : (Fin d → ℝ) ≃ₗ[ℝ] LinearMap.range A := LinearEquiv.ofInjective A hA
  let eB : (Fin d → ℝ) ≃ₗ[ℝ] LinearMap.range B := LinearEquiv.ofInjective B hB
  constructor
  · rintro ⟨e, he⟩
    let T : (Fin d → ℝ) ≃ₗ[ℝ] (Fin d → ℝ) := (eA.trans e).trans eB.symm
    refine ⟨T, ?_⟩
    apply MvPolynomial.funext
    intro v
    rw [OMA_mo_291030_proof.eval_normForm hp_even A v,
      OMA_mo_291030_proof.eval_normForm hp_even (B.comp T.toLinearMap) v]
    have hBT : B (T v) = (e (eA v) : Fin n → ℝ) := by
      have h1 : eB (T v) = e (eA v) := eB.apply_symm_apply (e (eA v))
      have h2 := congrArg Subtype.val h1
      simpa [eB, LinearEquiv.ofInjective_apply] using h2
    have hAv : A v = (eA v : Fin n → ℝ) := rfl
    rw [LinearMap.comp_apply, LinearEquiv.coe_coe, hBT, hAv]
    exact (he (eA v)).symm
  · rintro ⟨T, hT⟩
    let e : LinearMap.range A ≃ₗ[ℝ] LinearMap.range B := (eA.symm.trans T).trans eB
    refine ⟨e, fun x => ?_⟩
    let v : Fin d → ℝ := eA.symm x
    have hx : (x : Fin n → ℝ) = A v := by
      have h1 : eA v = x := eA.apply_symm_apply x
      simpa [eA, LinearEquiv.ofInjective_apply] using congrArg Subtype.val h1.symm
    have hex : (e x : Fin n → ℝ) = B (T v) := rfl
    rw [hx, hex]
    have hev := congrArg (MvPolynomial.eval v) hT
    rw [OMA_mo_291030_proof.eval_normForm hp_even A v,
      OMA_mo_291030_proof.eval_normForm hp_even (B.comp T.toLinearMap) v] at hev
    simpa only [LinearMap.comp_apply, LinearEquiv.coe_coe] using hev.symm
