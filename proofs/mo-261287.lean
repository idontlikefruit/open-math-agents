import OMAStatements.S_mo_261287
import Mathlib

/-!
By strong induction, m k = ∑ i, w i * r i ^ k for every k: for k < d this is the hypothesis,
and for k + d the recurrence together with the characteristic equation of each root reduces
it to smaller indices. Then the finite measure ∑ i, w i • δ (r i) has these moments.
-/

open MeasureTheory in
theorem OMA.solution : type_of% @OMA.S_mo_261287.main := by
  intro m d _ c roots weights _ hw hroot hrec hmom
  have hm : ∀ k, m k = ∑ i, weights i * roots i ^ k := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      rcases lt_or_ge k d with hk | hk
      · exact hmom ⟨k, hk⟩
      · obtain ⟨t, rfl⟩ : ∃ t, k = t + d := ⟨k - d, by omega⟩
        have e : ∀ j : Fin d, m (t + (j : ℕ)) = ∑ i, weights i * roots i ^ (t + (j : ℕ)) :=
          fun j => ih _ (by have := j.isLt; omega)
        have h2 : ∀ i, weights i * roots i ^ (t + d) =
            ∑ j : Fin d, c j * (weights i * roots i ^ (t + (j : ℕ))) := by
          intro i
          rw [pow_add, hroot i, Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          ring
        rw [hrec t, Finset.sum_congr rfl fun i _ => h2 i, Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [e j, Finset.mul_sum]
  refine ⟨∑ i, (weights i).toNNReal • Measure.dirac (roots i), inferInstance, fun k => ?_⟩
  have hint : ∀ i ∈ (Finset.univ : Finset (Fin d)), Integrable (fun x : ℝ => x ^ k)
      ((weights i).toNNReal • Measure.dirac (roots i)) :=
    fun i _ => (integrable_dirac (f := fun x : ℝ => x ^ k) enorm_lt_top).smul_measure_nnreal
  refine ⟨integrable_finsetSum_measure.2 hint, ?_⟩
  rw [integral_finsetSum_measure hint, hm k]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_smul_nnreal_measure, integral_dirac, NNReal.smul_def, Real.coe_toNNReal _ (hw i),
    smul_eq_mul]
