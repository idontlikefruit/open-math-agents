import OMAStatements.S_mo_342173
import Mathlib

open MeasureTheory in
theorem Ysing (z : Bool × Bool) :
    ((Measure.count : Measure Bool).prod (Measure.count : Measure Bool)).real {z} = 1 := by
  obtain ⟨a, b⟩ := z
  rw [measureReal_def, ← Set.singleton_prod_singleton, Measure.prod_prod,
    Measure.count_singleton, Measure.count_singleton]
  simp

open MeasureTheory in
theorem Yval (w : Fin 2 → Bool → ℝ) :
    OMA.S_mo_342173.value (Measure.count : Measure Bool) (fun _ _ => 1)
      (fun i j _ => if i = 0 ∧ j = 0 then 1 else 0) w =
      ∑ z : Bool × Bool, min (w 0 z.1) (w 0 z.2) := by
  simp only [OMA.S_mo_342173.value]
  rw [Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
  simp only [mul_one, Fin.isValue, and_self, if_true, one_ne_zero, zero_ne_one, false_and,
    and_false, if_false, mul_zero, integral_zero, add_zero, Fin.zero_eta]
  rw [integral_fintype Integrable.of_finite]
  simp only [Ysing, one_smul]

open MeasureTheory in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_342173.main) := by
  intro h
  have hac : (Measure.dirac true : Measure Bool) ≪ Measure.count := by
    intro s hs
    rw [Measure.count_eq_zero_iff] at hs
    subst hs; simp
  obtain ⟨F, hF⟩ := h Bool Measure.count (Measure.dirac true) hac (fun _ _ => 1)
    (fun i j _ => if i = 0 ∧ j = 0 then 1 else 0)
    (fun i => ⟨measurable_const, fun _ => zero_le_one⟩)
    (fun i j => ⟨measurable_const, fun _ => by split_ifs <;> norm_num⟩)
  let w1 : Fin 2 → Bool → ℝ := fun i _ => if i = 0 then 1 else 0
  let w2 : Fin 2 → Bool → ℝ := fun i x => if i = 0 then (if x then 1 else 0) else 0
  have hw1 : ∀ i, MemLp (w1 i) 2 (Measure.dirac true) := fun i => MemLp.of_discrete
  have hw2 : ∀ i, MemLp (w2 i) 2 (Measure.dirac true) := fun i => MemLp.of_discrete
  have a1 := hF w1 hw1 (by rw [ae_dirac_eq]; simp [w1])
  have a2 := hF w2 hw2 (by rw [ae_dirac_eq]; simp [w2])
  have heq : (fun i => (hw1 i).toLp (w1 i)) = (fun i => (hw2 i).toLp (w2 i)) := by
    funext i
    rw [MemLp.toLp_eq_toLp_iff, Filter.EventuallyEq, ae_dirac_eq]
    simp [w1, w2]
  rw [heq, a2, Yval, Yval] at a1
  simp [w1, w2, Fintype.sum_prod_type] at a1
  try norm_num at a1
