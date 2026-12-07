import OMAStatements.S_mo_245214
import Mathlib
open MeasureTheory

lemma bool_sets (s : Set Bool) : s = ∅ ∨ s = {true} ∨ s = {false} ∨ s = Set.univ := by
  by_cases h1 : true ∈ s <;> by_cases h2 : false ∈ s
  · right; right; right; ext b; cases b <;> simp [h1, h2]
  · right; left; ext b; cases b <;> simp [h1, h2]
  · right; right; left; ext b; cases b <;> simp [h1, h2]
  · left; ext b; cases b <;> simp [h1, h2]

noncomputable def PP : Measure Bool := (2⁻¹ : ENNReal) • Measure.count

lemma cnt_univ : (Measure.count : Measure Bool) Set.univ = 2 := by
  have : (Set.univ : Set Bool) = {true, false} := by ext b; cases b <;> simp
  rw [this, Measure.count_apply_finite _ (by simp)]
  simp

instance : IsProbabilityMeasure PP :=
  ⟨by simp only [PP, Measure.smul_apply, cnt_univ, smul_eq_mul]; exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)⟩

lemma pre1 : not ⁻¹' ({true} : Set Bool) = {false} := by ext b; cases b <;> simp
lemma pre2 : not ⁻¹' ({false} : Set Bool) = {true} := by ext b; cases b <;> simp

lemma mp : MeasurePreserving not PP PP := by
  refine ⟨measurable_of_countable _, ?_⟩
  ext s hs
  rw [Measure.map_apply (measurable_of_countable _) hs]
  rcases bool_sets s with rfl | rfl | rfl | rfl
  · simp
  · simp [PP, pre1]
  · simp [PP, pre2]
  · rw [Set.preimage_univ]

lemma iter_not (m : ℕ) (b : Bool) : not^[2 * m] b = b ∧ not^[2 * m + 1] b = !b := by
  induction m with
  | zero => simp
  | succ m ih =>
    have h2 : not^[2 * (m + 1)] b = b := by
      rw [show 2 * (m + 1) = 2 * m + 1 + 1 by ring, Function.iterate_succ_apply', ih.2]; simp
    exact ⟨h2, by rw [Function.iterate_succ_apply', h2]⟩

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_245214.main) := by
  intro h
  have key := h Bool PP not Bool (fun k ω => not^[k] ω) (fun k ω => 2 * k + 2 + (if ω then 0 else 1))
    {false} ?_ (fun k => measurable_of_countable _) ?_ (fun k => measurable_of_countable _) ?_ ?_ ?_
    (measurableSet_singleton _) ?_
  · have hz : (fun k : ℕ => PP {ω | not^[2 * k + 2 + (if ω then 0 else 1)] ω ∈ ({false} : Set Bool)}) =
        fun _ => 0 := by
      funext k
      have : {ω | not^[2 * k + 2 + (if ω then 0 else 1)] ω ∈ ({false} : Set Bool)} = ∅ := by
        ext ω
        cases ω
        · simp only [Bool.false_eq_true, if_false, Set.mem_setOf_eq, Set.mem_singleton_iff,
            Set.mem_empty_iff_false, iff_false]
          rw [show 2 * k + 2 + 1 = 2 * (k + 1) + 1 by ring, (iter_not _ _).2]; simp
        · simp only [if_true, Set.mem_setOf_eq, Set.mem_singleton_iff,
            Set.mem_empty_iff_false, iff_false]
          rw [show 2 * k + 2 + 0 = 2 * (k + 1) by ring, (iter_not _ _).1]; simp
      rw [this]; simp
    rw [hz] at key
    simp at key
  · refine ⟨mp, ?_⟩
    refine ⟨fun s hs hinv => ?_⟩
    rcases bool_sets s with rfl | rfl | rfl | rfl
    · rw [Filter.eventuallyConst_set]; right; simp
    · exfalso; rw [pre1] at hinv; have := congrArg (fun t => true ∈ t) hinv; simp at this
    · exfalso; rw [pre2] at hinv; have := congrArg (fun t => true ∈ t) hinv; simp at this
    · rw [Filter.eventuallyConst_set]; left; simp
  · intro k ω; simp [Function.iterate_succ_apply]
  · intro k ω; split_ifs <;> omega
  · intro k ω; split_ifs <;> omega
  · intro k ω ω' hω
    have := hω 1 le_rfl (by split_ifs <;> omega)
    simp at this
    subst this; rfl
  · simp only [PP, Measure.smul_apply, Measure.count_singleton, smul_eq_mul]; norm_num
