import OMAStatements.S_mo_196422
import Mathlib

open Filter Topology in
theorem OMA.solution : type_of% @OMA.S_mo_196422.main := by
  refine ⟨fun g => ?_, fun s t g => ?_, fun t g => ⟨?_, ?_⟩, fun g ε hε => ?_, ?_⟩
  · funext x; simp [OMA.S_mo_196422.P, OMA.S_mo_196422.X]
  · funext x; simp [OMA.S_mo_196422.P, OMA.S_mo_196422.X, add_assoc, add_comm t s]
  · unfold OMA.S_mo_196422.P OMA.S_mo_196422.X
    exact g.continuous.comp (continuous_id.add continuous_const)
  · unfold OMA.S_mo_196422.P OMA.S_mo_196422.X
    exact (ZeroAtInftyContinuousMap.zero_at_infty' g).comp (Homeomorph.addRight t).isClosedEmbedding.tendsto_cocompact
  · obtain ⟨δ, hδ, h⟩ := Metric.uniformContinuous_iff.mp (ZeroAtInftyContinuousMap.uniformContinuous g) ε hε
    refine ⟨δ, hδ, fun t ht x => h ?_⟩
    simp only [OMA.S_mo_196422.X, Real.dist_eq, add_sub_cancel_left, abs_of_nonneg ht.1]
    exact ht.2
  · set f : ℝ → ℝ := fun x => max 0 (1 - |x - 1|) with hf
    refine ⟨f, by fun_prop, ?_, fun hc => ?_⟩
    · apply HasCompactSupport.intro (isCompact_Icc (a := (0:ℝ)) (b := 2))
      intro x hx
      simp only [Set.mem_Icc, not_and_or, not_le] at hx
      simp only [hf, max_eq_left_iff, sub_nonpos]
      rcases hx with hx | hx
      · rw [abs_of_neg (by linarith)]; linarith
      · rw [abs_of_pos (by linarith)]; linarith
    · have h0 : OMA.S_mo_196422.killed 1 f 0 = 0 := by
        unfold OMA.S_mo_196422.killed
        rw [if_pos ⟨0, by simp, by simp [OMA.S_mo_196422.X]⟩]
      have hpos : ∀ x : ℝ, 0 < x → x < 1 → OMA.S_mo_196422.killed 1 f x = 1 - x := by
        intro x hx hx1
        unfold OMA.S_mo_196422.killed
        rw [if_neg]
        · simp only [OMA.S_mo_196422.P, OMA.S_mo_196422.X, hf, add_sub_cancel_right, abs_of_pos hx]
          rw [max_eq_right (by linarith)]
        · rintro ⟨u, hu, hu0⟩
          simp only [OMA.S_mo_196422.X] at hu0
          linarith [hu.1]
      have t1 : Tendsto (fun n : ℕ => OMA.S_mo_196422.killed 1 f (1 / ((n:ℝ) + 2))) atTop (𝓝 0) := by
        rw [← h0]
        apply (hc.tendsto 0).comp
        have h2 : Tendsto (fun n : ℕ => 1 / ((n:ℝ) + 2)) atTop (𝓝 0) := by
          have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)
          refine this.congr (fun n => ?_)
          simp; ring
        exact h2
      have t2 : Tendsto (fun n : ℕ => OMA.S_mo_196422.killed 1 f (1 / ((n:ℝ) + 2))) atTop (𝓝 1) := by
        have e : ∀ n : ℕ, OMA.S_mo_196422.killed 1 f (1 / ((n:ℝ) + 2)) = 1 - 1 / ((n:ℝ) + 2) := by
          intro n
          apply hpos
          · positivity
          · rw [div_lt_one (by positivity)]; linarith [(Nat.cast_nonneg n : (0:ℝ) ≤ n)]
        simp only [e]
        have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)
        have h2 : Tendsto (fun n : ℕ => 1 / ((n:ℝ) + 2)) atTop (𝓝 0) := by
          refine this.congr (fun n => ?_)
          simp; ring
        simpa using (tendsto_const_nhds (x := (1:ℝ))).sub h2
      have := tendsto_nhds_unique t1 t2
      norm_num at this
