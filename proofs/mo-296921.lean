import OMAStatements.S_mo_296921


theorem OMA.solution : type_of% @OMA.S_mo_296921.main := by
  classical
  let T : ℝ → ℝ := fun x => if Irrational x then 0 else x
  refine ⟨T, ⟨Real.sqrt 2, 1, ?_⟩, ?_⟩
  · norm_num [T, irrational_sqrt_two]
    exact ne_of_lt (by positivity)
  · intro N hN a u
    have bound {v : ℝ} (lo : a*u < v) (hi : v < a*u + N) : ‖a*u-v‖ ≤ N := by
      rw [Real.norm_eq_abs, abs_le]
      constructor <;> linarith
    have interval := lt_add_of_pos_right (a*u) hN
    by_cases h : Irrational u
    · obtain ⟨v, hv, lo, hi⟩ := exists_irrational_btwn interval
      exact ⟨v, max_le (bound lo hi) (by simpa [T, h, hv] using hN.le)⟩
    · obtain ⟨q, lo, hi⟩ := exists_rat_btwn interval
      exact ⟨q, by simpa [T, h] using bound lo hi⟩
