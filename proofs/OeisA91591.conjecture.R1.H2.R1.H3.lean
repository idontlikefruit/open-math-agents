import OMAReductions.R_OeisA91591_conjecture_R1_H2_R1

theorem OMA.solution : OMA.R_OeisA91591_conjecture_R1_H2_R1.H3 := by
  intro n hlo hhi
  change ∃ p : ℕ, n^2 < p ∧ (p.Prime ∧ (p+2).Prime) ∧ p+2 < (n+1)^2
  interval_cases n
  · refine ⟨160877, ?_, ⟨?_, ?_⟩, ?_⟩ <;> norm_num
  · refine ⟨161639, ?_, ⟨?_, ?_⟩, ?_⟩ <;> norm_num
  · refine ⟨162527, ?_, ⟨?_, ?_⟩, ?_⟩ <;> norm_num
  · refine ⟨163307, ?_, ⟨?_, ?_⟩, ?_⟩ <;> norm_num
  · refine ⟨164147, ?_, ⟨?_, ?_⟩, ?_⟩ <;> norm_num
  · refine ⟨164837, ?_, ⟨?_, ?_⟩, ?_⟩ <;> norm_num
  · refine ⟨165701, ?_, ⟨?_, ?_⟩, ?_⟩ <;> norm_num
  · refine ⟨166601, ?_, ⟨?_, ?_⟩, ?_⟩ <;> norm_num
  · refine ⟨167309, ?_, ⟨?_, ?_⟩, ?_⟩ <;> norm_num
  · refine ⟨168449, ?_, ⟨?_, ?_⟩, ?_⟩ <;> norm_num
  · refine ⟨169007, ?_, ⟨?_, ?_⟩, ?_⟩ <;> norm_num
  · refine ⟨169751, ?_, ⟨?_, ?_⟩, ?_⟩ <;> norm_num
  · refine ⟨170759, ?_, ⟨?_, ?_⟩, ?_⟩ <;> norm_num
  · refine ⟨171401, ?_, ⟨?_, ?_⟩, ?_⟩ <;> norm_num
  · refine ⟨172421, ?_, ⟨?_, ?_⟩, ?_⟩ <;> norm_num
  · refine ⟨173189, ?_, ⟨?_, ?_⟩, ?_⟩ <;> norm_num
  · refine ⟨174017, ?_, ⟨?_, ?_⟩, ?_⟩ <;> norm_num
  · refine ⟨174761, ?_, ⟨?_, ?_⟩, ?_⟩ <;> norm_num
  · refine ⟨175631, ?_, ⟨?_, ?_⟩, ?_⟩ <;> norm_num
  · refine ⟨176417, ?_, ⟨?_, ?_⟩, ?_⟩ <;> norm_num
  · refine ⟨177431, ?_, ⟨?_, ?_⟩, ?_⟩ <;> norm_num
  · refine ⟨178091, ?_, ⟨?_, ?_⟩, ?_⟩ <;> norm_num
  · refine ⟨178931, ?_, ⟨?_, ?_⟩, ?_⟩ <;> norm_num
  · refine ⟨179819, ?_, ⟨?_, ?_⟩, ?_⟩ <;> norm_num
  · refine ⟨180749, ?_, ⟨?_, ?_⟩, ?_⟩ <;> norm_num
  · refine ⟨181499, ?_, ⟨?_, ?_⟩, ?_⟩ <;> norm_num
  · refine ⟨182339, ?_, ⟨?_, ?_⟩, ?_⟩ <;> norm_num
  · refine ⟨183299, ?_, ⟨?_, ?_⟩, ?_⟩ <;> norm_num
  · refine ⟨184187, ?_, ⟨?_, ?_⟩, ?_⟩ <;> norm_num
  · refine ⟨184901, ?_, ⟨?_, ?_⟩, ?_⟩ <;> norm_num
  · refine ⟨185819, ?_, ⟨?_, ?_⟩, ?_⟩ <;> norm_num
  · refine ⟨186647, ?_, ⟨?_, ?_⟩, ?_⟩ <;> norm_num
  · refine ⟨187631, ?_, ⟨?_, ?_⟩, ?_⟩ <;> norm_num
  · refine ⟨188831, ?_, ⟨?_, ?_⟩, ?_⟩ <;> norm_num
  · refine ⟨189251, ?_, ⟨?_, ?_⟩, ?_⟩ <;> norm_num
  · refine ⟨190367, ?_, ⟨?_, ?_⟩, ?_⟩ <;> norm_num
  · refine ⟨191141, ?_, ⟨?_, ?_⟩, ?_⟩ <;> norm_num
  · refine ⟨192191, ?_, ⟨?_, ?_⟩, ?_⟩ <;> norm_num
  · refine ⟨192887, ?_, ⟨?_, ?_⟩, ?_⟩ <;> norm_num
  · refine ⟨193601, ?_, ⟨?_, ?_⟩, ?_⟩ <;> norm_num
  · refine ⟨194681, ?_, ⟨?_, ?_⟩, ?_⟩ <;> norm_num
  · refine ⟨195539, ?_, ⟨?_, ?_⟩, ?_⟩ <;> norm_num
  · refine ⟨196277, ?_, ⟨?_, ?_⟩, ?_⟩ <;> norm_num
  · refine ⟨197159, ?_, ⟨?_, ?_⟩, ?_⟩ <;> norm_num
  · refine ⟨198221, ?_, ⟨?_, ?_⟩, ?_⟩ <;> norm_num
  · refine ⟨198941, ?_, ⟨?_, ?_⟩, ?_⟩ <;> norm_num
  · refine ⟨199811, ?_, ⟨?_, ?_⟩, ?_⟩ <;> norm_num
  · refine ⟨200867, ?_, ⟨?_, ?_⟩, ?_⟩ <;> norm_num
  · refine ⟨201767, ?_, ⟨?_, ?_⟩, ?_⟩ <;> norm_num
  · refine ⟨202637, ?_, ⟨?_, ?_⟩, ?_⟩ <;> norm_num
