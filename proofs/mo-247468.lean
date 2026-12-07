import OMAStatements.S_mo_247468
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_247468.main := by
  intro s μ hs hμ hμ1
  have hs0 : s ≠ 0 := hs.ne'
  refine ⟨?_, ?_⟩
  · rw [div_mul_cancel₀ _ hs0, show 1 - μ - 1 = -μ by ring, abs_neg, abs_of_nonneg hμ]
  · intro w hw
    have h1 := (abs_le.mp hw).1
    have h2 : (1 - μ) / s ≤ w := by
      rw [div_le_iff₀ hs]
      linarith
    have h3 : 0 ≤ (1 - μ) / s := div_nonneg (by linarith) hs.le
    rw [abs_of_nonneg h3]
    exact h2.trans (le_abs_self w)
