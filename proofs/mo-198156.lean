import OMAStatements.S_mo_198156
import Mathlib
theorem OMA.solution : type_of% @OMA.S_mo_198156.main := by
  refine ⟨fun p q h => ?_, fun x y h => ⟨by rw [neg_sq]; exact h, ?_⟩⟩
  · simp only [Prod.mk.injEq, neg_inj] at h
    exact Prod.ext h.1 h.2
  · constructor
    · intro hy
      have y0 : y = 0 := by linarith
      subst y0
      have hx2 : x ^ 2 = 1 := by linarith
      have hm : (x - 1) * (x + 1) = 0 := by ring_nf; linarith
      rcases mul_eq_zero.mp hm with h1 | h1
      · exact ⟨Or.inl (by linarith), rfl⟩
      · exact ⟨Or.inr (by linarith), rfl⟩
    · rintro ⟨_, rfl⟩
      simp
