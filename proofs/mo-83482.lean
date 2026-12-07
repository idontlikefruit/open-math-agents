import OMAStatements.S_mo_83482
import Mathlib

-- Problem: Conditioning on the current value of a stochastic process
-- Upstream: formal-conjectures statements/mo-83482.lean:0 (declaration OMA.S_mo_83482.main)
-- Credit: @shingokmg (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

theorem OMA.solution : type_of% @OMA.S_mo_83482.main := by
  refine ⟨fun t ht => ?_, fun z hz0 hzt δ hδ => ?_⟩
  · simp only [Bool.false_eq_true, if_false, if_true]
    exact ht.ne
  · refine ⟨δ / 2, by linarith, by linarith, ?_⟩
    rw [hzt (δ / 2) (by linarith) true, hz0 true]
    norm_num

