import OMAStatements.S_mo_301754
import Mathlib

-- Problem: Existence for $-\Delta u + (g(x)-\Delta u)^+\varphi(u) = f(x)$
-- Upstream: formal-conjectures statements/mo-301754.lean:0 (declaration OMA.S_mo_301754.main)
-- Credit: @shingokmg (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

theorem OMA.solution : type_of% @OMA.S_mo_301754.main := by
  intro a g f w ha
  have h1 : (0:ℝ) < 1 + a := by linarith
  constructor
  · intro h
    by_cases hgw : 0 ≤ g + w
    · rw [max_eq_right hgw] at h
      have hfg : 0 ≤ f + g := by nlinarith [mul_nonneg ha hgw]
      rw [if_pos hfg, eq_div_iff h1.ne']
      linear_combination h
    · have hlt : g + w < 0 := lt_of_not_ge hgw
      rw [max_eq_left hlt.le] at h
      have hw : w = f := by linarith
      have hfg : ¬ 0 ≤ f + g := by intro hc; linarith
      rw [if_neg hfg]; exact hw
  · intro h
    split_ifs at h with hfg
    · have hw : w * (1 + a) = f - a * g := by rw [h]; field_simp
      have hgw : 0 ≤ g + w := by
        by_contra hc
        push_neg at hc
        nlinarith [mul_neg_of_neg_of_pos hc h1]
      rw [max_eq_right hgw]
      linear_combination hw
    · have hgw : g + w < 0 := by rw [h]; linarith [lt_of_not_ge hfg]
      rw [max_eq_left hgw.le, h]; ring

