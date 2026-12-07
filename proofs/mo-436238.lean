import OMAStatements.S_mo_436238
import Mathlib
open OMA.S_mo_436238 Set
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_436238.main) := by
  intro H
  refine (H ℝ (Icc (-1) 1) (· ^ 2) isCompact_Icc (fun x hx => ⟨univ, isOpen_univ, trivial, (· ^ 2 - 1), by fun_prop, fun he => ?_, fun y _ => by simp [frontier_Icc, sub_eq_zero, or_comm]⟩) ⟨by fun_prop, fun x _ v hv => by simpa (disch := fun_prop) [Hess] using hv 1⟩ (-1) (1/2) (by norm_num) (fun x hx => ?_)).elim fun e => ?_
  · have := DFunLike.congr_fun he 1
    rw [fderiv_apply_one_eq_deriv] at this
    simp [frontier_Icc] at hx this
    rcases hx with rfl | rfl <;> norm_num at this
  · obtain rfl | rfl : x = -1 ∨ x = 1 := by simpa [frontier_Icc] using hx.1
    all_goals norm_num
  · nlinarith [e.invFun ⟨0, by norm_num⟩ |>.2.2, (e.invFun ⟨0, by norm_num⟩).1 ^ 2 |> sq_nonneg]
