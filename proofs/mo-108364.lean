import OMAStatements.S_mo_108364
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_108364.main := by
  intro steps
  induction steps with
  | nil => intro _; simp
  | cons a l ih =>
    intro h
    have ih' := ih (fun v hv => h v (List.mem_cons_of_mem a hv))
    have ha := h a List.mem_cons_self
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    push_cast
    generalize (List.map (fun v : ℤ × ℤ => v.1 + v.2) l).sum = S at ih' ⊢
    rcases ha with rfl | rfl | rfl | rfl <;> omega
