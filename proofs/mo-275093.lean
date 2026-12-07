import OMAStatements.S_mo_275093
import Mathlib

namespace OMA.Aux275093
open OMA.S_mo_275093

theorem walkSign_neg {V : Type} {G : SimpleGraph V} :
    ∀ {u v : V} (w : G.Walk u v), walkSign (fun _ _ => (-1 : ℤ)) w = (-1) ^ w.length
  | _, _, .nil => by simp [walkSign]
  | _, _, .cons h p => by
    rw [walkSign, walkSign_neg p, SimpleGraph.Walk.length_cons, pow_succ]; ring

end OMA.Aux275093

open OMA.Aux275093 in
theorem OMA.solution : type_of% @OMA.S_mo_275093.main := by
  intro V G hc u w
  rw [walkSign_neg]
  have c : G.Coloring Bool := hc.toColoring (by simp)
  have heven : Even w.length := (c.even_length_iff_congr w).mpr Iff.rfl
  exact heven.neg_one_pow
