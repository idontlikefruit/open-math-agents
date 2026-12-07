import OMAStatements.S_mo_153627
import Mathlib

/-!
Take q = p.map some - proj none, so q v = p (v ∘ some) - v none, which vanishes exactly on the
graph. Then the graph is Diophantine with no dummy variables (Dioph.of_no_dummies).
-/

theorem OMA.solution : type_of% @OMA.S_mo_153627.main := by
  intro α p
  have h : ∀ v : Option α → ℕ, p (v ∘ some) = (v none : ℤ) ↔
      (Poly.map (some : α → Option α) p - Poly.proj (none : Option α) : Poly (Option α)) v = 0 := by
    intro v
    rw [Poly.sub_apply, Poly.map_apply, Poly.proj_apply, sub_eq_zero]
  exact ⟨_, h, Dioph.of_no_dummies _ _ h⟩
