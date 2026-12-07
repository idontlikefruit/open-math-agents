import OMAStatements.S_mse_5129856
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_5129856.main := by
  intro h
  unfold OMA.S_mse_5129856.count
  have key : (Finset.univ.filter (@OMA.S_mse_5129856.collides h)) =
      ((Finset.univ : Finset (Fin h → Bool)) ×ˢ ({(false,false),(true,true)} : Finset (Bool × Bool))) ∪
      (({fun _ => false} : Finset (Fin h → Bool)) ×ˢ ({(false,true),(true,false)} : Finset (Bool × Bool))) := by
    ext ⟨f, x, y⟩
    cases x <;> cases y <;>
      simp [OMA.S_mse_5129856.collides, OMA.S_mse_5129856.bit, funext_iff]
  rw [key, Finset.card_union_of_disjoint]
  · simp [Finset.card_product]
  · rw [Finset.disjoint_product]
    right
    decide
