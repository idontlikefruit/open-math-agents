import OMAStatements.S_mo_490973
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_490973.main := by
  intro C _ F c hc
  constructor
  intro Z g h hgh
  apply hc.hom_ext
  intro n
  have e := c.w (Quiver.Hom.op (SimplexCategory.const (SimplexCategory.mk 0) n.unop 0))
  rw [← e, CategoryTheory.Category.assoc, CategoryTheory.Category.assoc, hgh]
