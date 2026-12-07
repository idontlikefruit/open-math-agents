import OMAStatements.S_mo_254397
import Mathlib

open CategoryTheory in
theorem OMA.solution : type_of% @OMA.S_mo_254397.main := by
  intro d G M _ _ _ _ _ _ _ _ _ n c₁ c₂ h
  intro q target
  have key : ∀ c : ((OMA.S_mo_254397.integerChains.obj (TopCat.of M)).cycles n : Type _),
      target.homologyπ n (HomologicalComplex.cyclesMap q n c) =
        HomologicalComplex.homologyMap q n
          ((OMA.S_mo_254397.integerChains.obj (TopCat.of M)).homologyπ n c) := by
    intro c
    first
    | (rw [← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply,
        HomologicalComplex.homologyπ_naturality])
    | simp
  rw [key, key, h]
