import OMAStatements.S_mo_328425
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_328425.main := by
  intro G H _ _ K _ L _ f h hs
  constructor
  · rw [← MonoidHom.ker_eq_bot_iff, eq_bot_iff]
    intro x hx
    induction x using QuotientGroup.induction_on with
    | H g =>
      rw [MonoidHom.mem_ker, QuotientGroup.map_mk, QuotientGroup.eq_one_iff] at hx
      rw [Subgroup.mem_bot, QuotientGroup.eq_one_iff, h]; exact hx
  · intro y
    obtain ⟨g, hg⟩ := hs y
    exact ⟨g, by simpa using hg⟩
