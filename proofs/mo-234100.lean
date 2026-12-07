import OMAStatements.S_mo_234100
import Mathlib
theorem OMA.solution : type_of% @OMA.S_mo_234100.main := by
  intro p hp
  haveI : NeZero p := ⟨by omega⟩
  refine ⟨fun B hB ⟨a, ha1, haB, ha⟩ => ?_, ZMod.natCast_self p, ?_⟩
  · have h2 : ((a : ℤ) : ZMod p) = 0 := by exact_mod_cast ha
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at h2
    have h3 : p ∣ a := by exact_mod_cast h2
    have := Nat.le_of_dvd (by omega) h3
    omega
  · haveI : Fact (1 < p) := ⟨hp⟩
    exact one_ne_zero
