import OMAStatements.S_mo_181034
import Mathlib
theorem OMA.solution : type_of% @OMA.S_mo_181034.main := by
  intro G _ M h1 h2 g
  have hfin : (Subgroup.zpowers g : Set G).Finite := finite_zpowers.mpr (h1 g)
  have hle : orderOf g ≤ M := by
    have := h2 (Subgroup.zpowers g) hfin
    rwa [Nat.card_zpowers] at this
  have hpos : 0 < orderOf g := (h1 g).orderOf_pos
  exact orderOf_dvd_iff_pow_eq_one.mp (Nat.dvd_factorial hpos hle)
