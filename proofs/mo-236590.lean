import OMAStatements.S_mo_236590
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_236590.main := by
  intro K _ c₀ c₁ c₂ c₃ u v hu
  have hu4 : u ^ 4 ≠ 0 := pow_ne_zero _ hu
  have hL : (v / u ^ 2) ^ 2 = v ^ 2 / u ^ 4 := by
    rw [div_pow, ← pow_mul]
  have hR : (1 / u) * (c₀ + c₁ / u + c₂ / u ^ 2 + c₃ / u ^ 3)
      = (c₀ * u ^ 3 + c₁ * u ^ 2 + c₂ * u + c₃) / u ^ 4 := by
    rw [eq_div_iff hu4]
    field_simp
  rw [hL, hR]
  exact div_left_inj' hu4
