import OMAStatements.S_mo_281987
import Mathlib

theorem mo281987_p1 {H V : Type} [Nonempty H] [Nonempty V]
    (y : H → ℝ) (x : V → ℝ) (u : H → ℝ) (v : V → ℝ) :
    (∃ a : H → ℝ, ∃ b : V → ℝ,
      ∀ i j, a i + x j / u i = b j + y i / v j) ↔
    ∀ i i' j j', (x j - x j') * ((u i)⁻¹ - (u i')⁻¹) =
      (y i - y i') * ((v j)⁻¹ - (v j')⁻¹) := by
  constructor
  · rintro ⟨a, b, h⟩ i i' j j'
    linear_combination h i j - h i' j - h i j' + h i' j'
  · intro h
    obtain ⟨i0⟩ := ‹Nonempty H›
    obtain ⟨j0⟩ := ‹Nonempty V›
    refine ⟨fun i => (x j0 / u i0 - y i0 / v j0) + y i / v j0 - x j0 / u i,
      fun j => x j / u i0 - y i0 / v j, fun i j => ?_⟩
    simp only [div_eq_mul_inv]
    linear_combination h i i0 j j0

theorem OMA.solution : type_of% @OMA.S_mo_281987.main := by
  refine ⟨fun y x u v _ _ => mo281987_p1 y x u v, ?_⟩
  have hs : (0 : ℝ) < Real.sqrt 2 := by positivity
  obtain ⟨a, b, hab⟩ := (mo281987_p1 (H := Fin 2) (V := Fin 2) ![0, 1] ![0, 1]
    ![1, Real.sqrt 2] ![1, Real.sqrt 2]).mpr (by
      intro i i' j j'
      fin_cases i <;> fin_cases i' <;> fin_cases j <;> fin_cases j' <;> simp <;> ring)
  refine ⟨![0, 1], ![0, 1], ![1, Real.sqrt 2], ![1, Real.sqrt 2], a, b, ?_, ?_, ?_, ?_, hab, ?_⟩
  · intro p q h; fin_cases p <;> fin_cases q <;> simp_all
  · intro p q h; fin_cases p <;> fin_cases q <;> simp_all
  · intro i; fin_cases i <;> simp [hs]
  · intro i; fin_cases i <;> simp [hs]
  · simpa using irrational_sqrt_two
