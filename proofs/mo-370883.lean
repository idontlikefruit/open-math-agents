import OMAStatements.S_mo_370883
import Mathlib

open Polynomial

namespace OMA.Aux370883

def E1 : Matrix (Fin 3) (Fin 3) ℝ := !![1, 0, 0; 0, -1, 0; 0, 0, 0]

def E2 : Matrix (Fin 3) (Fin 3) ℝ := !![0, 1, 0; 1, 0, 0; 0, 0, 0]

lemma combo (x y : ℝ) : x • E1 + y • E2 = !![x, y, 0; y, -x, 0; 0, 0, 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [E1, E2]

lemma charpoly_combo (x y r : ℝ) (hr : r ^ 2 = x ^ 2 + y ^ 2) :
    (!![x, y, 0; y, -x, 0; 0, 0, 0] : Matrix (Fin 3) (Fin 3) ℝ).charpoly
      = (X - C (-r)) * (X - C 0) * (X - C r) := by
  have hC : (C r : ℝ[X]) ^ 2 = C x ^ 2 + C y ^ 2 := by
    rw [← C_pow, hr, C_add, C_pow, C_pow]
  rw [Matrix.charpoly, Matrix.det_fin_three]
  simp [Matrix.charmatrix_apply]
  first
    | linear_combination (X : ℝ[X]) * hC
    | linear_combination (-(X : ℝ[X])) * hC

lemma sum_eq (c : Fin 2 → ℝ) : (∑ i, c i • ![E1, E2] i) = c 0 • E1 + c 1 • E2 := by
  rw [Fin.sum_univ_two]
  rfl

end OMA.Aux370883

theorem OMA.solution : type_of% @OMA.S_mo_370883.main := by
  have hli : LinearIndependent ℝ ![OMA.Aux370883.E1, OMA.Aux370883.E2] := by
    rw [LinearIndependent.pair_iff]
    intro s t h
    have h00 := congrFun (congrFun h 0) 0
    have h01 := congrFun (congrFun h 0) 1
    simp [OMA.Aux370883.E1, OMA.Aux370883.E2] at h00 h01
    exact ⟨h00, h01⟩
  refine ⟨Submodule.span ℝ (Set.range ![OMA.Aux370883.E1, OMA.Aux370883.E2]), ?_, ?_, ?_⟩
  · rw [finrank_span_eq_card hli]
    simp
  · intro A hA
    obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hA
    rw [OMA.Aux370883.sum_eq, OMA.Aux370883.combo]
    constructor
    · apply Matrix.IsSymm.ext
      intro i j
      fin_cases i <;> fin_cases j <;> simp
    · simp [Matrix.trace_fin_three]
  · intro A hA hne
    obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hA
    rw [OMA.Aux370883.sum_eq, OMA.Aux370883.combo] at hne ⊢
    have hpos : 0 < c 0 ^ 2 + c 1 ^ 2 := by
      by_contra hle
      have hle' := not_lt.mp hle
      have h0 : c 0 ^ 2 = 0 := by nlinarith [sq_nonneg (c 0), sq_nonneg (c 1)]
      have h1 : c 1 ^ 2 = 0 := by nlinarith [sq_nonneg (c 0), sq_nonneg (c 1)]
      have h0' : c 0 = 0 := (pow_eq_zero_iff two_ne_zero).mp h0
      have h1' : c 1 = 0 := (pow_eq_zero_iff two_ne_zero).mp h1
      apply hne
      rw [h0', h1']
      ext i j
      fin_cases i <;> fin_cases j <;> simp
    refine ⟨-Real.sqrt (c 0 ^ 2 + c 1 ^ 2), 0, Real.sqrt (c 0 ^ 2 + c 1 ^ 2), ?_, ?_, ?_⟩
    · have hs := Real.sqrt_pos.mpr hpos
      linarith
    · exact Real.sqrt_pos.mpr hpos
    · exact OMA.Aux370883.charpoly_combo _ _ _ (Real.sq_sqrt hpos.le)
