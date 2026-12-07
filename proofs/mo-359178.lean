import OMAStatements.S_mo_359178
import Mathlib

namespace OMA.P359178

open OMA.S_mo_359178 Polynomial

def Am {R : Type} [CommRing R] (e : R) : Mat R := !![0, 0, 0; 1, e, 0; 0, 0, -e]
def Bm {R : Type} [CommRing R] (e : R) : Mat R := !![0, 0, 0; 0, 0, 0; 1, -e, 0]

theorem first_cols {R : Type} [CommRing R] (e : R) :
    (∀ i, Am e i 0 = if i = 1 then 1 else 0) ∧ (∀ i, Bm e i 0 = if i = 2 then 1 else 0) := by
  constructor <;> intro i <;> fin_cases i <;> simp [Am, Bm]

theorem comm_of {R : Type} [CommRing R] (e : R) (he : e ^ 2 = 0) : Am e * Bm e = Bm e * Am e := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Am, Bm, Matrix.mul_apply, Fin.sum_univ_three] <;> linear_combination 2 * he

theorem trace1 {R : Type} [CommRing R] (e u v : R) :
    Matrix.trace ((u • Am e + v • Bm e) ^ 1) = 0 := by
  simp [Am, Bm, Matrix.trace_fin_three]

theorem trace2 {R : Type} [CommRing R] (e u v : R) (he : e ^ 2 = 0) :
    Matrix.trace ((u • Am e + v • Bm e) ^ 2) = 0 := by
  simp [Am, Bm, Matrix.trace_fin_three, pow_two, Matrix.mul_apply, Fin.sum_univ_three]
  linear_combination 2 * u ^ 2 * he

theorem trace3 {R : Type} [CommRing R] (e u v : R) :
    Matrix.trace ((u • Am e + v • Bm e) ^ 3) = 0 := by
  simp [Am, Bm, Matrix.trace_fin_three, pow_succ, Matrix.mul_apply, Fin.sum_univ_three]

noncomputable def e2 : J 2 := q 2 X
noncomputable def e3 : J 3 := q 3 X

theorem e2_sq : e2 ^ 2 = 0 := by
  unfold e2
  rw [← map_pow]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)

theorem e3_cube : e3 ^ 3 = 0 := by
  unfold e3
  rw [← map_pow]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)

theorem six_e3_sq : (6 : J 3) * e3 ^ 2 ≠ 0 := by
  unfold e3
  rw [← map_pow, ← map_ofNat (q 3) 6, ← map_mul]
  intro h
  have h2 := Ideal.Quotient.eq_zero_iff_mem.mp h
  rw [Ideal.mem_span_singleton, Polynomial.X_pow_dvd_iff] at h2
  have := h2 2 (by norm_num)
  simp at this

theorem red_q (p : ℂ[X]) : red (q 3 p) = q 2 p := rfl

theorem red_e3 : red e3 = e2 := rfl

theorem lift_eq (x y : J 3) (h : red x = red y) : ∃ z, x = y + e3 ^ 2 * z := by
  obtain ⟨P, rfl⟩ := Ideal.Quotient.mk_surjective x
  obtain ⟨Q, rfl⟩ := Ideal.Quotient.mk_surjective y
  have h' : q 2 P = q 2 Q := h
  have hm : P - Q ∈ Ideal.span ({(X : ℂ[X]) ^ 2} : Set ℂ[X]) :=
    Ideal.Quotient.eq.mp h'
  obtain ⟨R, hR⟩ := Ideal.mem_span_singleton.mp hm
  refine ⟨q 3 R, ?_⟩
  have : P = Q + X ^ 2 * R := by rw [← hR]; ring
  show q 3 P = q 3 Q + e3 ^ 2 * q 3 R
  rw [this, map_add, map_mul, map_pow]
  rfl

theorem map_Am : (Am e3).map red = Am e2 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Am, red_e3]

theorem map_Bm : (Bm e3).map red = Bm e2 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Bm, red_e3]

end OMA.P359178

open OMA.P359178 OMA.S_mo_359178 in
theorem OMA.solution : type_of% @OMA.S_mo_359178.main := by
  refine ⟨Am e2, Bm e2, ⟨(first_cols e2).1, (first_cols e2).2, comm_of e2 e2_sq, ?_⟩, ?_⟩
  · intro u v k
    fin_cases k
    · exact trace1 e2 u v
    · exact trace2 e2 u v e2_sq
    · exact trace3 e2 u v
  · rintro ⟨C, D, ⟨_, _, hCD, htr⟩, hC, hD⟩
    have hC' : ∀ i j, ∃ z, C i j = Am e3 i j + e3 ^ 2 * z := by
      intro i j
      apply lift_eq
      have := congrFun (congrFun hC i) j
      rw [← map_Am] at this
      exact this
    have hD' : ∀ i j, ∃ z, D i j = Bm e3 i j + e3 ^ 2 * z := by
      intro i j
      apply lift_eq
      have := congrFun (congrFun hD i) j
      rw [← map_Bm] at this
      exact this
    choose Z hZ using hC'
    choose Y hY using hD'
    have h1 := congrFun (congrFun hCD 2) 1
    have h2 : Matrix.trace (C * C) = 0 := by
      have := htr 1 0 1
      have hz : ∀ M : Mat (J 3), (0 : J 3) • M = 0 := fun M => by ext i j; simp
      have ho : ∀ M : Mat (J 3), (1 : J 3) • M = M := fun M => by ext i j; simp
      rw [hz, ho, add_zero] at this
      simpa [pow_two] using this
    simp only [Matrix.mul_apply, Fin.sum_univ_three, hZ, hY] at h1
    simp only [Matrix.trace_fin_three, Matrix.mul_apply, Fin.sum_univ_three, hZ] at h2
    simp [Am, Bm] at h1 h2
    have h3 := e3_cube
    have h4 : e3 ^ 4 = 0 := by rw [pow_succ, h3, zero_mul]
    apply six_e3_sq
    linear_combination (norm := skip) h2 + 2 * h1
    ring_nf
    simp only [h3, h4, zero_mul, add_zero, sub_zero, zero_add, zero_sub, neg_zero]
