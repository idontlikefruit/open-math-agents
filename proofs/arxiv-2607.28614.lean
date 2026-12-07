import OMAStatements.S_arxiv_2607_28614
import Mathlib
open OMA.S_arxiv_2607_28614 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2607_28614.main := by
  intro p l t s hp hl ht hs x
  have hts : 0 < t + s := by linarith
  have hD : 0 < t + s - (2 * p - 1) * t := by nlinarith [hp.1, hp.2]
  have hD' : t + s - (2 * p - 1) * t ≠ 0 := hD.ne'
  have hts' : t + s ≠ 0 := hts.ne'
  constructor
  · intro h
    have h0 := congrFun h 0
    have h1 := congrFun h 1
    simp [Matrix.mulVec, dotProduct, driftMatrix, driftOffset, Fin.sum_univ_two] at h0 h1
    have e0 : x 0 = (2 * l - 1) * t * s / (t + s - (2 * p - 1) * t) := by
      rw [eq_div_iff hD.ne']
      field_simp at h0
      linarith
    ext i
    fin_cases i
    · simpa using e0
    · simp only [Fin.isValue, Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero]
      rw [eq_div_iff hD.ne']
      rw [e0] at h1
      field_simp at h1
      have h2 : (t + s) * (x 1 * (t + s - (2 * p - 1) * t) - (2 * l - 1) * s ^ 2) = 0 := by
        linear_combination -h1
      rcases mul_eq_zero.1 h2 with h3 | h3
      · exact absurd h3 hts'
      · linarith
  · intro hx
    obtain ⟨D, hDe⟩ : ∃ D, D = t + s - (2 * p - 1) * t := ⟨_, rfl⟩
    rw [← hDe] at hx
    have hDn : D ≠ 0 := by rw [hDe]; exact hD'
    subst hx
    ext i
    fin_cases i <;>
      simp [Matrix.mulVec, dotProduct, driftMatrix, driftOffset, Fin.sum_univ_two] <;>
      field_simp <;> rw [hDe] <;> ring
