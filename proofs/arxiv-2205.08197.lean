import OMAStatements.S_arxiv_2205_08197
import Mathlib

namespace OMA.P_arxiv_2205_08197

open OMA.S_arxiv_2205_08197

lemma key (u v e₃ e₄ e₅ e₆ : ℤ) (h3 : e₃^2 = 1) (h4 : e₄^2 = 1) (h5 : e₅^2 = 1)
    (h6 : e₆^2 = 1) :
    3 * (10*v - 5*e₅ - 2*e₆)^2 - (-390*u + 300*v + shift e₃ e₄ e₅ e₆)^2 =
      390 * linking u v e₃ e₄ e₅ e₆ - 364 := by
  unfold linking shift
  linear_combination (-130) * h3 + 39 * h4 - 195 * h5 - 78 * h6

theorem solution_main : type_of% @OMA.S_arxiv_2205_08197.main := by
  intro n ξ₁ ξ₂ e₃ e₄ e₅ e₆ X Y h3 h4 h5 h6 _ _
  simp only
  constructor
  · rintro ⟨⟨u, v⟩, ⟨hc, hl, hX, hY⟩, _⟩
    simp only at hc hl hX hY
    have hv : (X + 5*e₅ + 2*e₆) / 10 = v := by
      rw [hX]; omega
    have hn : 300*v + shift e₃ e₄ e₅ e₆ - Y = 390 * u := by rw [hY]; ring
    rw [hv, hn]
    refine ⟨?_, ⟨v, by rw [hX]; ring⟩, ⟨u, rfl⟩, ?_⟩
    · have := key u v e₃ e₄ e₅ e₆ h3 h4 h5 h6
      rw [← hX, ← hY] at this
      rw [this, hl]; ring
    · rw [Int.mul_ediv_cancel_left u (by norm_num)]
      exact hc
  · rintro ⟨hP, ⟨k, hk⟩, ⟨m, hm⟩, hc⟩
    set v := (X + 5*e₅ + 2*e₆) / 10 with hvdef
    have hv : v = k := by rw [hvdef, hk]; omega
    rw [hm, Int.mul_ediv_cancel_left m (by norm_num)] at hc
    have hX : X = 10*v - 5*e₅ - 2*e₆ := by rw [hv]; omega
    have hY : Y = -390*m + 300*v + shift e₃ e₄ e₅ e₆ := by linarith
    refine ⟨⟨m, v⟩, ⟨hc, ?_, hX, hY⟩, ?_⟩
    · have := key m v e₃ e₄ e₅ e₆ h3 h4 h5 h6
      rw [← hX, ← hY, hP] at this
      linarith
    · rintro ⟨u', v'⟩ ⟨_, _, hX', hY'⟩
      simp only at hX' hY'
      have e1 : v' = v := by omega
      have e2 : u' = m := by subst e1; omega
      rw [e1, e2]

end OMA.P_arxiv_2205_08197

theorem OMA.solution : type_of% @OMA.S_arxiv_2205_08197.main :=
  OMA.P_arxiv_2205_08197.solution_main
