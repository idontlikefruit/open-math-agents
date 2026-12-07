import OMAReductions.R_oeis_a223088_R1

namespace OMA.P_oeis_a223088_R1_H1

open OMA.S_oeis_a223088

private def checkSteps (v : ℕ) : ℕ → Bool
  | 0 => true
  | k + 1 => decide (v ≠ 82) && checkSteps (f v) k

private lemma checkSteps_sound : ∀ (k : ℕ) (v : ℕ), checkSteps v k = true →
    ∀ j < k, f^[j] v ≠ 82
  | 0, _, _, _, hj => by omega
  | k + 1, v, h, j, hj => by
    simp only [checkSteps, Bool.and_eq_true, decide_eq_true_eq] at h
    cases j with
    | zero => simpa using h.1
    | succ j' =>
      rw [Function.iterate_succ_apply]
      exact checkSteps_sound k (f v) h.2 j' (by omega)

set_option maxRecDepth 2000 in
private lemma check_ok : checkSteps (f 82) 300 = true := by rfl

end OMA.P_oeis_a223088_R1_H1

theorem OMA.solution : OMA.R_oeis_a223088_R1.H1 := by
  intro n hle h2
  have h1 : OMA.S_oeis_a223088.a 1 = 82 := rfl
  rw [h1]
  unfold OMA.S_oeis_a223088.a
  have hsub : n - 1 = (n - 2) + 1 := by omega
  rw [hsub, Function.iterate_succ_apply]
  exact OMA.P_oeis_a223088_R1_H1.checkSteps_sound 300 (OMA.S_oeis_a223088.f 82)
    OMA.P_oeis_a223088_R1_H1.check_ok (n - 2) (by omega)
