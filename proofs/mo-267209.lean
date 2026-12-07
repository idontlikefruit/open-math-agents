import OMAStatements.S_mo_267209
import Mathlib

/-!
Case analysis on p and q. When the sum is < 1, either p ≥ 4 (deficit ≥ 1/4), or p = 3
(r ≥ 4 if q = 3, deficit ≥ 1/12; q ≥ 4, deficit ≥ 1/6), or p = 2 (q = 3 forces r ≥ 7,
deficit ≥ 1/42; q = 4 forces r ≥ 5, deficit ≥ 1/20; q ≥ 5, deficit ≥ 1/10). Each case
bounds the reciprocals from the integer bounds and concludes by linarith.
-/

theorem OMA.solution : type_of% @OMA.S_mo_267209.main := by
  refine ⟨fun p q r hp hpq hqr h => ?_, by norm_num⟩
  have up : ∀ (n : ℕ) (k : ℚ), 0 < k → k ≤ n → 1 / (n : ℚ) ≤ 1 / k := fun n k hk hkn =>
    one_div_le_one_div_of_le hk hkn
  have lo : ∀ (n : ℕ) (k : ℚ), 0 < (n : ℚ) → (n : ℚ) ≤ k → 1 / k ≤ 1 / (n : ℚ) :=
    fun n k hn hnk => one_div_le_one_div_of_le hn hnk
  have hp0 : (0 : ℚ) < p := by exact_mod_cast (show 0 < p by omega)
  have hq0 : (0 : ℚ) < q := by exact_mod_cast (show 0 < q by omega)
  have hr0 : (0 : ℚ) < r := by exact_mod_cast (show 0 < r by omega)
  rcases (show p = 2 ∨ p = 3 ∨ 4 ≤ p by omega) with hp' | hp' | hp'
  · have e1 := lo p 2 hp0 (by exact_mod_cast hp'.le)
    have e1' := up p 2 (by norm_num) (by exact_mod_cast hp'.ge)
    rcases (show q = 2 ∨ q = 3 ∨ q = 4 ∨ 5 ≤ q by omega) with hq' | hq' | hq' | hq'
    · have e2 := lo q 2 hq0 (by exact_mod_cast hq'.le)
      have e3 : (0 : ℚ) ≤ 1 / r := by positivity
      linarith
    · have e2 := up q 3 (by norm_num) (by exact_mod_cast hq'.ge)
      rcases (show r ≤ 6 ∨ 7 ≤ r by omega) with hr' | hr'
      · have e3 := lo q 3 hq0 (by exact_mod_cast hq'.le)
        have e4 := lo r 6 hr0 (by exact_mod_cast hr')
        linarith
      · have e4 := up r 7 (by norm_num) (by exact_mod_cast hr')
        linarith
    · rcases (show r ≤ 4 ∨ 5 ≤ r by omega) with hr' | hr'
      · have e2 := lo q 4 hq0 (by exact_mod_cast hq'.le)
        have e4 := lo r 4 hr0 (by exact_mod_cast hr')
        linarith
      · have e2 := up q 4 (by norm_num) (by exact_mod_cast hq'.ge)
        have e4 := up r 5 (by norm_num) (by exact_mod_cast hr')
        linarith
    · have e2 := up q 5 (by norm_num) (by exact_mod_cast hq')
      have e4 := up r 5 (by norm_num) (by exact_mod_cast (hq'.trans hqr))
      linarith
  · have e1 := up p 3 (by norm_num) (by exact_mod_cast hp'.ge)
    rcases (show q = 3 ∨ 4 ≤ q by omega) with hq' | hq'
    · have e2 := up q 3 (by norm_num) (by exact_mod_cast hq'.ge)
      rcases (show r ≤ 3 ∨ 4 ≤ r by omega) with hr' | hr'
      · have e0 := lo p 3 hp0 (by exact_mod_cast hp'.le)
        have e3 := lo q 3 hq0 (by exact_mod_cast hq'.le)
        have e4 := lo r 3 hr0 (by exact_mod_cast hr')
        linarith
      · have e4 := up r 4 (by norm_num) (by exact_mod_cast hr')
        linarith
    · have e2 := up q 4 (by norm_num) (by exact_mod_cast hq')
      have e4 := up r 4 (by norm_num) (by exact_mod_cast (hq'.trans hqr))
      linarith
  · have e1 := up p 4 (by norm_num) (by exact_mod_cast hp')
    have e2 := up q 4 (by norm_num) (by exact_mod_cast (hp'.trans hpq))
    have e4 := up r 4 (by norm_num) (by exact_mod_cast ((hp'.trans hpq).trans hqr))
    linarith
