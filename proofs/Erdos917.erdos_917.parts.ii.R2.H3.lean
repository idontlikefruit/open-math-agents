import OMAReductions.R_Erdos917_erdos_917_parts_ii_R2
import Mathlib

/-! Two-sided bounds `(1 - ε) g ≤ f ≤ (1 + ε) g` for every `ε > 0`, with `g ≥ 0` eventually,
give `f ~ g`. -/

namespace Erdos917Step

lemma equiv_of_bounds (f g : ℕ → ℝ) (hg : ∀ᶠ n in Filter.atTop, 0 ≤ g n)
    (hu : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in Filter.atTop, f n ≤ (1 + ε) * g n)
    (hl : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in Filter.atTop, (1 - ε) * g n ≤ f n) :
    Asymptotics.IsEquivalent Filter.atTop f g := by
  rw [Asymptotics.IsEquivalent, Asymptotics.isLittleO_iff]
  intro c hc
  filter_upwards [hg, hu c hc, hl c hc] with n h0 h1 h2
  simp only [Pi.sub_apply, Real.norm_eq_abs]
  rw [abs_of_nonneg h0, abs_sub_le_iff]
  constructor <;> nlinarith

end Erdos917Step

open Filter Asymptotics in
theorem OMA.solution : OMA.R_Erdos917_erdos_917_parts_ii_R2.H3 := by
  intro hu hl
  apply Erdos917Step.equiv_of_bounds
  · exact Filter.Eventually.of_forall (fun n => by positivity)
  · intro ε hε
    filter_upwards [hu (ε / 4) (by positivity)] with n hn
    linarith
  · intro ε hε
    filter_upwards [hl (ε / 4) (by positivity)] with n hn
    linarith
