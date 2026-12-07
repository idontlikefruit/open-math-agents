import OMAStatements.S_mo_332592
import Mathlib

/-!
# Proof of MathOverflow 332592

Direct verification of `OMA.S_mo_332592.main`: for `0 ≤ a ≤ 1` and `0 ≤ ε`,
`{x ∈ [0, 1] | ∃ y ∈ [0, a], |x - y| ≤ ε} = [0, min 1 (a + ε)]`, using `y = min x a`
for the inclusion `⊇`, and its Lebesgue volume is `ENNReal.ofReal (min 1 (a + ε))`.
-/

namespace OMA.P_mo_332592

open MeasureTheory

private lemma main_proof : ∀ a ε : ℝ, 0 ≤ a → a ≤ 1 → 0 ≤ ε →
    let E := {x : ℝ | x ∈ Set.Icc 0 1 ∧ ∃ y ∈ Set.Icc 0 a, |x - y| ≤ ε}
    E = Set.Icc 0 (min 1 (a + ε)) ∧ volume E = ENNReal.ofReal (min 1 (a + ε)) := by
  intro a ε ha0 ha1 hε
  dsimp only
  have hE : {x : ℝ | x ∈ Set.Icc 0 1 ∧ ∃ y ∈ Set.Icc 0 a, |x - y| ≤ ε} =
      Set.Icc 0 (min 1 (a + ε)) := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_Icc, le_min_iff]
    constructor
    · rintro ⟨⟨hx0, hx1⟩, y, ⟨hy0, hya⟩, hxy⟩
      rw [abs_le] at hxy
      exact ⟨hx0, hx1, by linarith⟩
    · rintro ⟨hx0, hx1, hxa⟩
      refine ⟨⟨hx0, hx1⟩, ?_⟩
      by_cases hle : x ≤ a
      · refine ⟨x, ⟨hx0, hle⟩, ?_⟩
        simpa using hε
      · refine ⟨a, ⟨ha0, le_rfl⟩, ?_⟩
        rw [abs_le]
        constructor <;> linarith
  refine ⟨hE, ?_⟩
  rw [hE, Real.volume_Icc, sub_zero]

end OMA.P_mo_332592

/-- Affirmative proof of `OMA.S_mo_332592.main`. -/
theorem OMA.solution : type_of% @OMA.S_mo_332592.main := OMA.P_mo_332592.main_proof
