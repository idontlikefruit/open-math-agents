import OMAStatements.S_mo_218827
import Mathlib

/-!
# Proof for MathOverflow 218827

Proves `OMA.S_mo_218827.main`: every nearest-neighbor step `(dx, dy)` in `{±e₁, ±e₂}`
satisfies `(dx + dy) % 2 = 1`, so the parity of the coordinate sum matches `steps.length % 2`.
Hence returning to the origin forces `steps.length` to be even.
-/

namespace OMA.P_mo_218827

private lemma sum_mod_two_eq :
    ∀ steps : List (ℤ × ℤ),
      (∀ v ∈ steps, v = (1, 0) ∨ v = (-1, 0) ∨ v = (0, 1) ∨ v = (0, -1)) →
      (steps.map (fun v => v.1 + v.2)).sum % 2 = (steps.length : ℤ) % 2
  | [], _ => rfl
  | v :: rest, h => by
    have hv := h v (by simp)
    have hrest := sum_mod_two_eq rest (fun w hw => h w (by simp [hw]))
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
    rcases hv with rfl | rfl | rfl | rfl <;> omega

private theorem proof_main : ∀ steps : List (ℤ × ℤ),
    (∀ v ∈ steps, v = (1, 0) ∨ v = (-1, 0) ∨ v = (0, 1) ∨ v = (0, -1)) →
    (steps.map (fun v => v.1 + v.2)).sum = 0 →
    (steps.length : ℤ) % 2 = 0 := by
  intro steps hsteps hsum
  have hmod := sum_mod_two_eq steps hsteps
  omega

end OMA.P_mo_218827

/-- Proves `OMA.S_mo_218827.main`. -/
theorem OMA.solution : type_of% @OMA.S_mo_218827.main :=
  OMA.P_mo_218827.proof_main
