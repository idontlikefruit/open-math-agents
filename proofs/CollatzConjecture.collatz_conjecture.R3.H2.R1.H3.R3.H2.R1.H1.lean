import OMAReductions.R_CollatzConjecture_collatz_conjecture_R3_H2_R1_H3_R3_H2_R1
import Mathlib

-- Credit: @Oceanswave

/-!
# Proof of `CollatzConjecture.collatz_conjecture.R3.H2.R1.H3.R3.H2.R1.H1`

Any finite set `S` of positive integers coprime to `6` splits into residue classes `1 mod 6` and
`5 mod 6`, so by the fifth-power convexity inequality `S.card ^ 5 ≤ 16 * (S1.card ^ 5 + S5.card ^ 5)`.
-/

theorem OMA.solution :
    OMA.R_CollatzConjecture_collatz_conjecture_R3_H2_R1_H3_R3_H2_R1.H1 := by
  intro S hS
  set S1 := S.filter (fun m => m % 6 = 1)
  set S5 := S.filter (fun m => m % 6 = 5)
  have hdisj : Disjoint S1 S5 := by
    rw [Finset.disjoint_left]
    intro m hm1 hm5
    have h1 := (Finset.mem_filter.mp hm1).2
    have h5 := (Finset.mem_filter.mp hm5).2
    omega
  have hunion : S1 ∪ S5 = S := by
    ext m
    simp only [Finset.mem_union, Finset.mem_filter, S1, S5]
    constructor
    · rintro (⟨hm, _⟩ | ⟨hm, _⟩) <;> exact hm
    · intro hm
      obtain ⟨h2, h3⟩ := hS m hm
      have h3' : m % 3 ≠ 0 := fun h => h3 (Nat.dvd_of_mod_eq_zero h)
      have h6 : m % 6 = 1 ∨ m % 6 = 5 := by omega
      rcases h6 with h6 | h6
      · exact Or.inl ⟨hm, h6⟩
      · exact Or.inr ⟨hm, h6⟩
  have hcard : S.card = S1.card + S5.card := by
    rw [← hunion, Finset.card_union_of_disjoint hdisj]
  rw [hcard]
  have hid :
      16 * ((S1.card : ℤ) ^ 5 + (S5.card : ℤ) ^ 5) - ((S1.card : ℤ) + (S5.card : ℤ)) ^ 5 =
        5 * ((S1.card : ℤ) - (S5.card : ℤ)) ^ 2 *
          (3 * (S1.card : ℤ) ^ 3 + 5 * (S1.card : ℤ) ^ 2 * (S5.card : ℤ) +
            5 * (S1.card : ℤ) * (S5.card : ℤ) ^ 2 + 3 * (S5.card : ℤ) ^ 3) := by
    ring
  have hnonneg :
      (0 : ℤ) ≤
        5 * ((S1.card : ℤ) - (S5.card : ℤ)) ^ 2 *
          (3 * (S1.card : ℤ) ^ 3 + 5 * (S1.card : ℤ) ^ 2 * (S5.card : ℤ) +
            5 * (S1.card : ℤ) * (S5.card : ℤ) ^ 2 + 3 * (S5.card : ℤ) ^ 3) := by
    positivity
  have hle :
      ((S1.card : ℤ) + (S5.card : ℤ)) ^ 5 ≤ 16 * ((S1.card : ℤ) ^ 5 + (S5.card : ℤ) ^ 5) := by
    linarith
  exact_mod_cast hle
