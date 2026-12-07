import OMAReductions.R_oeis_a223732_R1_H2_R1_H1_R1

-- Step oeis-a223732.R1.H2.R1.H1.R1.H1
-- Credit: @shingokmg
open OMA.S_oeis_a223732 in
lemma oma_not_term (n a b c d e f : ℕ)
    (h1 : 0 < a ∧ a ≤ b ∧ b ≤ c ∧ a ^ 2 + b ^ 2 + c ^ 2 = n ∧ Nat.gcd a (Nat.gcd b c) = 1)
    (h2 : 0 < d ∧ d ≤ e ∧ e ≤ f ∧ d ^ 2 + e ^ 2 + f ^ 2 = n ∧ Nat.gcd d (Nat.gcd e f) = 1)
    (hne : a ≠ d) : ¬ IsTerm n := by
  rintro ⟨_, h⟩
  obtain ⟨x, hx⟩ := Set.encard_eq_one.mp h
  have m1 : (a, b, c) ∈ reps n := h1
  have m2 : (d, e, f) ∈ reps n := h2
  rw [hx] at m1 m2
  have := m1.trans m2.symm
  simp only [Prod.mk.injEq] at this
  exact hne this.1

theorem OMA.solution : OMA.R_oeis_a223732_R1_H2_R1_H1_R1.H1 := by
  intro n h1 h2 h3
  interval_cases n
  · omega
  · omega
  · exact oma_not_term _ 5 13 53 13 25 47 (by norm_num) (by norm_num) (by norm_num)
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact oma_not_term _ 5 31 45 7 19 51 (by norm_num) (by norm_num) (by norm_num)
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact oma_not_term _ 9 27 47 21 27 43 (by norm_num) (by norm_num) (by norm_num)
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact oma_not_term _ 1 1 55 7 13 53 (by norm_num) (by norm_num) (by norm_num)
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact oma_not_term _ 1 3 55 3 25 49 (by norm_num) (by norm_num) (by norm_num)
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact oma_not_term _ 1 21 51 3 3 55 (by norm_num) (by norm_num) (by norm_num)
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact oma_not_term _ 1 5 55 5 25 49 (by norm_num) (by norm_num) (by norm_num)
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact oma_not_term _ 3 5 55 5 15 53 (by norm_num) (by norm_num) (by norm_num)
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact oma_not_term _ 5 21 51 9 31 45 (by norm_num) (by norm_num) (by norm_num)
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact oma_not_term _ 1 7 55 5 29 47 (by norm_num) (by norm_num) (by norm_num)
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact oma_not_term _ 3 7 55 7 15 53 (by norm_num) (by norm_num) (by norm_num)
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact oma_not_term _ 7 21 51 15 29 45 (by norm_num) (by norm_num) (by norm_num)
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact oma_not_term _ 1 17 53 5 7 55 (by norm_num) (by norm_num) (by norm_num)
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact oma_not_term _ 1 9 55 3 17 53 (by norm_num) (by norm_num) (by norm_num)
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact oma_not_term _ 1 33 45 3 9 55 (by norm_num) (by norm_num) (by norm_num)
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact oma_not_term _ 5 17 53 7 7 55 (by norm_num) (by norm_num) (by norm_num)
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact oma_not_term _ 1 23 51 5 9 55 (by norm_num) (by norm_num) (by norm_num)
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact oma_not_term _ 3 23 51 5 33 45 (by norm_num) (by norm_num) (by norm_num)
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact oma_not_term _ 1 11 55 7 17 53 (by norm_num) (by norm_num) (by norm_num)
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact oma_not_term _ 3 11 55 5 23 51 (by norm_num) (by norm_num) (by norm_num)
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact oma_not_term _ 7 33 45 11 21 51 (by norm_num) (by norm_num) (by norm_num)
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact oma_not_term _ 1 19 53 5 11 55 (by norm_num) (by norm_num) (by norm_num)
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact oma_not_term _ 3 19 53 7 23 51 (by norm_num) (by norm_num) (by norm_num)
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact oma_not_term _ 9 9 55 15 19 51 (by norm_num) (by norm_num) (by norm_num)
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact oma_not_term _ 1 13 55 5 19 53 (by norm_num) (by norm_num) (by norm_num)
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact oma_not_term _ 1 39 41 3 13 55 (by norm_num) (by norm_num) (by norm_num)
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact oma_not_term _ 3 39 41 9 23 51 (by norm_num) (by norm_num) (by norm_num)
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact oma_not_term _ 1 37 43 5 13 55 (by norm_num) (by norm_num) (by norm_num)
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact oma_not_term _ 1 25 51 3 37 43 (by norm_num) (by norm_num) (by norm_num)
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact oma_not_term _ 3 25 51 11 33 45 (by norm_num) (by norm_num) (by norm_num)
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact oma_not_term _ 1 29 49 5 37 43 (by norm_num) (by norm_num) (by norm_num)
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact oma_not_term _ 1 1 57 3 29 49 (by norm_num) (by norm_num) (by norm_num)
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact oma_not_term _ 1 3 57 3 15 55 (by norm_num) (by norm_num) (by norm_num)
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact oma_not_term _ 5 29 49 7 37 43 (by norm_num) (by norm_num) (by norm_num)
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact oma_not_term _ 1 5 57 5 21 53 (by norm_num) (by norm_num) (by norm_num)
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact oma_not_term _ 3 5 57 9 39 41 (by norm_num) (by norm_num) (by norm_num)
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact oma_not_term _ 7 29 49 11 19 53 (by norm_num) (by norm_num) (by norm_num)
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact oma_not_term _ 1 7 57 5 5 57 (by norm_num) (by norm_num) (by norm_num)
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact oma_not_term _ 3 7 57 9 25 51 (by norm_num) (by norm_num) (by norm_num)
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact oma_not_term _ 1 17 55 11 13 55 (by norm_num) (by norm_num) (by norm_num)
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact oma_not_term _ 3 17 55 5 7 57 (by norm_num) (by norm_num) (by norm_num)
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact oma_not_term _ 1 9 57 9 15 55 (by norm_num) (by norm_num) (by norm_num)
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact oma_not_term _ 1 23 53 5 17 55 (by norm_num) (by norm_num) (by norm_num)
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact oma_not_term _ 3 23 53 7 7 57 (by norm_num) (by norm_num) (by norm_num)
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact oma_not_term _ 5 9 57 15 23 51 (by norm_num) (by norm_num) (by norm_num)
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact oma_not_term _ 1 31 49 5 23 53 (by norm_num) (by norm_num) (by norm_num)
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact oma_not_term _ 1 11 57 3 31 49 (by norm_num) (by norm_num) (by norm_num)
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact oma_not_term _ 3 11 57 7 9 57 (by norm_num) (by norm_num) (by norm_num)
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact oma_not_term _ 1 19 55 5 31 49 (by norm_num) (by norm_num) (by norm_num)
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact oma_not_term _ 1 37 45 3 19 55 (by norm_num) (by norm_num) (by norm_num)
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact oma_not_term _ 3 37 45 17 33 45 (by norm_num) (by norm_num) (by norm_num)
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact oma_not_term _ 5 19 55 7 31 49 (by norm_num) (by norm_num) (by norm_num)
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact oma_not_term _ 1 13 57 5 37 45 (by norm_num) (by norm_num) (by norm_num)
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact oma_not_term _ 3 13 57 15 39 41 (by norm_num) (by norm_num) (by norm_num)
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact oma_not_term _ 1 25 53 7 19 55 (by norm_num) (by norm_num) (by norm_num)
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact oma_not_term _ 1 29 51 3 25 53 (by norm_num) (by norm_num) (by norm_num)
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact oma_not_term _ 3 29 51 9 11 57 (by norm_num) (by norm_num) (by norm_num)
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact oma_not_term _ 5 25 53 11 23 53 (by norm_num) (by norm_num) (by norm_num)
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact oma_not_term _ 1 21 55 5 29 51 (by norm_num) (by norm_num) (by norm_num)
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact oma_not_term _ 1 15 57 3 21 55 (by norm_num) (by norm_num) (by norm_num)
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact oma_not_term _ 1 1 59 7 25 53 (by norm_num) (by norm_num) (by norm_num)
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact oma_not_term _ 1 3 59 5 21 55 (by norm_num) (by norm_num) (by norm_num)
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact oma_not_term _ 3 3 59 5 15 57 (by norm_num) (by norm_num) (by norm_num)
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact oma_not_term _ 1 5 59 11 19 55 (by norm_num) (by norm_num) (by norm_num)
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact oma_not_term _ 3 5 59 5 33 49 (by norm_num) (by norm_num) (by norm_num)
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact oma_not_term _ 7 15 57 9 29 51 (by norm_num) (by norm_num) (by norm_num)
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact oma_not_term _ 1 7 59 5 5 59 (by norm_num) (by norm_num) (by norm_num)
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact oma_not_term _ 1 17 57 3 7 59 (by norm_num) (by norm_num) (by norm_num)
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact oma_not_term _ 1 39 45 3 17 57 (by norm_num) (by norm_num) (by norm_num)
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact oma_not_term _ 1 23 55 5 7 59 (by norm_num) (by norm_num) (by norm_num)
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact oma_not_term _ 1 9 59 3 23 55 (by norm_num) (by norm_num) (by norm_num)
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact oma_not_term _ 3 9 59 5 39 45 (by norm_num) (by norm_num) (by norm_num)
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact oma_not_term _ 1 37 47 5 23 55 (by norm_num) (by norm_num) (by norm_num)
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact oma_not_term _ 3 37 47 5 9 59 (by norm_num) (by norm_num) (by norm_num)
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact oma_not_term _ 7 39 45 11 15 57 (by norm_num) (by norm_num) (by norm_num)
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact oma_not_term _ 1 11 59 5 37 47 (by norm_num) (by norm_num) (by norm_num)
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact oma_not_term _ 1 19 57 3 11 59 (by norm_num) (by norm_num) (by norm_num)
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact oma_not_term _ 3 19 57 9 17 57 (by norm_num) (by norm_num) (by norm_num)
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact oma_not_term _ 1 35 49 5 11 59 (by norm_num) (by norm_num) (by norm_num)
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact oma_not_term _ 3 35 49 5 19 57 (by norm_num) (by norm_num) (by norm_num)
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact oma_not_term _ 9 9 59 13 15 57 (by norm_num) (by norm_num) (by norm_num)
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact oma_not_term _ 1 13 59 5 35 49 (by norm_num) (by norm_num) (by norm_num)
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact oma_not_term _ 3 13 59 7 19 57 (by norm_num) (by norm_num) (by norm_num)
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact oma_not_term _ 11 39 45 15 29 51 (by norm_num) (by norm_num) (by norm_num)
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact oma_not_term _ 5 13 59 11 23 55 (by norm_num) (by norm_num) (by norm_num)
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact oma_not_term _ 9 11 59 11 31 51 (by norm_num) (by norm_num) (by norm_num)
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact oma_not_term _ 1 21 57 9 19 57 (by norm_num) (by norm_num) (by norm_num)
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact oma_not_term _ 1 43 43 7 13 59 (by norm_num) (by norm_num) (by norm_num)
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact oma_not_term _ 1 15 59 3 43 43 (by norm_num) (by norm_num) (by norm_num)
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact oma_not_term _ 3 15 59 5 21 57 (by norm_num) (by norm_num) (by norm_num)
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact oma_not_term _ 1 1 61 5 43 43 (by norm_num) (by norm_num) (by norm_num)
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact oma_not_term _ 1 3 61 5 15 59 (by norm_num) (by norm_num) (by norm_num)
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact oma_not_term _ 3 3 61 7 21 57 (by norm_num) (by norm_num) (by norm_num)
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact oma_not_term _ 1 5 61 7 43 43 (by norm_num) (by norm_num) (by norm_num)
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact oma_not_term _ 1 27 55 3 5 61 (by norm_num) (by norm_num) (by norm_num)
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact oma_not_term _ 3 27 55 15 17 57 (by norm_num) (by norm_num) (by norm_num)
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact oma_not_term _ 1 7 61 5 5 61 (by norm_num) (by norm_num) (by norm_num)
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact oma_not_term _ 1 23 57 3 7 61 (by norm_num) (by norm_num) (by norm_num)
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact oma_not_term _ 3 23 57 9 15 59 (by norm_num) (by norm_num) (by norm_num)
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact oma_not_term _ 5 7 61 13 35 49 (by norm_num) (by norm_num) (by norm_num)
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact oma_not_term _ 1 9 61 5 23 57 (by norm_num) (by norm_num) (by norm_num)
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact oma_not_term _ 3 9 61 9 39 47 (by norm_num) (by norm_num) (by norm_num)
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact oma_not_term _ 7 7 61 11 43 43 (by norm_num) (by norm_num) (by norm_num)
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact oma_not_term _ 1 35 51 5 9 61 (by norm_num) (by norm_num) (by norm_num)
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact oma_not_term _ 3 35 51 9 27 55 (by norm_num) (by norm_num) (by norm_num)
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact oma_not_term _ 1 11 61 17 23 55 (by norm_num) (by norm_num) (by norm_num)
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact oma_not_term _ 3 11 61 5 35 51 (by norm_num) (by norm_num) (by norm_num)
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact oma_not_term _ 9 23 57 13 21 57 (by norm_num) (by norm_num) (by norm_num)
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact oma_not_term _ 1 29 55 5 11 61 (by norm_num) (by norm_num) (by norm_num)
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact oma_not_term _ 1 25 57 3 29 55 (by norm_num) (by norm_num) (by norm_num)
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact oma_not_term _ 3 25 57 9 9 61 (by norm_num) (by norm_num) (by norm_num)
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact oma_not_term _ 1 13 61 5 29 55 (by norm_num) (by norm_num) (by norm_num)
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact oma_not_term _ 1 33 53 3 13 61 (by norm_num) (by norm_num) (by norm_num)
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact oma_not_term _ 3 33 53 9 35 51 (by norm_num) (by norm_num) (by norm_num)
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact oma_not_term _ 5 13 61 7 29 55 (by norm_num) (by norm_num) (by norm_num)
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact oma_not_term _ 1 21 59 5 33 53 (by norm_num) (by norm_num) (by norm_num)
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact oma_not_term _ 3 21 59 15 15 59 (by norm_num) (by norm_num) (by norm_num)
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact oma_not_term _ 7 13 61 13 17 59 (by norm_num) (by norm_num) (by norm_num)
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact oma_not_term _ 1 15 61 5 21 59 (by norm_num) (by norm_num) (by norm_num)
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact oma_not_term _ 3 15 61 9 25 57 (by norm_num) (by norm_num) (by norm_num)
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact oma_not_term _ 11 11 61 23 25 53 (by norm_num) (by norm_num) (by norm_num)
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact oma_not_term _ 1 1 63 5 15 61 (by norm_num) (by norm_num) (by norm_num)
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact oma_not_term _ 1 3 63 3 37 51 (by norm_num) (by norm_num) (by norm_num)
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact oma_not_term _ 1 31 55 11 29 55 (by norm_num) (by norm_num) (by norm_num)
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact oma_not_term _ 1 5 63 3 31 55 (by norm_num) (by norm_num) (by norm_num)
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact oma_not_term _ 3 5 63 5 27 57 (by norm_num) (by norm_num) (by norm_num)
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact oma_not_term _ 1 17 61 5 31 55 (by norm_num) (by norm_num) (by norm_num)
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact oma_not_term _ 1 7 63 3 17 61 (by norm_num) (by norm_num) (by norm_num)
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact oma_not_term _ 3 7 63 7 27 57 (by norm_num) (by norm_num) (by norm_num)
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact oma_not_term _ 1 35 53 5 17 61 (by norm_num) (by norm_num) (by norm_num)
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact oma_not_term _ 3 35 53 5 7 63 (by norm_num) (by norm_num) (by norm_num)
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact oma_not_term _ 1 9 63 9 37 51 (by norm_num) (by norm_num) (by norm_num)
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact oma_not_term _ 1 43 47 5 35 53 (by norm_num) (by norm_num) (by norm_num)
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact oma_not_term _ 3 43 47 9 31 55 (by norm_num) (by norm_num) (by norm_num)
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact oma_not_term _ 5 9 63 23 39 45 (by norm_num) (by norm_num) (by norm_num)
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact oma_not_term _ 1 19 61 5 43 47 (by norm_num) (by norm_num) (by norm_num)
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact oma_not_term _ 1 11 63 3 19 61 (by norm_num) (by norm_num) (by norm_num)
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact oma_not_term _ 3 11 63 7 9 63 (by norm_num) (by norm_num) (by norm_num)
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact oma_not_term _ 1 25 59 5 19 61 (by norm_num) (by norm_num) (by norm_num)
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact oma_not_term _ 1 33 55 3 25 59 (by norm_num) (by norm_num) (by norm_num)
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact oma_not_term _ 1 39 51 3 33 55 (by norm_num) (by norm_num) (by norm_num)
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact oma_not_term _ 5 25 59 7 19 61 (by norm_num) (by norm_num) (by norm_num)
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact oma_not_term _ 1 13 63 5 33 55 (by norm_num) (by norm_num) (by norm_num)
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact oma_not_term _ 3 13 63 5 39 51 (by norm_num) (by norm_num) (by norm_num)
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact oma_not_term _ 7 25 59 11 35 53 (by norm_num) (by norm_num) (by norm_num)
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact oma_not_term _ 1 21 61 5 13 63 (by norm_num) (by norm_num) (by norm_num)
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact oma_not_term _ 3 21 61 7 39 51 (by norm_num) (by norm_num) (by norm_num)
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact oma_not_term _ 1 37 53 11 43 47 (by norm_num) (by norm_num) (by norm_num)
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact oma_not_term _ 3 37 53 5 21 61 (by norm_num) (by norm_num) (by norm_num)
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact oma_not_term _ 1 15 63 9 33 55 (by norm_num) (by norm_num) (by norm_num)
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact oma_not_term _ 5 37 53 11 19 61 (by norm_num) (by norm_num) (by norm_num)
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact oma_not_term _ 1 27 59 7 21 61 (by norm_num) (by norm_num) (by norm_num)
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact oma_not_term _ 3 27 59 5 15 63 (by norm_num) (by norm_num) (by norm_num)
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact oma_not_term _ 1 1 65 7 37 53 (by norm_num) (by norm_num) (by norm_num)
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact oma_not_term _ 1 3 65 5 27 59 (by norm_num) (by norm_num) (by norm_num)
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact oma_not_term _ 3 3 65 7 15 63 (by norm_num) (by norm_num) (by norm_num)
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact oma_not_term _ 1 5 65 13 19 61 (by norm_num) (by norm_num) (by norm_num)
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact oma_not_term _ 1 17 63 3 5 65 (by norm_num) (by norm_num) (by norm_num)
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact oma_not_term _ 3 17 63 17 27 57 (by norm_num) (by norm_num) (by norm_num)
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact oma_not_term _ 1 7 65 5 23 61 (by norm_num) (by norm_num) (by norm_num)
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact oma_not_term _ 1 41 51 3 7 65 (by norm_num) (by norm_num) (by norm_num)
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact oma_not_term _ 3 41 51 9 27 59 (by norm_num) (by norm_num) (by norm_num)
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact oma_not_term _ 5 7 65 7 23 61 (by norm_num) (by norm_num) (by norm_num)
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact oma_not_term _ 1 9 65 5 41 51 (by norm_num) (by norm_num) (by norm_num)
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact oma_not_term _ 3 9 65 9 45 47 (by norm_num) (by norm_num) (by norm_num)
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact oma_not_term _ 1 29 59 7 7 65 (by norm_num) (by norm_num) (by norm_num)
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact oma_not_term _ 1 19 63 3 29 59 (by norm_num) (by norm_num) (by norm_num)
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact oma_not_term _ 1 33 57 3 19 63 (by norm_num) (by norm_num) (by norm_num)
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact oma_not_term _ 1 11 65 5 29 59 (by norm_num) (by norm_num) (by norm_num)
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact oma_not_term _ 3 11 65 5 19 63 (by norm_num) (by norm_num) (by norm_num)
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact oma_not_term _ 5 33 57 9 41 51 (by norm_num) (by norm_num) (by norm_num)
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact oma_not_term _ 5 11 65 7 29 59 (by norm_num) (by norm_num) (by norm_num)
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact oma_not_term _ 7 19 63 11 17 63 (by norm_num) (by norm_num) (by norm_num)
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact oma_not_term _ 7 33 57 9 9 65 (by norm_num) (by norm_num) (by norm_num)
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact oma_not_term _ 1 13 65 7 11 65 (by norm_num) (by norm_num) (by norm_num)
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact oma_not_term _ 3 13 65 9 29 59 (by norm_num) (by norm_num) (by norm_num)
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact oma_not_term _ 1 21 63 9 19 63 (by norm_num) (by norm_num) (by norm_num)
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact oma_not_term _ 1 47 47 5 13 65 (by norm_num) (by norm_num) (by norm_num)
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact oma_not_term _ 1 45 49 3 47 47 (by norm_num) (by norm_num) (by norm_num)
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact oma_not_term _ 3 45 49 5 21 63 (by norm_num) (by norm_num) (by norm_num)
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact oma_not_term _ 1 31 59 5 47 47 (by norm_num) (by norm_num) (by norm_num)
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact oma_not_term _ 1 15 65 3 31 59 (by norm_num) (by norm_num) (by norm_num)
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact oma_not_term _ 3 15 65 11 33 57 (by norm_num) (by norm_num) (by norm_num)
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact oma_not_term _ 5 31 59 7 47 47 (by norm_num) (by norm_num) (by norm_num)
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact oma_not_term _ 1 35 57 5 27 61 (by norm_num) (by norm_num) (by norm_num)
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact oma_not_term _ 3 35 57 15 17 63 (by norm_num) (by norm_num) (by norm_num)
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact oma_not_term _ 1 1 67 7 31 59 (by norm_num) (by norm_num) (by norm_num)
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact oma_not_term _ 1 3 67 3 41 53 (by norm_num) (by norm_num) (by norm_num)
  · omega
