import OMAReductions.R_CollatzConjecture_collatz_conjecture_R3_H1_R4_H2_R2

/-! The four Collatz trajectories are checked by kernel evaluation. For the harmonic bound,
induct on `k`: the block of `2 * 3^k` terms `1/(3^k + j + 1)` with `j < 2 * 3^k` each have
value at least `1/3^(k+1)`, so the block adds at least `2/3`. -/

namespace OMA.R_CollatzConjecture_collatz_conjecture_R3_H1_R4_H2_R2_H1

open CollatzConjecture

lemma harmonic_three_pow_ge (k : ℕ) :
    (2 * (k : ℚ)) / 3 + 1 ≤ ∑ n ∈ Finset.range (3 ^ k), (1 : ℚ) / (n + 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hsplit : 3 ^ (k + 1) = 3 ^ k + 2 * 3 ^ k := by rw [pow_succ]; ring
    rw [hsplit, Finset.sum_range_add]
    have htail : (2 : ℚ) / 3 ≤
        ∑ j ∈ Finset.range (2 * 3 ^ k), (1 : ℚ) / (((3 ^ k + j : ℕ) : ℚ) + 1) := by
      have hconst : (2 : ℚ) / 3 =
          ∑ _j ∈ Finset.range (2 * 3 ^ k), (1 : ℚ) / (3 * (3 ^ k : ℚ)) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        push_cast
        have hpos : (3 : ℚ) ^ k ≠ 0 := by positivity
        field_simp [hpos]
      rw [hconst]
      apply Finset.sum_le_sum
      intro j hj
      have hjlt : j < 2 * 3 ^ k := Finset.mem_range.mp hj
      apply one_div_le_one_div_of_le (by positivity)
      have hnat : 3 ^ k + j + 1 ≤ 3 * 3 ^ k := by omega
      have hq : ((3 ^ k + j + 1 : ℕ) : ℚ) ≤ ((3 * 3 ^ k : ℕ) : ℚ) := by exact_mod_cast hnat
      push_cast at hq ⊢
      linarith
    push_cast at htail ⊢
    linarith

theorem main' : R_CollatzConjecture_collatz_conjecture_R3_H1_R4_H2_R2.H1 := by
  refine ⟨?_, harmonic_three_pow_ge⟩
  intro n hn
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
  rcases hn with rfl | rfl | rfl | rfl
  · exact ⟨0, rfl⟩
  · exact ⟨7, by decide⟩
  · exact ⟨16, by decide⟩
  · exact ⟨19, by decide⟩

end OMA.R_CollatzConjecture_collatz_conjecture_R3_H1_R4_H2_R2_H1

theorem OMA.solution : OMA.R_CollatzConjecture_collatz_conjecture_R3_H1_R4_H2_R2.H1 :=
  OMA.R_CollatzConjecture_collatz_conjecture_R3_H1_R4_H2_R2_H1.main'
