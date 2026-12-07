import OMAReductions.R_oeis_a155860_R1
import Mathlib

-- A kernel-checked search: for odd 10 < m ≤ 300, exponents x, y and a prime p = m - 2^x - 3 * 2^y.

theorem OMA.solution : OMA.R_oeis_a155860_R1.H1 := by
  have h : ∀ m < 301, 10 < m ∧ m % 2 = 1 → ∃ x < 9, ∃ y < 8, ∃ p ∈ [m - 2 ^ x - 3 * 2 ^ y],
      0 < x ∧ 0 < y ∧ 2 < p ∧ p.minFac = p ∧ p + 2 ^ x + 3 * 2 ^ y = m := by
    decide +kernel
  intro m hm ho h10
  obtain ⟨x, -, y, -, p, -, hx, hy, h2, hp, he⟩ := h m (by omega) ⟨h10, Nat.odd_iff.1 ho⟩
  exact ⟨p, x, y, Nat.prime_def_minFac.2 ⟨by omega, hp⟩, by omega, hx, hy, he⟩
