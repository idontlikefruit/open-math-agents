import OMAReductions.R_oeis_a007491_R1

-- Credit: @kingwarthur

/-! Prime witnesses between consecutive squares for n = 1,...,100, by a kernel-checked search. -/

theorem OMA.solution : OMA.R_oeis_a007491_R1.H1 := by
  have h : ∀ n < 101, 1 ≤ n → ∃ d < 2 * n, (n ^ 2 + 1 + d).minFac = n ^ 2 + 1 + d := by
    decide +kernel
  intro n hn hpos
  obtain ⟨d, hd, h⟩ := h n (by omega) hpos
  exact ⟨_, by omega, by nlinarith, Nat.prime_def_minFac.2 ⟨by nlinarith, h⟩⟩
