import OMAReductions.R_FibonacciPrimes_fib_primes_infinite_variant_R1_H1_R1

theorem OMA.solution :
    OMA.R_FibonacciPrimes_fib_primes_infinite_variant_R1_H1_R1.H1 := by
  intro hcore
  rw [Set.infinite_iff_exists_gt]
  intro N
  obtain ⟨p, hpN, hp5, _, hfibp⟩ := hcore N
  have hle : ∀ n : ℕ, 5 ≤ n → n ≤ n.fib := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => decide
    | succ k hk ih =>
      have hk1 : 1 ≤ (k - 1).fib := by
        have h1 : 1 ≤ k - 1 := by omega
        have h2 : (1 : ℕ).fib ≤ (k - 1).fib := Nat.fib_mono h1
        simpa using h2
      have hrec : (k + 1).fib = k.fib + (k - 1).fib := by
        have hEq : k + 1 = (k - 1) + 2 := by omega
        rw [hEq, Nat.fib_add_two]
        have hEq2 : k - 1 + 1 = k := by omega
        rw [hEq2, add_comm]
      omega
  exact ⟨p.fib, ⟨⟨p, rfl⟩, hfibp⟩, lt_of_lt_of_le hpN (hle p hp5)⟩
