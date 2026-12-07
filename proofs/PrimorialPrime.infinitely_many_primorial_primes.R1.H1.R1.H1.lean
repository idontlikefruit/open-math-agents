import OMAReductions.R_PrimorialPrime_infinitely_many_primorial_primes_R1_H1_R1

theorem OMA.solution :
    OMA.R_PrimorialPrime_infinitely_many_primorial_primes_R1_H1_R1.H1 := by
  intro hcore
  refine Set.infinite_of_forall_exists_gt fun N => ?_
  obtain ⟨n, hnN, hn2, hprime⟩ := hcore (N + 2)
  set P : ℕ := ∏ i ∈ Finset.range n, Nat.nth Nat.Prime i
  have h2pow : 2 ^ n ≤ P := by
    calc 2 ^ n = ∏ _i ∈ Finset.range n, 2 := by simp
      _ ≤ ∏ i ∈ Finset.range n, Nat.nth Nat.Prime i :=
          Finset.prod_le_prod' (fun i _ => (Nat.nth_mem_of_infinite Nat.infinite_setOf_prime i).two_le)
  have hlt : n < 2 ^ n := Nat.lt_two_pow_self
  have hPgt : N < P - 1 := by omega
  refine ⟨P - 1, ⟨hprime, n, ?_⟩, hPgt⟩
  have hP1 : 1 ≤ P := by omega
  rw [Nat.sub_add_cancel hP1]
  rfl
