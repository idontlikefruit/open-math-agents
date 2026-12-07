import OMAReductions.R_Erdos723_erdos_723_variants_leq_11_R2
import Mathlib

/-!
Step Erdos723.erdos_723.variants.leq_11.R2.H1: every order `1 < n ≤ 11` is a prime power, `6`
or `10`.

Proof. Check the ten cases: `2, 3, 5, 7, 11` are primes, `4 = 2 ^ 2`, `8 = 2 ^ 3` and `9 = 3 ^ 2`
are prime powers, and `6`, `10` are the two exceptions.
-/

namespace OMA.Erdos723Leq11R2H1Proof

theorem pp (p k : ℕ) (hp : p.Prime) (hk : 0 < k) : IsPrimePow (p ^ k) :=
  ⟨p, k, hp.prime, hk, rfl⟩

end OMA.Erdos723Leq11R2H1Proof

theorem OMA.solution : OMA.R_Erdos723_erdos_723_variants_leq_11_R2.H1 := by
  intro n h1 h11
  interval_cases n
  · exact Or.inl Nat.prime_two.isPrimePow
  · exact Or.inl Nat.prime_three.isPrimePow
  · exact Or.inl (by simpa using OMA.Erdos723Leq11R2H1Proof.pp 2 2 Nat.prime_two (by norm_num))
  · exact Or.inl (by norm_num : Nat.Prime 5).isPrimePow
  · exact Or.inr (Or.inl rfl)
  · exact Or.inl (by norm_num : Nat.Prime 7).isPrimePow
  · exact Or.inl (by simpa using OMA.Erdos723Leq11R2H1Proof.pp 2 3 Nat.prime_two (by norm_num))
  · exact Or.inl (by simpa using OMA.Erdos723Leq11R2H1Proof.pp 3 2 Nat.prime_three (by norm_num))
  · exact Or.inr (Or.inr rfl)
  · exact Or.inl (by norm_num : Nat.Prime 11).isPrimePow
