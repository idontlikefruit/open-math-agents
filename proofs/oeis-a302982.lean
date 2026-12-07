import OMAStatements.S_oeis_a302982

/- Joey Lu's counterexample to Zhi-Wei Sun's A302982 conjecture.
   Statement PR #18516. The first Lean disproof, PR #40553, used congruences and inert primes.
   A single residue sieve modulo 32 suffices. For each surviving exponent
   pair, the residual has an inert prime divisor of multiplicity one. -/

namespace SunWitness

private def primes : List ℕ :=
  [11, 13, 17, 19, 31, 37, 53, 59, 151, 191, 271, 337, 617, 739, 797,
   2333, 2351, 3593, 6553, 7591, 7639, 11411, 39371, 770417, 1146931,
   2522791, 3961393, 69819551, 141446231, 186174551, 186184451,
   186185431, 558294277, 558556417]

set_option maxRecDepth 8192 in
private theorem inert {p : ℕ} (hp : p ∈ primes) : p.Prime ∧ jacobiSym (-5) p = -1 := by
  unfold primes at hp
  fin_cases hp <;> norm_num

private def residues := [0, 1, 4, 5, 6, 9, 13, 14, 16, 17, 20, 21, 22, 24, 25, 29, 30]

private lemma residue (x y : ℕ) : (x^2 + 5*y^2) % 32 ∈ residues := by
  have table : ∀ i j : Fin 32, ((i:ℕ)^2 + 5*(j:ℕ)^2) % 32 ∈ residues := by decide
  exact (((Nat.mod_modEq x 32).pow 2).add (((Nat.mod_modEq y 32).pow 2).mul_left 5)) ▸
    table ⟨_, Nat.mod_lt _ (by decide)⟩ ⟨_, Nat.mod_lt _ (by decide)⟩

private def remainderAt (z w : ℕ) := 558556427 - (2^z + 3*2^w)

private theorem certificate : ∀ z w : Fin 30, let m := remainderAt z w
    2^(z:ℕ) + 3*2^(w:ℕ) ≤ 558556427 → m % 32 ∈ residues → primes.any (fun p => decide (p ∣ m ∧ ¬ p^2 ∣ m)) = true := by decide

end SunWitness

open SunWitness in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a302982.main) := by
  intro claim
  obtain ⟨x,y,z,w,h⟩ := claim 558556427 (by decide)
  have bound (i : ℕ) (hi : 2^i ≤ 558556427) : i < 30 := by
    by_contra! hb
    have := Nat.pow_le_pow_right (by decide : 0 < 2) hb
    change 1073741824 ≤ 2^i at this
    omega
  have cost : 2^z + 3*2^w ≤ 558556427 := by
    rw [h, Nat.add_assoc]
    exact Nat.le_add_left _ _
  have hw : 2^w ≤ 558556427 := (Nat.le_mul_of_pos_left _ (by decide : 0 < 3)).trans
    ((Nat.le_add_left _ _).trans cost)
  have hm : remainderAt z w = x^2 + 5*y^2 := by unfold remainderAt; omega
  have cert := certificate ⟨z,bound z ((Nat.le_add_right _ _).trans cost)⟩ ⟨w,bound w hw⟩
    cost (hm ▸ residue x y)
  obtain ⟨p, member, test⟩ := List.any_eq_true.mp cert
  obtain ⟨divides, once⟩ := of_decide_eq_true test
  change p ∣ remainderAt z w at divides
  change ¬ p^2 ∣ remainderAt z w at once
  rw [hm] at divides once
  obtain ⟨prime, symbol⟩ := inert member
  let : Fact p.Prime := ⟨prime⟩
  have hd : (p : ℤ) ∣ (x:ℤ)^2 - (-5)*(y:ℤ)^2 := by
    simp only [neg_mul, sub_neg_eq_add]
    exact_mod_cast divides
  obtain ⟨hx, hy⟩ := jacobiSym.prime_dvd_of_eq_neg_one symbol hd
  obtain ⟨a, ha⟩ := Int.natCast_dvd_natCast.mp hx
  obtain ⟨b, hb⟩ := Int.natCast_dvd_natCast.mp hy
  exact once ⟨a^2 + 5*b^2, by rw [ha, hb]; ring⟩
