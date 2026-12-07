import OMAStatements.S_oeis_a301579

/-!
Zhi-Wei Sun's counterexample in OEIS A301471 (15 April 2018).
The first Lean disproof was PR #98008. Its shortening in batch #176309
certified an inert prime divisor of each remainder. Here a single gcd
with a fixed integer selects a coprime divisor whose
Jacobi symbol is negative. The divisor may be composite.
-/

namespace SunNorm

/-- Removing the square of an inert prime from a coprime factor
preserves its Jacobi symbol and divides both coordinates of the norm. -/
private theorem obstruction (d c x y : ℕ) (cop : d.Coprime c)
    (sign : jacobiSym (-2) d = -1) : x ^ 2 + 2 * y ^ 2 ≠ d * c := by
  induction d using Nat.strong_induction_on generalizing x y with
  | h d ih =>
    intro eq
    have dn : d ≠ 0 := by rintro rfl; simp at sign
    obtain ⟨p, hp, pd, neg⟩ := jacobiSym.eq_neg_one_at_prime_divisor_of_eq_neg_one sign
    let : Fact p.Prime := ⟨hp⟩
    have div : p ∣ x ^ 2 + 2 * y ^ 2 := eq ▸ dvd_mul_of_dvd_left pd c
    have zero := (ZMod.natCast_eq_zero_iff _ p).mpr div
    push_cast at zero
    have hy : (y : ZMod p) = 0 := by
      by_contra hn
      apply ZMod.nonsquare_of_jacobiSym_eq_neg_one neg
      push_cast
      refine ⟨(x : ZMod p) / y, ?_⟩
      field_simp [hn]
      linear_combination -zero
    have hx : (x : ZMod p) = 0 := by simpa [hy] using zero
    obtain ⟨u, rfl⟩ := (ZMod.natCast_eq_zero_iff _ p).mp hx
    obtain ⟨v, rfl⟩ := (ZMod.natCast_eq_zero_iff _ p).mp hy
    have smallerNorm : p ^ 2 * (u ^ 2 + 2 * v ^ 2) = d * c := by
      rw [← eq]; ring
    have squareDiv : p ^ 2 ∣ d :=
      ((cop.of_dvd_left pd).pow_left 2).dvd_of_dvd_mul_right ⟨_, smallerNorm.symm⟩
    obtain ⟨b, hb⟩ := squareDiv
    have bn : b ≠ 0 := by rintro rfl; simp_all
    have sign' := sign
    rw [hb, jacobiSym.mul_right' _ (pow_ne_zero _ hp.ne_zero) bn,
      jacobiSym.pow_right, neg] at sign'
    have lt : b < d := by
      have := Nat.mul_lt_mul_of_pos_right (show 1 < p ^ 2 by nlinarith [hp.two_le]) (Nat.pos_of_ne_zero bn)
      simpa [hb] using this
    apply ih b lt u v (cop.of_dvd_left (hb ▸ dvd_mul_left _ _)) (by simpa using sign')
    rw [hb, mul_assoc] at smallerNorm
    exact Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos _) smallerNorm

private abbrev N : ℕ := 5884015571

/-- The prime exponents in this constant were selected by linear algebra modulo two.
Only the gcd, its residue modulo eight, and coprimality enter the proof. -/
private def selector : ℕ :=
  2322398452990653395417764546908292469280571221410943579917329236713633187853106589901076547280541168134941425599514828421633095833158583357279519180529685247441672635674302370694668841875

private theorem factors : ∀ k : Fin 64,
    let m := N ^ 2 - 3 * 2 ^ k.val
    let d := m.gcd selector
    d.Coprime (m / d) ∧ (d % 8 = 5 ∨ d % 8 = 7) ∧ d * (m / d) = m := by
  decide +kernel

theorem refute : ¬ (type_of% @OMA.S_oeis_a301579.main) := by
  intro claim
  obtain ⟨k, x, y, eq⟩ := claim N (by decide)
  have pos : 0 ≤ x ^ 2 + 2 * y ^ 2 := by positivity
  have hk : k < 64 := by
    by_contra! large
    have := pow_le_pow_right₀ (by decide : (1 : ℤ) ≤ 2) large
    norm_num [N] at eq this
    omega
  let m := N ^ 2 - 3 * 2 ^ k
  let d := m.gcd selector
  obtain ⟨cop, residue, product⟩ := factors ⟨k, hk⟩
  have mod8 : d % 8 = 5 ∨ d % 8 = 7 := residue
  have sign : jacobiSym (-2) d = -1 := by
    have odd : Odd d := Nat.odd_iff.mpr (by omega)
    rw [jacobiSym.at_neg_two odd, ZMod.χ₈'_nat_eq_if_mod_eight]
    rcases mod8 with h | h <;> simp [h, Nat.odd_iff.mp odd]
  apply obstruction d (m/d) x.natAbs y.natAbs cop sign
  rw [product]
  have le : 3 * 2 ^ k ≤ N ^ 2 := by exact_mod_cast (show 3 * (2 : ℤ)^k ≤ (N : ℤ)^2 by omega)
  apply Nat.cast_injective (R := ℤ)
  simp only [Nat.cast_sub le, Nat.cast_pow, Nat.cast_mul, Nat.cast_ofNat,
    Int.natCast_natAbs, Nat.cast_add, sq_abs]
  exact eq.symm

end SunNorm

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a301579.main) := SunNorm.refute
