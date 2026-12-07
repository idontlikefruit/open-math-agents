import OMAStatements.S_oeis_a301534
import Mathlib

/-! Disproof at the prime `p = 28662666283`. For every `z < 31` the number `p - 15 * 2 ^ z` is
divisible exactly once by a prime `q` with Jacobi symbol `(-3 / q) = -1`, so it is not of the
form `x ^ 2 + 3 * y ^ 2`. -/

namespace OMA.D301534

/-- A prime modulo which `-3` is not a square, dividing `x ^ 2 + 3 * y ^ 2`, divides it twice. -/
theorem sq (p : ℕ) (hp : p.Prime) (hj : jacobiSym (-3) p = -1) (x y : ℤ)
    (hd : (p : ℤ) ∣ x ^ 2 + 3 * y ^ 2) : (p : ℤ) ^ 2 ∣ x ^ 2 + 3 * y ^ 2 := by
  haveI := Fact.mk hp
  have h : (x : ZMod p) ^ 2 + 3 * (y : ZMod p) ^ 2 = 0 := by
    exact_mod_cast (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).2 hd
  have hy : (y : ZMod p) = 0 := by
    by_contra hne
    exact ZMod.nonsquare_of_jacobiSym_eq_neg_one hj
      ⟨x / y, by push_cast; field_simp; linear_combination -h⟩
  have hx : (x : ZMod p) = 0 := by simpa [hy] using h
  obtain ⟨u, rfl⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd x p).1 hx
  obtain ⟨v, rfl⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd y p).1 hy
  exact ⟨u ^ 2 + 3 * v ^ 2, by ring⟩

theorem pp : Nat.Prime 28662666283 :=
  lucas_primality _ 5 (by reduce_mod_char) fun q hq hd => by
    obtain ⟨r, hr, hqr⟩ :=
      (Prime.dvd_prod_iff (L := [2, 3, 3, 113, 151, 93323]) hq.prime).1 hd
    have hr' : r.Prime := by fin_cases hr <;> norm_num
    rw [(Nat.prime_dvd_prime_iff_eq hq hr').1 hqr]
    fin_cases hr <;> norm_num <;> reduce_mod_char <;> decide

/-- For each `z < 31`, a prime dividing `28662666283 - 15 * 2 ^ z` exactly once. -/
def w : Fin 31 → ℕ :=
  ![641, 467, 1823, 149, 11, 23, 233, 51839, 89, 389, 101, 150779, 17, 47, 11, 167, 23, 29,
    67409, 89, 17, 113, 383, 1637, 11, 911, 104549, 23, 17, 71, 89]

theorem wp (k : Fin 31) : (w k).Prime ∧ jacobiSym (-3) (w k) = -1 := by
  fin_cases k <;> norm_num [w]

theorem wd : ∀ k : Fin 31, ((w k : ℤ) ∣ 28662666283 - 15 * 2 ^ (k : ℕ)) ∧
    ¬ ((w k : ℤ) ^ 2 ∣ 28662666283 - 15 * 2 ^ (k : ℕ)) := by
  decide +kernel

end OMA.D301534

open OMA.D301534 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a301534.main) := by
  intro h
  obtain ⟨x, y, z, he⟩ := h _ pp (by norm_num) (by norm_num)
  by_cases hz : z < 31
  · obtain ⟨h1, h2⟩ := wd ⟨z, hz⟩
    have e : (x : ℤ) ^ 2 + 3 * (y : ℤ) ^ 2 = 28662666283 - 15 * 2 ^ z := by
      have := congrArg (Nat.cast : ℕ → ℤ) he
      push_cast at this
      linarith
    rw [← e] at h1 h2
    exact h2 (sq _ (wp _).1 (wp _).2 x y h1)
  · have := Nat.pow_le_pow_right (show 0 < 2 by norm_num) (not_lt.1 hz)
    omega
