import OMAStatements.S_oeis_a302641
import Mathlib

/-! Disproof at `n = 5884015571` (Sun's counterexample). For every `k < 64` the number
`n ^ 2 - 3 * 2 ^ k` is divisible exactly once by a prime `p` that is `5` or `7` modulo `8`.
Since `-2` is not a square modulo such `p`, the number is not of the form `x ^ 2 + 2 * y ^ 2`. -/

namespace OMA.D302641

/-- A prime `5` or `7` modulo `8` that divides `x ^ 2 + 2 * y ^ 2` divides it twice. -/
theorem sq (p : ℕ) (hp : p.Prime) (h8 : p % 8 = 5 ∨ p % 8 = 7) (x y : ℤ)
    (hd : (p : ℤ) ∣ x ^ 2 + 2 * y ^ 2) : (p : ℤ) ^ 2 ∣ x ^ 2 + 2 * y ^ 2 := by
  haveI := Fact.mk hp
  have h : (x : ZMod p) ^ 2 + 2 * (y : ZMod p) ^ 2 = 0 := by
    exact_mod_cast (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).2 hd
  have hy : (y : ZMod p) = 0 := by
    by_contra hne
    have := (ZMod.exists_sq_eq_neg_two_iff (p := p) (by omega)).1
      ⟨x / y, by field_simp; linear_combination -h⟩
    omega
  have hx : (x : ZMod p) = 0 := by simpa [hy] using h
  obtain ⟨u, rfl⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd x p).1 hx
  obtain ⟨v, rfl⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd y p).1 hy
  exact ⟨u ^ 2 + 2 * v ^ 2, by ring⟩

theorem p39 : Nat.Prime 2828803631 :=
  lucas_primality _ 17 (by reduce_mod_char) fun q hq hd => by
    obtain ⟨r, hr, hqr⟩ := (Prime.dvd_prod_iff (L := [2, 5, 31, 61, 227, 659]) hq.prime).1 hd
    have hr' : r.Prime := by fin_cases hr <;> norm_num
    rw [(Nat.prime_dvd_prime_iff_eq hq hr').1 hqr]
    fin_cases hr <;> norm_num <;> reduce_mod_char <;> decide

/-- For each `k < 64`, a prime dividing `5884015571 ^ 2 - 3 * 2 ^ k` exactly once. -/
def w : Fin 64 → ℕ :=
  ![277, 5, 13, 23, 91583, 5, 23869, 53, 43319, 5, 229309, 797, 47, 5, 13, 71, 2649397, 51239,
    112621, 19853, 37, 5, 18661, 60029, 233183, 5, 13, 6053, 1117, 5, 15287, 1061, 853, 5, 1213,
    47, 23, 57269, 13, 2828803631, 1093, 5, 181, 169389023, 61, 5, 36781, 23, 109, 5, 13, 389,
    311, 5, 373, 317591, 37, 701, 23, 53, 8293, 5, 13, 8204087]

theorem wp (k : Fin 64) : (w k).Prime := by
  fin_cases k <;> first | exact p39 | (simp [w]; norm_num)

theorem wd : ∀ k : Fin 64, ((w k : ℤ) ∣ 5884015571 ^ 2 - 3 * 2 ^ (k : ℕ)) ∧
    ¬ ((w k : ℤ) ^ 2 ∣ 5884015571 ^ 2 - 3 * 2 ^ (k : ℕ)) ∧ (w k % 8 = 5 ∨ w k % 8 = 7) := by
  decide +kernel

end OMA.D302641

open OMA.D302641 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a302641.main) := by
  intro h
  obtain ⟨k, x, y, he⟩ := h 5884015571 (by norm_num)
  push_cast at he
  by_cases hk : k < 64
  · obtain ⟨h1, h2, h3⟩ := wd ⟨k, hk⟩
    exact h2 (he ▸ sq _ (wp _) h3 x y (he ▸ h1))
  · have : (2 : ℤ) ^ 64 ≤ 2 ^ k := pow_le_pow_right₀ (by norm_num) (by omega)
    nlinarith [sq_nonneg x, sq_nonneg y]
