import OMAStatements.S_oeis_a301452
import Mathlib

/-! Disproof at `n = 386749710995` (Joey Lu's counterexample to Sun's 2-3 conjecture). For
`m = 2 + i` and `k < 38` with `i ≠ k`, the number `n ^ 2 - m * 4 ^ k` is divisible exactly once by
a prime that is `5` or `7` modulo `8`, where `-2` is not a square. The two cases `i = k` fail
modulo `8`, and `k ≥ 38` makes `m * 4 ^ k` too large. -/

namespace OMA.D301452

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

theorem p1 : Nat.Prime 1237480423 :=
  lucas_primality _ 3 (by reduce_mod_char) fun q hq hd => by
    obtain ⟨r, hr, hqr⟩ := (Prime.dvd_prod_iff (L := [2, 3, 17, 347, 34963]) hq.prime).1 hd
    have hr' : r.Prime := by fin_cases hr <;> norm_num
    rw [(Nat.prime_dvd_prime_iff_eq hq hr').1 hqr]
    fin_cases hr <;> norm_num <;> reduce_mod_char <;> decide

/-- The prime for `m = 2 + i` and `k` (the entries with `i = k` are not used). -/
def w : Fin 2 → Fin 38 → ℕ :=
  ![![
    7, 1237480423, 23, 7, 31, 37663, 7, 823, 887, 7, 17519, 2100559, 7, 23, 9127, 7, 223,
    9034511, 7, 31, 9199, 47, 247759, 71, 7, 2111, 386047, 7, 67399, 31, 7, 28559, 100799,
    7, 31, 103, 7, 188429623],
    ![
    5849413, 7, 7477, 37, 23, 13, 381373, 23629, 191, 479, 533399, 13, 47, 61, 349, 23,
    11447, 13, 3373, 239, 157, 37, 109, 13, 541, 6911, 23, 2639999, 18301, 13, 1559, 263,
    1439, 71, 14029, 13, 661, 23]]

theorem wp (i : Fin 2) (k : Fin 38) : (w i k).Prime := by
  fin_cases i <;> fin_cases k <;> first | exact p1 | (simp [w]; norm_num)

theorem wd : ∀ (i : Fin 2) (k : Fin 38), (i : ℕ) = k ∨
    ((w i k : ℤ) ∣ 386749710995 ^ 2 - (2 + (i : ℕ)) * 4 ^ (k : ℕ)) ∧
    ¬ ((w i k : ℤ) ^ 2 ∣ 386749710995 ^ 2 - (2 + (i : ℕ)) * 4 ^ (k : ℕ)) ∧
    (w i k % 8 = 5 ∨ w i k % 8 = 7) := by
  decide +kernel

theorem sp : ∀ (i : Fin 2) (a b : ZMod 8),
    (2 + ((i : ℕ) : ZMod 8)) * 4 ^ (i : ℕ) + a ^ 2 + 2 * b ^ 2 ≠ 1 := by
  decide

end OMA.D301452

open OMA.D301452 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a301452.main) := by
  intro h
  obtain ⟨m, k, x, y, hm, he⟩ := h 386749710995 (by norm_num)
  obtain ⟨i, rfl⟩ : ∃ i : Fin 2, m = 2 + i := by
    rcases hm with rfl | rfl
    exacts [⟨0, rfl⟩, ⟨1, rfl⟩]
  by_cases hk : k < 38
  · rcases wd i ⟨k, hk⟩ with e | ⟨h1, h2, h3⟩
    · have := congrArg (Nat.cast : ℕ → ZMod 8) he
      push_cast at this
      subst e
      exact sp i x y (this.trans (by reduce_mod_char))
    · have e : (x : ℤ) ^ 2 + 2 * (y : ℤ) ^ 2 = 386749710995 ^ 2 - (2 + (i : ℕ)) * 4 ^ k := by
        have := congrArg (Nat.cast : ℕ → ℤ) he
        push_cast at this
        linarith
      rw [← e] at h1 h2
      exact h2 (sq _ (wp i _) h3 x y h1)
  · have h4 := Nat.pow_le_pow_right (show 0 < 4 by norm_num) (not_lt.1 hk)
    have := Nat.mul_le_mul_right (4 ^ k) (show 2 ≤ 2 + (i : ℕ) by omega)
    omega
