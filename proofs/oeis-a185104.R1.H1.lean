import OMAReductions.R_oeis_a185104_R1
import Mathlib

def mp (b m : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1 % m
  | f+1, e => if e = 0 then 1 % m else
      (if e % 2 = 1 then (mp b m f (e/2) * mp b m f (e/2) % m * b) % m
       else mp b m f (e/2) * mp b m f (e/2) % m)

lemma mp_eq (b m : ℕ) : ∀ f e, e < 2^f → mp b m f e = b^e % m
  | 0, e, h => by
    have : e = 0 := by simp at h; omega
    subst this; simp [mp]
  | f+1, e, h => by
    have ih := mp_eq b m f (e/2) (by rw [pow_succ] at h; omega)
    simp only [mp]
    by_cases he : e = 0
    · simp [he]
    · simp only [he, if_false, ih]
      have hd : e = 2 * (e/2) + e % 2 := by omega
      have key : b^e = b^(e/2) * b^(e/2) * b^(e % 2) := by
        rw [← pow_add, ← pow_add]; congr 1; omega
      by_cases ho : e % 2 = 1
      · simp only [ho, if_true]
        rw [key, ho, pow_one]
        simp [Nat.mul_mod, Nat.mod_mod]
      · simp only [ho, if_false]
        have : e % 2 = 0 := by omega
        rw [key, this, pow_zero, mul_one]
        simp [Nat.mul_mod, Nat.mod_mod]

lemma zpow_one_iff (b e N : ℕ) (hN : 1 < N) : ((b : ZMod N)) ^ e = 1 ↔ b ^ e % N = 1 := by
  have h : ((b : ZMod N)) ^ e = ((b ^ e : ℕ) : ZMod N) := by push_cast; rfl
  rw [h, ← Nat.cast_one, ZMod.natCast_eq_natCast_iff]
  unfold Nat.ModEq
  rw [Nat.mod_eq_of_lt hN]

lemma prime_dvd_cases (q : ℕ) (hq : q.Prime)
    (hd : q ∣ 2*3*3*5*7*11*13*19*37*52579*333667) :
    q ∈ [2, 3, 5, 7, 11, 13, 19, 37, 52579, 333667] := by
  have hd2 : ∀ c, Nat.Prime c → q ∣ c → q = c := fun c hc h => (Nat.prime_dvd_prime_iff_eq hq hc).1 h
  simp only [Nat.Prime.dvd_mul hq] at hd
  rcases hd with ((((((((((h | h) | h) | h) | h) | h) | h) | h) | h) | h) | h)
  all_goals (obtain rfl := hd2 _ (by norm_num) h; simp)

theorem OMA.solution : OMA.R_oeis_a185104_R1.H1 := by
  unfold OMA.R_oeis_a185104_R1.H1 OMA.S_oeis_a185104.repunit
  have hN : (10 ^ 19 - 1) / 9 = 1111111111111111111 := by norm_num
  rw [hN]
  have hm : 1111111111111111110 = 2*3*3*5*7*11*13*19*37*52579*333667 := by norm_num
  have hc : ∀ q ∈ [2, 3, 5, 7, 11, 13, 19, 37, 52579, 333667],
      mp 3 1111111111111111111 64 (1111111111111111110 / q) ≠ 1 := by decide +kernel
  have h1 : mp 3 1111111111111111111 64 1111111111111111110 = 1 := by decide +kernel
  have e1 : (1111111111111111111 - 1 : ℕ) = 1111111111111111110 := by norm_num
  apply lucas_primality 1111111111111111111 ((3 : ℕ) : ZMod 1111111111111111111)
  · rw [e1]
    have := (mp_eq 3 1111111111111111111 64 1111111111111111110 (by norm_num))
    rw [h1] at this
    exact (zpow_one_iff 3 1111111111111111110 1111111111111111111 (by norm_num)).2 this.symm
  · intro q hq hd
    rw [e1] at hd
    have hmem := prime_dvd_cases q hq (by rw [← hm]; exact hd)
    intro hone
    rw [e1] at hone
    have := (zpow_one_iff 3 _ _ (by norm_num)).1 hone
    have h2 := mp_eq 3 1111111111111111111 64 (1111111111111111110 / q) (by
      have := Nat.div_le_self 1111111111111111110 q
      have h64 : (1111111111111111110 : ℕ) < 2 ^ 64 := by norm_num
      omega)
    exact hc q hmem (by rw [h2]; exact this)
