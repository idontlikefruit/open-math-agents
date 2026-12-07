import OMAReductions.R_Erdos1135_erdos_1135_R2_H1_R3

-- Step Erdos1135.erdos_1135.R2.H1.R3.H1: hypothesis H1 of reduction Erdos1135.erdos_1135.R2.H1.R3
-- Credit: @shingokmg

namespace OMA.Erdos1135Step

def T (n : ℕ) : ℕ := if n % 2 = 0 then n / 2 else (3 * n + 1) / 2

lemma T_shift (m c x : ℕ) :
    T (2 ^ (m + 1) * c + x) = 2 ^ m * (if x % 2 = 0 then c else 3 * c) + T x := by
  have e1 : 2 ^ (m + 1) * c = 2 * (2 ^ m * c) := by ring
  have e2 : 2 ^ m * (3 * c) = 3 * (2 ^ m * c) := by ring
  rw [e1]
  unfold T
  by_cases h : x % 2 = 0
  · rw [if_pos h, if_pos h]
    generalize 2 ^ m * c = y
    rw [if_pos (by omega)]
    omega
  · rw [if_neg h, if_neg h, e2]
    generalize 2 ^ m * c = y
    rw [if_neg (by omega)]
    omega

lemma iter_shift (q r : ℕ) : ∀ i, i ≤ 8 →
    ∃ c, T^[i] (256 * q + r) = 2 ^ (8 - i) * c + T^[i] r := by
  intro i
  induction i with
  | zero => intro _; exact ⟨q, by simp⟩
  | succ i ih =>
    intro hi
    obtain ⟨c, hc⟩ := ih (by omega)
    refine ⟨if T^[i] r % 2 = 0 then c else 3 * c, ?_⟩
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', hc]
    have : 8 - i = (8 - (i + 1)) + 1 := by omega
    rw [this, T_shift]

lemma parity_eq (q r i : ℕ) (hi : i < 8) :
    T^[i] (256 * q + r) % 2 = T^[i] r % 2 := by
  obtain ⟨c, hc⟩ := iter_shift q r i (by omega)
  rw [hc]
  have : 8 - i = (7 - i) + 1 := by omega
  rw [this, pow_succ, mul_assoc, mul_left_comm]
  generalize 2 ^ (7 - i) * c = y
  omega

lemma card_eq (q r k : ℕ) (hk : k ≤ 8) :
    ((Finset.range k).filter fun i => T^[i] (256 * q + r) % 2 = 1).card =
      ((Finset.range k).filter fun i => T^[i] r % 2 = 1).card := by
  congr 1
  apply Finset.filter_congr
  intro i hi
  rw [Finset.mem_range] at hi
  rw [parity_eq q r i (by omega)]

lemma base : ∀ r < 256, r % 4 = 3 →
    r ∉ ([27, 31, 47, 63, 71, 91, 103, 111, 127, 155, 159, 167, 191, 207, 223, 231, 239,
      251, 255] : List ℕ) →
    ∃ k ∈ Finset.range 9, 1 ≤ k ∧
      27 * ((Finset.range k).filter fun i => T^[i] r % 2 = 1).card ≤ 17 * k := by
  decide +kernel

end OMA.Erdos1135Step

open OMA.Erdos1135Step in
theorem OMA.solution : OMA.R_Erdos1135_erdos_1135_R2_H1_R3.H1 := by
  show ∀ n : ℕ, n % 4 = 3 → _ → _
  intro n hn hm
  have hr : n = 256 * (n / 256) + n % 256 := by omega
  obtain ⟨k, hk9, hk1, hk⟩ := base (n % 256) (Nat.mod_lt _ (by norm_num)) (by omega) hm
  rw [Finset.mem_range] at hk9
  refine ⟨k, hk1, by omega, ?_⟩
  have e : (fun n : ℕ => if n % 2 = 0 then n / 2 else (3 * n + 1) / 2) = T := rfl
  rw [e, hr, card_eq _ _ _ (by omega)]
  simpa [Nat.mod_mod] using hk
