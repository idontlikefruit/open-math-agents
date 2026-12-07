import OMAReductions.R_oeis_a375580_R1_H2_R1
import Mathlib

/-! Finite half: every prime `176 < p ≤ 3000` with `p % 24 = 11` (49 primes) has a listed partition
`p = x + y + z`, `1 ≤ x ≤ y ≤ z`, with `x y z = k^3`; the table is checked by `decide +kernel`
with a trial-division test proved equal to `Nat.Prime`, and one such partition makes `a p` positive. -/

namespace A375580R1H2R1H1

open OMA.S_oeis_a375580

def go (n : ℕ) : ℕ → ℕ → Bool
  | _, 0 => true
  | d, f+1 => if n < d*d then true else if n % d = 0 then false else go n (d+1) f

lemma go_spec (n : ℕ) : ∀ f d, 1 ≤ d → n < (d+f)*(d+f) →
    (go n d f = true ↔ ∀ m, d ≤ m → m*m ≤ n → ¬ m ∣ n) := by
  intro f
  induction f with
  | zero =>
    intro d hd h
    simp only [Nat.add_zero] at h
    simp only [go, true_iff]
    intro m hm hmm
    have : d*d ≤ m*m := Nat.mul_le_mul hm hm
    omega
  | succ f ih =>
    intro d hd h
    simp only [go]
    by_cases h1 : n < d*d
    · simp only [h1, if_true, true_iff]
      intro m hm hmm
      have : d*d ≤ m*m := Nat.mul_le_mul hm hm
      omega
    · simp only [h1, if_false]
      by_cases h2 : n % d = 0
      · simp only [h2, if_true]
        simp only [Bool.false_eq_true, false_iff, not_forall, not_not]
        exact ⟨d, le_rfl, by omega, Nat.dvd_of_mod_eq_zero h2⟩
      · simp only [h2, if_false]
        rw [ih (d+1) (by omega) (by rw [show d+1+f = d+(f+1) by omega]; exact h)]
        constructor
        · intro H m hm hmm
          rcases Nat.eq_or_lt_of_le hm with e | e
          · subst e; intro hd'; exact h2 (Nat.mod_eq_zero_of_dvd hd')
          · exact H m e hmm
        · intro H m hm hmm
          exact H m (by omega) hmm

def ptest (n : ℕ) : Bool := 2 ≤ n && go n 2 n

lemma ptest_iff (n : ℕ) : ptest n = true ↔ n.Prime := by
  rw [Nat.prime_def_le_sqrt, ptest, Bool.and_eq_true, decide_eq_true_iff,
    go_spec n n 2 (by norm_num) (by nlinarith)]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨h1, fun m hm hs => h2 m hm (Nat.le_sqrt.mp hs)⟩
  · rintro ⟨h1, h2⟩
    exact ⟨h1, fun m hm hs => h2 m hm (Nat.le_sqrt.mpr hs)⟩


def E : List (ℕ × ℕ × ℕ × ℕ) := [(179, 3, 32, 24), (227, 26, 32, 52), (251, 1, 125, 25), (347, 2, 45, 30), (419, 1, 121, 33), (443, 5, 150, 60), (467, 5, 12, 30), (491, 21, 225, 105), (563, 3, 200, 60), (587, 2, 169, 52), (659, 8, 147, 84), (683, 20, 325, 130), (827, 26, 125, 130), (947, 2, 245, 70), (971, 2, 361, 76), (1019, 9, 324, 126), (1091, 3, 512, 96), (1163, 6, 32, 60), (1187, 1, 500, 70), (1259, 5, 225, 105), (1283, 40, 275, 220), (1307, 2, 25, 40), (1427, 1, 54, 42), (1451, 2, 324, 90), (1499, 2, 125, 70), (1523, 3, 720, 120), (1571, 5, 725, 145), (1619, 9, 23, 69), (1667, 25, 270, 210), (1787, 2, 21, 42), (1811, 9, 68, 102), (1907, 32, 750, 300), (1931, 24, 576, 264), (1979, 4, 625, 150), (2003, 2, 972, 126), (2027, 25, 242, 220), (2099, 8, 867, 204), (2243, 26, 169, 208), (2267, 8, 72, 108), (2339, 8, 1000, 220), (2411, 4, 841, 174), (2459, 3, 512, 144), (2531, 16, 800, 280), (2579, 3, 1008, 168), (2699, 2, 500, 130), (2819, 3, 72, 84), (2843, 5, 363, 165), (2939, 2, 121, 88), (2963, 5, 900, 210)]

def okw (p x y k : ℕ) : Bool :=
  decide (1 ≤ x ∧ x ≤ p / 3 ∧ x ≤ y ∧ y ≤ (p - x) / 2 ∧ k ≤ p ∧ x * y * (p - x - y) = k ^ 3)

def ok (p : ℕ) : Bool :=
  !(ptest p && decide (p % 24 = 11) && decide (176 < p)) ||
    E.any (fun e => decide (e.1 = p) && okw p e.2.1 e.2.2.1 e.2.2.2)

set_option maxHeartbeats 0 in
theorem hall : (List.range 3001).all ok = true := by decide +kernel

theorem pos_of (p x y k : ℕ) (h : okw p x y k = true) : 0 < a p := by
  simp only [okw, decide_eq_true_eq] at h
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  unfold a
  refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨x, Finset.mem_Icc.mpr ⟨h1, h2⟩, ?_⟩
  apply Finset.card_pos.mpr
  exact ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨h3, h4⟩, k, h5, h6⟩⟩

end A375580R1H2R1H1

open A375580R1H2R1H1 in
theorem OMA.solution : OMA.R_oeis_a375580_R1_H2_R1.H1 := by
  intro p hp3000 hp h176 h24 _ _
  have h := List.all_eq_true.mp hall p (List.mem_range.mpr (by omega))
  simp only [ok, Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff, decide_eq_false_iff_not,
    List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with ((h | h) | h) | ⟨e, _, he, hw⟩
  · exact absurd ((ptest_iff p).mpr hp) (by simp [h])
  · exact absurd h24 h
  · exact absurd h176 h
  · exact pos_of p _ _ _ hw
