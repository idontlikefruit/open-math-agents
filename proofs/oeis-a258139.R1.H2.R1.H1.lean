import OMAReductions.R_oeis_a258139_R1_H2_R1
import Mathlib

/-! For each admissible `40 < n ≤ 400` the list `W` gives `p`, and `q = 6 n + 2 - p ^ 2`; the
primality of `p` and `q` is certified by trial division (`pr`, justified via `Nat.minFac`). -/

namespace OMA.P_oeis_a258139_R1_H2_R1_H1

/-- Trial division by the (ascending) list, stopping once `p * p > n`. -/
def noDiv (n : ℕ) : List ℕ → Bool
  | [] => true
  | p :: ps => if n < p * p then true else (n % p != 0) && noDiv n ps

theorem prime_of_noDiv (n : ℕ) (L : List ℕ) (hn : 2 ≤ n) (hs : L.Pairwise (· ≤ ·))
    (hall : ∀ q, q.Prime → q * q ≤ n → q ∈ L) (h : noDiv n L = true) : n.Prime := by
  by_contra hnp
  have hq := Nat.minFac_prime (show n ≠ 1 by omega)
  have hsq : n.minFac * n.minFac ≤ n := by
    have := Nat.minFac_sq_le_self (by omega) hnp
    rwa [sq] at this
  have hmem := hall _ hq hsq
  have hdvd := Nat.mod_eq_zero_of_dvd (Nat.minFac_dvd n)
  clear hall hnp
  induction L with
  | nil => simp at hmem
  | cons p ps ih =>
    rw [List.pairwise_cons] at hs
    simp only [noDiv] at h
    split_ifs at h with hlt
    · rcases List.mem_cons.mp hmem with heq | hin
      · rw [heq] at hsq
        exact absurd hlt (not_lt.mpr hsq)
      · have hp := hs.1 _ hin
        have hpp : p * p ≤ n.minFac * n.minFac := Nat.mul_le_mul hp hp
        exact absurd hlt (not_lt.mpr (le_trans hpp hsq))
    · simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at h
      rcases List.mem_cons.mp hmem with heq | hin
      · rw [heq] at hdvd
        exact h.1 hdvd
      · exact ih hs.2 h.2 hin

def PL : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47]

theorem PL_sorted : PL.Pairwise (· ≤ ·) := by
  decide +kernel

theorem PL_all_b : (List.range 50).all (fun q => PL.contains q || decide (q < 2) ||
    PL.any (fun p => decide (1 < p) && decide (p < q) && q % p == 0)) = true := by
  decide +kernel

theorem PL_all (q : ℕ) (hq : q < 50) (hp : q.Prime) : q ∈ PL := by
  have h := List.all_eq_true.mp PL_all_b q (List.mem_range.mpr hq)
  simp only [Bool.or_eq_true, List.contains_iff_mem, decide_eq_true_eq, List.any_eq_true,
    Bool.and_eq_true, beq_iff_eq] at h
  rcases h with (h | h) | ⟨p, -, ⟨h1, h2⟩, h3⟩
  · exact h
  · exact absurd hp.two_le (by omega)
  · rcases hp.eq_one_or_self_of_dvd p (Nat.dvd_of_mod_eq_zero h3) with h4 | h4 <;> omega

/-- `pr m` certifies that `m` is prime (for `m < 50 ^ 2`). -/
def pr (m : ℕ) : Bool := decide (2 ≤ m) && decide (m < 2500) && noDiv m PL

theorem prime_of_pr (m : ℕ) (h : pr m = true) : m.Prime := by
  simp only [pr, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨hm, hlt⟩, h⟩ := h
  apply prime_of_noDiv m PL hm PL_sorted _ h
  intro q hq hqq
  apply PL_all q _ hq
  by_contra hge
  push Not at hge
  have : 50 * 50 ≤ q * q := Nat.mul_le_mul hge hge
  omega

/-- Check `good` along a list of witnesses for consecutive values starting at `n0`. -/
def chk (good : ℕ → ℕ × ℕ → Bool) : ℕ → List (ℕ × ℕ) → Bool
  | _, [] => true
  | n, w :: ws => good n w && chk good (n + 1) ws

theorem chk_spec (good : ℕ → ℕ × ℕ → Bool) : ∀ (ws : List (ℕ × ℕ)) (n0 : ℕ),
    chk good n0 ws = true → ∀ i < ws.length, good (n0 + i) (ws.getD i (0, 0)) = true := by
  intro ws
  induction ws with
  | nil => intro n0 _ i hi; simp at hi
  | cons w ws ih =>
    intro n0 h i hi
    simp only [chk, Bool.and_eq_true] at h
    cases i with
    | zero => simpa using h.1
    | succ i =>
      have := ih (n0 + 1) h.2 i (by simpa using hi)
      simpa [show n0 + (i + 1) = n0 + 1 + i by omega] using this

def good (n : ℕ) (w : ℕ × ℕ) : Bool :=
  decide (n = 102) || decide (n = 117) || decide (n = 168) ||
    (decide (w.1 ^ 2 ≤ 6 * n + 2) && pr w.1 && pr (6 * n + 2 - w.1 ^ 2))

def W : List (ℕ × ℕ) := [(3, 0), (5, 0), (3, 0), (3, 0), (3, 0), (3, 0), (11, 0), (3, 0), (5, 0), (3, 0), (5, 0), (11, 0),
  (3, 0), (3, 0), (5, 0), (5, 0), (11, 0), (11, 0), (3, 0), (3, 0), (3, 0), (5, 0), (7, 0), (7, 0),
  (3, 0), (3, 0), (5, 0), (3, 0), (7, 0), (5, 0), (3, 0), (5, 0), (3, 0), (5, 0), (3, 0), (3, 0),
  (5, 0), (3, 0), (3, 0), (5, 0), (3, 0), (11, 0), (3, 0), (7, 0), (3, 0), (3, 0), (5, 0), (3, 0),
  (7, 0), (11, 0), (5, 0), (11, 0), (11, 0), (3, 0), (3, 0), (3, 0), (11, 0), (7, 0), (3, 0), (3, 0),
  (3, 0), (0, 0), (7, 0), (3, 0), (5, 0), (5, 0), (5, 0), (3, 0), (3, 0), (3, 0), (3, 0), (19, 0),
  (7, 0), (3, 0), (3, 0), (5, 0), (0, 0), (3, 0), (5, 0), (7, 0), (3, 0), (5, 0), (7, 0), (13, 0),
  (3, 0), (5, 0), (5, 0), (3, 0), (5, 0), (3, 0), (7, 0), (5, 0), (7, 0), (3, 0), (5, 0), (3, 0),
  (19, 0), (3, 0), (3, 0), (13, 0), (3, 0), (5, 0), (7, 0), (3, 0), (3, 0), (5, 0), (5, 0), (3, 0),
  (3, 0), (5, 0), (5, 0), (29, 0), (3, 0), (7, 0), (5, 0), (3, 0), (5, 0), (3, 0), (3, 0), (3, 0),
  (7, 0), (11, 0), (3, 0), (3, 0), (3, 0), (11, 0), (11, 0), (0, 0), (5, 0), (3, 0), (3, 0), (5, 0),
  (3, 0), (5, 0), (13, 0), (3, 0), (5, 0), (3, 0), (5, 0), (7, 0), (5, 0), (5, 0), (3, 0), (3, 0),
  (3, 0), (3, 0), (29, 0), (11, 0), (7, 0), (5, 0), (5, 0), (5, 0), (3, 0), (7, 0), (3, 0), (5, 0),
  (11, 0), (3, 0), (3, 0), (3, 0), (11, 0), (11, 0), (7, 0), (3, 0), (3, 0), (3, 0), (11, 0), (7, 0),
  (5, 0), (5, 0), (3, 0), (5, 0), (7, 0), (3, 0), (3, 0), (3, 0), (5, 0), (3, 0), (3, 0), (5, 0),
  (3, 0), (11, 0), (7, 0), (5, 0), (5, 0), (11, 0), (29, 0), (3, 0), (3, 0), (3, 0), (23, 0), (19, 0),
  (11, 0), (5, 0), (11, 0), (3, 0), (5, 0), (7, 0), (3, 0), (3, 0), (3, 0), (5, 0), (3, 0), (13, 0),
  (5, 0), (5, 0), (5, 0), (3, 0), (3, 0), (3, 0), (3, 0), (5, 0), (3, 0), (17, 0), (3, 0), (7, 0),
  (11, 0), (11, 0), (5, 0), (3, 0), (3, 0), (5, 0), (3, 0), (17, 0), (3, 0), (7, 0), (5, 0), (3, 0),
  (3, 0), (3, 0), (3, 0), (5, 0), (13, 0), (3, 0), (5, 0), (7, 0), (11, 0), (7, 0), (3, 0), (5, 0),
  (5, 0), (5, 0), (11, 0), (3, 0), (7, 0), (3, 0), (5, 0), (3, 0), (13, 0), (3, 0), (5, 0), (41, 0),
  (17, 0), (5, 0), (5, 0), (5, 0), (5, 0), (7, 0), (3, 0), (5, 0), (5, 0), (5, 0), (3, 0), (5, 0),
  (3, 0), (7, 0), (11, 0), (7, 0), (3, 0), (11, 0), (11, 0), (11, 0), (3, 0), (3, 0), (5, 0), (3, 0),
  (5, 0), (3, 0), (3, 0), (3, 0), (7, 0), (29, 0), (3, 0), (13, 0), (11, 0), (3, 0), (29, 0), (13, 0),
  (5, 0), (3, 0), (3, 0), (11, 0), (7, 0), (3, 0), (3, 0), (5, 0), (5, 0), (13, 0), (3, 0), (5, 0),
  (3, 0), (5, 0), (7, 0), (7, 0), (3, 0), (3, 0), (19, 0), (3, 0), (3, 0), (7, 0), (3, 0), (5, 0),
  (3, 0), (23, 0), (7, 0), (3, 0), (19, 0), (3, 0), (5, 0), (3, 0), (5, 0), (11, 0), (7, 0), (5, 0),
  (7, 0), (13, 0), (5, 0), (7, 0), (3, 0), (3, 0), (5, 0), (11, 0), (17, 0), (3, 0), (3, 0), (11, 0),
  (5, 0), (7, 0), (3, 0), (3, 0), (7, 0), (5, 0), (7, 0), (3, 0), (5, 0), (3, 0), (11, 0), (7, 0),
  (5, 0), (3, 0), (3, 0), (19, 0), (3, 0), (3, 0), (5, 0), (17, 0), (29, 0), (3, 0), (5, 0), (3, 0)]

theorem W_len : W.length = 360 := by
  decide +kernel

theorem W_chk : chk good 41 W = true := by
  decide +kernel

end OMA.P_oeis_a258139_R1_H2_R1_H1

open OMA.P_oeis_a258139_R1_H2_R1_H1 in
theorem OMA.solution : OMA.R_oeis_a258139_R1_H2_R1.H1 := by
  intro n hn h40 h400
  have hg := chk_spec good W 41 W_chk (n - 41) (by rw [W_len]; omega)
  rw [show 41 + (n - 41) = n by omega] at hg
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hn
  obtain ⟨-, -, -, -, h102, h117, h168, -⟩ := hn
  simp only [good, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, h102, h117, h168,
    false_or] at hg
  obtain ⟨⟨h1, h2⟩, h3⟩ := hg
  exact ⟨(W.getD (n - 41) (0, 0)).1, 6 * n + 2 - (W.getD (n - 41) (0, 0)).1 ^ 2,
    prime_of_pr _ h2, prime_of_pr _ h3, by omega⟩
