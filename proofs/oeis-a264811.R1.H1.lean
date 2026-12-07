import OMAReductions.R_oeis_a264811_R1
import Mathlib

-- Step oeis-a264811.R1.H1: for 0 < n <= 10000 the trajectory reaches 1 or is eventually periodic.

/-!
Every trajectory from (n, false) with 1 <= n <= 10000 reaches one of the states (10, true), (7, false),
(7, true), each of which returns to itself after 6 steps (`cyc10`, `cyc7f`, `cyc7t`). So the sequence is
eventually periodic with period 6 (`periodic`). `reach f x b` follows the map from (x, b) for at most f steps and
reports whether one of these states was met (`reach_spec`); the kernel evaluates it for all n in 40 blocks of 250
(`c0` to `c39`, at most 9053 steps per n).
-/

namespace A264811W

open OMA.S_oeis_a264811

theorem step_eq (x : ℕ) (b : Bool) :
    step (x, b) = if x % 2 = 0 then (x / 2, b) else if b then (5 * x + 1, false) else (3 * x + 1, true) := by
  unfold step
  simp only [Nat.even_iff]

theorem cyc10 : step^[6] (10, true) = (10, true) := by
  simp [Function.iterate_succ_apply, step_eq]

theorem cyc7f : step^[6] (7, false) = (7, false) := by
  simp [Function.iterate_succ_apply, step_eq]

theorem cyc7t : step^[6] (7, true) = (7, true) := by
  simp [Function.iterate_succ_apply, step_eq]

def reach : ℕ → ℕ → Bool → Bool
  | 0, _, _ => false
  | f + 1, x, b =>
    if (x = 10 ∧ b = true) ∨ x = 7 then true
    else if x % 2 = 0 then reach f (x / 2) b
    else if b then reach f (5 * x + 1) false else reach f (3 * x + 1) true

theorem reach_spec : ∀ (f x : ℕ) (b : Bool), reach f x b = true →
    ∃ (k : ℕ) (c : ℕ × Bool), step^[k] (x, b) = c ∧ step^[6] c = c := by
  intro f
  induction f with
  | zero =>
    intro x b h
    simp [reach] at h
  | succ f ih =>
    intro x b h
    rw [show reach (f + 1) x b = (if (x = 10 ∧ b = true) ∨ x = 7 then true
      else if x % 2 = 0 then reach f (x / 2) b
      else if b then reach f (5 * x + 1) false else reach f (3 * x + 1) true) from rfl] at h
    by_cases h1 : (x = 10 ∧ b = true) ∨ x = 7
    · refine ⟨0, (x, b), rfl, ?_⟩
      rcases h1 with ⟨rfl, rfl⟩ | rfl
      · exact cyc10
      · cases b
        · exact cyc7f
        · exact cyc7t
    · rw [if_neg h1] at h
      by_cases h2 : x % 2 = 0
      · rw [if_pos h2] at h
        obtain ⟨k, c, hk, hc⟩ := ih _ _ h
        refine ⟨k + 1, c, ?_, hc⟩
        rw [Function.iterate_succ_apply, step_eq, if_pos h2]
        exact hk
      · rw [if_neg h2] at h
        cases b with
        | true =>
          simp only [if_true] at h
          obtain ⟨k, c, hk, hc⟩ := ih _ _ h
          refine ⟨k + 1, c, ?_, hc⟩
          rw [Function.iterate_succ_apply, step_eq, if_neg h2]
          simpa using hk
        | false =>
          simp only [Bool.false_eq_true, if_false] at h
          obtain ⟨k, c, hk, hc⟩ := ih _ _ h
          refine ⟨k + 1, c, ?_, hc⟩
          rw [Function.iterate_succ_apply, step_eq, if_neg h2]
          simpa using hk

theorem periodic (n k : ℕ) (c : ℕ × Bool) (hk : step^[k] (n, false) = c) (cyc : step^[6] c = c) :
    ∃ N T : ℕ, 0 < T ∧ ∀ j ≥ N, term n (j + T) = term n j := by
  refine ⟨k, 6, by norm_num, ?_⟩
  intro j hj
  obtain ⟨m, rfl⟩ : ∃ m, j = m + k := ⟨j - k, by omega⟩
  unfold term
  rw [show m + k + 6 = (m + 6) + k by omega, Function.iterate_add_apply, Function.iterate_add_apply step m k, hk,
    Function.iterate_add_apply, cyc]

def allR (a : ℕ) : ℕ → Bool
  | 0 => true
  | n + 1 => reach 10000 (a + n) false && allR a n

theorem allR_spec (a n : ℕ) (h : allR a n = true) (r : ℕ) (ha : a ≤ r) (hr : r < a + n) :
    reach 10000 r false = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [show allR a (n + 1) = (reach 10000 (a + n) false && allR a n) from rfl, Bool.and_eq_true] at h
    by_cases e : r = a + n
    · rw [e]
      exact h.1
    · exact ih h.2 (by omega)

set_option maxHeartbeats 0 in
def c0 : PLift (allR 1 250 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
def c1 : PLift (allR 251 250 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
def c2 : PLift (allR 501 250 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
def c3 : PLift (allR 751 250 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
def c4 : PLift (allR 1001 250 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
def c5 : PLift (allR 1251 250 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
def c6 : PLift (allR 1501 250 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
def c7 : PLift (allR 1751 250 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
def c8 : PLift (allR 2001 250 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
def c9 : PLift (allR 2251 250 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
def c10 : PLift (allR 2501 250 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
def c11 : PLift (allR 2751 250 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
def c12 : PLift (allR 3001 250 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
def c13 : PLift (allR 3251 250 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
def c14 : PLift (allR 3501 250 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
def c15 : PLift (allR 3751 250 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
def c16 : PLift (allR 4001 250 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
def c17 : PLift (allR 4251 250 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
def c18 : PLift (allR 4501 250 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
def c19 : PLift (allR 4751 250 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
def c20 : PLift (allR 5001 250 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
def c21 : PLift (allR 5251 250 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
def c22 : PLift (allR 5501 250 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
def c23 : PLift (allR 5751 250 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
def c24 : PLift (allR 6001 250 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
def c25 : PLift (allR 6251 250 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
def c26 : PLift (allR 6501 250 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
def c27 : PLift (allR 6751 250 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
def c28 : PLift (allR 7001 250 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
def c29 : PLift (allR 7251 250 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
def c30 : PLift (allR 7501 250 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
def c31 : PLift (allR 7751 250 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
def c32 : PLift (allR 8001 250 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
def c33 : PLift (allR 8251 250 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
def c34 : PLift (allR 8501 250 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
def c35 : PLift (allR 8751 250 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
def c36 : PLift (allR 9001 250 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
def c37 : PLift (allR 9251 250 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
def c38 : PLift (allR 9501 250 = true) := ⟨by decide +kernel⟩
set_option maxHeartbeats 0 in
def c39 : PLift (allR 9751 250 = true) := ⟨by decide +kernel⟩

theorem all_reach (n : ℕ) (h1 : 1 ≤ n) (h2 : n ≤ 10000) : reach 10000 n false = true := by
  have h : (1 ≤ n ∧ n < 251) ∨ (251 ≤ n ∧ n < 501) ∨ (501 ≤ n ∧ n < 751) ∨ (751 ≤ n ∧ n < 1001) ∨ (1001 ≤ n ∧ n < 1251) ∨ (1251 ≤ n ∧ n < 1501) ∨ (1501 ≤ n ∧ n < 1751) ∨ (1751 ≤ n ∧ n < 2001) ∨ (2001 ≤ n ∧ n < 2251) ∨ (2251 ≤ n ∧ n < 2501) ∨ (2501 ≤ n ∧ n < 2751) ∨ (2751 ≤ n ∧ n < 3001) ∨ (3001 ≤ n ∧ n < 3251) ∨ (3251 ≤ n ∧ n < 3501) ∨ (3501 ≤ n ∧ n < 3751) ∨ (3751 ≤ n ∧ n < 4001) ∨ (4001 ≤ n ∧ n < 4251) ∨ (4251 ≤ n ∧ n < 4501) ∨ (4501 ≤ n ∧ n < 4751) ∨ (4751 ≤ n ∧ n < 5001) ∨ (5001 ≤ n ∧ n < 5251) ∨ (5251 ≤ n ∧ n < 5501) ∨ (5501 ≤ n ∧ n < 5751) ∨ (5751 ≤ n ∧ n < 6001) ∨ (6001 ≤ n ∧ n < 6251) ∨ (6251 ≤ n ∧ n < 6501) ∨ (6501 ≤ n ∧ n < 6751) ∨ (6751 ≤ n ∧ n < 7001) ∨ (7001 ≤ n ∧ n < 7251) ∨ (7251 ≤ n ∧ n < 7501) ∨ (7501 ≤ n ∧ n < 7751) ∨ (7751 ≤ n ∧ n < 8001) ∨ (8001 ≤ n ∧ n < 8251) ∨ (8251 ≤ n ∧ n < 8501) ∨ (8501 ≤ n ∧ n < 8751) ∨ (8751 ≤ n ∧ n < 9001) ∨ (9001 ≤ n ∧ n < 9251) ∨ (9251 ≤ n ∧ n < 9501) ∨ (9501 ≤ n ∧ n < 9751) ∨ (9751 ≤ n ∧ n < 10001) := by omega
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · exact allR_spec 1 250 c0.down n h.1 (by omega)
  · exact allR_spec 251 250 c1.down n h.1 (by omega)
  · exact allR_spec 501 250 c2.down n h.1 (by omega)
  · exact allR_spec 751 250 c3.down n h.1 (by omega)
  · exact allR_spec 1001 250 c4.down n h.1 (by omega)
  · exact allR_spec 1251 250 c5.down n h.1 (by omega)
  · exact allR_spec 1501 250 c6.down n h.1 (by omega)
  · exact allR_spec 1751 250 c7.down n h.1 (by omega)
  · exact allR_spec 2001 250 c8.down n h.1 (by omega)
  · exact allR_spec 2251 250 c9.down n h.1 (by omega)
  · exact allR_spec 2501 250 c10.down n h.1 (by omega)
  · exact allR_spec 2751 250 c11.down n h.1 (by omega)
  · exact allR_spec 3001 250 c12.down n h.1 (by omega)
  · exact allR_spec 3251 250 c13.down n h.1 (by omega)
  · exact allR_spec 3501 250 c14.down n h.1 (by omega)
  · exact allR_spec 3751 250 c15.down n h.1 (by omega)
  · exact allR_spec 4001 250 c16.down n h.1 (by omega)
  · exact allR_spec 4251 250 c17.down n h.1 (by omega)
  · exact allR_spec 4501 250 c18.down n h.1 (by omega)
  · exact allR_spec 4751 250 c19.down n h.1 (by omega)
  · exact allR_spec 5001 250 c20.down n h.1 (by omega)
  · exact allR_spec 5251 250 c21.down n h.1 (by omega)
  · exact allR_spec 5501 250 c22.down n h.1 (by omega)
  · exact allR_spec 5751 250 c23.down n h.1 (by omega)
  · exact allR_spec 6001 250 c24.down n h.1 (by omega)
  · exact allR_spec 6251 250 c25.down n h.1 (by omega)
  · exact allR_spec 6501 250 c26.down n h.1 (by omega)
  · exact allR_spec 6751 250 c27.down n h.1 (by omega)
  · exact allR_spec 7001 250 c28.down n h.1 (by omega)
  · exact allR_spec 7251 250 c29.down n h.1 (by omega)
  · exact allR_spec 7501 250 c30.down n h.1 (by omega)
  · exact allR_spec 7751 250 c31.down n h.1 (by omega)
  · exact allR_spec 8001 250 c32.down n h.1 (by omega)
  · exact allR_spec 8251 250 c33.down n h.1 (by omega)
  · exact allR_spec 8501 250 c34.down n h.1 (by omega)
  · exact allR_spec 8751 250 c35.down n h.1 (by omega)
  · exact allR_spec 9001 250 c36.down n h.1 (by omega)
  · exact allR_spec 9251 250 c37.down n h.1 (by omega)
  · exact allR_spec 9501 250 c38.down n h.1 (by omega)
  · exact allR_spec 9751 250 c39.down n h.1 (by omega)

theorem main : ∀ n : ℕ, 0 < n → n ≤ 10000 → (∃ k : ℕ, 0 < k ∧ term n k = 1) ∨
    ∃ N T : ℕ, 0 < T ∧ ∀ k ≥ N, term n (k + T) = term n k := by
  intro n h1 h2
  obtain ⟨k, c, hk, hc⟩ := reach_spec _ _ _ (all_reach n h1 h2)
  exact Or.inr (periodic n k c hk hc)

end A264811W

theorem OMA.solution : OMA.R_oeis_a264811_R1.H1 := A264811W.main
