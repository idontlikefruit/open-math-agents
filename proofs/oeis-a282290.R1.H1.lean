import OMAReductions.R_oeis_a282290_R1
import Mathlib

namespace PtestCore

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

end PtestCore

namespace OMAFaddatA282290

open PtestCore OMA.S_oeis_a282290

def sqf (v : ℕ) : Bool := (List.range (v + 1)).all (fun d => decide (d < 2) || v % (d * d) != 0)

theorem sqf_sound (v : ℕ) (hv : 0 < v) (h : sqf v = true) : Squarefree v := by
  rw [Nat.squarefree_iff_prime_squarefree]
  intro x hx hd
  have h2 := hx.two_le
  have hle : x * x ≤ v := Nat.le_of_dvd hv hd
  have hx' : x ≤ x * x := Nat.le_mul_self x
  have := List.all_eq_true.mp h x (List.mem_range.mpr (by omega))
  simp only [Bool.or_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq] at this
  rcases this with h1 | h1
  · omega
  · exact h1 (Nat.mod_eq_zero_of_dvd hd)

def good (n : ℕ) : List ℕ → Bool
  | [p, e] => ptest p && decide (2 ≤ e) && decide (p ^ e ≤ n) && decide (1 < n - p ^ e) && sqf (n - p ^ e)
  | _ => false

theorem good_sound (n : ℕ) (w : List ℕ) (h : good n w = true) : 0 < a n := by
  match w, h with
  | [p, e], h =>
    simp only [good, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨⟨hp, he⟩, hpe⟩, h1⟩, hs⟩ := h
    have hp' := (ptest_iff p).mp hp
    unfold a
    apply Finset.card_pos.mpr
    refine ⟨p ^ e, ?_⟩
    rw [Finset.mem_filter, Finset.mem_range]
    refine ⟨by omega, ⟨⟨p, e, Nat.prime_iff.mp hp', by omega, rfl⟩, ?_⟩, h1, sqf_sound _ (by omega) hs⟩
    intro hpr
    obtain ⟨f, rfl⟩ : ∃ f, e = f + 2 := ⟨e - 2, by omega⟩
    rw [pow_succ] at hpr
    have := Nat.prime_mul_iff.mp hpr
    rcases this with ⟨_, h3⟩ | ⟨_, h3⟩
    · have := hp'.one_lt; omega
    · have : 1 < p ^ (f + 1) := Nat.one_lt_pow (by omega) hp'.one_lt
      omega

set_option maxRecDepth 100000 in
def W : List (List ℕ) := [[2,2], [2,2], [2,2], [3,2], [2,3], [2,2], [2,2], [3,2], [2,2], [2,2], [2,2], [3,2], [2,2], [2,3], [2,2], [3,2], [2,2], [2,2], [2,2], [3,2], [2,3], [2,2], [2,3], [3,2], [2,2], [2,2], [2,2], [5,2], [2,2], [2,2], [2,2], [3,2], [2,2], [2,2], [2,2], [3,2], [2,2], [2,2], [2,2], [3,2], [2,3], [2,2], [2,2], [3,2], [2,4], [2,3], [2,2], [3,2], [2,2], [2,4], [2,2], [3,2], [2,2], [2,2], [2,2], [3,2], [2,2], [2,2], [2,3], [3,2], [2,2], [2,2], [2,2], [5,2], [2,2], [2,2], [2,2], [3,2], [2,2], [2,2], [2,3], [3,2], [2,2], [2,2], [2,2], [5,2], [2,3], [2,2], [2,2], [3,2], [2,2], [2,2], [2,2], [3,2], [2,2], [2,3], [2,2], [3,2], [2,2], [2,2], [2,2], [3,2], [2,2], [2,3], [2,3], [3,2], [2,2], [2,2], [2,2], [5,2], [2,2], [2,2], [2,2], [3,2], [2,2], [2,2], [2,2], [3,2], [2,2], [2,2], [2,2], [3,2], [2,3], [2,2], [2,2], [3,2], [2,4], [2,2], [2,2], [3,2], [2,4], [2,3], [2,2], [3,2], [2,2], [2,2], [2,2], [3,2], [2,2], [2,2], [2,3], [3,2], [2,2], [2,2], [2,2], [5,2], [2,2], [2,2], [2,2], [3,2], [2,2], [2,2], [2,3], [3,2], [2,2], [2,3], [2,2], [5,2], [2,3], [2,2], [2,2], [3,2], [2,2], [2,2], [2,2], [3,2], [2,2], [2,3], [2,2], [3,2], [2,2], [2,2], [2,2], [3,2], [2,3], [2,2], [2,3], [3,2], [2,2], [2,2], [3,2], [5,2], [2,2], [2,2], [2,2], [5,2], [2,2], [2,2], [2,2], [3,2], [2,2], [2,2], [2,2], [3,2], [2,3], [2,2], [2,2], [3,2], [2,2], [2,2], [2,2], [3,2]]

def checkList : ℕ → List (List ℕ) → Bool
  | _, [] => true
  | n, x :: xs => good n x && checkList (n + 1) xs

theorem checkList_sound : ∀ (l : List (List ℕ)) (n : ℕ), checkList n l = true →
    ∀ i, i < l.length → ∃ x, good (n + i) x = true := by
  intro l
  induction l with
  | nil => intro n _ i hi; simp at hi
  | cons x xs ih =>
    intro n h i hi
    simp only [checkList, Bool.and_eq_true] at h
    cases i with
    | zero => exact ⟨x, by simpa using h.1⟩
    | succ i =>
      obtain ⟨y, hy⟩ := ih (n + 1) h.2 i (by simpa using hi)
      exact ⟨y, by rw [show n + (i + 1) = n + 1 + i by omega]; exact hy⟩

set_option maxRecDepth 100000 in
theorem W_len : W.length = 192 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem W_ok : checkList 9 W = true := by decide +kernel

end OMAFaddatA282290

open OMAFaddatA282290 in
theorem OMA.solution : OMA.R_oeis_a282290_R1.H1 := by
  intro n h1 h2
  obtain ⟨w, hw⟩ := checkList_sound W 9 W_ok (n - 9) (by rw [W_len]; omega)
  rw [show 9 + (n - 9) = n by omega] at hw
  exact good_sound n w hw
