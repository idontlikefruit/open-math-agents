import OMAReductions.R_oeis_a382055_R1_H3_R1
import Mathlib

/-!
# Explicit witnesses in bases `b = 8 r + 6`

For `q = b ^ (2 r + 1)` and `m = (b - 1) (q ^ 2 - 1) / (b + 1) - q`, the base-`b` digits of `m (m + 1)`
(least significant first) are four blocks of `2 r + 1` digits. Inside each block the even and odd
positions run through arithmetic progressions with difference `±8`:

* `2, 8r, 9, 8r-8, 17, …, 8r+1`
* `8r+3, 6, 8r-5, 14, …, 3`
* `8r+4, 5, 8r-4, 13, …, 4`
* `1, 8r-1, 10, 8r-9, 18, …, 8r+2`

Together they are the residues `1, …, 8r+4` once each. The value of the digit string is computed
with the closed forms of `∑ x^j` and `∑ j x^j` (`x = b^2`); the identity with `m (m + 1)` is a rational
function identity in `r` and `P = b^(2r)`.
-/

namespace Q27A382055

open Finset

/-- `pairs e o k = [e 0, o 0, e 1, o 1, …, e (k-1), o (k-1)]`. -/
def pairs (e o : ℕ → ℕ) : ℕ → List ℕ
  | 0 => []
  | k + 1 => pairs e o k ++ [e k, o k]

/-- A segment of `2 r + 1` digits: `r` pairs, then `e r`. -/
def seg (e o : ℕ → ℕ) (r : ℕ) : List ℕ := pairs e o r ++ [e r]

theorem pairs_length (e o : ℕ → ℕ) (k : ℕ) : (pairs e o k).length = 2 * k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [pairs, ih]; ring

theorem seg_length (e o : ℕ → ℕ) (r : ℕ) : (seg e o r).length = 2 * r + 1 := by
  simp [seg, pairs_length]

theorem mem_pairs (e o : ℕ → ℕ) (k v : ℕ) :
    v ∈ pairs e o k ↔ ∃ j < k, v = e j ∨ v = o j := by
  induction k with
  | zero => simp [pairs]
  | succ k ih =>
    simp only [pairs, List.mem_append, ih, List.mem_cons, List.not_mem_nil, or_false]
    constructor
    · rintro (⟨j, hj, h⟩ | h | h)
      · exact ⟨j, by omega, h⟩
      · exact ⟨k, by omega, Or.inl h⟩
      · exact ⟨k, by omega, Or.inr h⟩
    · rintro ⟨j, hj, h⟩
      by_cases hjk : j = k
      · subst hjk; rcases h with h | h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr h)
      · exact Or.inl ⟨j, by omega, h⟩

theorem mem_seg (e o : ℕ → ℕ) (r v : ℕ) :
    v ∈ seg e o r ↔ (∃ j < r, v = e j ∨ v = o j) ∨ v = e r := by
  simp [seg, mem_pairs]

theorem ofDigits_pairs (b : ℕ) (e o : ℕ → ℕ) (k : ℕ) :
    ((Nat.ofDigits b (pairs e o k) : ℕ) : ℚ) =
      ∑ j ∈ range k, ((e j : ℚ) + b * o j) * ((b : ℚ) ^ 2) ^ j := by
  induction k with
  | zero => simp [pairs]
  | succ k ih =>
    rw [pairs, Nat.ofDigits_append, pairs_length, sum_range_succ, Nat.cast_add, Nat.cast_mul, ih]
    simp only [Nat.ofDigits_cons, Nat.ofDigits_nil]
    push_cast
    ring

theorem ofDigits_seg (b : ℕ) (e o : ℕ → ℕ) (r : ℕ) :
    ((Nat.ofDigits b (seg e o r) : ℕ) : ℚ) =
      ∑ j ∈ range r, ((e j : ℚ) + b * o j) * ((b : ℚ) ^ 2) ^ j + e r * ((b : ℚ) ^ 2) ^ r := by
  rw [seg, Nat.ofDigits_append, pairs_length, Nat.cast_add, Nat.cast_mul, ofDigits_pairs]
  simp only [Nat.ofDigits_cons, Nat.ofDigits_nil]
  push_cast
  ring

/-- Sums of `x ^ j` and `j * x ^ j`. -/
theorem geom1 (x : ℚ) (k : ℕ) :
    (x - 1) ^ 2 * ∑ j ∈ range k, (j : ℚ) * x ^ j = ((k : ℚ) - 1) * x ^ (k + 1) - k * x ^ k + x := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ, mul_add, ih]
    push_cast
    ring

theorem geom0 (x : ℚ) (k : ℕ) : (x - 1) * ∑ j ∈ range k, x ^ j = x ^ k - 1 := by
  rw [mul_comm, geom_sum_mul]

/-- A segment sum with linear digits and a possible exception at `j = 0`. -/
theorem lin_sum (r : ℕ) (x b : ℚ) (e o : ℕ → ℕ) (e0 e1 o0 o1 c : ℚ)
    (he : ∀ j < r, (e j : ℚ) = e0 + e1 * j + (if j = 0 then c else 0))
    (ho : ∀ j < r, (o j : ℚ) = o0 + o1 * j) :
    ∑ j ∈ range r, ((e j : ℚ) + b * o j) * x ^ j =
      (e0 + b * o0) * ∑ j ∈ range r, x ^ j + (e1 + b * o1) * ∑ j ∈ range r, (j : ℚ) * x ^ j
        + (if r = 0 then 0 else c) := by
  have h1 : ∑ j ∈ range r, ((e j : ℚ) + b * o j) * x ^ j =
      ∑ j ∈ range r, ((e0 + b * o0) * x ^ j + (e1 + b * o1) * ((j : ℚ) * x ^ j)
        + (if j = 0 then c else 0)) := by
    refine sum_congr rfl fun j hj => ?_
    have hj := mem_range.mp hj
    rw [he j hj, ho j hj]
    split_ifs with h0
    · subst h0; simp; ring
    · ring
  rw [h1, sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, sum_ite_eq' (range r) 0]
  simp only [mem_range]
  by_cases hr : r = 0 <;> simp [hr, Nat.pos_of_ne_zero]


theorem mem_seg_e (e o : ℕ → ℕ) (r v j : ℕ) (hj : j ≤ r) (h : v = e j) : v ∈ seg e o r := by
  rw [mem_seg]
  rcases Nat.lt_or_ge j r with hlt | hge
  · exact Or.inl ⟨j, hlt, Or.inl h⟩
  · right; rw [h, show j = r by omega]

theorem mem_seg_o (e o : ℕ → ℕ) (r v j : ℕ) (hj : j < r) (h : v = o j) : v ∈ seg e o r := by
  rw [mem_seg]; exact Or.inl ⟨j, hj, Or.inr h⟩

def eA (_r j : ℕ) : ℕ := if j = 0 then 2 else 8 * j + 1
def oA (r j : ℕ) : ℕ := 8 * (r - j)
def eB (r j : ℕ) : ℕ := 8 * (r - j) + 3
def oB (_r j : ℕ) : ℕ := 8 * j + 6
def eC (r j : ℕ) : ℕ := 8 * (r - j) + 4
def oC (_r j : ℕ) : ℕ := 8 * j + 5
def eD (_r j : ℕ) : ℕ := if j = 0 then 1 else 8 * j + 2
def oD (r j : ℕ) : ℕ := 8 * (r - j) - 1

/-- The base-`(8r+6)` digits (least significant first) of `m (m + 1)`. -/
def digs (r : ℕ) : List ℕ :=
  seg (eA r) (oA r) r ++ (seg (eB r) (oB r) r ++ (seg (eC r) (oC r) r ++ seg (eD r) (oD r) r))

theorem digs_length (r : ℕ) : (digs r).length = 8 * r + 4 := by
  simp [digs, seg_length]; ring

theorem mem_digs (r v : ℕ) : v ∈ digs r ↔ 1 ≤ v ∧ v ≤ 8 * r + 4 := by
  constructor
  · intro h
    simp only [digs, List.mem_append, mem_seg, eA, oA, eB, oB, eC, oC, eD, oD] at h
    rcases h with ((⟨j, hj, h | h⟩ | h) | (⟨j, hj, h | h⟩ | h) | (⟨j, hj, h | h⟩ | h) |
        (⟨j, hj, h | h⟩ | h)) <;> (try split_ifs at h) <;> omega
  · rintro ⟨h1, h2⟩
    have hm : v % 8 < 8 := Nat.mod_lt _ (by norm_num)
    simp only [digs, List.mem_append]
    interval_cases hv : v % 8
    · exact Or.inl (mem_seg_o _ _ r v (r - v / 8) (by omega) (by simp only [oA]; omega))
    · by_cases h1' : v = 1
      · exact Or.inr (Or.inr (Or.inr (mem_seg_e _ _ r v 0 (by omega) (by simp [eD, h1']))))
      · exact Or.inl (mem_seg_e _ _ r v (v / 8) (by omega)
          (by simp only [eA]; split_ifs <;> omega))
    · by_cases h2' : v = 2
      · exact Or.inl (mem_seg_e _ _ r v 0 (by omega) (by simp [eA, h2']))
      · exact Or.inr (Or.inr (Or.inr (mem_seg_e _ _ r v (v / 8) (by omega)
          (by simp only [eD]; split_ifs <;> omega))))
    · exact Or.inr (Or.inl (mem_seg_e _ _ r v (r - v / 8) (by omega) (by simp only [eB]; omega)))
    · exact Or.inr (Or.inr (Or.inl
        (mem_seg_e _ _ r v (r - v / 8) (by omega) (by simp only [eC]; omega))))
    · exact Or.inr (Or.inr (Or.inl
        (mem_seg_o _ _ r v (v / 8) (by omega) (by simp only [oC]; omega))))
    · exact Or.inr (Or.inl (mem_seg_o _ _ r v (v / 8) (by omega) (by simp only [oB]; omega)))
    · exact Or.inr (Or.inr (Or.inr
        (mem_seg_o _ _ r v (r - 1 - v / 8) (by omega) (by simp only [oD]; omega))))

theorem digs_perm (r : ℕ) : (digs r).Perm (List.range' 1 (8 * r + 4)) := by
  have hfin : (digs r).toFinset = (List.range' 1 (8 * r + 4)).toFinset := by
    ext v; simp only [List.mem_toFinset, mem_digs, List.mem_range'_1]; omega
  have hnd : (digs r).Nodup := by
    rw [← Multiset.coe_nodup, ← Multiset.toFinset_card_eq_card_iff_nodup]
    change (digs r).toFinset.card = (digs r).length
    rw [hfin, List.toFinset_card_of_nodup List.nodup_range', digs_length, List.length_range']
  exact List.perm_of_nodup_nodup_toFinset_eq hnd List.nodup_range' hfin


theorem ite_fix (r : ℕ) (x c : ℚ) :
    (if r = 0 then 0 else c) + (if r = 0 then c else 0) * x ^ r = c := by
  split_ifs with h <;> simp [h]

theorem digs_value (r : ℕ) :
    ((Nat.ofDigits (8 * r + 6) (digs r) : ℕ) : ℚ) =
      ((((8 * r + 6 : ℚ) - 1) * (((8 * r + 6 : ℚ) ^ (2 * r + 1)) ^ 2 - 1)
        - ((8 * r + 6 : ℚ) + 1) * (8 * r + 6 : ℚ) ^ (2 * r + 1)) / ((8 * r + 6 : ℚ) + 1)) *
      ((((8 * r + 6 : ℚ) - 1) * (((8 * r + 6 : ℚ) ^ (2 * r + 1)) ^ 2 - 1)
        - ((8 * r + 6 : ℚ) + 1) * (8 * r + 6 : ℚ) ^ (2 * r + 1)) / ((8 * r + 6 : ℚ) + 1) + 1) := by
  set b : ℕ := 8 * r + 6 with hb
  have hbq : (b : ℚ) = 8 * r + 6 := by rw [hb]; push_cast; ring
  rw [← hbq]
  set X : ℚ := (b : ℚ) ^ 2 with hX
  rw [digs, Nat.ofDigits_append, Nat.ofDigits_append, Nat.ofDigits_append, seg_length, seg_length,
    seg_length]
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow]
  rw [ofDigits_seg, ofDigits_seg, ofDigits_seg, ofDigits_seg]
  rw [lin_sum r X b (eA r) (oA r) 1 8 (8 * r) (-8) 1 (fun j _ => by
        simp only [eA]; split_ifs with h <;> simp [h] <;> ring)
      (fun j hj => by simp only [oA]; push_cast [Nat.cast_sub hj.le]; ring)]
  rw [lin_sum r X b (eB r) (oB r) (8 * r + 3) (-8) 6 8 0 (fun j hj => by
        simp only [eB]; push_cast [Nat.cast_sub hj.le]; simp; ring)
      (fun j _ => by simp only [oB]; push_cast; ring)]
  rw [lin_sum r X b (eC r) (oC r) (8 * r + 4) (-8) 5 8 0 (fun j hj => by
        simp only [eC]; push_cast [Nat.cast_sub hj.le]; simp; ring)
      (fun j _ => by simp only [oC]; push_cast; ring)]
  rw [lin_sum r X b (eD r) (oD r) 2 8 (8 * r - 1) (-8) (-1) (fun j _ => by
        simp only [eD]; split_ifs with h <;> simp [h] <;> ring)
      (fun j hj => by
        simp only [oD]
        have h1 : 1 ≤ 8 * (r - j) := by omega
        push_cast [Nat.cast_sub h1, Nat.cast_sub hj.le]; ring)]
  have hAr : ((eA r r : ℕ) : ℚ) = 8 * r + 1 + (if r = 0 then 1 else 0) := by
    simp only [eA]; split_ifs with h <;> simp [h]; ring
  have hDr : ((eD r r : ℕ) : ℚ) = 8 * r + 2 + (if r = 0 then -1 else 0) := by
    simp only [eD]; split_ifs with h <;> simp [h]; ring
  have hBr : ((eB r r : ℕ) : ℚ) = 3 := by simp [eB]
  have hCr : ((eC r r : ℕ) : ℚ) = 4 := by simp [eC]
  rw [hAr, hBr, hCr, hDr]
  set P : ℚ := X ^ r with hP
  have hX1 : X - 1 ≠ 0 := by
    rw [hX, hbq]; nlinarith [sq_nonneg (r : ℚ), (Nat.cast_nonneg r : (0 : ℚ) ≤ r)]
  have hG0 : ∑ j ∈ range r, X ^ j = (P - 1) / (X - 1) := by
    rw [eq_div_iff hX1, mul_comm, geom0]
  have hG1 : ∑ j ∈ range r, (j : ℚ) * X ^ j = (((r : ℚ) - 1) * (P * X) - r * P + X) / (X - 1) ^ 2 := by
    rw [eq_div_iff (pow_ne_zero 2 hX1), mul_comm, geom1, pow_succ]
  have hq : ((b : ℚ) ^ (2 * r + 1)) = b * P := by
    rw [hP, hX, ← pow_mul, pow_succ, mul_comm]
  have e1 := ite_fix r X 1
  have e2 := ite_fix r X (-1)
  have e0 : (if r = 0 then (0 : ℚ) else 0) = 0 := by simp
  rw [hq, hG0, hG1]
  have hb1 : (b : ℚ) + 1 ≠ 0 := by rw [hbq]; positivity
  by_cases hr : r = 0
  · subst hr
    simp [hP, hX, hbq]
    norm_num
  · simp only [hr, if_false, add_zero]
    rw [hX, hbq]
    have hX1' : ((8 * r + 6 : ℚ)) ^ 2 - 1 ≠ 0 := by rw [← hbq]; exact hX1
    field_simp
    ring


theorem sol : OMA.R_oeis_a382055_R1_H3_R1.H1 := by
  intro r b q
  have hb : b = 8 * r + 6 := rfl
  have hqdef : q = b ^ (2 * r + 1) := rfl
  have hb6 : 6 ≤ b := by omega
  have hqb : b ≤ q := by
    rw [hqdef]; exact Nat.le_self_pow (by omega) b
  have hq1 : 1 ≤ q ^ 2 := Nat.one_le_pow _ _ (by omega)
  set K := (b - 1) * (q ^ 2 - 1) with hK
  have hdvd : b + 1 ∣ K := by
    have h1 : b + 1 ∣ q + 1 := by
      have := Odd.nat_add_dvd_pow_add_pow b 1 (⟨r, rfl⟩ : Odd (2 * r + 1))
      simpa [hqdef] using this
    have h2 : q ^ 2 - 1 = (q + 1) * (q - 1) := by
      have := Nat.sq_sub_sq q 1
      simpa using this
    exact Dvd.dvd.mul_left (h2 ▸ Dvd.dvd.mul_right h1 _) _
  have hle : q ≤ K / (b + 1) := by
    rw [Nat.le_div_iff_mul_le (by omega)]
    have hK' : (K : ℚ) = ((b : ℚ) - 1) * ((q : ℚ) ^ 2 - 1) := by
      rw [hK]; push_cast [Nat.cast_sub (show 1 ≤ b by omega), Nat.cast_sub hq1]; ring
    have hbq : (6 : ℚ) ≤ b := by exact_mod_cast hb6
    have hqq : (b : ℚ) ≤ q := by exact_mod_cast hqb
    have : ((q * (b + 1) : ℕ) : ℚ) ≤ (K : ℚ) := by
      rw [hK']; push_cast; nlinarith
    exact_mod_cast this
  have hMq : ((K / (b + 1) - q : ℕ) : ℚ) =
      (((b : ℚ) - 1) * ((q : ℚ) ^ 2 - 1) - ((b : ℚ) + 1) * q) / ((b : ℚ) + 1) := by
    rw [Nat.cast_sub hle, Nat.cast_div hdvd (by positivity), hK]
    push_cast [Nat.cast_sub (show 1 ≤ b by omega), Nat.cast_sub hq1]
    field_simp
  have hval : (K / (b + 1) - q) * (K / (b + 1) - q + 1) = Nat.ofDigits b (digs r) := by
    have h := digs_value r
    have hbq : (b : ℚ) = 8 * r + 6 := by rw [hb]; push_cast; ring
    have hqq : (q : ℚ) = (b : ℚ) ^ (2 * r + 1) := by rw [hqdef]; push_cast; ring
    rw [← hbq, ← hqq] at h
    have : (((K / (b + 1) - q) * (K / (b + 1) - q + 1) : ℕ) : ℚ) = ((Nat.ofDigits b (digs r) : ℕ) : ℚ) := by
      rw [h]; push_cast; rw [hMq]
    exact_mod_cast this
  show (Nat.digits b ((K / (b + 1) - q) * (K / (b + 1) - q + 1))).Perm (List.range' 1 (b - 2))
  rw [hval, Nat.digits_ofDigits b (by omega) (digs r)
    (fun l hl => by have := (mem_digs r l).1 hl; omega)
    (fun h => by have := (mem_digs r _).1 (List.getLast_mem h); omega),
    show b - 2 = 8 * r + 4 by omega]
  exact digs_perm r

end Q27A382055

theorem OMA.solution : OMA.R_oeis_a382055_R1_H3_R1.H1 := Q27A382055.sol
