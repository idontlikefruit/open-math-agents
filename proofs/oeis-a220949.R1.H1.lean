-- Credit: @Qwer2077

import OMAReductions.R_oeis_a220949_R1

/-!
# Proof of oeis-a220949.R1.H1

Certifies for every `1 ≤ n ≤ 100` a prime `p ≤ n ^ 2 + 22` such that
`P n = ∑ k ∈ range (n + 1), (2 * k + 1) * X ^ (n - k)` is irreducible in `(ZMod p)[X]`.
Uses base-`2^36` Kronecker-packed polynomials over `ZMod p`, Frobenius matrix iteration
to verify `f ∣ X ^ (p ^ n) - X`, and 12-bit packed inverse witnesses for Rabin coprimality
at each prime divisor `q ∣ n`.
-/

namespace OMAProofA220949

open Finset Polynomial

private def B : ℕ := 68719476736 -- 2 ^ 36

private theorem hB_pos : 0 < B := by decide

private def powB : ℕ → ℕ
  | 0 => 1
  | k + 1 => powB k * B

private theorem powB_eq : ∀ k : ℕ, powB k = B ^ k
  | 0 => rfl
  | k + 1 => by simp [powB, powB_eq k, pow_succ]

private theorem noDiv_sound {p : ℕ} :
    ∀ {qs : List ℕ},
      (qs.foldr (fun q acc => if q * q ≤ p then (p % q != 0) && acc else acc) true) = true →
      ∀ q ∈ qs, q * q ≤ p → p % q ≠ 0
  | [], _, _, h, _ => by cases h
  | r :: rs, h, q, hmem, hsq => by
    simp only [List.foldr_cons] at h
    rcases List.mem_cons.mp hmem with rfl | hmem'
    · rw [if_pos hsq] at h
      simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at h
      exact h.1
    · split_ifs at h with hr
      · simp only [Bool.and_eq_true] at h
        exact noDiv_sound h.2 q hmem' hsq
      · exact noDiv_sound h q hmem' hsq

private def primesLt64 : List ℕ :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61]

private def isPrime4096 (p : ℕ) : Bool :=
  2 ≤ p && primesLt64.foldr
    (fun q acc => if q * q ≤ p then (p % q != 0) && acc else acc) true

private theorem prime_lt64_mem : ∀ q < 64, q.Prime → q ∈ primesLt64 := by
  decide +kernel

private theorem isPrime4096_sound {p : ℕ} (hp : p < 4096) (h : isPrime4096 p = true) :
    p.Prime := by
  simp only [isPrime4096, Bool.and_eq_true, decide_eq_true_eq] at h
  by_contra hnp
  set q := p.minFac
  have hqp : q.Prime := Nat.minFac_prime (by omega)
  have hqd : q ∣ p := Nat.minFac_dvd p
  have hqsq : q * q ≤ p := by simpa [sq] using Nat.minFac_sq_le_self (by omega) hnp
  have hq64 : q < 64 := by nlinarith
  exact noDiv_sound h.2 q (prime_lt64_mem q hq64 hqp) hqsq (Nat.mod_eq_zero_of_dvd hqd)

private def Packed (n : ℕ) (c : ℕ → ℕ) (V : ℕ) : Prop :=
  V = ∑ i ∈ range n, c i * B ^ i ∧ ∀ i < n, c i < B

private noncomputable def polyOf (p n : ℕ) (c : ℕ → ℕ) : (ZMod p)[X] :=
  ∑ i ∈ range n, C ((c i : ℕ) : ZMod p) * X ^ i

private theorem sum_lt_powB (c : ℕ → ℕ) :
    ∀ k : ℕ, (∀ i < k, c i < B) → ∑ i ∈ range k, c i * B ^ i < B ^ k
  | 0, _ => by simp
  | k + 1, hc => by
    rw [sum_range_succ]
    have ih := sum_lt_powB c k (fun i hi => hc i (by omega))
    have hk : c k + 1 ≤ B := hc k (by omega)
    have hpow : B ^ (k + 1) = B * B ^ k := pow_succ' B k
    have : (c k + 1) * B ^ k ≤ B * B ^ k := Nat.mul_le_mul_right _ hk
    nlinarith

private theorem packed_split_top {m : ℕ} {c : ℕ → ℕ} {V : ℕ} (hP : Packed (m + 1) c V) :
    V / B ^ m = c m ∧ Packed m c (V % B ^ m) := by
  rcases hP with ⟨rfl, hc⟩
  rw [sum_range_succ]
  set lo := ∑ i ∈ range m, c i * B ^ i
  have hlo : lo < B ^ m := sum_lt_powB c m (fun i hi => hc i (by omega))
  have hpos : 0 < B ^ m := pow_pos hB_pos m
  refine ⟨?_, ?_, fun i hi => hc i (by omega)⟩
  · rw [Nat.add_mul_div_right _ _ hpos, Nat.div_eq_of_lt hlo, zero_add]
  · rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlo]

private theorem packed_split_bot {m : ℕ} {c : ℕ → ℕ} {V : ℕ} (hP : Packed (m + 1) c V) :
    V % B = c 0 ∧ Packed m (fun i => c (i + 1)) (V / B) := by
  rcases hP with ⟨rfl, hc⟩
  rw [sum_range_succ']
  have hfac : ∑ i ∈ range m, c (i + 1) * B ^ (i + 1) =
      (∑ i ∈ range m, c (i + 1) * B ^ i) * B := by
    rw [Finset.sum_mul]
    refine sum_congr rfl fun i _ => ?_
    rw [pow_succ, mul_assoc]
  rw [hfac, pow_zero, mul_one, add_comm]
  refine ⟨?_, ?_, fun i hi => hc (i + 1) (by omega)⟩
  · rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (hc 0 (by omega))]
  · rw [Nat.add_mul_div_right _ _ hB_pos, Nat.div_eq_of_lt (hc 0 (by omega)), zero_add]

private theorem packed_add {n : ℕ} {a b : ℕ → ℕ} {A U : ℕ}
    (ha : Packed n a A) (hb : Packed n b U) (hbd : ∀ i < n, a i + b i < B) :
    Packed n (fun i => a i + b i) (A + U) := by
  refine ⟨?_, hbd⟩
  rw [ha.1, hb.1, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => by ring

private theorem packed_smul_shift {n k s : ℕ} {a : ℕ → ℕ} {A : ℕ}
    (ha : Packed n a A) (hbd : ∀ i < n, s * a i < B) :
    Packed (n + k) (fun i => if k ≤ i then s * a (i - k) else 0) (s * A * B ^ k) := by
  refine ⟨?_, ?_⟩
  · rw [ha.1, mul_sum, sum_mul, add_comm n k, sum_range_add]
    have h0 : ∑ i ∈ range k, (if k ≤ i then s * a (i - k) else 0) * B ^ i = 0 := by
      apply sum_eq_zero; intro i hi; rw [mem_range] at hi; simp [show ¬ k ≤ i by omega]
    rw [h0, zero_add]
    refine sum_congr rfl fun i _ => ?_
    simp only [show k ≤ k + i by omega, ↓reduceIte, Nat.add_sub_cancel_left]
    rw [pow_add]; ring
  · intro i hi
    dsimp only
    split_ifs with hki
    · exact hbd (i - k) (by omega)
    · exact hB_pos

private def convFn (n : ℕ) (a b : ℕ → ℕ) (t : ℕ) : ℕ :=
  ∑ i ∈ range n, if i ≤ t ∧ t - i < n then a i * b (t - i) else 0

private theorem convFn_le {n p : ℕ} {a b : ℕ → ℕ}
    (ha : ∀ i < n, a i < p) (hb : ∀ j < n, b j < p) (t : ℕ) :
    convFn n a b t ≤ n * (p * p) := by
  unfold convFn
  calc ∑ i ∈ range n, (if i ≤ t ∧ t - i < n then a i * b (t - i) else 0)
      ≤ ∑ _i ∈ range n, (p * p) := by
        apply sum_le_sum; intro i hi; rw [mem_range] at hi
        split_ifs with h
        · exact Nat.mul_le_mul (le_of_lt (ha i hi)) (le_of_lt (hb (t - i) h.2))
        · exact Nat.zero_le _
    _ = n * (p * p) := by rw [sum_const, card_range, smul_eq_mul]

private theorem packed_mul {n : ℕ} {a b : ℕ → ℕ} {A U : ℕ}
    (ha : Packed n a A) (hb : Packed n b U)
    (hbd : ∀ t < 2 * n, convFn n a b t < B) :
    Packed (2 * n) (convFn n a b) (A * U) := by
  refine ⟨?_, hbd⟩
  rw [ha.1, hb.1, sum_mul_sum]
  symm
  calc ∑ t ∈ range (2 * n), convFn n a b t * B ^ t
      = ∑ t ∈ range (2 * n), ∑ i ∈ range n,
          (if i ≤ t ∧ t - i < n then a i * b (t - i) * B ^ t else 0) := by
        refine sum_congr rfl fun t _ => ?_
        unfold convFn; rw [sum_mul]
        refine sum_congr rfl fun i _ => by split_ifs <;> simp
    _ = ∑ i ∈ range n, ∑ t ∈ range (2 * n),
          (if i ≤ t ∧ t - i < n then a i * b (t - i) * B ^ t else 0) := sum_comm
    _ = ∑ i ∈ range n, ∑ j ∈ range n, a i * B ^ i * (b j * B ^ j) := by
        refine sum_congr rfl fun i hi => ?_
        rw [mem_range] at hi
        rw [show ∑ t ∈ range (2 * n),
              (if i ≤ t ∧ t - i < n then a i * b (t - i) * B ^ t else 0) =
            ∑ t ∈ Ico i (i + n), a i * b (t - i) * B ^ t by
          rw [← sum_filter]; refine sum_congr ?_ (fun _ _ => rfl)
          ext t; simp only [mem_filter, mem_range, mem_Ico]; omega]
        refine sum_nbij' (fun t => t - i) (fun j => i + j) ?_ ?_ ?_ ?_ ?_
        · intro t ht; rw [mem_Ico] at ht; rw [mem_range]; omega
        · intro j hj; rw [mem_range] at hj; rw [mem_Ico]; omega
        · intro t ht; rw [mem_Ico] at ht; omega
        · intro j _; omega
        · intro t ht; rw [mem_Ico] at ht
          have hp : B ^ t = B ^ i * B ^ (t - i) := by rw [← pow_add, Nat.add_sub_cancel' ht.1]
          rw [hp]; ring

private theorem polyOf_mul {p n : ℕ} (a b : ℕ → ℕ) :
    polyOf p (2 * n) (convFn n a b) = polyOf p n a * polyOf p n b := by
  unfold polyOf
  rw [sum_mul_sum]
  calc ∑ t ∈ range (2 * n), C ((convFn n a b t : ℕ) : ZMod p) * X ^ t
      = ∑ t ∈ range (2 * n), ∑ i ∈ range n,
          (if i ≤ t ∧ t - i < n then C (((a i * b (t - i) : ℕ) : ZMod p)) * X ^ t else 0) := by
        refine sum_congr rfl fun t _ => ?_
        unfold convFn; rw [Nat.cast_sum, map_sum, sum_mul]
        refine sum_congr rfl fun i _ => by split_ifs <;> simp
    _ = ∑ i ∈ range n, ∑ t ∈ range (2 * n),
          (if i ≤ t ∧ t - i < n then C (((a i * b (t - i) : ℕ) : ZMod p)) * X ^ t else 0) :=
        sum_comm
    _ = ∑ i ∈ range n, ∑ j ∈ range n,
          C ((a i : ℕ) : ZMod p) * X ^ i * (C ((b j : ℕ) : ZMod p) * X ^ j) := by
        refine sum_congr rfl fun i hi => ?_
        rw [mem_range] at hi
        rw [show ∑ t ∈ range (2 * n),
              (if i ≤ t ∧ t - i < n then C (((a i * b (t - i) : ℕ) : ZMod p)) * X ^ t else 0) =
            ∑ t ∈ Ico i (i + n), C (((a i * b (t - i) : ℕ) : ZMod p)) * X ^ t by
          rw [← sum_filter]; refine sum_congr ?_ (fun _ _ => rfl)
          ext t; simp only [mem_filter, mem_range, mem_Ico]; omega]
        refine sum_nbij' (fun t => t - i) (fun j => i + j) ?_ ?_ ?_ ?_ ?_
        · intro t ht; rw [mem_Ico] at ht; rw [mem_range]; omega
        · intro j hj; rw [mem_range] at hj; rw [mem_Ico]; omega
        · intro t ht; rw [mem_Ico] at ht; omega
        · intro j _; omega
        · intro t ht; rw [mem_Ico] at ht
          have hp : (X : (ZMod p)[X]) ^ t = X ^ i * X ^ (t - i) := by
            rw [← pow_add, Nat.add_sub_cancel' ht.1]
          rw [hp, Nat.cast_mul, map_mul]; ring

private theorem polyOf_add {p n : ℕ} (a b : ℕ → ℕ) :
    polyOf p n (fun i => a i + b i) = polyOf p n a + polyOf p n b := by
  unfold polyOf; rw [← sum_add_distrib]
  refine sum_congr rfl fun i _ => by rw [Nat.cast_add, map_add, add_mul]

private theorem polyOf_smul_shift {p n k s : ℕ} (a : ℕ → ℕ) :
    polyOf p (n + k) (fun i => if k ≤ i then s * a (i - k) else 0) =
      C ((s : ℕ) : ZMod p) * polyOf p n a * X ^ k := by
  unfold polyOf
  rw [add_comm n k, sum_range_add]
  have h0 : ∑ i ∈ range k,
      C (((if k ≤ i then s * a (i - k) else 0 : ℕ) : ZMod p)) * X ^ i = 0 := by
    apply sum_eq_zero; intro i hi; rw [mem_range] at hi; simp [show ¬ k ≤ i by omega]
  rw [h0, zero_add, mul_sum, sum_mul]
  refine sum_congr rfl fun i _ => ?_
  simp only [show k ≤ k + i by omega, ↓reduceIte, Nat.add_sub_cancel_left]
  rw [pow_add, Nat.cast_mul, map_mul]; ring

private theorem polyOf_mod {p n : ℕ} (a : ℕ → ℕ) :
    polyOf p n (fun i => a i % p) = polyOf p n a := by
  unfold polyOf
  refine sum_congr rfl fun i _ => by rw [ZMod.natCast_mod]

private def reduceLanes (p : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | k + 1, v => (v % B) % p + B * reduceLanes p k (v / B)

private theorem reduceLanes_spec {p : ℕ} (hp0 : 0 < p) (hpB : p < B) :
    ∀ (k : ℕ) (a : ℕ → ℕ) (v : ℕ), Packed k a v →
      Packed k (fun i => a i % p) (reduceLanes p k v) ∧ ∀ i < k, a i % p < p
  | 0, _, _, _ => ⟨⟨by simp [reduceLanes], fun _ h => by omega⟩, fun _ h => by omega⟩
  | k + 1, a, v, hP => by
    obtain ⟨hbot, hrest⟩ := packed_split_bot hP
    obtain ⟨⟨hsum, _⟩, _⟩ := reduceLanes_spec hp0 hpB k (fun i => a (i + 1)) (v / B) hrest
    refine ⟨⟨?_, fun i _ => lt_trans (Nat.mod_lt _ hp0) hpB⟩, fun i _ => Nat.mod_lt _ hp0⟩
    simp only [reduceLanes, hbot, hsum, mul_sum]
    rw [sum_range_succ', pow_zero, mul_one, add_comm]
    congr 1
    refine sum_congr rfl fun i _ => by rw [pow_succ]; ring

private def unpack12 (p : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | k + 1, w => (w % 4096) % p + B * unpack12 p k (w / 4096)

private theorem unpack12_spec {p : ℕ} (hp0 : 0 < p) (hpB : p < B) :
    ∀ (k w : ℕ), ∃ c : ℕ → ℕ, Packed k c (unpack12 p k w) ∧ ∀ i < k, c i < p
  | 0, _ => ⟨fun _ => 0, ⟨by simp [unpack12], fun _ h => by omega⟩, fun _ h => by omega⟩
  | k + 1, w => by
    obtain ⟨c, ⟨hsum, _⟩, hcp⟩ := unpack12_spec hp0 hpB k (w / 4096)
    let c' : ℕ → ℕ := fun i => match i with | 0 => (w % 4096) % p | j + 1 => c j
    refine ⟨c', ⟨?_, ?_⟩, ?_⟩
    · simp only [unpack12, hsum, mul_sum]
      rw [sum_range_succ', pow_zero, mul_one, add_comm]
      congr 1
      refine sum_congr rfl fun i _ => by simp only [c']; rw [pow_succ]; ring
    · intro i hi
      cases i with
      | zero => exact lt_trans (Nat.mod_lt _ hp0) hpB
      | succ j => exact lt_trans (hcp j (by omega)) hpB
    · intro i hi
      cases i with
      | zero => exact Nat.mod_lt _ hp0
      | succ j => exact hcp j (by omega)

private def subPoly (p : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 0
  | k + 1, a, b => (a % B + p - b % B) % p + B * subPoly p k (a / B) (b / B)

private theorem subPoly_spec {p : ℕ} (hp0 : 0 < p) (hpB : p < B) :
    ∀ (k : ℕ) (a b : ℕ → ℕ) (A U : ℕ),
      Packed k a A → Packed k b U → (∀ i < k, b i < p) →
      ∃ c : ℕ → ℕ, Packed k c (subPoly p k A U) ∧ (∀ i < k, c i < p) ∧
        polyOf p k c = polyOf p k a - polyOf p k b
  | 0, _, _, _, _, _, _, _ =>
    ⟨fun _ => 0, ⟨by simp [subPoly], fun _ h => by omega⟩, fun _ h => by omega, by simp [polyOf]⟩
  | k + 1, a, b, A, U, hA, hU, hbp => by
    obtain ⟨ha0, hAr⟩ := packed_split_bot hA
    obtain ⟨hb0, hUr⟩ := packed_split_bot hU
    obtain ⟨c, ⟨hsum, _⟩, hcp, hpoly⟩ :=
      subPoly_spec hp0 hpB k (fun i => a (i + 1)) (fun i => b (i + 1)) (A / B) (U / B)
        hAr hUr (fun i hi => hbp (i + 1) (by omega))
    let c' : ℕ → ℕ := fun i => match i with | 0 => (a 0 + p - b 0) % p | j + 1 => c j
    refine ⟨c', ⟨?_, ?_⟩, ?_, ?_⟩
    · simp only [subPoly, ha0, hb0, hsum, mul_sum]
      rw [sum_range_succ', pow_zero, mul_one, add_comm]
      congr 1
      refine sum_congr rfl fun i _ => by simp only [c']; rw [pow_succ]; ring
    · intro i hi; cases i with
      | zero => exact lt_trans (Nat.mod_lt _ hp0) hpB
      | succ j => exact lt_trans (hcp j (by omega)) hpB
    · intro i hi; cases i with
      | zero => exact Nat.mod_lt _ hp0
      | succ j => exact hcp j (by omega)
    · have h0cast : (((a 0 + p - b 0) % p : ℕ) : ZMod p) = (a 0 : ZMod p) - (b 0 : ZMod p) := by
        rw [ZMod.natCast_mod]
        have hle : b 0 ≤ a 0 + p := by have := hbp 0 (by omega); omega
        rw [Nat.cast_sub hle, Nat.cast_add, ZMod.natCast_self, add_zero]
      have hshift : ∀ (d : ℕ → ℕ),
          polyOf p (k + 1) d = C ((d 0 : ℕ) : ZMod p) + X * polyOf p k (fun i => d (i + 1)) := by
        intro d; unfold polyOf; rw [sum_range_succ', pow_zero, mul_one, add_comm, mul_sum]
        congr 1; refine sum_congr rfl fun i _ => by rw [pow_succ']; ring
      rw [hshift c', hshift a, hshift b]
      change C (((a 0 + p - b 0) % p : ℕ) : ZMod p) + X * polyOf p k c = _
      rw [h0cast, hpoly, map_sub]; ring

private def remLoop (p g : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, c => c
  | k + 1, shHi, shLo, c =>
    let hi := c / shHi
    let lo := c % shHi
    let top := hi % p
    let c' := if top == 0 then lo else lo + top * g * shLo
    remLoop p g k (shHi / B) (shLo / B) c'

private theorem remLoop_spec {p n g : ℕ} {gc : ℕ → ℕ} {f : (ZMod p)[X]}
    (hn : 1 ≤ n) (hn100 : n ≤ 100) (hp0 : 0 < p) (hp4 : p < 4096)
    (hg : Packed n gc g) (hgp : ∀ i < n, gc i < p)
    (hf : f = X ^ n - polyOf p n gc) :
    ∀ (k : ℕ) (hk : k ≤ n) (a : ℕ → ℕ) (c : ℕ),
      Packed (n + k) a c →
      (∀ i < n + k, a i ≤ (2 * n - k) * (p * p)) →
      ∃ r : ℕ → ℕ, Packed n r (remLoop p g k (B ^ (n + k - 1)) (B ^ (k - 1)) c) ∧
        f ∣ polyOf p n r - polyOf p (n + k) a
  | 0, _, a, c, hP, _ => ⟨a, by simpa [remLoop] using hP, by simp⟩
  | k + 1, hk, a, c, hP, hbd => by
    have hshHi : B ^ (n + (k + 1) - 1) = B ^ (n + k) := rfl
    have hshLo : B ^ ((k + 1) - 1) = B ^ k := rfl
    have hdivHi : B ^ (n + k) / B = B ^ (n + k - 1) := by
      conv_lhs => rw [show n + k = (n + k - 1) + 1 by omega, pow_succ, Nat.mul_div_cancel _ hB_pos]
    have hdivLo : k = 0 ∨ B ^ k / B = B ^ (k - 1) := by
      cases k with
      | zero => left; rfl
      | succ k' => right; rw [pow_succ, Nat.mul_div_cancel _ hB_pos]; rfl
    have hP_assoc : Packed (n + k + 1) a c := by rwa [← add_assoc] at hP
    simp only [remLoop, hshHi, hshLo, hdivHi]
    rw [show n + (k + 1) = n + k + 1 by omega]
    obtain ⟨hhi, hlo⟩ := packed_split_top (m := n + k) hP_assoc
    rw [hhi]
    set top := a (n + k) % p
    have htop_lt : top < p := Nat.mod_lt _ hp0
    have hB_big : 2 * n * (p * p) < B := by
      have h1 : n * (p * p) ≤ 100 * (4096 * 4096) :=
        Nat.mul_le_mul hn100 (Nat.mul_le_mul (le_of_lt hp4) (le_of_lt hp4))
      have h2 : B = 68719476736 := rfl
      rw [h2, mul_assoc]; omega
    have hstep_poly : polyOf p (n + k + 1) a =
        polyOf p (n + k) a + C ((top : ℕ) : ZMod p) * X ^ (n + k) := by
      unfold polyOf; rw [sum_range_succ, ZMod.natCast_mod]
    by_cases ht0 : top == 0
    · rw [if_pos ht0]
      have ht0' : top = 0 := beq_iff_eq.mp ht0
      have hbd' : ∀ i < n + k, a i ≤ (2 * n - k) * (p * p) := fun i hi =>
        le_trans (hbd i (by omega)) (Nat.mul_le_mul_right _ (by omega))
      have hrec : ∃ r : ℕ → ℕ,
          Packed n r (remLoop p g k (B ^ (n + k - 1)) (B ^ k / B) (c % B ^ (n + k))) ∧
          f ∣ polyOf p n r - polyOf p (n + k) a := by
        rcases hdivLo with rfl | hdl
        · exact ⟨a, by simpa [remLoop] using hlo, by simp⟩
        · rw [hdl]; exact remLoop_spec hn hn100 hp0 hp4 hg hgp hf k (by omega) a _ hlo hbd'
      obtain ⟨r, hrP, hrd⟩ := hrec
      refine ⟨r, hrP, ?_⟩
      rw [hstep_poly, ht0', Nat.cast_zero, map_zero, zero_mul, add_zero]
      exact hrd
    · rw [if_neg ht0]
      let addc : ℕ → ℕ := fun i => if k ≤ i then top * gc (i - k) else 0
      have hsm : Packed (n + k) addc (top * g * B ^ k) :=
        packed_smul_shift hg (fun i hi => by
          have : top * gc i ≤ p * p := Nat.mul_le_mul (le_of_lt htop_lt) (le_of_lt (hgp i hi))
          nlinarith)
      have hbd' : ∀ i < n + k, a i + addc i ≤ (2 * n - k) * (p * p) := by
        intro i hi
        have h1 := hbd i (by omega)
        have h2 : addc i ≤ p * p := by
          dsimp only [addc]; split_ifs with hki
          · exact Nat.mul_le_mul (le_of_lt htop_lt) (le_of_lt (hgp (i - k) (by omega)))
          · exact Nat.zero_le _
        have hsub : (2 * n - (k + 1)) + 1 = 2 * n - k := by omega
        calc a i + addc i ≤ (2 * n - (k + 1)) * (p * p) + p * p := Nat.add_le_add h1 h2
          _ = (2 * n - (k + 1) + 1) * (p * p) := by ring
          _ = (2 * n - k) * (p * p) := by rw [hsub]
      have hP' : Packed (n + k) (fun i => a i + addc i) (c % B ^ (n + k) + top * g * B ^ k) :=
        packed_add hlo hsm (fun i hi => lt_of_le_of_lt (hbd' i hi)
          (lt_of_le_of_lt (Nat.mul_le_mul_right _ (by omega)) hB_big))
      have hrec : ∃ r : ℕ → ℕ,
          Packed n r (remLoop p g k (B ^ (n + k - 1)) (B ^ k / B)
            (c % B ^ (n + k) + top * g * B ^ k)) ∧
          f ∣ polyOf p n r - polyOf p (n + k) (fun i => a i + addc i) := by
        rcases hdivLo with rfl | hdl
        · exact ⟨fun i => a i + addc i, by simpa [remLoop] using hP', by simp⟩
        · rw [hdl]; exact remLoop_spec hn hn100 hp0 hp4 hg hgp hf k (by omega) _ _ hP' hbd'
      obtain ⟨r, hrP, hrd⟩ := hrec
      refine ⟨r, hrP, ?_⟩
      have hdiff : polyOf p (n + k) (fun i => a i + addc i) - polyOf p (n + k + 1) a =
          -(C ((top : ℕ) : ZMod p) * X ^ k * f) := by
        rw [polyOf_add, polyOf_smul_shift, hstep_poly, hf, pow_add]; ring
      have hd1 : f ∣ polyOf p (n + k) (fun i => a i + addc i) - polyOf p (n + k + 1) a := by
        rw [hdiff]; exact dvd_neg.mpr (dvd_mul_left f _)
      have hsum : polyOf p n r - polyOf p (n + k + 1) a =
          (polyOf p n r - polyOf p (n + k) (fun i => a i + addc i)) +
          (polyOf p (n + k) (fun i => a i + addc i) - polyOf p (n + k + 1) a) := by ring
      rw [hsum]; exact dvd_add hrd hd1

private def mulMod (p n g shHi shLo a b : ℕ) : ℕ :=
  reduceLanes p n (remLoop p g n shHi shLo (a * b))

private theorem mulMod_spec {p n g : ℕ} {gc a b : ℕ → ℕ} {A U : ℕ} {f : (ZMod p)[X]}
    (hn : 1 ≤ n) (hn100 : n ≤ 100) (hp0 : 0 < p) (hp4 : p < 4096)
    (hg : Packed n gc g) (hgp : ∀ i < n, gc i < p)
    (hf : f = X ^ n - polyOf p n gc)
    (hA : Packed n a A) (hap : ∀ i < n, a i < p)
    (hU : Packed n b U) (hbp : ∀ i < n, b i < p) :
    ∃ r : ℕ → ℕ, Packed n r (mulMod p n g (powB (2 * n - 1)) (powB (n - 1)) A U) ∧
      (∀ i < n, r i < p) ∧ f ∣ polyOf p n r - polyOf p n a * polyOf p n b := by
  have hpB : p < B := by have : B = 68719476736 := rfl; omega
  have hB_big : n * (p * p) < B := by
    have : n * (p * p) ≤ 100 * (4096 * 4096) :=
      Nat.mul_le_mul hn100 (Nat.mul_le_mul (le_of_lt hp4) (le_of_lt hp4))
    have : B = 68719476736 := rfl; omega
  have hmul : Packed (2 * n) (convFn n a b) (A * U) :=
    packed_mul hA hU (fun t _ => lt_of_le_of_lt (convFn_le hap hbp t) hB_big)
  have hbd : ∀ i < n + n, convFn n a b i ≤ (2 * n - n) * (p * p) := fun i _ => by
    rw [show 2 * n - n = n by omega]; exact convFn_le hap hbp i
  have hmul' : Packed (n + n) (convFn n a b) (A * U) := by
    simpa [two_mul] using hmul
  obtain ⟨r0, hr0P, hr0d⟩ :=
    remLoop_spec hn hn100 hp0 hp4 hg hgp hf n le_rfl (convFn n a b) (A * U) hmul' hbd
  obtain ⟨hrP, hrp⟩ := reduceLanes_spec hp0 hpB n r0 _ hr0P
  refine ⟨fun i => r0 i % p, ?_, hrp, ?_⟩
  · simpa [mulMod, powB_eq, two_mul] using hrP
  · rw [polyOf_mod, ← polyOf_mul]
    simpa [two_mul] using hr0d

private def powModAux (p n g shHi shLo : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, acc => acc
  | fuel + 1, base, e, acc =>
    if e == 0 then acc
    else
      let acc' := if e % 2 == 1 then mulMod p n g shHi shLo acc base else acc
      powModAux p n g shHi shLo fuel (mulMod p n g shHi shLo base base) (e / 2) acc'

private theorem packed_one {n : ℕ} (hn : 1 ≤ n) :
    Packed n (fun i => if i = 0 then 1 else 0) 1 := by
  refine ⟨?_, ?_⟩
  · cases n with
    | zero => omega
    | succ m =>
      rw [sum_range_succ']; simp
  · intro i _; dsimp only; split_ifs <;> decide

private theorem polyOf_one {p n : ℕ} (hn : 1 ≤ n) :
    polyOf p n (fun i => if i = 0 then 1 else 0) = 1 := by
  cases n with
  | zero => omega
  | succ m => unfold polyOf; rw [sum_range_succ']; simp

private theorem dvd_sub_mul {R : Type*} [CommRing R] {f a a' b b' : R}
    (ha : f ∣ a - a') (hb : f ∣ b - b') : f ∣ a * b - a' * b' := by
  have : a * b - a' * b' = (a - a') * b + a' * (b - b') := by ring
  rw [this]; exact dvd_add (dvd_mul_of_dvd_left ha b) (dvd_mul_of_dvd_right hb a')

private theorem powModAux_spec {p n g : ℕ} {gc : ℕ → ℕ} {f : (ZMod p)[X]}
    (hn : 1 ≤ n) (hn100 : n ≤ 100) (hp0 : 0 < p) (hp4 : p < 4096)
    (hg : Packed n gc g) (hgp : ∀ i < n, gc i < p)
    (hf : f = X ^ n - polyOf p n gc) :
    ∀ (fuel : ℕ) (bc ac : ℕ → ℕ) (base e acc : ℕ) (bP aP : (ZMod p)[X]),
      e < 2 ^ fuel →
      Packed n bc base → (∀ i < n, bc i < p) → f ∣ polyOf p n bc - bP →
      Packed n ac acc → (∀ i < n, ac i < p) → f ∣ polyOf p n ac - aP →
      ∃ rc : ℕ → ℕ, Packed n rc (powModAux p n g (powB (2 * n - 1)) (powB (n - 1)) fuel base e acc) ∧
        (∀ i < n, rc i < p) ∧ f ∣ polyOf p n rc - aP * bP ^ e
  | 0, _, ac, _, e, acc, _, aP, he, _, _, _, hA, hap, hAd => by
    have : e = 0 := by omega
    subst this; exact ⟨ac, by simpa [powModAux] using hA, hap, by simpa using hAd⟩
  | fuel + 1, bc, ac, base, e, acc, bP, aP, he, hB', hbp, hBd, hA, hap, hAd => by
    unfold powModAux
    by_cases he0 : e == 0
    · rw [if_pos he0]
      have : e = 0 := beq_iff_eq.mp he0
      subst this; exact ⟨ac, hA, hap, by simpa using hAd⟩
    · rw [if_neg he0]
      have he2 : e / 2 < 2 ^ fuel := by rw [pow_succ'] at he; omega
      obtain ⟨b2c, hB2, hb2p, hB2d⟩ :=
        mulMod_spec hn hn100 hp0 hp4 hg hgp hf hB' hbp hB' hbp
      have hB2d' : f ∣ polyOf p n b2c - bP ^ 2 := by
        have h1 : f ∣ polyOf p n bc * polyOf p n bc - bP * bP := dvd_sub_mul hBd hBd
        have h2 : polyOf p n b2c - bP ^ 2 =
            (polyOf p n b2c - polyOf p n bc * polyOf p n bc) +
            (polyOf p n bc * polyOf p n bc - bP * bP) := by ring
        rw [h2]; exact dvd_add hB2d h1
      by_cases hodd : e % 2 == 1
      · rw [if_pos hodd]
        have hodd' : e % 2 = 1 := beq_iff_eq.mp hodd
        obtain ⟨a'c, hA', ha'p, hA'd⟩ :=
          mulMod_spec hn hn100 hp0 hp4 hg hgp hf hA hap hB' hbp
        have hA'd' : f ∣ polyOf p n a'c - aP * bP := by
          have h1 : f ∣ polyOf p n ac * polyOf p n bc - aP * bP := dvd_sub_mul hAd hBd
          have h2 : polyOf p n a'c - aP * bP =
              (polyOf p n a'c - polyOf p n ac * polyOf p n bc) +
              (polyOf p n ac * polyOf p n bc - aP * bP) := by ring
          rw [h2]; exact dvd_add hA'd h1
        obtain ⟨rc, hR, hrp, hRd⟩ :=
          powModAux_spec hn hn100 hp0 hp4 hg hgp hf fuel b2c a'c _ (e / 2) _ (bP ^ 2) (aP * bP)
            he2 hB2 hb2p hB2d' hA' ha'p hA'd'
        refine ⟨rc, hR, hrp, ?_⟩
        have hexp : aP * bP * (bP ^ 2) ^ (e / 2) = aP * bP ^ e := by
          rw [← pow_mul, mul_assoc, ← pow_succ', show 2 * (e / 2) + 1 = e by omega]
        rwa [hexp] at hRd
      · rw [if_neg hodd]
        have heven : e % 2 = 0 := by have := beq_iff_eq.not.mp hodd; omega
        obtain ⟨rc, hR, hrp, hRd⟩ :=
          powModAux_spec hn hn100 hp0 hp4 hg hgp hf fuel b2c ac _ (e / 2) _ (bP ^ 2) aP
            he2 hB2 hb2p hB2d' hA hap hAd
        refine ⟨rc, hR, hrp, ?_⟩
        have hexp : aP * (bP ^ 2) ^ (e / 2) = aP * bP ^ e := by
          rw [← pow_mul, show 2 * (e / 2) = e by omega]
        rwa [hexp] at hRd

private def buildRows (p n g shHi shLo xp : ℕ) : ℕ → ℕ → List ℕ
  | 0, _ => []
  | k + 1, cur => cur :: buildRows p n g shHi shLo xp k (mulMod p n g shHi shLo cur xp)

private theorem buildRows_spec {p n g xp : ℕ} {gc xpc : ℕ → ℕ} {f : (ZMod p)[X]}
    (hn : 1 ≤ n) (hn100 : n ≤ 100) (hp0 : 0 < p) (hp4 : p < 4096)
    (hg : Packed n gc g) (hgp : ∀ i < n, gc i < p)
    (hf : f = X ^ n - polyOf p n gc)
    (hxp : Packed n xpc xp) (hxpp : ∀ i < n, xpc i < p)
    (hxpd : f ∣ polyOf p n xpc - X ^ p) :
    ∀ (k j cur : ℕ) (cc : ℕ → ℕ),
      Packed n cc cur → (∀ i < n, cc i < p) → f ∣ polyOf p n cc - (X ^ p) ^ j →
      (buildRows p n g (powB (2 * n - 1)) (powB (n - 1)) xp k cur).length = k ∧
      ∀ t, t < k → ∃ rc : ℕ → ℕ,
        Packed n rc ((buildRows p n g (powB (2 * n - 1)) (powB (n - 1)) xp k cur).getD t 0) ∧
        (∀ i < n, rc i < p) ∧ f ∣ polyOf p n rc - (X ^ p) ^ (j + t)
  | 0, _, _, _, _, _, _ => ⟨rfl, fun _ ht => by omega⟩
  | k + 1, j, cur, cc, hC, hcp, hCd => by
    obtain ⟨nc, hN, hnp, hNd⟩ :=
      mulMod_spec hn hn100 hp0 hp4 hg hgp hf hC hcp hxp hxpp
    have hNd' : f ∣ polyOf p n nc - (X ^ p) ^ (j + 1) := by
      have h1 := dvd_sub_mul hCd hxpd
      have h2 : polyOf p n nc - (X ^ p) ^ (j + 1) =
          (polyOf p n nc - polyOf p n cc * polyOf p n xpc) +
          (polyOf p n cc * polyOf p n xpc - (X ^ p) ^ j * X ^ p) := by rw [pow_succ]; ring
      rw [h2]; exact dvd_add hNd h1
    obtain ⟨hlen, hget⟩ :=
      buildRows_spec hn hn100 hp0 hp4 hg hgp hf hxp hxpp hxpd k (j + 1) _ nc hN hnp hNd'
    refine ⟨by simp [buildRows, hlen], fun t ht => ?_⟩
    cases t with
    | zero => exact ⟨cc, by simpa [buildRows] using hC, hcp, by simpa using hCd⟩
    | succ t' =>
      obtain ⟨rc, hR, hrp, hRd⟩ := hget t' (by omega)
      refine ⟨rc, by simpa [buildRows] using hR, hrp, ?_⟩
      rwa [show j + 1 + t' = j + (t' + 1) by omega] at hRd

private def frobAccum : List ℕ → ℕ → ℕ → ℕ
  | [], _, acc => acc
  | row :: rows, h, acc =>
    let c := h % B
    let acc' := if c == 0 then acc else acc + c * row
    frobAccum rows (h / B) acc'

private theorem frobAccum_spec {p n : ℕ} {f : (ZMod p)[X]}
    (hn100 : n ≤ 100) (hp4 : p < 4096) :
    ∀ (rows : List ℕ) (m h acc j : ℕ) (hc ac : ℕ → ℕ),
      rows.length = m → m + j ≤ n →
      Packed m hc h → (∀ t < m, hc t < p) →
      Packed n ac acc → (∀ i < n, ac i ≤ j * (p * p)) →
      (∀ t < m, ∃ rc : ℕ → ℕ, Packed n rc (rows.getD t 0) ∧
        (∀ i < n, rc i < p) ∧ f ∣ polyOf p n rc - (X ^ p) ^ (j + t)) →
      ∃ out : ℕ → ℕ, Packed n out (frobAccum rows h acc) ∧
        f ∣ polyOf p n out - (polyOf p n ac +
          ∑ t ∈ range m, C ((hc t : ℕ) : ZMod p) * (X ^ p) ^ (j + t))
  | [], 0, _, acc, _, _, ac, _, _, _, _, hA, _, _ =>
    ⟨ac, by simpa [frobAccum] using hA, by simp⟩
  | [], _ + 1, _, _, _, _, _, hlen, _, _, _, _, _, _ => by simp at hlen
  | _ :: _, 0, _, _, _, _, _, hlen, _, _, _, _, _, _ => by simp at hlen
  | row :: rows, m + 1, h, acc, j, hc, ac, hlen, hmj, hH, hhp, hA, habd, hrows => by
    simp only [List.length_cons, Nat.succ.injEq] at hlen
    obtain ⟨hh0, hHr⟩ := packed_split_bot hH
    obtain ⟨r0c, hR0, hr0p, hR0d⟩ := hrows 0 (by omega)
    simp only [List.getD_cons_zero, add_zero] at hR0 hR0d
    have hrows' : ∀ t < m, ∃ rc : ℕ → ℕ, Packed n rc (rows.getD t 0) ∧
        (∀ i < n, rc i < p) ∧ f ∣ polyOf p n rc - (X ^ p) ^ (j + 1 + t) := by
      intro t ht
      obtain ⟨rc, hR, hrp, hRd⟩ := hrows (t + 1) (by omega)
      exact ⟨rc, by simpa using hR, hrp, by rwa [show j + (t + 1) = j + 1 + t by omega] at hRd⟩
    have hsum_split : ∑ t ∈ range (m + 1), C ((hc t : ℕ) : ZMod p) * (X ^ p) ^ (j + t) =
        C ((hc 0 : ℕ) : ZMod p) * (X ^ p) ^ j +
        ∑ t ∈ range m, C ((hc (t + 1) : ℕ) : ZMod p) * (X ^ p) ^ (j + 1 + t) := by
      rw [sum_range_succ', add_zero, add_comm]
      congr 1; refine sum_congr rfl fun t _ => by rw [show j + (t + 1) = j + 1 + t by omega]
    simp only [frobAccum, hh0]
    have hB_big : n * (p * p) < B := by
      have : n * (p * p) ≤ 100 * (4096 * 4096) :=
        Nat.mul_le_mul hn100 (Nat.mul_le_mul (le_of_lt hp4) (le_of_lt hp4))
      have : B = 68719476736 := rfl; omega
    by_cases h0 : hc 0 == 0
    · rw [if_pos h0]
      have h0' : hc 0 = 0 := beq_iff_eq.mp h0
      obtain ⟨out, hO, hOd⟩ :=
        frobAccum_spec hn100 hp4 rows m (h / B) acc (j + 1) (fun t => hc (t + 1)) ac
          hlen (by omega) hHr (fun t ht => hhp (t + 1) (by omega)) hA
          (fun i hi => le_trans (habd i hi) (Nat.mul_le_mul_right _ (by omega))) hrows'
      refine ⟨out, hO, ?_⟩
      rw [hsum_split, h0', Nat.cast_zero, map_zero, zero_mul, zero_add]
      exact hOd
    · rw [if_neg h0]
      have hsm : Packed n (fun i => hc 0 * r0c i) (hc 0 * row) := by
        have := packed_smul_shift (k := 0) (s := hc 0) hR0 (fun i hi => by
          have : hc 0 * r0c i ≤ p * p :=
            Nat.mul_le_mul (le_of_lt (hhp 0 (by omega))) (le_of_lt (hr0p i hi))
          nlinarith)
        simpa using this
      have habd' : ∀ i < n, ac i + hc 0 * r0c i ≤ (j + 1) * (p * p) := by
        intro i hi
        have h1 := habd i hi
        have h2 : hc 0 * r0c i ≤ p * p :=
          Nat.mul_le_mul (le_of_lt (hhp 0 (by omega))) (le_of_lt (hr0p i hi))
        nlinarith
      have hA' : Packed n (fun i => ac i + hc 0 * r0c i) (acc + hc 0 * row) :=
        packed_add hA hsm (fun i hi => lt_of_le_of_lt (habd' i hi)
          (lt_of_le_of_lt (Nat.mul_le_mul_right _ (by omega)) hB_big))
      obtain ⟨out, hO, hOd⟩ :=
        frobAccum_spec hn100 hp4 rows m (h / B) (acc + hc 0 * row) (j + 1)
          (fun t => hc (t + 1)) (fun i => ac i + hc 0 * r0c i)
          hlen (by omega) hHr (fun t ht => hhp (t + 1) (by omega)) hA' habd' hrows'
      refine ⟨out, hO, ?_⟩
      have hpa' : polyOf p n (fun i => ac i + hc 0 * r0c i) =
          polyOf p n ac + C ((hc 0 : ℕ) : ZMod p) * polyOf p n r0c := by
        rw [polyOf_add]; congr 1
        have := polyOf_smul_shift (p := p) (n := n) (k := 0) (s := hc 0) r0c
        simpa using this
      rw [hpa'] at hOd
      rw [hsum_split]
      have hstep : f ∣ C ((hc 0 : ℕ) : ZMod p) * polyOf p n r0c -
          C ((hc 0 : ℕ) : ZMod p) * (X ^ p) ^ j := by
        rw [← mul_sub]; exact dvd_mul_of_dvd_right hR0d _
      have hcomb : polyOf p n out - (polyOf p n ac +
            (C ((hc 0 : ℕ) : ZMod p) * (X ^ p) ^ j +
             ∑ t ∈ range m, C ((hc (t + 1) : ℕ) : ZMod p) * (X ^ p) ^ (j + 1 + t))) =
          (polyOf p n out - (polyOf p n ac + C ((hc 0 : ℕ) : ZMod p) * polyOf p n r0c +
            ∑ t ∈ range m, C ((hc (t + 1) : ℕ) : ZMod p) * (X ^ p) ^ (j + 1 + t))) +
          (C ((hc 0 : ℕ) : ZMod p) * polyOf p n r0c -
            C ((hc 0 : ℕ) : ZMod p) * (X ^ p) ^ j) := by ring
      rw [hcomb]; exact dvd_add hOd hstep

private theorem polyOf_pow_prime {p n : ℕ} (hp : p.Prime) (c : ℕ → ℕ) :
    (polyOf p n c) ^ p = ∑ t ∈ range n, C ((c t : ℕ) : ZMod p) * (X ^ p) ^ t := by
  have : Fact p.Prime := ⟨hp⟩
  unfold polyOf
  induction n with
  | zero => simp [zero_pow hp.ne_zero]
  | succ m ih =>
    rw [sum_range_succ, sum_range_succ, add_pow_char, ih, mul_pow, ← map_pow,
      ZMod.pow_card, ← pow_mul, ← pow_mul, mul_comm m p]

private def applyFrob (p n : ℕ) (rows : List ℕ) (h : ℕ) : ℕ :=
  reduceLanes p n (frobAccum rows h 0)

private def buildFrobSeq (p n : ℕ) (rows : List ℕ) : ℕ → ℕ → List ℕ
  | 0, cur => [cur]
  | k + 1, cur => cur :: buildFrobSeq p n rows k (applyFrob p n rows cur)

private theorem buildFrobSeq_spec {p n : ℕ} {rows : List ℕ} {f : (ZMod p)[X]}
    (hn100 : n ≤ 100) (hp : p.Prime) (hp4 : p < 4096)
    (hrlen : rows.length = n)
    (hrows : ∀ t < n, ∃ rc : ℕ → ℕ, Packed n rc (rows.getD t 0) ∧
      (∀ i < n, rc i < p) ∧ f ∣ polyOf p n rc - (X ^ p) ^ t) :
    ∀ (k s cur : ℕ) (cc : ℕ → ℕ),
      Packed n cc cur → (∀ i < n, cc i < p) → f ∣ polyOf p n cc - X ^ (p ^ s) →
      ∀ t ≤ k, ∃ rc : ℕ → ℕ,
        Packed n rc ((buildFrobSeq p n rows k cur).getD t 0) ∧
        (∀ i < n, rc i < p) ∧ f ∣ polyOf p n rc - X ^ (p ^ (s + t))
  | 0, s, cur, cc, hC, hcp, hCd, t, ht => by
    have : t = 0 := by omega
    subst this; exact ⟨cc, by simpa [buildFrobSeq] using hC, hcp, by simpa using hCd⟩
  | k + 1, s, cur, cc, hC, hcp, hCd, t, ht => by
    have hpB : p < B := by have : B = 68719476736 := rfl; omega
    have hzero : Packed n (fun _ => 0) 0 := ⟨by simp, fun _ _ => hB_pos⟩
    obtain ⟨out, hO, hOd⟩ :=
      frobAccum_spec hn100 hp4 rows n cur 0 0 cc (fun _ => 0)
        hrlen (by omega) hC hcp hzero (fun _ _ => Nat.zero_le _)
        (by simpa using hrows)
    obtain ⟨hNP, hnp⟩ := reduceLanes_spec hp.pos hpB n out _ hO
    have hNd : f ∣ polyOf p n (fun i => out i % p) - X ^ (p ^ (s + 1)) := by
      rw [polyOf_mod]
      have h0p : polyOf p n (fun _ => 0) = 0 := by simp [polyOf]
      simp only [h0p, zero_add] at hOd
      rw [← polyOf_pow_prime hp cc] at hOd
      have hpowd : f ∣ (polyOf p n cc) ^ p - (X ^ (p ^ s)) ^ p :=
        dvd_trans hCd (sub_dvd_pow_sub_pow _ _ p)
      have heq : (X ^ (p ^ s) : (ZMod p)[X]) ^ p = X ^ (p ^ (s + 1)) := by
        rw [← pow_mul, pow_succ]
      rw [heq] at hpowd
      have hcomb : polyOf p n out - X ^ (p ^ (s + 1)) =
          (polyOf p n out - (polyOf p n cc) ^ p) + ((polyOf p n cc) ^ p - X ^ (p ^ (s + 1))) := by
        ring
      rw [hcomb]; exact dvd_add hOd hpowd
    cases t with
    | zero => exact ⟨cc, by simpa [buildFrobSeq] using hC, hcp, by simpa using hCd⟩
    | succ t' =>
      obtain ⟨rc, hR, hrp, hRd⟩ :=
        buildFrobSeq_spec hn100 hp hp4 hrlen hrows k (s + 1) _ (fun i => out i % p)
          hNP hnp hNd t' (by omega)
      refine ⟨rc, by simpa [buildFrobSeq, applyFrob] using hR, hrp, ?_⟩
      rwa [show s + 1 + t' = s + (t' + 1) by omega] at hRd

private def stripFactor (q : ℕ) : ℕ → ℕ → ℕ
  | 0, m => m
  | fuel + 1, m => if m % q == 0 then stripFactor q fuel (m / q) else m

private theorem stripFactor_prime_dvd {r q : ℕ} (hr : r.Prime) (hq : q.Prime) :
    ∀ fuel m : ℕ, r ∣ m → ¬ r ∣ stripFactor q fuel m → r = q
  | 0, _, hrm, hnr => absurd hrm hnr
  | fuel + 1, m, hrm, hnr => by
    unfold stripFactor at hnr
    split_ifs at hnr with hd
    · have hqm : q ∣ m := Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp hd)
      have hmul : q * (m / q) = m := Nat.mul_div_cancel' hqm
      rw [← hmul] at hrm
      rcases hr.dvd_mul.mp hrm with hrq | hrd
      · exact (Nat.prime_dvd_prime_iff_eq hr hq).mp hrq
      · exact stripFactor_prime_dvd hr hq fuel (m / q) hrd hnr
    · exact absurd hrm hnr

private def checkInvs (p n g shHi shLo x1 : ℕ) (hs : List ℕ) :
    List (ℕ × ℕ) → ℕ → Bool
  | [], rem => rem == 1
  | (q, inv12) :: rest, rem =>
    if isPrime4096 q && q ≤ n && n % q == 0 then
      let hm := hs.getD (n / q) 0
      let diff := subPoly p n hm x1
      let v := unpack12 p n inv12
      if mulMod p n g shHi shLo v diff == 1 then
        checkInvs p n g shHi shLo x1 hs rest (stripFactor q 8 rem)
      else false
    else false

private theorem rabin_irreducible {p n : ℕ} (hp : p.Prime) (hn : 1 ≤ n)
    {f : (ZMod p)[X]} (hmon : f.Monic) (hdeg : f.natDegree = n)
    (hdvd : f ∣ X ^ (p ^ n) - X)
    (hcop : ∀ q : ℕ, q.Prime → q ∣ n →
      ∃ v : (ZMod p)[X], f ∣ 1 - v * (X ^ (p ^ (n / q)) - X)) :
    Irreducible f := by
  have : Fact p.Prime := ⟨hp⟩
  have hcard : Nat.card (ZMod p) = p := by rw [Nat.card_eq_fintype_card, ZMod.card]
  have hf_nu : ¬ IsUnit f := by
    intro hu; have := natDegree_eq_zero_of_isUnit hu; omega
  obtain ⟨g, hgi, hgf⟩ := WfDvdMonoid.exists_irreducible_factor hf_nu hmon.ne_zero
  have hgd_pos : 0 < g.natDegree := hgi.natDegree_pos
  have hgd_dvd : g.natDegree ∣ n := by
    have h1 := hgi.natDegree_dvd_of_dvd_X_pow_card_pow_sub_X (n := n)
      (by rw [hcard]; exact dvd_trans hgf hdvd)
    exact h1
  have hgd_eq : g.natDegree = n := by
    by_contra hne
    have hgd_le : g.natDegree ≤ n := Nat.le_of_dvd (by omega) hgd_dvd
    have hquot_gt : 1 < n / g.natDegree := by
      have hm := Nat.mul_div_cancel' hgd_dvd
      by_contra hle
      have h1 : n / g.natDegree ≤ 1 := by omega
      have h2 := Nat.mul_le_mul_left g.natDegree h1
      omega
    obtain ⟨q, hqp, hqd⟩ := Nat.exists_prime_and_dvd (by omega : n / g.natDegree ≠ 1)
    have hqn : q ∣ n := dvd_trans hqd (Nat.div_dvd_of_dvd hgd_dvd)
    have hgd_nq : g.natDegree ∣ n / q := by
      obtain ⟨c, hc⟩ := hqd
      refine ⟨c, ?_⟩
      have h1 : g.natDegree * (q * c) = n := by rw [← hc]; exact Nat.mul_div_cancel' hgd_dvd
      have h2 : q * (g.natDegree * c) = q * (n / q) := by
        rw [Nat.mul_div_cancel' hqn]; linarith
      exact Nat.eq_of_mul_eq_mul_left hqp.pos h2.symm
    have hgx : g ∣ X ^ (p ^ (n / q)) - X := by
      have := hgi.natDegree_dvd_iff_dvd_X_pow_card_pow_sub_X (n := n / q) |>.mp hgd_nq
      rwa [hcard] at this
    obtain ⟨v, hv⟩ := hcop q hqp hqn
    have hg1 : g ∣ 1 := by
      have h1 : g ∣ 1 - v * (X ^ (p ^ (n / q)) - X) := dvd_trans hgf hv
      have h2 : g ∣ v * (X ^ (p ^ (n / q)) - X) := dvd_mul_of_dvd_right hgx v
      simpa using dvd_add h1 h2
    exact hgi.not_isUnit (isUnit_of_dvd_one hg1)
  obtain ⟨h, hfh⟩ := hgf
  have hh_ne : h ≠ 0 := by intro h0; rw [h0, mul_zero] at hfh; exact hmon.ne_zero hfh
  have hdeg_add : f.natDegree = g.natDegree + h.natDegree := by
    rw [hfh, natDegree_mul hgi.ne_zero hh_ne]
  have hh_deg : h.natDegree = 0 := by omega
  have hh_unit : IsUnit h := by
    rw [eq_C_of_natDegree_eq_zero hh_deg]
    exact isUnit_C.mpr (isUnit_iff_ne_zero.mpr (by
      intro h0; apply hh_ne; rw [eq_C_of_natDegree_eq_zero hh_deg, h0, map_zero]))
  rw [hfh]; exact (associated_mul_unit_right g h hh_unit).irreducible hgi

private theorem checkInvs_sound {p n g x1 : ℕ} {gc x1c : ℕ → ℕ} {hs : List ℕ} {f : (ZMod p)[X]}
    (hn : 1 ≤ n) (hn100 : n ≤ 100) (hp : p.Prime) (hp4 : p < 4096)
    (hg : Packed n gc g) (hgp : ∀ i < n, gc i < p)
    (hf : f = X ^ n - polyOf p n gc)
    (hx1 : Packed n x1c x1) (hx1p : ∀ i < n, x1c i < p) (hx1d : f ∣ polyOf p n x1c - X)
    (hhs : ∀ t ≤ n, ∃ rc : ℕ → ℕ, Packed n rc (hs.getD t 0) ∧
      (∀ i < n, rc i < p) ∧ f ∣ polyOf p n rc - X ^ (p ^ t)) :
    ∀ (qs : List (ℕ × ℕ)) (rem : ℕ),
      checkInvs p n g (powB (2 * n - 1)) (powB (n - 1)) x1 hs qs rem = true →
      ∀ r : ℕ, r.Prime → r ∣ rem →
        ∃ v : (ZMod p)[X], f ∣ 1 - v * (X ^ (p ^ (n / r)) - X)
  | [], rem, h, r, hr, hrr => by
    simp only [checkInvs, beq_iff_eq] at h
    subst h; exact absurd (Nat.dvd_one.mp hrr) hr.ne_one
  | (q, inv12) :: rest, rem, h, r, hr, hrr => by
    have hpB : p < B := by have : B = 68719476736 := rfl; omega
    simp only [checkInvs] at h
    split_ifs at h with hcond hmul
    · simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hcond
      obtain ⟨⟨hqpB, hqn⟩, _⟩ := hcond
      have hqp : q.Prime := isPrime4096_sound (by omega) hqpB
      by_cases hrd : r ∣ stripFactor q 8 rem
      · exact checkInvs_sound hn hn100 hp hp4 hg hgp hf hx1 hx1p hx1d hhs rest _ h r hr hrd
      · have hrq : r = q := stripFactor_prime_dvd hr hqp 8 rem hrr hrd
        subst hrq
        have hnq_le : n / r ≤ n := Nat.div_le_self n r
        obtain ⟨hmc, hHM, hmp, hHMd⟩ := hhs (n / r) hnq_le
        obtain ⟨dc, hD, hdp, hDpoly⟩ := subPoly_spec hp.pos hpB n hmc x1c _ _ hHM hx1 hx1p
        obtain ⟨vc, hV, hvp⟩ := unpack12_spec hp.pos hpB n inv12
        obtain ⟨rc, hR, hrp, hRd⟩ :=
          mulMod_spec hn hn100 hp.pos hp4 hg hgp hf hV hvp hD hdp
        have hmul1 := beq_iff_eq.mp hmul
        rw [hmul1] at hR
        have hrc_eq : ∀ i < n, rc i = if i = 0 then 1 else 0 := by
          have h1 := packed_one hn
          have huniq : ∀ (k : ℕ) (a b : ℕ → ℕ) (V : ℕ),
              Packed k a V → Packed k b V → ∀ i < k, a i = b i := by
            intro k; induction k with
            | zero => intro _ _ _ _ _ _ hi; omega
            | succ k' ih =>
              intro a b V ha hb i hi
              obtain ⟨ha0, har⟩ := packed_split_bot ha
              obtain ⟨hb0, hbr⟩ := packed_split_bot hb
              cases i with
              | zero => omega
              | succ j => exact ih _ _ _ har hbr j (by omega)
          exact huniq n rc _ 1 hR h1
        have hpoly_one : polyOf p n rc = 1 := by
          rw [← polyOf_one (p := p) hn]
          unfold polyOf
          refine sum_congr rfl fun i hi => by rw [hrc_eq i (mem_range.mp hi)]
        rw [hpoly_one] at hRd
        refine ⟨polyOf p n vc, ?_⟩
        have hdd : f ∣ polyOf p n dc - (X ^ (p ^ (n / r)) - X) := by
          rw [hDpoly]
          have : polyOf p n hmc - polyOf p n x1c - (X ^ (p ^ (n / r)) - X) =
              (polyOf p n hmc - X ^ (p ^ (n / r))) - (polyOf p n x1c - X) := by ring
          rw [this]; exact dvd_sub hHMd hx1d
        have hcomb : 1 - polyOf p n vc * (X ^ (p ^ (n / r)) - X) =
            (1 - polyOf p n vc * polyOf p n dc) +
            polyOf p n vc * (polyOf p n dc - (X ^ (p ^ (n / r)) - X)) := by ring
        rw [hcomb]; exact dvd_add hRd (dvd_mul_of_dvd_right hdd _)

private def checkIrredG (p n g : ℕ) (qs : List (ℕ × ℕ)) : Bool :=
  let shHi := powB (2 * n - 1)
  let shLo := powB (n - 1)
  let x1 := if n == 1 then g else B
  let xp := powModAux p n g shHi shLo 12 x1 p 1
  let rows := buildRows p n g shHi shLo xp n 1
  let hs := buildFrobSeq p n rows n x1
  (hs.getD n 0 == x1) && checkInvs p n g shHi shLo x1 hs qs n

private theorem checkIrredG_sound {p n g : ℕ} {gc : ℕ → ℕ} {qs : List (ℕ × ℕ)}
    {f : (ZMod p)[X]}
    (hn : 1 ≤ n) (hn100 : n ≤ 100) (hp : p.Prime) (hp4 : p < 4096)
    (hg : Packed n gc g) (hgp : ∀ i < n, gc i < p)
    (hf : f = X ^ n - polyOf p n gc)
    (hchk : checkIrredG p n g qs = true) : Irreducible f := by
  have : Fact p.Prime := ⟨hp⟩
  have hpB : p < B := by have : B = 68719476736 := rfl; omega
  simp only [checkIrredG, Bool.and_eq_true, beq_iff_eq] at hchk
  set shHi := powB (2 * n - 1)
  set shLo := powB (n - 1)
  set x1 := if n = 1 then g else B
  have hx1_ex : ∃ x1c : ℕ → ℕ, Packed n x1c x1 ∧ (∀ i < n, x1c i < p) ∧
      f ∣ polyOf p n x1c - X := by
    by_cases hn1 : n = 1
    · subst hn1
      refine ⟨gc, by simpa [x1] using hg, hgp, ?_⟩
      rw [hf]; simp only [pow_one]
      have : polyOf p 1 gc - X = -(X - polyOf p 1 gc) := by ring
      rw [this]; exact dvd_neg.mpr dvd_rfl
    · have h1lt : 1 < n := by omega
      let x1c : ℕ → ℕ := fun i => if i = 1 then 1 else 0
      refine ⟨x1c, ⟨?_, ?_⟩, ?_, ?_⟩
      · simp only [x1, if_neg hn1]
        rw [Finset.sum_eq_single 1]
        · simp [x1c]
        · intro i _ hi; simp [x1c, hi]
        · intro h1; exact absurd (mem_range.mpr h1lt) h1
      · intro i _; dsimp only [x1c]; split_ifs <;> decide
      · intro i _; dsimp only [x1c]; split_ifs; exact hp.one_lt; exact hp.pos
      · have : polyOf p n x1c = X := by
          unfold polyOf
          rw [Finset.sum_eq_single 1]
          · simp [x1c]
          · intro i _ hi; simp [x1c, hi]
          · intro h1; exact absurd (mem_range.mpr h1lt) h1
        rw [this, sub_self]; exact dvd_zero f
  obtain ⟨x1c, hX1, hx1p, hX1d⟩ := hx1_ex
  have h1c := packed_one hn
  have h1p : ∀ i < n, (if i = 0 then 1 else 0) < p := fun i _ => by
    split_ifs; exact hp.one_lt; exact hp.pos
  have h1d : f ∣ polyOf p n (fun i => if i = 0 then 1 else 0) - 1 := by
    rw [polyOf_one hn, sub_self]; exact dvd_zero f
  obtain ⟨xpc, hXP, hxpp, hXPd⟩ :=
    powModAux_spec hn hn100 hp.pos hp4 hg hgp hf 12 x1c _ x1 p 1 X 1
      (by omega) hX1 hx1p hX1d h1c h1p h1d
  rw [one_mul] at hXPd
  obtain ⟨hrlen, hrows⟩ :=
    buildRows_spec hn hn100 hp.pos hp4 hg hgp hf hXP hxpp hXPd n 0 1 _ h1c h1p (by simpa using h1d)
  have hhs := buildFrobSeq_spec hn100 hp hp4 hrlen (by simpa using hrows) n 0 x1 x1c
    hX1 hx1p (by simpa using hX1d)
  have hdvd_full : f ∣ X ^ (p ^ n) - X := by
    obtain ⟨hnc, hHN, _, hHNd⟩ := hhs n le_rfl
    rw [zero_add] at hHNd
    have hchk1 := hchk.1; dsimp only [shHi, shLo] at hchk1; rw [hchk1] at hHN
    have huniq : ∀ (k : ℕ) (a b : ℕ → ℕ) (V : ℕ),
        Packed k a V → Packed k b V → ∀ i < k, a i = b i := by
      intro k; induction k with
      | zero => intro _ _ _ _ _ _ hi; omega
      | succ k' ih =>
        intro a b V ha hb i hi
        obtain ⟨ha0, har⟩ := packed_split_bot ha
        obtain ⟨hb0, hbr⟩ := packed_split_bot hb
        cases i with
        | zero => omega
        | succ j => exact ih _ _ _ har hbr j (by omega)
    have hpeq : polyOf p n hnc = polyOf p n x1c := by
      unfold polyOf; refine sum_congr rfl fun i hi => by
        rw [huniq n hnc x1c x1 hHN hX1 i (mem_range.mp hi)]
    rw [hpeq] at hHNd
    have : X ^ (p ^ n) - X = (polyOf p n x1c - X) - (polyOf p n x1c - X ^ (p ^ n)) := by ring
    rw [this]; exact dvd_sub hX1d hHNd
  have hcop := checkInvs_sound hn hn100 hp hp4 hg hgp hf hX1 hx1p hX1d
    (by simpa using hhs) qs n (by simpa [shHi, shLo, x1] using hchk.2)
  have hdeg_g : (polyOf p n gc).natDegree < n := by
    by_cases h0 : polyOf p n gc = 0
    · rw [h0, natDegree_zero]; omega
    · refine (natDegree_sum_le (range n) _).trans_lt ?_
      rw [Finset.fold_max_lt]
      refine ⟨by omega, fun i hi => ?_⟩
      rw [mem_range] at hi
      exact (natDegree_C_mul_X_pow_le _ _).trans_lt hi
  have hmon : f.Monic := by
    rw [hf]
    refine (monic_X_pow n).sub_of_left ?_
    rw [degree_X_pow]
    by_cases h0 : polyOf p n gc = 0
    · rw [h0, degree_zero]; exact WithBot.bot_lt_coe n
    · rw [degree_eq_natDegree h0]; exact_mod_cast hdeg_g
  have hdeg : f.natDegree = n := by
    rw [hf, natDegree_sub_eq_left_of_natDegree_lt]
    · exact natDegree_X_pow n
    · rw [natDegree_X_pow]; exact hdeg_g
  exact rabin_irreducible hp hn hmon hdeg hdvd_full hcop

private def packGAux (p : ℕ) (coeff : ℕ → ℕ) : ℕ → ℕ → ℕ
  | _, 0 => 0
  | idx, k + 1 => (p - coeff idx % p) % p + B * packGAux p coeff (idx + 1) k

private theorem packGAux_spec {p : ℕ} (hp0 : 0 < p) (hpB : p < B) (coeff : ℕ → ℕ) :
    ∀ k idx : ℕ,
      Packed k (fun i => (p - coeff (idx + i) % p) % p) (packGAux p coeff idx k) ∧
      ∀ i < k, (p - coeff (idx + i) % p) % p < p
  | 0, _ => ⟨⟨by simp [packGAux], fun _ h => by omega⟩, fun _ h => by omega⟩
  | k + 1, idx => by
    obtain ⟨⟨hsum, _⟩, _⟩ := packGAux_spec hp0 hpB coeff k (idx + 1)
    refine ⟨⟨?_, fun _ _ => lt_trans (Nat.mod_lt _ hp0) hpB⟩, fun _ _ => Nat.mod_lt _ hp0⟩
    simp only [packGAux, hsum, mul_sum]
    rw [sum_range_succ', pow_zero, mul_one, add_comm, add_zero]
    congr 1
    refine sum_congr rfl fun i _ => by
      rw [show idx + 1 + i = idx + (i + 1) by omega, pow_succ]; ring


private def checkEntry (n p : ℕ) (qs : List (ℕ × ℕ)) : Bool :=
  1 ≤ n && n ≤ 100 && p < 4096 && p ≤ n * n + 22 && isPrime4096 p &&
    checkIrredG p n (packGAux p (fun j => 2 * (n - j) + 1) 0 n) qs

private theorem checkEntry_sound {n p : ℕ} {qs : List (ℕ × ℕ)}
    (h : checkEntry n p qs = true) :
    p.Prime ∧ p ≤ n ^ 2 + 22 ∧
      Irreducible ((OMA.S_oeis_a220949.P n).map (Int.castRingHom (ZMod p))) := by
  simp only [checkEntry, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨hn1, hn100⟩, hp4⟩, hpbd⟩, hppB⟩, hirr⟩ := h
  have hp : p.Prime := isPrime4096_sound hp4 hppB
  have hpB : p < B := by have : B = 68719476736 := rfl; omega
  obtain ⟨hg, hgp⟩ := packGAux_spec hp.pos hpB (fun j => 2 * (n - j) + 1) n 0
  simp only [zero_add] at hg hgp
  refine ⟨hp, by nlinarith, ?_⟩
  apply checkIrredG_sound hn1 hn100 hp hp4 hg hgp ?_ hirr
  unfold OMA.S_oeis_a220949.P polyOf
  rw [Polynomial.map_sum]
  simp only [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow, Polynomial.map_X,
    Int.coe_castRingHom]
  rw [sum_range_succ', Nat.sub_zero, Nat.cast_zero, mul_zero, zero_add, Int.cast_one,
    map_one, one_mul, add_comm]
  rw [sub_eq_add_neg, add_left_cancel_iff, ← sum_neg_distrib]
  refine sum_nbij' (fun k => n - 1 - k) (fun j => n - 1 - j) ?_ ?_ ?_ ?_ ?_
  · intro k hk; rw [mem_range] at hk; rw [mem_range]; omega
  · intro j hj; rw [mem_range] at hj; rw [mem_range]; omega
  · intro k hk; rw [mem_range] at hk; omega
  · intro j hj; rw [mem_range] at hj; omega
  · intro k hk
    rw [mem_range] at hk
    have he1 : n - (k + 1) = n - 1 - k := by omega
    have he2 : n - (n - 1 - k) = k + 1 := by omega
    rw [he1, he2, ← neg_mul, ← map_neg]
    congr 1; congr 1
    rw [ZMod.natCast_mod, Nat.cast_sub (le_of_lt (Nat.mod_lt _ hp.pos)),
      ZMod.natCast_self, zero_sub, neg_neg, ZMod.natCast_mod]
    push_cast; ring

private def checkList : ℕ → List (ℕ × ℕ × List (ℕ × ℕ)) → Bool
  | _, [] => true
  | i, (n, p, qs) :: rest => (n == i) && checkEntry n p qs && checkList (i + 1) rest

private theorem checkList_sound :
    ∀ (i : ℕ) (L : List (ℕ × ℕ × List (ℕ × ℕ))),
      checkList i L = true →
      ∀ n, i ≤ n → n < i + L.length →
        ∃ p : ℕ, p.Prime ∧ p ≤ n ^ 2 + 22 ∧
          Irreducible ((OMA.S_oeis_a220949.P n).map (Int.castRingHom (ZMod p)))
  | _, [], _, _, hi, hlt => by simp at hlt; omega
  | i, (m, p, qs) :: rest, h, n, hi, hlt => by
    simp only [checkList, Bool.and_eq_true, beq_iff_eq] at h
    rcases eq_or_lt_of_le hi with rfl | hgt
    · rw [h.1.1] at h
      exact ⟨p, checkEntry_sound h.1.2⟩
    · simp only [List.length_cons] at hlt
      exact checkList_sound (i + 1) rest h.2 n (by omega) (by omega)

private def w0 : List (ℕ × ℕ × List (ℕ × ℕ)) := [
  (1, 2, []),
  (2, 2, [(2, 1)])
]

set_option maxRecDepth 8192 in
private theorem ok0 : checkList 1 w0 = true := by decide +kernel

private def w1 : List (ℕ × ℕ × List (ℕ × ℕ)) := [
  (3, 3, [(3, 2)]),
  (4, 2, [(2, 68736253952)])
]

set_option maxRecDepth 8192 in
private theorem ok1 : checkList 3 w1 = true := by decide +kernel

private def w2 : List (ℕ × ℕ × List (ℕ × ℕ)) := [
  (5, 5, [(5, 1126037362577412)]),
  (6, 3, [(2, 2306124484223963136), (3, 2306124621662916610)])
]

set_option maxRecDepth 8192 in
private theorem ok2 : checkList 5 w2 = true := by decide +kernel

private def w3 : List (ℕ × ℕ × List (ℕ × ℕ)) := [
  (7, 71, [(7, 316466582916442961760269)]),
  (8, 23, [(2, 58127620567702896342286339)])
]

set_option maxRecDepth 8192 in
private theorem ok3 : checkList 7 w3 = true := by decide +kernel

private def w4 : List (ℕ × ℕ × List (ℕ × ℕ)) := [
  (9, 11, [(3, 158475667843950323275279663114)]),
  (10, 2, [(2, 79247505327378453204035436545), (5, 324597781820940991402293277491200)])
]

set_option maxRecDepth 8192 in
private theorem ok4 : checkList 9 w4 = true := by decide +kernel

private def w5 : List (ℕ × ℕ × List (ℕ × ℕ)) := [
  (11, 5, [(11, 2658456070875365512528132612391186435)]),
  (12, 2, [(2, 5445847098730819678822377842973748494336), (3, 324597781820942144323729148088321)])
]

set_option maxRecDepth 8192 in
private theorem ok5 : checkList 11 w5 = true := by decide +kernel

private def w6 : List (ℕ × ℕ × List (ℕ × ℕ)) := [
  (13, 13, [(13, 178465865907305530508997349052609847913107468)]),
  (14, 23, [(2, 913728449370230097312053526469640347753449062420), (7, 365687712347568188180566162729965357213633552404)])
]

set_option maxRecDepth 8192 in
private theorem ok6 : checkList 13 w6 = true := by decide +kernel

private def w7 : List (ℕ × ℕ × List (ℕ × ℕ)) := [
  (15, 47, [(3, 5614907160559085305042584834320918109747062583218176), (5, 5988777548229568996254711353913173152224920440262661)]),
  (16, 47, [(2, 30655527094859079728097628161719217413544314868401848348)])
]

set_option maxRecDepth 8192 in
private theorem ok7 : checkList 15 w7 = true := by decide +kernel

private def w8 : List (ℕ × ℕ × List (ℕ × ℕ)) := [
  (17, 269, [(17, 533611976266483345091371789471804234001827127892998273155278)]),
  (18, 2, [(2, 6278634230927568958883864171672221181745619004060050915329), (3, 25711010240639476618412586346466091534049586974501632840044544)])
]

set_option maxRecDepth 8192 in
private theorem ok8 : checkList 17 w8 = true := by decide +kernel

private def w9 : List (ℕ × ℕ × List (ℕ × ℕ)) := [
  (19, 7, [(19, 421403439003580468134826247112777452280897659536587997702692814852)]),
  (20, 19, [(2, 6040397550427319379675608820960706110006377637367048502660989571891202), (5, 7765307344211046786053260446195803671500934593701906588328724600516618)])
]

set_option maxRecDepth 8192 in
private theorem ok9 : checkList 19 w9 = true := by decide +kernel

private def w10 : List (ℕ × ℕ × List (ℕ × ℕ)) := [
  (21, 53, [(3, 3550953551750736515546226165487297570687586217220782745029383195719708680), (7, 19441360742971406324968461850278514441364980268070287478383938633493205021)]),
  (22, 101, [(2, 115905195058029037983832896656498275723652917345806499320494656885523881472080), (11, 470529064686748336960240317224546899546510629682297588652958217990521464324148)])
]

set_option maxRecDepth 8192 in
private theorem ok10 : checkList 21 w10 = true := by decide +kernel

private def w11 : List (ℕ × ℕ × List (ℕ × ℕ)) := [
  (23, 7, [(23, 29642774845184621240544917909797903274216129997327328109271784749557864990777345)]),
  (24, 53, [(2, 487060780917558227554538166552672653381414003699535569375432646109336871655276949551), (3, 972105411554037985845139646418719241777151217602169339609560487630353204670305021973)])
]

set_option maxRecDepth 8192 in
private theorem ok11 : checkList 23 w11 = true := by decide +kernel

private def w12 : List (ℕ × ℕ × List (ℕ × ℕ)) := [
  (25, 113, [(5, 24871020271778637778716724808103748033627564881124358497630653300345704498048887083405370)]),
  (26, 11, [(2, 6114589920426011461906223320157368801413658087685203379678469768777566559449695936715976710), (13, 10186672215809991637544581478315773551830726508315242632697301409844321531908751698899775491)])
]

set_option maxRecDepth 8192 in
private theorem ok12 : checkList 25 w12 = true := by decide +kernel

private def w13 : List (ℕ × ℕ × List (ℕ × ℕ)) := [
  (27, 23, [(3, 125169756105455724228292681272477861985882654002033698201917950427167191685172708495450192261135)]),
  (28, 2, [(2, 34184136274093748819778241805503901600360368131173724999370841303276548283690253773482433838055424), (7, 34184138311627048390681353488529369324200938602482349642693568278166039512928665132564544911048704)])
]

set_option maxRecDepth 8192 in
private theorem ok13 : checkList 27 w13 = true := by decide +kernel

private def w14 : List (ℕ × ℕ × List (ℕ × ℕ)) := [
  (29, 43, [(29, 5880287012270062490660156885243018241191276296533963919426065237926704837682971254963804059279418298375)]),
  (30, 347, [(2, 81464558708015655561880096099372151581413377636741500088815720060890614870153170009932266479897165303177319), (3, 142770713855680816118756384153264953325030633256917257957718120296675762669673562580911915425400652747419656), (5, 5185159693229654365559692571213989628296379138783064933900568566050934753623563203712789680611914318114909)])
]

set_option maxRecDepth 8192 in
private theorem ok14 : checkList 29 w14 = true := by decide +kernel

private def w15 : List (ℕ × ℕ × List (ℕ × ℕ)) := [
  (31, 53, [(31, 54032539635028483549052936370886331069804394248318296438767257481239960162764161706795399328561312740585705497)]),
  (32, 283, [(2, 500331279725525017637429193840995446540843360851448830194386042720784710923171795724629178311753908573070598832396)])
]

set_option maxRecDepth 8192 in
private theorem ok15 : checkList 31 w15 = true := by decide +kernel

private def w16 : List (ℕ × ℕ × List (ℕ × ℕ)) := [
  (33, 191, [(3, 4886858871861972378146831037009741757849458277301449711156996767962027639176500422971610001009065259451447096524775556), (11, 5832921052238864741125719743449036188776395515719589441266018520806204213324857203945257139803514527152361643461181602)]),
  (34, 17, [(2, 1937278554114838447269105403376578531823393730402900749019076648839639131349048555378185996249822574582646144761554055184), (17, 1452712585717619480040361594686937979710240483726641526918740323139033098820354782191884105115915077104210208211347709958)])
]

set_option maxRecDepth 8192 in
private theorem ok16 : checkList 33 w16 = true := by decide +kernel

private def w17 : List (ℕ × ℕ × List (ℕ × ℕ)) := [
  (35, 41, [(5, 6610560949141932068079767567961696332901141579545376675156939071357114180410621939954565574187450052142200486696513660071940), (7, 16530434694657781245903721909901861156247880455842573655359330995257873904029248038471288859439288138079185275622812672905232)]),
  (36, 2, [(2, 2708346304133658131884958641439181749653072780838239555386112893226111182597451676305546931025582941079067831837379454648188928), (3, 661056008192257143889117278199768842072285825755726702970757936449204856858704729003359092181359904525891428682256594501633)])
]

set_option maxRecDepth 8192 in
private theorem ok17 : checkList 35 w17 = true := by decide +kernel

private def w18 : List (ℕ × ℕ × List (ℕ × ℕ)) := [
  (37, 239, [(37, 2595822705710210325984924877923065275197272245260946836023471855714621757059478714439609996770001838744625394734662131434001313300556)]),
  (38, 677, [(2, 21174878505763377838449290823474116815378220847039832280629114270147572983693133498611110233949663303830523653337468266151519375053635892), (19, 12817133221570177778554187761690269141117455381089018352356924280162783024465700924501495577853113400806417547164315820655406266727678274)])
]

set_option maxRecDepth 8192 in
private theorem ok18 : checkList 37 w18 = true := by decide +kernel

private def w19 : List (ℕ × ℕ × List (ℕ × ℕ)) := [
  (39, 3, [(3, 90854843245297165491715994437508020512929495354454179476209925035034274859684380395249024271657239781766284297008407265321172026269697), (13, 372186876443685102824035088148304748652060558517713772660945210955871495406193209805807425329339455452051211821291772686060745403117084672)]),
  (40, 281, [(2, 39640889331692888617740546133260347031145872140804437834453042266188088693628516730939302569781305615234165647796653703941712165918667061592302), (5, 12194338544115004463034855718430498293507478934970074065536728085648221206390195981010107302683527282625036753975193572994563413476684069892138)])
]

set_option maxRecDepth 8192 in
private theorem ok19 : checkList 39 w19 = true := by decide +kernel

private def w20 : List (ℕ × ℕ × List (ℕ × ℕ)) := [
  (41, 37, [(41, 12506815757243039673906356480753807226019130847766112849683050280637621698854177229341340040700348529361248503620092025083790408476297422287548416)]),
  (42, 641, [(2, 2391896711809589075983730937728492439560962823364320082045233284647573373544092606996785138282629193091759093206518534074936462093786286805596617179529), (3, 1612036616048815639635768366064641277078916044976557483871740017833205631641470927926701489693835708880090978039240491301784191618038855922857106100355), (7, 4961579543754223590168389715746959543528889031567426656374633448804169944571127655470755877455590138257309396546382193053132127654567972279671697568037)])
]

set_option maxRecDepth 8192 in
private theorem ok20 : checkList 41 w20 = true := by decide +kernel

private def w21 : List (ℕ × ℕ × List (ℕ × ℕ)) := [
  (43, 613, [(43, 21266017237621757445426619655189528042512050913956698337724344189368930636095071635946750549022439238333519246527279431336696470986592433571105523355914499)]),
  (44, 41, [(2, 8583092492789207080975815729836715764579671762043448221975245756112513458331048154839520937043731999394757835260406424522420954485635160358401372787746951189), (11, 8367834364758414049805171072088520972745032898896310866182333916079316581651405912049799226641101427859893821265905235001574229030579959326300120418948796451)])
]

set_option maxRecDepth 8192 in
private theorem ok21 : checkList 43 w21 = true := by decide +kernel

private def w22 : List (ℕ × ℕ × List (ℕ × ℕ)) := [
  (45, 17, [(3, 2638442704253543969257534079564852651869912135253939853917233094123326031811770393153504131138426335877247644460300217144467852347267345420156117258671986106372), (5, 9666922936056668137846311447666232689357852913976950164940241442769811597525186868597413168550693355455938314463470763482735897462406180219293808275003671638026)]),
  (46, 269, [(2, 853147840007851266898673682055033181766564089292983749147265027595163973710690291406416667810151991464052969751267453949950753767267983236761843179981762087077654756), (23, 349116602026548251356093555761607696798682670988289081310971857378559521520221108620265183535478356896249142780919150391863638693322113105272294202030770658516447354)])
]

set_option maxRecDepth 8192 in
private theorem ok22 : checkList 45 w22 = true := by decide +kernel

private def w23 : List (ℕ × ℕ × List (ℕ × ℕ)) := [
  (47, 181, [(47, 1032155234446040687153937669835482969608771663786798975655407591220505697736516330752075979161206445992200532948491049109427894028816816556338507001473392410540869095440)]),
  (48, 137, [(2, 4107118224231467881427113143974916057596983575837632101904032724268630023526246117147378236561227941077870519327181215650435268132780878892409719263340527380255955656781938), (3, 1028154257692108734281941084512384533508842707005825819497785336421837362380399824923014876336039147595540112467975369179217501850694089991975819700897299860652331255652456)])
]

set_option maxRecDepth 8192 in
private theorem ok23 : checkList 47 w23 = true := by decide +kernel

private def w24 : List (ℕ × ℕ × List (ℕ × ℕ)) := [
  (49, 383, [(7, 20052725207410885940676213820735174077285447469625192778587128658963884348037552386491234530463655375580758721222162067174252316587634242587424371741064667746983158906064351316)]),
  (50, 41, [(2, 9126244906861121570606665114311888401923812748226003047033961932260630600006432094344395025229108281041937750710286892409056400606193793732167771991448271444900365576940086734885), (5, 10136838074343658839565531805899563131497225700151045468215677742798324740202286178716663194686843483894322556547731709154997254361551112645015534335311680115407261977159548391429)])
]

set_option maxRecDepth 8192 in
private theorem ok24 : checkList 49 w24 = true := by decide +kernel

private def w25 : List (ℕ × ℕ × List (ℕ × ℕ)) := [
  (51, 127, [(3, 298883654061162365394463822891685921875503909577704923630458080645852558869977906098592791617697737310961281045111766574424062444353412641346398104306785491808584563613833203150102577), (17, 415002219308022711840905932067329851642524569477867262152992190362799619667469047164623935821586454413836692948059807154970993361147070773773345857914822705516596276750032908025196617)]),
  (52, 2, [(2, 17000565285705488549166172884378046308893669261979761496585075614599806063329716183040690948174515713246468157217369622019878764689166186717798810134189605315323668818564118267723513856), (13, 16996416783201931975305391275888745463972305998961040116279776829850816655663866440054369549042166581737546888997075865470693465725518677714307213456939240610031747583834723234118373376)])
]

set_option maxRecDepth 8192 in
private theorem ok25 : checkList 51 w25 = true := by decide +kernel

private def w26 : List (ℕ × ℕ × List (ℕ × ℕ)) := [
  (53, 71, [(53, 4456137353597275720485216747924132285621393204814016551988386551531608691082733234843448321798121665056112537188656661914402628741308712312324805031146182590997001321814211113120334166040640)]),
  (54, 739, [(2, 104101080856570404439470394594960657142281614514638042905569500602842195116914726075815979321140043450200192518872902519788942193570261444714397952092197853345757486026938274673614312567149900479), (3, 80420545741112174062374576248452814199314140105055012067439602096179822278790264227396321916804088026173486080283705448865397016319452747122548250986746419427247484687214245690043834968689848584)])
]

set_option maxRecDepth 8192 in
private theorem ok26 : checkList 53 w26 = true := by decide +kernel

private def w27 : List (ℕ × ℕ × List (ℕ × ℕ)) := [
  (55, 71, [(5, 24534812150118832920766060293391685086015626685267221476970176730146941091284704577711436580896570914843765999621282992361722543597239393724246859106903694428200609042078561575855394736528609787929), (11, 15192646351683701367865021069304819345442473003148250246837359549038661709922716819705181512077566743022425127491952236402688092593202609723644033486307499845486542916519829847005407878392284733460)]),
  (56, 353, [(2, 1593182697610292394978595119488579456412601477710482473335079538435059117706062160957627945838620889418303569915925604314518786150769863765655407999904605955070620520682130362623486837554102141415702829), (7, 851707423081581845367099481392003247725997845901142512899679909279860542471754049132799269766305644383804391796506410455617731143508723113319820153540191040375249987964020563785519741897552118224875647)])
]

set_option maxRecDepth 8192 in
private theorem ok27 : checkList 55 w27 = true := by decide +kernel

private def w28 : List (ℕ × ℕ × List (ℕ × ℕ)) := [
  (57, 59, [(3, 823146389752994071148834502893431953469365749297602678101434193193399498320694783328316447778413685626313067483919633862463106833898319767442248232521544325175185224411745264099396792375592982831819878457), (19, 999448766122921610757746913063492601989359321592174231906745845552195643400002667743805971404862566537191222576909441720336498776313157521558919173492575384243424022196475341261636914560473584617731928098)]),
  (58, 2, [(2, 19600317308362503193080393740445274591409352784940361739380726278942020228093649389362515457785054497438028371355260583430723473080122012734865508120467894887640474697334541237428796083899013755303886849), (29, 80282899695052527926335691937935072426517810838601538862234362149472640570068140714984528385835672173654657492807294181260318083291380324407631190569931563974529366975124022756042069647311829250357743058944)])
]

set_option maxRecDepth 8192 in
private theorem ok28 : checkList 57 w28 = true := by decide +kernel

private def w29 : List (ℕ × ℕ × List (ℕ × ℕ)) := [
  (59, 83, [(59, 19726473496115647029313345333021042549099233976307330331661723089092356168944004598227017676146464380322469662900231278891648147366566592832675811676215471063826492958855832193641375439355963301622812288026243096)]),
  (60, 2, [(2, 1346923549290235176431613833824249069565486924157525999696798314572540005757322952841637986871700442625184762267055798454285388775978566918175086021373312588166102934895477647774720804943986179930949448930248622080), (3, 1346923629573134871484426912681541830429331650570235005933611321265358188321315021728907085432979461097008935145121869475216172782285478108348617825035636093408007151198020632661044182772475736207195656671440404480), (5, 328838757155720387818910760512958233741604137416372410981551962758614361568923844889199355766242485441341984831339753931077200657973525525791173647956630399718620607413149614543446292148001905055183544457887745)])
]

set_option maxRecDepth 8192 in
private theorem ok29 : checkList 59 w29 = true := by decide +kernel

private def w30 : List (ℕ × ℕ × List (ℕ × ℕ)) := [
  (61, 53, [(61, 275831099774892865372831685838285741176092401740543079174072272086311286202237523857222729430379416495019311768967769207354001199257219024906643764491017555861698287485601264134357443072952354966712214124069556479668260)]),
  (62, 89, [(2, 1400970229221586616882435735949226704627593735689853305676004281749495926710650225027100638286086478559717184398078177027369411959027859684603590316972612776355828136959424014208976623324068299986754752962106222430031806489), (31, 1626869326405486173917800833937865870224481469145008290599531146036004035914837819440049219947923373756153688668583418893764842658731197024168634021824634273078245796005926684109285592158152943525313360063865407758753964074)])
]

set_option maxRecDepth 8192 in
private theorem ok30 : checkList 61 w30 = true := by decide +kernel

private def w31 : List (ℕ × ℕ × List (ℕ × ℕ)) := [
  (63, 719, [(3, 63392362242971290355075067683380183720861860998127887837094709760164187817312438876878638937779364701206219544466124612838328935101995660612365333257093062052477291426442554335425552634985900780941532205749438651012666112545385), (7, 19251870684050185713057728640874709709778878273559691235572002423248551076735375117400284046974634575325567974047990360619440552008433256441849218910870178373074549663353953427829972008553529457063522803319343020027514150031762)]),
  (64, 113, [(2, 14782369905276216045174797025426973325626775661283889930159959599532158276254575982310930506502370396662838953020625758921065157155473396364773941340664237870433036198369736311893363083461776521121660514318895181931822389853020177)])
]

set_option maxRecDepth 8192 in
private theorem ok31 : checkList 63 w31 = true := by decide +kernel

private def w32 : List (ℕ × ℕ × List (ℕ × ℕ)) := [
  (65, 97, [(5, 102500307779300387601193786486209007453345562963147929580365527443017324130841541144551031185434649199684638163370669555992430838172364510490163597201656447572060871914359429555842332208428517580550160786356303524335980183382114033724), (13, 66785953098081809203934551836204227170596723645320227203057478990215676708719351105775341667233622917612789039506056367886018857458638049684681239907516533100499325147531717819855592233477667147133281446541834587688968282401209950299)]),
  (66, 2, [(2, 1552897125038092554915207737586210634810053874428658182382072257379016914618144072936756365434991748568712837975771295228877301388074490862753999886199286085220862108749841124216858850243793632045748717485521994354589301101111017473), (3, 6359114485096463774100309612699207230437986725224979745239993127235378035534313194520611496554708462778559583839280861613734995492634017833021742446390243218772468344096282845311636809968860581024044042850861899362296020768711562498048), (11, 6359114485188978471387590489221009897965001100298881207978145451413383119591417339511326981908250263946257053226492105707499221274254865087373318402496155826375718382025420358953836597805206985813172407656382045820997219404755775787008)])
]

set_option maxRecDepth 8192 in
private theorem ok32 : checkList 65 w32 = true := by decide +kernel

private def w33 : List (ℕ × ℕ × List (ℕ × ℕ)) := [
  (67, 311, [(67, 105529507926481822066190173468912099142912399417627837415235345298423648167967503427903543884030282286366642297510059456544764122204921815231632470770571548884909390740528979720984290461295976246329872753600508599967261051395624302213976339)]),
  (68, 191, [(2, 2243266598755181851090071949705061759305667239272712283354706748789562574612615904004679453847558183255941147529641019200192295811948507969003771104835143845439524958510288506271448077838550074600116686358479834253968478718801148814596359123081), (17, 18457924478382506541652074873271306080759583071643771104835856347209496875568360792019422656211982098923321579369002716530646411626027117703329946305243668829248968295368151227882859271842337801980330911745483212231889973439960744555005903990899)])
]

set_option maxRecDepth 8192 in
private theorem ok33 : checkList 67 w33 = true := by decide +kernel

private def w34 : List (ℕ × ℕ × List (ℕ × ℕ)) := [
  (69, 293, [(3, 17932910480620768599320819036308918957275598102811558660823431093875860605210686038865688602739252191665406912996349091404134588796277059892220763341667796133369316113325808613647932417635208582849108503145456951529188441723164682663711087503470682), (23, 10930105253972113411265384572171684864910223602023130588042825651445142797373197712504768965165722123813146890502394691366066891620450407461691436073627687121849236264071322321529565538160492473307569117057350551331959663085387853875370536802926803)]),
  (70, 83, [(2, 23296209846667549903824371666061664767001531159484638728975127771841183484488831854975988957949181836169325893342429446038027325258974063610974867927347006686048081139360780535479251857798629619892372973601203355264395751364787106958669965308106686518), (5, 32234065360730259180817314266311987518802150697788965839736789142683538652873103257149574206241409270168880073313077413669523072817522593978074923045439339494932887930506258552278124161573691604244241456183614260966004950280996616292876039187410919459), (7, 112790156965899452178247199172423367234221701803354761177991511256312441899279838201136698644815434831447626559780304604174877446322742733412126858055265803597037349751150838732262423830861493146957421724714748559531514271175608758089746668154859380751)])
]

set_option maxRecDepth 8192 in
private theorem ok34 : checkList 69 w34 = true := by decide +kernel

private def w35 : List (ℕ × ℕ × List (ℕ × ℕ)) := [
  (71, 521, [(71, 1730983747865640933735305781217205098815522887370899231018446709473081761821392304591791457189056796069636587544858674682493718252965370440194504321712857226576932130672462684244791967276782101335246759042915112795280833541203253514946885323382371151827206)]),
  (72, 647, [(2, 5528033527332772846623557925953266256326258466154878325799620646098811940822281143897727084123495705727300812016273549360782933523101780490138456078562737408927174347198957471699398542474296498044246750884316625474938554154969019154922169946980174943901418055), (3, 7689977700432863811067248208437528560459547959065764073197842673533435010144734349408852858403727849757029104089995389206901866526232606410469584045260815817604022666093253926041937723593422157037654856454631893120184175801546993376820503331420524219142111598)])
]

set_option maxRecDepth 8192 in
private theorem ok35 : checkList 71 w35 = true := by decide +kernel

private def w36 : List (ℕ × ℕ × List (ℕ × ℕ)) := [
  (73, 353, [(73, 871113542284698095049484000926758336232146165874795349851361420834209557936409408659820837161611323112300830008751960654176687219719507063195957335852724492723821925428936222369669249084043491717210601578463393205944354354802987663744229345704834868998211866649)]),
  (74, 151, [(2, 21680785777861351316684058410703883351274927979997737565651107768256684658191819622086745648174138067140815184779400547313466897538313416085733903389132733253774236224209603204019359322837718327374468783958774690030681413761372716389764084493964053226666797340069894), (37, 4035981918175619833940944809157848572335685448457398656293992994260094354642123881557308604004423372387275442019386167047030015595970756453691356424201524221149230851938130608938106789255634212707422944647460469350843956359269240779891120162087121288087782572482576)])
]

set_option maxRecDepth 8192 in
private theorem ok36 : checkList 73 w36 = true := by decide +kernel

private def w37 : List (ℕ × ℕ × List (ℕ × ℕ)) := [
  (75, 3, [(3, 4127804968456412495279307443192291719295922420043394954180052764437217489311208709502144721900231247708497556437944425573346597213952783994337912333571058389805858838147803310612788078361469983574530291701973109113480278810936667056693034606960063487954353223674892289), (5, 246036356180286742287338484813164094301616422092902456372563605730520109880419858356089871317956766332909608805249298297151261352879741744136672434230921300055759952766137188125416464338158759823135180645094107306456507060655094935367115086398822894281873690626)]),
  (76, 673, [(2, 440102365408469817371007982265260606216463739367235779258591175778959022983540898483000389604595962290790484570897554465388972979240292356857854782222306834695321807534972984317337090368982910947306964295771054747863648560886236930375007644872432133009274530667760685470318), (19, 4801904323268462096483690820415433664171049859615601835812969897855385015865887610201290949065693616875517513257597213523848559935144488252384258302114554738530766147039528543142673938590340053346540239134940155659071842408240617339824263455307393911752917864278791225696542)])
]

set_option maxRecDepth 8192 in
private theorem ok37 : checkList 75 w37 = true := by decide +kernel

private def w38 : List (ℕ × ℕ × List (ℕ × ℕ)) := [
  (77, 401, [(7, 1041307100997629245490702450601023580442921679885620959572986264587160398642706891488466988492064799848091411672158551449407640570605838445623433991552552681141109660015215773532183922921152319356345586513268773675550750597177332744136313067198589297474277718674989094642434148), (11, 1178384485736859804639365191954494393472685980279166197177869694482865976926448091899563085271045731038905963408654286922242234430552358289456180464438033912567873412717105601892772421650895721548883061521945207525115036406548693177213314575054193871836204923952536976269705286)]),
  (78, 3, [(2, 283660589049937308338953574771387066538155352435581523420200154546488237118039936308151552473651331399526750346127786840514845300746876531673992815969236304029371887114932671577186851657650972261650059109282135310876518481521594701642685297569335298265761698372706355043874377728), (3, 141882227990557666762353473960021945417166364650316098002308532728631722285612963926291334114624529874879703522757148699345157241448162845008931506154640822963740378948026239785157308384491791715293749141748159381305455404369124332531896909316836660046764551087540778425055711232), (13, 283660605955361800982288749069519340258287389660708814596164504800448797695252957904767705212023409637835594984678977473662785464666016286896730233819979563783353821254238673915556008511409101124777211444589806887788774150255183811982902529287758569045712115433566578333437661185)])
]

set_option maxRecDepth 8192 in
private theorem ok38 : checkList 77 w38 = true := by decide +kernel

private def w39 : List (ℕ × ℕ × List (ℕ × ℕ)) := [
  (79, 1049, [(79, 29096790117209088775631380488423719760520254328962736914301852388240123408303778184951729592494239242912912465464877907186417908791072951855433195222665857638496290479322857179148186817618521229444873707871883368433861530356935026654410485857378246843781827573816849387542911724823082)]),
  (80, 431, [(2, 618668765087082292037403903437598860622200421553629027219103320635301256271601177185940352608808327619372835873997727065716590816265438285268711144726230014999442375834987125702961276998623103401999524470022689409300139139491343961559601582809540681887802167534336801092683703821440069758), (5, 209433588393392017586052877599598275216464870038645991535447534349854828161856009205507110236848818625993142041171996205728161214101452701218425728959753063402753214527576856218205149402667692889472590119625029658573315314517612832161982023224002505847490673654594658587666795233714962748)])
]

set_option maxRecDepth 8192 in
private theorem ok39 : checkList 79 w39 = true := by decide +kernel

private def w40 : List (ℕ × ℕ × List (ℕ × ℕ)) := [
  (81, 127, [(3, 370419517927320705157112441095111523084304262054256751552847494400882815767142930168659440442191549734962703248257791112254762751269231266607751943924192029605632229568970609107359668261515784724498516693637716511793746214586285132219463607175397782961910975787475810561078570081710543798390)]),
  (82, 2, [(2, 9747693238453598164016964293123490226140469585884702517938077985076532522032176456120808903916232166604331246061847092649411535149783002862820249412664412002207498365368578611632519271656587431480983594251895652803617418880705615917526457544924324768302639378676056858971064009098516234241), (41, 39926551504705796266838572811780286987248180930013146746870909053232987488865999606144748637959552018700528505475001404811696794123044126253808004874314770579195157567832922561756869575733966157476106077028358509624709655115241422332432045129540838514392293187236293279431356007146655586451456)])
]

set_option maxRecDepth 8192 in
private theorem ok40 : checkList 81 w40 = true := by decide +kernel

private def w41 : List (ℕ × ℕ × List (ℕ × ℕ)) := [
  (83, 13, [(83, 1798930763089325532982323365170853978853403746664390544342946083305990048275614472575033365092888649952277104541940659848067424856097803329879235035104793496398154110456787608573570656180450212259098991284315315463474850146844875681498355195707631126884640928074992262769765872741960771478201868296)]),
  (84, 1051, [(2, 341045356408186619146272474890422101627771067834290972092935762762982657849179981237534282100221260054994826233022694846456059696571534254233532307115736341702915129904462496012709936149105395596091984371387756344735477602021488455804824630133227252264624982331288634824570965709554127108641607793369302), (3, 674489468257762894723507657071159568127379613073310714762359903203606712787298312534259289113347604883758559008971455215341907090859157291925792534259145325050026033966903873223937047558243098093902034678522446271640421033493180964899508043131284794961274153219343167194518482248126054507874481331467116), (7, 551306060134667905766745421883348217416885193873097531345873634806560957765740346609310289604606172052074312622565937573581470265610537080692471386963562601256744879728278153050769470822535761575379988579218477428191458764526427134359312800665295114470501202861239217971942629586466775738883379780690012)])
]

set_option maxRecDepth 8192 in
private theorem ok41 : checkList 83 w41 = true := by decide +kernel

private def w42 : List (ℕ × ℕ × List (ℕ × ℕ)) := [
  (85, 1063, [(5, 16674780456717060854697291148543947890022716433281668418529305891169992175933062390187959878689695056737257412371358093746934903148076279045594168106004758586678554691123127176244272716587237296451558397990664901094453899517235256719243997702316056701770308808196331588105286204771760970995803873857441897), (17, 2126374034603826152121483772511705745983096343124687627417724238667919092642266182191424971862128581555551283412909479661915818446776143961807668520690067907940914479091094986191270926503676977868747460643022817973470734013742102122681458222621052687880524296632569976507220782756059648938336179224324551200)]),
  (86, 11, [(2, 56197117257539379486561466400510065205332957078666669039237424239518797319699181905104769307761042181817304687871854341836848411300858131001213101056880282241444948582882632410586676896899247425454986351905837405211253564215817739112757016987022229841158140499253812012552953032715985106301621941464945676297), (43, 16458372533619140666120203678592034059127255593637450218949357791266271722408279773985235653294868428469549762346913956041769495696935195949040862940620390141975690878674114756115154652195992891515164922118406713819655272800774133848282887931552532751466435083749605781531986671582289184886836352446918658)])
]

set_option maxRecDepth 8192 in
private theorem ok42 : checkList 85 w42 = true := by decide +kernel

private def w43 : List (ℕ × ℕ × List (ℕ × ℕ)) := [
  (87, 449, [(3, 6953510766324739662053167454860768701766767160813335187285617886912376572436610736935668225899784080288798648409433414473388677892198368332739199807050722785000966539699628780976335575402139084624709322678673722795970644950147877481146345407208538859954312863999823683519945115927654156346301801774513085264646147), (29, 10313040420908343878455976543497758651224007481753391573750572098400347847866599577658536863610449422000987197370512260252119518088602885155290200741087837414770792441247158567937111388293654769454726609709983518107786915177423890275798659113291391418810121359653352184997376284870995749574970107916481870395310335)]),
  (88, 691, [(2, 12660731607100355994669823786175343309379042752534339169419837114365079545538419721629512211233986663592528900098696118321943696002808100676752837209235008208772175724719904237705241682645919892575664585566261550472987654961254142701733447812017054444376230054157042489197400803086563110470166930938337597748167766557), (11, 94470279221936513110537895896105052836663369722920363997678556647722843494327025926305980731547136714362614034919415217579372440062480888865971981275002088088245923593498077266613391596206954403539070817427300702361151406069756259979680233850289352845642117236839377265045338871004112647156542983787508635576716341356)])
]

set_option maxRecDepth 8192 in
private theorem ok43 : checkList 87 w43 = true := by decide +kernel

private def w44 : List (ℕ × ℕ × List (ℕ × ℕ)) := [
  (89, 181, [(89, 25499579326646100704455401435857864905917733939928587503786749409255728864688072655545944881819078416559953042491127673844202352302208146525379126138667942687166073653893184361865220436622092151766772020210179379616385182775917667333481310204000098538587748400774330519050963894318077504276068278831569796054441783906474)]),
  (90, 3, [(2, 6326614622589994190363857975657808045625065457546892739117946263244351778972455166434042422836241065067452780770795444515435944798189354416617150417643697667163995674776183626109006277279612345018761184017760639258968260163033493967239388325938978695261036853714026575977278084644067794841997204787685953434882674819866624), (3, 6325842519221736745265493642291639973386780080170191349611013765070927589784470073460866593900034909692427253998346024726973143051568508309842382252139511522449747844243960562066373144282283346344735214729337140417266731324736578020547745617107416254219029029883808242948270385320946557393239154986321008255221496102785024), (5, 377095628443108997936818627960072885704658181416528382251907801528018465474467816224252078416326891554421698603896480976704377370013399607113031622634960838634595398680148968147929694522498968944959281264719846488611798086412977103806586078187482602705149701121911990611904541525700234602290874633587117341867511809)])
]

set_option maxRecDepth 8192 in
private theorem ok44 : checkList 89 w44 = true := by decide +kernel

private def w45 : List (ℕ × ℕ × List (ℕ × ℕ)) := [
  (91, 5, [(7, 3164079603119043733562645786118412125017343870705754730701621089174667207443905249136616807598380215672148499056001964029421235255142158660520182317050530794079963318692986118218846771471350281189650090236683441843225366722564318352334359790030662067527573400155604033212658042827675603119148896946511409118987663337066496), (13, 6326614999639635387737473190391469087157886123265691836078343661824623917062742969512823881529876781918023831583674643430171754807805229342606421895230817005281824234472864973243379961406513497468194888129982938436434988059772543906031435137225332052973175004455267624873684854510494193392151795144226599023938129186787332)]),
  (92, 199, [(2, 6475227255540701145766892588771440605317624228849401584110782467461361051621262377310502820333477421331323729403397950291402013255978307610714905353146720645851892200309770256424840069471336394313869172133204495205615189116421142221530842021208389263346680426833513475573316667259983170200418197184619950915620873588013042567401478), (23, 6156331882559518598050517845587785048139159835872482009207303237493883791755147210962980772103490019776943135825283765994658737237933796617254527019468157256084949575845206426653749695472598300996112241064205088162112207352601210668957691676271472039693047675730938299922013645001144713299537027200016487134967807203878302692827249)])
]

set_option maxRecDepth 8192 in
private theorem ok45 : checkList 91 w45 = true := by decide +kernel

private def w46 : List (ℕ × ℕ × List (ℕ × ℕ)) := [
  (93, 911, [(3, 177140010314590538923370052522251286066218873395134041781552454306452429470037038726032614381802372917759062311747372753788192649418586045326311042873312453807046828777960901461109491076383842341310098168290663816539274344032648513452094623308908532160114776364572026590148864983003283864625845749905285020567492617506120379536105759330), (31, 7186683751292990633431292851810393069911362320844996644375065346984544570759902066654413031076198580582634707987599795575019477822485577043222776350800341566221998883000554753107310287757044147937501110802319949903737842781205634816350456022813700606301575894893302099365426501492750298936410042278716390222941783841329292526534714032)]),
  (94, 277, [(2, 218138404164022992830602348937599558139568897254324397924053160281900547356499563101314788254088170741088214196478074621121990860567538470399038022405568766624514505276720397866495967420452883989208171566088710533551399705241616262307159735682998719253764705837825160808350867345180611255753610427103046195693695039473182722381771883438234), (47, 172727553066045639414902522242383553047921585264354317467673234914218138935976590945322263700291800818926103784708577613517189059870076446066722484859493306059610590384964355691698391385452005785684696435454518450646061034849643012507264198631685245307411962419633041689151406031418095278327397431748639179019368010127044939848792414912523)])
]

set_option maxRecDepth 8192 in
private theorem ok46 : checkList 93 w46 = true := by decide +kernel

private def w47 : List (ℕ × ℕ × List (ℕ × ℕ)) := [
  (95, 37, [(5, 3652386073608056808207674603268053296302327238450224705167313929719198606376372861956866021815751858786625796618803930257493125463535489604589421813972384841005650539358672565596585393488125424640869651345585114607470883921736676730151063508439566630694168287647196995570754445976034018797812831799608799729837927543706487199054463712133145), (19, 131279378537029338454016151889317895947716068570913041515481045815358950637815770659891030051942078165191944567958655453533930100175073188894351688927992408744165186409925305873666667708772028054458492217370886064750847873364513835226093420233522979515895757406209671716085527944894037170828173060356575604998154392309956532281899043572957205)]),
  (96, 3571, [(2, 4154427878267452990662116600242869302960374344951132940277754973353455082647876800274242334751364026736420876399171690167449808120806605341169530793789277788267933219831057950799414897865751708973717754526857810468368485434339537507152421616612795243875658754215974204354137896932767950250934892727994890992464482550206802915635088695935716111570), (3, 9321028916114109844759371410098854597231172611404877466792650679804271295315800461299878822095242296901029045644311226026573324485989868694530041193706319434614930597001812851273021928791653607397032128840875670464937394437443611548043506076288168619207043811973033290580504968765781883498830770900360567179502835743911435982349203051323598636203)])
]

set_option maxRecDepth 8192 in
private theorem ok47 : checkList 95 w47 = true := by decide +kernel

private def w48 : List (ℕ × ℕ × List (ℕ × ℕ)) := [
  (97, 1399, [(97, 26933016126470009362987957438651145148253464303476961988414198383209054754035952052064387451135857712916329670798845865180670337158622217998010541345808384090365511719362607739497521943431347016819480359901814261111870869597152190425118631455435348272616228292703800809638049870890043180884081863578541910227030605470496925699401477308951164167349000)]),
  (98, 199, [(2, 37085175470914482395595018410195449877785345140899146068937212577018995939516661493164772955968099344333050504704137325753047323678813294685126090968430052472883093006676377423144185234964019633354458877367089291929827132234458650925440021146270743011889884093372826320842618287341416203486435945995428115449037073779540211576919024604040549865135591430), (7, 29568869269598295921324479381880200408547115627822081910655120264410707309111333014091190162822044560225579840276778196065523288294464855191862349386173586592671174960120940054781385009273279287479438198695408601612973743846908600426335362383884037940972887224030404717348211863286333724552573156311447201775192231900216793299006917532727019342324588677)])
]

set_option maxRecDepth 8192 in
private theorem ok48 : checkList 97 w48 = true := by decide +kernel

private def w49 : List (ℕ × ℕ × List (ℕ × ℕ)) := [
  (99, 1277, [(3, 726710861640644091170400810191100002720423500403262778797742338433155709302991728473438430403848421305330422575306686513790775513340393468704475132236912987251406569619575504869146538076151035778332123404289740378434386328160778947946309353425727755145136714675596060556918224896660274425971855463029175822202380322897763511972775407832674578962555096735825), (11, 348118131596737606387706077321352090921334280305481059602283560509722367418832035935468721371658265659445913985958259827894669300377521838910968127463862117703356147446320560643109911899031857803887440837690011077768923550124635975183648135463427506940944254638437798057723859472614108348709496072666185507265869639772600456525574175015217665312257599169408)]),
  (100, 2, [(2, 4204756637383262569025026834968427797836451282691456097130503129005683296019035050512915508905466960424201855694580011063980188016103388370490776605084180576818467847667721463404195985144777815825488045266126982196389834642074296039293024361844139481073091114702212051784534233954620217010124436918265426305475288141237261698369710665135893085869778455756800), (5, 4203730586654703138830594534614135238953319956366694106458630350284212408434356957823361344096229043584561919108972460500512077532700013592281647721380352724614919056061365272972195251239725471929914987331980338532334318688531807599509037794092410608292533562424989045140140699192343495813296568785659176962797063541287593694116632162341010279754087618580480)])
]

set_option maxRecDepth 8192 in
private theorem ok49 : checkList 99 w49 = true := by decide +kernel

end OMAProofA220949

theorem OMA.solution : OMA.R_oeis_a220949_R1.H1 := by
  intro n hn0 hn100
  if h_0_24 : n ≤ 50 then
    if h_0_12 : n ≤ 26 then
      if h_0_6 : n ≤ 14 then
        if h_0_3 : n ≤ 8 then
          if h_0_1 : n ≤ 4 then
            if h_0_0 : n ≤ 2 then
              exact OMAProofA220949.checkList_sound 1 OMAProofA220949.w0 OMAProofA220949.ok0 n (by omega) (by rw [show OMAProofA220949.w0.length = 2 by decide]; omega)
            else
              exact OMAProofA220949.checkList_sound 3 OMAProofA220949.w1 OMAProofA220949.ok1 n (by omega) (by rw [show OMAProofA220949.w1.length = 2 by decide]; omega)
          else
            if h_2_2 : n ≤ 6 then
              exact OMAProofA220949.checkList_sound 5 OMAProofA220949.w2 OMAProofA220949.ok2 n (by omega) (by rw [show OMAProofA220949.w2.length = 2 by decide]; omega)
            else
              exact OMAProofA220949.checkList_sound 7 OMAProofA220949.w3 OMAProofA220949.ok3 n (by omega) (by rw [show OMAProofA220949.w3.length = 2 by decide]; omega)
        else
          if h_4_5 : n ≤ 12 then
            if h_4_4 : n ≤ 10 then
              exact OMAProofA220949.checkList_sound 9 OMAProofA220949.w4 OMAProofA220949.ok4 n (by omega) (by rw [show OMAProofA220949.w4.length = 2 by decide]; omega)
            else
              exact OMAProofA220949.checkList_sound 11 OMAProofA220949.w5 OMAProofA220949.ok5 n (by omega) (by rw [show OMAProofA220949.w5.length = 2 by decide]; omega)
          else
            exact OMAProofA220949.checkList_sound 13 OMAProofA220949.w6 OMAProofA220949.ok6 n (by omega) (by rw [show OMAProofA220949.w6.length = 2 by decide]; omega)
      else
        if h_7_9 : n ≤ 20 then
          if h_7_8 : n ≤ 18 then
            if h_7_7 : n ≤ 16 then
              exact OMAProofA220949.checkList_sound 15 OMAProofA220949.w7 OMAProofA220949.ok7 n (by omega) (by rw [show OMAProofA220949.w7.length = 2 by decide]; omega)
            else
              exact OMAProofA220949.checkList_sound 17 OMAProofA220949.w8 OMAProofA220949.ok8 n (by omega) (by rw [show OMAProofA220949.w8.length = 2 by decide]; omega)
          else
            exact OMAProofA220949.checkList_sound 19 OMAProofA220949.w9 OMAProofA220949.ok9 n (by omega) (by rw [show OMAProofA220949.w9.length = 2 by decide]; omega)
        else
          if h_10_11 : n ≤ 24 then
            if h_10_10 : n ≤ 22 then
              exact OMAProofA220949.checkList_sound 21 OMAProofA220949.w10 OMAProofA220949.ok10 n (by omega) (by rw [show OMAProofA220949.w10.length = 2 by decide]; omega)
            else
              exact OMAProofA220949.checkList_sound 23 OMAProofA220949.w11 OMAProofA220949.ok11 n (by omega) (by rw [show OMAProofA220949.w11.length = 2 by decide]; omega)
          else
            exact OMAProofA220949.checkList_sound 25 OMAProofA220949.w12 OMAProofA220949.ok12 n (by omega) (by rw [show OMAProofA220949.w12.length = 2 by decide]; omega)
    else
      if h_13_18 : n ≤ 38 then
        if h_13_15 : n ≤ 32 then
          if h_13_14 : n ≤ 30 then
            if h_13_13 : n ≤ 28 then
              exact OMAProofA220949.checkList_sound 27 OMAProofA220949.w13 OMAProofA220949.ok13 n (by omega) (by rw [show OMAProofA220949.w13.length = 2 by decide]; omega)
            else
              exact OMAProofA220949.checkList_sound 29 OMAProofA220949.w14 OMAProofA220949.ok14 n (by omega) (by rw [show OMAProofA220949.w14.length = 2 by decide]; omega)
          else
            exact OMAProofA220949.checkList_sound 31 OMAProofA220949.w15 OMAProofA220949.ok15 n (by omega) (by rw [show OMAProofA220949.w15.length = 2 by decide]; omega)
        else
          if h_16_17 : n ≤ 36 then
            if h_16_16 : n ≤ 34 then
              exact OMAProofA220949.checkList_sound 33 OMAProofA220949.w16 OMAProofA220949.ok16 n (by omega) (by rw [show OMAProofA220949.w16.length = 2 by decide]; omega)
            else
              exact OMAProofA220949.checkList_sound 35 OMAProofA220949.w17 OMAProofA220949.ok17 n (by omega) (by rw [show OMAProofA220949.w17.length = 2 by decide]; omega)
          else
            exact OMAProofA220949.checkList_sound 37 OMAProofA220949.w18 OMAProofA220949.ok18 n (by omega) (by rw [show OMAProofA220949.w18.length = 2 by decide]; omega)
      else
        if h_19_21 : n ≤ 44 then
          if h_19_20 : n ≤ 42 then
            if h_19_19 : n ≤ 40 then
              exact OMAProofA220949.checkList_sound 39 OMAProofA220949.w19 OMAProofA220949.ok19 n (by omega) (by rw [show OMAProofA220949.w19.length = 2 by decide]; omega)
            else
              exact OMAProofA220949.checkList_sound 41 OMAProofA220949.w20 OMAProofA220949.ok20 n (by omega) (by rw [show OMAProofA220949.w20.length = 2 by decide]; omega)
          else
            exact OMAProofA220949.checkList_sound 43 OMAProofA220949.w21 OMAProofA220949.ok21 n (by omega) (by rw [show OMAProofA220949.w21.length = 2 by decide]; omega)
        else
          if h_22_23 : n ≤ 48 then
            if h_22_22 : n ≤ 46 then
              exact OMAProofA220949.checkList_sound 45 OMAProofA220949.w22 OMAProofA220949.ok22 n (by omega) (by rw [show OMAProofA220949.w22.length = 2 by decide]; omega)
            else
              exact OMAProofA220949.checkList_sound 47 OMAProofA220949.w23 OMAProofA220949.ok23 n (by omega) (by rw [show OMAProofA220949.w23.length = 2 by decide]; omega)
          else
            exact OMAProofA220949.checkList_sound 49 OMAProofA220949.w24 OMAProofA220949.ok24 n (by omega) (by rw [show OMAProofA220949.w24.length = 2 by decide]; omega)
  else
    if h_25_37 : n ≤ 76 then
      if h_25_31 : n ≤ 64 then
        if h_25_28 : n ≤ 58 then
          if h_25_26 : n ≤ 54 then
            if h_25_25 : n ≤ 52 then
              exact OMAProofA220949.checkList_sound 51 OMAProofA220949.w25 OMAProofA220949.ok25 n (by omega) (by rw [show OMAProofA220949.w25.length = 2 by decide]; omega)
            else
              exact OMAProofA220949.checkList_sound 53 OMAProofA220949.w26 OMAProofA220949.ok26 n (by omega) (by rw [show OMAProofA220949.w26.length = 2 by decide]; omega)
          else
            if h_27_27 : n ≤ 56 then
              exact OMAProofA220949.checkList_sound 55 OMAProofA220949.w27 OMAProofA220949.ok27 n (by omega) (by rw [show OMAProofA220949.w27.length = 2 by decide]; omega)
            else
              exact OMAProofA220949.checkList_sound 57 OMAProofA220949.w28 OMAProofA220949.ok28 n (by omega) (by rw [show OMAProofA220949.w28.length = 2 by decide]; omega)
        else
          if h_29_30 : n ≤ 62 then
            if h_29_29 : n ≤ 60 then
              exact OMAProofA220949.checkList_sound 59 OMAProofA220949.w29 OMAProofA220949.ok29 n (by omega) (by rw [show OMAProofA220949.w29.length = 2 by decide]; omega)
            else
              exact OMAProofA220949.checkList_sound 61 OMAProofA220949.w30 OMAProofA220949.ok30 n (by omega) (by rw [show OMAProofA220949.w30.length = 2 by decide]; omega)
          else
            exact OMAProofA220949.checkList_sound 63 OMAProofA220949.w31 OMAProofA220949.ok31 n (by omega) (by rw [show OMAProofA220949.w31.length = 2 by decide]; omega)
      else
        if h_32_34 : n ≤ 70 then
          if h_32_33 : n ≤ 68 then
            if h_32_32 : n ≤ 66 then
              exact OMAProofA220949.checkList_sound 65 OMAProofA220949.w32 OMAProofA220949.ok32 n (by omega) (by rw [show OMAProofA220949.w32.length = 2 by decide]; omega)
            else
              exact OMAProofA220949.checkList_sound 67 OMAProofA220949.w33 OMAProofA220949.ok33 n (by omega) (by rw [show OMAProofA220949.w33.length = 2 by decide]; omega)
          else
            exact OMAProofA220949.checkList_sound 69 OMAProofA220949.w34 OMAProofA220949.ok34 n (by omega) (by rw [show OMAProofA220949.w34.length = 2 by decide]; omega)
        else
          if h_35_36 : n ≤ 74 then
            if h_35_35 : n ≤ 72 then
              exact OMAProofA220949.checkList_sound 71 OMAProofA220949.w35 OMAProofA220949.ok35 n (by omega) (by rw [show OMAProofA220949.w35.length = 2 by decide]; omega)
            else
              exact OMAProofA220949.checkList_sound 73 OMAProofA220949.w36 OMAProofA220949.ok36 n (by omega) (by rw [show OMAProofA220949.w36.length = 2 by decide]; omega)
          else
            exact OMAProofA220949.checkList_sound 75 OMAProofA220949.w37 OMAProofA220949.ok37 n (by omega) (by rw [show OMAProofA220949.w37.length = 2 by decide]; omega)
    else
      if h_38_43 : n ≤ 88 then
        if h_38_40 : n ≤ 82 then
          if h_38_39 : n ≤ 80 then
            if h_38_38 : n ≤ 78 then
              exact OMAProofA220949.checkList_sound 77 OMAProofA220949.w38 OMAProofA220949.ok38 n (by omega) (by rw [show OMAProofA220949.w38.length = 2 by decide]; omega)
            else
              exact OMAProofA220949.checkList_sound 79 OMAProofA220949.w39 OMAProofA220949.ok39 n (by omega) (by rw [show OMAProofA220949.w39.length = 2 by decide]; omega)
          else
            exact OMAProofA220949.checkList_sound 81 OMAProofA220949.w40 OMAProofA220949.ok40 n (by omega) (by rw [show OMAProofA220949.w40.length = 2 by decide]; omega)
        else
          if h_41_42 : n ≤ 86 then
            if h_41_41 : n ≤ 84 then
              exact OMAProofA220949.checkList_sound 83 OMAProofA220949.w41 OMAProofA220949.ok41 n (by omega) (by rw [show OMAProofA220949.w41.length = 2 by decide]; omega)
            else
              exact OMAProofA220949.checkList_sound 85 OMAProofA220949.w42 OMAProofA220949.ok42 n (by omega) (by rw [show OMAProofA220949.w42.length = 2 by decide]; omega)
          else
            exact OMAProofA220949.checkList_sound 87 OMAProofA220949.w43 OMAProofA220949.ok43 n (by omega) (by rw [show OMAProofA220949.w43.length = 2 by decide]; omega)
      else
        if h_44_46 : n ≤ 94 then
          if h_44_45 : n ≤ 92 then
            if h_44_44 : n ≤ 90 then
              exact OMAProofA220949.checkList_sound 89 OMAProofA220949.w44 OMAProofA220949.ok44 n (by omega) (by rw [show OMAProofA220949.w44.length = 2 by decide]; omega)
            else
              exact OMAProofA220949.checkList_sound 91 OMAProofA220949.w45 OMAProofA220949.ok45 n (by omega) (by rw [show OMAProofA220949.w45.length = 2 by decide]; omega)
          else
            exact OMAProofA220949.checkList_sound 93 OMAProofA220949.w46 OMAProofA220949.ok46 n (by omega) (by rw [show OMAProofA220949.w46.length = 2 by decide]; omega)
        else
          if h_47_48 : n ≤ 98 then
            if h_47_47 : n ≤ 96 then
              exact OMAProofA220949.checkList_sound 95 OMAProofA220949.w47 OMAProofA220949.ok47 n (by omega) (by rw [show OMAProofA220949.w47.length = 2 by decide]; omega)
            else
              exact OMAProofA220949.checkList_sound 97 OMAProofA220949.w48 OMAProofA220949.ok48 n (by omega) (by rw [show OMAProofA220949.w48.length = 2 by decide]; omega)
          else
            exact OMAProofA220949.checkList_sound 99 OMAProofA220949.w49 OMAProofA220949.ok49 n (by omega) (by rw [show OMAProofA220949.w49.length = 2 by decide]; omega)
