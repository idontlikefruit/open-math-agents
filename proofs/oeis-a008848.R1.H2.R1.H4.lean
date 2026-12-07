import OMAReductions.R_oeis_a008848_R1_H2_R1

/-!
# Proof of `oeis-a008848.R1.H2.R1.H4`

If `p` and `q` are primes, `e ≥ 1`, and `sigma 1 (p ^ (2 * e)) = q ^ a`, then `2 * e + 1` is prime.
-/

namespace OMA.H4PrimeLengthProof

open Finset

private def rep (b n : ℕ) : ℕ := ∑ i ∈ range n, b ^ i

private lemma rep_add (b m n : ℕ) : rep b (m + n) = rep b m + b ^ m * rep b n := by
  simp [rep, sum_range_add, pow_add, mul_sum]

private lemma rep_mul (b u v : ℕ) : rep b (u * v) = rep b u * rep (b ^ u) v := by
  induction v with
  | zero => simp [rep]
  | succ v ih =>
    rw [Nat.mul_succ, rep_add, ih, pow_mul]
    simp only [rep, sum_range_succ]
    ring

private lemma rep_mul_pred_add_one {b : ℕ} (hb : 1 ≤ b) (n : ℕ) :
    (b - 1) * rep b n + 1 = b ^ n := by
  have h := geom_sum_mul_add (b - 1) n
  rw [show b - 1 + 1 = b by omega, mul_comm] at h
  exact h

private lemma one_add_le_rep {b n : ℕ} (hn : 2 ≤ n) : 1 + b ≤ rep b n := by
  have hsub : range 2 ⊆ range n := range_mono hn
  have hle : ∑ i ∈ range 2, b ^ i ≤ rep b n := sum_le_sum_of_subset hsub
  simp [sum_range_succ] at hle
  omega

private lemma rep_odd_mod_two (p e : ℕ) : rep p (2 * e + 1) % 2 = 1 := by
  induction e with
  | zero => simp [rep]
  | succ e ih =>
    rw [show 2 * (e + 1) + 1 = (2 * e + 1) + 2 by omega, rep_add]
    have h2 : rep p 2 = 1 + p := by simp [rep, sum_range_succ]
    have hmul : 2 ∣ p ^ (2 * e + 1) * (1 + p) := by
      rcases Nat.even_or_odd p with ⟨t, rfl⟩ | ⟨t, rfl⟩
      · rw [pow_succ]
        exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right ⟨t, by omega⟩ _) _
      · exact dvd_mul_of_dvd_right ⟨t + 1, by omega⟩ _
    obtain ⟨c, hc⟩ := hmul
    rw [h2, hc]
    omega

private lemma rep_modEq_of_modEq_one {A q : ℕ} (hA : A ≡ 1 [MOD q]) (m : ℕ) :
    rep A m ≡ m [MOD q] := by
  induction m with
  | zero => simp [rep, Nat.ModEq]
  | succ m ih =>
    rw [rep, sum_range_succ, ← rep]
    have hp : A ^ m ≡ 1 [MOD q] := by simpa using hA.pow m
    exact ih.add hp

private lemma one_add_mul_pow_modEq (q t i : ℕ) :
    (1 + q * t) ^ i ≡ 1 + i * q * t [MOD q ^ 2] := by
  induction i with
  | zero => simp [Nat.ModEq]
  | succ i ih =>
    rw [pow_succ]
    have h1 : (1 + q * t) ^ i * (1 + q * t) ≡ (1 + i * q * t) * (1 + q * t) [MOD q ^ 2] :=
      ih.mul_right (1 + q * t)
    have h2 : (1 + i * q * t) * (1 + q * t) = (1 + (i + 1) * q * t) + i * t ^ 2 * q ^ 2 := by ring
    refine h1.trans ?_
    rw [h2, Nat.ModEq, Nat.add_mul_mod_self_right]

private lemma rep_one_add_mul_modEq (q t m : ℕ) :
    rep (1 + q * t) m ≡ m + (∑ i ∈ range m, i) * q * t [MOD q ^ 2] := by
  induction m with
  | zero => simp [rep, Nat.ModEq]
  | succ m ih =>
    rw [rep, sum_range_succ, ← rep, sum_range_succ]
    have hadd := ih.add (one_add_mul_pow_modEq q t m)
    have hrhs : (m + (∑ i ∈ range m, i) * q * t) + (1 + m * q * t) =
        m + 1 + ((∑ i ∈ range m, i) + m) * q * t := by ring
    rwa [hrhs] at hadd

private lemma sum_range_odd (k : ℕ) : ∑ i ∈ range (2 * k + 1), i = (2 * k + 1) * k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show 2 * (k + 1) + 1 = (2 * k + 1) + 1 + 1 by omega, sum_range_succ, sum_range_succ, ih]
    ring

private lemma rep_one_add_mul_odd_modEq {q t : ℕ} (hq : Odd q) :
    rep (1 + q * t) q ≡ q [MOD q ^ 2] := by
  obtain ⟨k, rfl⟩ := hq
  have h := rep_one_add_mul_modEq (2 * k + 1) t (2 * k + 1)
  rw [sum_range_odd] at h
  have hrhs : 2 * k + 1 + (2 * k + 1) * k * (2 * k + 1) * t =
      2 * k + 1 + k * t * (2 * k + 1) ^ 2 := by ring
  rw [hrhs] at h
  exact h.trans (by rw [Nat.ModEq, Nat.add_mul_mod_self_right])

end OMA.H4PrimeLengthProof

theorem OMA.solution : OMA.R_oeis_a008848_R1_H2_R1.H4 := by
  open OMA.H4PrimeLengthProof in
  intro p q e a hp hq he hsig
  have hp2 : 2 ≤ p := hp.two_le
  have hq2 : 2 ≤ q := hq.two_le
  have hrep : rep p (2 * e + 1) = q ^ a := by
    simpa [rep] using (ArithmeticFunction.sigma_one_apply_prime_pow hp (i := 2 * e)).symm.trans hsig
  have hqodd : Odd q := by
    have hpar := rep_odd_mod_two p e
    rw [hrep] at hpar
    have ha0 : a ≠ 0 := by
      intro h0
      have hge := one_add_le_rep (b := p) (n := 2 * e + 1) (by omega)
      rw [hrep, h0, pow_zero] at hge
      omega
    have hq2ne : q ≠ 2 := by
      intro h2
      have hd : 2 ∣ q ^ a := by rw [h2]; exact dvd_pow_self 2 ha0
      omega
    exact ⟨q / 2, by
      have : q % 2 ≠ 0 := fun h0 => hq2ne ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hq).mp
        (Nat.dvd_of_mod_eq_zero h0)).symm
      omega⟩
  by_contra hnp
  let n := 2 * e + 1
  let u := n.minFac
  have huP : u.Prime := Nat.minFac_prime (by omega)
  have hu2 : 2 ≤ u := huP.two_le
  have hudvd : u ∣ n := Nat.minFac_dvd n
  let v := n / u
  have huv : u * v = n := Nat.mul_div_cancel' hudvd
  have hv2 : 2 ≤ v := by
    by_contra hlt
    have hv1 : v = 1 := by
      have : 0 < v := Nat.div_pos (Nat.le_of_dvd (by omega) hudvd) (by omega)
      omega
    have hnu : 2 * e + 1 = u := by dsimp [n] at huv; rw [← huv, hv1, mul_one]
    exact hnp (hnu ▸ huP)
  have hfac : rep p u * rep (p ^ u) v = q ^ a := by
    rw [← rep_mul, huv]
    exact hrep
  have hru_gt : 1 < rep p u := by
    have := one_add_le_rep (b := p) hu2
    omega
  obtain ⟨c, -, hrc⟩ := (Nat.dvd_prime_pow hq).mp (⟨rep (p ^ u) v, hfac.symm⟩ : rep p u ∣ q ^ a)
  have hq_dvd_ru : q ∣ rep p u := by
    rw [hrc]
    exact dvd_pow_self q (by intro h0; rw [h0, pow_zero] at hrc; omega)
  let A := p ^ u
  have hA2 : 2 ≤ A := by
    have : p ≤ p ^ u := by simpa using Nat.pow_le_pow_right (by omega : 0 < p) (by omega : 1 ≤ u)
    exact le_trans hp2 this
  have hAeq : (p - 1) * rep p u + 1 = A := rep_mul_pred_add_one (by omega) u
  have hq_dvd_A1 : q ∣ A - 1 := by
    have : A - 1 = (p - 1) * rep p u := by omega
    rw [this]
    exact dvd_mul_of_dvd_right hq_dvd_ru _
  obtain ⟨t, ht⟩ := hq_dvd_A1
  have hAt : A = 1 + q * t := by omega
  have hAmod1 : A ≡ 1 [MOD q] := by
    rw [hAt, Nat.ModEq, Nat.add_mul_mod_self_left]
  have hrv_gt : 1 < rep A v := by
    have := one_add_le_rep (b := A) hv2
    omega
  obtain ⟨d, -, hrd⟩ := (Nat.dvd_prime_pow hq).mp (⟨rep p u, by rw [mul_comm]; exact hfac.symm⟩ : rep A v ∣ q ^ a)
  have hq_dvd_rv : q ∣ rep A v := by
    rw [hrd]
    exact dvd_pow_self q (by intro h0; rw [h0, pow_zero] at hrd; omega)
  have hq_dvd_v : q ∣ v := by
    have hm : rep A v % q = v % q := rep_modEq_of_modEq_one hAmod1 v
    have h0 : rep A v % q = 0 := Nat.mod_eq_zero_of_dvd hq_dvd_rv
    exact Nat.dvd_of_mod_eq_zero (hm.symm.trans h0)
  obtain ⟨w, hw⟩ := hq_dvd_v
  have hrAq_dvd : rep A q ∣ q ^ a := by
    have h1 : rep A q ∣ rep A v := by rw [hw]; exact ⟨rep (A ^ q) w, rep_mul A q w⟩
    have h2 : rep A v ∣ q ^ a := ⟨rep p u, by rw [mul_comm]; exact hfac.symm⟩
    exact dvd_trans h1 h2
  obtain ⟨r, -, hrr⟩ := (Nat.dvd_prime_pow hq).mp hrAq_dvd
  have hmodq2 : rep A q ≡ q [MOD q ^ 2] := hAt ▸ rep_one_add_mul_odd_modEq hqodd
  have hnot_q2 : ¬ q ^ 2 ∣ rep A q := by
    intro hd
    have h0 : rep A q % q ^ 2 = 0 := Nat.mod_eq_zero_of_dvd hd
    have hqmod : q % q ^ 2 = q := Nat.mod_eq_of_lt (by nlinarith)
    have : q = 0 := by rw [← hqmod, ← hmodq2, h0]
    omega
  have hrle : r ≤ 1 := by
    by_contra hlt
    exact hnot_q2 (hrr ▸ Nat.pow_dvd_pow q (by omega))
  have hrAq_le : rep A q ≤ q := by
    rw [hrr]
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hrle with rfl | rfl <;> simp [hq2.trans' (by omega : 1 ≤ 2)]
  have hq_le_ru : q ≤ rep p u := Nat.le_of_dvd (by omega) hq_dvd_ru
  have hru_lt_A : rep p u < A := by
    have : rep p u ≤ (p - 1) * rep p u := Nat.le_mul_of_pos_left _ (by omega)
    omega
  have hA_lt_rAq : A < rep A q := by
    have := one_add_le_rep (b := A) hq2
    omega
  omega
