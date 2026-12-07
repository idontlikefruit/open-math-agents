import OMAReductions.R_oeis_a051694_R2

-- Proof of oeis-a051694.R2.H1
-- Proves Williams' Fibonacci quotient congruence in ZMod p by reducing the binomial sum
-- modulo p^2 to a character-weighted harmonic sum, reindexing into tenths of p, and
-- applying even/odd doubling on fifths of p.

open Finset

namespace OMA_A051694_R2_H1

private def chi (z : ZMod 5) : ℤ :=
  if z = 0 then 0 else if z = 1 ∨ z = 4 then 1 else -1

private lemma chi_neg (z : ZMod 5) : chi (-z) = chi z := by
  fin_cases z <;> decide

private lemma chi_mul (a b : ZMod 5) : chi (a * b) = chi a * chi b := by
  fin_cases a <;> fin_cases b <;> decide

private lemma chi_sq_of_ne_zero {z : ZMod 5} (hz : z ≠ 0) : chi z ^ 2 = 1 := by
  fin_cases z <;> simp_all [chi]

private lemma choose_div_prime_modEq {p j : ℕ} (hp : p.Prime) (hj1 : 1 ≤ j) (hjp : j < p) :
    ((p.choose j / p : ℕ) : ZMod p) = (-1 : ZMod p) ^ (j - 1) * (j : ZMod p)⁻¹ := by
  have : Fact p.Prime := ⟨hp⟩
  have hmul : j * p.choose j = p * (p - 1).choose (j - 1) := by
    obtain ⟨p', hp'⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne_zero
    obtain ⟨j', hj'⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
    have hp1 : p - 1 = p' := by omega
    have hj1' : j - 1 = j' := by omega
    rw [hp1, hj1', hp', hj']
    have h := Nat.add_one_mul_choose_eq p' j'
    linarith
  have hdvd : p ∣ p.choose j := hp.dvd_choose_self (by omega) hjp
  have hdiv : j * (p.choose j / p) = (p - 1).choose (j - 1) := by
    have h2 : p * (j * (p.choose j / p)) = p * (p - 1).choose (j - 1) := by
      calc p * (j * (p.choose j / p))
          = j * (p * (p.choose j / p)) := by ring
        _ = j * p.choose j := by rw [Nat.mul_div_cancel' hdvd]
        _ = p * (p - 1).choose (j - 1) := hmul
    exact Nat.eq_of_mul_eq_mul_left hp.pos h2
  have hpred : ∀ k : ℕ, k < p → (((p - 1).choose k : ℕ) : ZMod p) = (-1 : ZMod p) ^ k := by
    intro k
    induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro hk
      have hrec : (p - 1).choose k + (p - 1).choose (k + 1) = p.choose (k + 1) := by
        obtain ⟨p', hp'⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne_zero
        have hp1 : p - 1 = p' := by omega
        rw [hp1, hp']
        exact (Nat.choose_succ_succ p' k).symm
      have hp_dvd : p ∣ p.choose (k + 1) := hp.dvd_choose_self (by omega) hk
      have hcast := congrArg (fun n : ℕ => (n : ZMod p)) hrec
      simp only [Nat.cast_add, (ZMod.natCast_eq_zero_iff _ _).mpr hp_dvd] at hcast
      have hih := ih (by omega)
      rw [hih] at hcast
      rw [pow_succ]
      linear_combination hcast
  have hj_ne : (j : ZMod p) ≠ 0 := by
    intro h0
    have hd := (ZMod.natCast_eq_zero_iff j p).mp h0
    have := Nat.le_of_dvd (by omega) hd
    omega
  have hcast : (j : ZMod p) * ((p.choose j / p : ℕ) : ZMod p) = (-1 : ZMod p) ^ (j - 1) := by
    rw [← Nat.cast_mul, hdiv, hpred (j - 1) (by omega)]
  calc ((p.choose j / p : ℕ) : ZMod p)
      = (j : ZMod p)⁻¹ * ((j : ZMod p) * ((p.choose j / p : ℕ) : ZMod p)) := by
        rw [← mul_assoc, inv_mul_cancel₀ hj_ne, one_mul]
    _ = (j : ZMod p)⁻¹ * (-1 : ZMod p) ^ (j - 1) := by rw [hcast]
    _ = (-1 : ZMod p) ^ (j - 1) * (j : ZMod p)⁻¹ := mul_comm _ _

private def tenth (p a : ℕ) : ZMod p :=
  ∑ t ∈ Icc (a * p / 10 + 1) ((a + 1) * p / 10), (t : ZMod p)⁻¹

private lemma prime_gt_five_mod10 {p : ℕ} (hp : p.Prime) (hl : 5 < p) :
    p % 10 = 1 ∨ p % 10 = 3 ∨ p % 10 = 7 ∨ p % 10 = 9 := by
  have h2 : ¬ 2 ∣ p := by
    intro h
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp h
    omega
  have h5 : ¬ 5 ∣ p := by
    intro h
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_five hp).mp h
    omega
  omega

private lemma tenth_reflect {p a : ℕ} (hp : p.Prime) (hl : 5 < p) (ha1 : 1 ≤ a) (ha8 : a ≤ 8) :
    tenth p (9 - a) = -tenth p a := by
  have : Fact p.Prime := ⟨hp⟩
  have hmod := prime_gt_five_mod10 hp hl
  unfold tenth
  rw [← Finset.sum_neg_distrib]
  apply Finset.sum_nbij (fun t => p - t)
  · intro t ht
    obtain ⟨hlo, hhi⟩ := mem_Icc.mp ht
    rw [mem_Icc]
    rcases hmod with h | h | h | h <;> interval_cases a <;> omega
  · intro t1 ht1 t2 ht2 heq
    dsimp only at heq
    have h1 := (mem_Icc.mp ht1).2
    have h2 := (mem_Icc.mp ht2).2
    interval_cases a <;> omega
  · intro u hu
    obtain ⟨hlo, hhi⟩ := mem_Icc.mp hu
    refine ⟨p - u, mem_Icc.mpr ?_, ?_⟩
    · rcases hmod with h | h | h | h <;> interval_cases a <;> omega
    · dsimp only; interval_cases a <;> omega
  · intro t ht
    have hhi := (mem_Icc.mp ht).2
    have htp : t ≤ p := by interval_cases a <;> omega
    have hcast : ((p - t : ℕ) : ZMod p) = -(t : ZMod p) := by
      rw [Nat.cast_sub htp, ZMod.natCast_self, zero_sub]
    rw [hcast, inv_neg, neg_neg]

private lemma sum_fifth_zero_double {p : ℕ} (hp : p.Prime) (hl : 5 < p) :
    (2 : ZMod p) * (tenth p 0 + tenth p 1) = tenth p 0 - tenth p 4 := by
  have : Fact p.Prime := ⟨hp⟩
  have hmod := prime_gt_five_mod10 hp hl
  have h01 : tenth p 0 + tenth p 1 = ∑ j ∈ Icc 1 (p / 5), (j : ZMod p)⁻¹ := by
    unfold tenth
    have h0 : 0 * p / 10 + 1 = 1 := by omega
    have h1 : (0 + 1) * p / 10 = p / 10 := by omega
    have h2 : (1 + 1) * p / 10 = p / 5 := by omega
    rw [h0, h1, h2]
    have hdisj : Disjoint (Icc 1 (p / 10)) (Icc (p / 10 + 1) (p / 5)) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      have := (mem_Icc.mp hx1).2
      have := (mem_Icc.mp hx2).1
      omega
    rw [← Finset.sum_union hdisj]
    congr 1
    ext x
    simp only [mem_union, mem_Icc]
    omega
  rw [h01, Finset.mul_sum]
  have hsplit : Icc 1 (p / 5) =
      (Icc 1 (p / 5)).filter (fun j => j % 2 = 0) ∪
      (Icc 1 (p / 5)).filter (fun j => j % 2 = 1) := by
    ext x
    simp only [mem_union, mem_filter, mem_Icc]
    omega
  have hdisj : Disjoint ((Icc 1 (p / 5)).filter (fun j => j % 2 = 0))
      ((Icc 1 (p / 5)).filter (fun j => j % 2 = 1)) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    have := (mem_filter.mp hx1).2
    have := (mem_filter.mp hx2).2
    omega
  rw [hsplit, Finset.sum_union hdisj, sub_eq_add_neg]
  congr 1
  · unfold tenth
    have h0 : 0 * p / 10 + 1 = 1 := by omega
    have h1 : (0 + 1) * p / 10 = p / 10 := by omega
    rw [h0, h1]
    apply Finset.sum_nbij (fun j => j / 2)
    · intro j hj
      obtain ⟨hI, hev⟩ := mem_filter.mp hj
      obtain ⟨hlo, hhi⟩ := mem_Icc.mp hI
      rw [mem_Icc]
      omega
    · intro j1 hj1 j2 hj2 heq
      dsimp only at heq
      have h1 := (mem_filter.mp hj1).2
      have h2 := (mem_filter.mp hj2).2
      omega
    · intro t ht
      obtain ⟨hlo, hhi⟩ := mem_Icc.mp ht
      refine ⟨2 * t, mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩, ?_⟩
      dsimp only; omega
    · intro j hj
      have hev := (mem_filter.mp hj).2
      have hj_eq : (j : ZMod p) = (2 : ZMod p) * ((j / 2 : ℕ) : ZMod p) := by
        rw [← Nat.cast_ofNat, ← Nat.cast_mul]
        congr 1
        omega
      have h2ne : (2 : ZMod p) ≠ 0 := by
        intro h0
        have := Nat.le_of_dvd (by decide : 0 < 2) ((ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h0))
        omega
      rw [hj_eq, mul_inv, ← mul_assoc, mul_inv_cancel₀ h2ne, one_mul]
  · unfold tenth
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_nbij (fun j => (p - j) / 2)
    · intro j hj
      obtain ⟨hI, hodd⟩ := mem_filter.mp hj
      obtain ⟨hlo, hhi⟩ := mem_Icc.mp hI
      rw [mem_Icc]
      rcases hmod with h | h | h | h <;> omega
    · intro j1 hj1 j2 hj2 heq
      dsimp only at heq
      have h1 := (mem_filter.mp hj1).2
      have h2 := (mem_filter.mp hj2).2
      have h1u := (mem_Icc.mp (mem_filter.mp hj1).1).2
      have h2u := (mem_Icc.mp (mem_filter.mp hj2).1).2
      rcases hmod with h | h | h | h <;> omega
    · intro t ht
      obtain ⟨hlo, hhi⟩ := mem_Icc.mp ht
      refine ⟨p - 2 * t, mem_filter.mpr ⟨mem_Icc.mpr ?_, ?_⟩, ?_⟩
      · rcases hmod with h | h | h | h <;> omega
      · rcases hmod with h | h | h | h <;> omega
      · dsimp only; rcases hmod with h | h | h | h <;> omega
    · intro j hj
      obtain ⟨hI, hodd⟩ := mem_filter.mp hj
      obtain ⟨hlo, hhi⟩ := mem_Icc.mp hI
      have hjp : j ≤ p := by omega
      have hp_odd : p % 2 = 1 := by rcases hmod with h | h | h | h <;> omega
      have h2t : 2 * ((p - j) / 2) = p - j := by omega
      have hj_eq : (j : ZMod p) = -((2 : ZMod p) * (((p - j) / 2 : ℕ) : ZMod p)) := by
        have hsub : ((p - j : ℕ) : ZMod p) = -(j : ZMod p) := by
          rw [Nat.cast_sub hjp, ZMod.natCast_self, zero_sub]
        have hcast : ((2 * ((p - j) / 2) : ℕ) : ZMod p) = -(j : ZMod p) := by
          rw [h2t, hsub]
        rw [Nat.cast_mul, Nat.cast_ofNat] at hcast
        linear_combination hcast
      have h2ne : (2 : ZMod p) ≠ 0 := by
        intro h0
        have := Nat.le_of_dvd (by decide : 0 < 2) ((ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h0))
        omega
      rw [hj_eq, inv_neg, mul_neg, mul_inv, ← mul_assoc, mul_inv_cancel₀ h2ne, one_mul]

private lemma sum_fifth_one_double {p : ℕ} (hp : p.Prime) (hl : 5 < p) :
    (2 : ZMod p) * (tenth p 2 + tenth p 3) = tenth p 1 - tenth p 3 := by
  have : Fact p.Prime := ⟨hp⟩
  have hmod := prime_gt_five_mod10 hp hl
  have h23 : tenth p 2 + tenth p 3 = ∑ j ∈ Icc (p / 5 + 1) (2 * p / 5), (j : ZMod p)⁻¹ := by
    unfold tenth
    have h2 : 2 * p / 10 = p / 5 := by omega
    have h4 : (3 + 1) * p / 10 = 2 * p / 5 := by omega
    rw [h2, h4, show 2 + 1 = 3 by rfl]
    have hdisj : Disjoint (Icc (p / 5 + 1) (3 * p / 10)) (Icc (3 * p / 10 + 1) (2 * p / 5)) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      have := (mem_Icc.mp hx1).2
      have := (mem_Icc.mp hx2).1
      omega
    rw [← Finset.sum_union hdisj]
    congr 1
    ext x
    simp only [mem_union, mem_Icc]
    omega
  rw [h23, Finset.mul_sum]
  have hsplit : Icc (p / 5 + 1) (2 * p / 5) =
      (Icc (p / 5 + 1) (2 * p / 5)).filter (fun j => j % 2 = 0) ∪
      (Icc (p / 5 + 1) (2 * p / 5)).filter (fun j => j % 2 = 1) := by
    ext x
    simp only [mem_union, mem_filter, mem_Icc]
    omega
  have hdisj : Disjoint ((Icc (p / 5 + 1) (2 * p / 5)).filter (fun j => j % 2 = 0))
      ((Icc (p / 5 + 1) (2 * p / 5)).filter (fun j => j % 2 = 1)) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    have := (mem_filter.mp hx1).2
    have := (mem_filter.mp hx2).2
    omega
  rw [hsplit, Finset.sum_union hdisj, sub_eq_add_neg]
  congr 1
  · unfold tenth
    apply Finset.sum_nbij (fun j => j / 2)
    · intro j hj
      obtain ⟨hI, hev⟩ := mem_filter.mp hj
      obtain ⟨hlo, hhi⟩ := mem_Icc.mp hI
      rw [mem_Icc]
      rcases hmod with h | h | h | h <;> omega
    · intro j1 hj1 j2 hj2 heq
      dsimp only at heq
      have h1 := (mem_filter.mp hj1).2
      have h2 := (mem_filter.mp hj2).2
      omega
    · intro t ht
      obtain ⟨hlo, hhi⟩ := mem_Icc.mp ht
      refine ⟨2 * t, mem_filter.mpr ⟨mem_Icc.mpr ?_, by omega⟩, ?_⟩
      · rcases hmod with h | h | h | h <;> omega
      · dsimp only; omega
    · intro j hj
      have hev := (mem_filter.mp hj).2
      have hj_eq : (j : ZMod p) = (2 : ZMod p) * ((j / 2 : ℕ) : ZMod p) := by
        rw [← Nat.cast_ofNat, ← Nat.cast_mul]
        congr 1
        omega
      have h2ne : (2 : ZMod p) ≠ 0 := by
        intro h0
        have := Nat.le_of_dvd (by decide : 0 < 2) ((ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h0))
        omega
      rw [hj_eq, mul_inv, ← mul_assoc, mul_inv_cancel₀ h2ne, one_mul]
  · unfold tenth
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_nbij (fun j => (p - j) / 2)
    · intro j hj
      obtain ⟨hI, hodd⟩ := mem_filter.mp hj
      obtain ⟨hlo, hhi⟩ := mem_Icc.mp hI
      rw [mem_Icc]
      rcases hmod with h | h | h | h <;> omega
    · intro j1 hj1 j2 hj2 heq
      dsimp only at heq
      have h1 := (mem_filter.mp hj1).2
      have h2 := (mem_filter.mp hj2).2
      have h1u := (mem_Icc.mp (mem_filter.mp hj1).1).2
      have h2u := (mem_Icc.mp (mem_filter.mp hj2).1).2
      rcases hmod with h | h | h | h <;> omega
    · intro t ht
      obtain ⟨hlo, hhi⟩ := mem_Icc.mp ht
      refine ⟨p - 2 * t, mem_filter.mpr ⟨mem_Icc.mpr ?_, ?_⟩, ?_⟩
      · rcases hmod with h | h | h | h <;> omega
      · rcases hmod with h | h | h | h <;> omega
      · dsimp only; rcases hmod with h | h | h | h <;> omega
    · intro j hj
      obtain ⟨hI, hodd⟩ := mem_filter.mp hj
      obtain ⟨hlo, hhi⟩ := mem_Icc.mp hI
      have hjp : j ≤ p := by omega
      have hp_odd : p % 2 = 1 := by rcases hmod with h | h | h | h <;> omega
      have h2t : 2 * ((p - j) / 2) = p - j := by omega
      have hj_eq : (j : ZMod p) = -((2 : ZMod p) * (((p - j) / 2 : ℕ) : ZMod p)) := by
        have hsub : ((p - j : ℕ) : ZMod p) = -(j : ZMod p) := by
          rw [Nat.cast_sub hjp, ZMod.natCast_self, zero_sub]
        have hcast : ((2 * ((p - j) / 2) : ℕ) : ZMod p) = -(j : ZMod p) := by
          rw [h2t, hsub]
        rw [Nat.cast_mul, Nat.cast_ofNat] at hcast
        linear_combination hcast
      have h2ne : (2 : ZMod p) ≠ 0 := by
        intro h0
        have := Nat.le_of_dvd (by decide : 0 < 2) ((ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h0))
        omega
      rw [hj_eq, inv_neg, mul_neg, mul_inv, ← mul_assoc, mul_inv_cancel₀ h2ne, one_mul]

private lemma five_mul_half_sum {p : ℕ} (hp : p.Prime) (hl : 5 < p) :
    (5 : ZMod p) * (chi (p : ZMod 5) : ZMod p) *
      (∑ m ∈ Icc 1 (p / 2), ((chi ((m : ZMod 5) + (p : ZMod 5)) : ℤ) : ZMod p) * (m : ZMod p)⁻¹) =
    tenth p 0 + tenth p 1 + tenth p 3 + tenth p 4 := by
  have : Fact p.Prime := ⟨hp⟩
  have hmod := prime_gt_five_mod10 hp hl
  have hp5_ne : (p : ZMod 5) ≠ 0 := by
    intro h0
    have hd := (ZMod.natCast_eq_zero_iff p 5).mp h0
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_five hp).mp hd
    omega
  have h5_ne : (5 : ZMod p) ≠ 0 := by
    intro h0
    have hd := (ZMod.natCast_eq_zero_iff 5 p).mp (by simpa using h0)
    have := Nat.le_of_dvd (by decide : 0 < 5) hd
    omega
  have hpart :
      (∑ m ∈ Icc 1 (p / 2),
        (5 : ZMod p) * (chi (p : ZMod 5) : ZMod p) *
          (((chi ((m : ZMod 5) + (p : ZMod 5)) : ℤ) : ZMod p) * (m : ZMod p)⁻¹)) =
      ∑ c ∈ range 5, ∑ m ∈ (Icc 1 (p / 2)).filter (fun m => (m + c * p) % 5 = 0),
        (5 : ZMod p) * (chi (p : ZMod 5) : ZMod p) *
          (((chi ((m : ZMod 5) + (p : ZMod 5)) : ℤ) : ZMod p) * (m : ZMod p)⁻¹) := by
    rw [← Finset.sum_biUnion]
    · congr 1
      ext m
      simp only [mem_biUnion, mem_range, mem_filter]
      constructor
      · intro hm
        have hex : ∃ c < 5, (m + c * p) % 5 = 0 := by
          have hm5 : m % 5 < 5 := Nat.mod_lt m (by decide)
          rcases hmod with h | h | h | h <;> interval_cases hmr : m % 5
          · exact ⟨0, by decide, by omega⟩
          · exact ⟨4, by decide, by omega⟩
          · exact ⟨3, by decide, by omega⟩
          · exact ⟨2, by decide, by omega⟩
          · exact ⟨1, by decide, by omega⟩
          · exact ⟨0, by decide, by omega⟩
          · exact ⟨3, by decide, by omega⟩
          · exact ⟨1, by decide, by omega⟩
          · exact ⟨4, by decide, by omega⟩
          · exact ⟨2, by decide, by omega⟩
          · exact ⟨0, by decide, by omega⟩
          · exact ⟨2, by decide, by omega⟩
          · exact ⟨4, by decide, by omega⟩
          · exact ⟨1, by decide, by omega⟩
          · exact ⟨3, by decide, by omega⟩
          · exact ⟨0, by decide, by omega⟩
          · exact ⟨1, by decide, by omega⟩
          · exact ⟨2, by decide, by omega⟩
          · exact ⟨3, by decide, by omega⟩
          · exact ⟨4, by decide, by omega⟩
        obtain ⟨c, hc, hdiv⟩ := hex
        exact ⟨c, hc, hm, hdiv⟩
      · rintro ⟨_, _, hm, _⟩
        exact hm
    · intro c1 hc1 c2 hc2 hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro m hm1 hm2
      have h1 := (mem_filter.mp hm1).2
      have h2 := (mem_filter.mp hm2).2
      have hc1' := mem_range.mp hc1
      have hc2' := mem_range.mp hc2
      rcases hmod with h | h | h | h <;> interval_cases c1 <;> interval_cases c2 <;> omega
  rw [Finset.mul_sum, hpart]
  have hclass : ∀ c ∈ range 5,
      (∑ m ∈ (Icc 1 (p / 2)).filter (fun m => (m + c * p) % 5 = 0),
        (5 : ZMod p) * (chi (p : ZMod 5) : ZMod p) *
          (((chi ((m : ZMod 5) + (p : ZMod 5)) : ℤ) : ZMod p) * (m : ZMod p)⁻¹)) =
      (chi (1 - (c : ZMod 5)) : ZMod p) * tenth p (2 * c) := by
    intro c hc
    have hc5 := mem_range.mp hc
    unfold tenth
    rw [Finset.mul_sum]
    apply Finset.sum_nbij (fun m => (m + c * p) / 5)
    · intro m hm
      obtain ⟨hI, hdiv⟩ := mem_filter.mp hm
      obtain ⟨hlo, hhi⟩ := mem_Icc.mp hI
      rw [mem_Icc]
      rcases hmod with h | h | h | h <;> interval_cases c <;> omega
    · intro m1 hm1 m2 hm2 heq
      dsimp only at heq
      have h1 := (mem_filter.mp hm1).2
      have h2 := (mem_filter.mp hm2).2
      omega
    · intro t ht
      obtain ⟨hlo, hhi⟩ := mem_Icc.mp ht
      refine ⟨5 * t - c * p, mem_filter.mpr ⟨mem_Icc.mpr ?_, ?_⟩, ?_⟩
      · rcases hmod with h | h | h | h <;> interval_cases c <;> omega
      · rcases hmod with h | h | h | h <;> interval_cases c <;> omega
      · dsimp only; rcases hmod with h | h | h | h <;> interval_cases c <;> omega
    · intro m hm
      obtain ⟨hI, hdiv⟩ := mem_filter.mp hm
      have h5t : 5 * ((m + c * p) / 5) = m + c * p := by omega
      have hmz : ((m : ZMod 5) : ZMod 5) = -(c : ZMod 5) * (p : ZMod 5) := by
        have h0 : ((m + c * p : ℕ) : ZMod 5) = 0 :=
          (ZMod.natCast_eq_zero_iff _ _).mpr (Nat.dvd_of_mod_eq_zero hdiv)
        push_cast at h0
        linear_combination h0
      have hchi_eq : chi (p : ZMod 5) * chi ((m : ZMod 5) + (p : ZMod 5)) =
          chi (1 - (c : ZMod 5)) := by
        rw [hmz, show -(c : ZMod 5) * (p : ZMod 5) + (p : ZMod 5) = (1 - (c : ZMod 5)) * (p : ZMod 5) by ring]
        rw [chi_mul, ← mul_assoc, mul_comm (chi (p : ZMod 5)) (chi (1 - (c : ZMod 5))),
          mul_assoc, ← sq, chi_sq_of_ne_zero hp5_ne, mul_one]
      have hchi_cast : (chi (p : ZMod 5) : ZMod p) * (chi ((m : ZMod 5) + (p : ZMod 5)) : ZMod p) =
          (chi (1 - (c : ZMod 5)) : ZMod p) := by
        rw [← Int.cast_mul, hchi_eq]
      have hinv : (5 : ZMod p) * (m : ZMod p)⁻¹ = (((m + c * p) / 5 : ℕ) : ZMod p)⁻¹ := by
        have hmp : (m : ZMod p) = (5 : ZMod p) * (((m + c * p) / 5 : ℕ) : ZMod p) := by
          have hc1 : ((5 * ((m + c * p) / 5) : ℕ) : ZMod p) = ((m + c * p : ℕ) : ZMod p) := by
            rw [h5t]
          push_cast at hc1
          simp only [ZMod.natCast_self, mul_zero, add_zero] at hc1
          exact hc1.symm
        rw [hmp, mul_inv, ← mul_assoc, mul_inv_cancel₀ h5_ne, one_mul]
      calc (5 : ZMod p) * (chi (p : ZMod 5) : ZMod p) *
            (((chi ((m : ZMod 5) + (p : ZMod 5)) : ℤ) : ZMod p) * (m : ZMod p)⁻¹)
          = ((chi (p : ZMod 5) : ZMod p) * (chi ((m : ZMod 5) + (p : ZMod 5)) : ZMod p)) *
              ((5 : ZMod p) * (m : ZMod p)⁻¹) := by ring
        _ = (chi (1 - (c : ZMod 5)) : ZMod p) * (((m + c * p) / 5 : ℕ) : ZMod p)⁻¹ := by
              rw [hchi_cast, hinv]
  rw [Finset.sum_congr rfl hclass]
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_one]
  have hc0 : chi (1 - (0 : ZMod 5)) = 1 := by decide
  have hc1 : chi (1 - (1 : ZMod 5)) = 0 := by decide
  have hc2 : chi (1 - (2 : ZMod 5)) = 1 := by decide
  have hc3 : chi (1 - (3 : ZMod 5)) = -1 := by decide
  have hc4 : chi (1 - (4 : ZMod 5)) = -1 := by decide
  simp only [Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, hc0, hc1, hc2, hc3, hc4,
    Int.cast_one, Int.cast_zero, Int.cast_neg, one_mul, zero_mul, neg_one_mul, add_zero]
  have hr3 : tenth p 6 = -tenth p 3 := by
    simpa using tenth_reflect hp hl (a := 3) (by decide) (by decide)
  have hr1 : tenth p 8 = -tenth p 1 := by
    simpa using tenth_reflect hp hl (a := 1) (by decide) (by decide)
  rw [hr3, hr1]
  ring

end OMA_A051694_R2_H1

theorem OMA.solution : OMA.R_oeis_a051694_R2.H1 := by
  intro p hp hl
  have : Fact p.Prime := ⟨hp⟩
  dsimp only
  change (5 : ZMod p) *
      ((((∑ j ∈ range (p + 1), (p.choose j : ℤ) * OMA_A051694_R2_H1.chi (2 * (j : ZMod 5) - (p : ZMod 5))) ^ 2 - 4) /
        (p : ℤ) : ℤ) : ZMod p) =
    8 * ∑ j ∈ Icc (p / 5 + 1) (2 * p / 5), (j : ZMod p)⁻¹
  let B : ℤ := ∑ j ∈ range (p + 1), (p.choose j : ℤ) * OMA_A051694_R2_H1.chi (2 * (j : ZMod 5) - (p : ZMod 5))
  let M : ℤ := ∑ j ∈ Ico 1 p, ((p.choose j / p : ℕ) : ℤ) * OMA_A051694_R2_H1.chi (2 * (j : ZMod 5) - (p : ZMod 5))
  have hp_odd : p % 2 = 1 := by
    have := hp.odd_of_ne_two (by omega)
    exact Nat.odd_iff.mp this
  have hp5_ne : (p : ZMod 5) ≠ 0 := by
    intro h0
    have hd := (ZMod.natCast_eq_zero_iff p 5).mp h0
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_five hp).mp hd
    omega
  have hB_eq : B = 2 * OMA_A051694_R2_H1.chi (p : ZMod 5) + (p : ℤ) * M := by
    dsimp only [B, M]
    rw [Finset.sum_range_succ, ← Nat.Ico_zero_eq_range, Finset.sum_eq_sum_Ico_succ_bot hp.pos]
    simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, Nat.choose_self,
      Nat.cast_zero, mul_zero, zero_sub, OMA_A051694_R2_H1.chi_neg]
    rw [show 2 * (p : ZMod 5) - (p : ZMod 5) = (p : ZMod 5) by ring]
    have hmid : (∑ j ∈ Ico 1 p, (p.choose j : ℤ) * OMA_A051694_R2_H1.chi (2 * (j : ZMod 5) - (p : ZMod 5))) =
        (p : ℤ) * ∑ j ∈ Ico 1 p, ((p.choose j / p : ℕ) : ℤ) * OMA_A051694_R2_H1.chi (2 * (j : ZMod 5) - (p : ZMod 5)) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j hj
      obtain ⟨hj1, hjp⟩ := mem_Ico.mp hj
      have hd := hp.dvd_choose_self (by omega) hjp
      have hmul : (p.choose j : ℤ) = (p : ℤ) * ((p.choose j / p : ℕ) : ℤ) := by
        exact_mod_cast (Nat.mul_div_cancel' hd).symm
      rw [hmul, mul_assoc]
    rw [hmid]
    ring
  have hquot : (((B ^ 2 - 4) / (p : ℤ) : ℤ) : ZMod p) =
      (4 : ZMod p) * (OMA_A051694_R2_H1.chi (p : ZMod 5) : ZMod p) * (M : ZMod p) := by
    have hnum : B ^ 2 - 4 = (p : ℤ) * (4 * OMA_A051694_R2_H1.chi (p : ZMod 5) * M + (p : ℤ) * M ^ 2) := by
      rw [hB_eq]
      have hsq := OMA_A051694_R2_H1.chi_sq_of_ne_zero hp5_ne
      linear_combination 4 * hsq
    have hpz : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
    rw [hnum, Int.mul_ediv_cancel_left _ hpz]
    push_cast
    simp only [ZMod.natCast_self, zero_mul, add_zero]
  have hM_mod : (M : ZMod p) =
      -(∑ m ∈ Icc 1 (p / 2), ((OMA_A051694_R2_H1.chi ((m : ZMod 5) + (p : ZMod 5)) : ℤ) : ZMod p) * (m : ZMod p)⁻¹) := by
    have hM1 : (M : ZMod p) =
        ∑ j ∈ Ico 1 p, (-1 : ZMod p) ^ (j - 1) * (j : ZMod p)⁻¹ *
          (OMA_A051694_R2_H1.chi (2 * (j : ZMod 5) - (p : ZMod 5)) : ZMod p) := by
      simp only [M, Int.cast_sum, Int.cast_mul, Int.cast_natCast]
      apply Finset.sum_congr rfl
      intro j hj
      obtain ⟨hj1, hjp⟩ := mem_Ico.mp hj
      rw [OMA_A051694_R2_H1.choose_div_prime_modEq hp hj1 hjp]
    rw [hM1]
    have hsplit : Ico 1 p =
        (Ico 1 p).filter (fun j => j % 2 = 0) ∪ (Ico 1 p).filter (fun j => j % 2 = 1) := by
      ext j; simp only [mem_union, mem_filter, mem_Ico]; omega
    have hdisj : Disjoint ((Ico 1 p).filter (fun j => j % 2 = 0))
        ((Ico 1 p).filter (fun j => j % 2 = 1)) := by
      rw [Finset.disjoint_left]
      intro j h1 h2
      have := (mem_filter.mp h1).2
      have := (mem_filter.mp h2).2
      omega
    rw [hsplit, Finset.sum_union hdisj]
    have h2ne : (2 : ZMod p) ≠ 0 := by
      intro h0
      have := Nat.le_of_dvd (by decide : 0 < 2) ((ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h0))
      omega
    have heven :
        (∑ j ∈ (Ico 1 p).filter (fun j => j % 2 = 0),
          (-1 : ZMod p) ^ (j - 1) * (j : ZMod p)⁻¹ *
            (OMA_A051694_R2_H1.chi (2 * (j : ZMod 5) - (p : ZMod 5)) : ZMod p)) =
        -(2 : ZMod p)⁻¹ * ∑ m ∈ Icc 1 (p / 2),
          ((OMA_A051694_R2_H1.chi ((m : ZMod 5) + (p : ZMod 5)) : ℤ) : ZMod p) * (m : ZMod p)⁻¹ := by
      rw [Finset.mul_sum]
      apply Finset.sum_nbij (fun j => j / 2)
      · intro j hj
        obtain ⟨hI, hev⟩ := mem_filter.mp hj
        obtain ⟨hlo, hhi⟩ := mem_Ico.mp hI
        rw [mem_Icc]; omega
      · intro j1 hj1 j2 hj2 heq
        dsimp only at heq
        have h1 := (mem_filter.mp hj1).2
        have h2 := (mem_filter.mp hj2).2
        omega
      · intro m hm
        obtain ⟨hlo, hhi⟩ := mem_Icc.mp hm
        refine ⟨2 * m, mem_filter.mpr ⟨mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩, ?_⟩
        dsimp only; omega
      · intro j hj
        obtain ⟨hI, hev⟩ := mem_filter.mp hj
        obtain ⟨hlo, _⟩ := mem_Ico.mp hI
        have hodd_j1 : Odd (j - 1) := ⟨j / 2 - 1, by omega⟩
        rw [hodd_j1.neg_one_pow]
        have hj_eq : j = 2 * (j / 2) := by omega
        have hchi_eq : OMA_A051694_R2_H1.chi (2 * (j : ZMod 5) - (p : ZMod 5)) =
            OMA_A051694_R2_H1.chi (((j / 2 : ℕ) : ZMod 5) + (p : ZMod 5)) := by
          have hz : 2 * (j : ZMod 5) - (p : ZMod 5) = -(((j / 2 : ℕ) : ZMod 5) + (p : ZMod 5)) := by
            conv_lhs => rw [hj_eq]
            push_cast
            have h5z : (5 : ZMod 5) = 0 := rfl
            linear_combination ((j / 2 : ℕ) : ZMod 5) * h5z
          rw [hz, OMA_A051694_R2_H1.chi_neg]
        rw [hchi_eq]
        have hj_cast : (j : ZMod p) = (2 : ZMod p) * ((j / 2 : ℕ) : ZMod p) := by
          conv_lhs => rw [hj_eq]
          push_cast; rfl
        rw [hj_cast, mul_inv]
        ring
    have hodd :
        (∑ j ∈ (Ico 1 p).filter (fun j => j % 2 = 1),
          (-1 : ZMod p) ^ (j - 1) * (j : ZMod p)⁻¹ *
            (OMA_A051694_R2_H1.chi (2 * (j : ZMod 5) - (p : ZMod 5)) : ZMod p)) =
        -(2 : ZMod p)⁻¹ * ∑ m ∈ Icc 1 (p / 2),
          ((OMA_A051694_R2_H1.chi ((m : ZMod 5) + (p : ZMod 5)) : ℤ) : ZMod p) * (m : ZMod p)⁻¹ := by
      rw [Finset.mul_sum]
      apply Finset.sum_nbij (fun j => (p - j) / 2)
      · intro j hj
        obtain ⟨hI, hodd⟩ := mem_filter.mp hj
        obtain ⟨hlo, hhi⟩ := mem_Ico.mp hI
        rw [mem_Icc]; omega
      · intro j1 hj1 j2 hj2 heq
        dsimp only at heq
        have h1 := (mem_filter.mp hj1).2
        have h2 := (mem_filter.mp hj2).2
        have h1u := (mem_Ico.mp (mem_filter.mp hj1).1).2
        have h2u := (mem_Ico.mp (mem_filter.mp hj2).1).2
        omega
      · intro m hm
        obtain ⟨hlo, hhi⟩ := mem_Icc.mp hm
        refine ⟨p - 2 * m, mem_filter.mpr ⟨mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩, ?_⟩
        dsimp only; omega
      · intro j hj
        obtain ⟨hI, hodd⟩ := mem_filter.mp hj
        obtain ⟨hlo, hhi⟩ := mem_Ico.mp hI
        have heven_j1 : Even (j - 1) := ⟨j / 2, by omega⟩
        rw [heven_j1.neg_one_pow, one_mul]
        have h2m : 2 * ((p - j) / 2) = p - j := by omega
        have hchi_eq : OMA_A051694_R2_H1.chi (2 * (j : ZMod 5) - (p : ZMod 5)) =
            OMA_A051694_R2_H1.chi ((((p - j) / 2 : ℕ) : ZMod 5) + (p : ZMod 5)) := by
          have hz : 2 * (j : ZMod 5) - (p : ZMod 5) = (((p - j) / 2 : ℕ) : ZMod 5) + (p : ZMod 5) := by
            have hnat : j + 2 * ((p - j) / 2) = p := by omega
            have h1 : ((j + 2 * ((p - j) / 2) : ℕ) : ZMod 5) = (p : ZMod 5) := congrArg Nat.cast hnat
            push_cast at h1
            have h5z : (5 : ZMod 5) = 0 := rfl
            linear_combination 2 * h1 - (((p - j) / 2 : ℕ) : ZMod 5) * h5z
          rw [hz]
        rw [hchi_eq]
        have hj_cast : (j : ZMod p) = -((2 : ZMod p) * (((p - j) / 2 : ℕ) : ZMod p)) := by
          have hjp : j ≤ p := by omega
          have hsub : ((p - j : ℕ) : ZMod p) = -(j : ZMod p) := by
            rw [Nat.cast_sub hjp, ZMod.natCast_self, zero_sub]
          have hcast : ((2 * ((p - j) / 2) : ℕ) : ZMod p) = -(j : ZMod p) := by
            rw [h2m, hsub]
          push_cast at hcast
          linear_combination hcast
        rw [hj_cast, inv_neg, mul_inv]
        ring
    rw [heven, hodd]
    have hhalf : -(2 : ZMod p)⁻¹ + -(2 : ZMod p)⁻¹ = -1 := by
      have : (2 : ZMod p) * (-(2 : ZMod p)⁻¹ + -(2 : ZMod p)⁻¹) = (2 : ZMod p) * (-1) := by
        rw [mul_add, mul_neg, mul_inv_cancel₀ h2ne]; ring
      exact mul_left_cancel₀ h2ne this
    linear_combination hhalf * (∑ m ∈ Icc 1 (p / 2),
      ((OMA_A051694_R2_H1.chi ((m : ZMod 5) + (p : ZMod 5)) : ℤ) : ZMod p) * (m : ZMod p)⁻¹)
  have h5sum := OMA_A051694_R2_H1.five_mul_half_sum hp hl
  have hd0 := OMA_A051694_R2_H1.sum_fifth_zero_double hp hl
  have hd1 := OMA_A051694_R2_H1.sum_fifth_one_double hp hl
  have htarget : OMA_A051694_R2_H1.tenth p 2 + OMA_A051694_R2_H1.tenth p 3 =
      ∑ j ∈ Icc (p / 5 + 1) (2 * p / 5), (j : ZMod p)⁻¹ := by
    unfold OMA_A051694_R2_H1.tenth
    have h2 : 2 * p / 10 = p / 5 := by omega
    have h4 : (3 + 1) * p / 10 = 2 * p / 5 := by omega
    rw [h2, h4, show 2 + 1 = 3 by rfl]
    have hdisj : Disjoint (Icc (p / 5 + 1) (3 * p / 10)) (Icc (3 * p / 10 + 1) (2 * p / 5)) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      have := (mem_Icc.mp hx1).2
      have := (mem_Icc.mp hx2).1
      omega
    rw [← Finset.sum_union hdisj]
    congr 1
    ext x
    simp only [mem_union, mem_Icc]
    omega
  change (5 : ZMod p) * (((B ^ 2 - 4) / (p : ℤ) : ℤ) : ZMod p) =
    8 * ∑ j ∈ Icc (p / 5 + 1) (2 * p / 5), (j : ZMod p)⁻¹
  rw [hquot, hM_mod, ← htarget]
  linear_combination -4 * h5sum - 4 * hd0 - 4 * hd1
