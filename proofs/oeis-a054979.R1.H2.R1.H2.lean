import OMAReductions.R_oeis_a054979_R1_H2_R1
import Mathlib

namespace OMA.P_oeis_a054979_R1_H2_R1_H2

open OMA.S_oeis_a054979

private def factor (p a : ℕ) : ℕ := ∑ b ∈ a.divisors, p ^ b

private lemma factor_pos {p a : ℕ} (hp : 0 < p) (ha : 0 < a) : 0 < factor p a :=
  Finset.sum_pos (fun _ _ => pow_pos hp _) ⟨a, Nat.mem_divisors.mpr ⟨dvd_refl a, ha.ne'⟩⟩

private lemma factor_mod_two {p a : ℕ} (hp : Odd p) :
    factor p a % 2 = a.divisors.card % 2 := by
  unfold factor
  rw [Finset.sum_nat_mod]
  have h1 : ∑ b ∈ a.divisors, p ^ b % 2 = ∑ _b ∈ a.divisors, 1 := by
    apply Finset.sum_congr rfl
    intro b _
    have : Odd (p ^ b) := hp.pow
    obtain ⟨m, hm⟩ := this
    omega
  rw [h1, Finset.sum_const, smul_eq_mul, mul_one]

private lemma geom_sum_rat (p : ℚ) (m : ℕ) :
    (p - 1) * ∑ j ∈ Finset.range m, p ^ j + 1 = p ^ m := by
  induction m with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add]
    linarith [pow_succ p n]

private lemma factor_le_of_ge_one {p a : ℕ} (hp : 2 ≤ p) (ha : 1 ≤ a) :
    ((factor p a : ℚ) / (p : ℚ) ^ a) < 1 + 1 / ((p : ℚ) - 1) := by
  have hpq : (0 : ℚ) < (p : ℚ) := by positivity
  have hp1 : (0 : ℚ) < (p : ℚ) - 1 := by
    have : (2 : ℚ) ≤ p := by exact_mod_cast hp
    linarith
  have hsub : a.divisors ⊆ insert a (Finset.range a) := by
    intro b hb
    rcases Nat.mem_divisors.mp hb with ⟨hd, ha0⟩
    have hle : b ≤ a := Nat.le_of_dvd (Nat.pos_of_ne_zero ha0) hd
    by_cases hba : b = a
    · subst hba; exact Finset.mem_insert_self _ _
    · exact Finset.mem_insert_of_mem (Finset.mem_range.mpr (by omega))
  have hsum : factor p a ≤ p ^ a + ∑ j ∈ Finset.range a, p ^ j := by
    unfold factor
    calc ∑ b ∈ a.divisors, p ^ b
        ≤ ∑ b ∈ insert a (Finset.range a), p ^ b :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => Nat.zero_le _)
      _ = p ^ a + ∑ j ∈ Finset.range a, p ^ j :=
          Finset.sum_insert (by simp)
  have hsumq : (factor p a : ℚ) ≤ (p : ℚ) ^ a + ∑ j ∈ Finset.range a, (p : ℚ) ^ j := by
    exact_mod_cast hsum
  have hgeomq := geom_sum_rat (p : ℚ) a
  have hq : (factor p a : ℚ) * ((p : ℚ) - 1) < (p : ℚ) ^ a * (p : ℚ) := by nlinarith
  have hpa : (0 : ℚ) < (p : ℚ) ^ a := pow_pos hpq a
  rw [div_lt_iff₀ hpa]
  have h1 : 1 + 1 / ((p : ℚ) - 1) = (p : ℚ) / ((p : ℚ) - 1) := by
    field_simp; ring
  rw [h1, div_mul_eq_mul_div, lt_div_iff₀ hp1]
  linarith

private lemma factor_le_of_ge_three {p a : ℕ} (hp : 2 ≤ p) (ha : 3 ≤ a) :
    ((factor p a : ℚ) / (p : ℚ) ^ a) < 1 + 1 / ((p : ℚ) * ((p : ℚ) - 1)) := by
  have hpq : (0 : ℚ) < (p : ℚ) := by positivity
  have hp1 : (0 : ℚ) < (p : ℚ) - 1 := by
    have : (2 : ℚ) ≤ p := by exact_mod_cast hp
    linarith
  have hsub : a.divisors ⊆ insert a (Finset.range (a - 1)) := by
    intro b hb
    rcases Nat.mem_divisors.mp hb with ⟨hd, ha0⟩
    by_cases hba : b = a
    · subst hba; exact Finset.mem_insert_self _ _
    · have hlt : b < a := lt_of_le_of_ne (Nat.le_of_dvd (Nat.pos_of_ne_zero ha0) hd) hba
      obtain ⟨c, hc⟩ := hd
      have hc2 : 2 ≤ c := by
        by_contra h
        have : c = 0 ∨ c = 1 := by omega
        rcases this with rfl | rfl <;> omega
      have h2b : 2 * b ≤ a := by nlinarith
      exact Finset.mem_insert_of_mem (Finset.mem_range.mpr (by omega))
  have hsum : factor p a ≤ p ^ a + ∑ j ∈ Finset.range (a - 1), p ^ j := by
    unfold factor
    calc ∑ b ∈ a.divisors, p ^ b
        ≤ ∑ b ∈ insert a (Finset.range (a - 1)), p ^ b :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => Nat.zero_le _)
      _ = p ^ a + ∑ j ∈ Finset.range (a - 1), p ^ j :=
          Finset.sum_insert (by simp only [Finset.mem_range]; omega)
  have hpa_eq : (p : ℚ) ^ a = (p : ℚ) ^ (a - 1) * (p : ℚ) := by
    rw [← pow_succ, Nat.sub_add_cancel (by omega)]
  have hsumq : (factor p a : ℚ) ≤ (p : ℚ) ^ a + ∑ j ∈ Finset.range (a - 1), (p : ℚ) ^ j := by
    exact_mod_cast hsum
  have hgeomq := geom_sum_rat (p : ℚ) (a - 1)
  have hpa : (0 : ℚ) < (p : ℚ) ^ a := pow_pos hpq a
  rw [div_lt_iff₀ hpa]
  have hrhs : (1 + 1 / ((p : ℚ) * ((p : ℚ) - 1))) * (p : ℚ) ^ a =
      (p : ℚ) ^ a + (p : ℚ) ^ (a - 1) / ((p : ℚ) - 1) := by
    rw [add_mul, one_mul, hpa_eq]
    field_simp
  rw [hrhs]
  have hdiv : ∑ j ∈ Finset.range (a - 1), (p : ℚ) ^ j < (p : ℚ) ^ (a - 1) / ((p : ℚ) - 1) := by
    rw [lt_div_iff₀ hp1]
    linarith
  linarith

private lemma telescoping_prod (N : ℕ) :
    ∏ m ∈ Finset.Icc 4 (N + 4), ((m : ℚ) ^ 2 / ((m : ℚ) ^ 2 - 1)) =
      (4 / 3 : ℚ) * ((N + 4 : ℚ) / (N + 5 : ℚ)) := by
  induction N with
  | zero => norm_num
  | succ n ih =>
    have hmem : n + 5 ∉ Finset.Icc 4 (n + 4) := by simp
    have heq : Finset.Icc 4 (n + 1 + 4) = insert (n + 5) (Finset.Icc 4 (n + 4)) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [heq, Finset.prod_insert hmem, ih]
    push_cast
    have hn0 : (0 : ℚ) ≤ (n : ℚ) := Nat.cast_nonneg n
    have h1 : ((n : ℚ) + 5) ≠ 0 := by linarith
    have h2 : ((n : ℚ) + 6) ≠ 0 := by linarith
    have h3 : ((n : ℚ) + 4) ≠ 0 := by linarith
    have h4 : ((n : ℚ) + 5) ^ 2 - 1 ≠ 0 := by nlinarith
    field_simp
    ring

private lemma prod_tail_lt_four_thirds (S : Finset ℕ) (hS : ∀ p ∈ S, 5 ≤ p) :
    ∏ p ∈ S, (1 + 1 / ((p : ℚ) * ((p : ℚ) - 1))) < 4 / 3 := by
  let N : ℕ := S.sup id
  have hsub : S.image (fun x : ℕ => x - 1) ⊆ Finset.Icc 4 (N + 4) := by
    intro m hm
    rcases Finset.mem_image.mp hm with ⟨p, hp, rfl⟩
    have hp5 := hS p hp
    have hpN : p ≤ N := Finset.le_sup (f := id) hp
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have h1 : ∏ p ∈ S, (1 + 1 / ((p : ℚ) * ((p : ℚ) - 1))) ≤
      ∏ p ∈ S, (((p - 1 : ℕ) : ℚ) ^ 2 / (((p - 1 : ℕ) : ℚ) ^ 2 - 1)) := by
    apply Finset.prod_le_prod
    · intro p hp
      have hp5 : (5 : ℚ) ≤ (p : ℚ) := by exact_mod_cast hS p hp
      have : (0 : ℚ) < (p : ℚ) * ((p : ℚ) - 1) := by nlinarith
      positivity
    · intro p hp
      have hp5 := hS p hp
      have hpq : (5 : ℚ) ≤ (p : ℚ) := by exact_mod_cast hp5
      rw [Nat.cast_sub (by omega : 1 ≤ p), Nat.cast_one]
      have hden1 : (0 : ℚ) < (p : ℚ) * ((p : ℚ) - 1) := by nlinarith
      have hden2 : (0 : ℚ) < ((p : ℚ) - 1) ^ 2 - 1 := by nlinarith
      have hsq : ((p : ℚ) - 1) ^ 2 / (((p : ℚ) - 1) ^ 2 - 1) =
          1 + 1 / (((p : ℚ) - 1) ^ 2 - 1) := by
        field_simp
        ring
      rw [hsq]
      gcongr
      nlinarith
  have h2 : ∏ p ∈ S, (((p - 1 : ℕ) : ℚ) ^ 2 / (((p - 1 : ℕ) : ℚ) ^ 2 - 1)) =
      ∏ m ∈ S.image (fun x : ℕ => x - 1), ((m : ℚ) ^ 2 / ((m : ℚ) ^ 2 - 1)) := by
    symm
    apply Finset.prod_image
    intro a ha b hb hab
    dsimp only at hab
    have := hS a ha; have := hS b hb; omega
  have h3 : ∏ m ∈ S.image (fun x : ℕ => x - 1), ((m : ℚ) ^ 2 / ((m : ℚ) ^ 2 - 1)) ≤
      ∏ m ∈ Finset.Icc 4 (N + 4), ((m : ℚ) ^ 2 / ((m : ℚ) ^ 2 - 1)) := by
    rw [← Finset.prod_sdiff hsub]
    apply le_mul_of_one_le_left
    · apply Finset.prod_nonneg
      intro m hm
      have hm4 : (4 : ℚ) ≤ (m : ℚ) := by exact_mod_cast (Finset.mem_Icc.mp (hsub hm)).1
      have : (0 : ℚ) < (m : ℚ) ^ 2 - 1 := by nlinarith
      positivity
    · apply Finset.one_le_prod
      intro m hm
      have hm4 : (4 : ℚ) ≤ (m : ℚ) := by exact_mod_cast (Finset.mem_Icc.mp (Finset.mem_sdiff.mp hm).1).1
      have hden : (0 : ℚ) < (m : ℚ) ^ 2 - 1 := by nlinarith
      rw [le_div_iff₀ hden]; nlinarith
  have h4 : (4 / 3 : ℚ) * ((N + 4 : ℚ) / (N + 5 : ℚ)) < 4 / 3 := by
    have hpos : (0 : ℚ) < (N : ℚ) + 5 := by positivity
    have hlt : ((N : ℚ) + 4) / ((N : ℚ) + 5) < 1 := by rw [div_lt_one hpos]; linarith
    linarith
  calc ∏ p ∈ S, (1 + 1 / ((p : ℚ) * ((p : ℚ) - 1)))
      ≤ ∏ m ∈ Finset.Icc 4 (N + 4), ((m : ℚ) ^ 2 / ((m : ℚ) ^ 2 - 1)) := h1.trans (h2 ▸ h3)
    _ = (4 / 3 : ℚ) * ((N + 4 : ℚ) / (N + 5 : ℚ)) := telescoping_prod N
    _ < 4 / 3 := h4

end OMA.P_oeis_a054979_R1_H2_R1_H2

theorem OMA.solution : OMA.R_oeis_a054979_R1_H2_R1.H2 := by
  intro k ⟨hk_pos, hsig⟩
  by_contra hnot_even
  have hk_odd : Odd k := Nat.not_even_iff_odd.mp hnot_even
  have hk_ne : k ≠ 0 := hk_pos.ne'
  have hpf_odd : ∀ p ∈ k.primeFactors, Odd p := fun p hp => by
    have hpr := Nat.prime_of_mem_primeFactors hp
    have hd := Nat.dvd_of_mem_primeFactors hp
    rcases hpr.eq_two_or_odd with rfl | hodd
    · exact absurd (even_iff_two_dvd.mpr hd) hnot_even
    · exact Nat.odd_iff.mpr hodd
  have hpf_ge3 : ∀ p ∈ k.primeFactors, 3 ≤ p := fun p hp => by
    have hpr := Nat.prime_of_mem_primeFactors hp
    have hodd := hpf_odd p hp
    have := hpr.two_le
    obtain ⟨m, hm⟩ := hodd
    omega
  -- No factor is divisible by 4, and at most one factor is even.
  have hnot4 : ∀ p ∈ k.primeFactors, ¬ 4 ∣ OMA.P_oeis_a054979_R1_H2_R1_H2.factor p (k.factorization p) := by
    intro p hp h4
    have hd : OMA.P_oeis_a054979_R1_H2_R1_H2.factor p (k.factorization p) ∣ OMA.S_oeis_a054979.sigmaE k :=
      Finset.dvd_prod_of_mem _ hp
    have h4k : 4 ∣ 2 * k := hsig ▸ h4.trans hd
    obtain ⟨m, hm⟩ := hk_odd
    omega
  have hex_even : ∃ q ∈ k.primeFactors,
      Even (OMA.P_oeis_a054979_R1_H2_R1_H2.factor q (k.factorization q)) := by
    by_contra hall
    push Not at hall
    have hodd_prod : Odd (OMA.S_oeis_a054979.sigmaE k) := by
      unfold OMA.S_oeis_a054979.sigmaE
      exact Finset.prod_induction _ Odd (fun _ _ ha hb => ha.mul hb) odd_one
        (fun p hp => Nat.not_even_iff_odd.mp (hall p hp))
    rw [hsig] at hodd_prod
    obtain ⟨m, hm⟩ := hodd_prod
    omega
  obtain ⟨q, hq_mem, hq_even⟩ := hex_even
  have huniq_odd : ∀ p ∈ k.primeFactors, p ≠ q →
      Odd (OMA.P_oeis_a054979_R1_H2_R1_H2.factor p (k.factorization p)) := by
    intro p hp hpq
    by_contra hne
    have hpe : Even (OMA.P_oeis_a054979_R1_H2_R1_H2.factor p (k.factorization p)) :=
      Nat.not_odd_iff_even.mp hne
    have hpair : OMA.P_oeis_a054979_R1_H2_R1_H2.factor p (k.factorization p) *
        OMA.P_oeis_a054979_R1_H2_R1_H2.factor q (k.factorization q) ∣
        OMA.S_oeis_a054979.sigmaE k := by
      have hsub : ({p, q} : Finset ℕ) ⊆ k.primeFactors := by
        intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> assumption
      have hd := Finset.prod_dvd_prod_of_subset _ _ (fun r => OMA.P_oeis_a054979_R1_H2_R1_H2.factor r (k.factorization r)) hsub
      rwa [Finset.prod_pair hpq] at hd
    have h4mul : 4 ∣ OMA.P_oeis_a054979_R1_H2_R1_H2.factor p (k.factorization p) *
        OMA.P_oeis_a054979_R1_H2_R1_H2.factor q (k.factorization q) := by
      obtain ⟨a, ha⟩ := even_iff_two_dvd.mp hpe
      obtain ⟨b, hb⟩ := even_iff_two_dvd.mp hq_even
      exact ⟨a * b, by rw [ha, hb]; ring⟩
    have h4k : 4 ∣ 2 * k := hsig ▸ h4mul.trans hpair
    obtain ⟨m, hm⟩ := hk_odd
    omega
  -- For every p ∈ k.primeFactors with p ≠ q, factor p (e_p) / p^{e_p} < 1 + 1/(p*(p-1)).
  have hbound_other : ∀ p ∈ k.primeFactors, p ≠ q →
      ((OMA.P_oeis_a054979_R1_H2_R1_H2.factor p (k.factorization p) : ℚ) /
        (p : ℚ) ^ (k.factorization p)) < 1 + 1 / ((p : ℚ) * ((p : ℚ) - 1)) := by
    intro p hp hpq
    have hodd := huniq_odd p hp hpq
    have hge3 := hpf_ge3 p hp
    have ha_pos : 1 ≤ k.factorization p :=
      Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp (Nat.support_factorization _ ▸ hp))
    have hmod := OMA.P_oeis_a054979_R1_H2_R1_H2.factor_mod_two (a := k.factorization p) (hpf_odd p hp)
    have hcard_odd : (k.factorization p).divisors.card % 2 = 1 := by
      obtain ⟨m, hm⟩ := hodd; omega
    by_cases ha1 : k.factorization p = 1
    · rw [ha1]
      unfold OMA.P_oeis_a054979_R1_H2_R1_H2.factor
      simp only [Nat.divisors_one, Finset.sum_singleton, pow_one]
      have hpq0 : (p : ℚ) ≠ 0 := by positivity
      rw [div_self hpq0]
      have hp3q : (3 : ℚ) ≤ (p : ℚ) := by exact_mod_cast hge3
      have hp1 : (0 : ℚ) < (p : ℚ) - 1 := by linarith
      have : (0 : ℚ) < 1 / ((p : ℚ) * ((p : ℚ) - 1)) := by positivity
      linarith
    · have ha_ne2 : k.factorization p ≠ 2 := by
        intro h2; rw [h2] at hcard_odd; revert hcard_odd; decide
      have ha_ge3 : 3 ≤ k.factorization p := by omega
      exact OMA.P_oeis_a054979_R1_H2_R1_H2.factor_le_of_ge_three (by omega) ha_ge3
  -- Ratio σ_e(k) / k = 2 in ℚ
  have hratio_eq : ∏ p ∈ k.primeFactors,
      ((OMA.P_oeis_a054979_R1_H2_R1_H2.factor p (k.factorization p) : ℚ) /
        (p : ℚ) ^ (k.factorization p)) = 2 := by
    rw [Finset.prod_div_distrib]
    have hnum : (∏ p ∈ k.primeFactors, (OMA.P_oeis_a054979_R1_H2_R1_H2.factor p (k.factorization p) : ℚ)) =
        (OMA.S_oeis_a054979.sigmaE k : ℚ) := by
      unfold OMA.S_oeis_a054979.sigmaE OMA.P_oeis_a054979_R1_H2_R1_H2.factor
      push_cast; rfl
    have hden : (∏ p ∈ k.primeFactors, (p : ℚ) ^ (k.factorization p)) = (k : ℚ) := by
      have hkprod := Nat.prod_primeFactors_pow_factorization hk_ne
      exact_mod_cast hkprod.symm
    rw [hnum, hden, hsig]
    have hk0 : (k : ℚ) ≠ 0 := by positivity
    push_cast
    field_simp
  -- Split off 3 and q from k.primeFactors, bound remaining primes ≥ 5 by 4/3.
  let T : Finset ℕ := (k.primeFactors.erase 3).erase q
  have hT_ge5 : ∀ p ∈ T, 5 ≤ p := by
    intro p hp
    have hp1 : p ∈ k.primeFactors := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hp)
    have hp3 : p ≠ 3 := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hp)
    have hge3 := hpf_ge3 p hp1
    have hodd := hpf_odd p hp1
    obtain ⟨m, hm⟩ := hodd
    omega
  have hT_bound : ∏ p ∈ T,
      ((OMA.P_oeis_a054979_R1_H2_R1_H2.factor p (k.factorization p) : ℚ) /
        (p : ℚ) ^ (k.factorization p)) < 4 / 3 := by
    calc ∏ p ∈ T, ((OMA.P_oeis_a054979_R1_H2_R1_H2.factor p (k.factorization p) : ℚ) /
            (p : ℚ) ^ (k.factorization p))
        ≤ ∏ p ∈ T, (1 + 1 / ((p : ℚ) * ((p : ℚ) - 1))) := by
          apply Finset.prod_le_prod
          · intro p _; positivity
          · intro p hp
            exact le_of_lt (hbound_other p (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hp))
              (Finset.ne_of_mem_erase hp))
      _ < 4 / 3 := OMA.P_oeis_a054979_R1_H2_R1_H2.prod_tail_lt_four_thirds T hT_ge5
  have hT_nonneg : 0 ≤ ∏ p ∈ T,
      ((OMA.P_oeis_a054979_R1_H2_R1_H2.factor p (k.factorization p) : ℚ) /
        (p : ℚ) ^ (k.factorization p)) := Finset.prod_nonneg (fun _ _ => by positivity)
  by_cases hq3 : q = 3
  · subst hq3
    -- At q = 3, e_3 cannot be 1 (odd) or 2 (factor 3 2 = 12 divisible by 4), so e_3 ≥ 3 → < 7/6.
    have he3_ge3 : 3 ≤ k.factorization 3 := by
      have h1 : 1 ≤ k.factorization 3 :=
        Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp (Nat.support_factorization _ ▸ hq_mem))
      have hne1 : k.factorization 3 ≠ 1 := by
        intro h; rw [h] at hq_even
        unfold OMA.P_oeis_a054979_R1_H2_R1_H2.factor at hq_even
        revert hq_even; decide
      have hne2 : k.factorization 3 ≠ 2 := by
        intro h; have h4 := hnot4 3 hq_mem; rw [h] at h4
        unfold OMA.P_oeis_a054979_R1_H2_R1_H2.factor at h4
        exact h4 (by decide)
      omega
    have h3_lt : ((OMA.P_oeis_a054979_R1_H2_R1_H2.factor 3 (k.factorization 3) : ℚ) /
        (3 : ℚ) ^ (k.factorization 3)) < 7 / 6 := by
      have h := OMA.P_oeis_a054979_R1_H2_R1_H2.factor_le_of_ge_three (p := 3) (by decide) he3_ge3
      norm_num at h ⊢; linarith
    have hTeq : T = k.primeFactors.erase 3 := by simp [T]
    have hsplit : ∏ p ∈ k.primeFactors,
        ((OMA.P_oeis_a054979_R1_H2_R1_H2.factor p (k.factorization p) : ℚ) /
          (p : ℚ) ^ (k.factorization p)) =
        ((OMA.P_oeis_a054979_R1_H2_R1_H2.factor 3 (k.factorization 3) : ℚ) /
          (3 : ℚ) ^ (k.factorization 3)) *
        ∏ p ∈ T, ((OMA.P_oeis_a054979_R1_H2_R1_H2.factor p (k.factorization p) : ℚ) /
          (p : ℚ) ^ (k.factorization p)) := by
      rw [hTeq]
      exact (Finset.mul_prod_erase k.primeFactors
        (fun p => (OMA.P_oeis_a054979_R1_H2_R1_H2.factor p (k.factorization p) : ℚ) /
          (p : ℚ) ^ (k.factorization p)) hq_mem).symm
    rw [hsplit] at hratio_eq
    have h3_nonneg : 0 ≤ ((OMA.P_oeis_a054979_R1_H2_R1_H2.factor 3 (k.factorization 3) : ℚ) /
        (3 : ℚ) ^ (k.factorization 3)) := by positivity
    nlinarith
  · -- q ≥ 5: factor q ≤ 5/4; if 3 ∈ k.primeFactors then factor 3 < 7/6; tail < 4/3.
    have hq5 : 5 ≤ q := by
      have := hpf_ge3 q hq_mem; have := hpf_odd q hq_mem; obtain ⟨m, hm⟩ := this; omega
    have hq_lt : ((OMA.P_oeis_a054979_R1_H2_R1_H2.factor q (k.factorization q) : ℚ) /
        (q : ℚ) ^ (k.factorization q)) < 5 / 4 := by
      have ha1 : 1 ≤ k.factorization q :=
        Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp (Nat.support_factorization _ ▸ hq_mem))
      have h := OMA.P_oeis_a054979_R1_H2_R1_H2.factor_le_of_ge_one (p := q) (by omega) ha1
      have hq5' : (5 : ℚ) ≤ (q : ℚ) := by exact_mod_cast hq5
      have : 1 / ((q : ℚ) - 1) ≤ 1 / 4 := by
        rw [one_div_le_one_div (by linarith) (by norm_num)]; linarith
      linarith
    have hq_nonneg : 0 ≤ ((OMA.P_oeis_a054979_R1_H2_R1_H2.factor q (k.factorization q) : ℚ) /
        (q : ℚ) ^ (k.factorization q)) := by positivity
    by_cases h3mem : 3 ∈ k.primeFactors
    · have h3_lt : ((OMA.P_oeis_a054979_R1_H2_R1_H2.factor 3 (k.factorization 3) : ℚ) /
          (3 : ℚ) ^ (k.factorization 3)) < 7 / 6 := by
        have h := hbound_other 3 h3mem (Ne.symm hq3)
        norm_num at h ⊢; linarith
      have h3_nonneg : 0 ≤ ((OMA.P_oeis_a054979_R1_H2_R1_H2.factor 3 (k.factorization 3) : ℚ) /
          (3 : ℚ) ^ (k.factorization 3)) := by positivity
      have hq_in : q ∈ k.primeFactors.erase 3 := Finset.mem_erase.mpr ⟨hq3, hq_mem⟩
      have hsplit : ∏ p ∈ k.primeFactors,
          ((OMA.P_oeis_a054979_R1_H2_R1_H2.factor p (k.factorization p) : ℚ) /
            (p : ℚ) ^ (k.factorization p)) =
          ((OMA.P_oeis_a054979_R1_H2_R1_H2.factor 3 (k.factorization 3) : ℚ) /
            (3 : ℚ) ^ (k.factorization 3)) *
          (((OMA.P_oeis_a054979_R1_H2_R1_H2.factor q (k.factorization q) : ℚ) /
            (q : ℚ) ^ (k.factorization q)) *
          ∏ p ∈ T, ((OMA.P_oeis_a054979_R1_H2_R1_H2.factor p (k.factorization p) : ℚ) /
            (p : ℚ) ^ (k.factorization p))) := by
        let g : ℕ → ℚ := fun p =>
          (OMA.P_oeis_a054979_R1_H2_R1_H2.factor p (k.factorization p) : ℚ) /
            (p : ℚ) ^ (k.factorization p)
        change ∏ p ∈ k.primeFactors, g p = g 3 * (g q * ∏ p ∈ T, g p)
        rw [← Finset.mul_prod_erase k.primeFactors g h3mem,
          ← Finset.mul_prod_erase (k.primeFactors.erase 3) g hq_in]
      rw [hsplit] at hratio_eq
      have hqt_lt : ((OMA.P_oeis_a054979_R1_H2_R1_H2.factor q (k.factorization q) : ℚ) /
            (q : ℚ) ^ (k.factorization q)) *
          ∏ p ∈ T, ((OMA.P_oeis_a054979_R1_H2_R1_H2.factor p (k.factorization p) : ℚ) /
            (p : ℚ) ^ (k.factorization p)) < 5 / 3 := by nlinarith
      nlinarith
    · have hTeq : T = k.primeFactors.erase q := by
        simp [T, Finset.erase_eq_of_notMem h3mem]
      have hsplit : ∏ p ∈ k.primeFactors,
          ((OMA.P_oeis_a054979_R1_H2_R1_H2.factor p (k.factorization p) : ℚ) /
            (p : ℚ) ^ (k.factorization p)) =
          ((OMA.P_oeis_a054979_R1_H2_R1_H2.factor q (k.factorization q) : ℚ) /
            (q : ℚ) ^ (k.factorization q)) *
          ∏ p ∈ T, ((OMA.P_oeis_a054979_R1_H2_R1_H2.factor p (k.factorization p) : ℚ) /
            (p : ℚ) ^ (k.factorization p)) := by
        rw [hTeq]
        exact (Finset.mul_prod_erase k.primeFactors
          (fun p => (OMA.P_oeis_a054979_R1_H2_R1_H2.factor p (k.factorization p) : ℚ) /
            (p : ℚ) ^ (k.factorization p)) hq_mem).symm
      rw [hsplit] at hratio_eq
      nlinarith
