import OMAReductions.R_Erdos1052_erdos_1052_R4_H2_R1_H2_R1_H1_R2

/-!
# Proof of Erdos1052.erdos_1052.R4.H2.R1.H2.R1.H1.R2.H1

Zsigmondy primitive prime divisor of `1 + q ^ e` for odd primes `q` and odd `e ≥ 3`,
using `Polynomial.cyclotomic (2 * e) ℤ`.
-/

open Polynomial

private lemma odd_le_two_pow_totient : ∀ n : ℕ, 1 ≤ n → Odd n → n ≤ 2 ^ n.totient := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn1 hodd
    by_cases h1 : n = 1
    · subst h1; norm_num
    let p := n.minFac
    have hp : p.Prime := Nat.minFac_prime (by omega)
    have hpdvd : p ∣ n := Nat.minFac_dvd n
    have hp_odd : Odd p := hodd.of_dvd_nat hpdvd
    have hp3 : 3 ≤ p := by
      have hp2 := hp.two_le
      rcases hp_odd with ⟨t, ht⟩
      omega
    let k := n.factorization p
    have hk1 : 1 ≤ k := hp.factorization_pos_of_dvd (by omega) hpdvd
    have hpk_dvd : p ^ k ∣ n := Nat.ordProj_dvd n p
    let m := n / p ^ k
    have hmul : p ^ k * m = n := Nat.mul_div_cancel' hpk_dvd
    have hcop : Nat.Coprime (p ^ k) m :=
      (Nat.coprime_ordCompl hp (by omega : n ≠ 0)).pow_left k
    have htot : n.totient = (p ^ k).totient * m.totient := by
      rw [← hmul, Nat.totient_mul hcop]
    have hpk_tot : (p ^ k).totient = (p - 1) * p ^ (k - 1) := by
      rw [Nat.totient_prime_pow hp (by omega), mul_comm]
    have hpk_le : p ^ k ≤ 2 ^ (p ^ k).totient := by
      rw [hpk_tot]
      have hbase : ∀ x : ℕ, 3 ≤ x → x ≤ 2 ^ (x - 1) := by
        intro x hx
        induction x with
        | zero => omega
        | succ y ihy =>
          by_cases hy : y < 3
          · interval_cases y <;> norm_num
          · have h1 := ihy (by omega)
            have hsub : y + 1 - 1 = (y - 1) + 1 := by omega
            rw [hsub, pow_succ]
            omega
      have hind : ∀ j : ℕ, 1 ≤ j → p ^ j ≤ 2 ^ ((p - 1) * p ^ (j - 1)) := by
        intro j hj
        induction j with
        | zero => omega
        | succ j ihj =>
          by_cases hj0 : j = 0
          · subst hj0; simpa using hbase p hp3
          · have hprev := ihj (by omega)
            have hsub : j + 1 - 1 = (j - 1) + 1 := by omega
            rw [hsub, pow_succ p (j - 1), ← mul_assoc, pow_mul]
            calc p ^ (j + 1) ≤ (p ^ j) ^ p := by
                  rw [← pow_mul]
                  exact Nat.pow_le_pow_right (by omega) (by have hj1 : 1 ≤ j := Nat.pos_of_ne_zero hj0; nlinarith)
              _ ≤ (2 ^ ((p - 1) * p ^ (j - 1))) ^ p := Nat.pow_le_pow_left hprev p
      exact hind k hk1
    by_cases hm1 : m = 1
    · have hnpk : n = p ^ k := by rw [← hmul, hm1, mul_one]
      rw [hnpk]
      exact hpk_le
    · have hm_pos : 1 ≤ m := by
        rcases Nat.eq_zero_or_pos m with hm0 | hmp
        · rw [hm0, mul_zero] at hmul; omega
        · omega
      have hm_lt : m < n := by
        have hpk_gt1 : 1 < p ^ k := one_lt_pow₀ (by omega) (by omega)
        calc m = 1 * m := (one_mul m).symm
          _ < p ^ k * m := Nat.mul_lt_mul_of_pos_right hpk_gt1 (by omega)
          _ = n := hmul
      have hm_odd : Odd m := hodd.of_dvd_nat ⟨p ^ k, by linarith⟩
      have hm_le : m ≤ 2 ^ m.totient := ih m hm_lt hm_pos hm_odd
      have htot_pk_ge2 : 2 ≤ (p ^ k).totient := by
        rw [hpk_tot]
        have h1 : 1 ≤ p ^ (k - 1) := Nat.one_le_pow _ _ (by omega)
        have h2 : 2 ≤ p - 1 := by omega
        exact (by omega : 2 ≤ 2 * 1).trans (Nat.mul_le_mul h2 h1)
      have htot_m_ge2 : 2 ≤ m.totient := by
        have h3 : 3 ≤ m := by rcases hm_odd with ⟨u, hu⟩; omega
        rw [Nat.totient_eq_card_coprime]
        have hsub : ({1, m - 1} : Finset ℕ) ⊆ (Finset.range m).filter m.Coprime := by
          intro x hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl
          · exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), Nat.coprime_one_right m⟩
          · refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩
            have hcop' : Nat.Coprime ((m - 1) + 1) (m - 1) :=
              Nat.coprime_self_add_left.mpr (Nat.coprime_one_left _)
            rwa [Nat.sub_add_cancel (by omega)] at hcop'
        have h2 : ({1, m - 1} : Finset ℕ).card = 2 := Finset.card_pair (by omega)
        exact h2 ▸ Finset.card_le_card hsub
      have hadd_le_mul : (p ^ k).totient + m.totient ≤ (p ^ k).totient * m.totient := by
        nlinarith
      calc n = p ^ k * m := hmul.symm
        _ ≤ 2 ^ (p ^ k).totient * 2 ^ m.totient := Nat.mul_le_mul hpk_le hm_le
        _ = 2 ^ ((p ^ k).totient + m.totient) := (pow_add 2 _ _).symm
        _ ≤ 2 ^ ((p ^ k).totient * m.totient) := Nat.pow_le_pow_right (by norm_num) hadd_le_mul
        _ = 2 ^ n.totient := by rw [htot]

private lemma geom_sum_not_dvd_sq {r A : ℕ} (hr : r.Prime) (hr2 : r ≠ 2) (hA : r ∣ A - 1)
    (hA1 : 1 ≤ A) : ¬ r ^ 2 ∣ ∑ j ∈ Finset.range r, A ^ j := by
  obtain ⟨u, hu⟩ := hA
  have hAeq : A = 1 + r * u := by omega
  have hterm : ∀ j : ℕ, A ^ j ≡ 1 + j * (r * u) [MOD r ^ 2] := by
    intro j
    induction j with
    | zero => simp [Nat.ModEq]
    | succ j ih =>
      rw [pow_succ]
      have h1 : A ^ j * A ≡ (1 + j * (r * u)) * (1 + r * u) [MOD r ^ 2] := by
        rw [← hAeq]; exact ih.mul_right A
      have h2 : (1 + j * (r * u)) * (1 + r * u) =
          1 + (j + 1) * (r * u) + r ^ 2 * (j * u ^ 2) := by ring
      rw [h2] at h1
      have h3 : 1 + (j + 1) * (r * u) + r ^ 2 * (j * u ^ 2) ≡ 1 + (j + 1) * (r * u) [MOD r ^ 2] := by
        rw [Nat.ModEq, Nat.add_mul_mod_self_left]
      exact h1.trans h3
  have hsum : ∑ j ∈ Finset.range r, A ^ j ≡ ∑ j ∈ Finset.range r, (1 + j * (r * u)) [MOD r ^ 2] := by
    have : ∀ s : Finset ℕ, ∑ j ∈ s, A ^ j ≡ ∑ j ∈ s, (1 + j * (r * u)) [MOD r ^ 2] := by
      intro s
      induction s using Finset.cons_induction with
      | empty => simp [Nat.ModEq]
      | cons a s ha ihs =>
        rw [Finset.sum_cons, Finset.sum_cons]
        exact (hterm a).add ihs
    exact this (Finset.range r)
  have hrhs : ∑ j ∈ Finset.range r, (1 + j * (r * u)) =
      r + (r * u) * (∑ j ∈ Finset.range r, j) := by
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one,
      ← Finset.sum_mul, mul_comm (∑ j ∈ Finset.range r, j) (r * u)]
  have htri : ∑ j ∈ Finset.range r, j = r * (r - 1) / 2 := Finset.sum_range_id r
  have h2dvd : 2 ∣ r - 1 := by
    have hrodd := hr.odd_of_ne_two hr2
    rcases hrodd with ⟨t, ht⟩
    exact ⟨t, by omega⟩
  obtain ⟨t, ht⟩ := h2dvd
  have htri' : ∑ j ∈ Finset.range r, j = r * t := by
    rw [htri, ht, show r * (2 * t) = 2 * (r * t) by ring, Nat.mul_div_cancel_left _ (by norm_num)]
  rw [hrhs, htri'] at hsum
  have hsq : r + (r * u) * (r * t) = r + r ^ 2 * (u * t) := by ring
  rw [hsq] at hsum
  intro hdvd
  have hmod0 : (∑ j ∈ Finset.range r, A ^ j) % r ^ 2 = 0 := Nat.mod_eq_zero_of_dvd hdvd
  have hmodr : (r + r ^ 2 * (u * t)) % r ^ 2 = r := by
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt]
    have hr2' : 2 ≤ r := hr.two_le
    nlinarith
  have hEq : (∑ j ∈ Finset.range r, A ^ j) % r ^ 2 = (r + r ^ 2 * (u * t)) % r ^ 2 := hsum
  rw [hmod0, hmodr] at hEq
  have := hr.pos
  omega

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R4_H2_R1_H2_R1_H1_R2.H1 := by
  intro q e hq hq2 he he_odd
  let n := 2 * e
  have hn_pos : 0 < n := by omega
  have hn_gt1 : 1 < n := by omega
  have hq3 : 3 ≤ q := by
    have := hq.two_le
    omega
  have hq_ne1 : q ≠ 1 := by omega
  let M : ℕ := ((cyclotomic n ℤ).eval (q : ℤ)).natAbs
  -- Step 1: M ∣ 1 + q ^ e and M ∣ q ^ n - 1.
  have hM_dvd_plus : M ∣ 1 + q ^ e := by
    have hprod2e : ∏ d ∈ n.divisors, cyclotomic d ℤ = X ^ n - 1 :=
      prod_cyclotomic_eq_X_pow_sub_one hn_pos ℤ
    have hprode : ∏ d ∈ e.divisors, cyclotomic d ℤ = X ^ e - 1 :=
      prod_cyclotomic_eq_X_pow_sub_one (by omega) ℤ
    have hsub : e.divisors ⊆ n.divisors := Nat.divisors_subset_of_dvd hn_pos.ne' ⟨2, by omega⟩
    have hsplit : (∏ d ∈ e.divisors, cyclotomic d ℤ) *
        (∏ d ∈ n.divisors \ e.divisors, cyclotomic d ℤ) =
        ∏ d ∈ n.divisors, cyclotomic d ℤ := by
      rw [mul_comm, Finset.prod_sdiff hsub]
    have hfactor : (X ^ e - 1 : ℤ[X]) * (X ^ e + 1) = X ^ n - 1 := by
      dsimp only [n]; rw [two_mul, pow_add]; ring
    have hne : (X ^ e - 1 : ℤ[X]) ≠ 0 := by
      intro h
      have := congrArg (eval 0) h
      simp [zero_pow (by omega : e ≠ 0)] at this
    have heq_sdiff : ∏ d ∈ n.divisors \ e.divisors, cyclotomic d ℤ = X ^ e + 1 := by
      rw [hprode, hprod2e, ← hfactor] at hsplit
      exact mul_left_cancel₀ hne hsplit
    have hmem : n ∈ n.divisors \ e.divisors := by
      rw [Finset.mem_sdiff, Nat.mem_divisors, Nat.mem_divisors]
      refine ⟨⟨dvd_rfl, hn_pos.ne'⟩, fun h => ?_⟩
      have := Nat.le_of_dvd (by omega) h.1
      omega
    have hdvd_poly : cyclotomic n ℤ ∣ X ^ e + 1 := by
      rw [← heq_sdiff]
      exact Finset.dvd_prod_of_mem _ hmem
    have hdvd_int : (cyclotomic n ℤ).eval (q : ℤ) ∣ (q : ℤ) ^ e + 1 := by
      rcases hdvd_poly with ⟨g, hg⟩
      refine ⟨g.eval (q : ℤ), ?_⟩
      have := congrArg (eval (q : ℤ)) hg
      simpa using this
    have hnat := Int.natAbs_dvd_natAbs.mpr hdvd_int
    have hrhs : ((q : ℤ) ^ e + 1).natAbs = 1 + q ^ e := by
      have : (q : ℤ) ^ e + 1 = ((1 + q ^ e : ℕ) : ℤ) := by push_cast; ring
      rw [this, Int.natAbs_natCast]
    rwa [hrhs] at hnat
  have hM_dvd_pow : M ∣ q ^ n - 1 := by
    have hfactor : q ^ n - 1 = (q ^ e - 1) * (1 + q ^ e) := by
      have hqe1 : 1 ≤ q ^ e := Nat.one_le_pow _ _ hq.pos
      zify [Nat.one_le_pow n q hq.pos, hqe1]
      dsimp only [n]
      rw [two_mul, pow_add]
      ring
    rw [hfactor]
    exact dvd_mul_of_dvd_right hM_dvd_plus _
  -- Step 2: M > e (since totient (2 * e) = totient e and 2 ^ totient e ≥ e).
  have hM_gt_e : e < M := by
    have h1 := sub_one_pow_totient_lt_natAbs_cyclotomic_eval hn_gt1 hq_ne1
    have hcop2e : Nat.Coprime 2 e := Nat.prime_two.coprime_iff_not_dvd.mpr (by
      rcases he_odd with ⟨t, ht⟩; omega)
    have htot_eq : n.totient = e.totient := by
      dsimp only [n]
      rw [Nat.totient_mul hcop2e, Nat.totient_two, one_mul]
    rw [htot_eq] at h1
    have h2 : 2 ^ e.totient ≤ (q - 1) ^ e.totient := Nat.pow_le_pow_left (by omega) _
    exact (odd_le_two_pow_totient e (by omega) he_odd).trans_lt (h2.trans_lt h1)
  have hM_ne0 : M ≠ 0 := by omega
  -- Step 3: Key cyclotomic divisibility into geometric sum for any proper divisor m ∣ n.
  have hM_dvd_geom : ∀ m : ℕ, m ∣ n → m < n →
      M ∣ ∑ j ∈ Finset.range (n / m), q ^ (m * j) := by
    intro m hmn hmlt
    have hm_pos : 0 < m := Nat.pos_of_dvd_of_pos hmn hn_pos
    have hprod_n : ∏ d ∈ n.divisors, cyclotomic d ℤ = X ^ n - 1 :=
      prod_cyclotomic_eq_X_pow_sub_one hn_pos ℤ
    have hprod_m : ∏ d ∈ m.divisors, cyclotomic d ℤ = X ^ m - 1 :=
      prod_cyclotomic_eq_X_pow_sub_one hm_pos ℤ
    have hsub : m.divisors ⊆ n.divisors := Nat.divisors_subset_of_dvd hn_pos.ne' hmn
    have hsplit : (X ^ m - 1 : ℤ[X]) * (∏ d ∈ n.divisors \ m.divisors, cyclotomic d ℤ) =
        X ^ n - 1 := by
      rw [← hprod_m, mul_comm, Finset.prod_sdiff hsub, hprod_n]
    have hgeom : (X ^ m - 1 : ℤ[X]) * (∑ j ∈ Finset.range (n / m), (X : ℤ[X]) ^ (m * j)) =
        X ^ n - 1 := by
      have hmul_eq : m * (n / m) = n := Nat.mul_div_cancel' hmn
      have hgs := geom_sum_mul ((X : ℤ[X]) ^ m) (n / m)
      have hpow : ∀ j, ((X : ℤ[X]) ^ m) ^ j = (X : ℤ[X]) ^ (m * j) := fun j => (pow_mul _ _ _).symm
      simp_rw [hpow] at hgs
      rw [hmul_eq] at hgs
      rw [mul_comm, hgs]
    have hne : (X ^ m - 1 : ℤ[X]) ≠ 0 := by
      intro h
      have := congrArg (eval 0) h
      simp [zero_pow hm_pos.ne'] at this
    have heq_sdiff : ∏ d ∈ n.divisors \ m.divisors, cyclotomic d ℤ =
        ∑ j ∈ Finset.range (n / m), (X : ℤ[X]) ^ (m * j) :=
      mul_left_cancel₀ hne (hsplit.trans hgeom.symm)
    have hmem : n ∈ n.divisors \ m.divisors := by
      rw [Finset.mem_sdiff, Nat.mem_divisors, Nat.mem_divisors]
      refine ⟨⟨dvd_rfl, hn_pos.ne'⟩, fun h => ?_⟩
      have := Nat.le_of_dvd hm_pos h.1
      omega
    have hdvd_poly : cyclotomic n ℤ ∣ ∑ j ∈ Finset.range (n / m), (X : ℤ[X]) ^ (m * j) := by
      rw [← heq_sdiff]
      exact Finset.dvd_prod_of_mem _ hmem
    have hdvd_int : (cyclotomic n ℤ).eval (q : ℤ) ∣
        ∑ j ∈ Finset.range (n / m), (q : ℤ) ^ (m * j) := by
      rcases hdvd_poly with ⟨g, hg⟩
      refine ⟨g.eval (q : ℤ), ?_⟩
      have := congrArg (eval (q : ℤ)) hg
      simpa [eval_finset_sum] using this
    have hnat := Int.natAbs_dvd_natAbs.mpr hdvd_int
    have hrhs : (∑ j ∈ Finset.range (n / m), (q : ℤ) ^ (m * j)).natAbs =
        ∑ j ∈ Finset.range (n / m), q ^ (m * j) := by
      have : ∑ j ∈ Finset.range (n / m), (q : ℤ) ^ (m * j) =
          ((∑ j ∈ Finset.range (n / m), q ^ (m * j) : ℕ) : ℤ) := by push_cast; rfl
      rw [this, Int.natAbs_natCast]
    rwa [hrhs] at hnat
  -- Step 4: Every non-primitive prime r ∣ M satisfies r ∣ e, r is largest prime of n, r ^ 2 ∤ M.
  have hnonprim : ∀ r : ℕ, r.Prime → r ∣ M → orderOf (q : ZMod r) < n →
      r ∣ e ∧ (∀ ℓ : ℕ, ℓ.Prime → ℓ ∣ n → ℓ ≠ r → ℓ < r) ∧ ¬ r ^ 2 ∣ M := by
    intro r hr hrM hord_lt
    haveI : Fact r.Prime := ⟨hr⟩
    have hr_pow : r ∣ q ^ n - 1 := hrM.trans hM_dvd_pow
    have hqZ_pow : (q : ZMod r) ^ n = 1 := by
      have h0 : ((q ^ n - 1 : ℕ) : ZMod r) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hr_pow
      rw [Nat.cast_sub (Nat.one_le_pow n q hq.pos), Nat.cast_pow, Nat.cast_one] at h0
      exact sub_eq_zero.mp h0
    have hqZ_ne0 : (q : ZMod r) ≠ 0 := by
      intro h0
      rw [h0, zero_pow hn_pos.ne'] at hqZ_pow
      exact zero_ne_one hqZ_pow
    let d := orderOf (q : ZMod r)
    have hd_pos : 0 < d := orderOf_pos_iff.mpr (isUnit_iff_ne_zero.mpr hqZ_ne0).isOfFinOrder
    have hd_dvd_n : d ∣ n := orderOf_dvd_of_pow_eq_one hqZ_pow
    have hdiv_step : ∀ m : ℕ, m ∣ n → d ∣ m → m < n → r ∣ n / m := by
      intro m hmn hdm hmlt
      have hr_geom : r ∣ ∑ j ∈ Finset.range (n / m), q ^ (m * j) := hrM.trans (hM_dvd_geom m hmn hmlt)
      have h0 : ((∑ j ∈ Finset.range (n / m), q ^ (m * j) : ℕ) : ZMod r) = 0 :=
        (ZMod.natCast_eq_zero_iff _ _).mpr hr_geom
      have hqm1 : (q : ZMod r) ^ m = 1 := by
        rcases hdm with ⟨t, rfl⟩
        rw [pow_mul, pow_orderOf_eq_one, one_pow]
      have hsum1 : ((∑ j ∈ Finset.range (n / m), q ^ (m * j) : ℕ) : ZMod r) = ((n / m : ℕ) : ZMod r) := by
        push_cast
        have hterm : ∀ j ∈ Finset.range (n / m), (q : ZMod r) ^ (m * j) = 1 := by
          intro j _; rw [pow_mul, hqm1, one_pow]
        rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
      rw [hsum1] at h0
      exact (ZMod.natCast_eq_zero_iff _ _).mp h0
    have hr_dvd_nd : r ∣ n / d := hdiv_step d hd_dvd_n dvd_rfl hord_lt
    have hr_dvd_n : r ∣ n := hr_dvd_nd.trans (Nat.div_dvd_of_dvd hd_dvd_n)
    have hlt_other : ∀ ℓ : ℕ, ℓ.Prime → ℓ ∣ n → ℓ ≠ r → ℓ < r := by
      intro ℓ hℓ hℓn hℓne
      have hnot_d : ¬ d ∣ n / ℓ := by
        intro hdiv
        have hmlt : n / ℓ < n := Nat.div_lt_self hn_pos hℓ.one_lt
        have hr_dvd_q := hdiv_step (n / ℓ) (Nat.div_dvd_of_dvd hℓn) hdiv hmlt
        have hq' : n / (n / ℓ) = ℓ := Nat.div_div_self hℓn hn_pos.ne'
        rw [hq'] at hr_dvd_q
        exact hℓne ((Nat.prime_dvd_prime_iff_eq hr hℓ).mp hr_dvd_q).symm
      have hℓ_dvd_d : ℓ ∣ d := by
        by_contra hℓnd
        have hcop_ℓd : Nat.Coprime ℓ d := (hℓ.coprime_iff_not_dvd).mpr hℓnd
        have hmul_dvd : d * ℓ ∣ n := by
          rw [mul_comm]
          exact hcop_ℓd.mul_dvd_of_dvd_of_dvd hℓn hd_dvd_n
        rcases hmul_dvd with ⟨c, hc⟩
        apply hnot_d
        refine ⟨c, ?_⟩
        have hℓpos := hℓ.pos
        rw [hc, show d * ℓ * c = ℓ * (d * c) by ring, Nat.mul_div_cancel_left _ hℓpos]
      have hd_dvd_rm1 : d ∣ r - 1 := by
        have hflt : (q : ZMod r) ^ (r - 1) = 1 := ZMod.pow_card_sub_one_eq_one hqZ_ne0
        exact orderOf_dvd_of_pow_eq_one hflt
      have hℓ_le : ℓ ≤ r - 1 := Nat.le_of_dvd (by have := hr.two_le; omega) (hℓ_dvd_d.trans hd_dvd_rm1)
      omega
    have hr_ne2 : r ≠ 2 := by
      intro hr2; subst hr2
      let p₀ := e.minFac
      have hp₀ : p₀.Prime := Nat.minFac_prime (by omega)
      have hp₀e : p₀ ∣ e := Nat.minFac_dvd e
      have hp₀_odd : Odd p₀ := he_odd.of_dvd_nat hp₀e
      have hp₀_ne2 : p₀ ≠ 2 := by rcases hp₀_odd with ⟨t, ht⟩; omega
      have hlt := hlt_other p₀ hp₀ (hp₀e.trans ⟨2, by omega⟩) hp₀_ne2
      have := hp₀.two_le
      omega
    have hr_dvd_e : r ∣ e := by
      have hcop : Nat.Coprime r 2 := (Nat.coprime_primes hr Nat.prime_two).mpr hr_ne2
      exact hcop.dvd_of_dvd_mul_left hr_dvd_n
    have hnot_sq : ¬ r ^ 2 ∣ M := by
      intro hsqM
      let m := n / r
      have hmn : m ∣ n := Nat.div_dvd_of_dvd hr_dvd_n
      have hmlt : m < n := Nat.div_lt_self hn_pos hr.one_lt
      have hq' : n / m = r := Nat.div_div_self hr_dvd_n hn_pos.ne'
      have hsq_geom : r ^ 2 ∣ ∑ j ∈ Finset.range r, (q ^ m) ^ j := by
        have h1 := hsqM.trans (hM_dvd_geom m hmn hmlt)
        rw [hq'] at h1
        simpa only [pow_mul] using h1
      have hdm : d ∣ m := by
        rcases hr_dvd_nd with ⟨t, ht⟩
        refine ⟨t, ?_⟩
        have hmul_eq : d * (r * t) = n := by rw [← ht, Nat.mul_div_cancel' hd_dvd_n]
        have hrpos := hr.pos
        dsimp only [m]
        rw [← hmul_eq, show d * (r * t) = r * (d * t) by ring, Nat.mul_div_cancel_left _ hrpos]
      have hqm1 : r ∣ q ^ m - 1 := by
        have hZ : (q : ZMod r) ^ m = 1 := by
          rcases hdm with ⟨t, ht⟩
          rw [ht, pow_mul, pow_orderOf_eq_one, one_pow]
        have hZ0 : ((q ^ m - 1 : ℕ) : ZMod r) = 0 := by
          rw [Nat.cast_sub (Nat.one_le_pow m q hq.pos), Nat.cast_pow, Nat.cast_one, hZ, sub_self]
        exact (ZMod.natCast_eq_zero_iff _ _).mp hZ0
      exact geom_sum_not_dvd_sq hr hr_ne2 hqm1 (Nat.one_le_pow m q hq.pos) hsq_geom
    exact ⟨hr_dvd_e, hlt_other, hnot_sq⟩
  -- Step 5: M must have a primitive prime divisor r.
  by_contra hno
  push_neg at hno
  have hall_lt : ∀ r ∈ M.primeFactors, orderOf (q : ZMod r) < n := by
    intro r hrM_mem
    have hr := Nat.prime_of_mem_primeFactors hrM_mem
    have hrM := Nat.dvd_of_mem_primeFactors hrM_mem
    haveI : Fact r.Prime := ⟨hr⟩
    have hr_pow : r ∣ q ^ n - 1 := hrM.trans hM_dvd_pow
    have hqZ_pow : (q : ZMod r) ^ n = 1 := by
      have h0 : ((q ^ n - 1 : ℕ) : ZMod r) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hr_pow
      rw [Nat.cast_sub (Nat.one_le_pow n q hq.pos), Nat.cast_pow, Nat.cast_one] at h0
      exact sub_eq_zero.mp h0
    have hd_dvd : orderOf (q : ZMod r) ∣ n := orderOf_dvd_of_pow_eq_one hqZ_pow
    have hd_le : orderOf (q : ZMod r) ≤ n := Nat.le_of_dvd hn_pos hd_dvd
    by_cases heq : orderOf (q : ZMod r) = n
    · exfalso
      have hr2 : r ≠ 2 := by
        intro h2; subst h2
        have h1 : (q : ZMod 2) = 1 := by
          have hqodd := hq.odd_of_ne_two hq2
          have hqmod : q % 2 = 1 := Nat.odd_iff.mp hqodd
          have hmod : (q : ZMod 2) = ((q % 2 : ℕ) : ZMod 2) := (ZMod.natCast_mod q 2).symm
          rw [hmod, hqmod, Nat.cast_one]
        rw [h1, orderOf_one] at heq
        omega
      obtain ⟨k, hkpos, hklt, hkdvd⟩ := hno r hr hr2 (hrM.trans hM_dvd_plus)
      have hqk1 : (q : ZMod r) ^ k = 1 := by
        have h0 : ((q ^ k - 1 : ℕ) : ZMod r) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hkdvd
        rw [Nat.cast_sub (Nat.one_le_pow k q hq.pos), Nat.cast_pow, Nat.cast_one] at h0
        exact sub_eq_zero.mp h0
      have hd_le_k : orderOf (q : ZMod r) ≤ k :=
        Nat.le_of_dvd hkpos (orderOf_dvd_of_pow_eq_one hqk1)
      omega
    · omega
  have hcard_le1 : M.primeFactors.card ≤ 1 := by
    rw [Finset.card_le_one]
    intro r₁ hr₁ r₂ hr₂
    by_contra hne
    have h1 := hnonprim r₁ (Nat.prime_of_mem_primeFactors hr₁) (Nat.dvd_of_mem_primeFactors hr₁) (hall_lt r₁ hr₁)
    have h2 := hnonprim r₂ (Nat.prime_of_mem_primeFactors hr₂) (Nat.dvd_of_mem_primeFactors hr₂) (hall_lt r₂ hr₂)
    have hlt12 : r₂ < r₁ := h1.2.1 r₂ (Nat.prime_of_mem_primeFactors hr₂) (h2.1.trans ⟨2, by omega⟩) (Ne.symm hne)
    have hlt21 : r₁ < r₂ := h2.2.1 r₁ (Nat.prime_of_mem_primeFactors hr₁) (h1.1.trans ⟨2, by omega⟩) hne
    omega
  have hM_le_e : M ≤ e := by
    have hfac := Nat.prod_primeFactors_pow_factorization hM_ne0
    by_cases hemp : M.primeFactors = ∅
    · rw [hemp, Finset.prod_empty] at hfac
      rw [hfac]; omega
    · obtain ⟨r, hr⟩ := Finset.card_eq_one.mp
        (le_antisymm hcard_le1 (Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hemp)))
      have hr_mem : r ∈ M.primeFactors := by rw [hr]; simp
      have hinfo := hnonprim r (Nat.prime_of_mem_primeFactors hr_mem)
        (Nat.dvd_of_mem_primeFactors hr_mem) (hall_lt r hr_mem)
      have hfac_le1 : M.factorization r ≤ 1 := by
        by_contra hgt
        push_neg at hgt
        have hsq : r ^ 2 ∣ M :=
          ((Nat.prime_of_mem_primeFactors hr_mem).pow_dvd_iff_le_factorization hM_ne0).mpr (by omega)
        exact hinfo.2.2 hsq
      have hMeq : M = r ^ M.factorization r := by
        rw [hr, Finset.prod_singleton] at hfac; exact hfac
      have hM_le_r : M ≤ r := by
        rw [hMeq]
        exact (Nat.pow_le_pow_right (Nat.prime_of_mem_primeFactors hr_mem).pos hfac_le1).trans (by simp)
      exact hM_le_r.trans (Nat.le_of_dvd (by omega) hinfo.1)
  exact absurd hM_le_e (not_le.mpr hM_gt_e)
