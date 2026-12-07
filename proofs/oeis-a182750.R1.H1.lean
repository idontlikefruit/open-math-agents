import OMAReductions.R_oeis_a182750_R1

-- Step oeis-a182750.R1.H1: hypothesis H1 of reduction oeis-a182750.R1
-- Credit: @YevhenDiachenko0
-- Proof: n = 2^a * P^e * v with P the largest prime factor (odd), v odd and coprime to P.
-- S(w) = prod of p^(p^k - 1) over p^k exactly dividing w has w divisors and w^2 | S(w).
-- a >= 2: B = 2^(2^(a-2) P - 1) * P^(2 P^(e-1) - 1) * S(v);  a = 1, e >= 2:
-- B = 2^(P-1) * P^(P^(e-1) - 1) * S(v);  a = e = 1, v = q w with q | w: B = 2^(P-1) * P^(q-1) * S(w).
-- In each case B <= 2^X with 2X <= 3(n-1), so B^2 <= 8^(n-1) <= 10^(n-1).
-- Credit: the idea of moving the largest prime P into the exponent of 2 and a repeated prime into
-- the exponent of P follows the desk PLAN note #934106 by @follperson; the Lean proof is written independently.

namespace OMA.A182750H1

lemma card_pp {p : ℕ} (hp : p.Prime) (k : ℕ) : (p ^ k).divisors.card = k + 1 := by
  rw [Nat.divisors_prime_pow hp, Finset.card_map, Finset.card_range]

lemma two_mul_succ_le_three_pow (k : ℕ) : 2 * k + 1 ≤ 3 ^ k := by
  induction k with
  | zero => norm_num
  | succ k ih => rw [pow_succ]; omega

/-- For odd `v` whose prime factors are at most `M`: a number with exactly `v` divisors,
divisible by `v * v`, whose prime factors divide `v`, and at most `M ^ (v - 1)`.
(Take `∏ p ^ (p ^ k - 1)` over the prime powers `p ^ k` exactly dividing `v`.) -/
lemma odd_core (M : ℕ) : ∀ v : ℕ, Odd v → (∀ p, p.Prime → p ∣ v → p ≤ M) →
    ∃ S : ℕ, 0 < S ∧ S.divisors.card = v ∧ v * v ∣ S ∧ (∀ p, p.Prime → p ∣ S → p ∣ v) ∧
      S ≤ M ^ (v - 1) := by
  intro v
  induction v using Nat.recOnPosPrimePosCoprime with
  | prime_pow p k hp hk =>
    intro hodd hM
    have hp2 : p ≠ 2 := by
      rintro rfl
      exact (Nat.not_even_iff_odd.2 hodd) ((Nat.even_pow' hk.ne').2 even_two)
    have hp3 : 3 ≤ p := by have := hp.two_le; omega
    have hpk : 3 ^ k ≤ p ^ k := Nat.pow_le_pow_left hp3 k
    have h3 := two_mul_succ_le_three_pow k
    refine ⟨p ^ (p ^ k - 1), by positivity, ?_, ?_, ?_, ?_⟩
    · rw [card_pp hp]; omega
    · rw [← pow_add]; exact pow_dvd_pow p (by omega)
    · intro q hq hqd
      have := (Nat.prime_dvd_prime_iff_eq hq hp).1 (hq.dvd_of_dvd_pow hqd)
      subst this
      exact dvd_pow_self q hk.ne'
    · exact Nat.pow_le_pow_left (hM p hp (dvd_pow_self p hk.ne')) _
  | zero => intro h; exact absurd h (by decide)
  | one =>
    intro _ _
    refine ⟨1, one_pos, by simp, by simp, fun p hp h => ?_, by simp⟩
    exact absurd (Nat.le_of_dvd one_pos h) (by have := hp.two_le; omega)
  | coprime a b ha hb hab iha ihb =>
    intro hodd hM
    have hoa : Odd a := (Nat.odd_mul.1 hodd).1
    have hob : Odd b := (Nat.odd_mul.1 hodd).2
    obtain ⟨Sa, hSa0, hSad, hSav, hSap, hSab⟩ :=
      iha hoa (fun p hp h => hM p hp (dvd_mul_of_dvd_left h b))
    obtain ⟨Sb, hSb0, hSbd, hSbv, hSbp, hSbb⟩ :=
      ihb hob (fun p hp h => hM p hp (dvd_mul_of_dvd_right h a))
    have hcop : Sa.Coprime Sb := by
      apply Nat.coprime_of_dvd
      intro k hk hka hkb
      have h1 := Nat.dvd_gcd (hSap k hk hka) (hSbp k hk hkb)
      rw [hab] at h1
      exact hk.one_lt.ne' (Nat.dvd_one.1 h1)
    obtain ⟨q, hq, hqa⟩ := Nat.exists_prime_and_dvd (show a ≠ 1 by omega)
    have hM1 : 1 ≤ M := le_trans hq.one_lt.le (hM q hq (dvd_mul_of_dvd_left hqa b))
    refine ⟨Sa * Sb, by positivity, ?_, ?_, ?_, ?_⟩
    · rw [hcop.card_divisors_mul, hSad, hSbd]
    · have e : a * b * (a * b) = a * a * (b * b) := by ring
      rw [e]
      exact mul_dvd_mul hSav hSbv
    · intro k hk hkd
      rcases (Nat.Prime.dvd_mul hk).1 hkd with h | h
      · exact dvd_mul_of_dvd_left (hSap k hk h) b
      · exact dvd_mul_of_dvd_right (hSbp k hk h) a
    · have hle : a - 1 + (b - 1) ≤ a * b - 1 := by
        have : a + b ≤ a * b + 1 := by nlinarith
        omega
      calc Sa * Sb ≤ M ^ (a - 1) * M ^ (b - 1) := Nat.mul_le_mul hSab hSbb
        _ = M ^ (a - 1 + (b - 1)) := by rw [pow_add]
        _ ≤ M ^ (a * b - 1) := Nat.pow_le_pow_right hM1 hle

/-- Assembling the base `B = 2 ^ x * P ^ y * S`. -/
lemma assemble {n a e v x y K S T : ℕ} (hP : (K + 1).Prime) (hP2 : K + 1 ≠ 2)
    (hn : n = 2 ^ a * ((K + 1) ^ e * v))
    (hS0 : 0 < S) (hS2 : ¬ 2 ∣ S) (hSP : ¬ (K + 1) ∣ S) (hax : a ≤ x) (hey : e ≤ y)
    (hvS : v ∣ S) (hcard : (x + 1) * (y + 1) * S.divisors.card * 2 = n)
    (hST : S ≤ (K + 1) ^ T) (hsize : 2 * (x + K * (y + T)) + 3 ≤ 3 * n) :
    ∃ B : ℕ, 0 < B ∧ n ∣ B ∧ B.divisors.card * 2 = n ∧ B * B ≤ 10 ^ (n - 1) := by
  have hcop2P : Nat.Coprime (2 ^ x) ((K + 1) ^ y) :=
    Nat.Coprime.pow _ _ ((Nat.coprime_primes Nat.prime_two hP).2 (Ne.symm hP2))
  have hcop2S : Nat.Coprime (2 ^ x) S :=
    Nat.Coprime.pow_left _ ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).2 hS2)
  have hcopPS : Nat.Coprime ((K + 1) ^ y) S :=
    Nat.Coprime.pow_left _ ((Nat.Prime.coprime_iff_not_dvd hP).2 hSP)
  have hcop : Nat.Coprime (2 ^ x * (K + 1) ^ y) S := Nat.coprime_mul_iff_left.2 ⟨hcop2S, hcopPS⟩
  refine ⟨2 ^ x * (K + 1) ^ y * S, by positivity, ?_, ?_, ?_⟩
  · rw [hn, ← mul_assoc]
    exact mul_dvd_mul (mul_dvd_mul (pow_dvd_pow 2 hax) (pow_dvd_pow (K + 1) hey)) hvS
  · rw [hcop.card_divisors_mul, hcop2P.card_divisors_mul, card_pp Nat.prime_two, card_pp hP]
    exact hcard
  · have hPK : K + 1 ≤ 2 ^ K := @Nat.lt_two_pow_self K
    have hB : 2 ^ x * (K + 1) ^ y * S ≤ 2 ^ (x + K * (y + T)) := by
      calc 2 ^ x * (K + 1) ^ y * S ≤ 2 ^ x * (K + 1) ^ y * (K + 1) ^ T :=
            Nat.mul_le_mul_left _ hST
        _ = 2 ^ x * (K + 1) ^ (y + T) := by rw [mul_assoc, ← pow_add]
        _ ≤ 2 ^ x * (2 ^ K) ^ (y + T) :=
            Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hPK _)
        _ = 2 ^ (x + K * (y + T)) := by rw [← pow_mul, ← pow_add]
    have hs' : 2 * (x + K * (y + T)) ≤ 3 * (n - 1) := by omega
    calc 2 ^ x * (K + 1) ^ y * S * (2 ^ x * (K + 1) ^ y * S)
        ≤ 2 ^ (x + K * (y + T)) * 2 ^ (x + K * (y + T)) := Nat.mul_le_mul hB hB
      _ = 2 ^ (2 * (x + K * (y + T))) := by rw [← pow_add, two_mul]
      _ ≤ 2 ^ (3 * (n - 1)) := Nat.pow_le_pow_right (by norm_num) hs'
      _ = 8 ^ (n - 1) := by rw [pow_mul]; norm_num
      _ ≤ 10 ^ (n - 1) := Nat.pow_le_pow_left (by norm_num) _

end OMA.A182750H1

open OMA.A182750H1 in
theorem OMA.solution : OMA.R_oeis_a182750_R1.H1 := by
  intro n hn heven hsq _h4 hpow
  have hn0 : n ≠ 0 := hn.ne'
  -- n = 2 ^ a * n1 with n1 odd
  have h1 := Nat.ordProj_mul_ordCompl_eq_self n 2
  have h2 := Nat.coprime_ordCompl Nat.prime_two hn0
  have h3 : 1 ≤ n.factorization 2 :=
    (Nat.Prime.dvd_iff_one_le_factorization Nat.prime_two hn0).1 (even_iff_two_dvd.1 heven)
  generalize n.factorization 2 = a at h1 h2 h3
  generalize n / 2 ^ a = n1 at h1 h2
  have hn1odd : ¬ 2 ∣ n1 := (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).1 h2
  have hn10 : n1 ≠ 0 := by rintro rfl; rw [mul_zero] at h1; exact hn0 h1.symm
  have hn11 : n1 ≠ 1 := by rintro rfl; exact hpow ⟨a, by rw [← h1, mul_one]⟩
  -- P = the largest prime factor of n1 (odd)
  have hne : n1.primeFactors.Nonempty := by
    obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd hn11
    exact ⟨p, Nat.mem_primeFactors.2 ⟨hp, hpd, hn10⟩⟩
  have hPmem := Finset.max'_mem _ hne
  have hPmax : ∀ p, p.Prime → p ∣ n1 → p ≤ n1.primeFactors.max' hne := fun p hp hpd =>
    Finset.le_max' _ p (Nat.mem_primeFactors.2 ⟨hp, hpd, hn10⟩)
  generalize n1.primeFactors.max' hne = P at hPmem hPmax
  obtain ⟨hP, hPd, -⟩ := Nat.mem_primeFactors.1 hPmem
  have hP2 : P ≠ 2 := by rintro rfl; exact hn1odd hPd
  have hP3 : 3 ≤ P := by have := hP.two_le; omega
  -- n1 = P ^ e * v with v coprime to P
  have g1 := Nat.ordProj_mul_ordCompl_eq_self n1 P
  have g2 := Nat.coprime_ordCompl hP hn10
  have g3 : 1 ≤ n1.factorization P := (Nat.Prime.dvd_iff_one_le_factorization hP hn10).1 hPd
  generalize n1.factorization P = e at g1 g2 g3
  generalize n1 / P ^ e = v at g1 g2
  have hvP : ¬ P ∣ v := (Nat.Prime.coprime_iff_not_dvd hP).1 g2
  have hvn1 : v ∣ n1 := ⟨P ^ e, by rw [← g1, mul_comm]⟩
  have hv2 : ¬ 2 ∣ v := fun h => hn1odd (dvd_trans h hvn1)
  have hvodd : Odd v := Nat.odd_iff.2 (by omega)
  have hvM : ∀ p, p.Prime → p ∣ v → p ≤ P := fun p hp h => hPmax p hp (dvd_trans h hvn1)
  have hnv : n = 2 ^ a * (P ^ e * v) := by rw [← h1, ← g1]
  have core : ∀ w, w ∣ v → ∃ S : ℕ, 0 < S ∧ S.divisors.card = w ∧ w * w ∣ S ∧ ¬ 2 ∣ S ∧
      ¬ P ∣ S ∧ S ≤ P ^ (w - 1) := by
    intro w hw
    have hwodd : Odd w := hvodd.of_dvd_nat hw
    obtain ⟨S, h0, hd, hdv, hp, hb⟩ :=
      odd_core P w hwodd (fun p hp h => hvM p hp (dvd_trans h hw))
    exact ⟨S, h0, hd, hdv, fun h => hv2 (dvd_trans (hp 2 Nat.prime_two h) hw),
      fun h => hvP (dvd_trans (hp P hP h) hw), hb⟩
  have hv0 : 1 ≤ v := by
    rcases Nat.eq_zero_or_pos v with h | h
    · subst h; exact absurd (dvd_zero 2) hv2
    · exact h
  obtain ⟨K, rfl⟩ : ∃ K, P = K + 1 := ⟨P - 1, by omega⟩
  clear h1 h2 g1 g2 hPmem hPmax hPd hvn1 hn1odd hn10 hn11 hne
  subst hnv
  rcases Nat.lt_or_ge a 2 with ha2 | ha2
  · obtain rfl : a = 1 := by omega
    rcases Nat.lt_or_ge e 2 with he2 | he2
    · -- n = 2 * P * v, v not squarefree
      obtain rfl : e = 1 := by omega
      have hq : ∃ q, q.Prime ∧ q * q ∣ v := by
        by_contra hcon
        push Not at hcon
        apply hsq
        rw [Nat.squarefree_iff_prime_squarefree]
        intro x hx hxx
        by_cases hx2 : x = 2
        · subst hx2
          have : 2 ∣ (K + 1) ^ 1 * v := by
            have h4 : 2 * 2 ∣ 2 * ((K + 1) ^ 1 * v) := by simpa using hxx
            exact Nat.dvd_of_mul_dvd_mul_left (by norm_num) h4
          rw [pow_one] at this
          rcases (Nat.Prime.dvd_mul Nat.prime_two).1 this with h | h
          · exact hP2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hP).1 h).symm
          · exact hv2 h
        by_cases hxP : x = K + 1
        · subst hxP
          have h4 : (K + 1) * (K + 1) ∣ (K + 1) * (2 * v) := by
            have e : 2 ^ 1 * ((K + 1) ^ 1 * v) = (K + 1) * (2 * v) := by ring
            rw [← e]; exact hxx
          have h5 := Nat.dvd_of_mul_dvd_mul_left hP.pos h4
          rcases (Nat.Prime.dvd_mul hP).1 h5 with h | h
          · exact hP2 ((Nat.prime_dvd_prime_iff_eq hP Nat.prime_two).1 h)
          · exact hvP h
        have hx2' : Nat.Coprime x 2 := (Nat.coprime_primes hx Nat.prime_two).2 hx2
        have hxP' : Nat.Coprime x (K + 1) := (Nat.coprime_primes hx hP).2 hxP
        have hc : Nat.Coprime (x * x) (2 * (K + 1)) :=
          Nat.coprime_mul_iff_left.2 ⟨Nat.coprime_mul_iff_right.2 ⟨hx2', hxP'⟩,
            Nat.coprime_mul_iff_right.2 ⟨hx2', hxP'⟩⟩
        apply hcon x hx
        have e : 2 ^ 1 * ((K + 1) ^ 1 * v) = 2 * (K + 1) * v := by ring
        rw [e] at hxx
        exact hc.dvd_of_dvd_mul_left hxx
      obtain ⟨q, hq, hqq⟩ := hq
      obtain ⟨w, rfl⟩ : q ∣ v := dvd_trans (dvd_mul_right q q) hqq
      have hqw : q ∣ w := Nat.dvd_of_mul_dvd_mul_left hq.pos hqq
      have hw0 : 1 ≤ w := by
        rcases Nat.eq_zero_or_pos w with h | h
        · subst h; simp at hv0
        · exact h
      obtain ⟨S, hS0, hSd, hSw, hS2, hSP, hSb⟩ := core w (dvd_mul_left w q)
      have hq2 := hq.two_le
      apply assemble (x := K) (y := q - 1) (T := w - 1) hP hP2 rfl hS0 hS2 hSP
      · omega
      · omega
      · exact dvd_trans (Nat.mul_dvd_mul_right hqw w) hSw
      · rw [hSd, Nat.sub_add_cancel (by omega : 1 ≤ q)]; ring
      · exact hSb
      · obtain ⟨q', rfl⟩ : ∃ q', q = q' + 1 := ⟨q - 1, by omega⟩
        obtain ⟨w', rfl⟩ : ∃ w', w = w' + 1 := ⟨w - 1, by omega⟩
        simp only [Nat.add_sub_cancel]
        ring_nf
        nlinarith [Nat.zero_le (K * q' * w'), Nat.zero_le (K * q'), Nat.zero_le (K * w'),
          Nat.zero_le (q' * w')]
    · -- n = 2 * P ^ (f + 2) * v
      obtain ⟨f, rfl⟩ : ∃ f, e = f + 2 := ⟨e - 2, by omega⟩
      obtain ⟨S, hS0, hSd, hSv, hS2, hSP, hSb⟩ := core v dvd_rfl
      have hQ3 : 3 ^ (f + 1) ≤ (K + 1) ^ (f + 1) := Nat.pow_le_pow_left hP3 _
      have hQ := two_mul_succ_le_three_pow (f + 1)
      apply assemble (x := K) (y := (K + 1) ^ (f + 1) - 1) (T := v - 1) hP hP2 rfl hS0 hS2 hSP
      · omega
      · omega
      · exact dvd_trans (dvd_mul_left v v) hSv
      · rw [hSd, Nat.sub_add_cancel (by omega : 1 ≤ (K + 1) ^ (f + 1))]; ring
      · exact hSb
      · have hQ1 : 1 ≤ (K + 1) ^ (f + 1) := by omega
        have e : (K + 1) ^ (f + 2) = (K + 1) * (K + 1) ^ (f + 1) := by ring
        rw [e]
        generalize (K + 1) ^ (f + 1) = Q at hQ1 ⊢
        obtain ⟨Q', rfl⟩ : ∃ Q', Q = Q' + 1 := ⟨Q - 1, by omega⟩
        obtain ⟨v', rfl⟩ : ∃ v', v = v' + 1 := ⟨v - 1, by omega⟩
        simp only [Nat.add_sub_cancel]
        ring_nf
        nlinarith [Nat.zero_le (K * Q' * v'), Nat.zero_le (K * Q'), Nat.zero_le (K * v'),
          Nat.zero_le (Q' * v')]
  · -- n = 2 ^ (c + 2) * P ^ (f + 1) * v
    obtain ⟨c, rfl⟩ : ∃ c, a = c + 2 := ⟨a - 2, by omega⟩
    obtain ⟨f, rfl⟩ : ∃ f, e = f + 1 := ⟨e - 1, by omega⟩
    obtain ⟨S, hS0, hSd, hSv, hS2, hSP, hSb⟩ := core v dvd_rfl
    have hA : c + 1 ≤ 2 ^ c := @Nat.lt_two_pow_self c
    have hQ3 : 3 ^ f ≤ (K + 1) ^ f := Nat.pow_le_pow_left hP3 _
    have hQ := two_mul_succ_le_three_pow f
    have hAP : 2 ^ c * 3 ≤ 2 ^ c * (K + 1) := Nat.mul_le_mul_left _ hP3
    apply assemble (x := 2 ^ c * (K + 1) - 1) (y := 2 * (K + 1) ^ f - 1) (T := v - 1)
      hP hP2 rfl hS0 hS2 hSP
    · omega
    · omega
    · exact dvd_trans (dvd_mul_left v v) hSv
    · rw [hSd, Nat.sub_add_cancel (by omega : 1 ≤ 2 ^ c * (K + 1)),
        Nat.sub_add_cancel (by omega : 1 ≤ 2 * (K + 1) ^ f)]
      ring
    · exact hSb
    · have e1 : 2 ^ (c + 2) = 4 * 2 ^ c := by ring
      have e2 : (K + 1) ^ (f + 1) = (K + 1) * (K + 1) ^ f := by ring
      rw [e1, e2]
      have hA1 : 1 ≤ 2 ^ c := by omega
      have hQ1 : 1 ≤ (K + 1) ^ f := by omega
      generalize 2 ^ c = A at hA1 ⊢
      generalize (K + 1) ^ f = Q at hQ1 ⊢
      obtain ⟨A', rfl⟩ : ∃ A', A = A' + 1 := ⟨A - 1, by omega⟩
      obtain ⟨Q', rfl⟩ : ∃ Q', Q = Q' + 1 := ⟨Q - 1, by omega⟩
      obtain ⟨v', rfl⟩ : ∃ v', v = v' + 1 := ⟨v - 1, by omega⟩
      have ex : (A' + 1) * (K + 1) - 1 = A' * K + A' + K := by
        have : (A' + 1) * (K + 1) = A' * K + A' + K + 1 := by ring
        omega
      have ey : 2 * (Q' + 1) - 1 = 2 * Q' + 1 := by omega
      rw [ex, ey]
      simp only [Nat.add_sub_cancel]
      ring_nf
      omega
