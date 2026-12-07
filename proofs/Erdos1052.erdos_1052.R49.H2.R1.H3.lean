import OMAReductions.R_Erdos1052_erdos_1052_R49_H2_R1
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Data.Finset.Max
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Rat.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
Exclusion of the exceptional prime 167772161 in the single repeated odd-prime case.
The phantom-prime exclusion is due to M. Hargrave (Theorem 5.7, Zenodo 24713536).
This file formalizes it using an explicit finite search, a uniform bound for all
remaining simple primes, and a kernel-checked compositeness certificate.
-/

-- Product formula and simple-prime closure lemmas adapted from @adammcarter,
-- in canonical reductions Erdos1052.erdos_1052.R1.H2.R1.H1.R1 and
-- Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1 (Apache-2.0).
namespace OMA.W95

theorem mem_udiv {n d : ℕ} :
    d ∈ Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors ↔ d ∣ n ∧ n ≠ 0 ∧ d.Coprime (n / d) := by
  simp [and_assoc]

theorem self_mem_udiv {n : ℕ} (hn : n ≠ 0) :
    n ∈ Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors := by
  rw [mem_udiv, Nat.div_self (Nat.pos_of_ne_zero hn)]
  exact ⟨dvd_rfl, hn, Nat.coprime_one_right n⟩

theorem proper_eq_erase (n : ℕ) :
    Erdos1052.properUnitaryDivisors n = (Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors).erase n := by
  ext d
  simp only [Erdos1052.properUnitaryDivisors, Finset.mem_filter, Finset.mem_Ico, Finset.mem_erase,
    Nat.mem_divisors]
  constructor
  · rintro ⟨⟨h1, h2⟩, hd, hc⟩
    exact ⟨h2.ne, ⟨hd, by omega⟩, hc⟩
  · rintro ⟨hne, ⟨hd, hn⟩, hc⟩
    have hd0 : d ≠ 0 := by rintro rfl; exact hn (zero_dvd_iff.mp hd)
    exact ⟨⟨Nat.pos_of_ne_zero hd0,
      lt_of_le_of_ne (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hd) hne⟩, hd, hc⟩

theorem sum_udiv_eq_sum_proper_add {n : ℕ} (hn : n ≠ 0) :
    ∑ d ∈ Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors, d =
      (∑ i ∈ Erdos1052.properUnitaryDivisors n, i) + n := by
  rw [proper_eq_erase, Finset.sum_erase_add _ _ (self_mem_udiv hn)]

theorem sum_udiv_of_isUnitaryPerfect {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) :
    0 < n ∧ ∑ d ∈ Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors, d = 2 * n := by
  obtain ⟨hs, hpos⟩ := h
  refine ⟨hpos, ?_⟩
  rw [sum_udiv_eq_sum_proper_add hpos.ne', hs]
  ring

theorem factorization_of_mem_udiv {n d : ℕ}
    (h : d ∈ Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors) (p : ℕ) :
    d.factorization p = if p ∈ d.primeFactors then n.factorization p else 0 := by
  obtain ⟨hd, hn, hc⟩ := mem_udiv.mp h
  have hd0 : d ≠ 0 := by rintro rfl; exact hn (zero_dvd_iff.mp hd)
  have hq : n / d ≠ 0 :=
    (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hd) (Nat.pos_of_ne_zero hd0)).ne'
  have hmul : n = d * (n / d) := (Nat.mul_div_cancel' hd).symm
  split_ifs with hp
  · have hpp := Nat.prime_of_mem_primeFactors hp
    have hpd := Nat.dvd_of_mem_primeFactors hp
    have hnd : ¬ p ∣ n / d := by
      intro h'
      have := Nat.dvd_gcd hpd h'
      rw [hc.gcd_eq_one] at this
      exact hpp.not_dvd_one this
    conv_rhs => rw [hmul]
    rw [Nat.factorization_mul hd0 hq, Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd hnd, add_zero]
  · by_contra h'
    exact hp (Nat.support_factorization d ▸ Finsupp.mem_support_iff.mpr h')

theorem ppart_ne_zero {n : ℕ} {S : Finset ℕ} (hS : S ⊆ n.primeFactors) :
    ∏ p ∈ S, p ^ n.factorization p ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun _p hp =>
    pow_ne_zero _ (Nat.prime_of_mem_primeFactors (hS hp)).ne_zero

theorem factorization_ppart {n : ℕ} {S : Finset ℕ} (hS : S ⊆ n.primeFactors) (q : ℕ) :
    (∏ p ∈ S, p ^ n.factorization p).factorization q = if q ∈ S then n.factorization q else 0 := by
  rw [Nat.factorization_prod (fun p hp =>
    pow_ne_zero _ (Nat.prime_of_mem_primeFactors (hS hp)).ne_zero), Finsupp.finsetSum_apply]
  rw [Finset.sum_congr rfl (fun p hp => by
    rw [(Nat.prime_of_mem_primeFactors (hS hp)).factorization_pow, Finsupp.single_apply])]
  exact Finset.sum_ite_eq' S q _

theorem primeFactors_ppart {n : ℕ} {S : Finset ℕ} (hS : S ⊆ n.primeFactors) :
    (∏ p ∈ S, p ^ n.factorization p).primeFactors = S := by
  ext q
  rw [← Nat.support_factorization, Finsupp.mem_support_iff, factorization_ppart hS]
  split_ifs with h
  · simp only [h, iff_true]
    exact Finsupp.mem_support_iff.mp (by rw [Nat.support_factorization]; exact hS h)
  · simp [h]

theorem ppart_mem_udiv {n : ℕ} (hn : n ≠ 0) {S : Finset ℕ} (hS : S ⊆ n.primeFactors) :
    (∏ p ∈ S, p ^ n.factorization p) ∈ Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors := by
  have h0 := ppart_ne_zero hS
  have hdvd : (∏ p ∈ S, p ^ n.factorization p) ∣ n := by
    rw [← Nat.factorization_le_iff_dvd h0 hn]
    intro q
    rw [factorization_ppart hS]
    split_ifs <;> simp
  refine mem_udiv.mpr ⟨hdvd, hn, Nat.coprime_of_dvd fun p hp h1 h2 => ?_⟩
  have hq : n / (∏ p ∈ S, p ^ n.factorization p) ≠ 0 :=
    (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hdvd) (Nat.pos_of_ne_zero h0)).ne'
  have e1 := (hp.dvd_iff_one_le_factorization h0).mp h1
  have e2 := (hp.dvd_iff_one_le_factorization hq).mp h2
  rw [factorization_ppart hS] at e1
  rw [Nat.factorization_div hdvd, Finsupp.tsub_apply, factorization_ppart hS] at e2
  split_ifs at e1 e2 <;> omega

theorem eq_ppart_of_mem_udiv {n d : ℕ}
    (h : d ∈ Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors) :
    d = ∏ p ∈ d.primeFactors, p ^ n.factorization p := by
  obtain ⟨hd, hn, -⟩ := mem_udiv.mp h
  have hd0 : d ≠ 0 := by rintro rfl; exact hn (zero_dvd_iff.mp hd)
  have hsub := Nat.primeFactors_mono hd hn
  exact Nat.eq_of_factorization_eq hd0 (ppart_ne_zero hsub) fun q => by
    rw [factorization_of_mem_udiv h, factorization_ppart hsub]

theorem sum_udiv_eq_prod {n : ℕ} (hn : n ≠ 0) :
    ∑ d ∈ Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors, d =
      ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) := by
  rw [Finset.prod_one_add]
  exact Finset.sum_nbij' (fun d => d.primeFactors) (fun S => ∏ p ∈ S, p ^ n.factorization p)
    (fun d hd => Finset.mem_powerset.mpr (Nat.primeFactors_mono (mem_udiv.mp hd).1 hn))
    (fun S hS => ppart_mem_udiv hn (Finset.mem_powerset.mp hS))
    (fun d hd => (eq_ppart_of_mem_udiv hd).symm)
    (fun S hS => primeFactors_ppart (Finset.mem_powerset.mp hS))
    (fun d hd => eq_ppart_of_mem_udiv hd)

theorem prod_primeFactors_pow_self {n : ℕ} (hn : n ≠ 0) :
    ∏ p ∈ n.primeFactors, p ^ n.factorization p = n :=
  (eq_ppart_of_mem_udiv (self_mem_udiv hn)).symm

theorem prod_eq_two_mul {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) :
    ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n := by
  obtain ⟨hpos, hs⟩ := sum_udiv_of_isUnitaryPerfect h
  rw [← sum_udiv_eq_prod hpos.ne']
  exact hs

theorem two_mul_le {c p : ℕ} (hc : c.Prime) (hc2 : c ≠ 2) (hp : p.Prime) (hp2 : p ≠ 2)
    (hd : c ∣ p + 1) : 2 * c ≤ p + 1 := by
  have h2 : 2 ∣ p + 1 := by
    rcases hp.eq_two_or_odd with h | h
    · exact absurd h hp2
    · omega
  have hcop : Nat.Coprime 2 c := (Nat.coprime_primes Nat.prime_two hc).mpr (Ne.symm hc2)
  exact Nat.le_of_dvd (by omega) (Nat.Coprime.mul_dvd_of_dvd_of_dvd hcop h2 hd)

theorem S_mem {m K K' : ℕ} {N P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (hK : ∀ c : ℕ, c.Prime → c ∣ K → c ∈ N)
    (E : (2 ^ m + 1) * K' * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * K * ∏ p ∈ P, p)
    {c : ℕ} (hc : c.Prime) (hc2 : c ≠ 2) (hcz : c ∉ N)
    (hd : c ∣ (2 ^ m + 1) * K' * ∏ p ∈ P, (p + 1)) : c ∈ P := by
  rw [E] at hd
  rcases (Nat.Prime.dvd_mul hc).mp hd with h | h
  · rcases (Nat.Prime.dvd_mul hc).mp h with h | h
    · exact absurd ((Nat.prime_dvd_prime_iff_eq hc Nat.prime_two).mp (hc.dvd_of_dvd_pow h)) hc2
    · exact absurd (hK c hc h) hcz
  · obtain ⟨p, hp, hcp⟩ := (Prime.dvd_finsetProd_iff hc.prime _).mp h
    rwa [(Nat.prime_dvd_prime_iff_eq hc (hP p hp).1).mp hcp]

theorem S_sq {m K K' : ℕ} {N P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (hK : ∀ c : ℕ, c.Prime → c ∣ K → c ∈ N)
    (E : (2 ^ m + 1) * K' * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * K * ∏ p ∈ P, p)
    {c : ℕ} (hc : c.Prime) (hc2 : c ≠ 2) (hcz : c ∉ N) :
    ¬ c * c ∣ (2 ^ m + 1) * K' * ∏ p ∈ P, (p + 1) := by
  intro hd
  have hcP : c ∈ P := S_mem hP hK E hc hc2 hcz ((dvd_mul_right c c).trans hd)
  rw [E, ← Finset.mul_prod_erase P (fun p => p) hcP, mul_left_comm] at hd
  have h1 : c ∣ 2 ^ (m + 1) * K * ∏ p ∈ P.erase c, p := Nat.dvd_of_mul_dvd_mul_left hc.pos hd
  rcases (Nat.Prime.dvd_mul hc).mp h1 with h | h
  · rcases (Nat.Prime.dvd_mul hc).mp h with h | h
    · exact absurd ((Nat.prime_dvd_prime_iff_eq hc Nat.prime_two).mp (hc.dvd_of_dvd_pow h)) hc2
    · exact absurd (hK c hc h) hcz
  · obtain ⟨p, hp, hcp⟩ := (Prime.dvd_finsetProd_iff hc.prime _).mp h
    have := (Nat.prime_dvd_prime_iff_eq hc (hP p (Finset.mem_of_mem_erase hp)).1).mp hcp
    exact (Finset.ne_of_mem_erase hp) this.symm

theorem facts {m K K' : ℕ} {N P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (hK : ∀ c : ℕ, c.Prime → c ∣ K → c ∈ N)
    (E : (2 ^ m + 1) * K' * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * K * ∏ p ∈ P, p) :
    (∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ N → ∀ p ∈ P, c ∣ p + 1 → c ∈ P) ∧
    (∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ N → c ∣ 2 ^ m + 1 → c ∈ P) ∧
    (∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ N → ∀ p ∈ P, ∀ p' ∈ P, c ∣ p + 1 → c ∣ p' + 1 → p = p') ∧
    (∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ N → c ∣ 2 ^ m + 1 → ∀ p ∈ P, ¬ c ∣ p + 1) ∧
    (∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ N → ¬ c * c ∣ 2 ^ m + 1) ∧
    (∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ N → ∀ p ∈ P, ¬ c * c ∣ p + 1) ∧
    (∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ N → c ∣ K' → c ∈ P) ∧
    (∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ N → c ∣ K' → ∀ p ∈ P, ¬ c ∣ p + 1) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro c hc hc2 hcz p hp hd
    exact S_mem hP hK E hc hc2 hcz
      ((hd.trans (Finset.dvd_prod_of_mem (fun p => p + 1) hp)).mul_left _)
  · intro c hc hc2 hcz hd
    exact S_mem hP hK E hc hc2 hcz ((hd.mul_right _).mul_right _)
  · intro c hc hc2 hcz p hp p' hp' hd hd'
    by_contra hne
    apply S_sq hP hK E hc hc2 hcz
    have hsub : ({p, p'} : Finset ℕ) ⊆ P := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact hp
      · rw [Finset.mem_singleton.mp hx]; exact hp'
    have h1 : (p + 1) * (p' + 1) ∣ ∏ x ∈ P, (x + 1) := by
      have := Finset.prod_dvd_prod_of_subset _ _ (fun x => x + 1) hsub
      rwa [Finset.prod_pair hne] at this
    exact ((mul_dvd_mul hd hd').trans h1).mul_left _
  · intro c hc hc2 hcz hd p hp hd'
    apply S_sq hP hK E hc hc2 hcz
    have h := (mul_dvd_mul hd (hd'.trans (Finset.dvd_prod_of_mem (fun p => p + 1) hp))).mul_left K'
    have e : K' * ((2 ^ m + 1) * ∏ p ∈ P, (p + 1)) = (2 ^ m + 1) * K' * ∏ p ∈ P, (p + 1) := by ring
    rwa [e] at h
  · intro c hc hc2 hcz hd
    exact S_sq hP hK E hc hc2 hcz ((hd.mul_right _).mul_right _)
  · intro c hc hc2 hcz p hp hd
    exact S_sq hP hK E hc hc2 hcz
      ((hd.trans (Finset.dvd_prod_of_mem (fun p => p + 1) hp)).mul_left _)
  · intro c hc hc2 hcz hd
    exact S_mem hP hK E hc hc2 hcz ((hd.mul_left _).mul_right _)
  · intro c hc hc2 hcz hd p hp hd'
    apply S_sq hP hK E hc hc2 hcz
    have h := (mul_dvd_mul hd (hd'.trans (Finset.dvd_prod_of_mem (fun p => p + 1) hp))).mul_left
      (2 ^ m + 1)
    rwa [← mul_assoc] at h

theorem kernel_balance {n : ℕ} {N : Finset ℕ} (h : Erdos1052.IsUnitaryPerfect n) (h2 : 2 ∣ n)
    (hs : ∀ r ∈ n.primeFactors, r ≠ 2 → r ∉ N → n.factorization r = 1) :
    (2 ^ n.factorization 2 + 1) *
        (∏ z ∈ (n.primeFactors.erase 2).filter (fun r => r ∈ N), (1 + z ^ n.factorization z)) *
        ∏ p ∈ (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ N), (p + 1) =
      2 ^ (n.factorization 2 + 1) *
        (∏ z ∈ (n.primeFactors.erase 2).filter (fun r => r ∈ N), z ^ n.factorization z) *
        ∏ p ∈ (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ N), p := by
  have hn0 : n ≠ 0 := h.2.ne'
  have hprod := prod_eq_two_mul h
  have hself := prod_primeFactors_pow_self hn0
  have h2mem : 2 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_two, h2, hn0⟩
  rw [← Finset.mul_prod_erase _ _ h2mem,
    ← Finset.prod_filter_mul_prod_filter_not (n.primeFactors.erase 2) (fun r => r ∈ N)] at hprod hself
  have hPs : ∀ p ∈ (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ N), n.factorization p = 1 :=
    fun p hp => by
      obtain ⟨h1, hpN⟩ := Finset.mem_filter.mp hp
      exact hs p (Finset.mem_of_mem_erase h1) (Finset.ne_of_mem_erase h1) hpN
  have e1 : ∏ p ∈ (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ N), (1 + p ^ n.factorization p) =
      ∏ p ∈ (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ N), (p + 1) :=
    Finset.prod_congr rfl fun p hp => by rw [hPs p hp, pow_one, add_comm]
  have e2 : ∏ p ∈ (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ N), p ^ n.factorization p =
      ∏ p ∈ (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ N), p :=
    Finset.prod_congr rfl fun p hp => by rw [hPs p hp, pow_one]
  rw [e1] at hprod
  rw [e2] at hself
  rw [pow_succ]
  linarith

theorem two_dvd_of_isUnitaryPerfect {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) : 2 ∣ n := by
  have hn0 : n ≠ 0 := h.2.ne'
  have hprod := prod_eq_two_mul h
  by_contra h2
  have hev : ∀ p ∈ n.primeFactors, 2 ∣ 1 + p ^ n.factorization p := by
    intro p hp
    have hpp := Nat.prime_of_mem_primeFactors hp
    have hp2 : p ≠ 2 := fun e => h2 (e ▸ Nat.dvd_of_mem_primeFactors hp)
    have hpo : Odd p := hpp.odd_of_ne_two hp2
    have := (hpo.pow (n := n.factorization p)).add_one
    rw [add_comm]
    exact even_iff_two_dvd.mp this
  have h2k : 2 ^ n.primeFactors.card ∣ 2 * n := by
    rw [← hprod, ← Finset.prod_const]
    exact Finset.prod_dvd_prod_of_dvd _ _ hev
  have hcard : n.primeFactors.card ≤ 1 := by
    by_contra hc
    have h4 : 2 ^ 2 ∣ 2 * n := (pow_dvd_pow 2 (by omega)).trans h2k
    norm_num at h4
    omega
  rcases Nat.lt_or_ge n.primeFactors.card 1 with hc | hc
  · have h0 : n.primeFactors = ∅ := Finset.card_eq_zero.mp (by omega)
    have hself := prod_primeFactors_pow_self hn0
    rw [h0, Finset.prod_empty] at hprod hself
    omega
  · obtain ⟨p, hp⟩ := Finset.card_eq_one.mp (by omega : n.primeFactors.card = 1)
    have hself := prod_primeFactors_pow_self hn0
    rw [hp, Finset.prod_singleton] at hprod hself
    have h1 : n = 1 := by omega
    rw [h1] at hp
    simp at hp

theorem filter_mem_singleton {n z : ℕ} (hz : z ∈ n.primeFactors) (hz2 : z ≠ 2) :
    (n.primeFactors.erase 2).filter (fun r => r ∈ ({z} : Finset ℕ)) = {z} := by
  ext x
  simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_singleton]
  constructor
  · rintro ⟨-, rfl⟩
    rfl
  · rintro rfl
    exact ⟨⟨hz2, hz⟩, rfl⟩

theorem kernel_balance_one {n z : ℕ} (h : Erdos1052.IsUnitaryPerfect n) (hz : z ∈ n.primeFactors)
    (hz2 : z ≠ 2) (hs : ∀ r ∈ n.primeFactors, r ≠ 2 → r ≠ z → n.factorization r = 1) :
    (∀ p ∈ (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({z} : Finset ℕ)), p.Prime ∧ p ≠ 2) ∧
    (2 ^ n.factorization 2 + 1) * (1 + z ^ n.factorization z) *
        ∏ p ∈ (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({z} : Finset ℕ)), (p + 1) =
      2 ^ (n.factorization 2 + 1) * z ^ n.factorization z *
        ∏ p ∈ (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({z} : Finset ℕ)), p := by
  have h2 := two_dvd_of_isUnitaryPerfect h
  have hs' : ∀ r ∈ n.primeFactors, r ≠ 2 → r ∉ ({z} : Finset ℕ) → n.factorization r = 1 :=
    fun r hr hr2 hrN => hs r hr hr2 (fun e => hrN (Finset.mem_singleton.mpr e))
  have E := kernel_balance (N := {z}) h h2 hs'
  rw [filter_mem_singleton hz hz2, Finset.prod_singleton, Finset.prod_singleton] at E
  refine ⟨fun p hp => ?_, E⟩
  have h1 := (Finset.mem_filter.mp hp).1
  exact ⟨Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase h1), Finset.ne_of_mem_erase h1⟩

theorem simple_of_unique_repeated {n z : ℕ} (hn : n ≠ 0)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = z) :
    z ∣ n ∧ ∀ r ∈ n.primeFactors, r ≠ 2 → r ≠ z → n.factorization r = 1 := by
  refine ⟨(dvd_pow_self z two_ne_zero).trans ((hS z).mpr rfl).2.2, fun r hr hr2 hrz => ?_⟩
  have hrp := Nat.prime_of_mem_primeFactors hr
  have hrd := Nat.dvd_of_mem_primeFactors hr
  have hpos : 0 < n.factorization r := hrp.factorization_pos_of_dvd hn hrd
  by_contra hne
  have h2 : 2 ≤ n.factorization r := by omega
  have : r ^ 2 ∣ n := (hrp.pow_dvd_iff_le_factorization hn).mpr h2
  exact hrz ((hS r).mp ⟨hrp, hr2, this⟩)

/-- Algebraic input for the finite search in the exceptional v₂(a) = 23 case. -/
structure SimplePart (z : ℕ) where
  a : ℕ
  e : ℕ
  primes : Finset ℕ
  exceptional_prime : z.Prime
  exponent_ge : 2 ≤ e
  valuation : padicValNat 2 a = 23
  a_ge : 2 ^ 23 ≤ a
  elementary : ∀ p ∈ primes, p.Prime ∧ p ≠ 2
  disjoint : z ∉ primes
  balance :
    (2 ^ a + 1) * (1 + z ^ e) * ∏ p ∈ primes, (p + 1) =
      2 ^ (a + 1) * z ^ e * ∏ p ∈ primes, p

theorem exists_simplePart {n z : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (unique : ∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = z)
    (ht : padicValNat 2 (padicValNat 2 n) = 23) :
    ∃ C : SimplePart z, C.a = padicValNat 2 n ∧ C.e = n.factorization z := by
  obtain ⟨hz, hz2, hsq⟩ := (unique z).mpr rfl
  obtain ⟨hzn, hs⟩ := simple_of_unique_repeated h.2.ne' unique
  have hzpf := Nat.mem_primeFactors.mpr ⟨hz, hzn, h.2.ne'⟩
  obtain ⟨hP, hE⟩ := kernel_balance_one h hzpf hz2 hs
  rw [Nat.factorization_def n Nat.prime_two] at hE
  have ha0 : padicValNat 2 n ≠ 0 := by
    intro heq
    rw [heq, padicValNat_zero_right] at ht
    contradiction
  have ha : 2 ^ 23 ∣ padicValNat 2 n := by
    rw [← ht]
    exact pow_padicValNat_dvd
  exact ⟨{ a := padicValNat 2 n
           e := n.factorization z
           primes := (n.primeFactors.erase 2).filter (fun p => p ∉ ({z} : Finset ℕ))
           exceptional_prime := hz
           exponent_ge := (hz.pow_dvd_iff_le_factorization h.2.ne').mp hsq
           valuation := ht
           a_ge := Nat.le_of_dvd (Nat.pos_of_ne_zero ha0) ha
           elementary := hP
           disjoint := by simp
           balance := hE }, rfl, rfl⟩

namespace SimplePart

private theorem prime_in_kernel {z : ℕ} (C : SimplePart z) (q : ℕ)
    (hq : q.Prime) (h : q ∣ z ^ C.e) : q ∈ ({z} : Finset ℕ) :=
  Finset.mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hq C.exceptional_prime).mp (hq.dvd_of_dvd_pow h))

theorem close_next {z q p : ℕ} (C : SimplePart z) (hq : q.Prime)
    (hq2 : q ≠ 2) (hqz : q ≠ z) (hp : p ∈ C.primes) (hd : q ∣ p + 1) : q ∈ C.primes := by
  apply S_mem C.elementary C.prime_in_kernel C.balance hq hq2 (by simpa using hqz)
  exact (hd.trans (Finset.dvd_prod_of_mem (fun p => p + 1) hp)).mul_left _

theorem close_kernel {z q : ℕ} (C : SimplePart z) (hq : q.Prime)
    (hq2 : q ≠ 2) (hqz : q ≠ z) (hd : q ∣ z ^ C.e + 1) : q ∈ C.primes := by
  apply S_mem C.elementary C.prime_in_kernel C.balance hq hq2 (by simpa using hqz)
  rw [Nat.add_comm 1 (z ^ C.e)]
  exact (hd.mul_left _).mul_right _

theorem no_square {z q : ℕ} (C : SimplePart z) (hq : q.Prime)
    (hq2 : q ≠ 2) (hqz : q ≠ z) :
    ¬ q ^ 2 ∣ (z ^ C.e + 1) * ∏ p ∈ C.primes, (p + 1) := by
  intro hd
  apply S_sq C.elementary C.prime_in_kernel C.balance hq hq2 (by simpa using hqz)
  simpa only [pow_two, Nat.add_comm (z ^ C.e) 1, mul_assoc] using hd.mul_left (2 ^ C.a + 1)

theorem unique_parent {z q p s : ℕ} (C : SimplePart z) (hq : q.Prime)
    (hq2 : q ≠ 2) (hqz : q ≠ z) (hp : p ∈ C.primes) (hs : s ∈ C.primes)
    (hqp : q ∣ p + 1) (hqs : q ∣ s + 1) : p = s := by
  have rules := facts C.elementary C.prime_in_kernel C.balance
  exact rules.2.2.1 q hq hq2 (by simpa using hqz) p hp s hs hqp hqs

end SimplePart

end OMA.W95
namespace OMA.W95.SimplePart

/-- The sharp search window is expressed by cross-multiplication over the naturals. -/
private theorem ratio_window (A Z N D : ℕ)
    (ha : 5000000000000 ≤ A) (hz : 5000000000000 ≤ Z) (hd : 0 < D)
    (h : (A + 1) * (Z + 1) * N = 2 * A * Z * D) :
    1999999999999 * D < 1000000000000 * N ∧ N < 2 * D := by
  have gap : 1999999999999 * (A + 1) * (Z + 1) < 2000000000000 * A * Z := by
    have h1 := Nat.mul_le_mul_left A hz
    have h2 := Nat.mul_le_mul_left Z ha
    nlinarith only [h1, h2, ha, hz]
  constructor
  · apply Nat.lt_of_mul_lt_mul_right (a := (A + 1) * (Z + 1))
    calc
      1999999999999 * D * ((A + 1) * (Z + 1)) = 1999999999999 * (A + 1) * (Z + 1) * D := by ring
      _ < 2000000000000 * A * Z * D := Nat.mul_lt_mul_of_pos_right gap hd
      _ = 1000000000000 * ((A + 1) * (Z + 1) * N) := by rw [h]; ring
      _ = 1000000000000 * N * ((A + 1) * (Z + 1)) := by ring
  · apply Nat.lt_of_mul_lt_mul_right (a := (A + 1) * (Z + 1))
    have g : A * Z < (A + 1) * (Z + 1) := by nlinarith
    calc
      N * ((A + 1) * (Z + 1)) = 2 * A * Z * D := by simpa [mul_comm N] using h
      _ = (2 * D) * (A * Z) := by ring
      _ < 2 * D * ((A + 1) * (Z + 1)) := Nat.mul_lt_mul_of_pos_left g (by omega)

theorem window (C : OMA.W95.SimplePart 167772161) :
    1999999999999 * (∏ p ∈ C.primes, p) < 1000000000000 * (∏ p ∈ C.primes, (p + 1)) ∧
      (∏ p ∈ C.primes, (p + 1)) < 2 * (∏ p ∈ C.primes, p) := by
  apply ratio_window (2 ^ C.a) (167772161 ^ C.e)
  · exact (show 5000000000000 ≤ (2 : ℕ) ^ 43 by decide).trans <|
      Nat.pow_le_pow_right (by decide) ((show 43 ≤ (2 : ℕ) ^ 23 by decide).trans C.a_ge)
  · exact (show 5000000000000 ≤ (167772161 : ℕ) ^ 2 by decide).trans <|
      Nat.pow_le_pow_right (by decide) C.exponent_ge
  · exact Nat.pos_of_ne_zero <| Finset.prod_ne_zero_iff.mpr fun p hp => (C.elementary p hp).1.ne_zero
  · simpa only [pow_succ, Nat.add_comm 1 (167772161 ^ C.e), mul_comm (2 ^ C.a) 2] using C.balance

end OMA.W95.SimplePart
namespace OMA.W95.SimplePart

/-- Unconsumed ordinary prime divisors available after the prefix. -/
def roots (P : Finset ℕ) : Finset ℕ := P.filter fun q => ∀ s ∈ P, ¬ q ∣ s+1

/-- Odd prime factors of a successor, after removing the exceptional prime. -/
def children (z p : ℕ) : Finset ℕ := ((p+1).primeFactors.erase 2).erase z

theorem child_spec {z p q : ℕ} (C : OMA.W95.SimplePart z) (hp : p ∈ C.primes)
    (hq : q ∈ children z p) :
    q ∈ C.primes ∧ q < p ∧ q ∣ p+1 ∧ (p+1).factorization q = 1 ∧
      ∀ s ∈ C.primes, s < p → ¬q ∣ s+1 := by
  obtain ⟨hqz, hq0⟩ := Finset.mem_erase.mp hq
  obtain ⟨hq2,hq'⟩ := Finset.mem_erase.mp hq0
  have prime := Nat.prime_of_mem_primeFactors hq'
  have dvd := Nat.dvd_of_mem_primeFactors hq'
  have hs := C.close_next prime hq2 hqz hp dvd
  have hpp := C.elementary p hp
  have h1 := OMA.W95.two_mul_le prime hq2 hpp.1 hpp.2 dvd
  have h2 := prime.two_le
  refine ⟨hs, by omega, dvd, ?_, ?_⟩
  · have hpos := prime.factorization_pos_of_dvd (by omega : p+1 ≠ 0) dvd
    have hn : ¬ 2 ≤ (p+1).factorization q := by
      intro h
      have sq := (prime.pow_dvd_iff_le_factorization (by omega : p+1 ≠ 0)).mpr h
      have rules := OMA.W95.facts C.elementary C.prime_in_kernel C.balance
      exact rules.2.2.2.2.2.1 q prime hq2 (by simpa using hqz) p hp (by simpa [pow_two] using sq)
    omega
  · intro s hs' hsp hd
    exact (ne_of_lt hsp) (C.unique_parent prime hq2 hqz hs' hp hd dvd)

theorem children_eq_roots {z p : ℕ} (C : OMA.W95.SimplePart z) (hp : p ∈ C.primes)
    (P : Finset ℕ) (hP : ∀ q, q ∈ P ↔ q ∈ C.primes ∧ q < p) :
    children z p = (roots P).filter (fun q => q ∣ p+1) := by
  ext q
  constructor
  · intro hq
    obtain ⟨hs, hlt, hd, _, unused⟩ := C.child_spec hp hq
    refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨(hP q).mpr ⟨hs,hlt⟩, ?_⟩, hd⟩
    intro s hs'
    obtain ⟨hs1, hs2⟩ := (hP s).mp hs'
    exact unused s hs1 hs2
  · intro hq
    obtain ⟨hr, hd⟩ := Finset.mem_filter.mp hq
    have hs := ((hP q).mp (Finset.mem_filter.mp hr).1).1
    obtain ⟨prime, hne⟩ := C.elementary q hs
    have hqz : q ≠ z := fun h => C.disjoint (h ▸ hs)
    exact Finset.mem_erase.mpr ⟨hqz, Finset.mem_erase.mpr ⟨hne, Nat.mem_primeFactors.mpr
      ⟨prime, hd, by omega⟩⟩⟩

theorem factor_children {z p : ℕ} (C : OMA.W95.SimplePart z) (hz2 : z ≠ 2) (hp : p ∈ C.primes) :
    1 ≤ (p+1).factorization 2 ∧
    p+1 = 2 ^ (p+1).factorization 2 * z ^ (p+1).factorization z * ∏ q ∈ children z p, q := by
  let n := p+1
  have hn : n ≠ 0 := by dsimp [n]; omega
  have hpp := C.elementary p hp
  have heven : 2 ∣ n := by
    rcases hpp.1.eq_two_or_odd with heq | hodd
    · exact (hpp.2 heq).elim
    · dsimp [n]; omega
  have h2mem := Nat.mem_primeFactors.mpr ⟨Nat.prime_two, heven, hn⟩
  refine ⟨(Nat.prime_two.dvd_iff_one_le_factorization hn).mp heven, ?_⟩
  let f : ℕ → ℕ := fun q => q ^ n.factorization q
  have root : n = 2 ^ n.factorization 2 * ∏ q ∈ n.primeFactors.erase 2, f q := by
    calc
      n = ∏ q ∈ n.primeFactors, f q := (OMA.W95.prod_primeFactors_pow_self hn).symm
      _ = _ := (Finset.mul_prod_erase n.primeFactors f h2mem).symm
  have next : (∏ q ∈ n.primeFactors.erase 2, f q) = f z * ∏ q ∈ children z p, f q := by
    by_cases hz : z ∈ n.primeFactors.erase 2
    · exact (Finset.mul_prod_erase (n.primeFactors.erase 2) f hz).symm
    · have hzn : ¬ z ∣ n := fun h => hz <| Finset.mem_erase.mpr
        ⟨hz2,Nat.mem_primeFactors.mpr ⟨C.exceptional_prime, h, hn⟩⟩
      have hfz : f z = 1 := by simp [f,Nat.factorization_eq_zero_of_not_dvd hzn]
      change _ = f z * ∏ q ∈ (n.primeFactors.erase 2).erase z, f q
      simp [hfz, Finset.erase_eq_of_notMem hz]
  have hprod : (∏ q ∈ children z p, f q) = ∏ q ∈ children z p, q := by
    apply Finset.prod_congr rfl
    intro q hq
    have hq1 := (C.child_spec hp hq).2.2.2.1
    dsimp [f, n]
    rw [hq1,pow_one]
  change n = 2 ^ n.factorization 2 * f z * ∏ q ∈ children z p, q
  calc
    n = _ := root
    _ = _ := by rw [next, hprod, mul_assoc]

end OMA.W95.SimplePart
namespace OMA.W95.SimplePart

theorem roots_insert {z p : ℕ} (C : OMA.W95.SimplePart z) (hp : p ∈ C.primes)
    (P : Finset ℕ) (hP : ∀ q, q ∈ P ↔ q ∈ C.primes ∧ q < p) :
    roots (insert p P) = insert p (roots P \ children z p) := by
  have hp_prime := C.elementary p hp
  have hpnew : p ∈ roots (insert p P) := by
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_insert_self p P, ?_⟩
    intro s hs hd
    rcases Finset.mem_insert.mp hs with rfl | hs
    · have := OMA.W95.two_mul_le hp_prime.1 hp_prime.2 hp_prime.1 hp_prime.2 hd
      have := hp_prime.1.two_le
      omega
    · obtain ⟨hs', hsp⟩ := (hP s).mp hs
      have hps := C.elementary s hs'
      have := OMA.W95.two_mul_le hp_prime.1 hp_prime.2 hps.1 hps.2 hd
      omega
  ext q
  by_cases hqp : q = p
  · subst q
    exact iff_of_true hpnew (Finset.mem_insert_self _ _)
  rw [Finset.mem_insert, or_iff_right hqp, Finset.mem_sdiff]
  rw [C.children_eq_roots hp P hP]
  constructor
  · intro h
    obtain ⟨hmember, hfree⟩ := Finset.mem_filter.mp h
    have hqP : q ∈ P := (Finset.mem_insert.mp hmember).resolve_left hqp
    refine ⟨Finset.mem_filter.mpr ⟨hqP, fun s hs => hfree s (Finset.mem_insert_of_mem hs)⟩, ?_⟩
    exact fun hbad => hfree p (Finset.mem_insert_self _ _) (Finset.mem_filter.mp hbad).2
  · rintro ⟨hr, hnc⟩
    obtain ⟨hqP, hfree⟩ := Finset.mem_filter.mp hr
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_insert_of_mem hqP, ?_⟩
    intro s hs
    rcases Finset.mem_insert.mp hs with rfl | hs
    · exact fun hd => hnc (Finset.mem_filter.mpr ⟨hr,hd⟩)
    · exact hfree _ hs

end OMA.W95.SimplePart

/- Arithmetic checker for the fixed phantom prime. The interval pruning design is
adapted from M. Hargrave's archive (Zenodo 24713536), ThmAChecker.lean and
proofs/verify-thmC/zsearch.py. The fixed abundance window, linear tail bound,
and explicit divisor-witness certificate are specific to this file. -/
namespace Phantom167

def z : Nat := 167772161
def scale : Nat := 1000000000000

inductive Cert where
  | abundantPrefix
  | tail
  | advance (next : Nat) (ws : List Nat) (rest : Cert)
  | choose (yes no : Cert)

def subproducts : List Nat → List Nat
  | [] => [1]
  | r :: rs => let ds := subproducts rs; ds ++ ds.map (r * ·)

def candTest (y l h : Nat) (ws : List Nat) : Bool :=
  decide (y < l ∨ h ≤ y ∨ y = z) ||
    ws.any fun f => decide (1 < f ∧ f < y ∧ y % f = 0)

def candLoop (D l h : Nat) (ws : List Nat) : Nat → Bool
  | 0 => true
  | b + 1 => decide (2 ^ (b+1) * D ≤ l) ||
     (candTest (2 ^ (b+1) * D - 1) l h ws && candLoop D l h ws b)

/-- A prime of the form 2^b*d−1 below h has 2*d≤h.
Discard larger subset products before doing any interval arithmetic. -/
def boundedProducts (h : Nat) : List Nat → List Nat
  | [] => [1]
  | r :: rs =>
    let ds := boundedProducts h rs
    ds ++ (ds.filter (fun d => decide (2*r*d ≤ h))).map (r * ·)

def valueGap (v l h : Nat) (ws : List Nat) : Bool :=
  decide (h < 2*v) || candLoop v l h ws (Nat.log2 (h/v)+1)

def gap (roots : List Nat) (l h : Nat) (ws : List Nat) : Bool :=
  decide (l ≤ h ∧ h ≤ z ^ 2) &&
    (boundedProducts h roots).all fun d =>
      [d, z * d].all fun v =>
        valueGap v l h ws

def tailOK (roots : List Nat) (num den l : Nat) : Bool :=
  let M := l-1
  let k := 2 * roots.length + 12
  decide (k < M ∧ 2*M ≤ z^2 ∧ num*M*scale < den*(M-k)*(2*scale-1))

def takeRoots (roots : List Nat) (x : Nat) : List Nat :=
  roots.filter (fun r => decide ((x+1) % r ≠ 0)) ++ [x]

end Phantom167

namespace Phantom167

/-- If all candidate slots below a bound were eliminated, any slot hit by a
represented number has passed the local compositeness test. -/
theorem candLoop_sound {D l h : Nat} {ws : List Nat} (hd : 0 < D) :
    ∀ B, candLoop D l h ws B = true → ∀ b, 0 < b → b ≤ B →
      l ≤ 2 ^ b * D - 1 → candTest (2 ^ b * D - 1) l h ws = true := by
  intro B
  induction B with
  | zero => intro _ b hb hb'; omega
  | succ B ih =>
    intro hl b hb hb' hLb
    have hpos : 0 < 2 ^ b * D := Nat.mul_pos (Nat.two_pow_pos _) hd
    have hmono : 2 ^ b * D ≤ 2 ^ (B+1) * D :=
      Nat.mul_le_mul_right D (Nat.pow_le_pow_right (by decide) hb')
    simp only [candLoop, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hl
    rcases hl with hl | ⟨ht,hl⟩
    · omega
    · by_cases heq : b=B+1
      · simpa [heq] using ht
      · exact ih hl b hb (by omega) hLb

theorem candTest_no_prime {y l h : Nat} {ws : List Nat} (hp : y.Prime)
    (hl : l ≤ y) (hh : y < h) (hn : y ≠ z) : candTest y l h ws = false := by
  simp only [candTest, Bool.or_eq_false_iff, decide_eq_false_iff_not, not_or,
    not_lt.mpr hl, not_le.mpr hh, hn, not_false_eq_true, and_self, true_and]
  apply List.any_eq_false.mpr
  intro f hf
  have hnot : ¬(1 < f ∧ f < y ∧ y % f = 0) := by
    rintro ⟨h1,h2,hmod⟩
    rcases (Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero hmod) with h | h <;> omega
  simp [hnot]

theorem boundedProducts_complete {h d : Nat} (rs : List Nat)
    (hd : d ∈ subproducts rs) (bound : 2*d ≤ h) (dp : 0 < d) : d ∈ boundedProducts h rs := by
  induction rs generalizing d with
  | nil => simpa only [subproducts, boundedProducts] using hd
  | cons r rs ih =>
    simp only [subproducts, List.mem_append, List.mem_map] at hd
    simp only [boundedProducts, List.mem_append, List.mem_map, List.mem_filter, decide_eq_true_eq]
    rcases hd with a | ⟨s,hs,rfl⟩
    · exact Or.inl (ih a bound dp)
    · have rp : 0 < r := Nat.pos_of_mul_pos_right dp
      have sp : 0 < s := Nat.pos_of_mul_pos_left dp
      have sb : 2*s ≤ h := le_trans (Nat.mul_le_mul_left 2 (Nat.le_mul_of_pos_left s rp)) bound
      exact Or.inr ⟨s,⟨ih hs sb sp, by simpa only [Nat.mul_assoc] using bound⟩,rfl⟩

/-- A prime in the sorted-prefix gap cannot have the canonical next-prime
shape 2^b z^j d - 1. Here d is a subset product of prefix roots. -/
theorem gap_sound {roots ws : List Nat} {l h y d b j : Nat}
    (ok : gap roots l h ws = true) (hp : y.Prime) (hy : y ≠ z)
    (hl : l ≤ y) (hh : y < h) (hd : d ∈ subproducts roots) (hdpos : 0 < d)
    (hb : 0 < b) (eqn : y+1 = 2^b * z^j * d) : False := by
  simp only [gap, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at ok
  have hb2 : 2 ≤ 2^b := by
    have := Nat.pow_le_pow_right (n:=2) (by decide) (show 1 ≤ b by omega)
    simpa using this
  have hj : j ≤ 1 := by
    by_contra! hj
    have hz2 : z^2 ≤ z^j := Nat.pow_le_pow_right (by decide : 0 < z) hj
    have hmul : z^j ≤ 2^b * z^j := Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _)
    have hright : 2^b*z^j ≤ 2^b*z^j*d := Nat.le_mul_of_pos_right _ hdpos
    have htwo : 2*z^j ≤ 2^b*z^j := Nat.mul_le_mul_right _ hb2
    have hzpos : 0 < z^j := Nat.pow_pos (by decide : 0 < z)
    omega
  have hv : z^j*d ∈ [d,z*d] := by
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hj with hj | hj <;> simp [hj]
  have hvpos : 0 < z^j*d := Nat.mul_pos (Nat.pow_pos (by decide : 0 < z)) hdpos
  have hyEq : 2^b * (z^j*d) = y+1 := by simpa [Nat.mul_assoc] using eqn.symm
  have hbd : 2^b ≤ h / (z^j*d) := (Nat.le_div_iff_mul_le hvpos).mpr (by omega)
  have hlog : b ≤ (h / (z^j*d)).log2 := by
    have hpos : 0 < h / (z^j*d) := lt_of_lt_of_le (Nat.two_pow_pos _) hbd
    exact (Nat.le_log2 hpos.ne').mpr hbd
  have limv : 2*(z^j*d) ≤ h := by
    calc
      _ ≤ 2^b*(z^j*d) := Nat.mul_le_mul_right _ hb2
      _ ≤ h := by omega
  have limd : 2*d ≤ h := le_trans
    (Nat.mul_le_mul_left 2 (Nat.le_mul_of_pos_left d (Nat.pow_pos (by decide : 0 < z)))) limv
  have vok := ok.2 d (boundedProducts_complete roots hd limd hdpos) (z^j*d) hv
  have hloop : candLoop (z^j*d) l h ws (Nat.log2 (h/(z^j*d))+1) = true := by
    simpa [valueGap, Nat.not_lt.mpr limv] using vok
  have htest := candLoop_sound hvpos _ hloop b hb
    (Nat.le_succ_of_le hlog) (show l ≤ 2^b*(z^j*d)-1 by omega)
  rw [hyEq, Nat.add_sub_cancel] at htest
  rw [candTest_no_prime hp hl hh hy] at htest
  contradiction

/-- The four interfaces link the verified decision tree to a mathematical
model of one possible solution. The gap branch only requires the usual
next-prime factorization, without any primality oracle. -/
structure Model (Inv : List Nat → Nat → Nat → Nat → Prop) : Prop where
  abundantPrefix : ∀ {rs n d l}, Inv rs n d l → 2*d ≤ n → False
  tail : ∀ {rs n d l}, Inv rs n d l → tailOK rs n d l = true → False
  step : ∀ {rs n d l}, Inv rs n d l →
    Inv (takeRoots rs l) (n*(l+1)) (d*l) (l+1) ∨ Inv rs n d (l+1)
  advance : ∀ {rs n d l h}, Inv rs n d l → l ≤ h →
    Inv rs n d h ∨ ∃ y b j d0, y.Prime ∧ y ≠ z ∧ l ≤ y ∧ y < h ∧
      d0 ∈ subproducts rs ∧ 0 < d0 ∧ 0 < b ∧ y+1 = 2^b*z^j*d0

end Phantom167

namespace OMA.W95.SimplePart

def primesBelow (C : OMA.W95.SimplePart 167772161) (l : ℕ) : Finset ℕ :=
  C.primes.filter (· < l)

structure State (C : OMA.W95.SimplePart 167772161) (rs : List ℕ) (n d l : ℕ) : Prop where
  nodup : rs.Nodup
  rootset : rs.toFinset = roots (primesBelow C l)
  num : n = ∏ p ∈ primesBelow C l, (p+1)
  den : d = ∏ p ∈ primesBelow C l, p
end OMA.W95.SimplePart

namespace OMA.W95.SimplePart

theorem state_start (C : OMA.W95.SimplePart 167772161) : State C [] 1 1 3 := by
  have he : primesBelow C 3 = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro p hp
    obtain ⟨hs, hl⟩ := Finset.mem_filter.mp hp
    obtain ⟨hpp,hne⟩ := C.elementary p hs
    have := hpp.two_le
    omega
  constructor <;> simp [he,roots]

theorem state_over {C : OMA.W95.SimplePart 167772161} {rs : List ℕ} {n d l : ℕ}
    (s : State C rs n d l) (h : 2*d ≤ n) : False := by
  have hw := C.window.2
  let P := primesBelow C l
  let T := C.primes \ P
  have hP : P ⊆ C.primes := Finset.filter_subset _ _
  have hd : (∏ q ∈ T, q) * d = ∏ q ∈ C.primes, q := by
    rw [s.den]
    exact Finset.prod_sdiff hP
  have hn : (∏ q ∈ T, (q+1)) * n = ∏ q ∈ C.primes, (q+1) := by
    rw [s.num]
    exact Finset.prod_sdiff hP
  have hT : (∏ q ∈ T, q) ≤ ∏ q ∈ T, (q+1) :=
    Finset.prod_le_prod' fun q _ => Nat.le_succ q
  have hb : 2 * (∏ q ∈ C.primes, q) ≤ ∏ q ∈ C.primes, (q+1) := by
    rw [← hd, ← hn]
    calc
      2 * ((∏ q ∈ T, q) * d) = (∏ q ∈ T, q) * (2*d) := by ring
      _ ≤ _ := Nat.mul_le_mul hT h
  omega

theorem prefix_stable {C : OMA.W95.SimplePart 167772161} {l h : ℕ}
    (hlh : l ≤ h) (hgap : ∀ q ∈ C.primes, l ≤ q → q < h → False) :
    primesBelow C l = primesBelow C h := by
  ext q
  simp only [primesBelow, Finset.mem_filter]
  constructor
  · rintro ⟨hq, hlt⟩
    exact ⟨hq, by omega⟩
  · rintro ⟨hq, hlt⟩
    refine ⟨hq, ?_⟩
    by_contra! hge
    exact hgap q hq hge hlt

theorem state_stable {C : OMA.W95.SimplePart 167772161} {rs n d l h}
    (s : State C rs n d l) (heq : primesBelow C l = primesBelow C h) : State C rs n d h :=
  ⟨s.nodup, heq ▸ s.rootset, heq ▸ s.num, heq ▸ s.den⟩

theorem state_step {C : OMA.W95.SimplePart 167772161} {rs n d l}
    (s : State C rs n d l) :
    State C (Phantom167.takeRoots rs l) (n*(l+1)) (d*l) (l+1) ∨ State C rs n d (l+1) := by
  by_cases hl : l ∈ C.primes
  · left
    have fresh : l ∉ primesBelow C l := by simp [primesBelow]
    have next : primesBelow C (l+1) = insert l (primesBelow C l) := by
      ext q
      simp only [primesBelow, Finset.mem_filter, Finset.mem_insert]
      constructor
      · rintro ⟨hq, hn⟩
        by_cases he : q = l
        · exact Or.inl he
        · exact Or.inr ⟨hq, by omega⟩
      · rintro (rfl | ⟨hq,hle⟩)
        · exact ⟨hl,by omega⟩
        · exact ⟨hq,by omega⟩
    have spec : ∀ q, q ∈ primesBelow C l ↔ q ∈ C.primes ∧ q < l :=
      fun _ => Finset.mem_filter
    have noRoot : l ∉ rs := by
      intro hr
      have hm : l ∈ rs.toFinset := List.mem_toFinset.mpr hr
      rw [s.rootset] at hm
      exact fresh (Finset.mem_filter.mp hm).1
    refine ⟨?_, ?_, ?_, ?_⟩
    · apply List.nodup_append_comm.mpr
      simp [List.nodup_cons,noRoot,s.nodup.filter]
    · rw [next, C.roots_insert hl (primesBelow C l) spec, C.children_eq_roots hl (primesBelow C l) spec]
      ext q
      simp only [Phantom167.takeRoots, List.mem_toFinset, List.mem_append, List.mem_filter,
        decide_eq_true_eq, List.mem_singleton, Finset.mem_insert, Finset.mem_sdiff, Finset.mem_filter]
      have hm : q ∈ rs ↔ q ∈ roots (primesBelow C l) := by
        rw [← s.rootset, List.mem_toFinset]
      rw [hm]
      have hdv : (l+1) % q ≠ 0 ↔ ¬q ∣ l+1 := not_congr Nat.dvd_iff_mod_eq_zero.symm
      rw [hdv]
      tauto
    · rw [next, Finset.prod_insert fresh, s.num, Nat.mul_comm]
    · rw [next, Finset.prod_insert fresh, s.den, Nat.mul_comm]
  · right
    apply state_stable s
    apply prefix_stable (by omega)
    intro q hq hlo hhi
    exact hl ((show q = l by omega) ▸ hq)

theorem prod_mem_subproducts (rs : List ℕ) (D : Finset ℕ) (hD : D ⊆ rs.toFinset) :
    (∏ q ∈ D, q) ∈ Phantom167.subproducts rs := by
  induction rs generalizing D with
  | nil =>
    have : D = ∅ := Finset.eq_empty_iff_forall_notMem.mpr (fun q h => by simpa using hD h)
    simp [this,Phantom167.subproducts]
  | cons r rest ih =>
    by_cases hr : r ∈ D
    · have hsub : D.erase r ⊆ rest.toFinset := by
        intro q hq
        have hrst := hD (Finset.mem_of_mem_erase hq)
        simp only [List.toFinset_cons, Finset.mem_insert] at hrst
        exact hrst.resolve_left (Finset.ne_of_mem_erase hq)
      rw [← Finset.mul_prod_erase D (fun q => q) hr]
      exact List.mem_append_right _ (List.mem_map_of_mem (ih _ hsub))
    · have hsub : D ⊆ rest.toFinset := by
        intro q hq
        have hrst := hD hq
        simp only [List.toFinset_cons, Finset.mem_insert] at hrst
        exact hrst.resolve_left (fun he => hr (he ▸ hq))
      exact List.mem_append_left _ (ih _ hsub)

theorem state_advance {C : OMA.W95.SimplePart 167772161} {rs n d l h}
    (s : State C rs n d l) (hlh : l ≤ h) :
    State C rs n d h ∨ ∃ y b j d0, y.Prime ∧ y ≠ Phantom167.z ∧ l ≤ y ∧ y < h ∧
      d0 ∈ Phantom167.subproducts rs ∧ 0 < d0 ∧ 0 < b ∧ y+1 = 2^b*Phantom167.z^j*d0 := by
  classical
  by_cases hp : ∃ y, y ∈ C.primes ∧ l ≤ y ∧ y < h
  · right
    let y := Nat.find hp
    obtain ⟨hy, hlo, hhi⟩ := Nat.find_spec hp
    have same : primesBelow C l = primesBelow C y := by
      apply prefix_stable hlo
      intro q hq lo hi
      exact (Nat.find_min hp hi) ⟨hq,lo,hi.trans hhi⟩
    have children_sub : children 167772161 y ⊆ rs.toFinset := by
      rw [s.rootset, same, C.children_eq_roots hy (primesBelow C y) (fun _ => Finset.mem_filter)]
      exact Finset.filter_subset _ _
    obtain ⟨bpos, eqn⟩ := C.factor_children (by decide) hy
    refine ⟨y,_,_,_,(C.elementary y hy).1,fun eq => C.disjoint (Eq.mp (congrArg (fun t : ℕ => t ∈ C.primes) eq) hy),hlo,hhi,
      prod_mem_subproducts rs _ children_sub,?_,bpos,eqn⟩
    exact Nat.pos_of_ne_zero <| Finset.prod_ne_zero_iff.mpr fun q hq =>
      (C.elementary q (C.child_spec hy hq).1).1.ne_zero
  · left
    exact state_stable s (prefix_stable hlh (fun q hq lo hi => hp ⟨q,hq,lo,hi⟩))

end OMA.W95.SimplePart

open Finset

namespace Phantom167772161

private def h (p : ℕ) : ℚ := (p+1:ℚ)/(p-1:ℚ)
private def g (p : ℕ) : ℚ := (p:ℚ)/(p-1:ℚ)

private theorem h_pos {x : ℕ} (hx : 1 < x) : 0 < h x := by
  have hx' : (1 : ℚ) < x := by exact_mod_cast hx
  exact div_pos (by linarith) (by linarith)

private theorem g_one {x : ℕ} (hx : 1 < x) : 1 ≤ g x := by
  have hx' : (1 : ℚ) < x := by exact_mod_cast hx
  apply (le_div_iff₀ (by linarith : 0 < (x:ℚ)-1)).2
  linarith

/-- Every internal vertex charges one distinct child. The prime growth
condition gives a rational upper bound for all the remaining vertices. -/
theorem forest_ratio_bound (vertices internal : Finset ℕ)
    (sub : internal ⊆ vertices) (child : ℕ → ℕ)
    (mem : ∀ x ∈ internal, child x ∈ vertices)
    (unique : Set.InjOn child (↑internal : Set ℕ))
    (large : ∀ x ∈ vertices, 1 < x)
    (grow : ∀ x ∈ internal, 2 * child x ≤ x+1) :
    ∏ x ∈ vertices, (1+1/(x:ℚ)) ≤
      ∏ x ∈ vertices \ internal, ((x+1:ℚ)/(x-1:ℚ)) := by
  classical
  change _ ≤ ∏ x ∈ vertices \ internal, h x
  have split : ∀ x ∈ vertices, (1+1/(x:ℚ)) = h x / g x := by
    intro x hx
    have hx' : (1 : ℚ) < x := by exact_mod_cast large x hx
    have ha : (x:ℚ) ≠ 0 := by linarith
    have hb : (x:ℚ)-1 ≠ 0 := by linarith
    dsimp [h, g]
    field_simp
  have step (x : ℕ) (hx : x ∈ internal) : h x ≤ g (child x) := by
    have hx' : (1:ℚ) < x := by exact_mod_cast large x (sub hx)
    have hy' : (1:ℚ) < child x := by exact_mod_cast large _ (mem _ hx)
    have rel : (2:ℚ)*child x ≤ (x:ℚ)+1 := by exact_mod_cast grow _ hx
    apply (div_le_div_iff₀ (by linarith : 0 < (x:ℚ)-1)
      (by linarith : 0 < (child x:ℚ)-1)).2
    nlinarith
  have img : internal.image child ⊆ vertices := by
    intro y hy
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    exact mem _ hx
  have charge : ∏ x ∈ internal, h x ≤ ∏ x ∈ vertices, g x := by
    calc
      _ ≤ ∏ x ∈ internal, g (child x) :=
        prod_le_prod (fun x hx => (h_pos (large x (sub hx))).le) step
      _ = ∏ y ∈ internal.image child, g y := (prod_image unique).symm
      _ ≤ _ := prod_le_prod_of_subset_of_one_le img
        (fun x hx => le_trans (by decide) (g_one (large x (img hx))))
        (fun x hx _ => g_one (large x hx))
  rw [prod_congr rfl split, prod_div_distrib,
    div_le_iff₀ (prod_pos fun x hx => lt_of_lt_of_le (by decide) (g_one (large x hx)))]
  calc
    _ = (∏ x ∈ vertices \ internal, h x) * ∏ x ∈ internal, h x :=
      (prod_sdiff sub).symm
    _ ≤ _ := mul_le_mul_of_nonneg_left charge
      (prod_nonneg fun x hx => (h_pos (large x (mem_sdiff.mp hx).1)).le)

end Phantom167772161

open scoped BigOperators

namespace Phantom167772161

/-- The denominator of the product of the bottom weights is bounded below by
one minus the sum of their individual losses. -/
theorem product_losses {ι : Type*} (s : Finset ι) (u : ι → ℚ)
    (hu : ∀ i ∈ s, 0 ≤ u i ∧ u i ≤ 1) :
    1 - ∑ i ∈ s, u i ≤ ∏ i ∈ s, (1 - u i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have h₁ := hu a (Finset.mem_insert_self a s)
    have h₂ := fun i (hi : i ∈ s) => hu i (Finset.mem_insert_of_mem hi)
    have hs : 0 ≤ ∑ i ∈ s, u i := Finset.sum_nonneg fun i hi => (h₂ i hi).1
    rw [Finset.sum_insert ha, Finset.prod_insert ha]
    calc
      _ ≤ (1 - u a) * (1 - ∑ i ∈ s, u i) := by
        nlinarith [mul_nonneg h₁.1 hs]
      _ ≤ _ := mul_le_mul_of_nonneg_left (ih h₂) (sub_nonneg.mpr h₁.2)

/-- One ordinary bottom uses a distinct prefix root and loses at most 2/M. -/
theorem ordinary_loss {M q : ℚ} (hM : 0 < M) (hq : M < q) :
    2 / (q+1) ≤ 2/M := by
  apply (div_le_div_iff₀ (by linarith) hM).2
  linarith

end Phantom167772161

open Finset

namespace Phantom167772161

/-- The finite identity needed to bound a row of phantom bottoms. -/
theorem geom_prefix (r : ℚ) (n : ℕ) :
    (1-r) * ∑ j ∈ range n, r^j = 1-r^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, mul_add, ih, pow_succ]
    ring

/-- Arbitrary, possibly sparse finite sets of exponents satisfy the same
geometric-series bound. This formulation does not use an infinite series. -/
theorem geom_subset (s : Finset ℕ) {r : ℚ} (hr : 0 ≤ r) (hr1 : r < 1) :
    (1-r) * ∑ j ∈ s, r^j ≤ 1 := by
  let n := s.sup id + 1
  have hsub : s ⊆ range n := by
    intro j hj
    have h : j ≤ s.sup id := Finset.le_sup (f := id) hj
    exact mem_range.mpr (Nat.lt_succ_of_le h)
  have hsum : ∑ j ∈ s, r^j ≤ ∑ j ∈ range n, r^j :=
    sum_le_sum_of_subset_of_nonneg hsub (fun j _ _ => pow_nonneg hr j)
  calc
    _ ≤ (1-r) * ∑ j ∈ range n, r^j :=
      mul_le_mul_of_nonneg_left hsum (sub_nonneg.mpr hr1.le)
    _ = 1 - r^n := geom_prefix r n
    _ ≤ 1 := sub_le_self _ (pow_nonneg hr n)

/-- Charge finite, distinctly indexed losses to one geometric progression. -/
theorem geometric_charge {ι : Type*} (s : Finset ι) (index : ι → ℕ)
    (inj : Set.InjOn index (↑s : Set ι)) (loss : ι → ℚ) {c r : ℚ}
    (hc : 0 ≤ c) (hr : 0 ≤ r) (hr1 : r < 1)
    (bound : ∀ x ∈ s, loss x ≤ c * r^(index x)) :
    (1-r) * ∑ x ∈ s, loss x ≤ c := by
  classical
  have hs : ∑ x ∈ s, loss x ≤ c * ∑ j ∈ s.image index, r^j := by
    rw [sum_image inj, mul_sum]
    exact sum_le_sum bound
  calc
    _ ≤ (1-r) * (c * ∑ j ∈ s.image index, r^j) :=
      mul_le_mul_of_nonneg_left hs (sub_nonneg.mpr hr1.le)
    _ = c * ((1-r) * ∑ j ∈ s.image index, r^j) := by ring
    _ ≤ c * 1 := mul_le_mul_of_nonneg_left (geom_subset _ hr hr1) hc
    _ = c := mul_one _

end Phantom167772161

open Finset

namespace Phantom167772161

/-- For fixed odd part, a finite collection of bottom primes belongs to a
dyadic progression. Its total loss is at most twice the first loss. -/
theorem dyadic_row (s : Finset ℕ) (exp : ℕ → ℕ) {M c : ℚ} (hM : 0 < M)
    (hc : 0 < c) (above : ∀ x ∈ s, M ≤ (x:ℚ)+1)
    (shape : ∀ x ∈ s, (x:ℚ)+1 = c * 2^(exp x)) :
    ∑ x ∈ s, 2/((x:ℚ)+1) ≤ 4/M := by
  classical
  by_cases ne : s.Nonempty
  · let exps := s.image exp
    have he : exps.Nonempty := ne.image exp
    let b := exps.min' he
    have ble (x : ℕ) (hx : x ∈ s) : b ≤ exp x :=
      exps.min'_le _ (mem_image_of_mem _ hx)
    have hmem : b ∈ exps := exps.min'_mem he
    obtain ⟨x₀,hx₀,hb⟩ := mem_image.mp hmem
    have hbase : M ≤ c * 2^b := by
      simpa [shape _ hx₀, hb] using above x₀ hx₀
    have hexp : Set.InjOn (fun x => exp x-b) (↑s : Set ℕ) := by
      intro x hx y hy hxy
      have hb₁ := ble x hx
      have hb₂ := ble y hy
      have ee : exp x = exp y := by
        change exp x - b = exp y - b at hxy
        omega
      have h : (x:ℚ)+1 = (y:ℚ)+1 := by rw [shape x hx,shape y hy,ee]
      exact_mod_cast (add_right_cancel h : (x:ℚ) = y)
    have major (x : ℕ) (hx : x ∈ s) :
        2/((x:ℚ)+1) ≤ (2/(c*2^b))*(1/2:ℚ)^(exp x-b) := by
      apply le_of_eq
      have eqp : (2:ℚ)^(exp x) = 2^b * 2^(exp x-b) := by
        rw [← pow_add, Nat.add_sub_of_le (ble x hx)]
      rw [shape x hx, eqp, div_pow, one_pow]
      ring
    have hc2 : 0 < c*2^b := mul_pos hc (pow_pos (by decide) _)
    have bound := geometric_charge s (fun x => exp x-b) hexp
      (fun x => 2/((x:ℚ)+1)) (le_of_lt (div_pos (by decide) hc2))
      (r := (1/2:ℚ)) (by norm_num) (by norm_num) major
    have hdiv : 2/(c*2^b) ≤ 2/M := (div_le_div_iff₀ hc2 hM).2 (by linarith)
    have h4 : (4:ℚ)/M = 2*(2/M) := by ring
    rw [h4]
    linarith
  · rw [Finset.not_nonempty_iff_eq_empty.mp ne, sum_empty]
    exact div_nonneg (by decide) hM.le

end Phantom167772161

open Finset

namespace Phantom167772161

/-- Bound a finite set of distinctly labelled geometric losses by the rectangle
of all its row and column labels. -/
theorem geom_rectangle {ι : Type*} (s : Finset ι) (i j : ι → ℕ)
    (inj : Set.InjOn (fun x => (i x,j x)) (s : Set ι))
    {r t : ℚ} (hr : 0 ≤ r) (ht : 0 ≤ t) :
    ∑ x ∈ s, r^(i x)*t^(j x) ≤
    (∑ b ∈ s.image i, r^b)*(∑ c ∈ s.image j, t^c) := by
  classical
  let ij := fun x => (i x,j x)
  have hs : s.image ij ⊆ (s.image i) ×ˢ (s.image j) := by
    intro p hp
    rcases mem_image.mp hp with ⟨x,hx,rfl⟩
    exact mem_product.mpr ⟨mem_image_of_mem i hx, mem_image_of_mem j hx⟩
  calc
    _ = ∑ p ∈ s.image ij, r^p.1*t^p.2 := (sum_image (f := fun p => r^p.1*t^p.2) inj).symm
    _ ≤ ∑ p ∈ (s.image i) ×ˢ (s.image j), r^p.1*t^p.2 :=
      sum_le_sum_of_subset_of_nonneg hs (fun p _ _ => mul_nonneg (pow_nonneg hr _) (pow_nonneg ht _))
    _ = _ := by rw [sum_product (s.image i) (s.image j) (fun p => r^p.1*t^p.2), sum_mul_sum]

/-- Every pair in the high-exponent part has b ≥ 1, j ≥ 2. After shifting
both indices, summing over their enclosing rectangle bounds this stratum. -/
theorem phantom_high_weights {ι : Type*} (s : Finset ι) (b j : ι → ℕ)
    (inj : Set.InjOn (fun x => (b x,j x)) (s : Set ι))
    (hb : ∀ x ∈ s, 1 ≤ b x) (hj : ∀ x ∈ s, 2 ≤ j x)
    (z : ℚ) (hz : 2 ≤ z) :
    (∑ x ∈ s, 2 / ((2:ℚ)^(b x)*z^(j x))) ≤ 2/(z*(z-1)) := by
  classical
  let B := fun x => b x - 1
  let J := fun x => j x - 2
  let R := (1/2:ℚ)
  let T := 1/z
  have hzpos : 0 < z := by linarith
  have ht : 0 ≤ T := one_div_nonneg.mpr hzpos.le
  have ht1 : T < 1 := (div_lt_iff₀ hzpos).2 (by linarith)
  have hbi : Set.InjOn (fun x => (B x,J x)) (s : Set ι) := by
    intro x hx y hy eq
    apply inj hx hy
    have e1 := congrArg Prod.fst eq
    have e2 := congrArg Prod.snd eq
    dsimp [B,J] at e1 e2
    have h1 := hb x hx; have h2 := hb y hy
    have h3 := hj x hx; have h4 := hj y hy
    exact Prod.ext (by change b x = b y; omega) (by change j x = j y; omega)
  let X := ∑ h ∈ s.image B, R^h
  let Y := ∑ h ∈ s.image J, T^h
  have hx : X ≤ 2 := by
    have h := geom_subset (s.image B) (r:=R) (by norm_num [R]) (by norm_num [R])
    dsimp [X,R] at *
    linarith
  have hy0 : 0 ≤ Y := sum_nonneg (fun _ _ => pow_nonneg ht _)
  have hy : Y ≤ z/(z-1) := by
    have h := geom_subset (s.image J) ht ht1
    change (1-1/z)*Y ≤ 1 at h
    apply (le_div_iff₀ (by linarith : 0 < z-1)).mpr
    have h' := mul_le_mul_of_nonneg_left h hzpos.le
    have e : z*(1-1/z) = z-1 := by field_simp [hzpos.ne']
    calc
      Y*(z-1) = z*((1-1/z)*Y) := by rw [←mul_assoc,e]; ring
      _ ≤ _ := by simpa using h'
  have hrect := geom_rectangle s B J hbi (r:=R) (t:=T) (by norm_num [R]) ht
  change _ ≤ X*Y at hrect
  have hbound : (∑ x ∈ s, R^(B x) * T^(J x)) ≤ 2*(z/(z-1)) :=
    hrect.trans ((mul_le_mul_of_nonneg_right hx hy0).trans (mul_le_mul_of_nonneg_left hy (by norm_num)))
  have heq : ∀ x ∈ s, 2 / ((2:ℚ)^(b x)*z^(j x)) =
      (1/z^2) * (R^(B x)*T^(J x)) := by
    intro x hx
    have e1 : B x + 1 = b x := Nat.sub_add_cancel (hb _ hx)
    have e2 : J x + 2 = j x := Nat.sub_add_cancel (hj _ hx)
    conv_lhs => rw [←e1,←e2,pow_add,pow_add]
    dsimp only [R,T]
    rw [one_div_pow,one_div_pow]
    field_simp [hzpos.ne']
  calc
    _ = (1/z^2) * (∑ x ∈ s, R^(B x)*T^(J x)) := by rw [mul_sum]; exact sum_congr rfl heq
    _ ≤ (1/z^2)*(2*(z/(z-1))) := mul_le_mul_of_nonneg_left hbound (one_div_nonneg.mpr (sq_nonneg _))
    _ = _ := by field_simp [hzpos.ne', (show 0 < z-1 by linarith).ne']

theorem phantom_high_weights_at_cutoff {z M : ℚ} (hz : 2 ≤ z)
    (hm : 0 < M) (hmz : 2*M ≤ z^2) :
    2/(z*(z-1)) ≤ 4/M := by
  have ha : 0 < z*(z-1) := by apply mul_pos <;> linarith
  apply (div_le_div_iff₀ ha hm).mpr
  nlinarith [sq_nonneg (z-1)]

end Phantom167772161

open Finset

namespace Phantom167772161

theorem phantom_all_weights (F : Finset ℕ) (b j : ℕ → ℕ) {M z : ℚ}
    (hM : 0 < M) (hz : 2 ≤ z) (hmz : 2*M ≤ z^2)
    (above : ∀ x ∈ F, M ≤ (x:ℚ)+1)
    (shape : ∀ x ∈ F, (x:ℚ)+1 = (2:ℚ)^(b x)*z^(j x))
    (hb : ∀ x ∈ F, 1 ≤ b x) :
    ∑ x ∈ F, 2/((x:ℚ)+1) ≤ 12/M := by
  classical
  let F0 := F.filter (fun x => j x = 0)
  let G := F.filter (fun x => j x ≠ 0)
  let F1 := G.filter (fun x => j x = 1)
  let H := G.filter (fun x => j x ≠ 1)
  let loss := fun (x : ℕ) => 2/((x:ℚ)+1)
  have hs0 : ∀ x ∈ F0, x ∈ F := fun _ hx => (mem_filter.mp hx).1
  have hs1 : ∀ x ∈ F1, x ∈ F := fun _ hx => (mem_filter.mp (mem_filter.mp hx).1).1
  have hsh : ∀ x ∈ H, x ∈ F := fun _ hx => (mem_filter.mp (mem_filter.mp hx).1).1
  have h0 : ∑ x ∈ F0, loss x ≤ 4/M :=
    dyadic_row F0 b hM (c:=1) (by decide) (fun _ hx => above _ (hs0 _ hx)) (by
      intro x hx
      rw [shape _ (hs0 _ hx), (mem_filter.mp hx).2]
      simp)
  have h1 : ∑ x ∈ F1, loss x ≤ 4/M :=
    dyadic_row F1 b hM (c:=z) (by linarith) (fun _ hx => above _ (hs1 _ hx)) (by
      intro x hx
      rw [shape _ (hs1 _ hx), (mem_filter.mp hx).2]
      simp [mul_comm])
  have hinj : Set.InjOn (fun x => (b x,j x)) (H : Set ℕ) := by
    intro x hx y hy heq
    have eb : b x = b y := congrArg Prod.fst heq
    have ej : j x = j y := congrArg Prod.snd heq
    have e : (x:ℚ)+1 = (y:ℚ)+1 := by rw [shape _ (hsh _ hx), shape _ (hsh _ hy), eb, ej]
    exact_mod_cast (add_right_cancel e : (x:ℚ) = y)
  have hj : ∀ x ∈ H, 2 ≤ j x := by
    intro x hx
    have h0 := (mem_filter.mp (mem_filter.mp hx).1).2
    have h1 := (mem_filter.mp hx).2
    change j x ≠ 0 at h0
    change j x ≠ 1 at h1
    omega
  have hh : ∑ x ∈ H, loss x ≤ 4/M := calc
    _ = ∑ x ∈ H, 2 / ((2:ℚ)^(b x)*z^(j x)) := sum_congr rfl (by
      intro x hx
      dsimp only [loss]
      rw [shape _ (hsh _ hx)])
    _ ≤ _ := (phantom_high_weights H b j hinj (fun x hx => hb x (hsh _ hx)) hj z hz).trans
      (phantom_high_weights_at_cutoff hz hM hmz)
  have hpart : (∑ x ∈ F0, loss x) + ∑ x ∈ G, loss x = ∑ x ∈ F, loss x :=
    sum_filter_add_sum_filter_not ..
  have hgpart : (∑ x ∈ F1, loss x) + ∑ x ∈ H, loss x = ∑ x ∈ G, loss x :=
    sum_filter_add_sum_filter_not ..
  change ∑ x ∈ F, loss x ≤ 12/M
  rw [←hpart, ←hgpart]
  have he : (12:ℚ)/M = 4/M+4/M+4/M := by ring
  linarith

end Phantom167772161

open Finset

namespace OMA.W95.SimplePart

def internals (z : ℕ) (X : Finset ℕ) : Finset ℕ :=
  X.filter fun x => ((children z x) ∩ X).Nonempty

def bottoms (z : ℕ) (X : Finset ℕ) : Finset ℕ := X \ internals z X

def charged (z : ℕ) (X : Finset ℕ) : Finset ℕ :=
  (bottoms z X).filter fun x => (children z x).Nonempty

private def pick (s : Finset ℕ) : ℕ := if h : s.Nonempty then s.min' h else 0

private theorem pick_mem {s : Finset ℕ} (hs : s.Nonempty) : pick s ∈ s := by
  simpa only [pick, dif_pos hs] using s.min'_mem hs

private theorem child_inj {z : ℕ} (C : OMA.W95.SimplePart z) {S : Finset ℕ}
    (sub : S ⊆ C.primes) (f : ℕ → ℕ) (choice : ∀ x ∈ S, f x ∈ children z x) :
    Set.InjOn f (↑S : Set ℕ) := by
  intro x hx y hy he
  have a := C.child_spec (sub hx) (choice x hx)
  have b := C.child_spec (sub hy) (choice y hy)
  have hq := C.elementary (f x) a.1
  have hqz : f x ≠ z := by
    intro eq
    exact C.disjoint (eq ▸ a.1)
  exact C.unique_parent hq.1 hq.2 hqz (sub hx) (sub hy) a.2.2.1 (he ▸ b.2.2.1)

theorem remainder_product {z : ℕ} (C : OMA.W95.SimplePart z) (X : Finset ℕ)
    (sub : X ⊆ C.primes) :
    ∏ x ∈ X, (1+1/(x:ℚ)) ≤ ∏ x ∈ bottoms z X, ((x+1:ℚ)/(x-1:ℚ)) := by
  let f := fun x => pick ((children z x) ∩ X)
  have hi : internals z X ⊆ X := filter_subset _ _
  have choice (x : ℕ) (hx : x ∈ internals z X) : f x ∈ children z x ∩ X :=
    pick_mem (mem_filter.mp hx).2
  apply Phantom167772161.forest_ratio_bound X (internals z X) hi f
  · exact fun x hx => (mem_inter.mp (choice x hx)).2
  · exact C.child_inj (hi.trans sub) f (fun x hx => (mem_inter.mp (choice x hx)).1)
  · exact fun x hx => (C.elementary _ (sub hx)).1.one_lt
  · intro x hx
    have a := C.child_spec (sub (hi hx)) (mem_inter.mp (choice x hx)).1
    have q := C.elementary (f x) a.1
    have p := C.elementary x (sub (hi hx))
    exact OMA.W95.two_mul_le q.1 q.2 p.1 p.2 a.2.2.1

/-- Each bottom with a simple child occupies a different root of the prefix. -/
theorem charged_card {z : ℕ} (C : OMA.W95.SimplePart z) (P : Finset ℕ)
    (hp : P ⊆ C.primes) : (charged z (C.primes \ P)).card ≤ (roots P).card := by
  let X := C.primes \ P
  let S := charged z X
  have parts (x : ℕ) (hx : x ∈ S) : x ∈ X ∧ x ∉ internals z X ∧ (children z x).Nonempty := by
    obtain ⟨hb, hn⟩ := mem_filter.mp hx
    exact ⟨(mem_sdiff.mp hb).1,(mem_sdiff.mp hb).2,hn⟩
  have ss : S ⊆ C.primes := fun x hx => (mem_sdiff.mp (parts _ hx).1).1
  let f := fun x => pick (children z x)
  have choice (x : ℕ) (hx : x ∈ S) : f x ∈ children z x := pick_mem (parts _ hx).2.2
  apply card_le_card_of_injOn f _ (C.child_inj ss f choice)
  intro x hx
  have hx' := parts x hx
  have a := C.child_spec (ss hx) (choice x hx)
  have hfP : f x ∈ P := by
    by_contra h
    exact hx'.2.1 (mem_filter.mpr ⟨hx'.1, ⟨f x, mem_inter.mpr ⟨choice x hx,
      mem_sdiff.mpr ⟨a.1,h⟩⟩⟩⟩)
  apply mem_filter.mpr
  refine ⟨hfP, ?_⟩
  intro t ht hd
  have q := C.elementary (f x) a.1
  have qz : f x ≠ z := by
    intro e
    exact C.disjoint (by simpa only [← e] using a.1)
  have xt := C.unique_parent q.1 q.2 qz (ss hx) (hp ht) a.2.2.1 hd
  exact (mem_sdiff.mp hx'.1).2 (xt ▸ ht)

theorem phantom_shape {z : ℕ} (C : OMA.W95.SimplePart z) (hz : z ≠ 2)
    {X : Finset ℕ} (sub : X ⊆ C.primes) {x : ℕ}
    (hx : x ∈ bottoms z X \ charged z X) :
    1 ≤ (x+1).factorization 2 ∧
    x+1 = 2^(x+1).factorization 2 * z^(x+1).factorization z := by
  obtain ⟨hb,hu⟩ := mem_sdiff.mp hx
  have hempty : children z x = ∅ := by
    apply not_nonempty_iff_eq_empty.mp
    intro hy
    exact hu (mem_filter.mpr ⟨hb, hy⟩)
  simpa [hempty] using C.factor_children hz (sub (mem_sdiff.mp hb).1)

end OMA.W95.SimplePart

open Finset

namespace OMA.W95.SimplePart

theorem remainder_of_phantom_bound (C : OMA.W95.SimplePart 167772161) (P : Finset ℕ)
    (hp : P ⊆ C.primes) (M : ℚ) (hm : 0 < M)
    (above : ∀x ∈ C.primes \ P, M < (x:ℚ))
    (hk : 2*((roots P).card:ℚ)+12 < M)
    (hphantom : ∑ x ∈ bottoms 167772161 (C.primes \ P) \ charged 167772161 (C.primes \ P),
      2/((x:ℚ)+1) ≤ 12/M) :
    ∏ x ∈ C.primes \ P, (1+1/(x:ℚ)) ≤ M/(M-(2*((roots P).card:ℚ)+12)) := by
  let X := C.primes \ P
  let B := bottoms 167772161 X
  let A := charged 167772161 X
  let K : ℚ := 2*((roots P).card:ℚ)+12
  let loss := fun (x : ℕ) => 2/((x:ℚ)+1)
  have ab : A ⊆ B := filter_subset _ _
  have bx : B ⊆ X := sdiff_subset
  have xs : X ⊆ C.primes := sdiff_subset
  have xgt (x : ℕ) (hx : x ∈ B) : (1:ℚ) < x := by
    exact_mod_cast (C.elementary x (xs (bx hx))).1.one_lt
  have hcard : (A.card:ℚ) ≤ (roots P).card := by exact_mod_cast C.charged_card P hp
  have a_sum : ∑ x ∈ A, loss x ≤ 2*((roots P).card:ℚ)/M := by
    calc
      _ ≤ ∑ _x ∈ A, 2/M := sum_le_sum fun x hx =>
        Phantom167772161.ordinary_loss hm (above x (bx (ab hx)))
      _ = (A.card:ℚ)*(2/M) := by simp
      _ ≤ (roots P).card*(2/M) := mul_le_mul_of_nonneg_right hcard (div_nonneg (by decide) hm.le)
      _ = _ := by ring
  have bound : ∑ x ∈ B, loss x ≤ K/M := by
    have hsplit := sum_sdiff (f := loss) ab
    change ∑ x ∈ B \ A, loss x ≤ 12/M at hphantom
    rw [←hsplit]
    calc
      _ ≤ 12/M + 2*((roots P).card:ℚ)/M := add_le_add hphantom a_sum
      _ = _ := by dsimp [K]; ring
  have hu (x : ℕ) (hx : x ∈ B) : 0 ≤ loss x ∧ loss x ≤ 1 := by
    have hx' := xgt x hx
    have hpos : 0 < (x:ℚ)+1 := by linarith
    exact ⟨div_nonneg (by decide) hpos.le, (div_le_iff₀ hpos).mpr (by linarith)⟩
  have lower : 1-K/M ≤ ∏ x ∈ B, (1-loss x) :=
    (sub_le_sub_left bound 1).trans (Phantom167772161.product_losses B loss hu)
  have hsafe : 0 < 1-K/M := sub_pos.mpr ((div_lt_iff₀ hm).mpr (by simpa using hk))
  have convert (x : ℕ) (hx : x ∈ B) : ((x+1:ℚ)/(x-1:ℚ)) = (1-loss x)⁻¹ := by
    have hx' := xgt x hx
    have h1 : (x:ℚ)-1 ≠ 0 := by linarith
    have h2 : (x:ℚ)+1 ≠ 0 := by linarith
    dsimp only [loss]
    have eqn : 1-(2:ℚ)/((x:ℚ)+1) = ((x:ℚ)-1)/((x:ℚ)+1) := by
      field_simp
      ring
    rw [eqn, inv_div]
  calc
    _ ≤ ∏ x ∈ B, ((x+1:ℚ)/(x-1:ℚ)) := C.remainder_product X xs
    _ = (∏ x ∈ B, (1-loss x))⁻¹ := by rw [prod_congr rfl convert, prod_inv_distrib]
    _ ≤ (1-K/M)⁻¹ := inv_anti₀ hsafe lower
    _ = M/(M-K) := by
      have eqn : 1-K/M = (M-K)/M := by rw [sub_div,div_self hm.ne']
      rw [eqn,inv_div]

/-- Uniform bound for every continuation of the current prime prefix. -/
theorem remainder_bound (C : OMA.W95.SimplePart 167772161) (P : Finset ℕ)
    (hp : P ⊆ C.primes) (M : ℚ) (hm : 0 < M) (hz : 2*M ≤ (167772161:ℚ)^2)
    (above : ∀x ∈ C.primes \ P, M < (x:ℚ)) (hk : 2*((roots P).card:ℚ)+12 < M) :
    ∏ x ∈ C.primes \ P, (1+1/(x:ℚ)) ≤ M/(M-(2*((roots P).card:ℚ)+12)) := by
  apply C.remainder_of_phantom_bound P hp M hm above hk
  let X := C.primes \ P
  let F := bottoms 167772161 X \ charged 167772161 X
  have fx : F ⊆ X := fun x h => (mem_sdiff.mp (mem_sdiff.mp h).1).1
  have shape (x : ℕ) (hx : x ∈ F) := C.phantom_shape (by decide) (X := X)
    (show X ⊆ C.primes from sdiff_subset) hx
  apply Phantom167772161.phantom_all_weights F
    (fun x => (x+1).factorization 2) (fun x => (x+1).factorization 167772161)
    hm (by norm_num : (2:ℚ) ≤ 167772161) hz
  · intro x hx
    have := above x (fx hx)
    linarith
  · intro x hx
    exact_mod_cast (shape x hx).2
  · exact fun x hx => (shape x hx).1

end OMA.W95.SimplePart

namespace OMA.W95.SimplePart

private theorem ratio_mul_den (S : Finset ℕ) (hS : ∀ p ∈ S, 0 < p) :
    (∏ p ∈ S, (1 + 1 / (p : ℚ))) * ((∏ p ∈ S, p : ℕ) : ℚ) =
    ((∏ p ∈ S, (p+1) : ℕ) : ℚ) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have h := ih (fun p hp => hS p (Finset.mem_insert_of_mem hp))
    have hA := hS a (Finset.mem_insert_self a s)
    have h0 : (a : ℚ) ≠ 0 := by exact_mod_cast hA.ne'
    have h1 : (1+1/(a:ℚ)) * a = a + 1 := by field_simp
    simp only [Finset.prod_insert ha, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    calc
      _ = ((1 + 1/(a:ℚ)) * a) * ((∏ p ∈ s, (1 + 1/(p:ℚ))) * ((∏ p ∈ s, p : ℕ) : ℚ)) := by ring
      _ = _ := by rw [h1, h]

/-- Consumes the forest bound in the exact units used by the finite checker's tail nodes. -/
theorem state_tail {C : OMA.W95.SimplePart 167772161}
    (remainder : ∀ (P : Finset ℕ), P ⊆ C.primes → ∀ M : ℚ, 0 < M →
      2*M ≤ (167772161:ℚ)^2 → (∀ x ∈ C.primes \ P, M < (x:ℚ)) →
      2*((roots P).card:ℚ)+12 < M →
      (∏ x ∈ C.primes \ P, (1 + 1/(x:ℚ))) ≤ M/(M-(2*((roots P).card:ℚ)+12)))
    {rs : List ℕ} {n d l : ℕ} (s : State C rs n d l)
    (ok : Phantom167.tailOK rs n d l = true) : False := by
  let P := primesBelow C l
  let X := C.primes \ P
  let M := l - 1
  let k := 2 * rs.length + 12
  have ok' : k < M ∧ 2*M ≤ 167772161^2 ∧
      n*M*1000000000000 < d*(M-k)*1999999999999 := by
    exact of_decide_eq_true ok
  have hroots : (roots P).card = rs.length := by
    rw [← s.rootset]
    exact List.toFinset_card_of_nodup s.nodup
  have kq : 2 * ((roots P).card : ℚ)+12 = (k:ℚ) := by rw [hroots]; norm_cast
  have hm : 0 < M := by omega
  have hx : ∀ x ∈ X, (M:ℚ) < (x:ℚ) := by
    intro x hx
    obtain ⟨hs, hh⟩ := Finset.mem_sdiff.mp hx
    have hxl : l ≤ x := by
      by_contra! h
      exact hh (Finset.mem_filter.mpr ⟨hs,h⟩)
    have : M < x := by dsimp [M] at *; omega
    exact_mod_cast this
  have hP : P ⊆ C.primes := Finset.filter_subset _ _
  have hR := remainder P hP (M:ℚ) (by exact_mod_cast hm)
    (by exact_mod_cast ok'.2.1) hx (by rw [kq]; exact_mod_cast ok'.1)
  rw [kq] at hR
  have hdiff : 0 < (M:ℚ) - (k:ℚ) := sub_pos.mpr (by exact_mod_cast ok'.1)
  have hR' := (le_div_iff₀ hdiff).mp hR
  let N := ∏ p ∈ X, (p+1)
  let D := ∏ p ∈ X, p
  have hXp : ∀ p ∈ X, 0 < p := by
    intro p hp
    exact (C.elementary p (Finset.mem_sdiff.mp hp).1).1.pos
  have hD : 0 < D := Finset.prod_pos hXp
  have hDq : 0 < (D : ℚ) := by exact_mod_cast hD
  have htrans : (N:ℚ) * ((M:ℚ)-(k:ℚ)) ≤ (D:ℚ)*M := by
    have he : (∏ p ∈ X, (1+1/(p:ℚ))) * (D:ℚ) = (N:ℚ) := ratio_mul_den X hXp
    change (∏ p ∈ X, (1+1/(p:ℚ))) * ((M:ℚ) - (k:ℚ)) ≤ (M:ℚ) at hR'
    rw [← he]
    calc
      _ = ((∏ p ∈ X, (1+1/(p:ℚ))) * ((M:ℚ) - (k:ℚ))) * D := by ring
      _ ≤ _ := by simpa [mul_comm] using mul_le_mul_of_nonneg_right hR' hDq.le
  have hdiffNat : (N * (M-k) : ℕ) ≤ D*M := by
    exact_mod_cast (show (N:ℚ) * ((M-k:ℕ):ℚ) ≤ (D:ℚ)*M from by rwa [Nat.cast_sub ok'.1.le])
  have hden : D*d = ∏ p ∈ C.primes, p := by rw [s.den]; exact Finset.prod_sdiff hP
  have hnum : N*n = ∏ p ∈ C.primes, (p+1) := by rw [s.num]; exact Finset.prod_sdiff hP
  have hw := C.window.1
  rw [← hden, ← hnum] at hw
  have a := Nat.mul_lt_mul_of_pos_right hw (Nat.sub_pos_of_lt ok'.1)
  have b := Nat.mul_le_mul_right (1000000000000*n) hdiffNat
  have c := Nat.mul_lt_mul_of_pos_right ok'.2.2 hD
  nlinarith only [a,b,c]

end OMA.W95.SimplePart

namespace OMA.W95.SimplePart

/-- The quantitative bound on the product over the as-yet-unseen simple primes. -/
abbrev RemainderPredicate (C : OMA.W95.SimplePart 167772161) : Prop :=
  ∀ P : Finset ℕ, P ⊆ C.primes → ∀ M : ℚ, 0 < M →
    2*M ≤ (167772161:ℚ)^2 → (∀ x ∈ C.primes \ P, M < (x:ℚ)) →
    2*((roots P).card:ℚ)+12 < M →
    (∏ x ∈ C.primes \ P, (1+1/(x:ℚ))) ≤ M/(M-(2*((roots P).card:ℚ)+12))

theorem complete_model (C : OMA.W95.SimplePart 167772161)
    (tailBound : RemainderPredicate C) : Phantom167.Model (State C) where
  abundantPrefix := state_over
  tail := state_tail tailBound
  step := state_step
  advance := state_advance

end OMA.W95.SimplePart

namespace Phantom167
structure Boundary where
  roots : List Nat
  num : Nat
  den : Nat
  low : Nat
  deriving DecidableEq

def segmentCheck (bs : List Boundary) : Cert → List Nat → Nat → Nat → Nat → Bool
  | .abundantPrefix, _, n, d, _ => decide (2*d ≤ n)
  | .tail, rs, n, d, l => tailOK rs n d l || decide (⟨rs,n,d,l⟩ ∈ bs)
  | .advance h ws t, rs, n, d, l => gap rs l h ws && segmentCheck bs t rs n d h
  | .choose t u, rs, n, d, l =>
      segmentCheck bs t (takeRoots rs l) (n*(l+1)) (d*l) (l+1) && segmentCheck bs u rs n d (l+1)

def Sealed (I : List Nat → Nat → Nat → Nat → Prop) (bs : List Boundary) : Prop :=
  ∀ s ∈ bs, ¬ I s.roots s.num s.den s.low

theorem sealed_nil {I} : Sealed I [] := by intro s h; cases h
theorem sealed_cons {I s bs} (h : ¬ I s.roots s.num s.den s.low) (t : Sealed I bs) :
    Sealed I (s::bs) := by
  intro a ha
  rcases List.mem_cons.mp ha with rfl | hmem
  · exact h
  · exact t a hmem

theorem segment_sound {I} (m : Model I) {bs} (sealed : Sealed I bs) (c : Cert) :
    ∀ {rs n d l}, segmentCheck bs c rs n d l = true → ¬ I rs n d l := by
  induction c with
  | abundantPrefix =>
    intro rs n d l ok i
    exact m.abundantPrefix i (of_decide_eq_true ok)
  | tail =>
    intro rs n d l ok i
    simp only [segmentCheck, Bool.or_eq_true, decide_eq_true_eq] at ok
    rcases ok with t | t
    · exact m.tail i t
    · exact sealed _ t i
  | advance h ws t ih =>
    intro rs n d l ok i
    simp only [segmentCheck, Bool.and_eq_true] at ok
    have hh : l ≤ h := by
      have hg := ok.1
      simp only [gap, Bool.and_eq_true, decide_eq_true_eq] at hg
      exact hg.1.1
    rcases m.advance i hh with next | ⟨y,b,j,k,hp,hz,hl,hh,hk,pos,hb,he⟩
    · exact ih ok.2 next
    · exact gap_sound ok.1 hp hz hl hh hk pos hb he
  | choose t u ih1 ih2 =>
    intro rs n d l ok i
    simp only [segmentCheck, Bool.and_eq_true] at ok
    exact (m.step i).elim (ih1 ok.1) (ih2 ok.2)

end Phantom167

namespace Phantom167
variable {I : List Nat → Nat → Nat → Nat → Prop}
def fragment11 : Cert := (.advance 1663 [3, 13] (.choose (.advance 8191 [3, 5, 7, 23] (.choose (.advance 16381 [3, 53] (.choose (.advance 32763 [3, 61, 181] .tail) (.advance 32765 [3, 61] .tail))) (.advance 26609 [3, 53, 61] .tail))) (.advance 8191 [3, 5, 7, 23] (.choose (.advance 16381 [3] (.choose .tail (.advance 16383 [] .tail))) (.advance 20193 [3, 5, 61] .tail)))))
def boundary11 : List Boundary := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 5000 in
theorem passed11 : segmentCheck boundary11 fragment11 [13, 631] 135905280 68043885 632 = true := by decide +kernel
theorem no_group_11 (model : Model I) : ¬ I [13, 631] 135905280 68043885 632 :=
  segment_sound model (bs:=boundary11) sealed_nil _ passed11

def fragment34 : Cert := (.advance 1039 [3, 5, 7, 11] (.choose (.advance 4157 [3, 17, 23, 31] .tail) (.advance 1279 [3] (.choose (.advance 1663 [] (.choose (.advance 2557 [3, 23] (.choose (.advance 5113 [3, 5, 17] (.choose .tail (.advance 5115 [] .tail))) (.advance 3327 [5] .tail))) (.advance 2557 [3, 23] (.choose (.advance 3301 [] (.choose .tail (.advance 5113 [3, 17] (.choose .tail (.advance 5115 [] .tail))))) (.advance 3301 [] (.choose .tail (.advance 5117 [3, 17] .tail))))))) (.advance 1663 [] (.choose (.advance 2539 [3, 23] (.choose .tail (.advance 3327 [3, 5] .tail))) (.advance 2539 [3, 23] (.choose .tail (.advance 3301 [3] (.choose .tail (.advance 4065 [3, 17] .tail)))))))))))
def boundary34 : List Boundary := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 5000 in
theorem passed34 : segmentCheck boundary34 fragment34 [5, 13, 127] 344064 173355 128 = true := by decide +kernel
theorem no_group_34 (model : Model I) : ¬ I [5, 13, 127] 344064 173355 128 :=
  segment_sound model (bs:=boundary34) sealed_nil _ passed34

def fragment7 : Cert := (.advance 103 [] (.choose .abundantPrefix (.advance 127 [] (.choose .abundantPrefix (.advance 157 [] (.choose .abundantPrefix (.advance 631 [3, 5, 7] (.choose .tail (.advance 1663 [3] (.choose (.advance 8191 [3, 5, 7, 23] (.choose .tail (.advance 10111 [] (.choose .tail (.advance 13305 [53] .tail))))) (.advance 2053 [23] (.choose (.advance 8191 [3, 5] (.choose .tail (.advance 8213 [3] .tail))) (.advance 8191 [3, 5, 7] (.choose .tail (.advance 10111 [5] (.choose .tail (.advance 10113 [] .tail)))))))))))))))))
def boundary7 : List Boundary := [⟨[13, 631],135905280,68043885,632⟩]
set_option maxHeartbeats 0 in
set_option maxRecDepth 5000 in
theorem passed7 : segmentCheck boundary7 fragment7 [13, 79] 215040 107835 80 = true := by decide +kernel
theorem no_group_7 (model : Model I) : ¬ I [13, 79] 215040 107835 80 :=
  segment_sound model (bs:=boundary7) (sealed_cons (s:=⟨[13, 631],135905280,68043885,632⟩) (no_group_11 model) sealed_nil) _ passed7

def fragment24 : Cert := (.advance 127 [] (.choose .abundantPrefix (.advance 823 [3, 5, 7, 11] (.choose (.advance 1279 [3] (.choose (.advance 2557 [5, 23] (.choose (.advance 5113 [3] (.choose .tail (.advance 5115 [] .tail))) (.advance 5117 [3] .tail))) (.advance 5119 [3, 5, 23] (.choose .tail (.advance 6585 [29] .tail))))) (.advance 1279 [3] (.choose (.advance 2557 [3, 23] (.choose (.advance 5113 [3, 5] (.choose .tail (.advance 5115 [] .tail))) (.advance 5117 [3, 5] .tail))) (.advance 3297 [3, 5, 23, 29] .tail)))))))
def boundary24 : List Boundary := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 5000 in
theorem passed24 : segmentCheck boundary24 fragment24 [5, 103] 279552 140595 104 = true := by decide +kernel
theorem no_group_24 (model : Model I) : ¬ I [5, 103] 279552 140595 104 :=
  segment_sound model (bs:=boundary24) sealed_nil _ passed24

def fragment75 : Cert := (.advance 1015423 [3] (.choose (.advance 1048573 [13] (.choose (.advance 4194271 [3, 5, 7, 89] (.choose (.advance 8123383 [3, 5, 17] (.choose (.advance 16246767 [3, 5, 7, 47] .tail) (.advance 16777085 [3, 7, 47] .tail))) (.advance 8123383 [3, 5, 17] (.choose (.advance 16246767 [3, 5, 7, 47] .tail) (.advance 16777169 [3, 7, 47, 71] .tail))))) (.advance 4194271 [3, 5, 7, 89] (.choose (.advance 8123383 [3, 5, 17] (.choose .tail (.advance 8388543 [7] .tail))) (.advance 8123383 [3, 5, 17] (.choose .tail (.advance 8123385 [] .tail))))))) (.advance 1048573 [13] (.choose (.advance 4194271 [3, 5, 7, 11, 89] (.choose (.advance 8388543 [3, 5, 7, 17] .tail) (.advance 8388585 [3, 5, 7, 17] .tail))) (.advance 4194271 [3, 5, 7, 11, 89] (.choose (.advance 8388543 [3, 5, 7, 17] .tail) (.advance 8388593 [3, 5, 17] .tail)))))))
def boundary75 : List Boundary := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 5000 in
theorem passed75 : segmentCheck boundary75 fragment75 [223, 7933, 131071, 155383, 524287] 109275164860688433792623288581116395520 54637814232545305763137979715691304535 524288 = true := by decide +kernel
theorem no_group_75 (model : Model I) : ¬ I [223, 7933, 131071, 155383, 524287] 109275164860688433792623288581116395520 54637814232545305763137979715691304535 524288 :=
  segment_sound model (bs:=boundary75) sealed_nil _ passed75

def fragment73 : Cert := (.advance 155383 [] (.choose (.advance 524287 [3, 5, 11, 13] (.choose .tail (.advance 1015423 [3] (.choose (.advance 4061693 [3, 5, 7, 13, 89] .tail) (.advance 4194271 [3, 5, 7, 11, 13, 89] (.choose .tail (.advance 4972257 [3, 5] .tail))))))) (.advance 524287 [3, 5, 11, 13] (.choose (.advance 1015423 [3, 5] (.choose (.advance 1048573 [13] (.choose (.advance 4194271 [3, 5, 7, 11] (.choose .tail (.advance 4194293 [3] .tail))) (.advance 4061693 [3, 5, 7, 11] .tail))) (.advance 1048573 [13] (.choose (.advance 4194271 [3, 5, 7, 11] (.choose .tail (.advance 4194293 [3] .tail))) (.advance 2097149 [3, 5] .tail))))) (.advance 1015423 [3, 5] (.choose (.advance 2030847 [3, 5, 13] .tail) (.advance 2097137 [3, 5, 13] .tail)))))))
def boundary73 : List Boundary := [⟨[223, 7933, 131071, 155383, 524287],109275164860688433792623288581116395520,54637814232545305763137979715691304535,524288⟩]
set_option maxHeartbeats 0 in
set_option maxRecDepth 5000 in
theorem passed73 : segmentCheck boundary73 fragment73 [223, 7933, 19423, 131071] 1341359704328596420621762560 670688293107341301315466335 131072 = true := by decide +kernel
theorem no_group_73 (model : Model I) : ¬ I [223, 7933, 19423, 131071] 1341359704328596420621762560 670688293107341301315466335 131072 :=
  segment_sound model (bs:=boundary73) (sealed_cons (s:=⟨[223, 7933, 131071, 155383, 524287],109275164860688433792623288581116395520,54637814232545305763137979715691304535,524288⟩) (no_group_75 model) sealed_nil) _ passed73

def fragment66 : Cert := (.advance 131071 [3, 5] (.choose .abundantPrefix (.advance 155383 [] (.choose .abundantPrefix (.advance 524287 [3, 7, 13] (.choose (.advance 1048573 [3, 5] (.choose (.advance 8662657 [3, 5, 7, 11, 17, 47] (.choose (.advance 17325313 [3] (.choose .tail (.advance 17325315 [] .tail))) (.advance 16777169 [3, 5] .tail))) (.advance 8388593 [3, 5, 7, 11, 17] .tail))) (.advance 4061633 [3, 5, 7, 11] .tail)))))))
def boundary66 : List Boundary := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 5000 in
theorem passed66 : segmentCheck boundary66 fragment66 [223, 19423, 63463] 649475496486740442187038720 324739195897423541480445255 63464 = true := by decide +kernel
theorem no_group_66 (model : Model I) : ¬ I [223, 19423, 63463] 649475496486740442187038720 324739195897423541480445255 63464 :=
  segment_sound model (bs:=boundary66) sealed_nil _ passed66

def fragment65 : Cert := (.advance 63463 [3, 5, 7, 17] (.choose .tail (.advance 131071 [3, 5] (.choose .tail (.advance 155383 [] (.choose (.advance 524287 [3, 5, 13] (.choose (.advance 1015423 [3] (.choose (.advance 1048573 [] (.choose (.advance 2097147 [3, 5, 89] .tail) (.advance 2030847 [3, 5, 89] .tail))) (.advance 1048573 [] (.choose (.advance 2097147 [3, 5, 89] .tail) (.advance 2097149 [3, 5, 89] .tail))))) (.advance 1015423 [3] (.choose (.advance 2030847 [3, 5, 89] .tail) (.advance 2486129 [3, 5, 7, 89] .tail))))) (.advance 524287 [3, 5, 13] (.choose (.advance 1015423 [3, 5] (.choose (.advance 1048573 [] (.choose (.advance 2097147 [3, 5] .tail) (.advance 2030847 [3, 5] .tail))) (.advance 1048573 [] (.choose (.advance 2097147 [3, 5] .tail) (.advance 2097149 [3, 5] .tail))))) (.advance 1015423 [3, 5] (.choose .tail (.advance 1243073 [3] .tail)))))))))))
def boundary65 : List Boundary := [⟨[223, 19423, 63463],649475496486740442187038720,324739195897423541480445255,63464⟩, ⟨[223, 7933, 19423, 131071],1341359704328596420621762560,670688293107341301315466335,131072⟩]
set_option maxHeartbeats 0 in
set_option maxRecDepth 5000 in
theorem passed65 : segmentCheck boundary65 fragment65 [223, 7933, 19423] 10233762392643710484480 5116984635101138324385 19424 = true := by decide +kernel
theorem no_group_65 (model : Model I) : ¬ I [223, 7933, 19423] 10233762392643710484480 5116984635101138324385 19424 :=
  segment_sound model (bs:=boundary65) (sealed_cons (s:=⟨[223, 19423, 63463],649475496486740442187038720,324739195897423541480445255,63464⟩) (no_group_66 model) (sealed_cons (s:=⟨[223, 7933, 19423, 131071],1341359704328596420621762560,670688293107341301315466335,131072⟩) (no_group_73 model) sealed_nil)) _ passed65

def fragment119 : Cert := (.advance 1769281 [3, 5, 13] (.choose (.advance 4194271 [3, 5, 7, 13, 233] (.choose (.advance 8388543 [3, 7, 29] .tail) (.advance 7077125 [3, 29] .tail))) (.advance 2031103 [5] (.choose (.advance 4194271 [3, 5, 7, 233] (.choose (.advance 8388543 [3, 5, 7, 17, 29] .tail) (.advance 8124413 [3, 5, 7, 17, 29] .tail))) (.advance 4194271 [3, 5, 7, 233] (.choose (.advance 7077127 [3, 7, 29] (.choose .tail (.advance 8388543 [5, 7, 17] .tail))) (.advance 7077127 [3, 7, 29] (.choose .tail (.advance 8388585 [3, 5, 7, 17] .tail)))))))))
def boundary119 : List Boundary := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 5000 in
theorem passed119 : segmentCheck boundary119 fragment119 [223, 607, 3967, 16381, 131071, 1048573] 642155575763906075484245391789501972480 321079115255671689580289154507962698365 1048574 = true := by decide +kernel
theorem no_group_119 (model : Model I) : ¬ I [223, 607, 3967, 16381, 131071, 1048573] 642155575763906075484245391789501972480 321079115255671689580289154507962698365 1048574 :=
  segment_sound model (bs:=boundary119) sealed_nil _ passed119

def fragment117 : Cert := (.advance 524287 [3, 5, 11, 13, 19] (.choose (.advance 1048573 [3, 13] (.choose .tail (.advance 1769281 [3, 5, 13] (.choose (.advance 4194271 [3, 7, 13, 233] (.choose (.advance 8388543 [3, 5, 7, 29] .tail) (.advance 7077125 [3, 5, 29] .tail))) (.advance 2031103 [5] (.choose (.advance 4194271 [3, 5, 7, 233] (.choose (.advance 8388543 [3, 5, 7, 17, 29] .tail) (.advance 8124413 [3, 5, 7, 17, 29] .tail))) (.advance 4194271 [3, 7, 233] (.choose (.advance 7077127 [3, 5, 7, 29] (.choose .tail (.advance 8388543 [5, 7, 17] .tail))) (.advance 7077127 [3, 5, 7, 29] (.choose .tail (.advance 8388593 [3, 5, 7, 17] .tail))))))))))) (.advance 1769281 [3, 5, 13] (.choose (.advance 3538563 [3, 7, 13, 233] .tail) (.advance 2031103 [5] (.choose (.advance 4062207 [3, 5, 7, 233] .tail) (.advance 4194271 [3, 7, 233] (.choose .tail (.advance 4194273 [] .tail)))))))))
def boundary117 : List Boundary := [⟨[223, 607, 3967, 16381, 131071, 1048573],642155575763906075484245391789501972480,321079115255671689580289154507962698365,1048574⟩]
set_option maxHeartbeats 0 in
set_option maxRecDepth 5000 in
theorem passed117 : segmentCheck boundary117 fragment117 [223, 607, 3967, 16381, 131071] 1168076415671388012061655040 584042293277432421551391615 131072 = true := by decide +kernel
theorem no_group_117 (model : Model I) : ¬ I [223, 607, 3967, 16381, 131071] 1168076415671388012061655040 584042293277432421551391615 131072 :=
  segment_sound model (bs:=boundary117) (sealed_cons (s:=⟨[223, 607, 3967, 16381, 131071, 1048573],642155575763906075484245391789501972480,321079115255671689580289154507962698365,1048574⟩) (no_group_119 model) sealed_nil) _ passed117

def fragment158 : Cert := (.advance 1073733343 [3, 5, 7, 37, 233, 1483] (.choose (.advance 2079833983 [3, 5, 47] (.choose .abundantPrefix (.advance 2147483647 [3, 5] (.choose .abundantPrefix (.advance 5091590143 [3, 5, 59] (.choose .abundantPrefix (.advance 478830393343 [3, 5, 7, 17, 31, 223, 20897, 85121] (.choose (.advance 957660786687 [3, 5, 7, 11, 3697] .tail) (.advance 549751471617 [5, 3697] .tail))))))))) (.advance 2079833983 [3, 5, 47] (.choose (.advance 2147483647 [3] (.choose (.advance 5091590143 [3, 5, 59, 9241] (.choose .abundantPrefix (.advance 478830393343 [3, 5, 7, 11, 13, 17, 31, 79, 223, 20897, 85121] (.choose (.advance 957660786687 [3, 5, 7, 11] .tail) (.advance 1099511627265 [3, 5, 7, 11] .tail))))) (.advance 5091590143 [3, 5, 59] (.choose (.advance 81465442289 [3, 5, 7, 11, 17, 31, 281, 20897, 85121] .tail) (.advance 66554687457 [3, 5, 7, 11, 17, 31, 85121] .tail))))) (.advance 2147483647 [3] (.choose (.advance 5091590143 [3, 5, 59, 9241] (.choose (.advance 81465442289 [3, 5, 7, 17, 31, 281, 20897, 85121] .tail) (.advance 68719476705 [3, 5, 7, 17, 31, 20897, 85121] .tail))) (.advance 5091590143 [3, 5, 59] (.choose (.advance 40732721145 [3, 5, 7, 17, 31, 281, 85121] .tail) (.advance 29926899585 [3, 5, 7, 17, 85121] .tail)))))))))
def boundary158 : List Boundary := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 5000 in
theorem passed158 : segmentCheck boundary158 fragment158 [155383, 524287, 16248703, 33554167, 233803903] 7657816376855481420890639447136205827038551663347177089454087350349987840 3828908192169149522513652846915340968148234585289043143407728575005069755 233803904 = true := by decide +kernel
theorem no_group_158 (model : Model I) : ¬ I [155383, 524287, 16248703, 33554167, 233803903] 7657816376855481420890639447136205827038551663347177089454087350349987840 3828908192169149522513652846915340968148234585289043143407728575005069755 233803904 :=
  segment_sound model (bs:=boundary158) sealed_nil _ passed158

def fragment172 : Cert := (.advance 1108813087 [3, 5] (.choose (.advance 2079833983 [3] (.choose (.advance 2147483647 [3, 5] (.choose (.advance 17179869177 [3, 5, 7, 11, 17, 59, 1447, 9241, 33601, 85121] .tail) (.advance 8319335933 [3, 5, 7, 59, 33601] .tail))) (.advance 2147483647 [3, 5] (.choose (.advance 8589934589 [3, 5, 7, 17, 59, 1447, 9241, 33601] .tail) (.advance 8870504697 [3, 5, 7, 17, 59, 1447, 33601] .tail))))) (.advance 2079833983 [3, 5, 13] (.choose (.advance 2147483647 [3, 5] (.choose (.advance 5091590143 [3, 5, 13, 59, 107, 9241, 19379, 33601] (.choose (.advance 10183180287 [3, 5, 7, 17, 1447] .tail) (.advance 8589934589 [3, 5, 17, 1447] .tail))) (.advance 5091590143 [3, 5, 13, 59, 107, 19379, 33601] (.choose (.advance 10183180287 [3, 5, 7, 17, 1447] .tail) (.advance 8319335933 [3, 5] .tail))))) (.advance 2147483647 [3, 5] (.choose (.advance 5091590143 [3, 5, 13, 59, 107, 9241, 19379, 33601] (.choose (.advance 10183180287 [3, 5, 7, 17, 19, 1447] .tail) (.advance 8589934589 [3, 5, 17, 19, 1447] .tail))) (.advance 5091590143 [3, 5, 13, 59, 107, 19379, 33601] (.choose (.advance 10183180287 [3, 5, 7, 17, 19, 1447] .tail) (.advance 8589866745 [3, 5, 17, 19, 1447] .tail)))))))))
def boundary172 : List Boundary := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 5000 in
theorem passed172 : segmentCheck boundary172 fragment172 [223, 8191, 155383, 524287, 16248703, 1073733343] 35168158638014018238047803307304353250399059608527865681916604545488650240 17584079395021336911879688486038132116702347953578101370028920410609312155 1073733344 = true := by decide +kernel
theorem no_group_172 (model : Model I) : ¬ I [223, 8191, 155383, 524287, 16248703, 1073733343] 35168158638014018238047803307304353250399059608527865681916604545488650240 17584079395021336911879688486038132116702347953578101370028920410609312155 1073733344 :=
  segment_sound model (bs:=boundary172) sealed_nil _ passed172

def fragment156 : Cert := (.advance 116916223 [3, 5, 11, 17, 23, 31] (.choose .abundantPrefix (.advance 233803903 [3, 7, 2239] (.choose .tail (.advance 1073733343 [3, 5, 7, 13, 19, 31, 37, 113, 233, 1483] (.choose .tail (.advance 1108813087 [3, 5] (.choose (.advance 2079833983 [3] (.choose (.advance 2147483647 [3] (.choose (.advance 8589934589 [3, 5, 7, 59, 1447, 9241, 33601] .tail) (.advance 8319335933 [3, 5, 7, 59, 33601] .tail))) (.advance 2147483647 [3] (.choose (.advance 8589934589 [3, 5, 7, 59, 1447, 9241, 33601] .tail) (.advance 8870504697 [3, 5, 7, 59, 1447, 33601] .tail))))) (.advance 2079833983 [3, 5, 13] (.choose (.advance 2147483647 [3] (.choose (.advance 5091590143 [3, 5, 13, 59, 107, 9241, 19379, 33601] (.choose (.advance 10183180287 [3, 5, 7, 1447] .tail) (.advance 8589934589 [3, 5, 1447] .tail))) (.advance 5091590143 [3, 5, 13, 59, 107, 19379, 33601] (.choose (.advance 10183180287 [3, 5, 7, 1447] .tail) (.advance 8319335933 [3, 5] .tail))))) (.advance 2147483647 [3] (.choose (.advance 5091590143 [3, 5, 13, 59, 107, 9241, 19379, 33601] (.choose (.advance 10183180287 [3, 5, 7, 19, 1447] .tail) (.advance 8589934589 [3, 5, 19, 1447] .tail))) (.advance 5091590143 [3, 5, 13, 59, 107, 19379, 33601] (.choose .tail (.advance 8589866753 [3, 5, 19, 1447] .tail)))))))))))))))
def boundary156 : List Boundary := [⟨[155383, 524287, 16248703, 33554167, 233803903],7657816376855481420890639447136205827038551663347177089454087350349987840,3828908192169149522513652846915340968148234585289043143407728575005069755,233803904⟩, ⟨[223, 8191, 155383, 524287, 16248703, 1073733343],35168158638014018238047803307304353250399059608527865681916604545488650240,17584079395021336911879688486038132116702347953578101370028920410609312155,1073733344⟩]
set_option maxHeartbeats 0 in
set_option maxRecDepth 5000 in
theorem passed156 : segmentCheck boundary156 fragment156 [223, 8191, 155383, 524287, 16248703, 33554167] 32753158719092566653166918235617681674975588360351660721003560960 16376579445592700488467264153906536659262846374677685100097446085 33554168 = true := by decide +kernel
theorem no_group_156 (model : Model I) : ¬ I [223, 8191, 155383, 524287, 16248703, 33554167] 32753158719092566653166918235617681674975588360351660721003560960 16376579445592700488467264153906536659262846374677685100097446085 33554168 :=
  segment_sound model (bs:=boundary156) (sealed_cons (s:=⟨[155383, 524287, 16248703, 33554167, 233803903],7657816376855481420890639447136205827038551663347177089454087350349987840,3828908192169149522513652846915340968148234585289043143407728575005069755,233803904⟩) (no_group_158 model) (sealed_cons (s:=⟨[223, 8191, 155383, 524287, 16248703, 1073733343],35168158638014018238047803307304353250399059608527865681916604545488650240,17584079395021336911879688486038132116702347953578101370028920410609312155,1073733344⟩) (no_group_172 model) sealed_nil)) _ passed156

def fragment202 : Cert := (.advance 2147483647 [3, 5, 17, 47] (.choose (.advance 4159668223 [3, 5] (.choose (.advance 5091590143 [3, 9241] (.choose (.advance 40732721145 [3, 5, 7, 11, 17, 31, 281, 33773, 85121] .tail) (.advance 33277345785 [3, 5, 7, 11, 17, 85121] .tail))) (.advance 5091590143 [3, 9241] (.choose (.advance 20366360573 [3, 5, 7, 17, 85121] .tail) (.advance 17179869177 [3, 5, 7, 17, 85121] .tail))))) (.advance 4159668223 [3, 5] (.choose (.advance 5091590143 [3] (.choose (.advance 20366360573 [3, 5, 7, 17, 85121] .tail) (.advance 16638672893 [3, 5, 7, 17, 85121] .tail))) (.advance 5091590143 [3] (.choose (.advance 20366360573 [3, 5, 7, 17, 85121] .tail) (.advance 17179733489 [3, 5, 7, 17, 85121] .tail)))))))
def boundary202 : List Boundary := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 5000 in
theorem passed202 : segmentCheck boundary202 fragment202 [126943, 155383, 16777183, 233803903, 1073733343] 8489883459199237206793384036921387645960742060824971661121412007260310061879132160 4244941738023405265267629771110361902151019315101056927419145715691986497296975365 1073733344 = true := by decide +kernel
theorem no_group_202 (model : Model I) : ¬ I [126943, 155383, 16777183, 233803903, 1073733343] 8489883459199237206793384036921387645960742060824971661121412007260310061879132160 4244941738023405265267629771110361902151019315101056927419145715691986497296975365 1073733344 :=
  segment_sound model (bs:=boundary202) sealed_nil _ passed202

def fragment217 : Cert := (.advance 1073733343 [3, 5, 7, 19, 31, 37, 233, 1483] (.choose (.advance 1108813087 [3] (.choose (.advance 2147483647 [3, 5, 17, 4021] (.choose (.advance 33277345663 [3, 5, 7, 17, 9241, 33601, 85121] (.choose .tail (.advance 34359738353 [3, 5, 33773] .tail))) (.advance 17741009393 [3, 5, 7, 17, 33601, 85121] .tail))) (.advance 2147483647 [3, 5, 13, 17, 4021] (.choose (.advance 5091590143 [3, 5, 13, 9241, 19379, 33601] (.choose (.advance 20366360573 [3, 5, 7, 17, 85121] .tail) (.advance 17179869177 [3, 5, 7, 17, 227, 85121] .tail))) (.advance 5091590143 [3, 5, 13, 19379, 33601] (.choose (.advance 20366360573 [3, 5, 7, 17, 85121] .tail) (.advance 17179733489 [3, 5, 7, 17, 227, 85121] .tail))))))) (.advance 1108813087 [3] (.choose (.advance 2147483647 [3, 17, 4021] (.choose (.advance 17179869177 [3, 5, 7, 17, 9241, 33601, 85121] .tail) (.advance 17741009393 [3, 5, 7, 17, 33601, 85121] .tail))) (.advance 2147483647 [3, 5, 13, 17, 4021] (.choose (.advance 5091590143 [3, 5, 13, 9241, 19379, 33601] (.choose (.advance 10183180287 [3, 5, 7] .tail) (.advance 17179869177 [3, 5, 7, 17, 227, 85121] .tail))) (.advance 5091590143 [3, 5, 13, 19379, 33601] (.choose (.advance 10183180287 [3, 5, 7] .tail) (.advance 8319336417 [3, 5, 7] .tail)))))))))
def boundary217 : List Boundary := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 5000 in
theorem passed217 : segmentCheck boundary217 fragment217 [223, 8191, 155383, 16777183, 33554167, 259979263] 8792092326582724860359129119230611185831898262878049865949590510098186240 4396046178002234807606305415859845772849517264095594760845943269615952155 259979264 = true := by decide +kernel
theorem no_group_217 (model : Model I) : ¬ I [223, 8191, 155383, 16777183, 33554167, 259979263] 8792092326582724860359129119230611185831898262878049865949590510098186240 4396046178002234807606305415859845772849517264095594760845943269615952155 259979264 :=
  segment_sound model (bs:=boundary217) sealed_nil _ passed217

def fragment230 : Cert := (.advance 1108813087 [3] (.choose (.advance 2147483647 [3, 5, 17] (.choose (.advance 4159668223 [3, 5, 7] (.choose (.advance 8319336447 [3, 5, 9241, 33601] .tail) (.advance 8589934589 [3, 5, 17, 53, 9241, 33601] .tail))) (.advance 4159668223 [3, 5, 7] (.choose (.advance 8319336447 [3, 5, 33601] .tail) (.advance 4435252349 [3, 33601] .tail))))) (.advance 2147483647 [3, 5, 13, 17] (.choose (.advance 4159668223 [3, 5, 13, 197] (.choose (.advance 5091590143 [3, 9241, 19379, 33601] (.choose .tail (.advance 8319336447 [3, 5, 7] .tail))) (.advance 5091590143 [3, 9241, 19379, 33601] (.choose .tail (.advance 8589934589 [3, 5, 7, 17, 53] .tail))))) (.advance 4159668223 [3, 5, 13, 197] (.choose .tail (.advance 4294933373 [3, 33601] .tail)))))))
def boundary230 : List Boundary := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 5000 in
theorem passed230 : segmentCheck boundary230 fragment230 [223, 8191, 126943, 155383, 16777183, 1073733343] 36311983307170256689954090915955738899726593362722342143274955782005719040 18155991767269194241242541494742976562504259456699732371102229699270616955 1073733344 = true := by decide +kernel
theorem no_group_230 (model : Model I) : ¬ I [223, 8191, 126943, 155383, 16777183, 1073733343] 36311983307170256689954090915955738899726593362722342143274955782005719040 18155991767269194241242541494742976562504259456699732371102229699270616955 1073733344 :=
  segment_sound model (bs:=boundary230) sealed_nil _ passed230

def fragment200 : Cert := (.advance 259979263 [] (.choose .abundantPrefix (.advance 1073733343 [3, 5, 37, 233, 1483] (.choose .tail (.advance 2147483647 [3, 5, 17, 47] (.choose (.advance 4159668223 [3, 5] (.choose (.advance 5091590143 [3, 5, 9241] (.choose (.advance 20366360573 [3, 5, 7, 17, 85121] .tail) (.advance 16638672893 [3, 5, 7, 85121] .tail))) (.advance 5091590143 [3, 5, 9241] (.choose (.advance 20366360573 [3, 5, 7, 17, 85121] .tail) (.advance 17179869177 [3, 5, 7, 17, 85121] .tail))))) (.advance 4159668223 [3, 5] (.choose (.advance 5091590143 [3, 5] (.choose (.advance 10183180287 [3, 5, 7] .tail) (.advance 8319336447 [3, 5] .tail))) (.advance 5091590143 [3, 5] (.choose (.advance 10183180287 [3, 5, 7] .tail) (.advance 14963449793 [3, 5, 7, 85121] .tail)))))))))))
def boundary200 : List Boundary := [⟨[126943, 155383, 16777183, 233803903, 1073733343],8489883459199237206793384036921387645960742060824971661121412007260310061879132160,4244941738023405265267629771110361902151019315101056927419145715691986497296975365,1073733344⟩]
set_option maxHeartbeats 0 in
set_option maxRecDepth 5000 in
theorem passed200 : segmentCheck boundary200 fragment200 [126943, 155383, 16777183, 33554167, 233803903] 7906882566924583844155429373460332480799573698276591530644886080077168640 3953441294989574767510623697852663128252150510986839054898517495038790555 233803904 = true := by decide +kernel
theorem no_group_200 (model : Model I) : ¬ I [126943, 155383, 16777183, 33554167, 233803903] 7906882566924583844155429373460332480799573698276591530644886080077168640 3953441294989574767510623697852663128252150510986839054898517495038790555 233803904 :=
  segment_sound model (bs:=boundary200) (sealed_cons (s:=⟨[126943, 155383, 16777183, 233803903, 1073733343],8489883459199237206793384036921387645960742060824971661121412007260310061879132160,4244941738023405265267629771110361902151019315101056927419145715691986497296975365,1073733344⟩) (no_group_202 model) sealed_nil) _ passed200

def fragment198 : Cert := (.advance 116916223 [3, 5, 11, 17, 23, 31, 59] (.choose .abundantPrefix (.advance 233803903 [3, 7, 19, 3041] (.choose .tail (.advance 259979263 [3] (.choose .tail (.advance 1073733343 [3, 5, 7, 19, 31, 37, 233, 1483] (.choose .tail (.advance 1108813087 [3] (.choose (.advance 2147483647 [3, 5, 17] (.choose (.advance 4159668223 [3, 5, 7] (.choose (.advance 8319336447 [3, 5, 9241, 33601] .tail) (.advance 4294967295 [3, 5, 9241, 33601] .tail))) (.advance 4159668223 [3, 5, 7] (.choose .tail (.advance 4435252349 [3, 5, 33601] .tail))))) (.advance 2147483647 [3, 5, 13, 17] (.choose (.advance 4159668223 [3, 5, 13, 197] (.choose .tail (.advance 4294967295 [3, 5, 9241, 33601] .tail))) (.advance 4159668223 [3, 5, 13, 197] (.choose .tail (.advance 4294933377 [5, 33601] .tail)))))))))))))))
def boundary198 : List Boundary := [⟨[126943, 155383, 16777183, 33554167, 233803903],7906882566924583844155429373460332480799573698276591530644886080077168640,3953441294989574767510623697852663128252150510986839054898517495038790555,233803904⟩, ⟨[223, 8191, 155383, 16777183, 33554167, 259979263],8792092326582724860359129119230611185831898262878049865949590510098186240,4396046178002234807606305415859845772849517264095594760845943269615952155,259979264⟩, ⟨[223, 8191, 126943, 155383, 16777183, 1073733343],36311983307170256689954090915955738899726593362722342143274955782005719040,18155991767269194241242541494742976562504259456699732371102229699270616955,1073733344⟩]
set_option maxHeartbeats 0 in
set_option maxRecDepth 5000 in
theorem passed198 : segmentCheck boundary198 fragment198 [223, 8191, 126943, 155383, 16777183, 33554167] 33818436868037001829342547562680272784493682784170240077107036160 16909218555643935368823264245732728970962261955852974169120339685 33554168 = true := by decide +kernel
theorem no_group_198 (model : Model I) : ¬ I [223, 8191, 126943, 155383, 16777183, 33554167] 33818436868037001829342547562680272784493682784170240077107036160 16909218555643935368823264245732728970962261955852974169120339685 33554168 :=
  segment_sound model (bs:=boundary198) (sealed_cons (s:=⟨[126943, 155383, 16777183, 33554167, 233803903],7906882566924583844155429373460332480799573698276591530644886080077168640,3953441294989574767510623697852663128252150510986839054898517495038790555,233803904⟩) (no_group_200 model) (sealed_cons (s:=⟨[223, 8191, 155383, 16777183, 33554167, 259979263],8792092326582724860359129119230611185831898262878049865949590510098186240,4396046178002234807606305415859845772849517264095594760845943269615952155,259979264⟩) (no_group_217 model) (sealed_cons (s:=⟨[223, 8191, 126943, 155383, 16777183, 1073733343],36311983307170256689954090915955738899726593362722342143274955782005719040,18155991767269194241242541494742976562504259456699732371102229699270616955,1073733344⟩) (no_group_230 model) sealed_nil))) _ passed198

def fragment197 : Cert := (.advance 33554167 [3, 5, 7] (.choose .tail (.advance 116916223 [3, 5, 11, 23, 31, 59] (.choose (.advance 259979263 [3, 5, 7, 19, 229] (.choose (.advance 1039917053 [3, 5, 7, 17, 37, 233, 1483] .tail) (.advance 935329785 [3, 5, 7, 17, 37, 233, 1483] .tail))) (.advance 233803903 [3, 7, 19, 229, 3041] (.choose (.advance 259979263 [] (.choose (.advance 1039917053 [3, 5, 7, 37, 233, 1483] .tail) (.advance 935215613 [3, 5, 7, 37, 233, 1483] .tail))) (.advance 259979263 [3] (.choose (.advance 1039917053 [3, 5, 7, 31, 37, 233, 1483] .tail) (.advance 1073739713 [3, 5, 7, 19, 31, 37, 233, 1483] .tail)))))))))
def boundary197 : List Boundary := [⟨[223, 8191, 126943, 155383, 16777183, 33554167],33818436868037001829342547562680272784493682784170240077107036160,16909218555643935368823264245732728970962261955852974169120339685,33554168⟩]
set_option maxHeartbeats 0 in
set_option maxRecDepth 5000 in
theorem passed197 : segmentCheck boundary197 fragment197 [223, 8191, 126943, 155383, 4194271, 16777183] 1007875887968284650340385360253315557831554124190182277120 503937962627531041638532234930246635863803799863455831555 16777184 = true := by decide +kernel
theorem no_group_197 (model : Model I) : ¬ I [223, 8191, 126943, 155383, 4194271, 16777183] 1007875887968284650340385360253315557831554124190182277120 503937962627531041638532234930246635863803799863455831555 16777184 :=
  segment_sound model (bs:=boundary197) (sealed_cons (s:=⟨[223, 8191, 126943, 155383, 16777183, 33554167],33818436868037001829342547562680272784493682784170240077107036160,16909218555643935368823264245732728970962261955852974169120339685,33554168⟩) (no_group_198 model) sealed_nil) _ passed197

def fragment252 : Cert := (.advance 116916223 [3, 5, 11, 17, 23, 31, 59] (.choose (.advance 259979263 [3, 5, 7] (.choose (.advance 519958527 [3, 5, 7, 37] .tail) (.advance 467664893 [3, 5, 7, 37] .tail))) (.advance 233803903 [3, 7, 3041] (.choose (.advance 259979263 [] (.choose (.advance 519958527 [3, 5, 7, 37] .tail) (.advance 467607807 [3, 5, 7, 37] .tail))) (.advance 259979263 [3, 13] (.choose (.advance 519958527 [3, 5, 7, 31, 37] .tail) (.advance 536866673 [3, 5, 7, 31, 37] .tail)))))))
def boundary252 : List Boundary := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 5000 in
theorem passed252 : segmentCheck boundary252 fragment252 [223, 8191, 126943, 155383, 524287, 33554167] 2015739761096796806266328578304933222672749061115991818240 1007869947871697851112625060222131985504495120298382283195 33554168 = true := by decide +kernel
theorem no_group_252 (model : Model I) : ¬ I [223, 8191, 126943, 155383, 524287, 33554167] 2015739761096796806266328578304933222672749061115991818240 1007869947871697851112625060222131985504495120298382283195 33554168 :=
  segment_sound model (bs:=boundary252) sealed_nil _ passed252

def fragment153 : Cert := (.advance 16248703 [3, 5, 7, 17, 37, 47] (.choose (.advance 16777183 [3, 1531] (.choose .abundantPrefix (.advance 33554167 [3, 5, 7] (.choose .tail (.advance 116916223 [3, 5, 11, 23, 31] (.choose (.advance 935329785 [3, 5, 7, 17, 37, 229, 233, 1483, 2239] .tail) (.advance 233803903 [3, 7, 229, 2239] (.choose (.advance 935215613 [3, 5, 7, 37, 233, 1483] .tail) (.advance 1039916993 [3, 5, 7, 13, 31, 37, 113, 233, 1483] .tail))))))))) (.advance 16777183 [3, 1531] (.choose .tail (.advance 33554167 [3, 5, 7] (.choose .tail (.advance 116916223 [3, 5, 11, 23, 31, 59] (.choose (.advance 259979263 [3, 5, 7, 229] (.choose (.advance 519958527 [3, 5, 7, 37] .tail) (.advance 467664893 [3, 7, 37] .tail))) (.advance 233803903 [3, 7, 229, 3041] (.choose (.advance 259979263 [] (.choose .tail (.advance 467607807 [3, 5, 7, 37] .tail))) (.advance 259979263 [3, 13] (.choose .tail (.advance 268433345 [3, 7] .tail)))))))))))))
def boundary153 : List Boundary := [⟨[223, 8191, 155383, 524287, 16248703, 33554167],32753158719092566653166918235617681674975588360351660721003560960,16376579445592700488467264153906536659262846374677685100097446085,33554168⟩, ⟨[223, 8191, 126943, 155383, 4194271, 16777183],1007875887968284650340385360253315557831554124190182277120,503937962627531041638532234930246635863803799863455831555,16777184⟩, ⟨[223, 8191, 126943, 155383, 524287, 33554167],2015739761096796806266328578304933222672749061115991818240,1007869947871697851112625060222131985504495120298382283195,33554168⟩]
set_option maxHeartbeats 0 in
set_option maxRecDepth 5000 in
theorem passed153 : segmentCheck boundary153 fragment153 [223, 8191, 126943, 155383, 524287, 4194271] 60074198862472072210711008489464951795936321863680 30037102332824946931706725433599111117987078037085 4194272 = true := by decide +kernel
theorem no_group_153 (model : Model I) : ¬ I [223, 8191, 126943, 155383, 524287, 4194271] 60074198862472072210711008489464951795936321863680 30037102332824946931706725433599111117987078037085 4194272 :=
  segment_sound model (bs:=boundary153) (sealed_cons (s:=⟨[223, 8191, 155383, 524287, 16248703, 33554167],32753158719092566653166918235617681674975588360351660721003560960,16376579445592700488467264153906536659262846374677685100097446085,33554168⟩) (no_group_156 model) (sealed_cons (s:=⟨[223, 8191, 126943, 155383, 4194271, 16777183],1007875887968284650340385360253315557831554124190182277120,503937962627531041638532234930246635863803799863455831555,16777184⟩) (no_group_197 model) (sealed_cons (s:=⟨[223, 8191, 126943, 155383, 524287, 33554167],2015739761096796806266328578304933222672749061115991818240,1007869947871697851112625060222131985504495120298382283195,33554168⟩) (no_group_252 model) sealed_nil))) _ passed153

def fragment263 : Cert := (.advance 16777183 [71, 1531] (.choose (.advance 67108351 [3, 5, 7, 11, 31] (.choose (.advance 116916223 [3, 5, 23] (.choose (.advance 233832447 [3, 5, 7, 19, 31, 2239] .tail) (.advance 134216703 [3, 31, 2239] .tail))) (.advance 116916223 [3, 5, 23] (.choose .tail (.advance 134217465 [3, 19, 2239] .tail))))) (.advance 67108351 [3, 5, 7, 11, 31] (.choose (.advance 116916223 [3, 5, 23] (.choose .tail (.advance 134216703 [3, 31, 2239] .tail))) (.advance 116916223 [3, 5, 23] (.choose .tail (.advance 129989625 [2239] .tail)))))))
def boundary263 : List Boundary := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 5000 in
theorem passed263 : segmentCheck boundary263 fragment263 [223, 8191, 131071, 155383, 524287, 16248703] 232728796643003937183489484345984981447659497717760 116364430144518490503847716247495256653699770201405 16248704 = true := by decide +kernel
theorem no_group_263 (model : Model I) : ¬ I [223, 8191, 131071, 155383, 524287, 16248703] 232728796643003937183489484345984981447659497717760 116364430144518490503847716247495256653699770201405 16248704 :=
  segment_sound model (bs:=boundary263) sealed_nil _ passed263

def fragment278 : Cert := (.advance 2096893 [3, 5, 13, 89] (.choose (.advance 4194271 [3, 5, 7] (.choose (.advance 16248703 [3, 5, 7, 17, 47] (.choose (.advance 33554167 [3, 5, 7] (.choose (.advance 67108335 [3, 5, 17, 31] .tail) (.advance 64994813 [3, 31] .tail))) (.advance 33554167 [3, 5, 7] (.choose (.advance 67108335 [3, 5, 17, 31, 59] .tail) (.advance 67108337 [3, 5, 31, 59] .tail))))) (.advance 16248703 [3, 5, 17, 47] (.choose (.advance 32497407 [3, 5, 7, 71] .tail) (.advance 33550289 [3, 5, 7, 71] .tail))))) (.advance 4194271 [3, 5, 7] (.choose (.advance 16248703 [3, 5, 7, 17, 47] (.choose (.advance 32497407 [3, 5, 7] .tail) (.advance 33554167 [3, 5, 7, 29] (.choose .tail (.advance 33554169 [] .tail))))) (.advance 16248703 [3, 5, 17, 47] (.choose (.advance 32497407 [3, 5, 7, 71] .tail) (.advance 33550305 [3, 5, 7, 29, 71] .tail)))))))
def boundary278 : List Boundary := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 5000 in
theorem passed278 : segmentCheck boundary278 fragment278 [223, 126943, 131071, 155383, 1048447] 28642332011964766758252075416573580662538240 14321184459960114479525576500500341033802435 1048448 = true := by decide +kernel
theorem no_group_278 (model : Model I) : ¬ I [223, 126943, 131071, 155383, 1048447] 28642332011964766758252075416573580662538240 14321184459960114479525576500500341033802435 1048448 :=
  segment_sound model (bs:=boundary278) sealed_nil _ passed278

def fragment301 : Cert := (.advance 2079833983 [3, 5, 17, 29, 43, 1483] (.choose (.advance 2147477503 [3] (.choose (.advance 2147483647 [] (.choose (.advance 8589934589 [3, 5, 37, 3623, 9241] .tail) (.advance 8589910013 [3, 5, 37, 3623] .tail))) (.advance 2147483647 [] (.choose (.advance 8589934589 [3, 5, 37, 3623, 9241] .tail) (.advance 8319335933 [3, 5, 37, 3623] .tail))))) (.advance 2147477503 [3] (.choose (.advance 2147483647 [] (.choose (.advance 8589934589 [3, 5, 37, 3623, 9241] .tail) (.advance 8589910013 [3, 5, 37, 3623] .tail))) (.advance 2147483647 [] (.choose (.advance 8589934589 [3, 5, 37, 3623, 9241] .tail) (.advance 5091622905 [3, 5, 37, 3623] .tail)))))))
def boundary301 : List Boundary := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 5000 in
theorem passed301 : segmentCheck boundary301 fragment301 [524221, 1048573, 16248703, 116916223, 536866807, 636452863] 578534433980584594209887355917907131003972188908245719829948210456796491644431019247406195671040 289267218679978751379322206221473212268767611276131823576837365612469728442682926260187173586565 636452864 = true := by decide +kernel
theorem no_group_301 (model : Model I) : ¬ I [524221, 1048573, 16248703, 116916223, 536866807, 636452863] 578534433980584594209887355917907131003972188908245719829948210456796491644431019247406195671040 289267218679978751379322206221473212268767611276131823576837365612469728442682926260187173586565 636452864 :=
  segment_sound model (bs:=boundary301) sealed_nil _ passed301

def fragment300 : Cert := (.advance 636452863 [5, 233] (.choose .tail (.advance 2079833983 [3, 17, 29, 43, 1483] (.choose (.advance 2147477503 [3] (.choose (.advance 2147483647 [] (.choose (.advance 8589934589 [3, 5, 37, 9241] .tail) (.advance 4294955007 [5, 37] .tail))) (.advance 2147483647 [] (.choose (.advance 4294967295 [3, 5, 37, 9241] .tail) (.advance 4159667967 [5] .tail))))) (.advance 2147477503 [3] (.choose (.advance 2147483647 [] (.choose (.advance 4294967295 [3, 5, 37, 9241] .tail) (.advance 4294955007 [3, 5, 37] .tail))) (.advance 2147483647 [] (.choose (.advance 4294967295 [3, 5, 37, 9241] .tail) (.advance 4294934457 [3, 5, 37] .tail)))))))))
def boundary300 : List Boundary := [⟨[524221, 1048573, 16248703, 116916223, 536866807, 636452863],578534433980584594209887355917907131003972188908245719829948210456796491644431019247406195671040,289267218679978751379322206221473212268767611276131823576837365612469728442682926260187173586565,636452864⟩]
set_option maxHeartbeats 0 in
set_option maxRecDepth 5000 in
theorem passed300 : segmentCheck boundary300 fragment300 [19423, 524221, 1048573, 16248703, 116916223, 536866807] 908998084075845393964457603443052667296933066999672924450770026634362810636092949135360 454499045406884675101732092014288279301475325873633195639874693457808718259600202725755 536866808 = true := by decide +kernel
theorem no_group_300 (model : Model I) : ¬ I [19423, 524221, 1048573, 16248703, 116916223, 536866807] 908998084075845393964457603443052667296933066999672924450770026634362810636092949135360 454499045406884675101732092014288279301475325873633195639874693457808718259600202725755 536866808 :=
  segment_sound model (bs:=boundary300) (sealed_cons (s:=⟨[524221, 1048573, 16248703, 116916223, 536866807, 636452863],578534433980584594209887355917907131003972188908245719829948210456796491644431019247406195671040,289267218679978751379322206221473212268767611276131823576837365612469728442682926260187173586565,636452864⟩) (no_group_301 model) sealed_nil) _ passed300

def fragment316 : Cert := (.advance 2079833983 [3, 5, 17, 43, 1483] (.choose (.advance 2147477503 [3, 7] (.choose (.advance 2147483647 [] (.choose (.advance 4294967295 [3, 5, 37, 9241] .tail) (.advance 4294955007 [3, 5, 37] .tail))) (.advance 2147483647 [] (.choose (.advance 4294967295 [3, 5, 37, 9241] .tail) (.advance 4159667967 [3, 5] .tail))))) (.advance 2147477503 [3, 7] (.choose (.advance 2147483647 [] (.choose (.advance 4294967295 [3, 5, 37, 9241] .tail) (.advance 4294955007 [3, 5, 37] .tail))) (.advance 2147483647 [] (.choose (.advance 4294967295 [3, 5, 37, 9241] .tail) (.advance 5091622905 [3, 5, 37, 3623] .tail)))))))
def boundary316 : List Boundary := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 5000 in
theorem passed316 : segmentCheck boundary316 fragment316 [524221, 1048573, 16248703, 67108351, 116916223, 636452863] 1077612594706329086766502718711392437216890094848712867028181430163580706305149375610880 538806301504087495912784576792569729997793682327862418167412174566548921402553624925795 636452864 = true := by decide +kernel
theorem no_group_316 (model : Model I) : ¬ I [524221, 1048573, 16248703, 67108351, 116916223, 636452863] 1077612594706329086766502718711392437216890094848712867028181430163580706305149375610880 538806301504087495912784576792569729997793682327862418167412174566548921402553624925795 636452864 :=
  segment_sound model (bs:=boundary316) sealed_nil _ passed316

def fragment331 : Cert := (.advance 554410111 [5, 233] (.choose (.advance 2079833983 [3, 19, 29, 43, 1483] (.choose .tail (.advance 2147477503 [3] (.choose .tail (.advance 2147483647 [] (.choose .tail (.advance 2217640445 [3] .tail))))))) (.advance 636452863 [] (.choose (.advance 2079833983 [3, 5, 13, 29, 43, 1483, 6917] (.choose .tail (.advance 2147477503 [3] (.choose .tail (.advance 2147483647 [] (.choose .tail (.advance 2545811453 [3] .tail))))))) (.advance 2079833983 [3, 13, 29, 43, 1483, 6917] (.choose .tail (.advance 2147467229 [3] .tail)))))))
def boundary331 : List Boundary := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 5000 in
theorem passed331 : segmentCheck boundary331 fragment331 [223, 19423, 524221, 1048573, 16248703, 536866807] 7774781403099756231987594839216263666682675853435644008232510371138592456048640 3887390763614427358825405196456682314322412945837578037736257469229131001431685 536866808 = true := by decide +kernel
theorem no_group_331 (model : Model I) : ¬ I [223, 19423, 524221, 1048573, 16248703, 536866807] 7774781403099756231987594839216263666682675853435644008232510371138592456048640 3887390763614427358825405196456682314322412945837578037736257469229131001431685 536866808 :=
  segment_sound model (bs:=boundary331) sealed_nil _ passed331

def fragment299 : Cert := (.advance 536866807 [3, 5, 7, 13, 17, 31, 2239] (.choose .tail (.advance 636452863 [5, 233] (.choose .tail (.advance 2079833983 [3, 17, 43, 1483] (.choose (.advance 2147477503 [3, 7] (.choose (.advance 2147483647 [] (.choose (.advance 4294967295 [3, 5, 37, 9241] .tail) (.advance 4294955007 [3, 5, 37] .tail))) (.advance 2147483647 [] (.choose (.advance 4294967295 [3, 5, 37, 9241] .tail) (.advance 4159667967 [5] .tail))))) (.advance 2147477503 [3, 7] (.choose (.advance 2147483647 [] (.choose (.advance 4294967295 [3, 5, 37, 9241] .tail) (.advance 4294955007 [3, 5, 37] .tail))) (.advance 2147483647 [] (.choose (.advance 4294967295 [3, 5, 37, 9241] .tail) (.advance 3741319137 [5] .tail)))))))))))
def boundary299 : List Boundary := [⟨[19423, 524221, 1048573, 16248703, 116916223, 536866807],908998084075845393964457603443052667296933066999672924450770026634362810636092949135360,454499045406884675101732092014288279301475325873633195639874693457808718259600202725755,536866808⟩, ⟨[524221, 1048573, 16248703, 67108351, 116916223, 636452863],1077612594706329086766502718711392437216890094848712867028181430163580706305149375610880,538806301504087495912784576792569729997793682327862418167412174566548921402553624925795,636452864⟩]
set_option maxHeartbeats 0 in
set_option maxRecDepth 5000 in
theorem passed299 : segmentCheck boundary299 fragment299 [19423, 524221, 1048573, 16248703, 67108351, 116916223] 1693153814932521203591445726782670958672738559392691910375599205668089673809920 846576915318373696926530404801666718243348812350086668032495243196901011351965 116916224 = true := by decide +kernel
theorem no_group_299 (model : Model I) : ¬ I [19423, 524221, 1048573, 16248703, 67108351, 116916223] 1693153814932521203591445726782670958672738559392691910375599205668089673809920 846576915318373696926530404801666718243348812350086668032495243196901011351965 116916224 :=
  segment_sound model (bs:=boundary299) (sealed_cons (s:=⟨[19423, 524221, 1048573, 16248703, 116916223, 536866807],908998084075845393964457603443052667296933066999672924450770026634362810636092949135360,454499045406884675101732092014288279301475325873633195639874693457808718259600202725755,536866808⟩) (no_group_300 model) (sealed_cons (s:=⟨[524221, 1048573, 16248703, 67108351, 116916223, 636452863],1077612594706329086766502718711392437216890094848712867028181430163580706305149375610880,538806301504087495912784576792569729997793682327862418167412174566548921402553624925795,636452864⟩) (no_group_316 model) sealed_nil)) _ passed299

def fragment298 : Cert := (.advance 116916223 [3] (.choose .tail (.advance 536866807 [3, 5, 7, 13, 17, 31, 2239] (.choose .tail (.advance 554410111 [5, 233] (.choose (.advance 2079833983 [3, 19, 43, 1483] (.choose .tail (.advance 2147477503 [3, 7] (.choose .tail (.advance 2147483647 [] (.choose .tail (.advance 2217640445 [3] .tail))))))) (.advance 636452863 [] (.choose (.advance 2079833983 [3, 5, 13, 43, 1483, 6917] (.choose .tail (.advance 2147477503 [3, 7] (.choose .tail (.advance 2147483647 [] (.choose .tail (.advance 2545811453 [3] .tail))))))) (.advance 2079833983 [3, 13, 43, 1483, 6917] (.choose .tail (.advance 2147467233 [3, 7] .tail)))))))))))
def boundary298 : List Boundary := [⟨[19423, 524221, 1048573, 16248703, 67108351, 116916223],1693153814932521203591445726782670958672738559392691910375599205668089673809920,846576915318373696926530404801666718243348812350086668032495243196901011351965,116916224⟩, ⟨[223, 19423, 524221, 1048573, 16248703, 536866807],7774781403099756231987594839216263666682675853435644008232510371138592456048640,3887390763614427358825405196456682314322412945837578037736257469229131001431685,536866808⟩]
set_option maxHeartbeats 0 in
set_option maxRecDepth 5000 in
theorem passed298 : segmentCheck boundary298 fragment298 [223, 19423, 524221, 1048573, 16248703, 67108351] 14481769569743555895129197182956156355791464488219290338829273221038080 7240884913964195515677327386821816149871252788845964242554219727033955 67108352 = true := by decide +kernel
theorem no_group_298 (model : Model I) : ¬ I [223, 19423, 524221, 1048573, 16248703, 67108351] 14481769569743555895129197182956156355791464488219290338829273221038080 7240884913964195515677327386821816149871252788845964242554219727033955 67108352 :=
  segment_sound model (bs:=boundary298) (sealed_cons (s:=⟨[19423, 524221, 1048573, 16248703, 67108351, 116916223],1693153814932521203591445726782670958672738559392691910375599205668089673809920,846576915318373696926530404801666718243348812350086668032495243196901011351965,116916224⟩) (no_group_299 model) (sealed_cons (s:=⟨[223, 19423, 524221, 1048573, 16248703, 536866807],7774781403099756231987594839216263666682675853435644008232510371138592456048640,3887390763614427358825405196456682314322412945837578037736257469229131001431685,536866808⟩) (no_group_331 model) sealed_nil)) _ passed298

def fragment297 : Cert := (.advance 67108351 [3, 5, 29, 31, 71, 97, 1447, 2693] (.choose .tail (.advance 116916223 [3] (.choose (.advance 636452863 [3, 5, 7, 11, 13, 17, 233, 2239] (.choose (.advance 1272905727 [3, 5, 17, 43, 1483, 8941] .tail) (.advance 1870659569 [3, 17, 43, 1483, 8941] .tail))) (.advance 554410111 [3, 5, 7, 11, 13, 17, 233, 2239] (.choose (.advance 1108820223 [3, 19, 43, 1483, 8941] .tail) (.advance 636452863 [] (.choose (.advance 1272905727 [3, 5, 13, 43, 1483, 8941] .tail) (.advance 1039916993 [3, 5, 13, 1483] .tail)))))))))
def boundary297 : List Boundary := [⟨[223, 19423, 524221, 1048573, 16248703, 67108351],14481769569743555895129197182956156355791464488219290338829273221038080,7240884913964195515677327386821816149871252788845964242554219727033955,67108352⟩]
set_option maxHeartbeats 0 in
set_option maxRecDepth 5000 in
theorem passed297 : segmentCheck boundary297 fragment297 [223, 19423, 131071, 524221, 1048573, 16248703] 215796829130054570482213557903435869737815413619742745863127040 107898418096492871888288946137594949246648197164701070401122205 16248704 = true := by decide +kernel
theorem no_group_297 (model : Model I) : ¬ I [223, 19423, 131071, 524221, 1048573, 16248703] 215796829130054570482213557903435869737815413619742745863127040 107898418096492871888288946137594949246648197164701070401122205 16248704 :=
  segment_sound model (bs:=boundary297) (sealed_cons (s:=⟨[223, 19423, 524221, 1048573, 16248703, 67108351],14481769569743555895129197182956156355791464488219290338829273221038080,7240884913964195515677327386821816149871252788845964242554219727033955,67108352⟩) (no_group_298 model) sealed_nil) _ passed297

def fragment364 : Cert := (.advance 16777183 [3, 1447] (.choose (.advance 17325313 [3] (.choose (.advance 33554167 [3, 5] (.choose (.advance 67108335 [3, 5, 17, 29, 31] .tail) (.advance 69301253 [3, 5, 29, 31] .tail))) (.advance 33554167 [3, 5] (.choose (.advance 67108335 [3, 5, 17, 29, 31] .tail) (.advance 67108733 [3, 5, 29, 31] .tail))))) (.advance 17325313 [3] (.choose (.advance 33554167 [3, 5] (.choose (.advance 67108335 [3, 5, 17, 29, 31] .tail) (.advance 69301253 [3, 5, 29, 31] .tail))) (.advance 33554167 [3, 5] (.choose (.advance 67108335 [3, 17, 29, 31] .tail) (.advance 64994813 [3, 31] .tail)))))))
def boundary364 : List Boundary := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 5000 in
theorem passed364 : segmentCheck boundary364 fragment364 [524221, 524287, 4194271, 8662657, 16248703] 7477453726292539464512524927336590664127411142453271133462094371880960 3738729228070049357888710903467251099917310432144450033214413966130495 16248704 = true := by decide +kernel
theorem no_group_364 (model : Model I) : ¬ I [524221, 524287, 4194271, 8662657, 16248703] 7477453726292539464512524927336590664127411142453271133462094371880960 3738729228070049357888710903467251099917310432144450033214413966130495 16248704 :=
  segment_sound model (bs:=boundary364) sealed_nil _ passed364

def fragment363 : Cert := (.advance 16248703 [] (.choose .tail (.advance 16777183 [3, 1447] (.choose (.advance 17325313 [3] (.choose (.advance 33554167 [3] (.choose (.advance 67108335 [5, 17, 29, 31] .tail) (.advance 69301253 [3, 5, 29, 31] .tail))) (.advance 33554167 [3] (.choose (.advance 67108335 [3, 5, 17, 29, 31] .tail) (.advance 67108733 [3, 5, 29, 31] .tail))))) (.advance 17325313 [3] (.choose (.advance 33554167 [3] (.choose (.advance 67108335 [3, 5, 17, 29, 31] .tail) (.advance 34650627 [3, 5, 31] .tail))) (.advance 33554167 [3] (.choose .tail (.advance 34650629 [3, 31] .tail)))))))))
def boundary363 : List Boundary := [⟨[524221, 524287, 4194271, 8662657, 16248703],7477453726292539464512524927336590664127411142453271133462094371880960,3738729228070049357888710903467251099917310432144450033214413966130495,16248704⟩]
set_option maxHeartbeats 0 in
set_option maxRecDepth 5000 in
theorem passed363 : segmentCheck boundary363 fragment363 [126943, 524221, 524287, 4194271, 8662657] 460187700280129385365905177873668611609111172340469192709898240 230094009846204300607175286757795443729712484260709918398681665 8662658 = true := by decide +kernel
theorem no_group_363 (model : Model I) : ¬ I [126943, 524221, 524287, 4194271, 8662657] 460187700280129385365905177873668611609111172340469192709898240 230094009846204300607175286757795443729712484260709918398681665 8662658 :=
  segment_sound model (bs:=boundary363) (sealed_cons (s:=⟨[524221, 524287, 4194271, 8662657, 16248703],7477453726292539464512524927336590664127411142453271133462094371880960,3738729228070049357888710903467251099917310432144450033214413966130495,16248704⟩) (no_group_364 model) sealed_nil) _ passed363

def fragment294 : Cert := (.advance 4194271 [3, 5, 7, 11, 41] (.choose .abundantPrefix (.advance 8662657 [3, 7, 17, 47] (.choose .abundantPrefix (.advance 16248703 [3, 5] (.choose .tail (.advance 67108351 [3, 5, 29, 31, 59, 71, 97, 1447, 2693] (.choose (.advance 116916223 [3] (.choose (.advance 259979263 [3, 5, 7, 13, 31] (.choose (.advance 519958527 [3, 5, 17] .tail) (.advance 467664893 [3, 17] .tail))) (.advance 259979263 [3, 5, 7, 13, 31, 3041] (.choose (.advance 519958527 [3, 5, 17] .tail) (.advance 536866807 [3, 5, 17] (.choose .tail (.advance 536866809 [] .tail))))))) (.advance 116916223 [3] (.choose (.advance 259979263 [3, 5, 7, 13] (.choose (.advance 519958527 [3, 5, 11, 17] .tail) (.advance 467664893 [3, 11, 17] .tail))) (.advance 259979263 [3, 5, 7, 11, 13, 3041] (.choose (.advance 519958527 [3, 5, 11, 17] .tail) (.advance 268434689 [3, 11, 17] .tail)))))))))))))
def boundary294 : List Boundary := [⟨[223, 19423, 131071, 524221, 1048573, 16248703],215796829130054570482213557903435869737815413619742745863127040,107898418096492871888288946137594949246648197164701070401122205,16248704⟩]
set_option maxHeartbeats 0 in
set_option maxRecDepth 5000 in
theorem passed294 : segmentCheck boundary294 fragment294 [223, 19423, 126943, 131071, 524221, 1048573] 13280864069531611289258119164669124979925501358123253760 6640432660778701653189731275018993777327839469076459235 1048574 = true := by decide +kernel
theorem no_group_294 (model : Model I) : ¬ I [223, 19423, 126943, 131071, 524221, 1048573] 13280864069531611289258119164669124979925501358123253760 6640432660778701653189731275018993777327839469076459235 1048574 :=
  segment_sound model (bs:=boundary294) (sealed_cons (s:=⟨[223, 19423, 131071, 524221, 1048573, 16248703],215796829130054570482213557903435869737815413619742745863127040,107898418096492871888288946137594949246648197164701070401122205,16248704⟩) (no_group_297 model) sealed_nil) _ passed294

def fragment385 : Cert := (.advance 16248703 [] (.choose (.advance 16777183 [71, 1447] (.choose (.advance 17325313 [3] (.choose (.advance 34650627 [3, 5, 31] .tail) (.advance 33554367 [3, 5] .tail))) (.advance 17325313 [3] (.choose (.advance 34650627 [3, 5, 31] .tail) (.advance 32497407 [5] .tail))))) (.advance 16777183 [71, 1447] (.choose (.advance 17325313 [3] (.choose (.advance 34650627 [3, 5, 31] .tail) (.advance 33554367 [3, 5] .tail))) (.advance 17325313 [3] (.choose (.advance 34650627 [3, 5, 31] .tail) (.advance 34650629 [3, 31] .tail)))))))
def boundary385 : List Boundary := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 5000 in
theorem passed385 : segmentCheck boundary385 fragment385 [126943, 131071, 524221, 524287, 8662657] 109718134703741050977596392859993012281776473328498769920 54859118508604785100241564447742037586439332189243355615 8662658 = true := by decide +kernel
theorem no_group_385 (model : Model I) : ¬ I [126943, 131071, 524221, 524287, 8662657] 109718134703741050977596392859993012281776473328498769920 54859118508604785100241564447742037586439332189243355615 8662658 :=
  segment_sound model (bs:=boundary385) sealed_nil _ passed385

def fragment397 : Cert := (.advance 1048573 [3, 5, 13, 211] (.choose (.advance 4194271 [3, 5, 7, 11, 13] (.choose (.advance 8662657 [3, 7, 17, 47, 137] (.choose (.advance 16248703 [] (.choose .tail (.advance 17325313 [3] (.choose .tail (.advance 17325315 [] .tail))))) (.advance 16248703 [3, 5] (.choose .tail (.advance 16777085 [3] .tail))))) (.advance 8662657 [3, 7, 17, 47, 137] (.choose (.advance 16248703 [] (.choose .tail (.advance 17325313 [3, 71] (.choose .tail (.advance 17325315 [] .tail))))) (.advance 16248703 [3, 5] (.choose .tail (.advance 16777169 [3, 71] .tail))))))) (.advance 4194271 [3, 5, 7, 11, 13] (.choose (.advance 8662657 [3, 5, 7, 17, 47, 137] (.choose .tail (.advance 16248703 [3, 5] (.choose .tail (.advance 16777085 [3] .tail))))) (.advance 8388593 [3, 5, 17, 137] .tail)))))
def boundary397 : List Boundary := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 5000 in
theorem passed397 : segmentCheck boundary397 fragment397 [223, 19423, 126943, 131071, 262111, 524287] 24160838577152383183195284128360271099985920 12080454992792483575739623550859296944542795 524288 = true := by decide +kernel
theorem no_group_397 (model : Model I) : ¬ I [223, 19423, 126943, 131071, 262111, 524287] 24160838577152383183195284128360271099985920 12080454992792483575739623550859296944542795 524288 :=
  segment_sound model (bs:=boundary397) sealed_nil _ passed397

def fragment292 : Cert := (.advance 524287 [3] (.choose (.advance 1048573 [3, 5, 13, 17, 211] (.choose .tail (.advance 4194271 [3, 5, 7, 11, 41] (.choose (.advance 8662657 [3, 5, 7, 17, 47] (.choose .tail (.advance 16248703 [3, 5] (.choose (.advance 16777183 [3, 1447] (.choose (.advance 33554167 [3, 5] (.choose (.advance 67108335 [3, 5, 17, 29, 31, 97, 2693] .tail) (.advance 67108733 [3, 5, 29, 31, 97, 2693] .tail))) (.advance 32497407 [3, 5] .tail))) (.advance 16777183 [3, 1447] (.choose (.advance 33554167 [3, 5] (.choose .tail (.advance 33554367 [5] .tail))) (.advance 33554167 [3, 5] (.choose .tail (.advance 33554169 [] .tail))))))))) (.advance 8662657 [3, 5, 17, 47] (.choose .tail (.advance 16248703 [3, 5] (.choose (.advance 16777183 [71, 1447] (.choose (.advance 33554367 [3, 5] .tail) (.advance 32497407 [3, 5] .tail))) (.advance 16777183 [71, 1447] (.choose (.advance 33554367 [3, 5] .tail) (.advance 33554369 [3, 5] .tail))))))))))) (.advance 4194271 [3, 5, 7, 11, 13, 17, 41, 211] (.choose (.advance 8388543 [3, 7, 17] .tail) (.advance 8387537 [3, 17] .tail)))))
def boundary292 : List Boundary := [⟨[223, 19423, 126943, 131071, 524221, 1048573],13280864069531611289258119164669124979925501358123253760,6640432660778701653189731275018993777327839469076459235,1048574⟩, ⟨[126943, 524221, 524287, 4194271, 8662657],460187700280129385365905177873668611609111172340469192709898240,230094009846204300607175286757795443729712484260709918398681665,8662658⟩, ⟨[126943, 131071, 524221, 524287, 8662657],109718134703741050977596392859993012281776473328498769920,54859118508604785100241564447742037586439332189243355615,8662658⟩]
set_option maxHeartbeats 0 in
set_option maxRecDepth 5000 in
theorem passed292 : segmentCheck boundary292 fragment292 [223, 19423, 126943, 131071, 524221] 24157797089752152666208263847994381020692480 12078934241697140178104361156112990601645985 524222 = true := by decide +kernel
theorem no_group_292 (model : Model I) : ¬ I [223, 19423, 126943, 131071, 524221] 24157797089752152666208263847994381020692480 12078934241697140178104361156112990601645985 524222 :=
  segment_sound model (bs:=boundary292) (sealed_cons (s:=⟨[223, 19423, 126943, 131071, 524221, 1048573],13280864069531611289258119164669124979925501358123253760,6640432660778701653189731275018993777327839469076459235,1048574⟩) (no_group_294 model) (sealed_cons (s:=⟨[126943, 524221, 524287, 4194271, 8662657],460187700280129385365905177873668611609111172340469192709898240,230094009846204300607175286757795443729712484260709918398681665,8662658⟩) (no_group_363 model) (sealed_cons (s:=⟨[126943, 131071, 524221, 524287, 8662657],109718134703741050977596392859993012281776473328498769920,54859118508604785100241564447742037586439332189243355615,8662658⟩) (no_group_385 model) sealed_nil))) _ passed292

def fragment148 : Cert := (.advance 262111 [3, 5] (.choose .abundantPrefix (.advance 524287 [3, 5, 11, 13] (.choose (.advance 1048447 [3, 211] (.choose .abundantPrefix (.advance 1048573 [13] (.choose .abundantPrefix (.advance 4194271 [3, 5, 7, 89] (.choose .tail (.advance 16248703 [3, 5, 17, 37, 47] (.choose .tail (.advance 16777183 [71, 1531] (.choose (.advance 67108351 [3, 5, 7, 11, 31, 59] (.choose (.advance 116916223 [3, 5, 23] (.choose .tail (.advance 134216703 [3, 31] .tail))) (.advance 116916223 [3, 5, 23] (.choose .tail (.advance 134217465 [3, 19] .tail))))) (.advance 67108351 [3, 5, 7, 11, 31, 59] (.choose (.advance 116916223 [3, 5, 23] (.choose .tail (.advance 134216703 [3, 31] .tail))) (.advance 116916223 [3, 5, 23] (.choose .tail (.advance 134217473 [3] .tail))))))))))))))) (.advance 1048447 [3, 211] (.choose .tail (.advance 4194271 [3, 5, 7, 13, 89] (.choose (.advance 16248703 [3, 5, 7, 17, 37, 47] (.choose .tail (.advance 16777085 [3, 1531] .tail))) (.advance 9944513 [3, 5, 17, 47] .tail)))))))))
def boundary148 : List Boundary := [⟨[223, 8191, 126943, 155383, 524287, 4194271],60074198862472072210711008489464951795936321863680,30037102332824946931706725433599111117987078037085,4194272⟩, ⟨[223, 8191, 131071, 155383, 524287, 16248703],232728796643003937183489484345984981447659497717760,116364430144518490503847716247495256653699770201405,16248704⟩, ⟨[223, 126943, 131071, 155383, 1048447],28642332011964766758252075416573580662538240,14321184459960114479525576500500341033802435,1048448⟩]
set_option maxHeartbeats 0 in
set_option maxRecDepth 5000 in
theorem passed148 : segmentCheck boundary148 fragment148 [223, 8191, 126943, 131071, 155383] 27318791215172108448155822145279098880 13659426237053579703624099740378236605 155384 = true := by decide +kernel
theorem no_group_148 (model : Model I) : ¬ I [223, 8191, 126943, 131071, 155383] 27318791215172108448155822145279098880 13659426237053579703624099740378236605 155384 :=
  segment_sound model (bs:=boundary148) (sealed_cons (s:=⟨[223, 8191, 126943, 155383, 524287, 4194271],60074198862472072210711008489464951795936321863680,30037102332824946931706725433599111117987078037085,4194272⟩) (no_group_153 model) (sealed_cons (s:=⟨[223, 8191, 131071, 155383, 524287, 16248703],232728796643003937183489484345984981447659497717760,116364430144518490503847716247495256653699770201405,16248704⟩) (no_group_263 model) (sealed_cons (s:=⟨[223, 126943, 131071, 155383, 1048447],28642332011964766758252075416573580662538240,14321184459960114479525576500500341033802435,1048448⟩) (no_group_278 model) sealed_nil))) _ passed148

def fragment412 : Cert := (.advance 1048447 [3, 5, 211] (.choose (.advance 1048573 [13] (.choose (.advance 2096893 [3, 5] (.choose (.advance 4194271 [3, 5, 7, 11] (.choose (.advance 8388543 [3, 7, 17] .tail) (.advance 8387573 [3, 17] .tail))) (.advance 4194271 [3, 5, 7, 11] (.choose (.advance 8388543 [3, 5, 7, 17] .tail) (.advance 8388585 [3, 5, 7, 17] .tail))))) (.advance 2096893 [3, 5] (.choose (.advance 4194271 [3, 5, 7, 11] (.choose (.advance 8388543 [3, 5, 7, 17] .tail) (.advance 8387573 [3, 5, 17] .tail))) (.advance 4193789 [3, 5, 7, 11] .tail))))) (.advance 1048573 [13] (.choose (.advance 4194271 [3, 5, 7, 11] (.choose (.advance 8388543 [3, 7, 17] .tail) (.advance 4194293 [3] .tail))) (.advance 4194271 [3, 5, 7, 11] (.choose .tail (.advance 4194297 [5] .tail)))))))
def boundary412 : List Boundary := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 5000 in
theorem passed412 : segmentCheck boundary412 fragment412 [223, 8191, 19423, 126943, 131071, 524287] 92177536996216820226450082897235804160 46089080552866852500427771252863469845 524288 = true := by decide +kernel
theorem no_group_412 (model : Model I) : ¬ I [223, 8191, 19423, 126943, 131071, 524287] 92177536996216820226450082897235804160 46089080552866852500427771252863469845 524288 :=
  segment_sound model (bs:=boundary412) sealed_nil _ passed412

def fragment427 : Cert := (.advance 524221 [3, 5, 13] (.choose (.advance 524287 [] (.choose (.advance 1048573 [3, 17, 211] (.choose (.advance 16248703 [3, 5, 7, 17, 41, 47, 89] (.choose (.advance 32497407 [3, 5, 7, 1447] .tail) (.advance 33554337 [3, 5, 7, 1447] .tail))) (.advance 16248703 [3, 5, 7, 17, 41, 47, 89] (.choose .tail (.advance 16777183 [1447] (.choose .tail (.advance 16777185 [] .tail))))))) (.advance 8387537 [3, 5, 7, 17, 41, 89, 211] .tail))) (.advance 524287 [] (.choose (.advance 1048573 [3, 211] (.choose (.advance 8388585 [3, 5, 7, 13, 17, 89, 137] .tail) (.advance 8388593 [3, 5, 7, 13, 17, 89, 137] .tail))) (.advance 4193777 [3, 5, 7, 13, 89, 211] .tail)))))
def boundary427 : List Boundary := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 5000 in
theorem passed427 : segmentCheck boundary427 fragment427 [223, 126943, 155383, 262111] 54630912803582700268272543748042260480 27315621841752567918888361323635891805 262112 = true := by decide +kernel
theorem no_group_427 (model : Model I) : ¬ I [223, 126943, 155383, 262111] 54630912803582700268272543748042260480 27315621841752567918888361323635891805 262112 :=
  segment_sound model (bs:=boundary427) sealed_nil _ passed427

def fragment426 : Cert := (.advance 262111 [3, 5] (.choose .tail (.advance 524287 [3, 5, 13] (.choose (.advance 1048447 [3, 211] (.choose (.advance 1048573 [] (.choose (.advance 2096893 [3, 5, 89] (.choose (.advance 4193787 [3, 5, 7] .tail) (.advance 4194293 [3, 5, 7] .tail))) (.advance 2096893 [3, 5, 89] (.choose (.advance 4193787 [3, 5, 7] .tail) (.advance 4193789 [3, 5, 7] .tail))))) (.advance 1048573 [] (.choose (.advance 4194293 [3, 5, 7, 89] .tail) (.advance 4194297 [3, 5, 7, 89] .tail))))) (.advance 1048447 [3, 211] (.choose (.advance 2096893 [3, 5, 89] (.choose (.advance 4193787 [3, 5, 7] .tail) (.advance 4193789 [3, 5, 7] .tail))) (.advance 2486129 [3, 5, 7, 89] .tail)))))))
def boundary426 : List Boundary := [⟨[223, 126943, 155383, 262111],54630912803582700268272543748042260480,27315621841752567918888361323635891805,262112⟩]
set_option maxHeartbeats 0 in
set_option maxRecDepth 5000 in
theorem passed426 : segmentCheck boundary426 fragment426 [223, 8191, 126943, 155383] 208425836297394626221891953623040 104213946922306076123811520018755 155384 = true := by decide +kernel
theorem no_group_426 (model : Model I) : ¬ I [223, 8191, 126943, 155383] 208425836297394626221891953623040 104213946922306076123811520018755 155384 :=
  segment_sound model (bs:=boundary426) (sealed_cons (s:=⟨[223, 126943, 155383, 262111],54630912803582700268272543748042260480,27315621841752567918888361323635891805,262112⟩) (no_group_427 model) sealed_nil) _ passed426

def fragment147 : Cert := (.advance 155383 [] (.choose .tail (.advance 262111 [3, 5] (.choose (.advance 524221 [3, 11, 13] (.choose .tail (.advance 524287 [3] (.choose .tail (.advance 4194271 [3, 5, 7, 11, 13, 211] (.choose (.advance 8388543 [3, 7, 17, 137] .tail) (.advance 8387553 [3, 17, 137] .tail))))))) (.advance 524287 [3, 11, 13] (.choose .tail (.advance 1048447 [3, 5, 211] (.choose (.advance 2096893 [3, 5, 13] (.choose (.advance 4193787 [3, 5, 7, 11] .tail) (.advance 4193789 [3, 5, 7, 11] .tail))) (.advance 4194271 [3, 5, 7, 11, 13] (.choose .tail (.advance 4194273 [] .tail)))))))))))
def boundary147 : List Boundary := [⟨[223, 8191, 126943, 131071, 155383],27318791215172108448155822145279098880,13659426237053579703624099740378236605,155384⟩, ⟨[223, 19423, 126943, 131071, 524221],24157797089752152666208263847994381020692480,12078934241697140178104361156112990601645985,524222⟩, ⟨[223, 19423, 126943, 131071, 262111, 524287],24160838577152383183195284128360271099985920,12080454992792483575739623550859296944542795,524288⟩, ⟨[223, 8191, 19423, 126943, 131071, 524287],92177536996216820226450082897235804160,46089080552866852500427771252863469845,524288⟩]
set_option maxHeartbeats 0 in
set_option maxRecDepth 5000 in
theorem passed147 : segmentCheck boundary147 fragment147 [223, 8191, 19423, 126943, 131071] 175814699165757790043735662264320 87908112451513870266529155315435 131072 = true := by decide +kernel
theorem no_group_147 (model : Model I) : ¬ I [223, 8191, 19423, 126943, 131071] 175814699165757790043735662264320 87908112451513870266529155315435 131072 :=
  segment_sound model (bs:=boundary147) (sealed_cons (s:=⟨[223, 8191, 126943, 131071, 155383],27318791215172108448155822145279098880,13659426237053579703624099740378236605,155384⟩) (no_group_148 model) (sealed_cons (s:=⟨[223, 19423, 126943, 131071, 524221],24157797089752152666208263847994381020692480,12078934241697140178104361156112990601645985,524222⟩) (no_group_292 model) (sealed_cons (s:=⟨[223, 19423, 126943, 131071, 262111, 524287],24160838577152383183195284128360271099985920,12080454992792483575739623550859296944542795,524288⟩) (no_group_397 model) (sealed_cons (s:=⟨[223, 8191, 19423, 126943, 131071, 524287],92177536996216820226450082897235804160,46089080552866852500427771252863469845,524288⟩) (no_group_412 model) sealed_nil)))) _ passed147

def fragment444 : Cert := (.advance 524221 [3, 13] (.choose (.advance 524287 [] (.choose (.advance 1048573 [3, 5, 17, 211] (.choose (.advance 4194293 [3, 5, 7, 11, 41] .tail) (.advance 4194297 [3, 5, 7, 11, 41] .tail))) (.advance 2096885 [3, 5, 17, 211] .tail))) (.advance 524287 [] (.choose (.advance 1048573 [3, 5, 211] (.choose (.advance 4194293 [3, 5, 7, 11, 13] .tail) (.advance 2097149 [3, 5, 13] .tail))) (.advance 2096889 [3, 5, 13, 211] .tail)))))
def boundary444 : List Boundary := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 5000 in
theorem passed444 : segmentCheck boundary444 fragment444 [223, 19423, 126943, 262111] 351586474820977065002011428126720 175795433488557743890183361909835 262112 = true := by decide +kernel
theorem no_group_444 (model : Model I) : ¬ I [223, 19423, 126943, 262111] 351586474820977065002011428126720 175795433488557743890183361909835 262112 :=
  segment_sound model (bs:=boundary444) sealed_nil _ passed444

def fragment464 : Cert := (.advance 4194271 [3, 5, 7, 13, 41] (.choose (.advance 14154247 [3, 5, 7, 47] (.choose (.advance 28308493 [3, 7, 1447] (.choose (.advance 33554167 [3] (.choose (.advance 67108335 [3, 5, 17, 29, 31] .tail) (.advance 56616987 [3, 5, 31] .tail))) (.advance 33554167 [3] (.choose (.advance 67108335 [3, 5, 17, 29, 31] .tail) (.advance 56616989 [3, 5, 31] .tail))))) (.advance 33554167 [3, 7, 1447] (.choose .tail (.advance 33554169 [] .tail))))) (.advance 14154247 [3, 5, 7, 47] (.choose (.advance 28308493 [3, 7, 71, 1447] (.choose .tail (.advance 28308495 [] .tail))) (.advance 28308497 [3, 7, 71, 1447] .tail)))))
def boundary464 : List Boundary := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 5000 in
theorem passed464 : segmentCheck boundary464 fragment464 [131071, 155383, 524221, 1048573, 1769281] 28761895844710142196945540011693578215087870935989317292523520 14380961884856982886240688702799959479565768523806176880447835 1769282 = true := by decide +kernel
theorem no_group_464 (model : Model I) : ¬ I [131071, 155383, 524221, 1048573, 1769281] 28761895844710142196945540011693578215087870935989317292523520 14380961884856982886240688702799959479565768523806176880447835 1769282 :=
  segment_sound model (bs:=boundary464) sealed_nil _ passed464

def fragment463 : Cert := (.advance 1769281 [3, 89] (.choose .tail (.advance 2031103 [5] (.choose (.advance 4194271 [3, 5, 7, 41] (.choose (.advance 16248823 [3, 5, 7, 17, 47] (.choose (.advance 32497647 [3, 5, 7, 1447] .tail) (.advance 33554167 [3, 5, 7, 1447] (.choose .tail (.advance 33554169 [] .tail))))) (.advance 16248823 [3, 5, 7, 17, 47] (.choose (.advance 32497647 [3, 5, 7, 71, 1447] .tail) (.advance 32497649 [3, 5, 7, 71, 1447] .tail))))) (.advance 4194271 [3, 5, 7, 41] (.choose (.advance 7077127 [3, 5] (.choose (.advance 28308509 [3, 7, 47, 197, 1447] .tail) (.advance 33554167 [3, 5, 7, 11, 17, 47, 1447] (.choose .tail (.advance 33554169 [] .tail))))) (.advance 7077127 [3, 5] (.choose (.advance 28308509 [3, 7, 47, 71, 197, 1447] .tail) (.advance 16777169 [3, 5, 7, 17, 47, 71, 1447] .tail)))))))))
def boundary463 : List Boundary := [⟨[131071, 155383, 524221, 1048573, 1769281],28761895844710142196945540011693578215087870935989317292523520,14380961884856982886240688702799959479565768523806176880447835,1769282⟩]
set_option maxHeartbeats 0 in
set_option maxRecDepth 5000 in
theorem passed463 : segmentCheck boundary463 fragment463 [223, 3967, 131071, 155383, 524221, 1048573] 16256253013770638144142957432276809584389526901867151360 8128138992538202177178576327219904288558893993552283035 1048574 = true := by decide +kernel
theorem no_group_463 (model : Model I) : ¬ I [223, 3967, 131071, 155383, 524221, 1048573] 16256253013770638144142957432276809584389526901867151360 8128138992538202177178576327219904288558893993552283035 1048574 :=
  segment_sound model (bs:=boundary463) (sealed_cons (s:=⟨[131071, 155383, 524221, 1048573, 1769281],28761895844710142196945540011693578215087870935989317292523520,14380961884856982886240688702799959479565768523806176880447835,1769282⟩) (no_group_464 model) sealed_nil) _ passed463

def fragment462 : Cert := (.advance 1048573 [3, 13, 17] (.choose .tail (.advance 1769281 [3, 89] (.choose (.advance 4194271 [3, 7, 13, 41] (.choose (.advance 14154247 [3, 5, 7, 47] (.choose .tail (.advance 16777085 [3, 1447] .tail))) (.advance 14154247 [3, 5, 47] (.choose .tail (.advance 14154249 [] .tail))))) (.advance 2031103 [5] (.choose (.advance 4194271 [3, 5, 7, 41] (.choose (.advance 16248823 [3, 5, 7, 17, 47] (.choose .tail (.advance 16777085 [3, 1447] .tail))) (.advance 16248823 [3, 5, 17, 47] (.choose .tail (.advance 16248825 [] .tail))))) (.advance 4194271 [3, 7, 41] (.choose (.advance 7077127 [3, 5] (.choose (.advance 14154255 [3, 7, 47, 197] .tail) (.advance 16777085 [3, 5, 7, 17, 47, 1447] .tail))) (.advance 7077127 [3, 5] (.choose (.advance 14154255 [3, 47, 197] .tail) (.advance 16777183 [3, 5, 17, 47, 71, 1447] (.choose .tail (.advance 16777185 [] .tail)))))))))))))
def boundary462 : List Boundary := [⟨[223, 3967, 131071, 155383, 524221, 1048573],16256253013770638144142957432276809584389526901867151360,8128138992538202177178576327219904288558893993552283035,1048574⟩]
set_option maxHeartbeats 0 in
set_option maxRecDepth 5000 in
theorem passed462 : segmentCheck boundary462 fragment462 [223, 3967, 131071, 155383, 524221, 524287] 15503200550243128424072080208241678302522785136640 7751619574925353005635827288343209570109943698295 524288 = true := by decide +kernel
theorem no_group_462 (model : Model I) : ¬ I [223, 3967, 131071, 155383, 524221, 524287] 15503200550243128424072080208241678302522785136640 7751619574925353005635827288343209570109943698295 524288 :=
  segment_sound model (bs:=boundary462) (sealed_cons (s:=⟨[223, 3967, 131071, 155383, 524221, 1048573],16256253013770638144142957432276809584389526901867151360,8128138992538202177178576327219904288558893993552283035,1048574⟩) (no_group_463 model) sealed_nil) _ passed462

def fragment502 : Cert := (.advance 1769281 [3, 89] (.choose (.advance 4194271 [3, 5, 7, 13] (.choose (.advance 8388543 [3, 5, 7, 137] .tail) (.advance 14154247 [3, 5, 7, 47, 137] (.choose .tail (.advance 14154249 [] .tail))))) (.advance 2031103 [5] (.choose (.advance 4194271 [3, 5, 7, 13] (.choose (.advance 16248823 [3, 5, 7, 17, 47, 137] (.choose .tail (.advance 16777085 [3] .tail))) (.advance 16248823 [3, 5, 7, 17, 47, 137] (.choose .tail (.advance 16248825 [] .tail))))) (.advance 4194271 [3, 5, 7, 13] (.choose (.advance 7077127 [3, 5] (.choose (.advance 14154255 [3, 7, 47, 137, 197] .tail) (.advance 8388543 [5, 7, 17, 137] .tail))) (.advance 7077127 [3, 5] (.choose .tail (.advance 8388585 [3, 5, 7, 17, 137] .tail)))))))))
def boundary502 : List Boundary := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 5000 in
theorem passed502 : segmentCheck boundary502 fragment502 [223, 3967, 131071, 155383, 262111, 1048573] 31010245685550469351043942131915122952469615738880 15505176237766518657548202622977531019472501089335 1048574 = true := by decide +kernel
theorem no_group_502 (model : Model I) : ¬ I [223, 3967, 131071, 155383, 262111, 1048573] 31010245685550469351043942131915122952469615738880 15505176237766518657548202622977531019472501089335 1048574 :=
  segment_sound model (bs:=boundary502) sealed_nil _ passed502

def fragment461 : Cert := (.advance 524287 [3] (.choose .tail (.advance 1769281 [3, 13, 17, 89] (.choose (.advance 4194271 [3, 7, 13, 41] (.choose (.advance 8388543 [3, 5, 7] .tail) (.advance 7077125 [3, 5] .tail))) (.advance 2031103 [5] (.choose (.advance 4194271 [3, 5, 7, 41] (.choose (.advance 8388543 [3, 5, 7, 17] .tail) (.advance 8124413 [3, 5, 17] .tail))) (.advance 4194271 [3, 7, 41] (.choose (.advance 7077127 [3, 5] (.choose .tail (.advance 8388543 [3, 5, 7, 17] .tail))) (.advance 7077127 [3, 5] (.choose .tail (.advance 8387537 [3, 5, 17] .tail)))))))))))
def boundary461 : List Boundary := [⟨[223, 3967, 131071, 155383, 524221, 524287],15503200550243128424072080208241678302522785136640,7751619574925353005635827288343209570109943698295,524288⟩]
set_option maxHeartbeats 0 in
set_option maxRecDepth 5000 in
theorem passed461 : segmentCheck boundary461 fragment461 [223, 3967, 131071, 155383, 524221] 29570008373724228714126739899142605404897280 14785069198598006446156069649530142021659785 524222 = true := by decide +kernel
theorem no_group_461 (model : Model I) : ¬ I [223, 3967, 131071, 155383, 524221] 29570008373724228714126739899142605404897280 14785069198598006446156069649530142021659785 524222 :=
  segment_sound model (bs:=boundary461) (sealed_cons (s:=⟨[223, 3967, 131071, 155383, 524221, 524287],15503200550243128424072080208241678302522785136640,7751619574925353005635827288343209570109943698295,524288⟩) (no_group_462 model) sealed_nil) _ passed461

def fragment524 : Cert := (.advance 1769281 [3, 89] (.choose (.advance 2096893 [] (.choose (.advance 4193787 [3, 5, 7, 13] .tail) (.advance 4194271 [3, 5, 7, 13] (.choose .tail (.advance 7077125 [3, 5] .tail))))) (.advance 2031103 [5] (.choose (.advance 2096893 [] (.choose (.advance 4194271 [3, 5, 7] (.choose (.advance 8388543 [3, 5, 7, 17] .tail) (.advance 8387573 [3, 5, 17] .tail))) (.advance 4194271 [3, 5, 7] (.choose (.advance 8388543 [3, 5, 7, 17] .tail) (.advance 8124413 [3, 5, 17] .tail))))) (.advance 2096893 [] (.choose (.advance 4193787 [3, 5, 7] .tail) (.advance 4194271 [3, 5, 7] (.choose .tail (.advance 4194293 [3] .tail)))))))))
def boundary524 : List Boundary := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 5000 in
theorem passed524 : segmentCheck boundary524 fragment524 [223, 3967, 131071, 155383, 1048447, 1048573] 124040982742201877404175768527660491809878462955520 62020882416066449660450879190316024374302815790295 1048574 = true := by decide +kernel
theorem no_group_524 (model : Model I) : ¬ I [223, 3967, 131071, 155383, 1048447, 1048573] 124040982742201877404175768527660491809878462955520 62020882416066449660450879190316024374302815790295 1048574 :=
  segment_sound model (bs:=boundary524) sealed_nil _ passed524

def fragment522 : Cert := (.advance 1048447 [3] (.choose (.advance 1048573 [13] (.choose .tail (.advance 1769281 [3, 89] (.choose (.advance 2096893 [] (.choose (.advance 4193787 [3, 5, 7, 13] .tail) (.advance 3538563 [3, 7, 13] .tail))) (.advance 2031103 [5] (.choose (.advance 2096893 [] (.choose (.advance 4193787 [3, 5, 7] .tail) (.advance 4062207 [3, 5, 7] .tail))) (.advance 2096893 [] (.choose (.advance 4193787 [3, 5, 7] .tail) (.advance 4193789 [3, 7] .tail))))))))) (.advance 1048573 [13] (.choose (.advance 1769281 [3, 89] (.choose (.advance 3538563 [3, 5, 7, 13] .tail) (.advance 2031103 [5] (.choose (.advance 4062207 [3, 5, 7] .tail) (.advance 4194271 [3, 5, 7] (.choose .tail (.advance 4194293 [3] .tail))))))) (.advance 1769281 [3, 89] (.choose (.advance 3538563 [3, 7, 13] .tail) (.advance 2031103 [5] (.choose (.advance 4062207 [3, 5, 7] .tail) (.advance 4194271 [3, 5, 7] (.choose .tail (.advance 4194297 [5] .tail)))))))))))
def boundary522 : List Boundary := [⟨[223, 3967, 131071, 155383, 1048447, 1048573],124040982742201877404175768527660491809878462955520,62020882416066449660450879190316024374302815790295,1048574⟩]
set_option maxHeartbeats 0 in
set_option maxRecDepth 5000 in
theorem passed522 : segmentCheck boundary522 fragment522 [223, 3967, 8191, 131071, 155383, 524287] 112828604807002728715549531138959605760 56414765710169998677154064269661852445 524288 = true := by decide +kernel
theorem no_group_522 (model : Model I) : ¬ I [223, 3967, 8191, 131071, 155383, 524287] 112828604807002728715549531138959605760 56414765710169998677154064269661852445 524288 :=
  segment_sound model (bs:=boundary522) (sealed_cons (s:=⟨[223, 3967, 131071, 155383, 1048447, 1048573],124040982742201877404175768527660491809878462955520,62020882416066449660450879190316024374302815790295,1048574⟩) (no_group_524 model) sealed_nil) _ passed522

def fragment460 : Cert := (.advance 524221 [3, 5, 11, 13] (.choose .tail (.advance 524287 [3] (.choose (.advance 1048573 [3, 13] (.choose .tail (.advance 1769281 [3, 89] (.choose (.advance 4194271 [3, 7, 13] (.choose (.advance 8388543 [3, 5, 7, 137] .tail) (.advance 7077125 [3, 5] .tail))) (.advance 2031103 [5] (.choose (.advance 4194271 [3, 5, 7, 13] (.choose (.advance 8388543 [3, 5, 7, 17, 137] .tail) (.advance 8124413 [3, 5, 17] .tail))) (.advance 4194271 [3, 7, 13] (.choose (.advance 7077127 [3, 5] (.choose .tail (.advance 8388543 [5, 7, 17, 137] .tail))) (.advance 7077127 [3, 5] (.choose .tail (.advance 8388593 [3, 5, 17, 137] .tail))))))))))) (.advance 1769281 [3, 13, 89] (.choose (.advance 3538563 [3, 7, 13] .tail) (.advance 2031103 [5] (.choose (.advance 4062207 [3, 5, 7, 13] .tail) (.advance 4193777 [3, 7, 13] .tail)))))))))
def boundary460 : List Boundary := [⟨[223, 3967, 131071, 155383, 524221],29570008373724228714126739899142605404897280,14785069198598006446156069649530142021659785,524222⟩, ⟨[223, 3967, 131071, 155383, 262111, 1048573],31010245685550469351043942131915122952469615738880,15505176237766518657548202622977531019472501089335,1048574⟩]
set_option maxHeartbeats 0 in
set_option maxRecDepth 5000 in
theorem passed460 : segmentCheck boundary460 fragment460 [223, 3967, 131071, 155383, 262111] 56407415891977499445133435642042122240 28203885763061774416049852351451281085 262112 = true := by decide +kernel
theorem no_group_460 (model : Model I) : ¬ I [223, 3967, 131071, 155383, 262111] 56407415891977499445133435642042122240 28203885763061774416049852351451281085 262112 :=
  segment_sound model (bs:=boundary460) (sealed_cons (s:=⟨[223, 3967, 131071, 155383, 524221],29570008373724228714126739899142605404897280,14785069198598006446156069649530142021659785,524222⟩) (no_group_461 model) (sealed_cons (s:=⟨[223, 3967, 131071, 155383, 262111, 1048573],31010245685550469351043942131915122952469615738880,15505176237766518657548202622977531019472501089335,1048574⟩) (no_group_502 model) sealed_nil)) _ passed460

def fragment555 : Cert := (.advance 524287 [3] (.choose (.advance 1048573 [3, 5, 13, 17] (.choose (.advance 1769281 [3] (.choose (.advance 3538563 [3, 5, 7, 11, 13] .tail) (.advance 2031103 [5] (.choose (.advance 4062207 [3, 5, 7, 11] .tail) (.advance 4194271 [3, 5, 7, 11, 41] (.choose .tail (.advance 4194293 [3] .tail))))))) (.advance 1769281 [3] (.choose (.advance 3538563 [3, 7, 11, 13] .tail) (.advance 2031103 [5] (.choose (.advance 4062207 [3, 5, 7, 11] .tail) (.advance 4194271 [3, 7, 11, 41] (.choose .tail (.advance 4194297 [5] .tail))))))))) (.advance 1769281 [3, 5, 13, 17] (.choose (.advance 3538563 [3, 7, 11, 13] .tail) (.advance 2031103 [5] (.choose (.advance 4062207 [3, 5, 7, 11] .tail) (.advance 2096885 [3] .tail)))))))
def boundary555 : List Boundary := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 5000 in
theorem passed555 : segmentCheck boundary555 fragment555 [223, 3967, 19423, 131071, 524221] 190302787762731225313589171981301841920 95152424644896844868203533523809824895 524222 = true := by decide +kernel
theorem no_group_555 (model : Model I) : ¬ I [223, 3967, 19423, 131071, 524221] 190302787762731225313589171981301841920 95152424644896844868203533523809824895 524222 :=
  segment_sound model (bs:=boundary555) sealed_nil _ passed555

def fragment577 : Cert := (.advance 1048573 [13] (.choose (.advance 1769281 [3] (.choose (.advance 2096893 [] (.choose .tail (.advance 3538563 [3, 5, 7, 11, 13] .tail))) (.advance 2031103 [5] (.choose .tail (.advance 2096893 [] (.choose .tail (.advance 2097147 [3, 5] .tail))))))) (.advance 1769281 [3] (.choose .tail (.advance 2031103 [5] (.choose .tail (.advance 2096893 [] (.choose .tail (.advance 2096895 [] .tail)))))))))
def boundary577 : List Boundary := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 5000 in
theorem passed577 : segmentCheck boundary577 fragment577 [223, 3967, 19423, 131071, 524287, 1048447] 761306988188567657650468998246794526720 380658706966209975370961734689986422005 1048448 = true := by decide +kernel
theorem no_group_577 (model : Model I) : ¬ I [223, 3967, 19423, 131071, 524287, 1048447] 761306988188567657650468998246794526720 380658706966209975370961734689986422005 1048448 :=
  segment_sound model (bs:=boundary577) sealed_nil _ passed577

def fragment554 : Cert := (.advance 524221 [3, 5, 11, 13] (.choose .tail (.advance 524287 [3] (.choose (.advance 1048573 [3, 5, 13] (.choose (.advance 1769281 [3] (.choose (.advance 3538563 [3, 5, 7, 11, 13] .tail) (.advance 2031103 [5] (.choose (.advance 4062207 [3, 5, 7, 11, 13] .tail) (.advance 4194271 [3, 5, 7, 11, 13] (.choose .tail (.advance 4194293 [3] .tail))))))) (.advance 1769281 [3] (.choose (.advance 3538563 [3, 7, 11, 13] .tail) (.advance 2031103 [5] (.choose (.advance 4062207 [3, 5, 7, 11, 13] .tail) (.advance 4194271 [3, 7, 11, 13] (.choose .tail (.advance 4194297 [5] .tail))))))))) (.advance 1769281 [3, 5, 13] (.choose .tail (.advance 2031103 [5] (.choose .tail (.advance 2096889 [13] .tail)))))))))
def boundary554 : List Boundary := [⟨[223, 3967, 19423, 131071, 524221],190302787762731225313589171981301841920,95152424644896844868203533523809824895,524222⟩]
set_option maxHeartbeats 0 in
set_option maxRecDepth 5000 in
theorem passed554 : segmentCheck boundary554 fragment554 [223, 3967, 19423, 131071, 262111] 363019460768016651940569399951360 181512042907279267462012268725995 262112 = true := by decide +kernel
theorem no_group_554 (model : Model I) : ¬ I [223, 3967, 19423, 131071, 262111] 363019460768016651940569399951360 181512042907279267462012268725995 262112 :=
  segment_sound model (bs:=boundary554) (sealed_cons (s:=⟨[223, 3967, 19423, 131071, 524221],190302787762731225313589171981301841920,95152424644896844868203533523809824895,524222⟩) (no_group_555 model) sealed_nil) _ passed554

def fragment459 : Cert := (.advance 262111 [3] (.choose .tail (.advance 524287 [3, 5, 11, 13] (.choose .tail (.advance 1048447 [3] (.choose (.advance 1769281 [3, 13, 89] (.choose (.advance 2096893 [] (.choose (.advance 4193787 [3, 5, 7, 13] .tail) (.advance 3538563 [3, 7, 13] .tail))) (.advance 2031103 [5] (.choose (.advance 2096893 [] (.choose (.advance 4193787 [3, 5, 7] .tail) (.advance 4062207 [3, 5, 7] .tail))) (.advance 2096893 [] (.choose (.advance 4193787 [3, 5, 7] .tail) (.advance 4193789 [3, 7] .tail))))))) (.advance 1769281 [3, 13, 89] (.choose (.advance 3538563 [3, 7, 13] .tail) (.advance 2031103 [5] (.choose (.advance 4062207 [3, 5, 7] .tail) (.advance 2486129 [3, 7] .tail)))))))))))
def boundary459 : List Boundary := [⟨[223, 3967, 131071, 155383, 262111],56407415891977499445133435642042122240,28203885763061774416049852351451281085,262112⟩, ⟨[223, 3967, 8191, 131071, 155383, 524287],112828604807002728715549531138959605760,56414765710169998677154064269661852445,524288⟩]
set_option maxHeartbeats 0 in
set_option maxRecDepth 5000 in
theorem passed459 : segmentCheck boundary459 fragment459 [223, 3967, 8191, 131071, 155383] 215203485120778520041560232427520 107602831483843770067070257835235 155384 = true := by decide +kernel
theorem no_group_459 (model : Model I) : ¬ I [223, 3967, 8191, 131071, 155383] 215203485120778520041560232427520 107602831483843770067070257835235 155384 :=
  segment_sound model (bs:=boundary459) (sealed_cons (s:=⟨[223, 3967, 131071, 155383, 262111],56407415891977499445133435642042122240,28203885763061774416049852351451281085,262112⟩) (no_group_460 model) (sealed_cons (s:=⟨[223, 3967, 8191, 131071, 155383, 524287],112828604807002728715549531138959605760,56414765710169998677154064269661852445,524288⟩) (no_group_522 model) sealed_nil)) _ passed459

def fragment599 : Cert := (.advance 524287 [] (.choose (.advance 1048573 [3, 17] (.choose (.advance 1769281 [3, 89] (.choose (.advance 3538563 [3, 5, 7, 13] .tail) (.advance 2031103 [5] (.choose (.advance 4062207 [3, 5, 7] .tail) (.advance 4194293 [3, 5, 7, 41] .tail))))) (.advance 1769281 [3, 89] (.choose (.advance 3538563 [3, 7, 13] .tail) (.advance 2031103 [5] (.choose (.advance 4062207 [3, 5, 7] .tail) (.advance 4194297 [3, 5, 7, 41] .tail))))))) (.advance 1769281 [3, 17, 89] (.choose .tail (.advance 2031103 [5] (.choose .tail (.advance 2096885 [3] .tail)))))))
def boundary599 : List Boundary := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 5000 in
theorem passed599 : segmentCheck boundary599 fragment599 [223, 3967, 155383, 524221] 225601260175508336747182769005909770240 112801986698796884483646799440991081335 524222 = true := by decide +kernel
theorem no_group_599 (model : Model I) : ¬ I [223, 3967, 155383, 524221] 225601260175508336747182769005909770240 112801986698796884483646799440991081335 524222 :=
  segment_sound model (bs:=boundary599) sealed_nil _ passed599

def fragment616 : Cert := (.advance 1048447 [3] (.choose (.advance 1048573 [] (.choose (.advance 1769281 [3, 89] (.choose .tail (.advance 2031103 [5] (.choose .tail (.advance 2096893 [] (.choose .tail (.advance 2097147 [5] .tail))))))) (.advance 1769281 [3, 89] (.choose .tail (.advance 2031103 [5] (.choose .tail (.advance 2096893 [] (.choose .tail (.advance 2096895 [] .tail))))))))) (.advance 1048573 [] (.choose (.advance 1769281 [3, 89] (.choose .tail (.advance 2031103 [5] (.choose .tail (.advance 2097147 [3, 5] .tail))))) (.advance 1769281 [3, 89] (.choose .tail (.advance 2031103 [5] (.choose .tail (.advance 2097149 [3] .tail)))))))))
def boundary616 : List Boundary := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 5000 in
theorem passed616 : segmentCheck boundary616 fragment616 [223, 3967, 8191, 155383, 524287] 860813940483114080166240929710080 430413788787527360569111887981795 524288 = true := by decide +kernel
theorem no_group_616 (model : Model I) : ¬ I [223, 3967, 8191, 155383, 524287] 860813940483114080166240929710080 430413788787527360569111887981795 524288 :=
  segment_sound model (bs:=boundary616) sealed_nil _ passed616

def fragment635 : Cert := (.advance 524287 [] (.choose (.advance 1048573 [3, 5, 17] (.choose (.advance 1769281 [3] (.choose .tail (.advance 2031103 [5] (.choose .tail (.advance 2097147 [3, 5] .tail))))) (.advance 1769281 [3] (.choose .tail (.advance 2031103 [5] (.choose .tail (.advance 2097149 [3] .tail))))))) (.advance 1769281 [3, 5, 17] (.choose .tail (.advance 2031103 [5] (.choose .tail (.advance 2096885 [3] .tail)))))))
def boundary635 : List Boundary := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 5000 in
theorem passed635 : segmentCheck boundary635 fragment635 [223, 3967, 19423, 524221] 1451895048238611032971108795023360 725960926863279023340048779087745 524222 = true := by decide +kernel
theorem no_group_635 (model : Model I) : ¬ I [223, 3967, 19423, 524221] 1451895048238611032971108795023360 725960926863279023340048779087745 524222 :=
  segment_sound model (bs:=boundary635) sealed_nil _ passed635

def fragment597 : Cert := (.advance 262111 [3] (.choose (.advance 524221 [3, 5, 13] (.choose .tail (.advance 524287 [] (.choose (.advance 1048573 [3] (.choose (.advance 1769281 [3, 89] (.choose (.advance 3538563 [3, 5, 7, 13] .tail) (.advance 2031103 [5] (.choose (.advance 4062207 [3, 5, 7, 13] .tail) (.advance 2097147 [5, 13] .tail))))) (.advance 1769281 [3, 89] (.choose .tail (.advance 2031103 [5] (.choose .tail (.advance 2097149 [3, 13] .tail))))))) (.advance 1769281 [3, 89] (.choose .tail (.advance 2031103 [5] (.choose .tail (.advance 2096889 [13] .tail))))))))) (.advance 524287 [3, 5, 13] (.choose .tail (.advance 1048447 [3] (.choose (.advance 1769281 [3, 89] (.choose .tail (.advance 2031103 [5] (.choose .tail (.advance 2096893 [] (.choose .tail (.advance 2096895 [] .tail))))))) (.advance 1243065 [3, 89] .tail)))))))
def boundary597 : List Boundary := [⟨[223, 3967, 155383, 524221],225601260175508336747182769005909770240,112801986698796884483646799440991081335,524222⟩, ⟨[223, 3967, 8191, 155383, 524287],860813940483114080166240929710080,430413788787527360569111887981795,524288⟩]
set_option maxHeartbeats 0 in
set_option maxRecDepth 5000 in
theorem passed597 : segmentCheck boundary597 fragment597 [223, 3967, 8191, 155383] 1641872292486408386547548160 820950717426766943618880285 155384 = true := by decide +kernel
theorem no_group_597 (model : Model I) : ¬ I [223, 3967, 8191, 155383] 1641872292486408386547548160 820950717426766943618880285 155384 :=
  segment_sound model (bs:=boundary597) (sealed_cons (s:=⟨[223, 3967, 155383, 524221],225601260175508336747182769005909770240,112801986698796884483646799440991081335,524222⟩) (no_group_599 model) (sealed_cons (s:=⟨[223, 3967, 8191, 155383, 524287],860813940483114080166240929710080,430413788787527360569111887981795,524288⟩) (no_group_616 model) sealed_nil)) _ passed597

def fragment458 : Cert := (.advance 155383 [] (.choose .tail (.advance 262111 [3] (.choose .tail (.advance 524287 [3, 5, 11, 13] (.choose (.advance 1048447 [3, 5] (.choose .tail (.advance 1048573 [13] (.choose (.advance 1769281 [3] (.choose .tail (.advance 2031103 [5] (.choose .tail (.advance 2097147 [3, 5] .tail))))) (.advance 1769281 [3] (.choose .tail (.advance 2031103 [5] (.choose .tail (.advance 2097149 [3] .tail))))))))) (.advance 1048447 [3, 5] (.choose (.advance 1769281 [3, 13] (.choose .tail (.advance 2031103 [5] (.choose .tail (.advance 2096893 [] (.choose .tail (.advance 2096895 [] .tail))))))) (.advance 1769281 [3, 13] (.choose .tail (.advance 2031103 [5] (.choose .tail (.advance 2097137 [3] .tail)))))))))))))
def boundary458 : List Boundary := [⟨[223, 3967, 8191, 131071, 155383],215203485120778520041560232427520,107602831483843770067070257835235,155384⟩, ⟨[223, 3967, 19423, 131071, 262111],363019460768016651940569399951360,181512042907279267462012268725995,262112⟩, ⟨[223, 3967, 19423, 131071, 524287, 1048447],761306988188567657650468998246794526720,380658706966209975370961734689986422005,1048448⟩]
set_option maxHeartbeats 0 in
set_option maxRecDepth 5000 in
theorem passed458 : segmentCheck boundary458 fragment458 [223, 3967, 8191, 19423, 131071] 1384978409107620604705505280 692500669209912088626621045 131072 = true := by decide +kernel
theorem no_group_458 (model : Model I) : ¬ I [223, 3967, 8191, 19423, 131071] 1384978409107620604705505280 692500669209912088626621045 131072 :=
  segment_sound model (bs:=boundary458) (sealed_cons (s:=⟨[223, 3967, 8191, 131071, 155383],215203485120778520041560232427520,107602831483843770067070257835235,155384⟩) (no_group_459 model) (sealed_cons (s:=⟨[223, 3967, 19423, 131071, 262111],363019460768016651940569399951360,181512042907279267462012268725995,262112⟩) (no_group_554 model) (sealed_cons (s:=⟨[223, 3967, 19423, 131071, 524287, 1048447],761306988188567657650468998246794526720,380658706966209975370961734689986422005,1048448⟩) (no_group_577 model) sealed_nil))) _ passed458

def fragment146 : Cert := (.advance 131071 [3] (.choose .tail (.advance 155383 [] (.choose .tail (.advance 262111 [3, 5] (.choose .tail (.advance 524287 [3, 13] (.choose (.advance 1048447 [3, 5, 211] (.choose (.advance 1048573 [] (.choose (.advance 2096893 [3, 5] (.choose .tail (.advance 2097147 [5] .tail))) (.advance 2096893 [3, 5] (.choose .tail (.advance 2096895 [] .tail))))) (.advance 1048573 [] (.choose (.advance 2097147 [3, 5] .tail) (.advance 2097149 [3, 5] .tail))))) (.advance 1048447 [3, 5, 211] (.choose (.advance 2096893 [3, 5] (.choose .tail (.advance 2096895 [] .tail))) (.advance 2031089 [3, 5] .tail)))))))))))
def boundary146 : List Boundary := [⟨[223, 8191, 19423, 126943, 131071],175814699165757790043735662264320,87908112451513870266529155315435,131072⟩, ⟨[223, 8191, 126943, 155383],208425836297394626221891953623040,104213946922306076123811520018755,155384⟩, ⟨[223, 19423, 126943, 262111],351586474820977065002011428126720,175795433488557743890183361909835,262112⟩]
set_option maxHeartbeats 0 in
set_option maxRecDepth 5000 in
theorem passed146 : segmentCheck boundary146 fragment146 [223, 8191, 19423, 126943] 1341359704328596420621762560 670690789354730415320926485 126944 = true := by decide +kernel
theorem no_group_146 (model : Model I) : ¬ I [223, 8191, 19423, 126943] 1341359704328596420621762560 670690789354730415320926485 126944 :=
  segment_sound model (bs:=boundary146) (sealed_cons (s:=⟨[223, 8191, 19423, 126943, 131071],175814699165757790043735662264320,87908112451513870266529155315435,131072⟩) (no_group_147 model) (sealed_cons (s:=⟨[223, 8191, 126943, 155383],208425836297394626221891953623040,104213946922306076123811520018755,155384⟩) (no_group_426 model) (sealed_cons (s:=⟨[223, 19423, 126943, 262111],351586474820977065002011428126720,175795433488557743890183361909835,262112⟩) (no_group_444 model) sealed_nil))) _ passed146

def fragment111 : Cert := (.advance 19423 [3] (.choose .abundantPrefix (.advance 126943 [3, 5, 7, 17, 181] (.choose (.advance 131071 [7] (.choose .abundantPrefix (.advance 524287 [3, 5, 11, 13, 19] (.choose (.advance 1048573 [3, 211] (.choose (.advance 8388585 [3, 5, 7, 13, 17, 29, 233] .tail) (.advance 8388593 [3, 5, 7, 13, 17, 29, 233] .tail))) (.advance 4062177 [3, 5, 7, 13, 211, 233] .tail))))) (.advance 131071 [7] (.choose .tail (.advance 524287 [3, 5, 11, 13, 19] (.choose (.advance 1048573 [3] (.choose (.advance 1769281 [3, 5, 13] (.choose (.advance 3538563 [3, 5, 7, 13, 233] .tail) (.advance 2031103 [5] (.choose .tail (.advance 2097147 [5, 233] .tail))))) (.advance 1769281 [3, 5, 13] (.choose .tail (.advance 2031103 [5] (.choose .tail (.advance 2097149 [3, 233] .tail))))))) (.advance 1769281 [3, 5, 13] (.choose .tail (.advance 2031103 [5] (.choose .tail (.advance 2096769 [233] .tail)))))))))))))
def boundary111 : List Boundary := [⟨[223, 607, 3967, 16381, 131071],1168076415671388012061655040,584042293277432421551391615,131072⟩]
set_option maxHeartbeats 0 in
set_option maxRecDepth 5000 in
theorem passed111 : segmentCheck boundary111 fragment111 [223, 607, 3967, 16381] 8911715817805389496320 4455923074344686632065 16382 = true := by decide +kernel
theorem no_group_111 (model : Model I) : ¬ I [223, 607, 3967, 16381] 8911715817805389496320 4455923074344686632065 16382 :=
  segment_sound model (bs:=boundary111) (sealed_cons (s:=⟨[223, 607, 3967, 16381, 131071],1168076415671388012061655040,584042293277432421551391615,131072⟩) (no_group_117 model) sealed_nil) _ passed111

def fragment145 : Cert := (.advance 126943 [3, 5, 7, 17] (.choose .tail (.advance 131071 [3] (.choose .tail (.advance 155383 [] (.choose .tail (.advance 262111 [3] (.choose (.advance 524221 [3, 5, 13] (.choose .tail (.advance 524287 [] (.choose (.advance 1048573 [3, 5] (.choose (.advance 1769281 [3] (.choose .tail (.advance 2031103 [5] (.choose .tail (.advance 2097147 [5, 13] .tail))))) (.advance 1769281 [3] (.choose .tail (.advance 2031103 [5] (.choose .tail (.advance 2097149 [3, 13] .tail))))))) (.advance 1048445 [3, 5] .tail))))) (.advance 524287 [3, 5, 13] (.choose (.advance 1048447 [3, 5] (.choose .tail (.advance 1048573 [] (.choose .tail (.advance 1048575 [] .tail))))) (.advance 1048447 [3, 5] (.choose .tail (.advance 1243073 [3] .tail)))))))))))))
def boundary145 : List Boundary := [⟨[223, 8191, 19423, 126943],1341359704328596420621762560,670690789354730415320926485,126944⟩, ⟨[223, 3967, 8191, 19423, 131071],1384978409107620604705505280,692500669209912088626621045,131072⟩, ⟨[223, 3967, 8191, 155383],1641872292486408386547548160,820950717426766943618880285,155384⟩, ⟨[223, 3967, 19423, 524221],1451895048238611032971108795023360,725960926863279023340048779087745,524222⟩]
set_option maxHeartbeats 0 in
set_option maxRecDepth 5000 in
theorem passed145 : segmentCheck boundary145 fragment145 [223, 3967, 8191, 19423] 10566546700345005834240 5283401127708738688395 19424 = true := by decide +kernel
theorem no_group_145 (model : Model I) : ¬ I [223, 3967, 8191, 19423] 10566546700345005834240 5283401127708738688395 19424 :=
  segment_sound model (bs:=boundary145) (sealed_cons (s:=⟨[223, 8191, 19423, 126943],1341359704328596420621762560,670690789354730415320926485,126944⟩) (no_group_146 model) (sealed_cons (s:=⟨[223, 3967, 8191, 19423, 131071],1384978409107620604705505280,692500669209912088626621045,131072⟩) (no_group_458 model) (sealed_cons (s:=⟨[223, 3967, 8191, 155383],1641872292486408386547548160,820950717426766943618880285,155384⟩) (no_group_597 model) (sealed_cons (s:=⟨[223, 3967, 19423, 524221],1451895048238611032971108795023360,725960926863279023340048779087745,524222⟩) (no_group_635 model) sealed_nil)))) _ passed145

def fragment110 : Cert := (.advance 16381 [3] (.choose .tail (.advance 19423 [3] (.choose .tail (.advance 126943 [3, 5, 7, 17] (.choose (.advance 131071 [3] (.choose (.advance 262111 [3, 5] (.choose (.advance 524221 [3, 11, 13] (.choose .tail (.advance 524223 [] .tail))) (.advance 524285 [3, 11, 13] .tail))) (.advance 262111 [3, 5] (.choose (.advance 524221 [3, 11, 13] (.choose .tail (.advance 524223 [] .tail))) (.advance 507773 [3, 11, 13] .tail))))) (.advance 131071 [3] (.choose (.advance 262111 [3] (.choose (.advance 524221 [3, 5, 11, 13] (.choose .tail (.advance 524223 [] .tail))) (.advance 524285 [3, 5, 11, 13] .tail))) (.advance 262111 [3] (.choose (.advance 524221 [3, 5, 11, 13] (.choose .tail (.advance 524223 [] .tail))) (.advance 524225 [3, 5, 11, 13] .tail)))))))))))
def boundary110 : List Boundary := [⟨[223, 607, 3967, 16381],8911715817805389496320,4455923074344686632065,16382⟩, ⟨[223, 3967, 8191, 19423],10566546700345005834240,5283401127708738688395,19424⟩]
set_option maxHeartbeats 0 in
set_option maxRecDepth 5000 in
theorem passed110 : segmentCheck boundary110 fragment110 [223, 607, 3967, 8191] 543994372958453760 272017769021713365 8192 = true := by decide +kernel
theorem no_group_110 (model : Model I) : ¬ I [223, 607, 3967, 8191] 543994372958453760 272017769021713365 8192 :=
  segment_sound model (bs:=boundary110) (sealed_cons (s:=⟨[223, 607, 3967, 16381],8911715817805389496320,4455923074344686632065,16382⟩) (no_group_111 model) (sealed_cons (s:=⟨[223, 3967, 8191, 19423],10566546700345005834240,5283401127708738688395,19424⟩) (no_group_145 model) sealed_nil)) _ passed110

def fragment665 : Cert := (.advance 126943 [3, 5, 7, 17] (.choose (.advance 131071 [] (.choose (.advance 155383 [] (.choose (.advance 310767 [3, 5, 11] .tail) (.advance 262143 [3, 5, 11] .tail))) (.advance 155383 [] (.choose .tail (.advance 253887 [3, 5] .tail))))) (.advance 131071 [] (.choose (.advance 155383 [] (.choose .tail (.advance 262143 [3, 11] .tail))) (.advance 155383 [] (.choose .tail (.advance 155385 [] .tail)))))))
def boundary665 : List Boundary := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 5000 in
theorem passed665 : segmentCheck boundary665 fragment665 [223, 3967, 19423] 1289861657756958720 645025165145737845 19424 = true := by decide +kernel
theorem no_group_665 (model : Model I) : ¬ I [223, 3967, 19423] 1289861657756958720 645025165145737845 19424 :=
  segment_sound model (bs:=boundary665) sealed_nil _ passed665

def fragment674 : Cert := (.advance 16381 [3, 5, 59] (.choose (.advance 19423 [3] (.choose (.advance 63487 [3, 5, 7, 17, 29, 181] (.choose (.advance 126975 [3, 5, 7] .tail) (.advance 131071 [3, 5, 7] (.choose .tail (.advance 155383 [] (.choose .tail (.advance 155385 [] .tail))))))) (.advance 37633 [3, 7, 17, 181] (.choose (.advance 75267 [3, 5] .tail) (.advance 63487 [3, 29] (.choose (.advance 126975 [3, 5, 7] .tail) (.advance 131049 [3, 5, 7] .tail))))))) (.advance 19423 [3] (.choose (.advance 63487 [3, 5, 7, 17, 29] (.choose (.advance 126975 [3, 5, 7] .tail) (.advance 77693 [3, 7] .tail))) (.advance 37633 [3, 7, 17] (.choose (.advance 75267 [3, 5, 7] .tail) (.advance 63487 [3, 29] (.choose (.advance 126975 [3, 5, 7] .tail) (.advance 65529 [7] .tail)))))))))
def boundary674 : List Boundary := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 5000 in
theorem passed674 : segmentCheck boundary674 fragment674 [31, 223, 607, 8191] 137095356088320 68570145959595 8192 = true := by decide +kernel
theorem no_group_674 (model : Model I) : ¬ I [31, 223, 607, 8191] 137095356088320 68570145959595 8192 :=
  segment_sound model (bs:=boundary674) sealed_nil _ passed674

def fragment62 : Cert := (.advance 7933 [3, 5] (.choose (.advance 8191 [] (.choose .abundantPrefix (.advance 19423 [3, 5] (.choose .tail (.advance 63463 [3, 7, 17] (.choose (.advance 131071 [3, 5] (.choose (.advance 524285 [3, 7, 11, 13] .tail) (.advance 507705 [3, 7, 11, 13] .tail))) (.advance 131071 [3, 5] (.choose (.advance 524285 [3, 5, 11, 13] .tail) (.advance 253857 [3, 5] .tail))))))))) (.advance 8191 [] (.choose .tail (.advance 19423 [3] (.choose .tail (.advance 126943 [3, 5, 7, 17] (.choose .tail (.advance 126945 [] .tail)))))))))
def boundary62 : List Boundary := [⟨[223, 7933, 19423],10233762392643710484480,5116984635101138324385,19424⟩, ⟨[223, 607, 3967, 8191],543994372958453760,272017769021713365,8192⟩, ⟨[223, 3967, 19423],1289861657756958720,645025165145737845,19424⟩]
set_option maxHeartbeats 0 in
set_option maxRecDepth 5000 in
theorem passed62 : segmentCheck boundary62 fragment62 [223, 607, 3967] 66405563105280 33209347945515 3968 = true := by decide +kernel
theorem no_group_62 (model : Model I) : ¬ I [223, 607, 3967] 66405563105280 33209347945515 3968 :=
  segment_sound model (bs:=boundary62) (sealed_cons (s:=⟨[223, 7933, 19423],10233762392643710484480,5116984635101138324385,19424⟩) (no_group_65 model) (sealed_cons (s:=⟨[223, 607, 3967, 8191],543994372958453760,272017769021713365,8192⟩) (no_group_110 model) (sealed_cons (s:=⟨[223, 3967, 19423],1289861657756958720,645025165145737845,19424⟩) (no_group_665 model) sealed_nil))) _ passed62

def fragment691 : Cert := (.advance 7927 [3, 5, 7, 11, 23] (.choose (.advance 8191 [] (.choose (.advance 16381 [17, 71, 83] (.choose (.advance 131049 [3, 5, 7, 167, 181] .tail) (.advance 131057 [3, 5, 7, 167] .tail))) (.advance 63417 [3, 5, 7, 17, 71, 83, 167] .tail))) (.advance 8191 [] (.choose (.advance 16381 [3, 17, 71] (.choose (.advance 37657 [3, 7, 19, 181] (.choose (.advance 75315 [3, 5, 7] .tail) (.advance 65525 [3, 5, 167] .tail))) (.advance 37657 [3, 7, 19] (.choose (.advance 75315 [3, 5, 7] .tail) (.advance 65529 [3, 5, 7, 167] .tail))))) (.advance 37657 [3, 7, 17, 19, 71] (.choose .tail (.advance 57057 [5, 167] .tail)))))))
def boundary691 : List Boundary := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 5000 in
theorem passed691 : segmentCheck boundary691 fragment691 [19, 991, 1783] 48711975567360 24368817447555 1784 = true := by decide +kernel
theorem no_group_691 (model : Model I) : ¬ I [19, 991, 1783] 48711975567360 24368817447555 1784 :=
  segment_sound model (bs:=boundary691) sealed_nil _ passed691

def fragment705 : Cert := (.advance 3967 [3, 5, 11, 23] (.choose (.advance 7933 [3] (.choose (.advance 8191 [] (.choose (.advance 16381 [5, 17, 71] (.choose (.advance 32763 [3, 181] .tail) (.advance 32765 [3] .tail))) (.advance 15867 [5, 17, 71] .tail))) (.advance 8191 [] (.choose (.advance 16381 [3, 17, 71] (.choose (.advance 32763 [3, 5, 181] .tail) (.advance 32765 [3, 5] .tail))) (.advance 15869 [3, 17, 71] .tail))))) (.advance 8191 [3, 7] (.choose (.advance 16381 [3, 17, 59, 71] (.choose .tail (.advance 16383 [] .tail))) (.advance 14265 [3, 17, 71] .tail)))))
def boundary705 : List Boundary := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 5000 in
theorem passed705 : segmentCheck boundary705 fragment705 [19, 31, 1783] 49104814080 24590128605 1784 = true := by decide +kernel
theorem no_group_705 (model : Model I) : ¬ I [19, 31, 1783] 49104814080 24590128605 1784 :=
  segment_sound model (bs:=boundary705) sealed_nil _ passed705

def fragment58 : Cert := (.advance 991 [3] (.choose .abundantPrefix (.advance 1213 [3] (.choose .abundantPrefix (.advance 1783 [] (.choose .abundantPrefix (.advance 3967 [3, 23] (.choose .tail (.advance 8191 [3, 5] (.choose .tail (.advance 19423 [3, 5, 59] (.choose (.advance 63487 [3, 5, 7, 17, 29] (.choose .tail (.advance 77693 [3] .tail))) (.advance 37633 [3, 7, 17] (.choose (.advance 75267 [3, 5] .tail) (.advance 63487 [3, 29] (.choose .tail (.advance 77697 [3, 5] .tail)))))))))))))))))
def boundary58 : List Boundary := [⟨[223, 607, 3967],66405563105280,33209347945515,3968⟩, ⟨[31, 223, 607, 8191],137095356088320,68570145959595,8192⟩]
set_option maxHeartbeats 0 in
set_option maxRecDepth 5000 in
theorem passed58 : segmentCheck boundary58 fragment58 [31, 223, 607] 16735272960 8371401045 608 = true := by decide +kernel
theorem no_group_58 (model : Model I) : ¬ I [31, 223, 607] 16735272960 8371401045 608 :=
  segment_sound model (bs:=boundary58) (sealed_cons (s:=⟨[223, 607, 3967],66405563105280,33209347945515,3968⟩) (no_group_62 model) (sealed_cons (s:=⟨[31, 223, 607, 8191],137095356088320,68570145959595,8192⟩) (no_group_674 model) sealed_nil)) _ passed58

def fragment690 : Cert := (.advance 1783 [3] (.choose .tail (.advance 7927 [3, 5, 7, 11, 23] (.choose (.advance 8191 [] (.choose (.advance 16381 [3, 37, 71, 83] (.choose (.advance 32763 [3, 17, 181] .tail) (.advance 32765 [3, 17] .tail))) (.advance 31709 [3, 17, 37, 71, 83] .tail))) (.advance 8191 [] (.choose (.advance 16381 [3, 37, 71] (.choose (.advance 32763 [3, 17, 19, 181] .tail) (.advance 32765 [3, 17, 19] .tail))) (.advance 31713 [3, 17, 19, 37, 71] .tail)))))))
def boundary690 : List Boundary := [⟨[19, 991, 1783],48711975567360,24368817447555,1784⟩]
set_option maxHeartbeats 0 in
set_option maxRecDepth 5000 in
theorem passed690 : segmentCheck boundary690 fragment690 [19, 223, 991] 27304919040 13667312085 992 = true := by decide +kernel
theorem no_group_690 (model : Model I) : ¬ I [19, 223, 991] 27304919040 13667312085 992 :=
  segment_sound model (bs:=boundary690) (sealed_cons (s:=⟨[19, 991, 1783],48711975567360,24368817447555,1784⟩) (no_group_691 model) sealed_nil) _ passed690

def fragment734 : Cert := (.advance 1213 [3] (.choose (.advance 3583 [3, 5, 7, 23] (.choose (.advance 7167 [3, 5] .tail) (.advance 7927 [3] (.choose .tail (.advance 8191 [] (.choose .tail (.advance 9705 [31] .tail))))))) (.advance 3583 [3, 7, 23] (.choose (.advance 7167 [3, 5] .tail) (.advance 7927 [3, 5] (.choose .tail (.advance 7929 [] .tail)))))))
def boundary734 : List Boundary := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 5000 in
theorem passed734 : segmentCheck boundary734 fragment734 [7, 607, 991] 74113351680 37202055765 992 = true := by decide +kernel
theorem no_group_734 (model : Model I) : ¬ I [7, 607, 991] 74113351680 37202055765 992 :=
  segment_sound model (bs:=boundary734) sealed_nil _ passed734

def fragment722 : Cert := (.advance 607 [7] (.choose (.advance 1213 [3, 5] (.choose (.advance 3463 [3, 5, 23] (.choose (.advance 8191 [3, 5] (.choose (.advance 16381 [3, 31] (.choose .tail (.advance 16383 [] .tail))) (.advance 13853 [3, 31] .tail))) (.advance 8191 [3] (.choose (.advance 16381 [5, 31] (.choose .tail (.advance 16383 [] .tail))) (.advance 9705 [31] .tail))))) (.advance 3463 [3, 23] (.choose (.advance 6927 [3, 5] .tail) (.advance 8191 [3, 5] (.choose .tail (.advance 9713 [3] .tail))))))) (.advance 3463 [3, 5, 11, 23] (.choose (.advance 6927 [3, 5] .tail) (.advance 6929 [3] .tail)))))
def boundary722 : List Boundary := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 5000 in
theorem passed722 : segmentCheck boundary722 fragment722 [19, 433] 53329920 26778885 434 = true := by decide +kernel
theorem no_group_722 (model : Model I) : ¬ I [19, 433] 53329920 26778885 434 :=
  segment_sound model (bs:=boundary722) sealed_nil _ passed722

def fragment733 : Cert := (.advance 991 [3, 5] (.choose .tail (.advance 1213 [3] (.choose (.advance 3583 [3, 5, 23] (.choose (.advance 3967 [] (.choose (.advance 7933 [3, 5] (.choose .tail (.advance 7935 [] .tail))) (.advance 7167 [3, 5] .tail))) (.advance 3967 [] (.choose (.advance 7933 [3] (.choose .tail (.advance 7935 [] .tail))) (.advance 4853 [3] .tail))))) (.advance 3583 [3, 5, 23] (.choose (.advance 3967 [] (.choose (.advance 7933 [3, 5] (.choose .tail (.advance 7935 [] .tail))) (.advance 7167 [3, 5] .tail))) (.advance 3967 [] (.choose .tail (.advance 4857 [3, 5] .tail)))))))))
def boundary733 : List Boundary := [⟨[7, 607, 991],74113351680,37202055765,992⟩]
set_option maxHeartbeats 0 in
set_option maxRecDepth 5000 in
theorem passed733 : segmentCheck boundary733 fragment733 [7, 31, 607] 74711040 37539915 608 = true := by decide +kernel
theorem no_group_733 (model : Model I) : ¬ I [7, 31, 607] 74711040 37539915 608 :=
  segment_sound model (bs:=boundary733) (sealed_cons (s:=⟨[7, 607, 991],74113351680,37202055765,992⟩) (no_group_734 model) sealed_nil) _ passed733

def fragment57 : Cert := (.advance 607 [3, 5, 7, 13] (.choose .tail (.advance 991 [3] (.choose .tail (.advance 1783 [3, 11] (.choose .tail (.advance 3967 [3, 11, 23] (.choose (.advance 7933 [3, 5] (.choose (.advance 8191 [] (.choose (.advance 16381 [3, 5, 37, 71] (.choose .tail (.advance 16383 [] .tail))) (.advance 15867 [3, 5, 37, 71] .tail))) (.advance 8191 [] (.choose (.advance 16381 [3, 37, 71] (.choose .tail (.advance 16383 [] .tail))) (.advance 15869 [3, 37, 71] .tail))))) (.advance 8191 [3, 5, 7] (.choose (.advance 16381 [3, 5, 37, 59, 71] (.choose .tail (.advance 16383 [] .tail))) (.advance 14273 [3, 5, 37, 71] .tail)))))))))))
def boundary57 : List Boundary := [⟨[31, 223, 607],16735272960,8371401045,608⟩, ⟨[19, 223, 991],27304919040,13667312085,992⟩, ⟨[19, 31, 1783],49104814080,24590128605,1784⟩]
set_option maxHeartbeats 0 in
set_option maxRecDepth 5000 in
theorem passed57 : segmentCheck boundary57 fragment57 [19, 31, 223] 27525120 13791435 224 = true := by decide +kernel
theorem no_group_57 (model : Model I) : ¬ I [19, 31, 223] 27525120 13791435 224 :=
  segment_sound model (bs:=boundary57) (sealed_cons (s:=⟨[31, 223, 607],16735272960,8371401045,608⟩) (no_group_58 model) (sealed_cons (s:=⟨[19, 223, 991],27304919040,13667312085,992⟩) (no_group_690 model) (sealed_cons (s:=⟨[19, 31, 1783],49104814080,24590128605,1784⟩) (no_group_705 model) sealed_nil))) _ passed57

def fragment52 : Cert := (.advance 37 [] (.choose .abundantPrefix (.advance 61 [5] (.choose .abundantPrefix (.advance 127 [3] (.choose .abundantPrefix (.advance 151 [] (.choose .abundantPrefix (.advance 223 [] (.choose .tail (.advance 433 [3, 5, 13] (.choose .tail (.advance 607 [3, 7] (.choose .tail (.advance 991 [3, 5] (.choose (.advance 1063 [3] (.choose (.advance 4253 [3, 5, 7, 23] .tail) (.advance 3583 [3, 7, 11, 23] (.choose .tail (.advance 3965 [3] .tail))))) (.advance 1063 [3] (.choose (.advance 3967 [3, 5, 23] (.choose .tail (.advance 4253 [3] .tail))) (.advance 3583 [3, 5, 11, 23] (.choose .tail (.advance 3967 [] (.choose .tail (.advance 3969 [] .tail)))))))))))))))))))))))
def boundary52 : List Boundary := [⟨[19, 31, 223],27525120,13791435,224⟩, ⟨[19, 433],53329920,26778885,434⟩, ⟨[7, 31, 607],74711040,37539915,608⟩]
set_option maxHeartbeats 0 in
set_option maxRecDepth 5000 in
theorem passed52 : segmentCheck boundary52 fragment52 [7, 19, 31] 122880 61845 32 = true := by decide +kernel
theorem no_group_52 (model : Model I) : ¬ I [7, 19, 31] 122880 61845 32 :=
  segment_sound model (bs:=boundary52) (sealed_cons (s:=⟨[19, 31, 223],27525120,13791435,224⟩) (no_group_57 model) (sealed_cons (s:=⟨[19, 433],53329920,26778885,434⟩) (no_group_722 model) (sealed_cons (s:=⟨[7, 31, 607],74711040,37539915,608⟩) (no_group_733 model) sealed_nil))) _ passed52

def fragment766 : Cert := (.advance 151 [] (.choose (.advance 223 [] (.choose (.advance 1783 [3, 5, 7, 11, 17] (.choose .tail (.advance 1785 [] .tail))) (.advance 1209 [3, 5, 7, 11, 17] .tail))) (.advance 223 [] (.choose (.advance 607 [3, 5, 7, 11] (.choose (.advance 1213 [3, 5] (.choose .tail (.advance 1215 [] .tail))) (.advance 893 [3] .tail))) (.advance 607 [3, 5, 7, 11] (.choose (.advance 1213 [3, 5] (.choose .tail (.advance 1215 [] .tail))) (.advance 1017 [5] .tail)))))))
def boundary766 : List Boundary := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 5000 in
theorem passed766 : segmentCheck boundary766 fragment766 [7, 19, 127] 491520 253365 128 = true := by decide +kernel
theorem no_group_766 (model : Model I) : ¬ I [7, 19, 127] 491520 253365 128 :=
  segment_sound model (bs:=boundary766) sealed_nil _ passed766

def fragment786 : Cert := (.advance 487 [5] (.choose (.advance 1783 [3, 5, 7] (.choose (.advance 2503 [3, 23] (.choose (.advance 5007 [3, 5, 17] .tail) (.advance 7133 [3, 5, 17] .tail))) (.advance 2503 [3, 23] (.choose (.advance 5007 [3, 5, 17] .tail) (.advance 7793 [3, 5, 17] .tail))))) (.advance 1783 [3, 5, 7] (.choose (.advance 1951 [] (.choose (.advance 2503 [3, 23] (.choose (.advance 5007 [3, 5, 17, 47] .tail) (.advance 3903 [5, 47] .tail))) (.advance 2503 [3, 23] (.choose (.advance 5007 [3, 5, 17] .tail) (.advance 3567 [5] .tail))))) (.advance 1951 [] (.choose (.advance 2503 [3, 23] (.choose (.advance 5007 [3, 5, 17, 47] .tail) (.advance 3903 [3, 47] .tail))) (.advance 2503 [3, 23] (.choose (.advance 5007 [3, 5, 17] .tail) (.advance 5009 [3, 17] .tail)))))))))
def boundary786 : List Boundary := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 5000 in
theorem passed786 : segmentCheck boundary786 fragment786 [61, 127, 223, 313] 43348852589199360 21830339669095545 314 = true := by decide +kernel
theorem no_group_786 (model : Model I) : ¬ I [61, 127, 223, 313] 43348852589199360 21830339669095545 314 :=
  segment_sound model (bs:=boundary786) sealed_nil _ passed786

def fragment803 : Cert := (.advance 487 [3] (.choose (.advance 1777 [3, 5, 7] (.choose (.advance 2503 [3, 23] (.choose .tail (.advance 3555 [11] .tail))) (.advance 2503 [3, 23] (.choose .tail (.advance 3583 [3] (.choose .tail (.advance 3897 [5] .tail))))))) (.advance 853 [3, 5, 7] (.choose (.advance 2503 [3, 5, 23] (.choose .tail (.advance 3413 [3] .tail))) (.advance 1777 [3, 5] (.choose .tail (.advance 1951 [3] (.choose .tail (.advance 2503 [3, 23] (.choose .tail (.advance 2505 [] .tail)))))))))))
def boundary803 : List Boundary := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 5000 in
theorem passed803 : segmentCheck boundary803 fragment803 [7, 61, 127, 313] 193521663344640 97893899861415 314 = true := by decide +kernel
theorem no_group_803 (model : Model I) : ¬ I [7, 61, 127, 313] 193521663344640 97893899861415 314 :=
  segment_sound model (bs:=boundary803) sealed_nil _ passed803

def fragment784 : Cert := (.advance 223 [] (.choose (.advance 313 [3, 11] (.choose .tail (.advance 487 [5] (.choose (.advance 1783 [3, 5, 7] (.choose (.advance 3567 [3, 5, 23] .tail) (.advance 3897 [3, 5, 23] .tail))) (.advance 1783 [3, 5, 7] (.choose (.advance 1951 [] (.choose (.advance 3903 [3, 5, 23, 47] .tail) (.advance 3567 [3, 5, 23] .tail))) (.advance 1951 [] (.choose (.advance 3903 [3, 23, 47] .tail) (.advance 3569 [3, 23] .tail))))))))) (.advance 313 [3, 11] (.choose .tail (.advance 487 [3] (.choose (.advance 1777 [3, 5, 7] (.choose .tail (.advance 1949 [3] .tail))) (.advance 853 [3, 7] (.choose (.advance 1707 [3, 5] .tail) (.advance 1777 [3, 5] (.choose .tail (.advance 1951 [3] (.choose .tail (.advance 2513 [3, 13, 23] .tail)))))))))))))
def boundary784 : List Boundary := [⟨[61, 127, 223, 313],43348852589199360,21830339669095545,314⟩, ⟨[7, 61, 127, 313],193521663344640,97893899861415,314⟩]
set_option maxHeartbeats 0 in
set_option maxRecDepth 5000 in
theorem passed784 : segmentCheck boundary784 fragment784 [7, 61, 127, 157] 616311029760 312760063455 158 = true := by decide +kernel
theorem no_group_784 (model : Model I) : ¬ I [7, 61, 127, 157] 616311029760 312760063455 158 :=
  segment_sound model (bs:=boundary784) (sealed_cons (s:=⟨[61, 127, 223, 313],43348852589199360,21830339669095545,314⟩) (no_group_786 model) (sealed_cons (s:=⟨[7, 61, 127, 313],193521663344640,97893899861415,314⟩) (no_group_803 model) sealed_nil)) _ passed784

def fragment819 : Cert := (.advance 487 [3, 5, 11] (.choose (.advance 631 [3, 7] (.choose (.advance 1783 [3, 5, 7, 13] (.choose .tail (.advance 2525 [3, 23] .tail))) (.advance 1783 [3, 5, 7] (.choose .tail (.advance 1949 [3] .tail))))) (.advance 631 [3, 7] (.choose (.advance 1783 [3, 5, 13] (.choose .tail (.advance 1951 [] (.choose .tail (.advance 2525 [3, 23] .tail))))) (.advance 1783 [3, 5] (.choose .tail (.advance 1785 [] .tail)))))))
def boundary819 : List Boundary := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 5000 in
theorem passed819 : segmentCheck boundary819 fragment819 [61, 79, 127, 223] 873757409280 444238816245 224 = true := by decide +kernel
theorem no_group_819 (model : Model I) : ¬ I [61, 79, 127, 223] 873757409280 444238816245 224 :=
  segment_sound model (bs:=boundary819) sealed_nil _ passed819

def fragment834 : Cert := (.advance 223 [] (.choose (.advance 313 [3] (.choose (.advance 487 [5] (.choose (.advance 1783 [3, 5, 7] (.choose .tail (.advance 1949 [3] .tail))) (.advance 1253 [3, 5, 7] .tail))) (.advance 487 [5] (.choose (.advance 1783 [3, 5, 7] (.choose .tail (.advance 1949 [3] .tail))) (.advance 1783 [3, 5, 7] (.choose .tail (.advance 1785 [] .tail))))))) (.advance 313 [3] (.choose (.advance 487 [3] (.choose (.advance 1949 [3, 5, 7] .tail) (.advance 853 [5, 7] (.choose (.advance 1707 [3, 5] .tail) (.advance 1253 [3, 5] .tail))))) (.advance 487 [3] (.choose (.advance 975 [3, 5, 7] .tail) (.advance 853 [3, 7] (.choose .tail (.advance 1257 [3, 5] .tail)))))))))
def boundary834 : List Boundary := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 5000 in
theorem passed834 : segmentCheck boundary834 fragment834 [7, 61, 157] 4814929920 2462677665 158 = true := by decide +kernel
theorem no_group_834 (model : Model I) : ¬ I [7, 61, 157] 4814929920 2462677665 158 :=
  segment_sound model (bs:=boundary834) sealed_nil _ passed834

def fragment783 : Cert := (.advance 157 [] (.choose .tail (.advance 223 [] (.choose .tail (.advance 487 [3, 11] (.choose (.advance 631 [3, 7] (.choose (.advance 1263 [3, 5, 7, 13] .tail) (.advance 1777 [3, 5, 7] (.choose .tail (.advance 1949 [3] .tail))))) (.advance 631 [3, 7] (.choose (.advance 853 [] (.choose (.advance 1707 [3, 5, 13] .tail) (.advance 1263 [3, 5, 13] .tail))) (.advance 853 [] (.choose (.advance 1707 [3, 5] .tail) (.advance 1017 [3, 5] .tail)))))))))))
def boundary783 : List Boundary := [⟨[7, 61, 127, 157],616311029760,312760063455,158⟩, ⟨[61, 79, 127, 223],873757409280,444238816245,224⟩]
set_option maxHeartbeats 0 in
set_option maxRecDepth 5000 in
theorem passed783 : segmentCheck boundary783 fragment783 [7, 61, 79, 127] 3900702720 1992102315 128 = true := by decide +kernel
theorem no_group_783 (model : Model I) : ¬ I [7, 61, 79, 127] 3900702720 1992102315 128 :=
  segment_sound model (bs:=boundary783) (sealed_cons (s:=⟨[7, 61, 127, 157],616311029760,312760063455,158⟩) (no_group_784 model) (sealed_cons (s:=⟨[61, 79, 127, 223],873757409280,444238816245,224⟩) (no_group_819 model) sealed_nil)) _ passed783

def fragment782 : Cert := (.advance 127 [3, 11] (.choose .tail (.advance 157 [] (.choose .tail (.advance 223 [] (.choose (.advance 487 [3, 5] (.choose (.advance 631 [7] (.choose (.advance 1263 [3, 7, 13] .tail) (.advance 975 [3, 7] .tail))) (.advance 631 [7] (.choose (.advance 1263 [3, 13] .tail) (.advance 893 [3] .tail))))) (.advance 487 [3] (.choose (.advance 631 [7] (.choose (.advance 1263 [3, 5, 7, 13] .tail) (.advance 975 [5, 7] .tail))) (.advance 631 [7] (.choose (.advance 853 [] (.choose .tail (.advance 1263 [3, 5, 13] .tail))) (.advance 633 [] .tail)))))))))))
def boundary782 : List Boundary := [⟨[7, 61, 79, 127],3900702720,1992102315,128⟩, ⟨[7, 61, 157],4814929920,2462677665,158⟩]
set_option maxHeartbeats 0 in
set_option maxRecDepth 5000 in
theorem passed782 : segmentCheck boundary782 fragment782 [7, 61, 79] 30474240 15685845 80 = true := by decide +kernel
theorem no_group_782 (model : Model I) : ¬ I [7, 61, 79] 30474240 15685845 80 :=
  segment_sound model (bs:=boundary782) (sealed_cons (s:=⟨[7, 61, 79, 127],3900702720,1992102315,128⟩) (no_group_783 model) (sealed_cons (s:=⟨[7, 61, 157],4814929920,2462677665,158⟩) (no_group_834 model) sealed_nil)) _ passed782

def fragment855 : Cert := (.advance 139 [] (.choose (.advance 277 [3, 11] (.choose (.advance 487 [] (.choose (.advance 975 [3, 7] .tail) (.advance 1109 [3, 5, 7] .tail))) (.advance 487 [] (.choose (.advance 975 [3, 7] .tail) (.advance 1113 [3, 5, 7, 11] .tail))))) (.advance 223 [3] (.choose (.advance 487 [3, 5, 11] (.choose (.advance 975 [3, 7] .tail) (.advance 893 [3, 7] .tail))) (.advance 487 [3, 11] (.choose (.advance 975 [3, 5, 7, 13] .tail) (.advance 853 [3, 7, 13] (.choose .tail (.advance 1017 [3, 5] .tail)))))))))
def boundary855 : List Boundary := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 5000 in
theorem passed855 : segmentCheck boundary855 fragment855 [5, 7, 61, 127] 48758784 25216485 128 = true := by decide +kernel
theorem no_group_855 (model : Model I) : ¬ I [5, 7, 61, 127] 48758784 25216485 128 :=
  segment_sound model (bs:=boundary855) sealed_nil _ passed855

def fragment873 : Cert := (.advance 223 [] (.choose (.advance 313 [3, 11, 13] (.choose (.advance 991 [3, 5, 7] (.choose .tail (.advance 1253 [3, 5] .tail))) (.advance 893 [3, 5, 7] .tail))) (.advance 313 [3, 11, 13] (.choose (.advance 433 [] (.choose (.advance 867 [3, 5, 7] .tail) (.advance 991 [3, 5, 7] (.choose .tail (.advance 1253 [3, 5] .tail))))) (.advance 433 [] (.choose (.advance 867 [3, 5, 7] .tail) (.advance 991 [3, 5, 7] (.choose .tail (.advance 1257 [3, 5] .tail)))))))))
def boundary873 : List Boundary := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 5000 in
theorem passed873 : segmentCheck boundary873 fragment873 [7, 31, 127, 157] 9940500480 5127214155 158 = true := by decide +kernel
theorem no_group_873 (model : Model I) : ¬ I [7, 31, 127, 157] 9940500480 5127214155 158 :=
  segment_sound model (bs:=boundary873) sealed_nil _ passed873

def fragment872 : Cert := (.advance 157 [] (.choose .tail (.advance 223 [] (.choose (.advance 631 [3, 5, 7, 11, 13] (.choose (.advance 991 [3] (.choose .tail (.advance 1263 [3, 5, 13] .tail))) (.advance 893 [3] .tail))) (.advance 433 [3, 11, 13] (.choose (.advance 631 [3, 7] (.choose .tail (.advance 867 [5] .tail))) (.advance 631 [3, 7] (.choose .tail (.advance 991 [3, 5] (.choose .tail (.advance 1017 [5] .tail)))))))))))
def boundary872 : List Boundary := [⟨[7, 31, 127, 157],9940500480,5127214155,158⟩]
set_option maxHeartbeats 0 in
set_option maxRecDepth 5000 in
theorem passed872 : segmentCheck boundary872 fragment872 [7, 31, 79, 127] 62914560 32657415 128 = true := by decide +kernel
theorem no_group_872 (model : Model I) : ¬ I [7, 31, 79, 127] 62914560 32657415 128 :=
  segment_sound model (bs:=boundary872) (sealed_cons (s:=⟨[7, 31, 127, 157],9940500480,5127214155,158⟩) (no_group_873 model) sealed_nil) _ passed872

def fragment871 : Cert := (.advance 127 [3] (.choose .tail (.advance 157 [] (.choose (.advance 223 [] (.choose (.advance 313 [3, 13] (.choose (.advance 627 [3, 5, 7] .tail) (.advance 893 [3, 5, 7] .tail))) (.advance 313 [3, 13] (.choose (.advance 433 [] (.choose (.advance 867 [5, 7] .tail) (.advance 627 [3, 5, 7] .tail))) (.advance 433 [] (.choose (.advance 867 [3, 5, 7] .tail) (.advance 629 [3, 7] .tail))))))) (.advance 223 [] (.choose (.advance 631 [3, 5, 7, 13] (.choose .tail (.advance 893 [3] .tail))) (.advance 433 [3, 13] (.choose .tail (.advance 631 [3, 7] (.choose .tail (.advance 633 [] .tail)))))))))))
def boundary871 : List Boundary := [⟨[7, 31, 79, 127],62914560,32657415,128⟩]
set_option maxHeartbeats 0 in
set_option maxRecDepth 5000 in
theorem passed871 : segmentCheck boundary871 fragment871 [7, 31, 79] 491520 257145 80 = true := by decide +kernel
theorem no_group_871 (model : Model I) : ¬ I [7, 31, 79] 491520 257145 80 :=
  segment_sound model (bs:=boundary871) (sealed_cons (s:=⟨[7, 31, 79, 127],62914560,32657415,128⟩) (no_group_872 model) sealed_nil) _ passed871

def fragment781 : Cert := (.advance 79 [3] (.choose .tail (.advance 127 [3, 11] (.choose .tail (.advance 139 [] (.choose (.advance 277 [3] (.choose (.advance 487 [] (.choose (.advance 975 [7] .tail) (.advance 555 [7] .tail))) (.advance 487 [] (.choose (.advance 975 [3, 7] .tail) (.advance 557 [3, 7] .tail))))) (.advance 223 [3] (.choose (.advance 487 [3, 5, 11] (.choose (.advance 975 [3, 7] .tail) (.advance 893 [3, 7] .tail))) (.advance 487 [3, 11] (.choose .tail (.advance 489 [] .tail)))))))))))
def boundary781 : List Boundary := [⟨[7, 61, 79],30474240,15685845,80⟩, ⟨[5, 7, 61, 127],48758784,25216485,128⟩]
set_option maxHeartbeats 0 in
set_option maxRecDepth 5000 in
theorem passed781 : segmentCheck boundary781 fragment781 [5, 7, 61] 380928 198555 62 = true := by decide +kernel
theorem no_group_781 (model : Model I) : ¬ I [5, 7, 61] 380928 198555 62 :=
  segment_sound model (bs:=boundary781) (sealed_cons (s:=⟨[7, 61, 79],30474240,15685845,80⟩) (no_group_782 model) (sealed_cons (s:=⟨[5, 7, 61, 127],48758784,25216485,128⟩) (no_group_855 model) sealed_nil)) _ passed781

def fragment51 : Cert := (.advance 31 [3] (.choose .tail (.advance 37 [] (.choose (.advance 73 [3, 5] (.choose .abundantPrefix (.advance 127 [3] (.choose (.advance 223 [3] (.choose .abundantPrefix (.advance 1777 [3, 5, 7, 11] (.choose (.advance 7109 [3, 5, 11, 23] .tail) (.advance 3583 [3, 19, 23] (.choose (.advance 7167 [3, 5, 17] .tail) (.advance 8129 [3, 5, 13, 17] .tail))))))) (.advance 223 [3] (.choose (.advance 1783 [3, 5, 7] (.choose (.advance 3567 [3, 5, 23] .tail) (.advance 3569 [3, 23] .tail))) (.advance 2369 [3, 5, 7, 11, 19, 23] .tail))))))) (.advance 127 [3, 5] (.choose .tail (.advance 151 [] (.choose (.advance 223 [] (.choose (.advance 893 [3, 5, 7] .tail) (.advance 605 [3, 7] .tail))) (.advance 223 [] (.choose (.advance 607 [3, 5, 7] (.choose .tail (.advance 893 [3] .tail))) (.advance 607 [3, 5, 7] (.choose .tail (.advance 609 [] .tail)))))))))))))
def boundary51 : List Boundary := [⟨[7, 19, 31],122880,61845,32⟩, ⟨[7, 19, 127],491520,253365,128⟩]
set_option maxHeartbeats 0 in
set_option maxRecDepth 5000 in
theorem passed51 : segmentCheck boundary51 fragment51 [7, 19] 3840 1995 20 = true := by decide +kernel
theorem no_group_51 (model : Model I) : ¬ I [7, 19] 3840 1995 20 :=
  segment_sound model (bs:=boundary51) (sealed_cons (s:=⟨[7, 19, 31],122880,61845,32⟩) (no_group_52 model) (sealed_cons (s:=⟨[7, 19, 127],491520,253365,128⟩) (no_group_766 model) sealed_nil)) _ passed51

def fragment909 : Cert := (.advance 127 [3] (.choose (.advance 157 [] (.choose (.advance 223 [] (.choose (.advance 313 [3, 11] (.choose (.advance 627 [3, 5, 7] .tail) (.advance 447 [5] .tail))) (.advance 313 [3, 11] (.choose .tail (.advance 315 [] .tail))))) (.advance 223 [] (.choose (.advance 447 [3, 5, 11] .tail) (.advance 509 [3, 11] .tail))))) (.advance 157 [] (.choose (.advance 223 [] (.choose (.advance 313 [3] (.choose .tail (.advance 447 [5] .tail))) (.advance 313 [3] (.choose .tail (.advance 315 [] .tail))))) (.advance 223 [] (.choose (.advance 447 [3, 5] .tail) (.advance 317 [3] .tail)))))))
def boundary909 : List Boundary := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 5000 in
theorem passed909 : segmentCheck boundary909 fragment909 [7, 79] 15360 8295 80 = true := by decide +kernel
theorem no_group_909 (model : Model I) : ¬ I [7, 79] 15360 8295 80 :=
  segment_sound model (bs:=boundary909) sealed_nil _ passed909

def fragment780 : Cert := (.advance 61 [3, 5] (.choose .tail (.advance 79 [3] (.choose .tail (.advance 127 [3] (.choose (.advance 139 [] (.choose (.advance 277 [3, 11, 13] (.choose (.advance 555 [3, 7] .tail) (.advance 557 [3, 7] .tail))) (.advance 223 [3] (.choose (.advance 619 [3, 5, 7, 11, 13] (.choose .tail (.advance 893 [3] .tail))) (.advance 433 [3, 11, 13] (.choose .tail (.advance 509 [3] .tail))))))) (.advance 139 [] (.choose (.advance 277 [3, 13] (.choose (.advance 555 [3, 7] .tail) (.advance 557 [3, 7] .tail))) (.advance 223 [3] (.choose (.advance 447 [3, 5, 11, 13] .tail) (.advance 433 [3, 11, 13] (.choose .tail (.advance 497 [3] .tail)))))))))))))
def boundary780 : List Boundary := [⟨[5, 7, 61],380928,198555,62⟩, ⟨[7, 31, 79],491520,257145,80⟩]
set_option maxHeartbeats 0 in
set_option maxRecDepth 5000 in
theorem passed780 : segmentCheck boundary780 fragment780 [5, 7, 31] 6144 3255 32 = true := by decide +kernel
theorem no_group_780 (model : Model I) : ¬ I [5, 7, 31] 6144 3255 32 :=
  segment_sound model (bs:=boundary780) (sealed_cons (s:=⟨[5, 7, 61],380928,198555,62⟩) (no_group_781 model) (sealed_cons (s:=⟨[7, 31, 79],491520,257145,80⟩) (no_group_871 model) sealed_nil)) _ passed780

def fragment929 : Cert := (.advance 37 [] (.choose (.advance 61 [] (.choose (.advance 73 [3] (.choose (.advance 127 [11] (.choose (.advance 255 [3, 5, 11] .tail) (.advance 293 [3, 5] .tail))) (.advance 127 [11] (.choose (.advance 255 [3, 11] .tail) (.advance 245 [3] .tail))))) (.advance 73 [3] (.choose (.advance 127 [3] (.choose (.advance 255 [5, 11, 13] .tail) (.advance 293 [3, 5, 13] .tail))) (.advance 127 [3] (.choose (.advance 255 [3, 11, 13] .tail) (.advance 297 [3, 5, 13] .tail))))))) (.advance 61 [] (.choose (.advance 127 [3, 11] (.choose (.advance 151 [] (.choose (.advance 303 [3, 7, 11] .tail) (.advance 255 [3, 11] .tail))) (.advance 151 [] (.choose .tail (.advance 245 [3] .tail))))) (.advance 125 [3] .tail)))))
def boundary929 : List Boundary := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 5000 in
theorem passed929 : segmentCheck boundary929 fragment929 [19, 31] 15360 8835 32 = true := by decide +kernel
theorem no_group_929 (model : Model I) : ¬ I [19, 31] 15360 8835 32 :=
  segment_sound model (bs:=boundary929) sealed_nil _ passed929

def fragment3 : Cert := (.advance 13 [3] (.choose (.advance 19 [3] (.choose .abundantPrefix (.advance 31 [5] (.choose .abundantPrefix (.advance 79 [3] (.choose .tail (.advance 103 [] (.choose .tail (.advance 127 [] (.choose .tail (.advance 1039 [3, 5, 7, 11] (.choose .tail (.advance 1279 [] (.choose .tail (.advance 1663 [] (.choose .tail (.advance 1665 [] .tail))))))))))))))))) (.advance 19 [3] (.choose .tail (.advance 31 [3] (.choose .tail (.advance 79 [3, 5] (.choose .tail (.advance 127 [3] (.choose (.advance 139 [] (.choose (.advance 277 [3, 11] (.choose .tail (.advance 279 [] .tail))) (.advance 223 [3] (.choose (.advance 447 [3, 5, 11] .tail) (.advance 255 [11] .tail))))) (.advance 139 [] (.choose (.advance 277 [3] (.choose .tail (.advance 279 [] .tail))) (.advance 223 [3] (.choose .tail (.advance 225 [] .tail)))))))))))))))
def boundary3 : List Boundary := [⟨[13, 79],215040,107835,80⟩, ⟨[5, 103],279552,140595,104⟩, ⟨[5, 13, 127],344064,173355,128⟩, ⟨[7, 19],3840,1995,20⟩, ⟨[5, 7, 31],6144,3255,32⟩, ⟨[7, 79],15360,8295,80⟩]
set_option maxHeartbeats 0 in
set_option maxRecDepth 5000 in
theorem passed3 : segmentCheck boundary3 fragment3 [5, 7] 192 105 8 = true := by decide +kernel
theorem no_group_3 (model : Model I) : ¬ I [5, 7] 192 105 8 :=
  segment_sound model (bs:=boundary3) (sealed_cons (s:=⟨[13, 79],215040,107835,80⟩) (no_group_7 model) (sealed_cons (s:=⟨[5, 103],279552,140595,104⟩) (no_group_24 model) (sealed_cons (s:=⟨[5, 13, 127],344064,173355,128⟩) (no_group_34 model) (sealed_cons (s:=⟨[7, 19],3840,1995,20⟩) (no_group_51 model) (sealed_cons (s:=⟨[5, 7, 31],6144,3255,32⟩) (no_group_780 model) (sealed_cons (s:=⟨[7, 79],15360,8295,80⟩) (no_group_909 model) sealed_nil)))))) _ passed3

def fragment948 : Cert := (.advance 61 [3] (.choose (.advance 79 [3] (.choose (.advance 127 [11] (.choose .tail (.advance 157 [] (.choose .tail (.advance 159 [] .tail))))) (.advance 123 [11] .tail))) (.advance 79 [3] (.choose (.advance 127 [3] (.choose .tail (.advance 157 [] (.choose .tail (.advance 159 [] .tail))))) (.advance 125 [3] .tail)))))
def boundary948 : List Boundary := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 5000 in
theorem passed948 : segmentCheck boundary948 fragment948 [5, 31] 768 465 32 = true := by decide +kernel
theorem no_group_948 (model : Model I) : ¬ I [5, 31] 768 465 32 :=
  segment_sound model (bs:=boundary948) sealed_nil _ passed948

def fragment962 : Cert := (.advance 103 [3, 5] (.choose (.advance 127 [11] (.choose (.advance 487 [3, 5, 7, 11] (.choose (.advance 823 [3, 7] (.choose (.advance 1647 [3, 5, 7] .tail) (.advance 1949 [3, 5, 7] .tail))) (.advance 823 [3, 7] (.choose (.advance 1647 [3, 5] .tail) (.advance 1017 [3, 5] .tail))))) (.advance 487 [3, 5, 7] (.choose (.advance 823 [3, 7] (.choose .tail (.advance 975 [7] .tail))) (.advance 823 [3, 7] (.choose .tail (.advance 825 [] .tail))))))) (.advance 127 [11] (.choose (.advance 487 [3, 5, 7, 11] (.choose (.advance 975 [3, 7] .tail) (.advance 1017 [3, 5, 7] .tail))) (.advance 487 [3, 5, 7] (.choose .tail (.advance 489 [] .tail)))))))
def boundary962 : List Boundary := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 5000 in
theorem passed962 : segmentCheck boundary962 fragment962 [13, 43, 61] 469303296 244182939 62 = true := by decide +kernel
theorem no_group_962 (model : Model I) : ¬ I [13, 43, 61] 469303296 244182939 62 :=
  segment_sound model (bs:=boundary962) sealed_nil _ passed962

def fragment979 : Cert := (.advance 103 [3] (.choose (.advance 127 [11] (.choose (.advance 487 [3, 5, 11] (.choose .tail (.advance 509 [3] .tail))) (.advance 413 [3, 5] .tail))) (.advance 127 [11] (.choose (.advance 487 [3, 5, 11] (.choose .tail (.advance 509 [3] .tail))) (.advance 487 [3, 5] (.choose .tail (.advance 489 [] .tail)))))))
def boundary979 : List Boundary := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 5000 in
theorem passed979 : segmentCheck boundary979 fragment979 [11, 13, 61] 10665984 5678673 62 = true := by decide +kernel
theorem no_group_979 (model : Model I) : ¬ I [11, 13, 61] 10665984 5678673 62 :=
  segment_sound model (bs:=boundary979) sealed_nil _ passed979

def fragment960 : Cert := (.advance 43 [] (.choose (.advance 61 [3] (.choose .tail (.advance 103 [3, 5] (.choose (.advance 127 [3] (.choose (.advance 823 [3, 5, 7, 11, 13] (.choose .tail (.advance 991 [] (.choose .tail (.advance 1017 [5] .tail))))) (.advance 413 [3, 5, 7, 13] .tail))) (.advance 127 [3] (.choose (.advance 509 [3, 5, 7, 11, 13] .tail) (.advance 345 [3, 7, 13] .tail))))))) (.advance 61 [3] (.choose .tail (.advance 103 [3] (.choose (.advance 127 [3] (.choose (.advance 509 [3, 5, 11, 13] .tail) (.advance 413 [3, 5, 13] .tail))) (.advance 127 [3] (.choose (.advance 509 [3, 5, 11, 13] .tail) (.advance 249 [3, 5, 13] .tail)))))))))
def boundary960 : List Boundary := [⟨[13, 43, 61],469303296,244182939,62⟩, ⟨[11, 13, 61],10665984,5678673,62⟩]
set_option maxHeartbeats 0 in
set_option maxRecDepth 5000 in
theorem passed960 : segmentCheck boundary960 fragment960 [11, 13, 31] 172032 93093 32 = true := by decide +kernel
theorem no_group_960 (model : Model I) : ¬ I [11, 13, 31] 172032 93093 32 :=
  segment_sound model (bs:=boundary960) (sealed_cons (s:=⟨[13, 43, 61],469303296,244182939,62⟩) (no_group_962 model) (sealed_cons (s:=⟨[11, 13, 61],10665984,5678673,62⟩) (no_group_979 model) sealed_nil)) _ passed960

def fragment997 : Cert := (.advance 61 [5] (.choose (.advance 127 [3, 5, 11] (.choose (.advance 223 [3] (.choose .tail (.advance 255 [3, 11] .tail))) (.advance 223 [3] (.choose .tail (.advance 245 [3] .tail))))) (.advance 127 [3, 5] (.choose (.advance 223 [3] (.choose .tail (.advance 255 [11, 13] .tail))) (.advance 173 [3] .tail)))))
def boundary997 : List Boundary := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 5000 in
theorem passed997 : segmentCheck boundary997 fragment997 [7, 31, 43] 540672 307923 44 = true := by decide +kernel
theorem no_group_997 (model : Model I) : ¬ I [7, 31, 43] 540672 307923 44 :=
  segment_sound model (bs:=boundary997) sealed_nil _ passed997

def fragment959 : Cert := (.advance 31 [3, 5] (.choose .tail (.advance 43 [] (.choose (.advance 103 [3, 5] (.choose (.advance 127 [] (.choose (.advance 509 [3, 5, 7, 11] .tail) (.advance 413 [3, 5, 7] .tail))) (.advance 127 [] (.choose (.advance 255 [3, 11] .tail) (.advance 345 [3, 7] .tail))))) (.advance 103 [3] (.choose (.advance 127 [] (.choose (.advance 255 [5, 11] .tail) (.advance 207 [5] .tail))) (.advance 127 [] (.choose (.advance 255 [3, 5, 11] .tail) (.advance 209 [3, 5] .tail)))))))))
def boundary959 : List Boundary := [⟨[11, 13, 31],172032,93093,32⟩]
set_option maxHeartbeats 0 in
set_option maxRecDepth 5000 in
theorem passed959 : segmentCheck boundary959 fragment959 [11, 13] 5376 3003 14 = true := by decide +kernel
theorem no_group_959 (model : Model I) : ¬ I [11, 13] 5376 3003 14 :=
  segment_sound model (bs:=boundary959) (sealed_cons (s:=⟨[11, 13, 31],172032,93093,32⟩) (no_group_960 model) sealed_nil) _ passed959

def fragment1028 : Cert := (.advance 61 [3] (.choose (.advance 103 [3] (.choose (.advance 127 [11] (.choose (.advance 255 [3, 5, 11] .tail) (.advance 207 [5, 11] .tail))) (.advance 127 [11] (.choose (.advance 255 [3, 11] .tail) (.advance 245 [3, 11] .tail))))) (.advance 103 [3] (.choose (.advance 127 [3] (.choose (.advance 255 [5, 11, 13] .tail) (.advance 207 [5, 11] .tail))) (.advance 127 [3] (.choose (.advance 255 [3, 11, 13] .tail) (.advance 189 [11] .tail)))))))
def boundary1028 : List Boundary := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 5000 in
theorem passed1028 : segmentCheck boundary1028 fragment1028 [13, 31, 47] 688128 397761 48 = true := by decide +kernel
theorem no_group_1028 (model : Model I) : ¬ I [13, 31, 47] 688128 397761 48 :=
  segment_sound model (bs:=boundary1028) sealed_nil _ passed1028

def fragment1027 : Cert := (.advance 47 [] (.choose .tail (.advance 61 [3] (.choose (.advance 103 [3, 5, 7] (.choose (.advance 127 [11] (.choose (.advance 191 [] (.choose .tail (.advance 255 [3, 5, 11] .tail))) (.advance 191 [] (.choose .tail (.advance 207 [5] .tail))))) (.advance 127 [11] (.choose (.advance 191 [5] (.choose .tail (.advance 255 [3, 11] .tail))) (.advance 191 [5] (.choose .tail (.advance 245 [3] .tail))))))) (.advance 103 [3, 5, 7] (.choose (.advance 127 [3] (.choose (.advance 191 [5] (.choose .tail (.advance 255 [5, 11, 13] .tail))) (.advance 191 [5] (.choose .tail (.advance 207 [5] .tail))))) (.advance 125 [3] .tail)))))))
def boundary1027 : List Boundary := [⟨[13, 31, 47],688128,397761,48⟩]
set_option maxHeartbeats 0 in
set_option maxRecDepth 5000 in
theorem passed1027 : segmentCheck boundary1027 fragment1027 [3, 13, 31] 14336 8463 32 = true := by decide +kernel
theorem no_group_1027 (model : Model I) : ¬ I [3, 13, 31] 14336 8463 32 :=
  segment_sound model (bs:=boundary1027) (sealed_cons (s:=⟨[13, 31, 47],688128,397761,48⟩) (no_group_1028 model) sealed_nil) _ passed1027

def fragment1015 : Cert := (.advance 31 [5] (.choose (.advance 61 [3] (.choose (.advance 103 [3, 7] (.choose (.advance 127 [11] (.choose (.advance 255 [3, 5, 11] .tail) (.advance 207 [3, 5] .tail))) (.advance 127 [11] (.choose (.advance 255 [3, 11] .tail) (.advance 245 [3] .tail))))) (.advance 103 [3, 7] (.choose (.advance 127 [3] (.choose (.advance 255 [3, 5, 11, 13] .tail) (.advance 207 [3, 5] .tail))) (.advance 127 [3] (.choose (.advance 255 [3, 11, 13] .tail) (.advance 249 [3, 13] .tail))))))) (.advance 103 [3, 7] (.choose (.advance 127 [] (.choose (.advance 255 [3, 5, 11] .tail) (.advance 207 [3, 5] .tail))) (.advance 127 [] (.choose (.advance 255 [3, 11] .tail) (.advance 185 [3] .tail)))))))
def boundary1015 : List Boundary := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 5000 in
theorem passed1015 : segmentCheck boundary1015 fragment1015 [13, 23] 10752 6279 24 = true := by decide +kernel
theorem no_group_1015 (model : Model I) : ¬ I [13, 23] 10752 6279 24 :=
  segment_sound model (bs:=boundary1015) sealed_nil _ passed1015

def fragment958 : Cert := (.advance 13 [] (.choose .tail (.advance 31 [3] (.choose (.advance 43 [] (.choose .tail (.advance 61 [5] (.choose (.advance 127 [3, 11] (.choose (.advance 223 [3, 5] (.choose .tail (.advance 255 [3, 11] .tail))) (.advance 223 [3, 5] (.choose .tail (.advance 245 [3] .tail))))) (.advance 127 [3] (.choose (.advance 223 [3, 5] (.choose .tail (.advance 255 [11, 13] .tail))) (.advance 223 [3, 5] (.choose .tail (.advance 249 [13] .tail))))))))) (.advance 43 [] (.choose (.advance 127 [3, 5] (.choose .tail (.advance 173 [3] .tail))) (.advance 127 [3, 5] (.choose .tail (.advance 177 [3, 5] .tail)))))))))
def boundary958 : List Boundary := [⟨[11, 13],5376,3003,14⟩, ⟨[7, 31, 43],540672,307923,44⟩]
set_option maxHeartbeats 0 in
set_option maxRecDepth 5000 in
theorem passed958 : segmentCheck boundary958 fragment958 [7, 11] 384 231 12 = true := by decide +kernel
theorem no_group_958 (model : Model I) : ¬ I [7, 11] 384 231 12 :=
  segment_sound model (bs:=boundary958) (sealed_cons (s:=⟨[11, 13],5376,3003,14⟩) (no_group_959 model) (sealed_cons (s:=⟨[7, 31, 43],540672,307923,44⟩) (no_group_997 model) sealed_nil)) _ passed958

def fragment1056 : Cert := (.advance 41 [] (.choose (.advance 61 [] (.choose (.advance 123 [3, 11] .tail) (.advance 127 [3] (.choose .tail (.advance 163 [] (.choose .tail (.advance 165 [] .tail))))))) (.advance 47 [] (.choose (.advance 61 [5] (.choose (.advance 123 [3, 11] .tail) (.advance 95 [3] .tail))) (.advance 61 [5] (.choose (.advance 83 [3] (.choose (.advance 127 [11] (.choose .tail (.advance 167 [3] .tail))) (.advance 123 [3, 5, 11] .tail))) (.advance 83 [3] (.choose .tail (.advance 125 [3, 5] .tail)))))))))
def boundary1056 : List Boundary := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 5000 in
theorem passed1056 : segmentCheck boundary1056 fragment1056 [3, 7, 31] 1024 651 32 = true := by decide +kernel
theorem no_group_1056 (model : Model I) : ¬ I [3, 7, 31] 1024 651 32 :=
  segment_sound model (bs:=boundary1056) sealed_nil _ passed1056

def fragment957 : Cert := (.advance 11 [] (.choose .tail (.advance 13 [] (.choose (.advance 23 [3] (.choose .tail (.advance 31 [5] (.choose .tail (.advance 47 [] (.choose (.advance 103 [3] (.choose (.advance 127 [] (.choose .tail (.advance 207 [5, 11] .tail))) (.advance 127 [] (.choose .tail (.advance 189 [11] .tail))))) (.advance 103 [3, 5, 7] (.choose .tail (.advance 105 [] .tail))))))))) (.advance 23 [3] (.choose (.advance 31 [3] (.choose (.advance 61 [3, 5] (.choose (.advance 123 [3, 7, 11] .tail) (.advance 125 [3, 7] .tail))) (.advance 93 [3, 5, 7] .tail))) (.advance 31 [3] (.choose .tail (.advance 41 [] (.choose (.advance 83 [3] .tail) (.advance 47 [] (.choose (.advance 95 [3, 5] .tail) (.advance 83 [3, 5] (.choose .tail (.advance 113 [3, 5] .tail)))))))))))))))
def boundary957 : List Boundary := [⟨[7, 11],384,231,12⟩, ⟨[13, 23],10752,6279,24⟩, ⟨[3, 13, 31],14336,8463,32⟩, ⟨[3, 7, 31],1024,651,32⟩]
set_option maxHeartbeats 0 in
set_option maxRecDepth 5000 in
theorem passed957 : segmentCheck boundary957 fragment957 [3, 7] 32 21 8 = true := by decide +kernel
theorem no_group_957 (model : Model I) : ¬ I [3, 7] 32 21 8 :=
  segment_sound model (bs:=boundary957) (sealed_cons (s:=⟨[7, 11],384,231,12⟩) (no_group_958 model) (sealed_cons (s:=⟨[13, 23],10752,6279,24⟩) (no_group_1015 model) (sealed_cons (s:=⟨[3, 13, 31],14336,8463,32⟩) (no_group_1027 model) (sealed_cons (s:=⟨[3, 7, 31],1024,651,32⟩) (no_group_1056 model) sealed_nil)))) _ passed957

def fragment2 : Cert := (.advance 7 [] (.choose .tail (.advance 19 [3] (.choose (.advance 31 [] (.choose .tail (.advance 37 [] (.choose (.advance 73 [3] (.choose (.advance 127 [] (.choose (.advance 255 [5, 11] .tail) (.advance 147 [5] .tail))) (.advance 127 [] (.choose .tail (.advance 149 [3] .tail))))) (.advance 127 [3] (.choose .tail (.advance 151 [] (.choose .tail (.advance 153 [] .tail))))))))) (.advance 31 [] (.choose .tail (.advance 79 [3] (.choose .tail (.advance 81 [] .tail)))))))))
def boundary2 : List Boundary := [⟨[5, 7],192,105,8⟩, ⟨[19, 31],15360,8835,32⟩, ⟨[5, 31],768,465,32⟩]
set_option maxHeartbeats 0 in
set_option maxRecDepth 5000 in
theorem passed2 : segmentCheck boundary2 fragment2 [5] 24 15 6 = true := by decide +kernel
theorem no_group_2 (model : Model I) : ¬ I [5] 24 15 6 :=
  segment_sound model (bs:=boundary2) (sealed_cons (s:=⟨[5, 7],192,105,8⟩) (no_group_3 model) (sealed_cons (s:=⟨[19, 31],15360,8835,32⟩) (no_group_929 model) (sealed_cons (s:=⟨[5, 31],768,465,32⟩) (no_group_948 model) sealed_nil))) _ passed2

def fragment1070 : Cert := (.advance 31 [3] (.choose (.advance 43 [] (.choose (.advance 61 [] (.choose (.advance 123 [3, 5, 11] .tail) (.advance 87 [3, 5] .tail))) (.advance 61 [] (.choose (.advance 123 [3, 11] .tail) (.advance 125 [3] .tail))))) (.advance 43 [] (.choose (.advance 87 [3, 5] .tail) (.advance 89 [3] .tail)))))
def boundary1070 : List Boundary := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 5000 in
theorem passed1070 : segmentCheck boundary1070 fragment1070 [11] 48 33 12 = true := by decide +kernel
theorem no_group_1070 (model : Model I) : ¬ I [11] 48 33 12 :=
  segment_sound model (bs:=boundary1070) sealed_nil _ passed1070

def fragment1 : Cert := (.advance 5 [] (.choose .tail (.advance 7 [] (.choose .tail (.advance 11 [] (.choose .tail (.advance 23 [3] (.choose (.advance 31 [] (.choose (.advance 61 [3] (.choose .tail (.advance 63 [] .tail))) (.advance 93 [3, 7] .tail))) (.advance 31 [] (.choose (.advance 47 [] (.choose (.advance 61 [] (.choose .tail (.advance 95 [3] .tail))) (.advance 61 [] (.choose .tail (.advance 63 [] .tail))))) (.advance 47 [] (.choose .tail (.advance 65 [3] .tail)))))))))))))
def boundary1 : List Boundary := [⟨[5],24,15,6⟩, ⟨[3, 7],32,21,8⟩, ⟨[11],48,33,12⟩]
set_option maxHeartbeats 0 in
set_option maxRecDepth 5000 in
theorem passed1 : segmentCheck boundary1 fragment1 [3] 4 3 4 = true := by decide +kernel
theorem no_group_1 (model : Model I) : ¬ I [3] 4 3 4 :=
  segment_sound model (bs:=boundary1) (sealed_cons (s:=⟨[5],24,15,6⟩) (no_group_2 model) (sealed_cons (s:=⟨[3, 7],32,21,8⟩) (no_group_957 model) (sealed_cons (s:=⟨[11],48,33,12⟩) (no_group_1070 model) sealed_nil))) _ passed1

def fragment0 : Cert := (.choose .tail (.advance 7 [] (.choose (.advance 13 [] (.choose (.advance 31 [3, 5] (.choose (.advance 61 [3] (.choose .tail (.advance 63 [] .tail))) (.advance 53 [3] .tail))) (.advance 31 [3] (.choose (.advance 61 [5] (.choose .tail (.advance 63 [] .tail))) (.advance 57 [5] .tail))))) (.advance 31 [3] (.choose .tail (.advance 33 [] .tail))))))
def boundary0 : List Boundary := [⟨[3],4,3,4⟩]
set_option maxHeartbeats 0 in
set_option maxRecDepth 5000 in
theorem passed0 : segmentCheck boundary0 fragment0 [] 1 1 3 = true := by decide +kernel
theorem no_group_0 (model : Model I) : ¬ I [] 1 1 3 :=
  segment_sound model (bs:=boundary0) (sealed_cons (s:=⟨[3],4,3,4⟩) (no_group_1 model) sealed_nil) _ passed0

end Phantom167

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R49_H2_R1.H3 := by
  intro n hn huniq ht
  obtain ⟨C, _, _⟩ := OMA.W95.exists_simplePart hn huniq ht
  exact Phantom167.no_group_0 (C.complete_model C.remainder_bound) C.state_start
