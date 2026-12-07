import OMAStatements.S_mo_222182
import Mathlib

open Filter
open scoped Topology

namespace P222182
open OMA.S_mo_222182

lemma pd {n e : ℕ} (hn : 0 < n) (he : e ∣ n) (hlt : e < n) : e ≤ n / n.minFac := by
  obtain ⟨k, rfl⟩ := he
  have hk0 : k ≠ 0 := by rintro rfl; simp at hn
  have hk1 : k ≠ 1 := by rintro rfl; simp at hlt
  have hk2 : 2 ≤ k := by omega
  have hmin : (e * k).minFac ≤ k := Nat.minFac_le_of_dvd hk2 (dvd_mul_left k e)
  have hpos : 0 < (e * k).minFac := Nat.minFac_pos _
  calc e = e * k / k := by rw [Nat.mul_div_cancel _ (by omega)]
    _ ≤ e * k / (e * k).minFac := Nat.div_le_div_left hmin hpos

lemma cand_adm (M N : ℕ) : Admissible M N (candidate M N) := by
  refine ⟨Finset.filter_subset _ _, ?_⟩
  intro a ha b hb hab
  simp only [Finset.mem_coe, candidate, Finset.mem_filter, Finset.mem_Icc] at ha hb
  have ha0 : 0 < a := by omega
  have hb0 : 0 < b := by omega
  rcases (Nat.gcd_le_left b ha0).lt_or_eq with h | h
  · exact le_trans (pd ha0 (Nat.gcd_dvd_left a b) h) ha.2
  · have hdvd : a ∣ b := by rw [← h]; exact Nat.gcd_dvd_right a b
    have hlt : a < b := lt_of_le_of_ne (Nat.le_of_dvd hb0 hdvd) hab
    rw [h]
    exact le_trans (pd hb0 hdvd hlt) hb.2

lemma card_le (M N : ℕ) (hM : 0 < M) (A : Finset ℕ) (hA : Admissible M N A) :
    A.card ≤ (candidate M N).card := by
  classical
  obtain ⟨hsub, hpw⟩ := hA
  let φ : ℕ → ℕ := fun a => if h : ∃ m, m ∣ a ∧ M < m then Nat.find h else 0
  -- properties of φ on A \ candidate
  have key : ∀ a ∈ A \ candidate M N,
      φ a ∣ a ∧ M < φ a ∧ φ a < a ∧ φ a ∈ candidate M N \ A := by
    intro a ha
    rw [Finset.mem_sdiff] at ha
    obtain ⟨haA, hac⟩ := ha
    have haI := Finset.mem_Icc.1 (hsub haA)
    have hd : M < a / a.minFac := by
      by_contra hc
      push Not at hc
      exact hac (Finset.mem_filter.2 ⟨hsub haA, hc⟩)
    have ha2 : 2 ≤ a := by
      by_contra hc
      have : a = 1 := by omega
      subst this
      simp at hd
      omega
    have hex : ∃ m, m ∣ a ∧ M < m := ⟨a / a.minFac, Nat.div_dvd_of_dvd (Nat.minFac_dvd a), hd⟩
    have hφ : φ a = Nat.find hex := by simp only [φ, dif_pos hex]
    have hspec := Nat.find_spec hex
    have hle : Nat.find hex ≤ a / a.minFac :=
      Nat.find_min' hex ⟨Nat.div_dvd_of_dvd (Nat.minFac_dvd a), hd⟩
    have hlt' : a / a.minFac < a :=
      Nat.div_lt_self (by omega) (Nat.Prime.one_lt (Nat.minFac_prime (by omega)))
    set m := Nat.find hex with hm
    have hm2 : 2 ≤ m := by omega
    have hmdiv : m / m.minFac ≤ M := by
      by_contra hc
      push Not at hc
      have hlt2 : m / m.minFac < m :=
        Nat.div_lt_self (by omega) (Nat.Prime.one_lt (Nat.minFac_prime (by omega)))
      exact Nat.find_min hex hlt2
        ⟨dvd_trans (Nat.div_dvd_of_dvd (Nat.minFac_dvd m)) hspec.1, hc⟩
    rw [hφ]
    refine ⟨hspec.1, hspec.2, lt_of_le_of_lt hle hlt', ?_⟩
    rw [Finset.mem_sdiff]
    refine ⟨Finset.mem_filter.2 ⟨Finset.mem_Icc.2 ⟨by omega, ?_⟩, hmdiv⟩, ?_⟩
    · have := Nat.le_of_dvd (by omega) hspec.1
      omega
    · intro hmA
      have hne : m ≠ a := by omega
      have : Nat.gcd m a ≤ M := hpw hmA haA hne
      rw [Nat.gcd_eq_left hspec.1] at this
      omega
  have h1 : (A \ candidate M N).card ≤ (candidate M N \ A).card := by
    apply Finset.card_le_card_of_injOn φ
    · intro a ha
      exact (key a ha).2.2.2
    · intro a1 ha1 a2 ha2 heq
      by_contra hne
      have k1 := key a1 ha1
      have k2 := key a2 ha2
      have hA1 : a1 ∈ A := (Finset.mem_sdiff.1 ha1).1
      have hA2 : a2 ∈ A := (Finset.mem_sdiff.1 ha2).1
      have hg : Nat.gcd a1 a2 ≤ M := hpw hA1 hA2 hne
      have hd1 : φ a1 ∣ Nat.gcd a1 a2 := Nat.dvd_gcd k1.1 (heq ▸ k2.1)
      have hpos : 0 < Nat.gcd a1 a2 := Nat.gcd_pos_of_pos_left _ (by omega)
      have := Nat.le_of_dvd hpos hd1
      omega
  have e1 := Finset.card_sdiff_add_card_inter A (candidate M N)
  have e2 := Finset.card_sdiff_add_card_inter (candidate M N) A
  rw [Finset.inter_comm] at e2
  omega

lemma part1 (M N : ℕ) (hM : 0 < M) :
    IsGreatest {k : ℕ | ∃ A : Finset ℕ, Admissible M N A ∧ A.card = k} (extremal M N) :=
  ⟨⟨candidate M N, cand_adm M N, rfl⟩, by rintro k ⟨A, hA, rfl⟩; exact card_le M N hM A hA⟩

lemma ext_bound (m N K : ℕ) :
    extremal m N ≤ K * (m + 1) + Nat.totient (Nat.lcmUpto K) * (N / Nat.lcmUpto K + 1) := by
  classical
  set P := Nat.lcmUpto K with hPdef
  have hP : P ≠ 0 := Nat.lcmUpto_ne_zero K
  have hsub : candidate m N ⊆
      Finset.Icc 1 (K * (m + 1)) ∪ (Finset.Ico 1 (1 + N)).filter (fun x => P.Coprime x) := by
    intro n hn
    simp only [candidate, Finset.mem_filter, Finset.mem_Icc] at hn
    rw [Finset.mem_union]
    by_cases hle : n ≤ K * (m + 1)
    · left
      exact Finset.mem_Icc.2 ⟨hn.1.1, hle⟩
    · right
      rw [Finset.mem_filter, Finset.mem_Ico]
      refine ⟨⟨hn.1.1, by omega⟩, ?_⟩
      apply Nat.coprime_of_dvd
      intro p hp hpP hpn
      have hpK : p ≤ K := by
        have : p ∈ P.primeFactors := Nat.mem_primeFactors.2 ⟨hp, hpP, hP⟩
        rw [hPdef, Nat.primeFactors_lcmUpto, Nat.mem_primesLE] at this
        exact this.1
      have hq : n.minFac ≤ K := le_trans (Nat.minFac_le_of_dvd hp.two_le hpn) hpK
      have hq0 : 0 < n.minFac := Nat.minFac_pos n
      have h1 : n < n / n.minFac * n.minFac + n.minFac := Nat.lt_div_mul_add hq0
      have h2 : n / n.minFac * n.minFac + n.minFac ≤ (m + 1) * K := by
        calc n / n.minFac * n.minFac + n.minFac = (n / n.minFac + 1) * n.minFac := by ring
          _ ≤ (m + 1) * K := Nat.mul_le_mul (by omega) hq
      apply hle
      calc n ≤ (m + 1) * K := le_of_lt (lt_of_lt_of_le h1 h2)
        _ = K * (m + 1) := mul_comm _ _
  calc extremal m N = (candidate m N).card := rfl
    _ ≤ (Finset.Icc 1 (K * (m + 1)) ∪
          (Finset.Ico 1 (1 + N)).filter (fun x => P.Coprime x)).card := Finset.card_le_card hsub
    _ ≤ (Finset.Icc 1 (K * (m + 1))).card +
          ((Finset.Ico 1 (1 + N)).filter (fun x => P.Coprime x)).card := Finset.card_union_le _ _
    _ ≤ K * (m + 1) + Nat.totient P * (N / P + 1) := by
        apply add_le_add
        · simp
        · exact Nat.Ico_filter_coprime_le 1 N hP

lemma phi_ratio (K : ℕ) :
    (Nat.totient (Nat.lcmUpto K) : ℝ) / Nat.lcmUpto K =
      ∏ p ∈ Nat.primesLE K, (1 - 1 / (p : ℝ)) := by
  have h := Nat.totient_mul_prod_primeFactors (Nat.lcmUpto K)
  rw [Nat.primeFactors_lcmUpto] at h
  have hP : (0 : ℝ) < Nat.lcmUpto K := by exact_mod_cast Nat.lcmUpto_pos K
  have hprod : (0 : ℝ) < ∏ p ∈ Nat.primesLE K, (p : ℝ) :=
    Finset.prod_pos (fun p hp => by exact_mod_cast (Nat.mem_primesLE.1 hp).2.pos)
  have hR : (Nat.totient (Nat.lcmUpto K) : ℝ) * ∏ p ∈ Nat.primesLE K, (p : ℝ) =
      (Nat.lcmUpto K : ℝ) * ∏ p ∈ Nat.primesLE K, ((p : ℝ) - 1) := by
    have := congrArg (fun x : ℕ => (x : ℝ)) h
    simp only [Nat.cast_mul, Nat.cast_prod] at this
    rw [this]
    congr 1
    apply Finset.prod_congr rfl
    intro p hp
    rw [Nat.cast_sub (Nat.mem_primesLE.1 hp).2.one_le, Nat.cast_one]
  have e1 : ∏ p ∈ Nat.primesLE K, (1 - 1 / (p : ℝ)) =
      (∏ p ∈ Nat.primesLE K, ((p : ℝ) - 1)) / ∏ p ∈ Nat.primesLE K, (p : ℝ) := by
    rw [← Finset.prod_div_distrib]
    apply Finset.prod_congr rfl
    intro p hp
    have : (p : ℝ) ≠ 0 := by exact_mod_cast (Nat.mem_primesLE.1 hp).2.ne_zero
    field_simp
  rw [e1, div_eq_div_iff hP.ne' hprod.ne', hR, mul_comm]

lemma prod_small (ε : ℝ) (hε : 0 < ε) : ∃ K, ∏ p ∈ Nat.primesLE K, (1 - 1 / (p : ℝ)) < ε := by
  have hnn : ∀ n : ℕ, 0 ≤ Set.indicator {p | p.Prime} (fun n : ℕ => (1 : ℝ) / n) n :=
    fun n => Set.indicator_nonneg (fun n _ => by positivity) n
  have hdiv := (not_summable_iff_tendsto_nat_atTop_of_nonneg hnn).1 not_summable_one_div_on_primes
  obtain ⟨n, hn⟩ := (hdiv.eventually_ge_atTop (Real.log (1 / ε) + 1)).exists
  refine ⟨n, ?_⟩
  have hsum : ∑ i ∈ Finset.range n, Set.indicator {p | p.Prime} (fun n : ℕ => (1 : ℝ) / n) i ≤
      ∑ p ∈ Nat.primesLE n, 1 / (p : ℝ) := by
    have : ∑ i ∈ Finset.range n, Set.indicator {p | p.Prime} (fun n : ℕ => (1 : ℝ) / n) i =
        ∑ p ∈ Nat.primesBelow n, 1 / (p : ℝ) := by
      rw [Nat.primesBelow_eq_filter_range, Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro i _
      simp [Set.indicator_apply]
    rw [this]
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro p hp
      rw [Nat.mem_primesLE]
      rw [Nat.mem_primesBelow] at hp
      exact ⟨hp.1.le, hp.2⟩
    · intro i _ _; positivity
  have hle : ∏ p ∈ Nat.primesLE n, (1 - 1 / (p : ℝ)) ≤ ∏ p ∈ Nat.primesLE n, Real.exp (-(1 / (p : ℝ))) := by
    apply Finset.prod_le_prod
    · intro p hp
      have h1 : (1 : ℝ) ≤ p := by exact_mod_cast (Nat.mem_primesLE.1 hp).2.one_le
      have : 1 / (p : ℝ) ≤ 1 := by rw [div_le_one (by linarith)]; exact h1
      linarith
    · intro p _
      have := Real.add_one_le_exp (-(1 / (p : ℝ)))
      linarith
  rw [← Real.exp_sum, Finset.sum_neg_distrib] at hle
  have hexp : Real.exp (-(∑ p ∈ Nat.primesLE n, 1 / (p : ℝ))) < ε := by
    calc Real.exp (-(∑ p ∈ Nat.primesLE n, 1 / (p : ℝ))) ≤ Real.exp (-(Real.log (1 / ε) + 1)) :=
          Real.exp_le_exp.2 (by linarith)
      _ < Real.exp (-(Real.log (1 / ε))) := Real.exp_lt_exp.2 (by linarith)
      _ = ε := by rw [Real.exp_neg, Real.exp_log (by positivity)]; field_simp
  linarith

lemma part2 (M : ℕ → ℕ) (hM : Tendsto (fun N : ℕ => (M N : ℝ) / N) atTop (𝓝 0)) :
    Tendsto (fun N : ℕ => (extremal (M N) N : ℝ) / N) atTop (𝓝 0) := by
  rw [tendsto_order]
  refine ⟨fun a ha => Eventually.of_forall fun N => lt_of_lt_of_le ha (by positivity),
    fun a ha => ?_⟩
  obtain ⟨K, hK⟩ := prod_small a ha
  set P := Nat.lcmUpto K with hPdef
  have hP : (0 : ℝ) < P := by exact_mod_cast Nat.lcmUpto_pos K
  have hr : (Nat.totient P : ℝ) / P < a := by rw [hPdef, phi_ratio]; exact hK
  have hg : Tendsto (fun N : ℕ => (K : ℝ) * ((M N : ℝ) / N) + ((K : ℝ) + Nat.totient P) / N +
      (Nat.totient P : ℝ) / P) atTop (𝓝 ((K : ℝ) * 0 + 0 + (Nat.totient P : ℝ) / P)) :=
    ((hM.const_mul _).add (tendsto_const_div_atTop_nhds_zero_nat _)).add tendsto_const_nhds
  rw [mul_zero, zero_add, zero_add] at hg
  filter_upwards [hg.eventually (gt_mem_nhds hr), eventually_ge_atTop 1] with N hN hN1
  refine lt_of_le_of_lt ?_ hN
  have hb := ext_bound (M N) N K
  rw [← hPdef] at hb
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN1
  have hb' : (extremal (M N) N : ℝ) ≤
      (K : ℝ) * ((M N : ℝ) + 1) + (Nat.totient P : ℝ) * (((N / P : ℕ) : ℝ) + 1) := by
    exact_mod_cast hb
  have hdiv : ((N / P : ℕ) : ℝ) ≤ (N : ℝ) / P := Nat.cast_div_le
  have hphi : (0 : ℝ) ≤ Nat.totient P := Nat.cast_nonneg _
  rw [div_le_iff₀ hNpos]
  have eq : ((K : ℝ) * ((M N : ℝ) / N) + ((K : ℝ) + Nat.totient P) / N +
      (Nat.totient P : ℝ) / P) * N =
      (K : ℝ) * (M N : ℝ) + K + Nat.totient P + (Nat.totient P : ℝ) * ((N : ℝ) / P) := by
    field_simp
    ring
  rw [eq]
  nlinarith [mul_le_mul_of_nonneg_left hdiv hphi]

end P222182

theorem OMA.solution : type_of% @OMA.S_mo_222182.main :=
  ⟨fun M N hM => P222182.part1 M N hM, fun M hM => P222182.part2 M hM⟩
