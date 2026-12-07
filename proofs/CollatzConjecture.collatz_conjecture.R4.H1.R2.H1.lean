import OMAReductions.R_CollatzConjecture_collatz_conjecture_R4_H1_R2
import Mathlib

/-!
# Proof of `CollatzConjecture.collatz_conjecture.R4.H1.R2.H1`

For a predicate `S : ℕ → Prop` closed under halving (`1 ≤ n → S (2 * n) → S n`),
every `n ∈ [2, X)` with `S n` factors as `n = 2 ^ e * m` with `m = ordCompl[2] n` odd,
`S m`, `1 ≤ m < 2 ^ K`, and `e < K` where `K = Nat.log 2 X + 1`.
Summing `1 / (2 ^ e * m)` over `e < K` gives a factor at most `2`, so
`∑_{n ∈ [2, X), S n} 1 / n ≤ 2 * ∑_{j < K} |{m ∈ [2 ^ j, 2 ^ (j + 1)) | Odd m ∧ S m}| / 2 ^ j`.
Applying the odd dyadic Cesaro hypothesis at `8 * d` yields `d * LHS ≤ K / 4 ≤ (K - 1) / 2 < RHS`
for all `X ≥ 2 ^ (max K₀ 2)`.
-/

namespace CollatzR4H1R2H1Proof

open Classical

private lemma ico_two_pow_disjoint (K : ℕ) :
    Set.PairwiseDisjoint (↑(Finset.range K) : Set ℕ)
      (fun j => Finset.Ico (2 ^ j) (2 ^ (j + 1))) := by
  intro i _ j _ hij
  dsimp only [Function.onFun]
  rw [Finset.disjoint_left]
  intro x hxi hxj
  rw [Finset.mem_Ico] at hxi hxj
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · have hle : 2 ^ (i + 1) ≤ 2 ^ j := Nat.pow_le_pow_right (by decide) hlt
    omega
  · have hle : 2 ^ (j + 1) ≤ 2 ^ i := Nat.pow_le_pow_right (by decide) hgt
    omega

private lemma ico_one_two_pow_eq_biUnion (K : ℕ) :
    Finset.Ico 1 (2 ^ K) =
      (Finset.range K).biUnion (fun j => Finset.Ico (2 ^ j) (2 ^ (j + 1))) := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [Finset.range_add_one, Finset.biUnion_insert, ← ih, Finset.union_comm]
    have h1 : 1 ≤ 2 ^ K := Nat.one_le_two_pow
    have h2 : 2 ^ K ≤ 2 ^ (K + 1) := Nat.pow_le_pow_right (by decide) (Nat.le_succ K)
    exact (Finset.Ico_union_Ico_eq_Ico h1 h2).symm

private lemma shell_harmonic_gt (j : ℕ) :
    (1 / 2 : ℚ) < ∑ n ∈ Finset.Ico ((2 : ℕ) ^ j) (2 ^ (j + 1)), (1 : ℚ) / (n : ℚ) := by
  have hpow_pos : 0 < 2 ^ j := Nat.pow_pos (by decide)
  have hpow_lt : 2 ^ j < 2 ^ (j + 1) := by rw [pow_succ]; omega
  have hne : (Finset.Ico (2 ^ j) (2 ^ (j + 1))).Nonempty :=
    ⟨2 ^ j, Finset.mem_Ico.mpr ⟨le_rfl, hpow_lt⟩⟩
  have hlt : ∑ _n ∈ Finset.Ico ((2 : ℕ) ^ j) (2 ^ (j + 1)), (1 : ℚ) / (2 ^ (j + 1) : ℚ) <
      ∑ n ∈ Finset.Ico ((2 : ℕ) ^ j) (2 ^ (j + 1)), (1 : ℚ) / (n : ℚ) := by
    refine Finset.sum_lt_sum_of_nonempty hne fun n hn => ?_
    rw [Finset.mem_Ico] at hn
    have hn_pos : (0 : ℚ) < (n : ℚ) := by exact_mod_cast (lt_of_lt_of_le hpow_pos hn.1)
    have hn_lt : (n : ℚ) < (2 ^ (j + 1) : ℚ) := by exact_mod_cast hn.2
    exact one_div_lt_one_div_of_lt hn_pos hn_lt
  have hlhs : ∑ _n ∈ Finset.Ico ((2 : ℕ) ^ j) (2 ^ (j + 1)), (1 : ℚ) / (2 ^ (j + 1) : ℚ) = 1 / 2 := by
    rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
    have hsub : 2 ^ (j + 1) - 2 ^ j = 2 ^ j := by rw [pow_succ]; omega
    rw [hsub]
    push_cast
    have hne0 : (2 ^ j : ℚ) ≠ 0 := by positivity
    rw [pow_succ]
    field_simp [hne0]
  rwa [hlhs] at hlt

private lemma dyadic_harmonic_gt {K : ℕ} (hK : 1 ≤ K) :
    (K : ℚ) / 2 < ∑ n ∈ Finset.Ico (1 : ℕ) (2 ^ K), (1 : ℚ) / (n : ℚ) := by
  rw [ico_one_two_pow_eq_biUnion K, Finset.sum_biUnion (ico_two_pow_disjoint K)]
  have hne : (Finset.range K).Nonempty := ⟨0, Finset.mem_range.mpr (by omega)⟩
  have hlt : ∑ _j ∈ Finset.range K, (1 / 2 : ℚ) <
      ∑ j ∈ Finset.range K, ∑ n ∈ Finset.Ico ((2 : ℕ) ^ j) (2 ^ (j + 1)), (1 : ℚ) / (n : ℚ) :=
    Finset.sum_lt_sum_of_nonempty hne fun j _ => shell_harmonic_gt j
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one_div] at hlt
  exact hlt

private lemma geom_half_sum_eq (K : ℕ) :
    ∑ e ∈ Finset.range K, (1 : ℚ) / (2 ^ e : ℚ) = 2 - 2 / (2 ^ K : ℚ) := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [Finset.sum_range_succ, ih, pow_succ]
    have hne : (2 ^ K : ℚ) ≠ 0 := by positivity
    field_simp [hne]
    ring

private lemma closed_pow2_mul {S : ℕ → Prop} (hclosed : ∀ n : ℕ, 1 ≤ n → S (2 * n) → S n) :
    ∀ e m : ℕ, 1 ≤ m → S (2 ^ e * m) → S m := by
  intro e
  induction e with
  | zero => intro m _ hm; simpa using hm
  | succ e ih =>
    intro m hm hS
    apply ih m hm
    apply hclosed (2 ^ e * m) (Nat.mul_pos (Nat.pow_pos (by decide)) hm)
    have : 2 * (2 ^ e * m) = 2 ^ (e + 1) * m := by rw [pow_succ]; ring
    rwa [this]

private lemma odd_two_pow_decomp {n : ℕ} (hn : 1 ≤ n) :
    ∃ e m : ℕ, Odd m ∧ 1 ≤ m ∧ 2 ^ e * m = n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    by_cases he : Even n
    · obtain ⟨k, hk⟩ := he
      have hk1 : 1 ≤ k := by omega
      have hkn : k < n := by omega
      obtain ⟨e, m, hodd, hm1, hmul⟩ := ih k hkn hk1
      refine ⟨e + 1, m, hodd, hm1, ?_⟩
      rw [pow_succ]; linarith
    · exact ⟨0, n, Nat.not_even_iff_odd.mp he, hn, by simp⟩

private theorem target_proof :
    OMA.R_CollatzConjecture_collatz_conjecture_R4_H1_R2.H1 := by
  intro S hclosed hcesaro d hd
  obtain ⟨K₀, hK₀⟩ := hcesaro (8 * d) (by omega)
  refine ⟨2 ^ (max K₀ 2), fun X hX => ?_⟩
  let K : ℕ := Nat.log 2 X + 1
  have hX_pos : 0 < X := lt_of_lt_of_le (Nat.pow_pos (by decide)) hX
  have hlog_ge : max K₀ 2 ≤ Nat.log 2 X :=
    (Nat.le_log_iff_pow_le (by decide) hX_pos.ne').mpr hX
  have hK_ge_K0 : K₀ ≤ K := by dsimp [K]; omega
  have hK_ge2 : 2 ≤ K := by dsimp [K]; omega
  have hX_lt : X < 2 ^ K := Nat.lt_pow_succ_log_self (by decide) X
  have hpow_le_X : 2 ^ (K - 1) ≤ X := by
    have : K - 1 = Nat.log 2 X := Nat.add_sub_cancel _ 1
    rw [this]
    exact Nat.pow_log_le_self 2 hX_pos.ne'
  let M : Finset ℕ := (Finset.Ico 1 (2 ^ K)).filter (fun m => Odd m ∧ S m)
  let φ : ℕ × ℕ → ℕ := fun p => 2 ^ p.1 * p.2
  have hsub : (Finset.Ico 2 X).filter S ⊆ ((Finset.range K) ×ˢ M).image φ := by
    intro n hn
    rw [Finset.mem_filter, Finset.mem_Ico] at hn
    obtain ⟨⟨hn2, hnX⟩, hSn⟩ := hn
    obtain ⟨e, m, hodd, hm1, hmul⟩ := odd_two_pow_decomp (by omega : 1 ≤ n)
    have hSm : S m := closed_pow2_mul hclosed e m hm1 (hmul.symm ▸ hSn)
    have he_lt : e < K := by
      have h2e_le : 2 ^ e ≤ n := by
        calc 2 ^ e = 2 ^ e * 1 := (mul_one _).symm
          _ ≤ 2 ^ e * m := Nat.mul_le_mul_left _ hm1
          _ = n := hmul
      by_contra hge
      have hK_le : K ≤ e := by omega
      have : 2 ^ K ≤ 2 ^ e := Nat.pow_le_pow_right (by decide) hK_le
      omega
    have hm_lt : m < 2 ^ K := by
      have hm_le : m ≤ n := by
        calc m = 1 * m := (one_mul _).symm
          _ ≤ 2 ^ e * m := Nat.mul_le_mul_right m Nat.one_le_two_pow
          _ = n := hmul
      omega
    rw [Finset.mem_image]
    refine ⟨(e, m), Finset.mem_product.mpr ⟨Finset.mem_range.mpr he_lt, ?_⟩, hmul⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hm1, hm_lt⟩, hodd, hSm⟩
  have hsum_le_prod :
      ∑ n ∈ (Finset.Ico 2 X).filter S, (1 : ℚ) / n ≤
      (∑ e ∈ Finset.range K, (1 : ℚ) / (2 ^ e : ℚ)) * ∑ m ∈ M, (1 : ℚ) / m := by
    calc ∑ n ∈ (Finset.Ico 2 X).filter S, (1 : ℚ) / n
        ≤ ∑ n ∈ ((Finset.range K) ×ˢ M).image φ, (1 : ℚ) / n :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
      _ ≤ ∑ p ∈ (Finset.range K) ×ˢ M, (1 : ℚ) / (φ p : ℚ) :=
          Finset.sum_image_le_of_nonneg (fun _ _ => by positivity)
      _ = ∑ e ∈ Finset.range K, ∑ m ∈ M, (1 : ℚ) / (2 ^ e : ℚ) * ((1 : ℚ) / m) := by
          rw [Finset.sum_product]
          refine Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun m _ => ?_
          simp only [φ, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
          ring
      _ = (∑ e ∈ Finset.range K, (1 : ℚ) / (2 ^ e : ℚ)) * ∑ m ∈ M, (1 : ℚ) / m := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun e _ => ?_
          rw [Finset.mul_sum]
  have hgeom : ∑ e ∈ Finset.range K, (1 : ℚ) / (2 ^ e : ℚ) ≤ 2 := by
    rw [geom_half_sum_eq K]
    have : (0 : ℚ) ≤ 2 / (2 ^ K : ℚ) := by positivity
    linarith
  have hM_eq :
      M = (Finset.range K).biUnion (fun j =>
        (Finset.Ico (2 ^ j) (2 ^ (j + 1))).filter (fun m => Odd m ∧ S m)) := by
    dsimp [M]
    rw [ico_one_two_pow_eq_biUnion K, Finset.filter_biUnion]
  have hM_disj :
      Set.PairwiseDisjoint (↑(Finset.range K) : Set ℕ)
        (fun j => (Finset.Ico (2 ^ j) (2 ^ (j + 1))).filter (fun m => Odd m ∧ S m)) := by
    intro i hi j hj hij
    exact (ico_two_pow_disjoint K hi hj hij).mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  have hM_sum_le :
      ∑ m ∈ M, (1 : ℚ) / m ≤
      ∑ j ∈ Finset.range K,
        (((Finset.Ico (2 ^ j) (2 ^ (j + 1))).filter (fun m => Odd m ∧ S m)).card : ℚ) /
          (2 ^ j : ℚ) := by
    rw [hM_eq, Finset.sum_biUnion hM_disj]
    refine Finset.sum_le_sum fun j _ => ?_
    have hpow_pos : (0 : ℚ) < (2 ^ j : ℚ) := by positivity
    calc ∑ m ∈ (Finset.Ico (2 ^ j) (2 ^ (j + 1))).filter (fun m => Odd m ∧ S m), (1 : ℚ) / m
        ≤ ∑ _m ∈ (Finset.Ico (2 ^ j) (2 ^ (j + 1))).filter (fun m => Odd m ∧ S m),
            (1 : ℚ) / (2 ^ j : ℚ) := by
          refine Finset.sum_le_sum fun m hm => ?_
          have hmem := Finset.mem_Ico.mp (Finset.mem_filter.mp hm).1
          exact one_div_le_one_div_of_le hpow_pos (by exact_mod_cast hmem.1)
      _ = (((Finset.Ico (2 ^ j) (2 ^ (j + 1))).filter (fun m => Odd m ∧ S m)).card : ℚ) /
            (2 ^ j : ℚ) := by
          rw [Finset.sum_const, nsmul_eq_mul, mul_one_div]
  have hces :
      (8 * d : ℚ) * ∑ j ∈ Finset.range K,
        (((Finset.Ico (2 ^ j) (2 ^ (j + 1))).filter (fun m => Odd m ∧ S m)).card : ℚ) /
          (2 ^ j : ℚ) ≤ (K : ℚ) := by
    have h := hK₀ K hK_ge_K0
    push_cast at h
    exact h
  have hM_nn : (0 : ℚ) ≤ ∑ m ∈ M, (1 : ℚ) / m := Finset.sum_nonneg fun _ _ => by positivity
  have hd_pos : (0 : ℚ) < (d : ℚ) := Nat.cast_pos.mpr hd
  have hlhs : (d : ℚ) * ∑ n ∈ (Finset.Ico 2 X).filter S, (1 : ℚ) / n ≤ (K : ℚ) / 4 := by
    set A : ℚ := ∑ n ∈ (Finset.Ico 2 X).filter S, (1 : ℚ) / n
    set B : ℚ := ∑ j ∈ Finset.range K,
      (((Finset.Ico (2 ^ j) (2 ^ (j + 1))).filter (fun m => Odd m ∧ S m)).card : ℚ) / (2 ^ j : ℚ)
    have h1 : A ≤ 2 * B := by
      calc A
          ≤ (∑ e ∈ Finset.range K, (1 : ℚ) / (2 ^ e : ℚ)) * ∑ m ∈ M, (1 : ℚ) / m := hsum_le_prod
        _ ≤ 2 * ∑ m ∈ M, (1 : ℚ) / m := mul_le_mul_of_nonneg_right hgeom hM_nn
        _ ≤ 2 * B := mul_le_mul_of_nonneg_left hM_sum_le (by norm_num)
    have h2 : (d : ℚ) * A ≤ (d : ℚ) * (2 * B) := mul_le_mul_of_nonneg_left h1 hd_pos.le
    have h3 : (8 * d : ℚ) * B ≤ (K : ℚ) := hces
    linarith
  have hrhs : (K : ℚ) / 4 < ∑ n ∈ Finset.Ico (1 : ℕ) X, (1 : ℚ) / (n : ℚ) := by
    have hsub_X : Finset.Ico (1 : ℕ) (2 ^ (K - 1)) ⊆ Finset.Ico (1 : ℕ) X :=
      Finset.Ico_subset_Ico_right hpow_le_X
    set H1 : ℚ := ∑ n ∈ Finset.Ico (1 : ℕ) (2 ^ (K - 1)), (1 : ℚ) / (n : ℚ)
    set H2 : ℚ := ∑ n ∈ Finset.Ico (1 : ℕ) X, (1 : ℚ) / (n : ℚ)
    have h1 : ((K - 1 : ℕ) : ℚ) / 2 < H1 := dyadic_harmonic_gt (by omega)
    have h2 : H1 ≤ H2 :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub_X (fun _ _ _ => by positivity)
    have hK_cast : ((K - 1 : ℕ) : ℚ) = (K : ℚ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ K), Nat.cast_one]
    have hK_q : (2 : ℚ) ≤ (K : ℚ) := by exact_mod_cast hK_ge2
    linarith
  exact lt_of_le_of_lt hlhs hrhs

end CollatzR4H1R2H1Proof

theorem OMA.solution : OMA.R_CollatzConjecture_collatz_conjecture_R4_H1_R2.H1 :=
  CollatzR4H1R2H1Proof.target_proof
