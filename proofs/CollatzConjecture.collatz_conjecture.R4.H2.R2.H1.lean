import OMAReductions.R_CollatzConjecture_collatz_conjecture_R4_H2_R2
import Mathlib

/-!
# Proof of `CollatzConjecture.collatz_conjecture.R4.H2.R2.H1`

Unconditional dyadic shell-to-harmonic comparison at scale `2 ^ K`:
- On each dyadic shell `[2 ^ j, 2 ^ (j + 1))`, every `n` satisfies `1 / n ≤ 1 / 2 ^ j`,
  bounding the `S`-filtered harmonic sum by `∑_{j < K} |S ∩ [2 ^ j, 2 ^ (j + 1))| / 2 ^ j ≤ K / (2 d)`.
- Conversely, every `n ∈ [2 ^ j, 2 ^ (j + 1))` satisfies `1 / 2 ^ (j + 1) < 1 / n`, so each
  nonempty shell has harmonic sum strictly greater than `(2 ^ j) / (2 ^ (j + 1)) = 1 / 2`,
  giving `K / 2 < ∑_{n ∈ [1, 2 ^ K)} 1 / n` for all `K ≥ 1`.
-/

namespace CollatzR4H2R2H1Proof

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
  have hpow_lt : 2 ^ j < 2 ^ (j + 1) := by
    rw [pow_succ]; omega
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

private theorem target_proof :
    OMA.R_CollatzConjecture_collatz_conjecture_R4_H2_R2.H1 := by
  intro S d K hd hK hbound
  have hfilter_eq :
      @Finset.filter ℕ S (fun _ => Classical.propDecidable _) (Finset.Ico 1 (2 ^ K)) =
        (Finset.range K).biUnion (fun j =>
          @Finset.filter ℕ S (fun _ => Classical.propDecidable _)
            (Finset.Ico (2 ^ j) (2 ^ (j + 1)))) := by
    rw [ico_one_two_pow_eq_biUnion K, Finset.filter_biUnion]
  have hdisj_f :
      Set.PairwiseDisjoint (↑(Finset.range K) : Set ℕ)
        (fun j => @Finset.filter ℕ S (fun _ => Classical.propDecidable _)
          (Finset.Ico (2 ^ j) (2 ^ (j + 1)))) := by
    intro i hi j hj hij
    exact (ico_two_pow_disjoint K hi hj hij).mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  have hsum_le :
      ∑ n ∈ @Finset.filter ℕ S (fun _ => Classical.propDecidable _) (Finset.Ico 1 (2 ^ K)),
        (1 : ℚ) / n ≤
      ∑ j ∈ Finset.range K,
        ((@Finset.filter ℕ S (fun _ => Classical.propDecidable _)
          (Finset.Ico (2 ^ j) (2 ^ (j + 1)))).card : ℚ) / (2 ^ j : ℚ) := by
    rw [hfilter_eq, Finset.sum_biUnion hdisj_f]
    refine Finset.sum_le_sum fun j _ => ?_
    have hpow_pos : (0 : ℚ) < (2 ^ j : ℚ) := by positivity
    calc ∑ n ∈ @Finset.filter ℕ S (fun _ => Classical.propDecidable _)
            (Finset.Ico (2 ^ j) (2 ^ (j + 1))), (1 : ℚ) / n
        ≤ ∑ _n ∈ @Finset.filter ℕ S (fun _ => Classical.propDecidable _)
            (Finset.Ico (2 ^ j) (2 ^ (j + 1))), (1 : ℚ) / (2 ^ j : ℚ) := by
          refine Finset.sum_le_sum fun n hn => ?_
          have hmem := Finset.mem_Ico.mp (Finset.mem_filter.mp hn).1
          exact one_div_le_one_div_of_le hpow_pos (by exact_mod_cast hmem.1)
      _ = ((@Finset.filter ℕ S (fun _ => Classical.propDecidable _)
            (Finset.Ico (2 ^ j) (2 ^ (j + 1)))).card : ℚ) / (2 ^ j : ℚ) := by
          rw [Finset.sum_const, nsmul_eq_mul, mul_one_div]
  have hd0 : (0 : ℚ) ≤ (d : ℚ) := Nat.cast_nonneg d
  have hlhs :
      (d : ℚ) * ∑ n ∈ @Finset.filter ℕ S (fun _ => Classical.propDecidable _)
          (Finset.Ico 1 (2 ^ K)), (1 : ℚ) / n ≤ (K : ℚ) / 2 := by
    set A : ℚ := ∑ n ∈ @Finset.filter ℕ S (fun _ => Classical.propDecidable _)
      (Finset.Ico 1 (2 ^ K)), (1 : ℚ) / n
    set B : ℚ := ∑ j ∈ Finset.range K,
      ((@Finset.filter ℕ S (fun _ => Classical.propDecidable _)
        (Finset.Ico (2 ^ j) (2 ^ (j + 1)))).card : ℚ) / (2 ^ j : ℚ)
    have h1 : (d : ℚ) * A ≤ (d : ℚ) * B := mul_le_mul_of_nonneg_left hsum_le hd0
    have h2 : (2 * d : ℚ) * B ≤ (K : ℚ) := hbound
    linarith
  exact lt_of_le_of_lt hlhs (dyadic_harmonic_gt hK)

end CollatzR4H2R2H1Proof

theorem OMA.solution : OMA.R_CollatzConjecture_collatz_conjecture_R4_H2_R2.H1 :=
  CollatzR4H2R2H1Proof.target_proof
