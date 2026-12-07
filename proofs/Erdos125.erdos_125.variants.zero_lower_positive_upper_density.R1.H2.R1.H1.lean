import OMAReductions.R_Erdos125_erdos_125_variants_zero_lower_positive_upper_density_R1_H2_R1
import Mathlib

-- Step Erdos125.erdos_125.variants.zero_lower_positive_upper_density.R1.H2.R1.H1: every sum of distinct powers of 3 plus a sum of distinct powers of 4 lies in the digit sumset.

/-!
A sum of distinct powers of `b ≥ 2` has all its base `b` digits equal to 0 or 1. Proof by strong induction on
the value: splitting off the exponent 0 writes the sum as `e + b * y` with `e ∈ {0, 1}` and `y` again a sum of
distinct powers (exponents shifted down by one), so the last digit is `e` and the other digits are those of `y`.
The step then takes the two summands themselves as the members of the two digit sets.
-/

private theorem sum_split (b : ℕ) (s : Finset ℕ) :
    ∑ i ∈ s, b ^ i = (if 0 ∈ s then 1 else 0) +
      b * ∑ i ∈ s.preimage Nat.succ Nat.succ_injective.injOn, b ^ i := by
  rw [← Finset.sum_filter_add_sum_filter_not s (fun i => i = 0)]
  congr 1
  · rw [Finset.sum_filter, Finset.sum_ite_eq']
    simp
  · rw [Finset.mul_sum]
    have h : s.filter (fun i => ¬ i = 0) =
        (s.preimage Nat.succ Nat.succ_injective.injOn).image Nat.succ := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_preimage]
      constructor
      · rintro ⟨hi, h0⟩
        obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero h0
        exact ⟨j, hi, rfl⟩
      · rintro ⟨j, hj, rfl⟩
        exact ⟨hj, Nat.succ_ne_zero j⟩
    rw [h, Finset.sum_image (fun _ _ _ _ e => Nat.succ_injective e)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Nat.succ_eq_add_one, pow_succ, mul_comm]

private theorem dig (b : ℕ) (hb : 2 ≤ b) : ∀ x : ℕ, ∀ s : Finset ℕ, x = ∑ i ∈ s, b ^ i →
    ∀ d ∈ Nat.digits b x, d = 0 ∨ d = 1 := by
  intro x
  induction x using Nat.strong_induction_on with
  | _ x ih =>
    intro s hs d hd
    rcases Nat.eq_zero_or_pos x with rfl | hx
    · simp at hd
    · rw [Nat.digits_def' (by omega) hx] at hd
      rw [sum_split] at hs
      have hmod : x % b = if 0 ∈ s then 1 else 0 := by
        rw [hs, Nat.add_mul_mod_self_left]
        split_ifs
        · exact Nat.mod_eq_of_lt (by omega)
        · simp
      have hdiv : x / b = ∑ i ∈ s.preimage Nat.succ Nat.succ_injective.injOn, b ^ i := by
        rw [hs, Nat.add_mul_div_left _ _ (by omega)]
        split_ifs
        · rw [Nat.div_eq_of_lt (by omega), Nat.zero_add]
        · simp
      rcases List.mem_cons.mp hd with h | h
      · rw [h, hmod]
        split_ifs <;> simp
      · rw [hdiv] at h
        have hlt : ∑ i ∈ s.preimage Nat.succ Nat.succ_injective.injOn, b ^ i < x := by
          have h2 := Nat.mul_le_mul_right
            (∑ i ∈ s.preimage Nat.succ Nat.succ_injective.injOn, b ^ i) hb
          omega
        exact ih _ hlt _ rfl d h

theorem OMA.solution : OMA.R_Erdos125_erdos_125_variants_zero_lower_positive_upper_density_R1_H2_R1.H1 := by
  intro s t
  refine Set.add_mem_add ?_ ?_
  · intro d hd
    rw [List.mem_toFinset] at hd
    rcases dig 3 (by norm_num) _ s rfl d hd with h | h <;> simp [h]
  · intro d hd
    rw [List.mem_toFinset] at hd
    rcases dig 4 (by norm_num) _ t rfl d hd with h | h <;> simp [h]
