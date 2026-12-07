import OMAStatements.S_mo_487403

/-!
# Proof of MathOverflow 487403 (vanishing combination of squared arctangents)

We prove `OMA.S_mo_487403.main`:
`15 * arctan 1 ^ 2 - 10 * arctan 2 ^ 2 - 2 * arctan 3 ^ 2 + 3 * arctan 7 ^ 2 = 0`.
Setting `u = arctan 2`, `v = arctan 3`, `w = arctan 7`, we show using `sin` / `cos`
addition and subtraction formulas plus strict monotonicity of `Real.sin` on `[-π/2, π/2]`
that `u + v = 3 * π / 4` and `v - u + w = π / 2`. Since `arctan 1 = π / 4`, the quadratic
combination vanishes identically.
-/

namespace OMA.P_mo_487403

private lemma arctan_gt_pi_div_four {x : ℝ} (hx : 1 < x) : Real.pi / 4 < Real.arctan x := by
  set u := Real.arctan x
  have hu1 : -(Real.pi / 2) < u := Real.neg_pi_div_two_lt_arctan x
  have hu2 : u < Real.pi / 2 := Real.arctan_lt_pi_div_two x
  have hcu : 0 < Real.cos u := Real.cos_pos_of_mem_Ioo ⟨hu1, hu2⟩
  have hsu : Real.sin u = x * Real.cos u := by
    have htan : Real.tan u = x := Real.tan_arctan x
    rw [Real.tan_eq_sin_div_cos] at htan
    exact (div_eq_iff hcu.ne').mp htan
  by_contra hle
  have hu_le : u ≤ Real.pi / 4 := not_lt.mp hle
  have hsin_le : Real.sin u ≤ Real.sin (Real.pi / 4) :=
    Real.strictMonoOn_sin.monotoneOn ⟨hu1.le, hu2.le⟩
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ hu_le
  have hu0 : 0 ≤ u := by
    by_contra hneg
    have hsin_lt : Real.sin u < 0 := by
      have := Real.strictMonoOn_sin ⟨hu1.le, hu2.le⟩ ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ (not_le.mp hneg)
      simpa using this
    have hpos : 0 < x * Real.cos u := mul_pos (by linarith) hcu
    linarith
  have hcos_le : Real.cos (Real.pi / 4) ≤ Real.cos u :=
    Real.strictAntiOn_cos.antitoneOn ⟨hu0, by linarith [Real.pi_pos]⟩
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ hu_le
  have hsin_pi4 : Real.sin (Real.pi / 4) = Real.cos (Real.pi / 4) := by
    rw [Real.sin_pi_div_four, Real.cos_pi_div_four]
  have hxcos : Real.cos u < x * Real.cos u := lt_mul_of_one_lt_left hcu hx
  linarith

private lemma arctan_two_lt_three : Real.arctan 2 < Real.arctan 3 := by
  set u := Real.arctan 2
  set v := Real.arctan 3
  have h1u : Real.pi / 4 < u := arctan_gt_pi_div_four (by norm_num)
  have hu2 : u < Real.pi / 2 := Real.arctan_lt_pi_div_two 2
  have h1v : Real.pi / 4 < v := arctan_gt_pi_div_four (by norm_num)
  have hv2 : v < Real.pi / 2 := Real.arctan_lt_pi_div_two 3
  have hcu : 0 < Real.cos u := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hu2⟩
  have hcv : 0 < Real.cos v := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hv2⟩
  have hsu : Real.sin u = 2 * Real.cos u := by
    have htan : Real.tan u = 2 := Real.tan_arctan 2
    rw [Real.tan_eq_sin_div_cos] at htan
    exact (div_eq_iff hcu.ne').mp htan
  have hsv : Real.sin v = 3 * Real.cos v := by
    have htan : Real.tan v = 3 := Real.tan_arctan 3
    rw [Real.tan_eq_sin_div_cos] at htan
    exact (div_eq_iff hcv.ne').mp htan
  by_contra hle
  have hvu : v ≤ u := not_lt.mp hle
  have hsin_le : Real.sin v ≤ Real.sin u :=
    Real.strictMonoOn_sin.monotoneOn ⟨by linarith [Real.pi_pos], hv2.le⟩
      ⟨by linarith [Real.pi_pos], hu2.le⟩ hvu
  have hcos_le : Real.cos u ≤ Real.cos v :=
    Real.strictAntiOn_cos.antitoneOn ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ hvu
  linarith

private lemma arctan_two_add_three :
    Real.arctan 2 + Real.arctan 3 = 3 * Real.pi / 4 := by
  set u := Real.arctan 2
  set v := Real.arctan 3
  have h1u : Real.pi / 4 < u := arctan_gt_pi_div_four (by norm_num)
  have hu2 : u < Real.pi / 2 := Real.arctan_lt_pi_div_two 2
  have h1v : Real.pi / 4 < v := arctan_gt_pi_div_four (by norm_num)
  have hv2 : v < Real.pi / 2 := Real.arctan_lt_pi_div_two 3
  have hcu : 0 < Real.cos u := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hu2⟩
  have hcv : 0 < Real.cos v := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hv2⟩
  have hsu : Real.sin u = 2 * Real.cos u := by
    have htan : Real.tan u = 2 := Real.tan_arctan 2
    rw [Real.tan_eq_sin_div_cos] at htan
    exact (div_eq_iff hcu.ne').mp htan
  have hsv : Real.sin v = 3 * Real.cos v := by
    have htan : Real.tan v = 3 := Real.tan_arctan 3
    rw [Real.tan_eq_sin_div_cos] at htan
    exact (div_eq_iff hcv.ne').mp htan
  have hsin : Real.sin (u + v) = -Real.cos (u + v) := by
    rw [Real.sin_add, Real.cos_add, hsu, hsv]
    ring
  have hsin_diff : Real.sin (u + v - 3 * Real.pi / 4) = 0 := by
    rw [Real.sin_sub, hsin]
    have hpi3 : 3 * Real.pi / 4 = Real.pi / 4 + Real.pi / 2 := by ring
    rw [hpi3, Real.sin_add_pi_div_two, Real.cos_add_pi_div_two, Real.sin_pi_div_four,
      Real.cos_pi_div_four]
    ring
  have hmem : u + v - 3 * Real.pi / 4 ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) := by
    constructor <;> linarith
  have h0mem : (0 : ℝ) ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) := by
    constructor <;> linarith [Real.pi_pos]
  have heq : u + v - 3 * Real.pi / 4 = 0 :=
    Real.strictMonoOn_sin.injOn hmem h0mem (by rw [hsin_diff, Real.sin_zero])
  linarith

private lemma arctan_seven_eq :
    Real.arctan 7 = Real.pi / 2 + Real.arctan 2 - Real.arctan 3 := by
  set u := Real.arctan 2
  set v := Real.arctan 3
  set w := Real.arctan 7
  have h1u : Real.pi / 4 < u := arctan_gt_pi_div_four (by norm_num)
  have huv : u < v := arctan_two_lt_three
  have hv2 : v < Real.pi / 2 := Real.arctan_lt_pi_div_two 3
  have h1w : Real.pi / 4 < w := arctan_gt_pi_div_four (by norm_num)
  have hw2 : w < Real.pi / 2 := Real.arctan_lt_pi_div_two 7
  have hcu : 0 < Real.cos u :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], lt_trans huv hv2⟩
  have hcv : 0 < Real.cos v := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hv2⟩
  have hcw : 0 < Real.cos w := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hw2⟩
  have hsu : Real.sin u = 2 * Real.cos u := by
    have htan : Real.tan u = 2 := Real.tan_arctan 2
    rw [Real.tan_eq_sin_div_cos] at htan
    exact (div_eq_iff hcu.ne').mp htan
  have hsv : Real.sin v = 3 * Real.cos v := by
    have htan : Real.tan v = 3 := Real.tan_arctan 3
    rw [Real.tan_eq_sin_div_cos] at htan
    exact (div_eq_iff hcv.ne').mp htan
  have hsw : Real.sin w = 7 * Real.cos w := by
    have htan : Real.tan w = 7 := Real.tan_arctan 7
    rw [Real.tan_eq_sin_div_cos] at htan
    exact (div_eq_iff hcw.ne').mp htan
  have hcos : Real.cos (v - u + w) = 0 := by
    rw [Real.cos_add, Real.sin_sub, Real.cos_sub, hsu, hsv, hsw]
    ring
  have hsin_diff : Real.sin (v - u + w - Real.pi / 2) = 0 := by
    rw [Real.sin_sub_pi_div_two, hcos, neg_zero]
  have hmem : v - u + w - Real.pi / 2 ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) := by
    constructor <;> linarith
  have h0mem : (0 : ℝ) ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) := by
    constructor <;> linarith [Real.pi_pos]
  have heq : v - u + w - Real.pi / 2 = 0 :=
    Real.strictMonoOn_sin.injOn hmem h0mem (by rw [hsin_diff, Real.sin_zero])
  linarith

end OMA.P_mo_487403

theorem OMA.solution : type_of% @OMA.S_mo_487403.main := by
  have h1 : Real.arctan 1 = Real.pi / 4 := Real.arctan_one
  have h23 : Real.arctan 2 + Real.arctan 3 = 3 * Real.pi / 4 :=
    OMA.P_mo_487403.arctan_two_add_three
  have h7 : Real.arctan 7 = Real.pi / 2 + Real.arctan 2 - Real.arctan 3 :=
    OMA.P_mo_487403.arctan_seven_eq
  have hv : Real.arctan 3 = 3 * Real.pi / 4 - Real.arctan 2 := by linarith
  rw [h1, h7, hv]
  ring
