import OMAStatements.S_mo_468368
import Mathlib

open Filter Topology

namespace OMA_mo_468368_proof

private lemma spectralRadius_le_ofReal_norm_pow_rpow
    (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (A : H →L[ℂ] H) (n : ℕ) (hn : 0 < n) :
    spectralRadius ℂ A ≤ ENNReal.ofReal (‖A ^ n‖ ^ (1 / (n : ℝ))) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  have hle := spectrum.spectralRadius_le_pow_nnnorm_pow_one_div ℂ A m
  have hone_le : (‖(1 : H →L[ℂ] H)‖₊ : ENNReal) ≤ 1 := by
    have h1 : ‖(1 : H →L[ℂ] H)‖ ≤ 1 := ContinuousLinearMap.norm_id_le
    exact_mod_cast (show ‖(1 : H →L[ℂ] H)‖₊ ≤ 1 from h1)
  have hrpow_pos : (0 : ℝ) ≤ 1 / ((m : ℝ) + 1) := by positivity
  have hone_rpow : (‖(1 : H →L[ℂ] H)‖₊ : ENNReal) ^ (1 / ((m : ℝ) + 1)) ≤ 1 := by
    calc (‖(1 : H →L[ℂ] H)‖₊ : ENNReal) ^ (1 / ((m : ℝ) + 1))
        ≤ (1 : ENNReal) ^ (1 / ((m : ℝ) + 1)) := ENNReal.rpow_le_rpow hone_le hrpow_pos
      _ = 1 := ENNReal.one_rpow _
  have h1 : spectralRadius ℂ A ≤ (‖A ^ (m + 1)‖₊ : ENNReal) ^ (1 / ((m : ℝ) + 1)) := by
    calc spectralRadius ℂ A
        ≤ (‖A ^ (m + 1)‖₊ : ENNReal) ^ (1 / ((m : ℝ) + 1)) *
            (‖(1 : H →L[ℂ] H)‖₊ : ENNReal) ^ (1 / ((m : ℝ) + 1)) := hle
      _ ≤ (‖A ^ (m + 1)‖₊ : ENNReal) ^ (1 / ((m : ℝ) + 1)) * 1 :=
            mul_le_mul' le_rfl hone_rpow
      _ = (‖A ^ (m + 1)‖₊ : ENNReal) ^ (1 / ((m : ℝ) + 1)) := mul_one _
  have heq : (‖A ^ (m + 1)‖₊ : ENNReal) ^ (1 / ((m : ℝ) + 1)) =
      ENNReal.ofReal (‖A ^ (m + 1)‖ ^ (1 / ((m + 1 : ℕ) : ℝ))) := by
    rw [Nat.cast_succ, ← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hrpow_pos,
      ← coe_nnnorm, ENNReal.ofReal_coe_nnreal]
  exact h1.trans_eq heq

end OMA_mo_468368_proof

theorem OMA.solution : type_of% @OMA.S_mo_468368.main := by
  intro H _ _ _ A
  have hr_le_norm : spectralRadius ℂ A ≤ ENNReal.ofReal ‖A‖ := by
    have h1 := OMA_mo_468368_proof.spectralRadius_le_ofReal_norm_pow_rpow H A 1 Nat.one_pos
    simpa using h1
  have hr_ne_top : spectralRadius ℂ A ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top hr_le_norm
  constructor
  · intro hgap
    have hlt_real : (spectralRadius ℂ A).toReal < ‖A‖ := by linarith
    have hlt_enn : spectralRadius ℂ A < ENNReal.ofReal ‖A‖ := by
      rw [← ENNReal.ofReal_toReal hr_ne_top]
      exact ENNReal.ofReal_lt_ofReal_iff (lt_of_le_of_lt ENNReal.toReal_nonneg hlt_real) |>.mpr hlt_real
    have htend := spectrum.pow_norm_pow_one_div_tendsto_nhds_spectralRadius A
    have hev_lt : ∀ᶠ n : ℕ in atTop,
        ENNReal.ofReal (‖A ^ n‖ ^ (1 / (n : ℝ))) < ENNReal.ofReal ‖A‖ :=
      htend.eventually (Iio_mem_nhds hlt_enn)
    have hev : ∀ᶠ n : ℕ in atTop,
        0 < n ∧ ENNReal.ofReal (‖A ^ n‖ ^ (1 / (n : ℝ))) < ENNReal.ofReal ‖A‖ :=
      (eventually_gt_atTop 0).and hev_lt
    obtain ⟨n, hn, hlt_n⟩ := hev.exists
    have hlt_rpow : ‖A ^ n‖ ^ (1 / (n : ℝ)) < ‖A‖ :=
      (ENNReal.ofReal_lt_ofReal_iff (lt_of_le_of_lt ENNReal.toReal_nonneg hlt_real)).mp hlt_n
    have hpow : (‖A ^ n‖ ^ (1 / (n : ℝ))) ^ n < ‖A‖ ^ n :=
      pow_lt_pow_left₀ hlt_rpow (Real.rpow_nonneg (norm_nonneg _) _) hn.ne'
    have hsimp : (‖A ^ n‖ ^ (1 / (n : ℝ))) ^ n = ‖A ^ n‖ := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _),
        one_div_mul_cancel (Nat.cast_ne_zero.mpr hn.ne'), Real.rpow_one]
    exact ⟨n, hn, hsimp ▸ hpow⟩
  · rintro ⟨n, hn, hlt⟩
    have hle_enn := OMA_mo_468368_proof.spectralRadius_le_ofReal_norm_pow_rpow H A n hn
    have hle_real : (spectralRadius ℂ A).toReal ≤ ‖A ^ n‖ ^ (1 / (n : ℝ)) := by
      have h1 := ENNReal.toReal_mono ENNReal.ofReal_ne_top hle_enn
      rwa [ENNReal.toReal_ofReal (Real.rpow_nonneg (norm_nonneg _) _)] at h1
    have hlt_rpow : ‖A ^ n‖ ^ (1 / (n : ℝ)) < (‖A‖ ^ n) ^ (1 / (n : ℝ)) :=
      Real.rpow_lt_rpow (norm_nonneg _) hlt (by positivity)
    have hsimp : (‖A‖ ^ n) ^ (1 / (n : ℝ)) = ‖A‖ := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _),
        mul_one_div_cancel (Nat.cast_ne_zero.mpr hn.ne'), Real.rpow_one]
    have hlt_final : (spectralRadius ℂ A).toReal < ‖A‖ :=
      lt_of_le_of_lt hle_real (hsimp ▸ hlt_rpow)
    linarith
