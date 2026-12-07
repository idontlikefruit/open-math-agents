import OMAStatements.S_mo_157133
import Mathlib

namespace OMA.S_mo_157133_pf

open MeasureTheory Filter Topology NNReal

abbrev Ω := Fin 1 → ℝ≥0

def a0 : Ω := fun _ => 0

def an (n : ℕ) : Ω := fun _ => (n : ℝ≥0)

noncomputable def w (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1) ^ 3

theorem w_nonneg (n : ℕ) : 0 ≤ w n := by unfold w; positivity

theorem w_le_one (n : ℕ) : w n ≤ 1 := by
  unfold w
  rw [div_le_one (by positivity)]
  have : (1:ℝ) ≤ (n:ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
  nlinarith [pow_le_pow_left₀ zero_le_one this 3]

noncomputable def mu (n : ℕ) : Measure Ω :=
  ENNReal.ofReal (1 - w n) • Measure.dirac a0 + ENNReal.ofReal (w n) • Measure.dirac (an n)

theorem mu_prob (n : ℕ) : IsProbabilityMeasure (mu n) := by
  constructor
  simp only [mu, Measure.add_apply, Measure.smul_apply, measure_univ, smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_add (by linarith [w_le_one n]) (w_nonneg n)]
  simp

theorem integral_mu (n : ℕ) (f : Ω → ℝ) :
    ∫ ω, f ω ∂(mu n) = (1 - w n) * f a0 + w n * f (an n) := by
  have h1 : Integrable f (Measure.dirac a0) := integrable_dirac (by simp)
  have h2 : Integrable f (Measure.dirac (an n)) := integrable_dirac (by simp)
  unfold mu
  rw [integral_add_measure (h1.smul_measure ENNReal.ofReal_ne_top)
    (h2.smul_measure ENNReal.ofReal_ne_top), integral_smul_measure, integral_smul_measure,
    integral_dirac, integral_dirac, ENNReal.toReal_ofReal (by linarith [w_le_one n]),
    ENNReal.toReal_ofReal (w_nonneg n)]
  simp [smul_eq_mul]

theorem tendsto_w : Tendsto w atTop (𝓝 0) := by
  have h : Tendsto (fun n : ℕ => ((n : ℝ) + 1) ^ 3) atTop atTop :=
    (tendsto_pow_atTop (by norm_num)).comp
      (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
  exact tendsto_const_nhds.div_atTop h

theorem w_cube (n : ℕ) : w n * (n : ℝ) ^ 3 = ((n : ℝ) / ((n : ℝ) + 1)) ^ 3 := by
  unfold w; rw [div_pow]; field_simp

theorem tendsto_w_cube : Tendsto (fun n : ℕ => w n * (n : ℝ) ^ 3) atTop (𝓝 1) := by
  simp_rw [w_cube]
  have h : Tendsto (fun n : ℕ => (n : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 1) :=
    tendsto_natCast_div_add_atTop (1 : ℝ)
  simpa using h.pow 3

end OMA.S_mo_157133_pf

open MeasureTheory Filter Topology NNReal OMA.S_mo_157133_pf in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_157133.main) := by
  intro h
  let Q : ℕ → ProbabilityMeasure Ω := fun n => ⟨mu n, mu_prob n⟩
  let Qt : ProbabilityMeasure Ω := ⟨Measure.dirac a0, inferInstance⟩
  have hQ : ∀ n, (Q n : Measure Ω) = mu n := fun n => rfl
  have hQt : (Qt : Measure Ω) = Measure.dirac a0 := rfl
  have key := h 1 le_rfl 3 (by norm_num) Q Qt
    (fun n hn => by
      refine ⟨?_, ?_⟩
      · rw [hQ]
        unfold mu
        rw [ae_add_measure_iff]
        constructor
        · refine (Measure.ae_smul_measure ?_ _)
          rw [ae_dirac_eq, Filter.eventually_pure]
          intro i; exact ⟨0, by simp [a0]⟩
        · refine (Measure.ae_smul_measure ?_ _)
          rw [ae_dirac_eq, Filter.eventually_pure]
          · intro i
            refine ⟨n * n, ?_⟩
            have hn' : (n : ℝ≥0) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
            simp only [an]
            push_cast
            field_simp
      · rw [hQ]
        unfold mu
        refine Integrable.add_measure ?_ ?_
        · exact (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
        · exact (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top)
    (by
      rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]
      intro f
      simp only [hQ, hQt, integral_mu, integral_dirac]
      have h1 : Tendsto (fun n => (1 - w n) * f a0) atTop (𝓝 ((1 - 0) * f a0)) :=
        ((tendsto_const_nhds.sub tendsto_w).mul tendsto_const_nhds)
      have h2 : Tendsto (fun n => w n * f (an n)) atTop (𝓝 0) := by
        apply squeeze_zero_norm (a := fun n => w n * ‖f‖)
        · intro n
          rw [norm_mul, Real.norm_of_nonneg (w_nonneg n)]
          exact mul_le_mul_of_nonneg_left (f.norm_coe_le_norm _) (w_nonneg n)
        · simpa using tendsto_w.mul_const ‖f‖
      simpa using h1.add h2)
    (fun k hk => by omega)
    ⟨1, fun n hn => by
      rw [hQ, integral_mu]
      simp only [a0, an, NNReal.coe_zero, NNReal.coe_natCast]
      rw [Real.zero_rpow (by norm_num), mul_zero, zero_add,
        show ((3:ℝ)) = ((3:ℕ):ℝ) by norm_num, Real.rpow_natCast, w_cube]
      apply pow_le_one₀ (by positivity)
      rw [div_le_one (by positivity)]; linarith⟩
    (fun x => ((x : ℝ≥0) : ℝ) ^ (3:ℝ))
    (NNReal.continuous_coe.rpow_const (fun _ => Or.inr (by norm_num)))
    ⟨1, fun x => by
      rw [abs_of_nonneg (by positivity), one_mul]
      linarith⟩
  simp only [hQ, hQt, integral_mu, integral_dirac, a0, an, NNReal.coe_zero, NNReal.coe_natCast] at key
  rw [Real.zero_rpow (by norm_num)] at key
  simp only [mul_zero, zero_add] at key
  have key2 : Tendsto (fun n : ℕ => w n * (n : ℝ) ^ (3:ℕ)) atTop (𝓝 0) := by
    refine key.congr fun n => ?_
    rw [show ((3:ℝ)) = ((3:ℕ):ℝ) by norm_num, Real.rpow_natCast]
  have := tendsto_nhds_unique key2 tendsto_w_cube
  norm_num at this
