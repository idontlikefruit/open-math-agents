import OMAStatements.S_mo_350269
import Mathlib

namespace OMA.P350269
open OMA.S_mo_350269 MeasureTheory Set

theorem zero_regular {n : ℕ} : Regular (n := n) (fun _ _ => (0 : ℝ)) :=
  ⟨continuous_const, fun _ _ => ⟨0, fun _ _ _ => by simp⟩⟩

theorem zero_heat {n : ℕ} (s c : ℝ) (D : Set (E n)) : Heat s c D (fun _ _ => (0 : ℝ)) := by
  intro x _ t _
  refine ⟨?_, ?_⟩
  · show Integrable (integrand s (fun _ => (0 : ℝ)) x)
    have e : integrand s (fun _ : E n => (0 : ℝ)) x = fun _ => 0 := by
      funext z; simp [integrand]
    rw [e]; exact integrable_zero _ _ _
  · simpa [integrand] using (hasDerivAt_const t (0 : ℝ))

theorem nonneg_of_tests {n : ℕ} {D : Set (E n)} (hD : IsOpen D) (h : E n → ℝ)
    (hc : ContinuousOn h D)
    (hI : ∀ f, Test D f → IntegrableOn (fun z => h z * f z) D ∧ 0 ≤ ∫ z in D, h z * f z)
    (y : E n) (hy : y ∈ D) : 0 ≤ h y := by
  by_contra hneg
  push Not at hneg
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hD y hy
  have hca : ContinuousAt h y := hc.continuousAt (hD.mem_nhds hy)
  obtain ⟨δ, hδ, hδh⟩ := Metric.continuousAt_iff.1 hca (-h y / 2) (by linarith)
  obtain ⟨r, hr⟩ : ∃ r, r = min ε δ / 2 := ⟨_, rfl⟩
  have hm1 := min_le_left ε δ
  have hm2 := min_le_right ε δ
  have hm0 : 0 < min ε δ := lt_min hε hδ
  have hr0 : 0 < r := by rw [hr]; linarith
  have hrε : r < ε := by rw [hr]; linarith
  have hrδ : r < δ := by rw [hr]; linarith
  let f : E n → ℝ := fun z => max 0 (r - ‖z - y‖)
  have hfc : Continuous f := by
    exact continuous_const.max (continuous_const.sub (continuous_norm.comp
      (continuous_id.sub continuous_const)))
  have hf0 : ∀ z, 0 ≤ f z := fun z => le_max_left _ _
  have hfK : ∀ z, z ∉ Metric.closedBall y r → f z = 0 := by
    intro z hz
    rw [Metric.mem_closedBall, dist_eq_norm, not_le] at hz
    exact max_eq_left (by linarith)
  have hKD : Metric.closedBall y r ⊆ D := fun z hz =>
    hball (by rw [Metric.mem_ball]; exact lt_of_le_of_lt (Metric.mem_closedBall.1 hz) hrε)
  have htest : Test D f := ⟨hfc, hf0, Metric.closedBall y r, isCompact_closedBall y r, hKD, hfK⟩
  obtain ⟨hint, hge⟩ := hI f htest
  have hle : ∀ z ∈ D, h z * f z ≤ (h y / 2) * f z := by
    intro z _
    by_cases hzK : z ∈ Metric.closedBall y r
    · have hd : dist z y < δ := lt_of_le_of_lt (Metric.mem_closedBall.1 hzK) hrδ
      have h1 := hδh hd
      rw [Real.dist_eq] at h1
      have h2 : h z ≤ h y / 2 := by linarith [le_abs_self (h z - h y)]
      exact mul_le_mul_of_nonneg_right h2 (hf0 z)
    · rw [hfK z hzK]; simp
  have hsupp : HasCompactSupport f :=
    HasCompactSupport.intro (isCompact_closedBall y r) hfK
  have hfint : Integrable f := hfc.integrable_of_hasCompactSupport hsupp
  have h2 : (∫ z in D, h z * f z) ≤ ∫ z in D, (h y / 2) * f z :=
    setIntegral_mono_on hint (hfint.integrableOn.const_mul _) hD.measurableSet hle
  have h3 : (∫ z in D, (h y / 2) * f z) = (h y / 2) * ∫ z, f z := by
    rw [integral_const_mul, setIntegral_eq_integral_of_forall_compl_eq_zero]
    intro z hz
    exact hfK z (fun h' => hz (hKD h'))
  have hfy : f y ≠ 0 := by
    have : f y = r := by simp [f, hr0.le]
    rw [this]; exact hr0.ne'
  have h4 : 0 < ∫ z, f z :=
    hfc.integral_pos_of_hasCompactSupport_nonneg_nonzero hsupp (fun z => hf0 z) hfy
  have h5 : (h y / 2) * ∫ z, f z < 0 := mul_neg_of_neg_of_pos (by linarith) h4
  linarith

end OMA.P350269

open OMA.P350269 OMA.S_mo_350269 MeasureTheory Set in
theorem OMA.solution : type_of% @OMA.S_mo_350269.main := by
  intro n _ D hDo _ s c _ _ _ hD hU k hk hsol x hx y hy t ht
  have key : ∀ f, Test D f →
      (IntegrableOn (fun y => k x y t * f y) D ∧ 0 ≤ ∫ y in D, k x y t * f y) ∧
      (IntegrableOn (fun y => (free s x y t - k x y t) * f y) D ∧
        0 ≤ ∫ y in D, (free s x y t - k x y t) * f y) := by
    intro f hf
    obtain ⟨u, v, hur, hvr, huh, hvh, h0, hout, hin, hvint⟩ := hsol f hf
    have hu0 : 0 ≤ u x t := hD _ u zero_regular hur (zero_heat s c D) huh
      (fun z => by simp only [(h0 z).1]; exact hf.2.1 z)
      (fun z hz t' ht' => by simp only [hout z hz t' ht', le_refl]) x hx t ht
    have hv0 : ∀ z, ∀ t' > 0, 0 ≤ v z t' := fun z t' ht' =>
      hU _ v zero_regular hvr (zero_heat s c univ) hvh
        (fun z => by simp only [(h0 z).2]; exact hf.2.1 z)
        (fun z hz => absurd (mem_univ z) hz) z (mem_univ z) t' ht'
    have huv : u x t ≤ v x t := hD u v hur hvr huh (fun z _ t' ht' => hvh z (mem_univ z) t' ht')
      (fun z => by rw [(h0 z).1, (h0 z).2])
      (fun z hz t' ht' => by rw [hout z hz t' ht']; exact hv0 z t' ht') x hx t ht
    obtain ⟨hki, hfi, hueq⟩ := hin x hx t ht
    have hveq := hvint x hx t ht
    refine ⟨⟨hki, hueq ▸ hu0⟩, ?_, ?_⟩
    · exact (hfi.sub hki).congr_fun (fun z _ => by simp only [Pi.sub_apply]; ring)
        hDo.measurableSet
    · have e : (∫ y in D, (free s x y t - k x y t) * f y) =
          (∫ y in D, free s x y t * f y) - ∫ y in D, k x y t * f y := by
        rw [← integral_sub hfi hki]
        congr 1
        funext z
        ring
      rw [e, ← hveq, ← hueq]
      linarith
  have hk0 := nonneg_of_tests hDo (fun y => k x y t) (hk x hx t ht).1
    (fun f hf => (key f hf).1) y hy
  have hk1 := nonneg_of_tests hDo (fun y => free s x y t - k x y t)
    ((hk x hx t ht).2.sub (hk x hx t ht).1) (fun f hf => (key f hf).2) y hy
  have hk1' : 0 ≤ free s x y t - k x y t := hk1
  exact ⟨hk0, by linarith⟩
