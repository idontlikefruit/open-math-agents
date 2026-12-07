import OMAStatements.S_arxiv_1911_03687
import Mathlib

/-!
# Disproof for arXiv:1911.03687 (Stability-to-Asymptotic-Stability PDE Conjecture)

Refutes `OMA.S_arxiv_1911_03687.main` using the standard conservative Lotka–Volterra
mass-action chemical reaction network (`n = 2` species, `r = 3` reactions):
- `X → 2X` (rate `1`)
- `X + Y → 2Y` (rate `1`)
- `Y → ∅` (rate `1`)

Its vector field `field(x, y) = (x(1 - y), y(x - 1))` has the positive equilibrium
`a = (1, 1)` and preserves the strictly convex Hamiltonian
`H(x, y) = (x - 1 - log x) + (y - 1 - log y)` along every positive solution, making
`a` Lyapunov stable (`IsStable`) while preventing any nontrivial positive solution
(`x ≠ a`) from converging to `a` (`¬ IsLocallyAttracting`).
-/

namespace OMA.P_arxiv_1911_03687

open Filter Topology OMA.S_arxiv_1911_03687

/-- Lotka–Volterra mass-action network (`X → 2X`, `X + Y → 2Y`, `Y → ∅`, all rates `1`). -/
def lvNet : Network 2 3 where
  input := ![ ![1, 0], ![1, 1], ![0, 1] ]
  output := ![ ![2, 0], ![0, 2], ![0, 0] ]
  rate := fun _ => 1
  rate_pos := fun _ => one_pos
  changes := by
    intro i
    fin_cases i <;> decide

/-- Positive equilibrium `a = (1, 1)`. -/
def eqPt : State 2 := fun _ => 1

lemma eqPt_pos : eqPt ∈ positive 2 := by
  intro j
  exact one_pos

lemma lvNet_field_0 (x : State 2) :
    field lvNet x 0 = x 0 * (1 - x 1) := by
  simp [field, flux, change, lvNet, Fin.sum_univ_three, Fin.prod_univ_two]
  ring

lemma lvNet_field_1 (x : State 2) :
    field lvNet x 1 = x 1 * (x 0 - 1) := by
  simp [field, flux, change, lvNet, Fin.sum_univ_three, Fin.prod_univ_two]
  ring

lemma eqPt_field : field lvNet eqPt = 0 := by
  ext j
  fin_cases j
  · simp [lvNet_field_0, eqPt]
  · simp [lvNet_field_1, eqPt]

noncomputable def h (s : ℝ) : ℝ := s - 1 - Real.log s

noncomputable def H (x : State 2) : ℝ := h (x 0) + h (x 1)

lemma h_nonneg {s : ℝ} (hs : 0 < s) : 0 ≤ h s := by
  unfold h
  linarith [Real.log_le_sub_one_of_pos hs]

lemma h_pos {s : ℝ} (hs : 0 < s) (hne : s ≠ 1) : 0 < h s := by
  unfold h
  linarith [Real.log_lt_sub_one_of_pos hs hne]

lemma h_lower_left {r s : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (hs0 : 0 < s) (hs : s ≤ 1 - r) :
    h (1 - r) ≤ h s := by
  have h1r : 0 < 1 - r := sub_pos.mpr hr1
  have ht0 : 0 < s / (1 - r) := div_pos hs0 h1r
  have ht1 : s / (1 - r) ≤ 1 := (div_le_one h1r).mpr hs
  have hs_eq : s = (1 - r) * (s / (1 - r)) := (mul_div_cancel₀ s h1r.ne').symm
  have hlog : Real.log s = Real.log (1 - r) + Real.log (s / (1 - r)) := by
    conv_lhs => rw [hs_eq]
    exact Real.log_mul h1r.ne' ht0.ne'
  have hlog_bd : Real.log (s / (1 - r)) ≤ s / (1 - r) - 1 :=
    Real.log_le_sub_one_of_pos ht0
  have hdiff : h s - h (1 - r) =
      (1 - r) * (s / (1 - r) - 1) - Real.log (s / (1 - r)) := by
    unfold h
    rw [hlog]
    nlinarith [mul_div_cancel₀ s h1r.ne']
  nlinarith

lemma h_lower_right {r s : ℝ} (hr0 : 0 < r) (hs : 1 + r ≤ s) :
    h (1 + r) ≤ h s := by
  have h1r : 0 < 1 + r := by linarith
  have ht0 : 0 < s / (1 + r) := div_pos (by linarith) h1r
  have ht1 : 1 ≤ s / (1 + r) := (one_le_div h1r).mpr hs
  have hs_eq : s = (1 + r) * (s / (1 + r)) := (mul_div_cancel₀ s h1r.ne').symm
  have hlog : Real.log s = Real.log (1 + r) + Real.log (s / (1 + r)) := by
    conv_lhs => rw [hs_eq]
    exact Real.log_mul h1r.ne' ht0.ne'
  have hlog_bd : Real.log (s / (1 + r)) ≤ s / (1 + r) - 1 :=
    Real.log_le_sub_one_of_pos ht0
  have hdiff : h s - h (1 + r) =
      (1 + r) * (s / (1 + r) - 1) - Real.log (s / (1 + r)) := by
    unfold h
    rw [hlog]
    nlinarith [mul_div_cancel₀ s h1r.ne']
  nlinarith

lemma H_hasDerivWithinAt_zero {S : Set ℝ} {t₀ : ℝ} {u : ℝ → State 2}
    (hpos : u t₀ ∈ positive 2)
    (hder : HasDerivWithinAt u (field lvNet (u t₀)) S t₀) :
    HasDerivWithinAt (fun t => H (u t)) 0 S t₀ := by
  have hpi := hasDerivWithinAt_pi.mp hder
  have h0_pos : 0 < u t₀ 0 := hpos 0
  have h1_pos : 0 < u t₀ 1 := hpos 1
  have hd_h0 : HasDerivAt h (1 - (u t₀ 0)⁻¹) (u t₀ 0) :=
    ((hasDerivAt_id (u t₀ 0)).sub_const 1).sub (Real.hasDerivAt_log h0_pos.ne')
  have hd_h1 : HasDerivAt h (1 - (u t₀ 1)⁻¹) (u t₀ 1) :=
    ((hasDerivAt_id (u t₀ 1)).sub_const 1).sub (Real.hasDerivAt_log h1_pos.ne')
  have hc0 := hd_h0.comp_hasDerivWithinAt t₀ (hpi 0)
  have hc1 := hd_h1.comp_hasDerivWithinAt t₀ (hpi 1)
  have hval : (1 - (u t₀ 0)⁻¹) * field lvNet (u t₀) 0 +
      (1 - (u t₀ 1)⁻¹) * field lvNet (u t₀) 1 = 0 := by
    rw [lvNet_field_0, lvNet_field_1]
    field_simp [h0_pos.ne', h1_pos.ne']
    ring
  have hsum : HasDerivWithinAt (fun t => H (u t))
      ((1 - (u t₀ 0)⁻¹) * field lvNet (u t₀) 0 +
        (1 - (u t₀ 1)⁻¹) * field lvNet (u t₀) 1) S t₀ := hc0.add hc1
  rwa [hval] at hsum

lemma const_on_Icc {T : ℝ} {f : ℝ → ℝ}
    (hf : ∀ t ∈ Set.Icc (0 : ℝ) T, HasDerivWithinAt f 0 (Set.Icc (0 : ℝ) T) t) :
    ∀ t ∈ Set.Icc (0 : ℝ) T, f t = f 0 := by
  intro t ht
  rcases eq_or_lt_of_le ht.1 with rfl | ht0
  · rfl
  · have hcont : ContinuousOn f (Set.Icc (0 : ℝ) t) := by
      intro c hc
      exact (hf c ⟨hc.1, hc.2.trans ht.2⟩).continuousWithinAt.mono
        (Set.Icc_subset_Icc_right ht.2)
    have hdiff : ∀ c ∈ Set.Ioo (0 : ℝ) t, HasDerivAt f 0 c := by
      intro c hc
      have hcT : c ∈ Set.Icc (0 : ℝ) T := ⟨hc.1.le, hc.2.le.trans ht.2⟩
      exact (hf c hcT).hasDerivAt (Icc_mem_nhds hc.1 (lt_of_lt_of_le hc.2 ht.2))
    obtain ⟨c, _, hc_slope⟩ := exists_hasDerivAt_eq_slope f (fun _ => 0) ht0 hcont hdiff
    rcases div_eq_zero_iff.mp hc_slope.symm with h | h <;> linarith

lemma const_on_Ici {f : ℝ → ℝ}
    (hf : ∀ t ∈ Set.Ici (0 : ℝ), HasDerivWithinAt f 0 (Set.Ici (0 : ℝ)) t) :
    ∀ t ∈ Set.Ici (0 : ℝ), f t = f 0 := by
  intro t ht
  rcases eq_or_lt_of_le (Set.mem_Ici.mp ht) with rfl | ht0
  · rfl
  · have hcont : ContinuousOn f (Set.Icc (0 : ℝ) t) := by
      intro c hc
      exact (hf c hc.1).continuousWithinAt.mono Set.Icc_subset_Ici_self
    have hdiff : ∀ c ∈ Set.Ioo (0 : ℝ) t, HasDerivAt f 0 c := by
      intro c hc
      exact (hf c hc.1.le).hasDerivAt (Ici_mem_nhds hc.1)
    obtain ⟨c, _, hc_slope⟩ := exists_hasDerivAt_eq_slope f (fun _ => 0) ht0 hcont hdiff
    rcases div_eq_zero_iff.mp hc_slope.symm with h | h <;> linarith

lemma H_continuousAt_eqPt : ContinuousAt H eqPt := by
  have hc0 : ContinuousAt (fun x : State 2 => h (x 0)) eqPt :=
    ((continuous_apply 0).continuousAt.sub continuousAt_const).sub
      ((Real.continuousAt_log (by simp [eqPt])).comp (continuous_apply 0).continuousAt)
  have hc1 : ContinuousAt (fun x : State 2 => h (x 1)) eqPt :=
    ((continuous_apply 1).continuousAt.sub continuousAt_const).sub
      ((Real.continuousAt_log (by simp [eqPt])).comp (continuous_apply 1).continuousAt)
  exact hc0.add hc1

lemma lvNet_isStable : IsStable lvNet eqPt := by
  intro ε hε
  let r : ℝ := min (ε / 2) (1 / 2)
  have hr_pos : 0 < r := lt_min (half_pos hε) (by norm_num)
  have hr_lt1 : r < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  have hr_lt_eps : r < ε := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hε)
  let m : ℝ := min (h (1 - r)) (h (1 + r))
  have hm_pos : 0 < m :=
    lt_min (h_pos (sub_pos.mpr hr_lt1) (by linarith)) (h_pos (by linarith) (by linarith))
  have hHa : H eqPt = 0 := by simp [H, h, eqPt]
  have hev : ∀ᶠ y in 𝓝 eqPt, H y < m := by
    have := H_continuousAt_eqPt.eventually (gt_mem_nhds (by linarith : H eqPt < m))
    exact this
  rw [Metric.eventually_nhds_iff] at hev
  obtain ⟨δ, hδ_pos, hδ⟩ := hev
  refine ⟨δ, hδ_pos, ?_⟩
  intro T _ u hu hu0 hu0_dist t ht
  have hH_const : H (u t) = H (u 0) :=
    const_on_Icc (fun s hs => H_hasDerivWithinAt_zero (hu s hs).1 (hu s hs).2) t ht
  have hHut_lt : H (u t) < m := by
    rw [hH_const]
    exact hδ (by simpa [dist_eq_norm] using hu0_dist)
  have hcoord : ∀ j : Fin 2, |u t j - eqPt j| < r := by
    intro j
    have hj_pos : 0 < u t j := (hu t ht).1 j
    have hj_le : h (u t j) ≤ H (u t) := by
      fin_cases j
      · exact le_add_of_nonneg_right (h_nonneg ((hu t ht).1 1))
      · exact le_add_of_nonneg_left (h_nonneg ((hu t ht).1 0))
    have hj_lt_left : h (u t j) < h (1 - r) := lt_of_le_of_lt hj_le (lt_of_lt_of_le hHut_lt (min_le_left _ _))
    have hj_lt_right : h (u t j) < h (1 + r) := lt_of_le_of_lt hj_le (lt_of_lt_of_le hHut_lt (min_le_right _ _))
    have hgt : 1 - r < u t j := by
      by_contra hle
      push Not at hle
      linarith [h_lower_left hr_pos hr_lt1 hj_pos hle]
    have hlt : u t j < 1 + r := by
      by_contra hge
      push Not at hge
      linarith [h_lower_right hr_pos hge]
    rw [abs_lt]
    simp only [eqPt]
    constructor <;> linarith
  have hnorm_le : ‖u t - eqPt‖ ≤ r := by
    rw [pi_norm_le_iff_of_nonneg hr_pos.le]
    intro j
    exact (hcoord j).le
  exact lt_of_le_of_lt hnorm_le hr_lt_eps

end OMA.P_arxiv_1911_03687

/-- Disproof of `OMA.S_arxiv_1911_03687.main` via the conservative Lotka–Volterra mass-action
network (`lvNet`), whose positive equilibrium `eqPt = (1, 1)` is Lyapunov stable (`IsStable`)
but fails `IsLocallyAttracting` because `H(x, y) = (x - 1 - log x) + (y - 1 - log y)` is
invariant along every forward positive solution. -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_1911_03687.main) := by
  intro hmain
  obtain ⟨_, _, _, _, _, hattr⟩ :=
    hmain 2 3 (by norm_num) (by norm_num)
      OMA.P_arxiv_1911_03687.lvNet
      OMA.P_arxiv_1911_03687.eqPt
      OMA.P_arxiv_1911_03687.eqPt_pos
      OMA.P_arxiv_1911_03687.eqPt_field
      OMA.P_arxiv_1911_03687.lvNet_isStable
  obtain ⟨δ, hδ_pos, hδ⟩ := hattr
  let r : ℝ := min (δ / 2) (1 / 2)
  have hr_pos : 0 < r := lt_min (half_pos hδ_pos) (by norm_num)
  have hr_lt_δ : r < δ := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ_pos)
  let x₀ : OMA.S_arxiv_1911_03687.State 2 := ![1 + r, 1]
  have hx₀_pos : x₀ ∈ OMA.S_arxiv_1911_03687.positive 2 := by
    intro j
    fin_cases j <;> (simp [x₀]; try linarith)
  have hx₀_stoich : x₀ - OMA.P_arxiv_1911_03687.eqPt ∈
      OMA.S_arxiv_1911_03687.stoich OMA.P_arxiv_1911_03687.lvNet := by
    have hdiff : x₀ - OMA.P_arxiv_1911_03687.eqPt =
        r • OMA.S_arxiv_1911_03687.change OMA.P_arxiv_1911_03687.lvNet 0 := by
      ext j
      fin_cases j <;> (simp [x₀, OMA.P_arxiv_1911_03687.eqPt,
        OMA.S_arxiv_1911_03687.change, OMA.P_arxiv_1911_03687.lvNet]; try norm_num)
    rw [hdiff]
    exact Submodule.smul_mem _ r (Submodule.subset_span ⟨0, rfl⟩)
  have hx₀_dist : ‖x₀ - OMA.P_arxiv_1911_03687.eqPt‖ < δ := by
    have hle : ‖x₀ - OMA.P_arxiv_1911_03687.eqPt‖ ≤ r := by
      rw [pi_norm_le_iff_of_nonneg hr_pos.le]
      intro j
      fin_cases j
      · simp [x₀, OMA.P_arxiv_1911_03687.eqPt, abs_of_pos hr_pos]
      · simp [x₀, OMA.P_arxiv_1911_03687.eqPt, hr_pos.le]
    exact lt_of_le_of_lt hle hr_lt_δ
  obtain ⟨⟨u, hu⟩, hu_tend⟩ := hδ x₀ ⟨hx₀_pos, hx₀_stoich⟩ hx₀_dist
  have hH_const : ∀ t ∈ Set.Ici (0 : ℝ),
      OMA.P_arxiv_1911_03687.H (u t) = OMA.P_arxiv_1911_03687.H x₀ := by
    intro t ht
    rw [← hu.1]
    exact OMA.P_arxiv_1911_03687.const_on_Ici
      (fun s hs => OMA.P_arxiv_1911_03687.H_hasDerivWithinAt_zero (hu.2 s hs).1 (hu.2 s hs).2)
      t ht
  have h_tend_H : Filter.Tendsto (fun t => OMA.P_arxiv_1911_03687.H (u t))
      Filter.atTop (nhds 0) := by
    have hHa : OMA.P_arxiv_1911_03687.H OMA.P_arxiv_1911_03687.eqPt = 0 := by
      simp [OMA.P_arxiv_1911_03687.H, OMA.P_arxiv_1911_03687.h, OMA.P_arxiv_1911_03687.eqPt]
    rw [← hHa]
    exact OMA.P_arxiv_1911_03687.H_continuousAt_eqPt.tendsto.comp (hu_tend u hu)
  have h_tend_const : Filter.Tendsto (fun t => OMA.P_arxiv_1911_03687.H (u t))
      Filter.atTop (nhds (OMA.P_arxiv_1911_03687.H x₀)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with t ht
    exact (hH_const t ht).symm
  have hHx0 : OMA.P_arxiv_1911_03687.H x₀ = 0 := tendsto_nhds_unique h_tend_const h_tend_H
  have hHx_pos : 0 < OMA.P_arxiv_1911_03687.H x₀ := by
    have hh1 : OMA.P_arxiv_1911_03687.h 1 = 0 := by simp [OMA.P_arxiv_1911_03687.h]
    have hh_pos : 0 < OMA.P_arxiv_1911_03687.h (1 + r) :=
      OMA.P_arxiv_1911_03687.h_pos (by linarith) (by linarith)
    simpa [OMA.P_arxiv_1911_03687.H, x₀, hh1] using hh_pos
  linarith
