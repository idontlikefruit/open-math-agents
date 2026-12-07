import OMAStatements.S_mo_506763
import Mathlib

open Set Filter Topology in
theorem OMA.solution : type_of% @OMA.S_mo_506763.main := by
  intro X _ Ω hΩ hne J η hη hfr
  have hfront : ∀ x ∈ frontier Ω, x ∉ Ω := by
    intro x hx
    rw [hΩ.frontier_eq] at hx
    exact hx.2
  refine ⟨?_, ?_⟩
  · refine ⟨fun x => Real.sqrt (∑ j, |η j x| + Metric.infDist x Ωᶜ), ?_, ?_, ?_, ?_⟩
    · exact Real.continuous_sqrt.comp_continuousOn
        ((continuousOn_finset_sum _ (fun j _ => (hη j).abs)).add
          (Metric.continuous_infDist_pt _).continuousOn)
    · intro x hx
      apply Real.sqrt_pos.2
      have h1 : 0 < Metric.infDist x Ωᶜ :=
        (hΩ.isClosed_compl.notMem_iff_infDist_pos hne).1 (fun h => h hx)
      have h2 : 0 ≤ ∑ j, |η j x| := Finset.sum_nonneg (fun j _ => abs_nonneg _)
      linarith
    · intro x hx
      have h1 : Metric.infDist x Ωᶜ = 0 := Metric.infDist_zero_of_mem (hfront x hx)
      have h2 : ∑ j, |η j x| = 0 := Finset.sum_eq_zero (fun j _ => by rw [hfr j x hx, abs_zero])
      show Real.sqrt _ = 0
      rw [h1, h2, add_zero, Real.sqrt_zero]
    · intro j x hx
      have h2 : 0 ≤ ∑ j, |η j x| := Finset.sum_nonneg (fun j _ => abs_nonneg _)
      have h3 : 0 ≤ Metric.infDist x Ωᶜ := Metric.infDist_nonneg
      rw [Real.sq_sqrt (by linarith)]
      have := Finset.single_le_sum (f := fun j => |η j x|) (fun j _ => abs_nonneg _)
        (Finset.mem_univ j)
      linarith
  · rintro φ ⟨hφc, hφp, hφ0, hφb⟩ j
    classical
    have hb : ∀ y ∈ Ω, |η j y / φ y| ≤ φ y := by
      intro y hy
      have hp := hφp y hy
      rw [abs_div, abs_of_pos hp, div_le_iff₀ hp]
      nlinarith [hφb j y hy]
    let f : X → ℝ := fun x => if x ∈ Ω then η j x / φ x else 0
    have hf0 : ∀ x ∈ frontier Ω, f x = 0 := fun x hx => if_neg (hfront x hx)
    have hφt : ∀ x ∈ frontier Ω, Tendsto φ (𝓝[closure Ω] x) (𝓝 0) := by
      intro x hx
      have := (hφc x (frontier_subset_closure hx)).tendsto
      rw [hφ0 x hx] at this
      exact this
    refine ⟨f, ?_, fun x hx => if_pos hx, fun x hx => ⟨hf0 x hx, ?_⟩⟩
    · intro x hx
      by_cases hxΩ : x ∈ Ω
      · have hn : closure Ω ∈ 𝓝 x := mem_of_superset (hΩ.mem_nhds hxΩ) subset_closure
        have c1 : ContinuousAt (η j) x := (hη j).continuousAt hn
        have c2 : ContinuousAt φ x := hφc.continuousAt hn
        have c3 : ContinuousAt (fun y => η j y / φ y) x := c1.div c2 (hφp x hxΩ).ne'
        have c4 : ContinuousAt f x := by
          refine c3.congr ?_
          filter_upwards [hΩ.mem_nhds hxΩ] with y hy
          exact (if_pos hy).symm
        exact c4.continuousWithinAt
      · have hxf : x ∈ frontier Ω := by rw [hΩ.frontier_eq]; exact ⟨hx, hxΩ⟩
        show Tendsto f (𝓝[closure Ω] x) (𝓝 (f x))
        rw [hf0 x hxf]
        have ta : Tendsto (fun y => |φ y|) (𝓝[closure Ω] x) (𝓝 0) := by
          simpa using (hφt x hxf).abs
        apply squeeze_zero_norm' _ ta
        filter_upwards [self_mem_nhdsWithin] with y hy
        by_cases hyΩ : y ∈ Ω
        · simp only [f, if_pos hyΩ, Real.norm_eq_abs]
          exact (hb y hyΩ).trans (le_abs_self _)
        · simp only [f, if_neg hyΩ, norm_zero]
          exact abs_nonneg _
    · rw [hf0 x hx]
      have ht : Tendsto φ (𝓝[Ω] x) (𝓝 0) := (hφt x hx).mono_left (nhdsWithin_mono _ subset_closure)
      apply squeeze_zero_norm' _ ht
      filter_upwards [self_mem_nhdsWithin] with y hy
      rw [Real.norm_eq_abs]
      exact hb y hy
