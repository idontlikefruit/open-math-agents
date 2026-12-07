import OMAStatements.S_mo_395977
import Mathlib

open Set Filter Topology Uniformity in
theorem OMA.solution : type_of% @OMA.S_mo_395977.main := by
  rintro X Y _ _ ⟨K, hK, hcof⟩
  have hb : (𝓤 C(X, Y)).HasBasis (fun _ : ℕ × ℕ => True)
      (fun nm => {fg : C(X, Y) × C(X, Y) |
        ∀ x ∈ K nm.1, dist (fg.1 x) (fg.2 x) < 1 / ((nm.2 : ℝ) + 1)}) := by
    refine ContinuousMap.hasBasis_compactConvergenceUniformity.to_hasBasis ?_ ?_
    · rintro ⟨L, V⟩ ⟨hL, hV⟩
      obtain ⟨ε, hε, hεV⟩ := Metric.mem_uniformity_dist.mp hV
      obtain ⟨n, hn⟩ := hcof L hL
      obtain ⟨m, hm⟩ := exists_nat_one_div_lt (half_pos hε)
      refine ⟨(n, m), trivial, ?_⟩
      rintro ⟨f, g⟩ hfg x hx
      apply hεV
      have hcl : closure (K n) ⊆ {x | dist (f x) (g x) ≤ 1 / ((m : ℝ) + 1)} :=
        closure_minimal (fun y hy => (hfg y hy).le)
          (isClosed_le (f.continuous.dist g.continuous) continuous_const)
      have := hcl (hn hx)
      simp only [mem_setOf_eq] at this
      linarith
    · rintro ⟨n, m⟩ -
      exact ⟨(K n, {p : Y × Y | dist p.1 p.2 < 1 / ((m : ℝ) + 1)}),
        ⟨hK n, Metric.dist_mem_uniformity (by positivity)⟩, fun fg hfg x hx => hfg x hx⟩
  haveI : (𝓤 C(X, Y)).IsCountablyGenerated := hb.isCountablyGenerated
  infer_instance
