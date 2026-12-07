import OMAReductions.R_Erdos5_erdos_5_variants_dense_R1

open Filter Topology

theorem OMA.solution :
    OMA.R_Erdos5_erdos_5_variants_dense_R1.H1 := by
  intro hcore x hx
  have hx0 : (0 : ℝ) ≤ x := hx
  rw [Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨b0, hb0⟩ := exists_nat_gt (1 / ε)
  set b : ℕ := max b0 1
  have hb1 : 1 ≤ b := le_max_right _ _
  have hb_pos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast (by omega : 0 < b)
  set a : ℕ := ⌊x * (b : ℝ)⌋₊
  refine ⟨(a : ℝ) / (b : ℝ), ?_, ?_⟩
  · rw [Erdos5.limitPointSet, Set.mem_setOf_eq, mapClusterPt_iff_frequently]
    intro s hs
    rw [Metric.mem_nhds_iff] at hs
    obtain ⟨δ, hδ, hball⟩ := hs
    obtain ⟨k0, hk0⟩ := exists_nat_gt (1 / δ)
    set k : ℕ := max k0 1
    have hk1 : 1 ≤ k := le_max_right _ _
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
    rw [Filter.frequently_atTop]
    intro N
    obtain ⟨n, hnN, hn2, hgap⟩ := hcore a b k N hb1 hk1
    refine ⟨n, hnN, hball ?_⟩
    rw [Metric.mem_ball, Real.dist_eq, Erdos5.normalizedGap, primeGap]
    have hlog_pos : (0 : ℝ) < Real.log (n : ℝ) :=
      Real.log_pos (by exact_mod_cast (by omega : 1 < n))
    have hbl_pos : (0 : ℝ) < (b : ℝ) * Real.log (n : ℝ) := mul_pos hb_pos hlog_pos
    have hdiv :
        |((Nat.nth Nat.Prime (n + 1) - Nat.nth Nat.Prime n : ℕ) : ℝ) / Real.log (n : ℝ) -
          (a : ℝ) / (b : ℝ)| =
        |((Nat.nth Nat.Prime (n + 1) - Nat.nth Nat.Prime n : ℕ) : ℝ) * (b : ℝ) -
          (a : ℝ) * Real.log (n : ℝ)| / ((b : ℝ) * Real.log (n : ℝ)) := by
      rw [← abs_of_pos hbl_pos, ← abs_div]
      congr 1
      field_simp [hlog_pos.ne', hb_pos.ne']
    rw [hdiv]
    have hlt1 :
        |((Nat.nth Nat.Prime (n + 1) - Nat.nth Nat.Prime n : ℕ) : ℝ) * (b : ℝ) -
          (a : ℝ) * Real.log (n : ℝ)| / ((b : ℝ) * Real.log (n : ℝ)) < 1 / (k : ℝ) := by
      rw [div_lt_div_iff₀ hbl_pos hk_pos]
      linarith
    have hlt2 : 1 / (k : ℝ) < δ := by
      rw [div_lt_iff₀ hk_pos]
      have h1 : 1 / δ < (k : ℝ) := lt_of_lt_of_le hk0 (by exact_mod_cast le_max_left b0 1 |> fun _ => le_max_left k0 1)
      have h2 := (div_lt_iff₀ hδ).mp h1
      linarith
    exact lt_trans hlt1 hlt2
  · rw [Real.dist_eq]
    have hlo : (a : ℝ) ≤ x * (b : ℝ) := Nat.floor_le (mul_nonneg hx0 hb_pos.le)
    have hhi : x * (b : ℝ) < (a : ℝ) + 1 := Nat.lt_floor_add_one (x * (b : ℝ))
    have habs : |x - (a : ℝ) / (b : ℝ)| < 1 / (b : ℝ) := by
      rw [abs_lt]
      constructor
      · have : (a : ℝ) / (b : ℝ) ≤ x := (div_le_iff₀ hb_pos).mpr hlo
        linarith [show (0 : ℝ) < 1 / (b : ℝ) by positivity]
      · have : x - (a : ℝ) / (b : ℝ) = (x * (b : ℝ) - (a : ℝ)) / (b : ℝ) := by
          field_simp [hb_pos.ne']
        rw [this, div_lt_div_iff_of_pos_right hb_pos]
        linarith
    have hb_lt : 1 / (b : ℝ) < ε := by
      rw [div_lt_iff₀ hb_pos]
      have h1 : 1 / ε < (b : ℝ) := lt_of_lt_of_le hb0 (by exact_mod_cast le_max_left b0 1)
      have h2 := (div_lt_iff₀ hε).mp h1
      linarith
    exact lt_trans habs hb_lt
