import OMAStatements.S_arxiv_1911_12994
import Mathlib

open scoped NNReal ENNReal
open OMA.S_arxiv_1911_12994

theorem OMA.a1911_ge {M : Type*} (J : M × ℝ≥0 → ℝ) (x : M) (a : ℝ≥0)
    (h : ∀ t ≤ a, J (x, t) ≠ 0) : (a : ℝ≥0∞) ≤ firstZero J x := by
  unfold firstZero
  apply le_sInf
  rintro _ ⟨t, ht, rfl⟩
  have hat : a < t := by
    by_contra hc
    push Not at hc
    exact h t hc ht
  show (a : ℝ≥0∞) ≤ (t : ℝ≥0∞)
  exact_mod_cast hat.le

theorem OMA.a1911_lt {M : Type*} (J : M × ℝ≥0 → ℝ) (x : M) (a : ℝ≥0)
    (h : (a : ℝ≥0∞) < firstZero J x) : ∀ t ≤ a, J (x, t) ≠ 0 := by
  intro t ht h0
  have h1 : firstZero J x ≤ t := sInf_le ⟨t, h0, rfl⟩
  have h2 : (t : ℝ≥0∞) ≤ a := by exact_mod_cast ht
  exact lt_irrefl _ (lt_of_lt_of_le h (h1.trans h2))

theorem OMA.a1911_delta {M : Type*} [TopologicalSpace M] (J : M × ℝ≥0 → ℝ)
    (hJ : Continuous J) (h0 : ∀ x, J (x, 0) = 1) (x : M) :
    ∃ δ : ℝ≥0, 0 < δ ∧ ∀ t ≤ δ, J (x, t) ≠ 0 := by
  have ho : IsOpen ((fun t : ℝ≥0 => J (x, t)) ⁻¹' ({0}ᶜ : Set ℝ)) :=
    isOpen_compl_singleton.preimage (hJ.comp (Continuous.prodMk continuous_const continuous_id))
  have hmem : (0 : ℝ≥0) ∈ (fun t : ℝ≥0 => J (x, t)) ⁻¹' ({0}ᶜ : Set ℝ) := by
    simp [h0]
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp ho 0 hmem
  refine ⟨Real.toNNReal (ε / 2), Real.toNNReal_pos.mpr (by positivity), ?_⟩
  intro t ht
  have ht' : (t : ℝ) ≤ ε / 2 := by
    have := NNReal.coe_le_coe.mpr ht
    rwa [Real.coe_toNNReal _ (by positivity)] at this
  have hb : t ∈ Metric.ball (0 : ℝ≥0) ε := by
    rw [Metric.mem_ball, NNReal.dist_eq]
    simp only [NNReal.coe_zero, sub_zero]
    rw [abs_of_nonneg t.coe_nonneg]
    linarith
  exact hball hb

theorem OMA.solution : type_of% @OMA.S_arxiv_1911_12994.main := by
  intro M _ J hJ h0
  have hpos : ∀ x, 0 < firstZero J x := by
    intro x
    obtain ⟨δ, hδ, hδJ⟩ := OMA.a1911_delta J hJ h0 x
    exact lt_of_lt_of_le (by exact_mod_cast hδ) (OMA.a1911_ge J x δ hδJ)
  have hLSC : LowerSemicontinuous (firstZero J) := by
    intro x y hy
    obtain ⟨a, hya, hax⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hy
    have hne := OMA.a1911_lt J x a hax
    have hsub : ({x} : Set M) ×ˢ Set.Icc (0 : ℝ≥0) a ⊆ J ⁻¹' ({0}ᶜ : Set ℝ) := by
      rintro ⟨x', t⟩ ⟨hx', ht⟩
      rw [Set.mem_singleton_iff] at hx'
      subst hx'
      exact hne t ht.2
    obtain ⟨u, v, hu, _, hxu, htv, huv⟩ := generalized_tube_lemma isCompact_singleton
      isCompact_Icc (isOpen_compl_singleton.preimage hJ) hsub
    filter_upwards [hu.mem_nhds (hxu (Set.mem_singleton x))] with x' hx'
    exact lt_of_lt_of_le hya
      (OMA.a1911_ge J x' a (fun t ht => huv ⟨hx', htv ⟨t.2, ht⟩⟩))
  refine ⟨hpos, hLSC, ?_⟩
  intro K hK
  rcases K.eq_empty_or_nonempty with rfl | hne
  · exact ⟨1, one_pos, by simp⟩
  obtain ⟨x0, _, hmin⟩ := LowerSemicontinuousOn.exists_isMinOn hne hK
    (hLSC.lowerSemicontinuousOn K)
  obtain ⟨ε, hε0, hεx⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp (hpos x0)
  exact ⟨ε, ENNReal.coe_pos.mp hε0, fun x hx => hεx.le.trans (isMinOn_iff.mp hmin x hx)⟩
