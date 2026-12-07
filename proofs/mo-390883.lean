import OMAStatements.S_mo_390883

open MeasureTheory
open scoped NNReal Topology

namespace OMA.P_mo_390883

open OMA.S_mo_390883

private lemma rat_seq_tendsto_of_le {k : ℕ} {s : ℝ≥0} (hs0 : 0 < s) (hsk : s ≤ k) :
    ∃ q : ℕ → ℚ≥0, (∀ n, (q n : ℝ≥0) ≤ k) ∧
      Filter.Tendsto (fun n => (q n : ℝ≥0)) Filter.atTop (𝓝 s) := by
  have hmem : ∀ n : ℕ, ∃ r : ℚ,
      max (0 : ℝ) ((s : ℝ) - 1 / (n + 1 : ℝ)) < r ∧ (r : ℝ) < s := by
    intro n
    apply exists_rat_btwn
    rw [max_lt_iff]
    refine ⟨hs0, ?_⟩
    linarith [show (0 : ℝ) < 1 / (n + 1 : ℝ) by positivity]
  choose r hr1 hr2 using hmem
  have hr0 : ∀ n, 0 ≤ r n := by
    intro n
    exact le_of_lt (by exact_mod_cast lt_of_le_of_lt (le_max_left _ _) (hr1 n))
  refine ⟨fun n => ⟨r n, hr0 n⟩, ?_, ?_⟩
  · intro n
    let qn : ℚ≥0 := ⟨r n, hr0 n⟩
    have hlt : (qn : ℝ≥0) < s := by exact_mod_cast hr2 n
    exact le_trans hlt.le hsk
  · rw [← NNReal.tendsto_coe]
    have h0 : Filter.Tendsto (fun n : ℕ => (s : ℝ) - 1 / (n + 1 : ℝ)) Filter.atTop (𝓝 (s : ℝ)) := by
      simpa using tendsto_const_nhds.sub (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le h0 tendsto_const_nhds ?_ ?_
    · intro n
      exact le_of_lt (lt_of_le_of_lt (le_max_right _ _) (hr1 n))
    · intro n
      exact le_of_lt (hr2 n)

private lemma compactSpace_Iic_nnreal (k : ℕ) : CompactSpace (Set.Iic (k : ℝ≥0)) :=
  isCompact_iff_compactSpace.mp
    (isCompact_Icc.of_isClosed_subset isClosed_Iic fun _ hx => ⟨by positivity, hx⟩)

private lemma borel_path_le_iSup_rat :
    borel Path ≤ ⨆ q : ℚ≥0, MeasurableSpace.comap (fun p : Path => p q) inferInstance := by
  set m : MeasurableSpace Path :=
    ⨆ q : ℚ≥0, MeasurableSpace.comap (fun p : Path => p q) inferInstance
  change MeasurableSpace.generateFrom {V : Set Path | IsOpen V} ≤ m
  refine MeasurableSpace.generateFrom_le ?_
  intro V (hV : IsOpen V)
  let ballSet (p₀ : Path) (k : ℕ) (ε : ℝ) : Set Path :=
    {p : Path | ∀ s ≤ (k : ℝ≥0), dist (p s) (p₀ s) ≤ ε}
  have hcover : ∀ p₀ ∈ V, ∃ (k : ℕ) (ε : ℝ), 0 < ε ∧ ballSet p₀ k ε ⊆ V := by
    intro p₀ hp₀
    rcases ContinuousMap.mem_nhds_iff.mp (hV.mem_nhds hp₀) with ⟨S, hSfin, hSprop, hSsub⟩
    have hKcomp : IsCompact (⋃ p ∈ S, p.1) :=
      hSfin.isCompact_biUnion fun p hp => (hSprop p.1 p.2 hp).1
    obtain ⟨b, hb⟩ := hKcomp.bddAbove
    obtain ⟨k, hk⟩ := exists_nat_ge b
    have hk_sub : ∀ p ∈ S, p.1 ⊆ Set.Iic (k : ℝ≥0) := by
      intro p hp x hx
      have hxb : x ≤ b := hb (Set.mem_biUnion hp hx)
      exact le_trans hxb hk
    let : CompactSpace (Set.Iic (k : ℝ≥0)) := compactSpace_Iic_nnreal k
    let W : Set C(Set.Iic (k : ℝ≥0), ℝ) :=
      ⋂ p ∈ S, {g | Set.MapsTo g (Subtype.val ⁻¹' p.1) p.2}
    have hW_open : IsOpen W := by
      refine hSfin.isOpen_biInter fun p hp => ?_
      have hc : IsCompact (Subtype.val ⁻¹' p.1 : Set (Set.Iic (k : ℝ≥0))) :=
        ((hSprop p.1 p.2 hp).1.isClosed.preimage continuous_subtype_val).isCompact
      exact ContinuousMap.isOpen_setOfPred_mapsTo hc (hSprop p.1 p.2 hp).2.1
    have hp₀W : p₀.restrict (Set.Iic (k : ℝ≥0)) ∈ W := by
      rw [Set.mem_iInter₂]
      intro p hp x hx
      exact (hSprop p.1 p.2 hp).2.2 hx
    obtain ⟨r, hr, hrW⟩ := Metric.isOpen_iff.mp hW_open _ hp₀W
    refine ⟨k, r / 2, half_pos hr, fun g hg => hSsub fun K U hKU x hx => ?_⟩
    have hgle : dist (g.restrict (Set.Iic (k : ℝ≥0))) (p₀.restrict (Set.Iic (k : ℝ≥0))) ≤ r / 2 :=
      (ContinuousMap.dist_le (half_pos hr).le).mpr fun ⟨s, hs⟩ => hg s hs
    have hgW : g.restrict (Set.Iic (k : ℝ≥0)) ∈ W :=
      hrW (Metric.closedBall_subset_ball (half_lt_self hr) hgle)
    rw [Set.mem_iInter₂] at hgW
    have hxk : x ≤ (k : ℝ≥0) := hk_sub (K, U) hKU hx
    exact hgW (K, U) hKU (x := ⟨x, hxk⟩) hx
  choose k ε hε hsub using fun p₀ : V => hcover p₀.1 p₀.2
  have hball_nhds : ∀ p₀ : V, ballSet p₀.1 (k p₀) (ε p₀) ∈ 𝓝 p₀.1 := by
    intro p₀
    let : CompactSpace (Set.Iic ((k p₀ : ℕ) : ℝ≥0)) := compactSpace_Iic_nnreal (k p₀)
    have hpre : (ContinuousMap.restrict (Set.Iic ((k p₀ : ℕ) : ℝ≥0))) ⁻¹'
        Metric.closedBall (p₀.1.restrict (Set.Iic ((k p₀ : ℕ) : ℝ≥0))) (ε p₀) ⊆
        ballSet p₀.1 (k p₀) (ε p₀) := by
      intro p hp s hs
      have hle := (ContinuousMap.dist_le (hε p₀).le).mp hp ⟨s, hs⟩
      simpa using hle
    exact Filter.mem_of_superset
      ((ContinuousMap.continuous_restrict _).continuousAt.preimage_mem_nhds
        (Metric.closedBall_mem_nhds _ (hε p₀))) hpre
  have hball_meas : ∀ (p₀ : Path) (k₀ : ℕ) (ε₀ : ℝ), 0 < ε₀ →
      MeasurableSet[m] (ballSet p₀ k₀ ε₀) := by
    intro p₀ k₀ ε₀ hε₀
    have heq : ballSet p₀ k₀ ε₀ =
        ⋂ (q : ℚ≥0) (_ : (q : ℝ≥0) ≤ k₀), {p : Path | dist (p q) (p₀ q) ≤ ε₀} := by
      ext p
      simp only [ballSet, Set.mem_ofPred_eq, Set.mem_iInter]
      constructor
      · intro h q hq
        exact h (q : ℝ≥0) hq
      · intro h s hs
        rcases eq_or_lt_of_le (by positivity : 0 ≤ s) with rfl | hs0
        · simpa using h 0 (by simp)
        · obtain ⟨q, hqk, hqt⟩ := rat_seq_tendsto_of_le hs0 hs
          have ht : Filter.Tendsto (fun n => dist (p (q n)) (p₀ (q n)))
              Filter.atTop (𝓝 (dist (p s) (p₀ s))) :=
            ((p.continuous.comp continuous_id).dist (p₀.continuous.comp continuous_id)).continuousAt.tendsto.comp hqt
          exact le_of_tendsto ht (Filter.Eventually.of_forall fun n => h (q n) (hqk n))
    rw [heq]
    refine MeasurableSet.biInter (Set.to_countable _) fun q _ => ?_
    have hq_le : MeasurableSpace.comap (fun p : Path => p q) inferInstance ≤ m :=
      le_iSup (fun r : ℚ≥0 => MeasurableSpace.comap (fun p : Path => p r) inferInstance) q
    refine hq_le _ ⟨Metric.closedBall (p₀ q) ε₀, Metric.isClosed_closedBall.measurableSet, ?_⟩
    ext p
    simp [Metric.mem_closedBall]
  classical
  let f_cov : Path → Set Path := fun p₀ =>
    if h : p₀ ∈ V then ballSet p₀ (k ⟨p₀, h⟩) (ε ⟨p₀, h⟩) else Set.univ
  have hf_cov : ∀ p₀ ∈ V, f_cov p₀ ∈ 𝓝[V] p₀ := by
    intro p₀ hp₀
    simp only [f_cov, dif_pos hp₀]
    exact nhdsWithin_le_nhds (hball_nhds ⟨p₀, hp₀⟩)
  obtain ⟨T, hTV, hTc, hVT⟩ := TopologicalSpace.countable_cover_nhdsWithin hf_cov
  have hVeq : V = ⋃ p₀ ∈ T, f_cov p₀ := by
    refine Set.Subset.antisymm hVT (Set.iUnion₂_subset fun p₀ hp₀ => ?_)
    have hp₀V : p₀ ∈ V := hTV hp₀
    simp only [f_cov, dif_pos hp₀V]
    exact hsub ⟨p₀, hp₀V⟩
  rw [hVeq]
  refine MeasurableSet.biUnion hTc fun p₀ hp₀ => ?_
  have hp₀V : p₀ ∈ V := hTV hp₀
  simp only [f_cov, dif_pos hp₀V]
  exact hball_meas p₀ (k ⟨p₀, hp₀V⟩) (ε ⟨p₀, hp₀V⟩) (hε ⟨p₀, hp₀V⟩)

private lemma continuous_stoppedPath (t : ℝ≥0) : Continuous (stoppedPath t) := by
  let g : C(ℝ≥0, ℝ≥0) := ⟨fun s => min s t, continuous_id.min continuous_const⟩
  change Continuous (fun p : Path => p.comp g)
  exact ContinuousMap.continuous_precomp g

private lemma measurable_stoppedPath (t : ℝ≥0) :
    @Measurable Path Path (borel Path) (borel Path) (stoppedPath t) := by
  let : MeasurableSpace Path := borel Path
  have : BorelSpace Path := ⟨rfl⟩
  exact (continuous_stoppedPath t).measurable

end OMA.P_mo_390883

theorem OMA.solution : type_of% @OMA.S_mo_390883.main := by
  intro Ω _ P _ X α hX hα
  let ℱ := Filtration.natural (fun t ω => X ω t) (fun t => (hX t).stronglyMeasurable)
  have hFn : ∀ n : ℕ, ℱ (n : ℝ≥0) =
      MeasurableSpace.comap (fun ω => OMA.S_mo_390883.stoppedPath (n : ℝ≥0) (X ω))
        (borel OMA.S_mo_390883.Path) := by
    intro n
    let Φ : Ω → OMA.S_mo_390883.Path :=
      fun ω => OMA.S_mo_390883.stoppedPath (n : ℝ≥0) (X ω)
    refine le_antisymm ?_ ?_
    · refine iSup₂_le fun s hs => ?_
      change MeasurableSpace.comap (fun ω => X ω s) inferInstance ≤
        MeasurableSpace.comap Φ (borel OMA.S_mo_390883.Path)
      have heq : (fun ω => X ω s) = (fun p : OMA.S_mo_390883.Path => p s) ∘ Φ := by
        ext ω
        simp [Φ, OMA.S_mo_390883.stoppedPath, min_eq_left hs]
      rw [heq, ← MeasurableSpace.comap_comp]
      refine MeasurableSpace.comap_mono ?_
      let : MeasurableSpace OMA.S_mo_390883.Path := borel OMA.S_mo_390883.Path
      have : BorelSpace OMA.S_mo_390883.Path := ⟨rfl⟩
      exact (continuous_eval_const s).measurable.comap_le
    · refine le_trans (MeasurableSpace.comap_mono OMA.P_mo_390883.borel_path_le_iSup_rat) ?_
      rw [MeasurableSpace.comap_iSup]
      refine iSup_le fun q => ?_
      rw [MeasurableSpace.comap_comp]
      have heq : (fun p : OMA.S_mo_390883.Path => p q) ∘ Φ =
          fun ω => X ω (min (q : ℝ≥0) n) := rfl
      rw [heq]
      dsimp only [ℱ, Filtration.natural]
      exact le_iSup_of_le (min (q : ℝ≥0) (n : ℝ≥0)) (le_iSup_of_le (min_le_right _ _) le_rfl)
  have hpiece : ∀ n : ℕ, ∃ fn : ℝ≥0 × OMA.S_mo_390883.Path → ℝ,
      OMA.S_mo_390883.PathMeasurable fn ∧
      ∀ t ≤ (n : ℝ≥0), ∀ ω, fn (t, X ω) = α t ω := by
    intro n
    let Φ : Ω → OMA.S_mo_390883.Path :=
      fun ω => OMA.S_mo_390883.stoppedPath (n : ℝ≥0) (X ω)
    have hαn : @Measurable (Set.Iic (n : ℝ≥0) × Ω) ℝ
        (Subtype.instMeasurableSpace.prod
          (MeasurableSpace.comap Φ (borel OMA.S_mo_390883.Path)))
        inferInstance (fun p => α p.1 p.2) := by
      rw [← hFn n]
      exact hα (n : ℝ≥0)
    have hprod_comap :
        @MeasurableSpace.prod (Set.Iic (n : ℝ≥0)) Ω Subtype.instMeasurableSpace
            (MeasurableSpace.comap Φ (borel OMA.S_mo_390883.Path)) =
          (@MeasurableSpace.prod (Set.Iic (n : ℝ≥0)) OMA.S_mo_390883.Path
            Subtype.instMeasurableSpace (borel OMA.S_mo_390883.Path)).comap
            (Prod.map id Φ) := by
      simp only [MeasurableSpace.prod, MeasurableSpace.comap_sup, MeasurableSpace.comap_comp]
      rfl
    rw [hprod_comap] at hαn
    obtain ⟨gn, hgn_meas, hgn_eq⟩ :=
      @Measurable.exists_eq_measurable_comp _ _ ℝ
        (@MeasurableSpace.prod (Set.Iic (n : ℝ≥0)) OMA.S_mo_390883.Path
          Subtype.instMeasurableSpace (borel OMA.S_mo_390883.Path))
        (Prod.map id Φ) _ _ _ _ hαn
    let ψ : ℝ≥0 × OMA.S_mo_390883.Path → Set.Iic (n : ℝ≥0) × OMA.S_mo_390883.Path :=
      fun tp => (⟨min tp.1 (n : ℝ≥0), Set.mem_Iic.mpr (min_le_right _ _)⟩,
        OMA.S_mo_390883.stoppedPath (n : ℝ≥0) tp.2)
    have hψ_meas : @Measurable (ℝ≥0 × OMA.S_mo_390883.Path)
        (Set.Iic (n : ℝ≥0) × OMA.S_mo_390883.Path)
        ((inferInstance : MeasurableSpace ℝ≥0).prod (borel OMA.S_mo_390883.Path))
        (@MeasurableSpace.prod (Set.Iic (n : ℝ≥0)) OMA.S_mo_390883.Path
          Subtype.instMeasurableSpace (borel OMA.S_mo_390883.Path)) ψ := by
      let : MeasurableSpace OMA.S_mo_390883.Path := borel OMA.S_mo_390883.Path
      exact Measurable.prodMk
        ((((continuous_id.min continuous_const).subtype_mk
          (fun x => Set.mem_Iic.mpr (min_le_right x (n : ℝ≥0)))).measurable).comp measurable_fst)
        ((OMA.P_mo_390883.measurable_stoppedPath (n : ℝ≥0)).comp measurable_snd)
    refine ⟨gn ∘ ψ, hgn_meas.comp hψ_meas, fun t ht ω => ?_⟩
    have hpair : ψ (t, X ω) = Prod.map id Φ (⟨t, Set.mem_Iic.mpr ht⟩, ω) := by
      simp [ψ, Φ, min_eq_left ht]
    change gn (ψ (t, X ω)) = α t ω
    rw [hpair]
    exact (congrFun hgn_eq (⟨t, Set.mem_Iic.mpr ht⟩, ω)).symm
  choose fn hfn_meas hfn_eq using hpiece
  let f : ℝ≥0 × OMA.S_mo_390883.Path → ℝ := fun tp => fn (Nat.floor tp.1 + 1) tp
  refine Or.inl ⟨f, ?_, fun t ω => ?_⟩
  · intro s hs
    have hpre : f ⁻¹' s = ⋃ n : ℕ,
        ({tp : ℝ≥0 × OMA.S_mo_390883.Path | (n : ℝ≥0) ≤ tp.1 ∧ tp.1 < (n + 1 : ℝ≥0)} ∩
          (fn (n + 1)) ⁻¹' s) := by
      ext tp
      simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_ofPred_eq, f]
      constructor
      · intro h
        refine ⟨Nat.floor tp.1, ⟨Nat.floor_le (by positivity), ?_⟩, h⟩
        exact_mod_cast Nat.lt_floor_add_one tp.1
      · rintro ⟨n, ⟨hn1, hn2⟩, h⟩
        have hfl : Nat.floor tp.1 = n := (Nat.floor_eq_iff (by positivity)).mpr ⟨hn1, hn2⟩
        simpa [hfl] using h
    rw [hpre]
    refine MeasurableSet.iUnion fun n => MeasurableSet.inter ?_ (hfn_meas (n + 1) hs)
    have hset : {tp : ℝ≥0 × OMA.S_mo_390883.Path | (n : ℝ≥0) ≤ tp.1 ∧ tp.1 < (n + 1 : ℝ≥0)} =
        Prod.fst ⁻¹' Set.Ico (n : ℝ≥0) (n + 1 : ℝ≥0) := rfl
    rw [hset]
    exact measurableSet_Ico.preimage (@measurable_fst ℝ≥0 OMA.S_mo_390883.Path _
      (borel OMA.S_mo_390883.Path))
  · have ht : t ≤ ((Nat.floor t + 1 : ℕ) : ℝ≥0) := by
      push_cast
      exact (Nat.lt_floor_add_one t).le
    exact (hfn_eq (Nat.floor t + 1) t ht ω).symm
