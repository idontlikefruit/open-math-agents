import OMAStatements.S_mo_308811

/-!
# Disproof for MO 308811

Both `MET 1` and `MET 0` are false on `Ω = ZMod 300` with the uniform counting
probability measure `μ = (300 : ENNReal)⁻¹ • Measure.count`, the shift
`T ω = ω + 1`, `ℓ = 16`, `f ω = if ω.val < 16 then 1 else 0`, and `t = 2 / 3`.

- The right-hand side equals `∫⁻ u in Ioi 1, μ {ω | u / 3 < |f ω|} = 2 * (16 / 300) = 32 / 300`.
- For the `37` elements `ω = (300 - k : ZMod 300)` with `k ∈ [48, 62] ∪ [112, 124] ∪ [240, 248]`,
  the intervals `Ico 62 64` (`n = 1`), `Ico 124 128` (`n = 2`), or `Ico 248 256` (`n = 3`) are
  contained in `{i | (ω.val + i) % 300 < 16}`, making `maxFun e 16 T f ω ≥ 1 > 2 / 3` for every
  `e : ℕ`. Thus the left-hand side is at least `37 / 300 > 32 / 300`, contradicting `MET e`.
-/

open MeasureTheory

private lemma not_met (e : ℕ) : ¬ OMA.S_mo_308811.MET e := by
  intro hmet
  let μ : Measure (ZMod 300) := (300 : ENNReal)⁻¹ • Measure.count
  have hμ_univ : μ Set.univ = 1 := by
    rw [Measure.smul_apply, smul_eq_mul, ← Finset.coe_univ, Measure.count_apply_finset,
      Finset.card_univ, ZMod.card]
    push_cast
    exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)
  have _instProb : IsProbabilityMeasure μ := ⟨hμ_univ⟩
  let T : ZMod 300 → ZMod 300 := fun ω => ω + 1
  have hT_meas : Measurable T := measurable_of_countable T
  have hT_mp : MeasurePreserving T μ μ := by
    refine ⟨hT_meas, ?_⟩
    ext s hs
    classical
    let sFin : Finset (ZMod 300) := Set.Finite.toFinset (Set.toFinite s)
    let tFin : Finset (ZMod 300) := Finset.univ.filter (fun ω : ZMod 300 => ω ∈ T ⁻¹' s)
    have hs_eq : (sFin : Set (ZMod 300)) = s := Set.Finite.coe_toFinset _
    have ht_eq : (tFin : Set (ZMod 300)) = T ⁻¹' s := by
      ext ω
      simp [tFin]
    have hcard : tFin.card = sFin.card := by
      refine Finset.card_bij (fun ω _ => T ω) (fun ω hω => ?_) ?_ (fun y hy => ?_)
      · simp only [tFin, Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_preimage] at hω
        rwa [← Finset.mem_coe, hs_eq]
      · intro ω₁ _ ω₂ _ h
        simpa [T] using h
      · refine ⟨y - 1, ?_, by simp [T]⟩
        simp only [tFin, Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_preimage, T]
        rw [← Finset.mem_coe, hs_eq] at hy
        simpa using hy
    rw [Measure.map_apply hT_meas hs, ← ht_eq, ← hs_eq,
      Measure.smul_apply, Measure.smul_apply, smul_eq_mul, smul_eq_mul,
      Measure.count_apply_finset, Measure.count_apply_finset, hcard]
  have hT_iter : ∀ (i : ℕ) (ω : ZMod 300), T^[i] ω = ω + (i : ZMod 300) := by
    intro i
    induction i with
    | zero => intro ω; simp
    | succ i ih =>
      intro ω
      rw [Function.iterate_succ_apply', ih ω]
      simp [T, Nat.cast_succ, add_assoc]
  let f : ZMod 300 → ℝ := fun ω => if ω.val < 16 then 1 else 0
  have hf_int : Integrable f μ := Integrable.of_finite
  have hspec := hmet (ZMod 300) μ T hT_mp 16 (by decide) f hf_int ((2 : ℝ) / 3) (by norm_num)
  let S : Finset (ZMod 300) := (Finset.range 16).image (fun k : ℕ => (k : ZMod 300))
  have hS_card : S.card = 16 := by
    rw [Finset.card_image_of_injOn, Finset.card_range]
    intro k₁ hk₁ k₂ hk₂ h
    rw [Finset.coe_range, Set.mem_Iio] at hk₁ hk₂
    have hval := congrArg ZMod.val h
    rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at hval
    exact hval
  have hS_mem : ∀ ω : ZMod 300, ω ∈ S ↔ ω.val < 16 := by
    intro ω
    simp only [S, Finset.mem_image, Finset.mem_range]
    constructor
    · rintro ⟨k, hk, rfl⟩
      rw [ZMod.val_natCast_of_lt (by omega)]
      exact hk
    · intro hlt
      exact ⟨ω.val, hlt, ZMod.natCast_zmod_val ω⟩
  have hμS : μ (S : Set (ZMod 300)) = (16 : ENNReal) / 300 := by
    rw [Measure.smul_apply, smul_eq_mul, Measure.count_apply_finset, hS_card,
      Nat.cast_ofNat, mul_comm, div_eq_mul_inv]
  have hrhs_eq :
      (∫⁻ u in Set.Ioi (1 : ℝ), μ {ω | (2 : ℝ) / 3 * u / 2 < |f ω|}) =
        (32 : ENNReal) / 300 := by
    have hcongr :
        Set.EqOn (fun u : ℝ => μ {ω | (2 : ℝ) / 3 * u / 2 < |f ω|})
          ((Set.Ioo (1 : ℝ) 3).indicator fun _ => (16 : ENNReal) / 300) (Set.Ioi 1) := by
      intro u hu
      have hu1 : 1 < u := hu
      by_cases hu3 : u < 3
      · have hmem : u ∈ Set.Ioo (1 : ℝ) 3 := ⟨hu1, hu3⟩
        have hset : {ω : ZMod 300 | (2 : ℝ) / 3 * u / 2 < |f ω|} = (S : Set (ZMod 300)) := by
          ext ω
          simp only [Set.mem_ofPred_eq, Finset.mem_coe, hS_mem, f]
          split_ifs with hω
          · constructor
            · intro _; exact hω
            · intro _; rw [abs_one]; linarith
          · constructor
            · intro hlt; rw [abs_zero] at hlt; linarith
            · intro hω'; exact absurd hω' hω
        dsimp only
        rw [Set.indicator_of_mem hmem]
        simpa [hset] using hμS
      · have hmem : u ∉ Set.Ioo (1 : ℝ) 3 := fun h => hu3 h.2
        rw [Set.indicator_of_notMem hmem]
        have hempty : {ω : ZMod 300 | (2 : ℝ) / 3 * u / 2 < |f ω|} = ∅ := by
          ext ω
          simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_lt, f]
          split_ifs
          · rw [abs_one]; linarith
          · rw [abs_zero]; linarith
        dsimp only
        rw [hempty, measure_empty]
    rw [setLIntegral_congr_fun measurableSet_Ioi hcongr,
      lintegral_indicator measurableSet_Ioo,
      Measure.restrict_restrict measurableSet_Ioo,
      Set.inter_eq_left.mpr Set.Ioo_subset_Ioi_self,
      setLIntegral_const, Real.volume_Ioo]
    have h2 : ENNReal.ofReal ((3 : ℝ) - 1) = 2 := by norm_num
    rw [h2, ENNReal.div_eq_inv_mul, ENNReal.div_eq_inv_mul, mul_assoc]
    congr 1
    norm_num
  let J₁ : Finset ℕ := Finset.Ico 48 63
  let J₂ : Finset ℕ := Finset.Ico 112 125
  let J₃ : Finset ℕ := Finset.Ico 240 249
  let J : Finset ℕ := J₁ ∪ J₂ ∪ J₃
  have hd12 : Disjoint J₁ J₂ :=
    Finset.disjoint_left.mpr fun k hk1 hk2 => by
      simp only [J₁, J₂, Finset.mem_Ico] at hk1 hk2
      omega
  have hd123 : Disjoint (J₁ ∪ J₂) J₃ :=
    Finset.disjoint_left.mpr fun k hk12 hk3 => by
      simp only [J₁, J₂, J₃, Finset.mem_union, Finset.mem_Ico] at hk12 hk3
      omega
  have hJ_card : J.card = 37 := by
    simp only [J, Finset.card_union_of_disjoint hd123, Finset.card_union_of_disjoint hd12,
      J₁, J₂, J₃, Nat.card_Ico]
  let A : Finset (ZMod 300) := J.image (fun k : ℕ => ((300 - k : ℕ) : ZMod 300))
  have hJ_mem_bounds : ∀ k ∈ J, 48 ≤ k ∧ k ≤ 248 := by
    intro k hk
    simp only [J, J₁, J₂, J₃, Finset.mem_union, Finset.mem_Ico] at hk
    omega
  have hA_card : A.card = 37 := by
    rw [Finset.card_image_of_injOn, hJ_card]
    intro k₁ hk₁ k₂ hk₂ h
    have b₁ := hJ_mem_bounds k₁ hk₁
    have b₂ := hJ_mem_bounds k₂ hk₂
    have hval := congrArg ZMod.val h
    rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at hval
    omega
  have hf_nonneg : ∀ ω, 0 ≤ f ω := by
    intro ω
    dsimp [f]
    split_ifs <;> norm_num
  have hf_one_of_range : ∀ (k i : ℕ), k ≤ 248 → k ≤ i → i < k + 16 →
      f (T^[i] ((300 - k : ℕ) : ZMod 300)) = 1 := by
    intro k i hk hlo hhi
    rw [hT_iter i _, ← Nat.cast_add]
    have hval : (((300 - k + i : ℕ) : ZMod 300)).val < 16 := by
      have h300 : ((300 - k + i : ℕ) : ZMod 300) = ((i - k : ℕ) : ZMod 300) := by
        have heq : 300 - k + i = 300 + (i - k) := by omega
        rw [heq, Nat.cast_add, ZMod.natCast_self, zero_add]
      rw [h300, ZMod.val_natCast_of_lt (by omega)]
      omega
    dsimp [f]
    rw [if_pos hval]
  have hsub : (A : Set (ZMod 300)) ⊆
      {ω | ENNReal.ofReal ((2 : ℝ) / 3) < OMA.S_mo_308811.maxFun e 16 T f ω} := by
    intro ω hω
    simp only [Finset.mem_coe, A, Finset.mem_image] at hω
    obtain ⟨k, hk, rfl⟩ := hω
    have haux : ∀ (n a b : ℕ), 1 ≤ n →
        a = (2 * 16 - 1) * 2 ^ n → b = 2 * 16 * 2 ^ n →
        b - a = 2 ^ n →
        (∀ i ∈ Finset.Ico a b, f (T^[i] ((300 - k : ℕ) : ZMod 300)) = 1) →
        ENNReal.ofReal ((2 : ℝ) / 3) <
          OMA.S_mo_308811.maxFun e 16 T f ((300 - k : ℕ) : ZMod 300) := by
      intro n a b hn ha hb hlen hones
      have hsubIco : Finset.Ico a b ⊆
          Finset.Ico ((2 * 16 - 1) * 2 ^ n) (2 * 16 * 2 ^ n + e) := by
        rw [← ha, ← hb]
        exact Finset.Ico_subset_Ico_right (Nat.le_add_right b e)
      have hsum_ge : ((2 ^ n : ℕ) : ℝ) ≤
          ∑ i ∈ Finset.Ico ((2 * 16 - 1) * 2 ^ n) (2 * 16 * 2 ^ n + e),
            f (T^[i] ((300 - k : ℕ) : ZMod 300)) := by
        calc
          ((2 ^ n : ℕ) : ℝ) = ((Finset.Ico a b).card : ℝ) := by
            rw [Nat.card_Ico, hlen]
          _ = ∑ _i ∈ Finset.Ico a b, (1 : ℝ) := by simp
          _ = ∑ i ∈ Finset.Ico a b, f (T^[i] ((300 - k : ℕ) : ZMod 300)) := by
            refine Finset.sum_congr rfl fun i hi => (hones i hi).symm
          _ ≤ ∑ i ∈ Finset.Ico ((2 * 16 - 1) * 2 ^ n) (2 * 16 * 2 ^ n + e),
              f (T^[i] ((300 - k : ℕ) : ZMod 300)) :=
            Finset.sum_le_sum_of_subset_of_nonneg hsubIco (fun i _ _ => hf_nonneg _)
      have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
      have hdiv_ge : (1 : ℝ) ≤
          |∑ i ∈ Finset.Ico ((2 * 16 - 1) * 2 ^ n) (2 * 16 * 2 ^ n + e),
            f (T^[i] ((300 - k : ℕ) : ZMod 300))| / (2 : ℝ) ^ n := by
        have hpos_sum : 0 ≤
            ∑ i ∈ Finset.Ico ((2 * 16 - 1) * 2 ^ n) (2 * 16 * 2 ^ n + e),
              f (T^[i] ((300 - k : ℕ) : ZMod 300)) :=
          le_trans (by positivity) hsum_ge
        rw [abs_of_nonneg hpos_sum, one_le_div hpow_pos]
        simpa using hsum_ge
      have hlt1 : ENNReal.ofReal ((2 : ℝ) / 3) < 1 := by
        rw [← ENNReal.ofReal_one]
        exact ENNReal.ofReal_lt_ofReal_iff one_pos |>.mpr (by norm_num)
      have hterm :
          (1 : ENNReal) ≤ ENNReal.ofReal
            (|∑ i ∈ Finset.Ico ((2 * 16 - 1) * 2 ^ n) (2 * 16 * 2 ^ n + e),
              f (T^[i] ((300 - k : ℕ) : ZMod 300))| / (2 : ℝ) ^ n) := by
        rw [← ENNReal.ofReal_one]
        exact ENNReal.ofReal_le_ofReal hdiv_ge
      refine lt_of_lt_of_le hlt1 (le_trans hterm ?_)
      exact le_iSup₂_of_le n hn le_rfl
    simp only [J, J₁, J₂, J₃, Finset.mem_union, Finset.mem_Ico] at hk
    rcases hk with (⟨h1, h2⟩ | ⟨h1, h2⟩) | ⟨h1, h2⟩
    · refine haux 1 62 64 (by decide) rfl rfl rfl ?_
      intro i hi
      rw [Finset.mem_Ico] at hi
      exact hf_one_of_range k i (by omega) (by omega) (by omega)
    · refine haux 2 124 128 (by decide) rfl rfl rfl ?_
      intro i hi
      rw [Finset.mem_Ico] at hi
      exact hf_one_of_range k i (by omega) (by omega) (by omega)
    · refine haux 3 248 256 (by decide) rfl rfl rfl ?_
      intro i hi
      rw [Finset.mem_Ico] at hi
      exact hf_one_of_range k i (by omega) (by omega) (by omega)
  have hlhs_ge : (37 : ENNReal) / 300 ≤
      μ {ω | ENNReal.ofReal ((2 : ℝ) / 3) < OMA.S_mo_308811.maxFun e 16 T f ω} := by
    have hμA : μ (A : Set (ZMod 300)) = (37 : ENNReal) / 300 := by
      rw [Measure.smul_apply, smul_eq_mul, Measure.count_apply_finset, hA_card,
        Nat.cast_ofNat, mul_comm, div_eq_mul_inv]
    rw [← hμA]
    exact measure_mono hsub
  have hcontra : (37 : ENNReal) / 300 ≤ (32 : ENNReal) / 300 :=
    hlhs_ge.trans (hrhs_eq ▸ hspec)
  have hcontra300 : (37 : ENNReal) / 300 * 300 ≤ (32 : ENNReal) / 300 * 300 :=
    mul_le_mul_of_nonneg_right hcontra zero_le
  rw [ENNReal.div_mul_cancel (by norm_num) (by norm_num),
    ENNReal.div_mul_cancel (by norm_num) (by norm_num)] at hcontra300
  norm_num at hcontra300

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_308811.main) := by
  rintro (h1 | h0)
  · exact not_met 1 h1
  · exact not_met 0 h0
