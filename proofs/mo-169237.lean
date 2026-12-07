import OMAStatements.S_mo_169237

open OMA.S_mo_169237

/-! A convex function with a corner at every rational of `[0,1]`: `phi x = ∑ 2^-k |x - r k|`. -/

private noncomputable def rr (k : ℕ) : ℝ := max 0 (min 1 ((Denumerable.ofNat ℚ k : ℚ) : ℝ))

private noncomputable def ww (k : ℕ) : ℝ := (1 / 2 : ℝ) ^ k

private noncomputable def phi (x : ℝ) : ℝ := ∑' k, ww k * |x - rr k|

private lemma rr_mem (k : ℕ) : 0 ≤ rr k ∧ rr k ≤ 1 := by
  unfold rr
  exact ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

private lemma ww_pos (k : ℕ) : 0 < ww k := by
  unfold ww
  positivity

private lemma summ_ww : Summable ww := by
  unfold ww
  exact summable_geometric_two

private lemma tsum_ww : ∑' k, ww k = 2 := by
  unfold ww
  exact tsum_geometric_two

private lemma summ (x : ℝ) : Summable (fun k => ww k * |x - rr k|) := by
  refine Summable.of_nonneg_of_le (fun k => mul_nonneg (ww_pos k).le (abs_nonneg _))
    (fun k => ?_) (summ_ww.mul_right (|x| + 1))
  have h1 := rr_mem k
  have h2 : |x - rr k| ≤ |x| + 1 :=
    abs_le.2 ⟨by linarith [neg_abs_le x, h1.2], by linarith [le_abs_self x, h1.1]⟩
  exact mul_le_mul_of_nonneg_left h2 (ww_pos k).le

private lemma phi_nonneg (x : ℝ) : 0 ≤ phi x :=
  tsum_nonneg (fun k => mul_nonneg (ww_pos k).le (abs_nonneg _))

private lemma phi_le (x : ℝ) (h0 : 0 ≤ x) (h1 : x ≤ 1) : phi x ≤ 2 := by
  rw [← tsum_ww]
  refine Summable.tsum_le_tsum (fun k => ?_) (summ x) summ_ww
  have h := rr_mem k
  have h2 : |x - rr k| ≤ 1 := abs_le.2 ⟨by linarith, by linarith⟩
  calc ww k * |x - rr k| ≤ ww k * 1 := mul_le_mul_of_nonneg_left h2 (ww_pos k).le
    _ = ww k := mul_one _

private lemma phi_lip (x y : ℝ) : |phi x - phi y| ≤ 2 * |x - y| := by
  have hs := (summ x).sub (summ y)
  have hb : Summable (fun k => ww k * |x - y|) := summ_ww.mul_right _
  have heq : phi x - phi y = ∑' k, (ww k * |x - rr k| - ww k * |y - rr k|) :=
    (Summable.tsum_sub (summ x) (summ y)).symm
  have hterm : ∀ k, abs (ww k * |x - rr k| - ww k * |y - rr k|) ≤ ww k * |x - y| := by
    intro k
    rw [← mul_sub, abs_mul, abs_of_pos (ww_pos k)]
    have := abs_abs_sub_abs_le_abs_sub (x - rr k) (y - rr k)
    rw [sub_sub_sub_cancel_right] at this
    exact mul_le_mul_of_nonneg_left this (ww_pos k).le
  have hsum : ∑' k, ww k * |x - y| = 2 * |x - y| := by
    rw [tsum_mul_right, tsum_ww]
  rw [heq, abs_le]
  constructor
  · have := Summable.tsum_le_tsum (fun k => (abs_le.1 (hterm k)).1) hb.neg hs
    rw [tsum_neg, hsum] at this
    linarith
  · have := Summable.tsum_le_tsum (fun k => (abs_le.1 (hterm k)).2) hs hb
    rw [hsum] at this
    linarith

private lemma phi_cont : Continuous phi := by
  have : LipschitzWith 2 phi := LipschitzWith.of_dist_le_mul (fun x y => by
    rw [Real.dist_eq, Real.dist_eq]
    push_cast
    exact phi_lip x y)
  exact this.continuous

private lemma phi_convex (x y a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    phi (a * x + b * y) ≤ a * phi x + b * phi y := by
  unfold phi
  rw [← tsum_mul_left, ← tsum_mul_left,
    ← Summable.tsum_add ((summ x).mul_left a) ((summ y).mul_left b)]
  refine Summable.tsum_le_tsum (fun k => ?_) (summ _)
    (((summ x).mul_left a).add ((summ y).mul_left b))
  have h1 : a * x + b * y - rr k = a * (x - rr k) + b * (y - rr k) := by
    have hb' : b = 1 - a := by linarith
    subst hb'
    ring
  have h2 : |a * x + b * y - rr k| ≤ a * |x - rr k| + b * |y - rr k| := by
    rw [h1]
    calc |a * (x - rr k) + b * (y - rr k)| ≤ |a * (x - rr k)| + |b * (y - rr k)| := abs_add_le _ _
      _ = a * |x - rr k| + b * |y - rr k| := by
        rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
  have hw := ww_pos k
  calc ww k * |a * x + b * y - rr k| ≤ ww k * (a * |x - rr k| + b * |y - rr k|) :=
        mul_le_mul_of_nonneg_left h2 hw.le
    _ = a * (ww k * |x - rr k|) + b * (ww k * |y - rr k|) := by ring

private lemma rr_encode (c : ℚ) (n : ℕ) (hn : Denumerable.ofNat ℚ n = c) (h0 : 0 ≤ (c : ℝ))
    (h1 : (c : ℝ) ≤ 1) : rr n = c := by
  unfold rr
  rw [hn, min_eq_right h1, max_eq_right h0]

private lemma phi_kink (c : ℚ) (n : ℕ) (hn : Denumerable.ofNat ℚ n = c) (h0 : 0 ≤ (c : ℝ))
    (h1 : (c : ℝ) ≤ 1) (h : ℝ) :
    2 * ww n * |h| ≤ phi (c + h) + phi (c - h) - 2 * phi c := by
  have hs := ((summ ((c : ℝ) + h)).add (summ ((c : ℝ) - h))).sub ((summ (c : ℝ)).mul_left 2)
  have heq : phi (c + h) + phi (c - h) - 2 * phi c =
      ∑' k, (ww k * |(c : ℝ) + h - rr k| + ww k * |(c : ℝ) - h - rr k|
        - 2 * (ww k * |(c : ℝ) - rr k|)) := by
    unfold phi
    rw [Summable.tsum_sub ((summ ((c : ℝ) + h)).add (summ ((c : ℝ) - h))) ((summ (c : ℝ)).mul_left 2),
      Summable.tsum_add (summ _) (summ _), tsum_mul_left]
  rw [heq]
  have hnn : ∀ k, 0 ≤ ww k * |(c : ℝ) + h - rr k| + ww k * |(c : ℝ) - h - rr k|
      - 2 * (ww k * |(c : ℝ) - rr k|) := by
    intro k
    have h2 : 2 * |(c : ℝ) - rr k| ≤ |(c : ℝ) + h - rr k| + |(c : ℝ) - h - rr k| := by
      have h3 := abs_add_le ((c : ℝ) + h - rr k) ((c : ℝ) - h - rr k)
      have e : (c : ℝ) + h - rr k + ((c : ℝ) - h - rr k) = 2 * ((c : ℝ) - rr k) := by ring
      rw [e, abs_mul, abs_two] at h3
      linarith
    nlinarith [ww_pos k]
  have hk := Summable.le_tsum hs n (fun j _ => hnn j)
  have e1 : (c : ℝ) + h - c = h := by ring
  have e2 : (c : ℝ) - h - c = -h := by ring
  rw [rr_encode c n hn h0 h1, e1, e2, sub_self, abs_neg, abs_zero] at hk
  linarith

/-! The convex set: the open region above the graph of `phi` over `(0,1)`, below height 10. -/

private noncomputable def P (x : ℝ) : Fin 2 → ℝ := ![x, phi x]

private lemma P0 (x : ℝ) : P x 0 = x := by simp [P]

private lemma P1 (x : ℝ) : P x 1 = phi x := by simp [P]

private lemma P_cont : Continuous P := by
  apply continuous_pi
  intro j
  fin_cases j
  · simpa [P] using continuous_id'
  · simpa [P] using phi_cont

private lemma normP (y z : ℝ) : ‖P y - P z‖ ≤ 2 * |y - z| := by
  rw [pi_norm_le_iff_of_nonneg (by positivity), Fin.forall_fin_two]
  refine ⟨?_, ?_⟩
  · rw [Pi.sub_apply, P0, P0, Real.norm_eq_abs]
    linarith [abs_nonneg (y - z)]
  · rw [Pi.sub_apply, P1, P1, Real.norm_eq_abs]
    exact phi_lip y z

private noncomputable def U : Set (Fin 2 → ℝ) :=
  {p | 0 < p 0 ∧ p 0 < 1 ∧ phi (p 0) < p 1 ∧ p 1 < 10}

private lemma mem_U (p : Fin 2 → ℝ) :
    p ∈ U ↔ (0 < p 0 ∧ p 0 < 1 ∧ phi (p 0) < p 1 ∧ p 1 < 10) := Iff.rfl

private lemma U_open : IsOpen U := by
  have h : U = {p : Fin 2 → ℝ | 0 < p 0} ∩ ({p | p 0 < 1} ∩
      ({p | phi (p 0) < p 1} ∩ {p | p 1 < 10})) := by
    ext p
    exact Iff.rfl
  have hc : Continuous (fun p : Fin 2 → ℝ => phi (p 0)) := phi_cont.comp (continuous_apply 0)
  rw [h]
  exact (isOpen_lt continuous_const (continuous_apply 0)).inter
    ((isOpen_lt (continuous_apply 0) continuous_const).inter
      ((isOpen_lt hc (continuous_apply 1)).inter (isOpen_lt (continuous_apply 1) continuous_const)))

private lemma conv_lt (a b u v s t : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1)
    (hu : u < s) (hv : v < t) : a * u + b * v < a * s + b * t := by
  rcases ha.eq_or_lt with h | h
  · subst h
    have hb1 : b = 1 := by linarith
    subst hb1
    linarith
  · nlinarith [mul_lt_mul_of_pos_left hu h, mul_le_mul_of_nonneg_left hv.le hb]

private lemma U_convex : Convex ℝ U := by
  intro p hp q hq a b ha hb hab
  rw [mem_U] at hp hq ⊢
  obtain ⟨hp1, hp2, hp3, hp4⟩ := hp
  obtain ⟨hq1, hq2, hq3, hq4⟩ := hq
  have e0 : (a • p + b • q) 0 = a * p 0 + b * q 0 := by simp
  have e1 : (a • p + b • q) 1 = a * p 1 + b * q 1 := by simp
  rw [e0, e1]
  refine ⟨?_, ?_, ?_, ?_⟩
  · have := conv_lt a b 0 0 (p 0) (q 0) ha hb hab hp1 hq1
    linarith
  · have := conv_lt a b (p 0) (q 0) 1 1 ha hb hab hp2 hq2
    linarith
  · have h1 := phi_convex (p 0) (q 0) a b ha hb hab
    have h2 := conv_lt a b _ _ _ _ ha hb hab hp3 hq3
    linarith
  · have := conv_lt a b (p 1) (q 1) 10 10 ha hb hab hp4 hq4
    linarith

private lemma U_bdd : Bornology.IsBounded U := by
  apply (Metric.isBounded_closedBall (x := (0 : Fin 2 → ℝ)) (r := 10)).subset
  intro p hp
  rw [mem_U] at hp
  obtain ⟨h1, h2, h3, h4⟩ := hp
  have h5 := phi_nonneg (p 0)
  rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg (by norm_num), Fin.forall_fin_two]
  refine ⟨?_, ?_⟩ <;> rw [Real.norm_eq_abs, abs_le] <;> constructor <;> linarith

private lemma P_frontier (x : ℝ) (h0 : 0 < x) (h1 : x < 1) : P x ∈ frontier U := by
  rw [U_open.frontier_eq]
  refine ⟨?_, ?_⟩
  · rw [Metric.mem_closure_iff]
    intro ε hε
    have hle := phi_le x h0.le h1.le
    have hm1 : min (ε / 2) 1 ≤ 1 := min_le_right _ _
    have hm2 : min (ε / 2) 1 ≤ ε / 2 := min_le_left _ _
    have hm0 : 0 < min (ε / 2) 1 := lt_min (by linarith) (by norm_num)
    refine ⟨![x, phi x + min (ε / 2) 1], (mem_U _).2 ⟨?_, ?_, ?_, ?_⟩, ?_⟩
    · simpa using h0
    · simpa using h1
    · simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      linarith
    · simp only [Matrix.cons_val_one, Matrix.cons_val_zero]
      linarith
    · rw [dist_pi_lt_iff hε, Fin.forall_fin_two]
      refine ⟨?_, ?_⟩
      · rw [P0]
        simp only [Matrix.cons_val_zero, dist_self]
        exact hε
      · rw [P1]
        simp only [Matrix.cons_val_one, Matrix.cons_val_zero, Real.dist_eq]
        rw [show phi x - (phi x + min (ε / 2) 1) = -min (ε / 2) 1 by ring, abs_neg,
          abs_of_pos hm0]
        linarith
  · intro hU
    rw [mem_U, P0, P1] at hU
    exact lt_irrefl _ hU.2.2.1

/-! Baire bookkeeping. -/

private def ctr (c : Fin 2 → ℚ) : Fin 2 → ℝ := fun j => (c j : ℝ)

private abbrev Good (M : ℕ → Set (Fin 2 → ℝ)) (i : ℕ) (c : Fin 2 → ℚ) (ρ : ℚ) : Prop :=
  ∃ (V : Set (Fin 2 → ℝ)) (g : (Fin 2 → ℝ) → ℝ), IsOpen V ∧ ContDiffOn ℝ 1 g V ∧
    (∀ z ∈ V, fderiv ℝ g z ≠ 0) ∧ (∀ z ∈ V, z ∈ M i ↔ g z = 0) ∧
    Metric.closedBall (ctr c) (ρ : ℝ) ⊆ V

private abbrev FF (M : ℕ → Set (Fin 2 → ℝ)) (idx : ℕ × (Fin 2 → ℚ) × ℚ) :
    Set (Set.Icc (1 / 4 : ℝ) (3 / 4)) :=
  {x | Good M idx.1 idx.2.1 idx.2.2 ∧ P x.1 ∈ M idx.1 ∧
    P x.1 ∈ Metric.closedBall (ctr idx.2.1) (idx.2.2 : ℝ)}

private lemma FF_closed (M : ℕ → Set (Fin 2 → ℝ)) (idx : ℕ × (Fin 2 → ℚ) × ℚ) :
    IsClosed (FF M idx) := by
  obtain ⟨i, c, ρ⟩ := idx
  by_cases hG : Good M i c ρ
  · have hG' := hG
    obtain ⟨V, g, hV, hg, hfd, hiff, hcb⟩ := hG'
    have heq : FF M (i, c, ρ) =
        {x : Set.Icc (1 / 4 : ℝ) (3 / 4) | P x.1 ∈ Metric.closedBall (ctr c) (ρ : ℝ)} ∩
          (fun x : Set.Icc (1 / 4 : ℝ) (3 / 4) => g (P x.1)) ⁻¹' {0} := by
      ext x
      simp only [FF, Set.mem_setOf_eq, Set.mem_inter_iff, Set.mem_preimage,
        Set.mem_singleton_iff]
      constructor
      · rintro ⟨-, hm, hb⟩
        exact ⟨hb, (hiff _ (hcb hb)).1 hm⟩
      · rintro ⟨hb, hz⟩
        exact ⟨hG, (hiff _ (hcb hb)).2 hz, hb⟩
    rw [heq]
    have hPc : Continuous (fun x : Set.Icc (1 / 4 : ℝ) (3 / 4) => P x.1) :=
      P_cont.comp continuous_subtype_val
    have hcl : IsClosed
        {x : Set.Icc (1 / 4 : ℝ) (3 / 4) | P x.1 ∈ Metric.closedBall (ctr c) (ρ : ℝ)} :=
      Metric.isClosed_closedBall.preimage hPc
    refine ContinuousOn.preimage_isClosed_of_isClosed ?_ hcl isClosed_singleton
    exact (hg.continuousOn.mono hcb).comp hPc.continuousOn (fun x hx => hx)
  · have h : FF M (i, c, ρ) = ∅ := by
      ext x
      simp only [FF, Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
      exact fun h => hG h.1
    rw [h]
    exact isClosed_empty

theorem OMA.solution : type_of% @OMA.S_mo_169237.main := by
  intro H
  obtain ⟨M, hM, hcov⟩ := H 2 U U_open U_bdd U_convex
  have hcovX : ⋃ idx, FF M idx = Set.univ := by
    apply Set.eq_univ_of_forall
    intro x
    have hx0 : 0 < x.1 := by linarith [x.2.1]
    have hx1 : x.1 < 1 := by linarith [x.2.2]
    obtain ⟨i, hi⟩ := Set.mem_iUnion.1 (hcov (P_frontier x.1 hx0 hx1))
    obtain ⟨V, g, hV, hpV, hg, hfd, hiff⟩ := hM i (P x.1) hi
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hV (P x.1) hpV
    have hq : ∀ j : Fin 2, ∃ q : ℚ, |P x.1 j - q| < ε / 4 := by
      intro j
      obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show P x.1 j - ε / 4 < P x.1 j + ε / 4 by linarith)
      exact ⟨q, abs_lt.2 ⟨by linarith, by linarith⟩⟩
    choose c hc using hq
    obtain ⟨ρ, hρ1, hρ2⟩ := exists_rat_btwn (show ε / 4 < ε / 2 by linarith)
    have hdist : dist (P x.1) (ctr c) < ε / 4 := by
      rw [dist_pi_lt_iff (by linarith)]
      intro j
      rw [Real.dist_eq]
      exact hc j
    have hcb : Metric.closedBall (ctr c) (ρ : ℝ) ⊆ V := by
      intro z hz
      apply hball
      rw [Metric.mem_ball]
      rw [Metric.mem_closedBall] at hz
      calc dist z (P x.1) ≤ dist z (ctr c) + dist (ctr c) (P x.1) := dist_triangle _ _ _
        _ < ε := by rw [dist_comm (ctr c)]; linarith
    refine Set.mem_iUnion.2 ⟨(i, c, ρ), ?_⟩
    refine ⟨⟨V, g, hV, hg, hfd, hiff, hcb⟩, hi, ?_⟩
    rw [Metric.mem_closedBall]
    linarith
  haveI : Nonempty (Set.Icc (1 / 4 : ℝ) (3 / 4)) := ⟨⟨1 / 2, by norm_num, by norm_num⟩⟩
  obtain ⟨⟨i, c, ρ⟩, x0, hx0⟩ :=
    nonempty_interior_of_iUnion_of_closed (FF_closed M) hcovX
  have hx0F : x0 ∈ FF M (i, c, ρ) := interior_subset hx0
  obtain ⟨⟨V, g, hV, hg, hfd, hiff, hcb⟩, -, -⟩ := hx0F
  rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff] at hx0
  obtain ⟨ε, hε, hballF⟩ := hx0
  have hx0a := x0.2.1
  have hx0b := x0.2.2
  obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show max (1 / 4 : ℝ) (x0.1 - ε) < min (3 / 4) (x0.1 + ε) by
    simp only [max_lt_iff, lt_min_iff]
    refine ⟨⟨by norm_num, by linarith⟩, by linarith, by linarith⟩)
  have hqa : (1 / 4 : ℝ) < q := lt_of_le_of_lt (le_max_left _ _) hq1
  have hqb : (q : ℝ) < 3 / 4 := lt_of_lt_of_le hq2 (min_le_left _ _)
  have hqc : x0.1 - ε < q := lt_of_le_of_lt (le_max_right _ _) hq1
  have hqd : (q : ℝ) < x0.1 + ε := lt_of_lt_of_le hq2 (min_le_right _ _)
  obtain ⟨η, hηdef⟩ : ∃ η : ℝ, η = min (min ((q : ℝ) - 1 / 4) (3 / 4 - q)) (ε - |(q : ℝ) - x0.1|) :=
    ⟨_, rfl⟩
  have hη : 0 < η := by
    rw [hηdef]
    refine lt_min (lt_min (by linarith) (by linarith)) ?_
    rw [sub_pos, abs_lt]
    constructor <;> linarith
  have hzero : ∀ y : ℝ, |y - q| < η → P y ∈ V ∧ g (P y) = 0 := by
    intro y hy
    have hy1 : |y - q| < (q : ℝ) - 1 / 4 := lt_of_lt_of_le hy
      (by rw [hηdef]; exact le_trans (min_le_left _ _) (min_le_left _ _))
    have hy2 : |y - q| < 3 / 4 - (q : ℝ) := lt_of_lt_of_le hy
      (by rw [hηdef]; exact le_trans (min_le_left _ _) (min_le_right _ _))
    have hy3 : |y - q| < ε - |(q : ℝ) - x0.1| := lt_of_lt_of_le hy
      (by rw [hηdef]; exact min_le_right _ _)
    have hy4 := abs_sub_le y q x0.1
    rw [abs_lt] at hy1 hy2
    have hyX : y ∈ Set.Icc (1 / 4 : ℝ) (3 / 4) := ⟨by linarith, by linarith⟩
    have hyb : (⟨y, hyX⟩ : Set.Icc (1 / 4 : ℝ) (3 / 4)) ∈ Metric.ball x0 ε := by
      rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq]
      linarith
    obtain ⟨-, hm, hb⟩ := hballF hyb
    exact ⟨hcb hb, (hiff _ (hcb hb)).1 hm⟩
  have hq01a : (0 : ℝ) ≤ q := by linarith
  have hq01b : (q : ℝ) ≤ 1 := by linarith
  have hqq : |(q : ℝ) - q| < η := by rw [sub_self, abs_zero]; exact hη
  have hpV : P q ∈ V := (hzero q hqq).1
  have hp0 : g (P q) = 0 := (hzero q hqq).2
  have hdiffAt : DifferentiableAt ℝ g (P q) :=
    (hg.contDiffAt (hV.mem_nhds hpV)).differentiableAt (by simp)
  have hL0 : fderiv ℝ g (P q) ≠ 0 := hfd _ hpV
  have hfd' : HasFDerivAt g (fderiv ℝ g (P q)) (P q) := hdiffAt.hasFDerivAt
  have hlo := hfd'.isLittleO
  set L := fderiv ℝ g (P q) with hLdef
  -- the estimate from the derivative
  have hest : ∀ ε' : ℝ, 0 < ε' → ∃ δ : ℝ, 0 < δ ∧ ∀ h : ℝ, 0 < h → h < δ →
      |L (P (q + h) - P q)| ≤ ε' * (2 * h) ∧ |L (P (q - h) - P q)| ≤ ε' * (2 * h) := by
    intro ε' hε'
    obtain ⟨δ1, hδ1, hb⟩ := Metric.eventually_nhds_iff.1 (hlo.def hε')
    refine ⟨min η (δ1 / 2), lt_min hη (by linarith), fun h hh0 hhδ => ?_⟩
    have hhη : h < η := lt_of_lt_of_le hhδ (min_le_left _ _)
    have hhδ1 : h < δ1 / 2 := lt_of_lt_of_le hhδ (min_le_right _ _)
    constructor
    · have e : (q : ℝ) + h - q = h := by ring
      have hz := (hzero (q + h) (by rw [e, abs_of_pos hh0]; exact hhη)).2
      have hn := normP (q + h) q
      rw [e, abs_of_pos hh0] at hn
      have hd : dist (P (q + h)) (P q) < δ1 := by rw [dist_eq_norm]; linarith
      have h1 : ‖g (P (q + h)) - g (P q) - L (P (q + h) - P q)‖ ≤ ε' * ‖P (q + h) - P q‖ :=
        hb hd
      rw [hz, hp0, sub_self, zero_sub, norm_neg, Real.norm_eq_abs] at h1
      exact le_trans h1 (mul_le_mul_of_nonneg_left hn hε'.le)
    · have e : (q : ℝ) - h - q = -h := by ring
      have hz := (hzero (q - h) (by rw [e, abs_neg, abs_of_pos hh0]; exact hhη)).2
      have hn := normP (q - h) q
      rw [e, abs_neg, abs_of_pos hh0] at hn
      have hd : dist (P (q - h)) (P q) < δ1 := by rw [dist_eq_norm]; linarith
      have h1 : ‖g (P (q - h)) - g (P q) - L (P (q - h) - P q)‖ ≤ ε' * ‖P (q - h) - P q‖ :=
        hb hd
      rw [hz, hp0, sub_self, zero_sub, norm_neg, Real.norm_eq_abs] at h1
      exact le_trans h1 (mul_le_mul_of_nonneg_left hn hε'.le)
  -- coordinates of L
  have hdec : ∀ v : Fin 2 → ℝ, L v = v 0 * L (Pi.single 0 1) + v 1 * L (Pi.single 1 1) := by
    intro v
    have hv : v = v 0 • (Pi.single 0 1 : Fin 2 → ℝ) + v 1 • (Pi.single 1 1 : Fin 2 → ℝ) := by
      ext j
      fin_cases j <;> simp
    conv_lhs => rw [hv]
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  have hvp : ∀ h : ℝ, L (P (q + h) - P q) =
      h * L (Pi.single 0 1) + (phi (q + h) - phi q) * L (Pi.single 1 1) := by
    intro h
    rw [hdec, Pi.sub_apply, Pi.sub_apply, P0, P0, P1, P1]
    ring
  have hvm : ∀ h : ℝ, L (P (q - h) - P q) =
      -h * L (Pi.single 0 1) + (phi (q - h) - phi q) * L (Pi.single 1 1) := by
    intro h
    rw [hdec, Pi.sub_apply, Pi.sub_apply, P0, P0, P1, P1]
    ring
  obtain ⟨nq, hnq⟩ : ∃ n, Denumerable.ofNat ℚ n = q := ⟨_, Denumerable.ofNat_encode q⟩
  have hK0 : 0 < 2 * ww nq := by linarith [ww_pos nq]
  -- the second coordinate vanishes
  have hβ : L (Pi.single 1 1) = 0 := by
    by_contra hβ
    have hB : 0 < |L (Pi.single 1 1)| := abs_pos.2 hβ
    obtain ⟨δ, hδ, hδb⟩ := hest (|L (Pi.single 1 1)| * (2 * ww nq) / 8)
      (by positivity)
    have hh : 0 < δ / 2 := by linarith
    obtain ⟨hA1, hA2⟩ := hδb (δ / 2) hh (by linarith)
    have hk := phi_kink q nq hnq hq01a hq01b (δ / 2)
    rw [abs_of_pos hh] at hk
    have hsum : L (P (q + δ / 2) - P q) + L (P (q - δ / 2) - P q) =
        (phi (q + δ / 2) + phi (q - δ / 2) - 2 * phi q) * L (Pi.single 1 1) := by
      rw [hvp, hvm]
      ring
    have hab := abs_add_le (L (P (q + δ / 2) - P q)) (L (P (q - δ / 2) - P q))
    rw [hsum, abs_mul, abs_of_pos (lt_of_lt_of_le (by positivity) hk)] at hab
    have hlow := mul_le_mul_of_nonneg_right hk hB.le
    have hpos : 0 < 2 * ww nq * (δ / 2) * |L (Pi.single 1 1)| := mul_pos (mul_pos hK0 hh) hB
    linarith
  -- then the first coordinate vanishes
  have hα : L (Pi.single 0 1) = 0 := by
    by_contra hα
    have hA : 0 < |L (Pi.single 0 1)| := abs_pos.2 hα
    obtain ⟨δ, hδ, hδb⟩ := hest (|L (Pi.single 0 1)| / 4) (by positivity)
    have hh : 0 < δ / 2 := by linarith
    obtain ⟨hA1, -⟩ := hδb (δ / 2) hh (by linarith)
    rw [hvp, hβ, mul_zero, add_zero, abs_mul, abs_of_pos hh] at hA1
    nlinarith
  apply hL0
  ext v
  rw [hdec, hα, hβ]
  simp
