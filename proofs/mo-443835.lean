import OMAStatements.S_mo_443835

open OMA.S_mo_443835

private lemma weight_nonneg {n : ℕ} (x : Fin n → ℝ) : 0 ≤ weight x :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

private lemma weight_pos {n : ℕ} {x : Fin n → ℝ} (hx : x ≠ 0) : 0 < weight x := by
  have hex : ∃ i : Fin n, x i ≠ 0 := by
    by_contra h
    push Not at h
    exact hx (funext h)
  rcases hex with ⟨i, hi⟩
  have h1 : 0 < x i ^ 2 := sq_pos_of_ne_zero hi
  have h2 : x i ^ 2 ≤ weight x :=
    Finset.single_le_sum (fun j _ => sq_nonneg (x j)) (Finset.mem_univ i)
  linarith

private lemma weight_le_mul_norm_sq {n : ℕ} (x : Fin n → ℝ) :
    weight x ≤ (n : ℝ) * ‖x‖ ^ 2 := by
  unfold weight
  calc ∑ i : Fin n, x i ^ 2
      ≤ ∑ _i : Fin n, ‖x‖ ^ 2 := by
        refine Finset.sum_le_sum fun i _ => ?_
        have h1 : |x i| ≤ ‖x‖ := by
          simpa [Real.norm_eq_abs] using norm_le_pi_norm x i
        nlinarith [sq_abs (x i), abs_nonneg (x i), norm_nonneg x]
    _ = (n : ℝ) * ‖x‖ ^ 2 := by simp

private lemma continuous_weight {n : ℕ} : Continuous (@weight n) := by
  unfold weight
  exact continuous_finsetSum _ fun i _ => (continuous_apply i).pow 2

private lemma hasDerivAt_coordLine_weight {n : ℕ} (x : Fin n → ℝ) (i : Fin n) (t : ℝ) :
    HasDerivAt (coordLine weight x i) (2 * t) t := by
  have heq : coordLine weight x i =
      fun s => s ^ 2 + ∑ j ∈ Finset.univ.erase i, x j ^ 2 := by
    ext s
    unfold coordLine weight
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    simp only [Function.update_self]
    congr 1
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  rw [heq]
  have h1 : HasDerivAt (fun s : ℝ => s ^ 2) (2 * t) t := by
    simpa using hasDerivAt_pow 2 t
  simpa using h1.add_const (∑ j ∈ Finset.univ.erase i, x j ^ 2)

private noncomputable def barrier {n : ℕ} (x : Fin n → ℝ) : ℝ :=
  (weight x) ^ (-(1 / 4 : ℝ))

private lemma hasDerivAt_coordLine_barrier {n : ℕ} (x : Fin n → ℝ) (i : Fin n) (t : ℝ)
    (ht : Function.update x i t ≠ 0) :
    HasDerivAt (coordLine barrier x i)
      (-(1 / 2 : ℝ) * (weight (Function.update x i t)) ^ (-(5 / 4 : ℝ)) * t) t := by
  have hw_pos : 0 < coordLine weight x i t := weight_pos ht
  have hw := hasDerivAt_coordLine_weight x i t
  have hpow := hw.rpow_const (p := -(1 / 4 : ℝ)) (Or.inl hw_pos.ne')
  change HasDerivAt (fun y => (coordLine weight x i y) ^ (-(1 / 4 : ℝ))) _ t
  convert hpow using 1
  unfold coordLine
  rw [show (-(1 / 4 : ℝ)) - 1 = -(5 / 4 : ℝ) by norm_num]
  ring

private lemma flux_barrier_eq {n : ℕ} {x : Fin n → ℝ} (hx : x ≠ 0) (i : Fin n) :
    flux barrier i x = -(1 / 2 : ℝ) * (weight x) ^ (-(1 / 4 : ℝ)) * x i := by
  unfold flux
  have hupd : Function.update x i (x i) = x := Function.update_eq_self i x
  have hderiv := hasDerivAt_coordLine_barrier x i (x i) (by rwa [hupd])
  rw [hderiv.deriv, hupd]
  have hw_pos : 0 < weight x := weight_pos hx
  have h1 : weight x * (weight x) ^ (-(5 / 4 : ℝ)) = (weight x) ^ (-(1 / 4 : ℝ)) := by
    calc weight x * (weight x) ^ (-(5 / 4 : ℝ))
        = (weight x) ^ (1 : ℝ) * (weight x) ^ (-(5 / 4 : ℝ)) := by rw [Real.rpow_one]
      _ = (weight x) ^ ((1 : ℝ) + (-(5 / 4 : ℝ))) := (Real.rpow_add hw_pos _ _).symm
      _ = (weight x) ^ (-(1 / 4 : ℝ)) := by congr 1; norm_num
  calc weight x * (-(1 / 2 : ℝ) * (weight x) ^ (-(5 / 4 : ℝ)) * x i)
      = -(1 / 2 : ℝ) * (weight x * (weight x) ^ (-(5 / 4 : ℝ))) * x i := by ring
    _ = -(1 / 2 : ℝ) * (weight x) ^ (-(1 / 4 : ℝ)) * x i := by rw [h1]

private lemma hasDerivAt_coordLine_flux_barrier {n : ℕ} {x : Fin n → ℝ} (hx : x ≠ 0) (i : Fin n) :
    HasDerivAt (coordLine (flux barrier i) x i)
      (-(1 / 2 : ℝ) * (weight x) ^ (-(1 / 4 : ℝ)) +
        (1 / 4 : ℝ) * (weight x) ^ (-(5 / 4 : ℝ)) * x i ^ 2) (x i) := by
  have hcont_upd : Continuous (Function.update x i) := continuous_const.update i continuous_id
  have hopen : IsOpen ((Function.update x i) ⁻¹' ({0} : Set (Fin n → ℝ))ᶜ) :=
    isOpen_compl_singleton.preimage hcont_upd
  have hmem : x i ∈ (Function.update x i) ⁻¹' ({0} : Set (Fin n → ℝ))ᶜ := by
    simp [Function.update_eq_self, hx]
  have hev : coordLine (flux barrier i) x i =ᶠ[nhds (x i)]
      fun t => -(1 / 2 : ℝ) * coordLine barrier x i t * t := by
    filter_upwards [hopen.mem_nhds hmem] with t ht
    have hne : Function.update x i t ≠ 0 := ht
    dsimp only [coordLine]
    rw [flux_barrier_eq hne i, Function.update_self]
    rfl
  rw [hev.hasDerivAt_iff]
  have hupd : Function.update x i (x i) = x := Function.update_eq_self i x
  have hb := hasDerivAt_coordLine_barrier x i (x i) (by rwa [hupd])
  have hmul := (hb.const_mul (-(1 / 2 : ℝ))).mul (hasDerivAt_id (x i))
  refine hmul.congr_deriv ?_
  simp only [coordLine, barrier, hupd, id_eq]
  ring

private lemma sum_deriv_flux_barrier {n : ℕ} [NeZero n] {x : Fin n → ℝ} (hx : x ≠ 0) :
    ∑ i : Fin n, deriv (coordLine (flux barrier i) x i) (x i) =
      -((2 * (n : ℝ) - 1) / 4) * (weight x) ^ (-(1 / 4 : ℝ)) := by
  have hterm : ∀ i : Fin n,
      deriv (coordLine (flux barrier i) x i) (x i) =
        -(1 / 2 : ℝ) * (weight x) ^ (-(1 / 4 : ℝ)) +
          (1 / 4 : ℝ) * (weight x) ^ (-(5 / 4 : ℝ)) * x i ^ 2 :=
    fun i => (hasDerivAt_coordLine_flux_barrier hx i).deriv
  simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, ← Finset.mul_sum]
  change (n : ℝ) * (-(1 / 2 : ℝ) * (weight x) ^ (-(1 / 4 : ℝ))) +
      (1 / 4 : ℝ) * (weight x) ^ (-(5 / 4 : ℝ)) * weight x = _
  have hw_pos : 0 < weight x := weight_pos hx
  have h1 : (weight x) ^ (-(5 / 4 : ℝ)) * weight x = (weight x) ^ (-(1 / 4 : ℝ)) := by
    calc (weight x) ^ (-(5 / 4 : ℝ)) * weight x
        = (weight x) ^ (-(5 / 4 : ℝ)) * (weight x) ^ (1 : ℝ) := by rw [Real.rpow_one]
      _ = (weight x) ^ ((-(5 / 4 : ℝ)) + (1 : ℝ)) := (Real.rpow_add hw_pos _ _).symm
      _ = (weight x) ^ (-(1 / 4 : ℝ)) := by congr 1; norm_num
  rw [mul_assoc, h1]
  ring

private lemma no_interior_max {n : ℕ} [NeZero n] {Ω : Set (Fin n → ℝ)} {u : (Fin n → ℝ) → ℝ}
    (hΩ : IsOpen Ω) (hcont : ContinuousOn u (closure Ω))
    (hdiff : ∀ x ∈ Ω, x ≠ 0 → ∀ i, DifferentiableAt ℝ (coordLine u x i) (x i) ∧
      DifferentiableAt ℝ (coordLine (flux u i) x i) (x i))
    (hpde : ∀ x ∈ Ω, x ≠ 0 → -(∑ i, deriv (coordLine (flux u i) x i) (x i)) / weight x ≤ 0)
    {δ : ℝ} (hδ : 0 < δ) {x₀ : Fin n → ℝ} (hx₀ : x₀ ∈ Ω) (hx₀_ne : x₀ ≠ 0)
    (hmax : IsLocalMax (fun x => u x - δ * barrier x) x₀) : False := by
  let v : (Fin n → ℝ) → ℝ := fun x => u x - δ * barrier x
  have hflux_v_eq : ∀ {y : Fin n → ℝ}, y ∈ Ω → y ≠ 0 → ∀ i,
      flux v i y = flux u i y - δ * flux barrier i y := by
    intro y hy hy_ne i
    have hupd : Function.update y i (y i) = y := Function.update_eq_self i y
    have hdu := (hdiff y hy hy_ne i).1.hasDerivAt
    have hdb := hasDerivAt_coordLine_barrier y i (y i) (by rwa [hupd])
    have hdv : HasDerivAt (coordLine v y i)
        (deriv (coordLine u y i) (y i) - δ * deriv (coordLine barrier y i) (y i)) (y i) := by
      have h1 : coordLine v y i = fun t => coordLine u y i t - δ * coordLine barrier y i t := rfl
      rw [h1, hdb.deriv]
      exact hdu.sub (hdb.const_mul δ)
    unfold flux
    rw [hdv.deriv]
    ring
  have hflux_v_zero : ∀ i : Fin n, flux v i x₀ = 0 := by
    intro i
    have hupd : Function.update x₀ i (x₀ i) = x₀ := Function.update_eq_self i x₀
    have hmax_i : IsLocalMax (coordLine v x₀ i) (x₀ i) := by
      have hcont_upd : Continuous (Function.update x₀ i) := continuous_const.update i continuous_id
      have hmax' : IsLocalMax v (Function.update x₀ i (x₀ i)) := by rwa [hupd]
      exact hmax'.comp_continuous hcont_upd.continuousAt
    unfold flux
    rw [hmax_i.deriv_eq_zero, mul_zero]
  have hderiv_flux_v : ∀ i : Fin n,
      HasDerivAt (coordLine (flux v i) x₀ i)
        (deriv (coordLine (flux u i) x₀ i) (x₀ i) -
          δ * deriv (coordLine (flux barrier i) x₀ i) (x₀ i)) (x₀ i) := by
    intro i
    have hcont_upd : Continuous (Function.update x₀ i) := continuous_const.update i continuous_id
    have hopen : IsOpen ((Function.update x₀ i) ⁻¹' (Ω \ {0})) :=
      (hΩ.sdiff isClosed_singleton).preimage hcont_upd
    have hmem : x₀ i ∈ (Function.update x₀ i) ⁻¹' (Ω \ {0}) := by
      simp [Function.update_eq_self, hx₀, hx₀_ne]
    have hev : coordLine (flux v i) x₀ i =ᶠ[nhds (x₀ i)]
        fun t => coordLine (flux u i) x₀ i t - δ * coordLine (flux barrier i) x₀ i t := by
      filter_upwards [hopen.mem_nhds hmem] with t ht
      exact hflux_v_eq ht.1 ht.2 i
    rw [hev.hasDerivAt_iff]
    exact (hdiff x₀ hx₀ hx₀_ne i).2.hasDerivAt.sub
      ((hasDerivAt_coordLine_flux_barrier hx₀_ne i).differentiableAt.hasDerivAt.const_mul δ)
  have hsum_pos : 0 < ∑ i : Fin n, deriv (coordLine (flux v i) x₀ i) (x₀ i) := by
    have hsum_u : 0 ≤ ∑ i : Fin n, deriv (coordLine (flux u i) x₀ i) (x₀ i) := by
      have hp := hpde x₀ hx₀ hx₀_ne
      have hw := weight_pos hx₀_ne
      have h1 : -(∑ i, deriv (coordLine (flux u i) x₀ i) (x₀ i)) ≤ 0 := by
        have := mul_nonpos_of_nonpos_of_nonneg hp hw.le
        rwa [div_mul_cancel₀ _ hw.ne'] at this
      linarith
    have hEq : ∑ i : Fin n, deriv (coordLine (flux v i) x₀ i) (x₀ i) =
        (∑ i : Fin n, deriv (coordLine (flux u i) x₀ i) (x₀ i)) -
          δ * ∑ i : Fin n, deriv (coordLine (flux barrier i) x₀ i) (x₀ i) := by
      simp_rw [fun i => (hderiv_flux_v i).deriv, Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [hEq, sum_deriv_flux_barrier hx₀_ne]
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne n)
    have h2n : (0 : ℝ) < (2 * (n : ℝ) - 1) / 4 := by linarith
    have hw_pow : 0 < (weight x₀) ^ (-(1 / 4 : ℝ)) := Real.rpow_pos_of_pos (weight_pos hx₀_ne) _
    have hpos_term : 0 < δ * (((2 * (n : ℝ) - 1) / 4) * (weight x₀) ^ (-(1 / 4 : ℝ))) := by
      positivity
    linarith
  have hex_i : ∃ i : Fin n, 0 < deriv (coordLine (flux v i) x₀ i) (x₀ i) := by
    by_contra h
    push Not at h
    have : ∑ i : Fin n, deriv (coordLine (flux v i) x₀ i) (x₀ i) ≤ 0 :=
      Finset.sum_nonpos fun i _ => h i
    linarith
  rcases hex_i with ⟨i, hi⟩
  have hcont_upd : Continuous (Function.update x₀ i) := continuous_const.update i continuous_id
  have hopen_mem : (Function.update x₀ i) ⁻¹' (Ω \ {0}) ∈ nhds (x₀ i) := by
    refine ((hΩ.sdiff isClosed_singleton).preimage hcont_upd).mem_nhds ?_
    simp [Function.update_eq_self, hx₀, hx₀_ne]
  have hmax_mem : ∀ᶠ t in nhds (x₀ i), coordLine v x₀ i t ≤ coordLine v x₀ i (x₀ i) := by
    have hupd : Function.update x₀ i (x₀ i) = x₀ := Function.update_eq_self i x₀
    have hmax' : IsLocalMax v (Function.update x₀ i (x₀ i)) := by rwa [hupd]
    exact hmax'.comp_continuous hcont_upd.continuousAt
  have hgt_mem : ∀ᶠ t in nhdsWithin (x₀ i) (Set.Ioi (x₀ i)), 0 < coordLine (flux v i) x₀ i t := by
    have hslope : Filter.Tendsto
        (fun t => (t - x₀ i)⁻¹ * (coordLine (flux v i) x₀ i t - coordLine (flux v i) x₀ i (x₀ i)))
        (nhdsWithin (x₀ i) {x₀ i}ᶜ) (nhds (deriv (coordLine (flux v i) x₀ i) (x₀ i))) := by
      have hd2 := hasDerivAt_iff_tendsto_slope.mp (hderiv_flux_v i).differentiableAt.hasDerivAt
      convert hd2 using 1
      ext t
      rw [slope_def_field, div_eq_inv_mul]
    have hslope_Ioi := hslope.mono_left (nhdsWithin_mono (x₀ i) (fun t (ht : x₀ i < t) => ht.ne'))
    have hev_pos := hslope_Ioi.eventually (lt_mem_nhds hi)
    filter_upwards [hev_pos, self_mem_nhdsWithin] with t ht htgt
    have hsub_pos : 0 < t - x₀ i := sub_pos.mpr htgt
    have h0 : coordLine (flux v i) x₀ i (x₀ i) = 0 := by
      simp [coordLine, Function.update_eq_self, hflux_v_zero i]
    rw [h0, sub_zero] at ht
    have := mul_pos hsub_pos ht
    rwa [← mul_assoc, mul_inv_cancel₀ hsub_pos.ne', one_mul] at this
  have hcomb : ∀ᶠ t in nhdsWithin (x₀ i) (Set.Ioi (x₀ i)),
      Function.update x₀ i t ∈ Ω \ {0} ∧
      coordLine v x₀ i t ≤ coordLine v x₀ i (x₀ i) ∧
      0 < coordLine (flux v i) x₀ i t := by
    filter_upwards [nhdsWithin_le_nhds hopen_mem, nhdsWithin_le_nhds hmax_mem, hgt_mem] with t h1 h2 h3
    exact ⟨h1, h2, h3⟩
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hcomb
  rcases hcomb with ⟨r, hr_pos, hr⟩
  let b : ℝ := x₀ i + r / 2
  have hb_gt : x₀ i < b := by dsimp only [b]; linarith
  have hIcc_sub : ∀ t ∈ Set.Icc (x₀ i) b, Function.update x₀ i t ∈ Ω \ {0} := by
    intro t ht
    rcases ht.1.eq_or_lt with rfl | hlt
    · simp [Function.update_eq_self, hx₀, hx₀_ne]
    · have hdist : dist t (x₀ i) < r := by
        rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hlt)]
        have ht2 : t ≤ x₀ i + r / 2 := ht.2
        linarith
      exact (hr hdist hlt).1
  have hcont_v_Icc : ContinuousOn (coordLine v x₀ i) (Set.Icc (x₀ i) b) := by
    have hu_c : ContinuousOn (coordLine u x₀ i) (Set.Icc (x₀ i) b) :=
      hcont.comp hcont_upd.continuousOn fun t ht => subset_closure (hIcc_sub t ht).1
    have hb_c : ContinuousOn (coordLine barrier x₀ i) (Set.Icc (x₀ i) b) := by
      intro t ht
      have hw_ne : weight (Function.update x₀ i t) ≠ 0 := (weight_pos (hIcc_sub t ht).2).ne'
      exact ((continuous_weight.comp hcont_upd).continuousAt.rpow_const (Or.inl hw_ne)).continuousWithinAt
    exact hu_c.sub (hb_c.const_mul δ)
  have hderiv_pos_Ioo : ∀ t ∈ Set.Ioo (x₀ i) b, 0 < deriv (coordLine v x₀ i) t := by
    intro t ht
    have hdist : dist t (x₀ i) < r := by
      rw [Real.dist_eq, abs_of_pos (sub_pos.mpr ht.1)]
      have ht2 : t < x₀ i + r / 2 := ht.2
      linarith
    have hflux_pos : 0 < flux v i (Function.update x₀ i t) := (hr hdist ht.1).2.2
    have hne : Function.update x₀ i t ≠ 0 := (hr hdist ht.1).1.2
    unfold flux at hflux_pos
    have hupd_eq : coordLine v (Function.update x₀ i t) i = coordLine v x₀ i := by
      ext s
      simp [coordLine, Function.update_idem]
    rw [Function.update_self, hupd_eq] at hflux_pos
    exact pos_of_mul_pos_right hflux_pos (weight_pos hne).le
  have hdiff_Ioo : DifferentiableOn ℝ (coordLine v x₀ i) (interior (Set.Icc (x₀ i) b)) := by
    rw [interior_Icc]
    intro t ht
    have hmem_t := hIcc_sub t ⟨ht.1.le, ht.2.le⟩
    have hupd_u : coordLine u (Function.update x₀ i t) i = coordLine u x₀ i := by
      ext s; simp [coordLine, Function.update_idem]
    have hdu : DifferentiableAt ℝ (coordLine u x₀ i) t := by
      have h := (hdiff _ hmem_t.1 hmem_t.2 i).1
      rwa [Function.update_self, hupd_u] at h
    have hdb : DifferentiableAt ℝ (coordLine barrier x₀ i) t :=
      (hasDerivAt_coordLine_barrier x₀ i t hmem_t.2).differentiableAt
    exact (hdu.sub (hdb.const_mul δ)).differentiableWithinAt
  have hmono : StrictMonoOn (coordLine v x₀ i) (Set.Icc (x₀ i) b) :=
    strictMonoOn_of_deriv_pos (convex_Icc _ _) hcont_v_Icc (by
      rw [interior_Icc]
      exact hderiv_pos_Ioo)
  have hlt : coordLine v x₀ i (x₀ i) < coordLine v x₀ i b :=
    hmono ⟨le_rfl, hb_gt.le⟩ ⟨hb_gt.le, le_rfl⟩ hb_gt
  have hle : coordLine v x₀ i b ≤ coordLine v x₀ i (x₀ i) := by
    have hdist : dist b (x₀ i) < r := by
      rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hb_gt)]
      dsimp only [b]
      linarith
    exact (hr hdist hb_gt).2.1
  linarith

theorem OMA.solution : type_of% @OMA.S_mo_443835.main := by
  intro n _ Ω u hΩ hbdd hcont hdiff hpde hbdry
  have hcompact : IsCompact (closure Ω) := hbdd.isCompact_closure
  have hle_ne : ∀ x ∈ Ω, x ≠ 0 → u x ≤ 0 := by
    intro x₀ hx₀ hx₀_ne
    have hM_ex : ∃ M : ℝ, 0 ≤ M ∧ ∀ y ∈ closure Ω, u y ≤ M := by
      rcases hcompact.exists_isMaxOn ⟨x₀, subset_closure hx₀⟩ hcont with ⟨y_max, _, hy_max⟩
      refine ⟨max (u y_max) 0, le_max_right _ _, fun y hy => le_trans (hy_max hy) (le_max_left _ _)⟩
    rcases hM_ex with ⟨M, hM_nn, hM⟩
    by_contra hpos
    push Not at hpos
    let δ : ℝ := u x₀ / (2 * barrier x₀)
    have hbar_pos : 0 < barrier x₀ := Real.rpow_pos_of_pos (weight_pos hx₀_ne) _
    have hδ_pos : 0 < δ := by positivity
    let v : (Fin n → ℝ) → ℝ := fun x => u x - δ * barrier x
    have hvx₀_pos : 0 < v x₀ := by
      dsimp only [v, δ]
      have : u x₀ / (2 * barrier x₀) * barrier x₀ = u x₀ / 2 := by
        field_simp [hbar_pos.ne']
      linarith
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n))
    let r : ℝ := min (‖x₀‖ / 2) (Real.sqrt (((δ / (M + 1)) ^ 4) / (n : ℝ)))
    have hr_pos : 0 < r := by
      dsimp only [r]
      refine lt_min (by have := norm_pos_iff.mpr hx₀_ne; linarith) ?_
      exact Real.sqrt_pos.mpr (by positivity)
    have hx₀_not_ball : x₀ ∉ Metric.ball (0 : Fin n → ℝ) r := by
      rw [Metric.mem_ball, dist_zero_right, not_lt]
      have h1 : r ≤ ‖x₀‖ / 2 := min_le_left _ _
      have := norm_pos_iff.mpr hx₀_ne
      linarith
    have hbar_small : ∀ y : Fin n → ℝ, y ≠ 0 → ‖y‖ ≤ r → M + 1 ≤ δ * barrier y := by
      intro y hy hynorm
      have hr2 : r ^ 2 ≤ ((δ / (M + 1)) ^ 4) / (n : ℝ) := by
        have h1 : r ≤ Real.sqrt (((δ / (M + 1)) ^ 4) / (n : ℝ)) := min_le_right _ _
        have h2 : r ^ 2 ≤ (Real.sqrt (((δ / (M + 1)) ^ 4) / (n : ℝ))) ^ 2 :=
          pow_le_pow_left₀ hr_pos.le h1 2
        rwa [Real.sq_sqrt (by positivity)] at h2
      have hwy : weight y ≤ (δ / (M + 1)) ^ 4 := by
        calc weight y ≤ (n : ℝ) * ‖y‖ ^ 2 := weight_le_mul_norm_sq y
          _ ≤ (n : ℝ) * r ^ 2 :=
              mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg y) hynorm 2) hn_pos.le
          _ ≤ (n : ℝ) * (((δ / (M + 1)) ^ 4) / (n : ℝ)) :=
              mul_le_mul_of_nonneg_left hr2 hn_pos.le
          _ = (δ / (M + 1)) ^ 4 := mul_div_cancel₀ _ hn_pos.ne'
      have hw_pos : 0 < weight y := weight_pos hy
      have hpow_le : ((δ / (M + 1)) ^ 4) ^ (-(1 / 4 : ℝ)) ≤ (weight y) ^ (-(1 / 4 : ℝ)) :=
        Real.rpow_le_rpow_of_nonpos hw_pos hwy (by norm_num)
      have hsimp : ((δ / (M + 1)) ^ 4) ^ (-(1 / 4 : ℝ)) = (M + 1) / δ := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
        norm_num
        rw [Real.rpow_neg_one, inv_div]
      rw [hsimp] at hpow_le
      have hmul := mul_le_mul_of_nonneg_left hpow_le hδ_pos.le
      rwa [mul_div_cancel₀ _ hδ_pos.ne'] at hmul
    let K : Set (Fin n → ℝ) := closure Ω \ Metric.ball (0 : Fin n → ℝ) r
    have hK_comp : IsCompact K := hcompact.diff Metric.isOpen_ball
    have hK_cont : ContinuousOn v K := by
      have hu_c : ContinuousOn u K := hcont.mono Set.sdiff_subset
      have hb_c : ContinuousOn barrier K := by
        intro y hy
        have hy_ne : y ≠ 0 := by
          intro h0
          apply hy.2
          rw [h0, Metric.mem_ball, dist_self]
          exact hr_pos
        exact (continuous_weight.continuousAt.rpow_const (Or.inl (weight_pos hy_ne).ne')).continuousWithinAt
      exact hu_c.sub (hb_c.const_mul δ)
    obtain ⟨y₀, hy₀K, hy₀_max⟩ := hK_comp.exists_isMaxOn ⟨x₀, subset_closure hx₀, hx₀_not_ball⟩ hK_cont
    have hvy₀_pos : 0 < v y₀ := lt_of_lt_of_le hvx₀_pos (hy₀_max ⟨subset_closure hx₀, hx₀_not_ball⟩)
    have hy₀_ne : y₀ ≠ 0 := by
      intro h0
      apply hy₀K.2
      rw [h0, Metric.mem_ball, dist_self]
      exact hr_pos
    have hy₀_gt_r : r < ‖y₀‖ := by
      by_contra hle
      push Not at hle
      have h1 := hbar_small y₀ hy₀_ne hle
      have h2 := hM y₀ hy₀K.1
      dsimp only [v] at hvy₀_pos
      linarith
    by_cases hy₀Ω : y₀ ∈ Ω
    · have hloc : IsLocalMax v y₀ := by
        have hopen_nbhd : IsOpen (Ω \ Metric.closedBall (0 : Fin n → ℝ) r) :=
          hΩ.sdiff Metric.isClosed_closedBall
        have hmem_nbhd : y₀ ∈ Ω \ Metric.closedBall (0 : Fin n → ℝ) r := by
          refine ⟨hy₀Ω, ?_⟩
          rw [Metric.mem_closedBall, dist_zero_right, not_le]
          exact hy₀_gt_r
        filter_upwards [hopen_nbhd.mem_nhds hmem_nbhd] with y hy
        have hyK : y ∈ K := by
          refine ⟨subset_closure hy.1, ?_⟩
          intro hball
          exact hy.2 (Metric.ball_subset_closedBall hball)
        exact hy₀_max hyK
      exact no_interior_max hΩ hcont hdiff hpde hδ_pos hy₀Ω hy₀_ne hloc
    · have hy₀_fr : y₀ ∈ frontier Ω := by
        rw [hΩ.frontier_eq]
        exact ⟨hy₀K.1, hy₀Ω⟩
      have hu0 : u y₀ = 0 := hbdry y₀ hy₀_fr
      have hbar_nn : 0 ≤ barrier y₀ := Real.rpow_nonneg (weight_nonneg y₀) _
      dsimp only [v] at hvy₀_pos
      nlinarith
  intro x hx
  by_cases hx0 : x = 0
  · subst hx0
    have hseq_tend : Filter.Tendsto (fun k : ℕ => (fun _ : Fin n => (1 : ℝ) / ((k : ℝ) + 1)))
        Filter.atTop (nhds (0 : Fin n → ℝ)) := by
      rw [tendsto_pi_nhds]
      intro i
      exact tendsto_one_div_add_atTop_nhds_zero_nat
    have hev_Ω : ∀ᶠ k : ℕ in Filter.atTop, (fun _ : Fin n => (1 : ℝ) / ((k : ℝ) + 1)) ∈ Ω :=
      hseq_tend.eventually (hΩ.mem_nhds hx)
    have hev_le : ∀ᶠ k : ℕ in Filter.atTop, u (fun _ : Fin n => (1 : ℝ) / ((k : ℝ) + 1)) ≤ 0 := by
      filter_upwards [hev_Ω] with k hk
      refine hle_ne _ hk ?_
      intro h0
      have hi := congrFun h0 ⟨0, Nat.pos_of_ne_zero (NeZero.ne n)⟩
      simp only [Pi.zero_apply] at hi
      have hpos : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
      linarith
    have hu_tend : Filter.Tendsto (fun k : ℕ => u (fun _ : Fin n => (1 : ℝ) / ((k : ℝ) + 1)))
        Filter.atTop (nhds (u 0)) := by
      have hcont0 : ContinuousAt u 0 :=
        hcont.continuousAt (Filter.mem_of_superset (hΩ.mem_nhds hx) subset_closure)
      exact hcont0.tendsto.comp hseq_tend
    exact le_of_tendsto hu_tend hev_le
  · exact hle_ne x hx hx0
