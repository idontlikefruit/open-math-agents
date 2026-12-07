import OMAStatements.S_mo_394533

/-!
# Disproof of OMA.S_mo_394533.main

We refute `OMA.S_mo_394533.main` at `n = 3`, `a = 3`.
At `n = 3`, `a = 3`, any solution `f` of `f'''(x) = -x^3 f(x)` on `(0, ∞)` satisfying
`f(x) ~ x^(-1/2) exp(-x^2/2)` as `x → ∞` satisfies `f'' ≥ 0` and `f' ≤ 0` eventually, yielding
lower bounds `f(R) ≳ R^(-1/2) e^(-R^2/2)`, `-f'(R) ≳ R^(1/2) e^(-R^2/2)`, and
`f''(R) ≳ R^(3/2) e^(-R^2/2)`. Pairing `f` with the adjoint factor `w(x) = exp(x^2/2)` via
`B(x) = f''(x) w(x) - f'(x) w'(x) + f(x) w''(x)` gives `B'(x) = 3 x exp(x^2/2) f(x) ≲ 3 x^(1/2)`,
so `B(R) ≲ 2 R^(3/2)` while `B(R) ≳ 3 R^(3/2)`, a contradiction for large `R`.
-/

private lemma exp_sub_sq_half_le {a b : ℝ} (ha : 1000 ≤ a) (hab : a + 2 ≤ b) :
    Real.exp (-(b ^ 2 / 2)) ≤ (1 / 2000 : ℝ) * Real.exp (-(a ^ 2 / 2)) := by
  have hdiff : 2000 ≤ (b ^ 2 / 2 - a ^ 2 / 2) := by
    nlinarith
  have hexp : 2000 ≤ Real.exp (b ^ 2 / 2 - a ^ 2 / 2) := by
    have h1 := Real.add_one_le_exp (b ^ 2 / 2 - a ^ 2 / 2)
    linarith
  have hpos : 0 < Real.exp (b ^ 2 / 2 - a ^ 2 / 2) := Real.exp_pos _
  have hmul : Real.exp (-(b ^ 2 / 2)) =
      (Real.exp (b ^ 2 / 2 - a ^ 2 / 2))⁻¹ * Real.exp (-(a ^ 2 / 2)) := by
    rw [← Real.exp_neg, ← Real.exp_add]
    congr 1
    ring
  rw [hmul]
  refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
  rw [inv_eq_one_div, div_le_div_iff₀ hpos (by norm_num)]
  linarith

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_394533.main) := by
  intro hmain
  rcases hmain 3 (by norm_num) 3 (by norm_num) with ⟨f, ⟨hf_cont, hf_ode, hf_asymp⟩, _⟩
  let f₁ : ℝ → ℝ := iteratedDeriv 1 f
  let f₂ : ℝ → ℝ := iteratedDeriv 2 f
  let f₃ : ℝ → ℝ := iteratedDeriv 3 f
  have hf_at : ∀ x : ℝ, 0 < x → ContDiffAt ℝ 3 f x := fun x hx =>
    hf_cont.contDiffAt (isOpen_Ioi.mem_nhds hx)
  have hf_deriv : ∀ x : ℝ, 0 < x → HasDerivAt f (f₁ x) x := fun x hx => by
    have hd : DifferentiableAt ℝ f x := (hf_at x hx).differentiableAt (by norm_num)
    simpa [f₁, iteratedDeriv_one] using hd.hasDerivAt
  have hf₁_contAt : ∀ x : ℝ, 0 < x → ContDiffAt ℝ 2 f₁ x := fun x hx => by
    have hfd : ContDiffAt ℝ 2 (fderiv ℝ f) x := (hf_at x hx).fderiv_right (by norm_num)
    have heq : f₁ = fun y => (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)) (fderiv ℝ f y) := by
      ext y
      simp only [f₁, iteratedDeriv_one]
      rfl
    rw [heq]
    exact (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).contDiff.contDiffAt.comp x hfd
  have hf₁_deriv : ∀ x : ℝ, 0 < x → HasDerivAt f₁ (f₂ x) x := fun x hx => by
    have hd : DifferentiableAt ℝ f₁ x := (hf₁_contAt x hx).differentiableAt (by norm_num)
    simpa [f₁, f₂, iteratedDeriv_succ] using hd.hasDerivAt
  have hf₂_contAt : ∀ x : ℝ, 0 < x → ContDiffAt ℝ 1 f₂ x := fun x hx => by
    have hfd : ContDiffAt ℝ 1 (fderiv ℝ f₁) x := (hf₁_contAt x hx).fderiv_right (by norm_num)
    have heq : f₂ = fun y => (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)) (fderiv ℝ f₁ y) := by
      ext y
      simp only [f₁, f₂, iteratedDeriv_succ]
      rfl
    rw [heq]
    exact (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).contDiff.contDiffAt.comp x hfd
  have hf₂_deriv : ∀ x : ℝ, 0 < x → HasDerivAt f₂ (f₃ x) x := fun x hx => by
    have hd : DifferentiableAt ℝ f₂ x := (hf₂_contAt x hx).differentiableAt (by norm_num)
    simpa [f₂, f₃, iteratedDeriv_succ] using hd.hasDerivAt
  have hf₃_eq : ∀ x : ℝ, 0 < x → f₃ x = -(x ^ 3) * f x := fun x hx => by
    have h1 := hf_ode x hx
    rw [iteratedDerivWithin_of_isOpen isOpen_Ioi hx] at h1
    change f₃ x = (-1 : ℝ) ^ 3 * x ^ (3 : ℝ) * f x at h1
    rw [h1]
    have hx3 : x ^ (3 : ℝ) = x ^ 3 := by exact_mod_cast Real.rpow_natCast x 3
    rw [hx3]
    ring
  have hf₁_cont : ContinuousOn f₁ (Set.Ioi 0) := fun x hx =>
    (hf₁_deriv x hx).continuousAt.continuousWithinAt
  have hf₂_cont : ContinuousOn f₂ (Set.Ioi 0) := fun x hx =>
    (hf₂_deriv x hx).continuousAt.continuousWithinAt
  have hf₃_cont : ContinuousOn f₃ (Set.Ioi 0) := by
    have hcont0 : ContinuousOn f (Set.Ioi 0) := hf_cont.continuousOn
    have hprod : ContinuousOn (fun x : ℝ => -(x ^ 3) * f x) (Set.Ioi 0) :=
      (continuousOn_pow 3).neg.mul hcont0
    exact hprod.congr fun x hx => hf₃_eq x hx
  let p : ℝ → ℝ := fun x => x ^ (-(1 / 2 : ℝ)) * Real.exp (-(x ^ 2 / 2))
  have hp_eq : Set.EqOn (OMA.S_mo_394533.profile 3 3) p (Set.Ioi 0) := by
    intro x hx
    simp only [OMA.S_mo_394533.profile, p]
    have h1 : -((3 : ℝ) / (2 * (3 : ℕ))) = -(1 / 2 : ℝ) := by norm_num
    have h2 : (1 : ℝ) + 3 / (3 : ℕ) = 2 := by norm_num
    rw [h1, h2]
    have hx2 : x ^ (2 : ℝ) = x ^ 2 := by exact_mod_cast Real.rpow_natCast x 2
    rw [hx2]
    ring_nf
  have hp_pos : ∀ x : ℝ, 0 < x → 0 < p x := fun x hx =>
    mul_pos (Real.rpow_pos_of_pos hx _) (Real.exp_pos _)
  have hev_band : ∀ᶠ x in Filter.atTop,
      (9 / 10 : ℝ) * p x ≤ f x ∧ f x ≤ (11 / 10 : ℝ) * p x := by
    have hbound := hf_asymp.bound (by norm_num : (0 : ℝ) < 1 / 10)
    filter_upwards [hbound, Filter.eventually_gt_atTop (0 : ℝ)] with x hbx hx0
    have hpeq := hp_eq hx0
    rw [Pi.sub_apply, hpeq] at hbx
    have hpx := hp_pos x hx0
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hpx] at hbx
    have h1 := (abs_le.mp hbx).1
    have h2 := (abs_le.mp hbx).2
    exact ⟨by linarith, by linarith⟩
  rcases Filter.eventually_atTop.mp hev_band with ⟨X0, hX0⟩
  let X : ℝ := max X0 1000
  have hX_pos : 0 < X := by positivity
  have hband : ∀ x, X ≤ x → (9 / 10 : ℝ) * p x ≤ f x ∧ f x ≤ (11 / 10 : ℝ) * p x := fun x hx =>
    hX0 x ((le_max_left X0 1000).trans hx)
  have hf_pos : ∀ x, X ≤ x → 0 < f x := fun x hx =>
    lt_of_lt_of_le (mul_pos (by norm_num) (hp_pos x (hX_pos.trans_le hx))) (hband x hx).1
  have hf₂_nonneg : ∀ x, X ≤ x → 0 ≤ f₂ x := by
    intro x₀ hx₀
    by_contra hlt
    push Not at hlt
    let c : ℝ := -f₂ x₀
    have hc : 0 < c := neg_pos.mpr hlt
    have hf₂_le : ∀ t, x₀ ≤ t → f₂ t ≤ -c := by
      intro t ht
      have hderiv : ∀ s ∈ Set.uIcc x₀ t, HasDerivAt f₂ (f₃ s) s := fun s hs => by
        rw [Set.uIcc_of_le ht] at hs
        exact hf₂_deriv s (lt_of_lt_of_le hX_pos (hx₀.trans hs.1))
      have hint : IntervalIntegrable f₃ MeasureTheory.volume x₀ t :=
        (hf₃_cont.mono (fun s hs => lt_of_lt_of_le hX_pos (hx₀.trans hs.1))).intervalIntegrable_of_Icc ht
      have hsub := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
      have hnonpos : ∫ s in x₀..t, f₃ s ≤ 0 := by
        have hpos_neg : 0 ≤ ∫ s in x₀..t, (-f₃ s) := by
          refine intervalIntegral.integral_nonneg ht fun s hs => ?_
          have hs0 : X ≤ s := hx₀.trans hs.1
          rw [hf₃_eq s (hX_pos.trans_le hs0)]
          have hspos := hX_pos.trans_le hs0
          have hfpos := (hf_pos s hs0).le
          nlinarith [pow_nonneg hspos.le 3]
        rw [intervalIntegral.integral_neg] at hpos_neg
        linarith
      linarith
    have hf₁_bound : ∀ u, x₀ ≤ u → f₁ u ≤ f₁ x₀ - c * (u - x₀) := by
      intro u hu
      have hderiv : ∀ t ∈ Set.uIcc x₀ u, HasDerivAt f₁ (f₂ t) t := fun t ht => by
        rw [Set.uIcc_of_le hu] at ht
        exact hf₁_deriv t (lt_of_lt_of_le hX_pos (hx₀.trans ht.1))
      have hint : IntervalIntegrable f₂ MeasureTheory.volume x₀ u :=
        (hf₂_cont.mono (fun t ht => lt_of_lt_of_le hX_pos (hx₀.trans ht.1))).intervalIntegrable_of_Icc hu
      have hsub := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
      have hle : ∫ t in x₀..u, f₂ t ≤ ∫ _t in x₀..u, (-c) := by
        refine intervalIntegral.integral_mono_on hu hint intervalIntegrable_const fun t ht => ?_
        exact hf₂_le t ht.1
      rw [intervalIntegral.integral_const, smul_eq_mul] at hle
      linarith
    let s₁ : ℝ := x₀ + (|f₁ x₀| + 1) / c
    have hs₁ : x₀ ≤ s₁ := by
      have : 0 ≤ (|f₁ x₀| + 1) / c := div_nonneg (by positivity) hc.le
      linarith
    have hf₁_neg1 : ∀ u, s₁ ≤ u → f₁ u ≤ -1 := fun u hu => by
      have hle := hf₁_bound u (hs₁.trans hu)
      have hcu : |f₁ x₀| + 1 ≤ c * (u - x₀) := by
        calc |f₁ x₀| + 1 = c * (s₁ - x₀) := by
              dsimp [s₁]; field_simp [hc.ne']; ring
          _ ≤ c * (u - x₀) := mul_le_mul_of_nonneg_left (by linarith) hc.le
      linarith [le_abs_self (f₁ x₀)]
    let z : ℝ := s₁ + (|f s₁| + 1)
    have hz : s₁ ≤ z := by linarith [abs_nonneg (f s₁)]
    have hderiv : ∀ u ∈ Set.uIcc s₁ z, HasDerivAt f (f₁ u) u := fun u hu => by
      rw [Set.uIcc_of_le hz] at hu
      exact hf_deriv u (lt_of_lt_of_le hX_pos (hx₀.trans (hs₁.trans hu.1)))
    have hint : IntervalIntegrable f₁ MeasureTheory.volume s₁ z :=
      (hf₁_cont.mono (fun u hu =>
        lt_of_lt_of_le hX_pos (hx₀.trans (hs₁.trans hu.1)))).intervalIntegrable_of_Icc hz
    have hsub := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
    have hle : ∫ u in s₁..z, f₁ u ≤ ∫ _u in s₁..z, (-1 : ℝ) :=
      intervalIntegral.integral_mono_on hz hint intervalIntegrable_const fun u hu => hf₁_neg1 u hu.1
    rw [intervalIntegral.integral_const, smul_eq_mul] at hle
    have hfz_neg : f z < 0 := by
      have hdiff : z - s₁ = |f s₁| + 1 := by dsimp [z]; ring
      linarith [le_abs_self (f s₁)]
    exact (hf_pos z (hx₀.trans (hs₁.trans hz))).not_ge hfz_neg.le
  have hf₁_nonpos : ∀ x, X ≤ x → f₁ x ≤ 0 := by
    intro x₀ hx₀
    by_contra hgt
    push Not at hgt
    have hf₁_ge : ∀ t, x₀ ≤ t → f₁ x₀ ≤ f₁ t := by
      intro t ht
      have hderiv : ∀ s ∈ Set.uIcc x₀ t, HasDerivAt f₁ (f₂ s) s := fun s hs => by
        rw [Set.uIcc_of_le ht] at hs
        exact hf₁_deriv s (lt_of_lt_of_le hX_pos (hx₀.trans hs.1))
      have hint : IntervalIntegrable f₂ MeasureTheory.volume x₀ t :=
        (hf₂_cont.mono (fun s hs => lt_of_lt_of_le hX_pos (hx₀.trans hs.1))).intervalIntegrable_of_Icc ht
      have hsub := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
      have hnonneg : 0 ≤ ∫ s in x₀..t, f₂ s :=
        intervalIntegral.integral_nonneg ht fun s hs => hf₂_nonneg s (hx₀.trans hs.1)
      linarith
    let z : ℝ := x₀ + (|f x₀| + 2) / f₁ x₀
    have hz : x₀ ≤ z := by
      have : 0 ≤ (|f x₀| + 2) / f₁ x₀ := div_nonneg (by positivity) hgt.le
      linarith
    have hderiv : ∀ t ∈ Set.uIcc x₀ z, HasDerivAt f (f₁ t) t := fun t ht => by
      rw [Set.uIcc_of_le hz] at ht
      exact hf_deriv t (lt_of_lt_of_le hX_pos (hx₀.trans ht.1))
    have hint : IntervalIntegrable f₁ MeasureTheory.volume x₀ z :=
      (hf₁_cont.mono (fun t ht => lt_of_lt_of_le hX_pos (hx₀.trans ht.1))).intervalIntegrable_of_Icc hz
    have hsub := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
    have hge : ∫ _t in x₀..z, f₁ x₀ ≤ ∫ t in x₀..z, f₁ t :=
      intervalIntegral.integral_mono_on hz intervalIntegrable_const hint fun t ht => hf₁_ge t ht.1
    rw [intervalIntegral.integral_const, smul_eq_mul] at hge
    have hfz_ge : 2 ≤ f z := by
      have hmul : f₁ x₀ * (z - x₀) = |f x₀| + 2 := by dsimp [z]; field_simp [hgt.ne']; ring
      linarith [neg_abs_le (f x₀)]
    have hzX : X ≤ z := hx₀.trans hz
    have hz1 : 1 ≤ z := by
      have : (1000 : ℝ) ≤ X := le_max_right X0 1000
      linarith
    have hp_le1 : p z ≤ 1 := by
      have h1 : z ^ (-(1 / 2 : ℝ)) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos hz1 (by norm_num)
      have h2 : Real.exp (-(z ^ 2 / 2)) ≤ 1 :=
        Real.exp_le_one_iff.mpr (neg_nonpos.mpr (div_nonneg (sq_nonneg z) (by norm_num)))
      calc p z = z ^ (-(1 / 2 : ℝ)) * Real.exp (-(z ^ 2 / 2)) := rfl
        _ ≤ 1 * 1 := mul_le_mul h1 h2 (Real.exp_pos _).le zero_le_one
        _ = 1 := one_mul 1
    have hfz_le : f z ≤ 11 / 10 := (hband z hzX).2.trans (by linarith)
    linarith
  have hf₂_lower : ∀ R, X ≤ R →
      (89 / 100 : ℝ) * R ^ (3 / 2 : ℝ) * Real.exp (-(R ^ 2 / 2)) ≤ f₂ R := by
    intro R hR
    let Y : ℝ := R + 2
    have hRY : R ≤ Y := by linarith
    have hR1000 : 1000 ≤ R := (le_max_right X0 1000).trans hR
    have hderiv : ∀ t ∈ Set.uIcc R Y, HasDerivAt f₂ (f₃ t) t := fun t ht => by
      rw [Set.uIcc_of_le hRY] at ht
      exact hf₂_deriv t (lt_of_lt_of_le hX_pos (hR.trans ht.1))
    have hint : IntervalIntegrable f₃ MeasureTheory.volume R Y :=
      (hf₃_cont.mono (fun t ht => lt_of_lt_of_le hX_pos (hR.trans ht.1))).intervalIntegrable_of_Icc hRY
    have hsub := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
    have hf₂Y := hf₂_nonneg Y (hR.trans hRY)
    have hf₂_int : ∫ t in R..Y, t ^ 3 * f t ≤ f₂ R := by
      have hneg : ∫ t in R..Y, (-f₃ t) = f₂ R - f₂ Y := by
        rw [intervalIntegral.integral_neg, hsub]
        ring
      have heq : ∫ t in R..Y, (-f₃ t) = ∫ t in R..Y, t ^ 3 * f t := by
        refine intervalIntegral.integral_congr fun t ht => ?_
        rw [Set.uIcc_of_le hRY] at ht
        have ht0 : 0 < t := lt_of_lt_of_le hX_pos (hR.trans ht.1)
        rw [hf₃_eq t ht0]
        ring
      rw [← heq, hneg]
      linarith
    let G : ℝ → ℝ := fun t => -(t ^ (3 / 2 : ℝ) * Real.exp (-(t ^ 2 / 2)))
    let g : ℝ → ℝ := fun t => (t ^ (5 / 2 : ℝ) - (3 / 2 : ℝ) * t ^ (1 / 2 : ℝ)) * Real.exp (-(t ^ 2 / 2))
    have hG_deriv : ∀ t ∈ Set.uIcc R Y, HasDerivAt G (g t) t := by
      intro t ht
      rw [Set.uIcc_of_le hRY] at ht
      have ht0 : 0 < t := lt_of_lt_of_le hX_pos (hR.trans ht.1)
      have h1 : HasDerivAt (fun s : ℝ => s ^ (3 / 2 : ℝ)) ((3 / 2 : ℝ) * t ^ (3 / 2 - 1 : ℝ)) t :=
        Real.hasDerivAt_rpow_const (Or.inl ht0.ne')
      have hpoly : HasDerivAt (fun s : ℝ => -(s ^ 2 / 2)) (-t) t :=
        (((hasDerivAt_pow 2 t).div_const 2).fun_neg).congr_deriv (by ring)
      have hprod := (h1.mul hpoly.exp).fun_neg
      refine hprod.congr_deriv ?_
      have hpow1 : t ^ (3 / 2 - 1 : ℝ) = t ^ (1 / 2 : ℝ) := by norm_num
      have hpow2 : t ^ (3 / 2 : ℝ) * t = t ^ (5 / 2 : ℝ) := by
        rw [← Real.rpow_add_one ht0.ne']
        norm_num
      rw [hpow1]
      dsimp [g]
      calc -((3 / 2 : ℝ) * t ^ (1 / 2 : ℝ) * Real.exp (-(t ^ 2 / 2)) +
            t ^ (3 / 2 : ℝ) * (Real.exp (-(t ^ 2 / 2)) * -t))
          = (t ^ (3 / 2 : ℝ) * t - (3 / 2 : ℝ) * t ^ (1 / 2 : ℝ)) * Real.exp (-(t ^ 2 / 2)) := by ring
        _ = (t ^ (5 / 2 : ℝ) - (3 / 2 : ℝ) * t ^ (1 / 2 : ℝ)) * Real.exp (-(t ^ 2 / 2)) := by
            rw [hpow2]
    have hg_cont : ContinuousOn g (Set.Icc R Y) := fun t ht => by
      have ht0 : 0 < t := lt_of_lt_of_le hX_pos (hR.trans ht.1)
      have h1 : ContinuousAt (fun s : ℝ => s ^ (5 / 2 : ℝ)) t :=
        continuousAt_id.rpow_const (Or.inl ht0.ne')
      have h2 : ContinuousAt (fun s : ℝ => (3 / 2 : ℝ) * s ^ (1 / 2 : ℝ)) t :=
        continuousAt_const.mul (continuousAt_id.rpow_const (Or.inl ht0.ne'))
      have h3 : ContinuousAt (fun s : ℝ => Real.exp (-(s ^ 2 / 2))) t :=
        ((continuous_id.pow 2).div_const 2).neg.rexp.continuousAt
      exact ((h1.sub h2).mul h3).continuousWithinAt
    have hint_g : IntervalIntegrable g MeasureTheory.volume R Y :=
      hg_cont.intervalIntegrable_of_Icc hRY
    have hint_f : IntervalIntegrable (fun t => t ^ 3 * f t) MeasureTheory.volume R Y := by
      refine ContinuousOn.intervalIntegrable_of_Icc hRY fun t ht => ?_
      have ht0 : 0 < t := lt_of_lt_of_le hX_pos (hR.trans ht.1)
      exact ((continuousAt_id.pow 3).mul (hf_cont.continuousOn.continuousAt (isOpen_Ioi.mem_nhds ht0))).continuousWithinAt
    have hmono : ∫ t in R..Y, (9 / 10 : ℝ) * g t ≤ ∫ t in R..Y, t ^ 3 * f t := by
      refine intervalIntegral.integral_mono_on hRY (hint_g.const_mul _) hint_f fun t ht => ?_
      have ht0 : 0 < t := lt_of_lt_of_le hX_pos (hR.trans ht.1)
      have hft := (hband t (hR.trans ht.1)).1
      have hpow : t ^ 3 * t ^ (-(1 / 2 : ℝ)) = t ^ (5 / 2 : ℝ) := by
        rw [← Real.rpow_natCast t 3, ← Real.rpow_add ht0]
        norm_num
      have hg_le : g t ≤ t ^ (5 / 2 : ℝ) * Real.exp (-(t ^ 2 / 2)) := by
        have hnonneg : 0 ≤ (3 / 2 : ℝ) * t ^ (1 / 2 : ℝ) := by positivity
        dsimp [g]
        nlinarith [Real.exp_pos (-(t ^ 2 / 2))]
      calc (9 / 10 : ℝ) * g t
          ≤ (9 / 10 : ℝ) * (t ^ (5 / 2 : ℝ) * Real.exp (-(t ^ 2 / 2))) :=
            mul_le_mul_of_nonneg_left hg_le (by norm_num)
        _ = t ^ 3 * ((9 / 10 : ℝ) * p t) := by
            dsimp [p]
            rw [← hpow]
            ring
        _ ≤ t ^ 3 * f t := mul_le_mul_of_nonneg_left hft (pow_nonneg ht0.le 3)
    have hftc : ∫ t in R..Y, (9 / 10 : ℝ) * g t = (9 / 10 : ℝ) * (G Y - G R) := by
      rw [intervalIntegral.integral_const_mul,
        intervalIntegral.integral_eq_sub_of_hasDerivAt hG_deriv hint_g]
    have hY_bound : Y ^ (3 / 2 : ℝ) * Real.exp (-(Y ^ 2 / 2)) ≤
        (1 / 100 : ℝ) * R ^ (3 / 2 : ℝ) * Real.exp (-(R ^ 2 / 2)) := by
      have hexp := exp_sub_sq_half_le hR1000 (le_refl Y)
      have hpow_le : Y ^ (3 / 2 : ℝ) ≤ 4 * R ^ (3 / 2 : ℝ) := by
        have hY_le : Y ≤ 2 * R := by dsimp [Y]; linarith
        have h2r : (2 : ℝ) ^ (3 / 2 : ℝ) ≤ 4 := by
          have h := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) (by norm_num : (3 / 2 : ℝ) ≤ 2)
          norm_num at h
          exact h
        calc Y ^ (3 / 2 : ℝ)
            ≤ (2 * R) ^ (3 / 2 : ℝ) := Real.rpow_le_rpow (by linarith) hY_le (by norm_num)
          _ = (2 : ℝ) ^ (3 / 2 : ℝ) * R ^ (3 / 2 : ℝ) := Real.mul_rpow (by norm_num) (by linarith)
          _ ≤ 4 * R ^ (3 / 2 : ℝ) := mul_le_mul_of_nonneg_right h2r (Real.rpow_nonneg (by linarith) _)
      calc Y ^ (3 / 2 : ℝ) * Real.exp (-(Y ^ 2 / 2))
          ≤ (4 * R ^ (3 / 2 : ℝ)) * ((1 / 2000 : ℝ) * Real.exp (-(R ^ 2 / 2))) :=
            mul_le_mul hpow_le hexp (Real.exp_pos _).le (by positivity)
        _ = (1 / 500 : ℝ) * R ^ (3 / 2 : ℝ) * Real.exp (-(R ^ 2 / 2)) := by ring
        _ ≤ (1 / 100 : ℝ) * R ^ (3 / 2 : ℝ) * Real.exp (-(R ^ 2 / 2)) := by
            gcongr
            norm_num
    have hGYR : (99 / 100 : ℝ) * R ^ (3 / 2 : ℝ) * Real.exp (-(R ^ 2 / 2)) ≤ G Y - G R := by
      dsimp [G]
      linarith
    have h9 : (89 / 100 : ℝ) * R ^ (3 / 2 : ℝ) * Real.exp (-(R ^ 2 / 2)) ≤
        (9 / 10 : ℝ) * (G Y - G R) := by
      have hnonneg : 0 ≤ R ^ (3 / 2 : ℝ) * Real.exp (-(R ^ 2 / 2)) := by positivity
      nlinarith
    linarith
  have hf₁_lower : ∀ R, X ≤ R →
      (88 / 100 : ℝ) * R ^ (1 / 2 : ℝ) * Real.exp (-(R ^ 2 / 2)) ≤ -f₁ R := by
    intro R hR
    let Y : ℝ := R + 2
    have hRY : R ≤ Y := by linarith
    have hR1000 : 1000 ≤ R := (le_max_right X0 1000).trans hR
    have hderiv : ∀ t ∈ Set.uIcc R Y, HasDerivAt f₁ (f₂ t) t := fun t ht => by
      rw [Set.uIcc_of_le hRY] at ht
      exact hf₁_deriv t (lt_of_lt_of_le hX_pos (hR.trans ht.1))
    have hint : IntervalIntegrable f₂ MeasureTheory.volume R Y :=
      (hf₂_cont.mono (fun t ht => lt_of_lt_of_le hX_pos (hR.trans ht.1))).intervalIntegrable_of_Icc hRY
    have hsub := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
    have hf₁Y := hf₁_nonpos Y (hR.trans hRY)
    have hf₁_int : ∫ t in R..Y, f₂ t ≤ -f₁ R := by linarith
    let G₁ : ℝ → ℝ := fun t => -(t ^ (1 / 2 : ℝ) * Real.exp (-(t ^ 2 / 2)))
    let g₁ : ℝ → ℝ := fun t =>
      (t ^ (3 / 2 : ℝ) - (1 / 2 : ℝ) * t ^ (-(1 / 2 : ℝ))) * Real.exp (-(t ^ 2 / 2))
    have hG₁_deriv : ∀ t ∈ Set.uIcc R Y, HasDerivAt G₁ (g₁ t) t := by
      intro t ht
      rw [Set.uIcc_of_le hRY] at ht
      have ht0 : 0 < t := lt_of_lt_of_le hX_pos (hR.trans ht.1)
      have h1 : HasDerivAt (fun s : ℝ => s ^ (1 / 2 : ℝ)) ((1 / 2 : ℝ) * t ^ (1 / 2 - 1 : ℝ)) t :=
        Real.hasDerivAt_rpow_const (Or.inl ht0.ne')
      have hpoly : HasDerivAt (fun s : ℝ => -(s ^ 2 / 2)) (-t) t :=
        (((hasDerivAt_pow 2 t).div_const 2).fun_neg).congr_deriv (by ring)
      have hprod := (h1.mul hpoly.exp).fun_neg
      refine hprod.congr_deriv ?_
      have hpow1 : t ^ (1 / 2 - 1 : ℝ) = t ^ (-(1 / 2 : ℝ)) := by norm_num
      have hpow2 : t ^ (1 / 2 : ℝ) * t = t ^ (3 / 2 : ℝ) := by
        rw [← Real.rpow_add_one ht0.ne']
        norm_num
      rw [hpow1]
      dsimp [g₁]
      calc -((1 / 2 : ℝ) * t ^ (-(1 / 2 : ℝ)) * Real.exp (-(t ^ 2 / 2)) +
            t ^ (1 / 2 : ℝ) * (Real.exp (-(t ^ 2 / 2)) * -t))
          = (t ^ (1 / 2 : ℝ) * t - (1 / 2 : ℝ) * t ^ (-(1 / 2 : ℝ))) * Real.exp (-(t ^ 2 / 2)) := by ring
        _ = (t ^ (3 / 2 : ℝ) - (1 / 2 : ℝ) * t ^ (-(1 / 2 : ℝ))) * Real.exp (-(t ^ 2 / 2)) := by
            rw [hpow2]
    have hg₁_cont : ContinuousOn g₁ (Set.Icc R Y) := fun t ht => by
      have ht0 : 0 < t := lt_of_lt_of_le hX_pos (hR.trans ht.1)
      have h1 : ContinuousAt (fun s : ℝ => s ^ (3 / 2 : ℝ)) t :=
        continuousAt_id.rpow_const (Or.inl ht0.ne')
      have h2 : ContinuousAt (fun s : ℝ => (1 / 2 : ℝ) * s ^ (-(1 / 2 : ℝ))) t :=
        continuousAt_const.mul (continuousAt_id.rpow_const (Or.inl ht0.ne'))
      have h3 : ContinuousAt (fun s : ℝ => Real.exp (-(s ^ 2 / 2))) t :=
        ((continuous_id.pow 2).div_const 2).neg.rexp.continuousAt
      exact ((h1.sub h2).mul h3).continuousWithinAt
    have hint_g₁ : IntervalIntegrable g₁ MeasureTheory.volume R Y :=
      hg₁_cont.intervalIntegrable_of_Icc hRY
    have hmono : ∫ t in R..Y, (89 / 100 : ℝ) * g₁ t ≤ ∫ t in R..Y, f₂ t := by
      refine intervalIntegral.integral_mono_on hRY (hint_g₁.const_mul _) hint fun t ht => ?_
      have ht0 : 0 < t := lt_of_lt_of_le hX_pos (hR.trans ht.1)
      have hg₁_le : g₁ t ≤ t ^ (3 / 2 : ℝ) * Real.exp (-(t ^ 2 / 2)) := by
        have hnonneg : 0 ≤ (1 / 2 : ℝ) * t ^ (-(1 / 2 : ℝ)) := by positivity
        dsimp [g₁]
        nlinarith [Real.exp_pos (-(t ^ 2 / 2))]
      calc (89 / 100 : ℝ) * g₁ t
          ≤ (89 / 100 : ℝ) * (t ^ (3 / 2 : ℝ) * Real.exp (-(t ^ 2 / 2))) :=
            mul_le_mul_of_nonneg_left hg₁_le (by norm_num)
        _ = (89 / 100 : ℝ) * t ^ (3 / 2 : ℝ) * Real.exp (-(t ^ 2 / 2)) := by ring
        _ ≤ f₂ t := hf₂_lower t (hR.trans ht.1)
    have hftc : ∫ t in R..Y, (89 / 100 : ℝ) * g₁ t = (89 / 100 : ℝ) * (G₁ Y - G₁ R) := by
      rw [intervalIntegral.integral_const_mul,
        intervalIntegral.integral_eq_sub_of_hasDerivAt hG₁_deriv hint_g₁]
    have hY_bound : Y ^ (1 / 2 : ℝ) * Real.exp (-(Y ^ 2 / 2)) ≤
        (1 / 100 : ℝ) * R ^ (1 / 2 : ℝ) * Real.exp (-(R ^ 2 / 2)) := by
      have hexp := exp_sub_sq_half_le hR1000 (le_refl Y)
      have hpow_le : Y ^ (1 / 2 : ℝ) ≤ 2 * R ^ (1 / 2 : ℝ) := by
        have hY_le : Y ≤ 2 * R := by dsimp [Y]; linarith
        have h2r : (2 : ℝ) ^ (1 / 2 : ℝ) ≤ 2 := by
          have h := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) (by norm_num : (1 / 2 : ℝ) ≤ 1)
          norm_num at h
          exact h
        calc Y ^ (1 / 2 : ℝ)
            ≤ (2 * R) ^ (1 / 2 : ℝ) := Real.rpow_le_rpow (by linarith) hY_le (by norm_num)
          _ = (2 : ℝ) ^ (1 / 2 : ℝ) * R ^ (1 / 2 : ℝ) := Real.mul_rpow (by norm_num) (by linarith)
          _ ≤ 2 * R ^ (1 / 2 : ℝ) := mul_le_mul_of_nonneg_right h2r (Real.rpow_nonneg (by linarith) _)
      calc Y ^ (1 / 2 : ℝ) * Real.exp (-(Y ^ 2 / 2))
          ≤ (2 * R ^ (1 / 2 : ℝ)) * ((1 / 2000 : ℝ) * Real.exp (-(R ^ 2 / 2))) :=
            mul_le_mul hpow_le hexp (Real.exp_pos _).le (by positivity)
        _ = (1 / 1000 : ℝ) * R ^ (1 / 2 : ℝ) * Real.exp (-(R ^ 2 / 2)) := by ring
        _ ≤ (1 / 100 : ℝ) * R ^ (1 / 2 : ℝ) * Real.exp (-(R ^ 2 / 2)) := by
            gcongr
            norm_num
    have hGYR : (99 / 100 : ℝ) * R ^ (1 / 2 : ℝ) * Real.exp (-(R ^ 2 / 2)) ≤ G₁ Y - G₁ R := by
      dsimp [G₁]
      linarith
    have h88 : (88 / 100 : ℝ) * R ^ (1 / 2 : ℝ) * Real.exp (-(R ^ 2 / 2)) ≤
        (89 / 100 : ℝ) * (G₁ Y - G₁ R) := by
      have hnonneg : 0 ≤ R ^ (1 / 2 : ℝ) * Real.exp (-(R ^ 2 / 2)) := by positivity
      nlinarith
    linarith
  let w : ℝ → ℝ := fun x => Real.exp (x ^ 2 / 2)
  let w₁ : ℝ → ℝ := fun x => x * Real.exp (x ^ 2 / 2)
  let w₂ : ℝ → ℝ := fun x => (x ^ 2 + 1) * Real.exp (x ^ 2 / 2)
  let w₃ : ℝ → ℝ := fun x => (x ^ 3 + 3 * x) * Real.exp (x ^ 2 / 2)
  have hw_deriv : ∀ x : ℝ, HasDerivAt w (w₁ x) x := fun x =>
    (((hasDerivAt_pow 2 x).div_const 2).exp).congr_deriv (by dsimp [w₁]; ring)
  have hw₁_deriv : ∀ x : ℝ, HasDerivAt w₁ (w₂ x) x := fun x =>
    ((hasDerivAt_id x).mul (hw_deriv x)).congr_deriv (by dsimp [w₂]; ring)
  have hw₂_deriv : ∀ x : ℝ, HasDerivAt w₂ (w₃ x) x := fun x =>
    ((((hasDerivAt_pow 2 x).add (hasDerivAt_const x (1 : ℝ))).mul (hw_deriv x))).congr_deriv
      (by dsimp [w₁, w₃]; ring)
  let B : ℝ → ℝ := fun x => f₂ x * w x - f₁ x * w₁ x + f x * w₂ x
  have hB_deriv : ∀ x : ℝ, 0 < x → HasDerivAt B (3 * x * Real.exp (x ^ 2 / 2) * f x) x :=
    fun x hx => by
      have hd := (((hf₂_deriv x hx).mul (hw_deriv x)).sub ((hf₁_deriv x hx).mul (hw₁_deriv x))).add
        ((hf_deriv x hx).mul (hw₂_deriv x))
      refine hd.congr_deriv ?_
      rw [hf₃_eq x hx]
      dsimp [w, w₁, w₂, w₃]
      ring
  let R : ℝ := max X (10 * |B X| + 1000)
  have hXR : X ≤ R := le_max_left _ _
  have hR_large : 10 * |B X| + 1000 ≤ R := le_max_right _ _
  have hR_pos : 0 < R := hX_pos.trans_le hXR
  have hB_upper : B R ≤ B X + (22 / 10 : ℝ) * R ^ (3 / 2 : ℝ) := by
    have hderiv : ∀ t ∈ Set.uIcc X R, HasDerivAt B (3 * t * Real.exp (t ^ 2 / 2) * f t) t :=
      fun t ht => by
        rw [Set.uIcc_of_le hXR] at ht
        exact hB_deriv t (hX_pos.trans_le ht.1)
    have hint_B : IntervalIntegrable (fun t => 3 * t * Real.exp (t ^ 2 / 2) * f t)
        MeasureTheory.volume X R := by
      refine ContinuousOn.intervalIntegrable_of_Icc hXR fun t ht => ?_
      have ht0 : 0 < t := hX_pos.trans_le ht.1
      have hrexp : ContinuousAt (fun s : ℝ => Real.exp (s ^ 2 / 2)) t :=
        ((continuous_id.pow 2).div_const 2).rexp.continuousAt
      exact (((continuousAt_const.mul continuousAt_id).mul hrexp).mul
        (hf_cont.continuousOn.continuousAt (isOpen_Ioi.mem_nhds ht0))).continuousWithinAt
    have hsub := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint_B
    let H : ℝ → ℝ := fun t => (22 / 10 : ℝ) * t ^ (3 / 2 : ℝ)
    let h : ℝ → ℝ := fun t => (33 / 10 : ℝ) * t ^ (1 / 2 : ℝ)
    have hH_deriv : ∀ t ∈ Set.uIcc X R, HasDerivAt H (h t) t := fun t ht => by
      rw [Set.uIcc_of_le hXR] at ht
      have ht0 : 0 < t := hX_pos.trans_le ht.1
      have h1 := (Real.hasDerivAt_rpow_const (Or.inl ht0.ne') (p := (3 / 2 : ℝ))).const_mul
        (22 / 10 : ℝ)
      refine h1.congr_deriv ?_
      have hpow : t ^ (3 / 2 - 1 : ℝ) = t ^ (1 / 2 : ℝ) := by norm_num
      dsimp [h]
      rw [hpow]
      ring
    have hh_cont : ContinuousOn h (Set.Icc X R) := fun t ht => by
      have ht0 : 0 < t := hX_pos.trans_le ht.1
      exact (continuousAt_const.mul (continuousAt_id.rpow_const (Or.inl ht0.ne'))).continuousWithinAt
    have hint_h : IntervalIntegrable h MeasureTheory.volume X R :=
      hh_cont.intervalIntegrable_of_Icc hXR
    have hmono : ∫ t in X..R, 3 * t * Real.exp (t ^ 2 / 2) * f t ≤ ∫ t in X..R, h t := by
      refine intervalIntegral.integral_mono_on hXR hint_B hint_h fun t ht => ?_
      have ht0 : 0 < t := hX_pos.trans_le ht.1
      have hft := (hband t ht.1).2
      have hpow : t * t ^ (-(1 / 2 : ℝ)) = t ^ (1 / 2 : ℝ) := by
        rw [← Real.rpow_one_add' ht0.le (by norm_num)]
        norm_num
      have hexp_cancel : Real.exp (t ^ 2 / 2) * Real.exp (-(t ^ 2 / 2)) = 1 := by
        rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
      calc 3 * t * Real.exp (t ^ 2 / 2) * f t
          ≤ 3 * t * Real.exp (t ^ 2 / 2) * ((11 / 10 : ℝ) * p t) :=
            mul_le_mul_of_nonneg_left hft (by positivity)
        _ = (33 / 10 : ℝ) * (t * t ^ (-(1 / 2 : ℝ))) *
              (Real.exp (t ^ 2 / 2) * Real.exp (-(t ^ 2 / 2))) := by
            dsimp [p]; ring
        _ = h t := by rw [hpow, hexp_cancel, mul_one]
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hH_deriv hint_h
    have hHX_nonneg : 0 ≤ H X := by
      dsimp [H]
      exact mul_nonneg (by norm_num) (Real.rpow_nonneg hX_pos.le _)
    dsimp [H] at hftc hHX_nonneg
    linarith
  have hB_lower : (267 / 100 : ℝ) * R ^ (3 / 2 : ℝ) ≤ B R := by
    have hexp_cancel : Real.exp (-(R ^ 2 / 2)) * Real.exp (R ^ 2 / 2) = 1 := by
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    have h1 : (89 / 100 : ℝ) * R ^ (3 / 2 : ℝ) ≤ f₂ R * w R := by
      have hf2 := hf₂_lower R hXR
      calc (89 / 100 : ℝ) * R ^ (3 / 2 : ℝ)
          = ((89 / 100 : ℝ) * R ^ (3 / 2 : ℝ) * Real.exp (-(R ^ 2 / 2))) * Real.exp (R ^ 2 / 2) := by
            rw [mul_assoc, hexp_cancel, mul_one]
        _ ≤ f₂ R * w R := mul_le_mul_of_nonneg_right hf2 (Real.exp_pos _).le
    have h2 : (88 / 100 : ℝ) * R ^ (3 / 2 : ℝ) ≤ -(f₁ R * w₁ R) := by
      have hf1 := hf₁_lower R hXR
      have hpow : R ^ (1 / 2 : ℝ) * R = R ^ (3 / 2 : ℝ) := by
        rw [← Real.rpow_add_one hR_pos.ne']
        norm_num
      calc (88 / 100 : ℝ) * R ^ (3 / 2 : ℝ)
          = ((88 / 100 : ℝ) * R ^ (1 / 2 : ℝ) * Real.exp (-(R ^ 2 / 2))) * (R * Real.exp (R ^ 2 / 2)) := by
            rw [← hpow]
            calc (88 / 100 : ℝ) * (R ^ (1 / 2 : ℝ) * R)
                = ((88 / 100 : ℝ) * (R ^ (1 / 2 : ℝ) * R)) *
                    (Real.exp (-(R ^ 2 / 2)) * Real.exp (R ^ 2 / 2)) := by
                  rw [hexp_cancel, mul_one]
              _ = ((88 / 100 : ℝ) * R ^ (1 / 2 : ℝ) * Real.exp (-(R ^ 2 / 2))) *
                    (R * Real.exp (R ^ 2 / 2)) := by ring
        _ ≤ (-f₁ R) * w₁ R :=
            mul_le_mul_of_nonneg_right hf1 (mul_nonneg hR_pos.le (Real.exp_pos _).le)
        _ = -(f₁ R * w₁ R) := by ring
    have h3 : (90 / 100 : ℝ) * R ^ (3 / 2 : ℝ) ≤ f R * w₂ R := by
      have hf0 := (hband R hXR).1
      have hpow : R ^ (-(1 / 2 : ℝ)) * R ^ 2 = R ^ (3 / 2 : ℝ) := by
        rw [← Real.rpow_natCast R 2, ← Real.rpow_add hR_pos]
        norm_num
      have hR_le : R ^ 2 ≤ R ^ 2 + 1 := by linarith
      calc (90 / 100 : ℝ) * R ^ (3 / 2 : ℝ)
          = (9 / 10 : ℝ) * (R ^ (-(1 / 2 : ℝ)) * R ^ 2) *
              (Real.exp (-(R ^ 2 / 2)) * Real.exp (R ^ 2 / 2)) := by
            rw [hpow, hexp_cancel, mul_one]
            ring
        _ = ((9 / 10 : ℝ) * p R) * (R ^ 2 * Real.exp (R ^ 2 / 2)) := by
            dsimp [p]; ring
        _ ≤ ((9 / 10 : ℝ) * p R) * w₂ R := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            dsimp [w₂]
            exact mul_le_mul_of_nonneg_right hR_le (Real.exp_pos _).le
        _ ≤ f R * w₂ R := by
            refine mul_le_mul_of_nonneg_right hf0 ?_
            dsimp [w₂]
            exact mul_nonneg (by positivity) (Real.exp_pos _).le
    dsimp [B]
    linarith
  have hR_le_rpow : R ≤ R ^ (3 / 2 : ℝ) := by
    have hR1 : 1 ≤ R := by linarith [abs_nonneg (B X)]
    have h := Real.rpow_le_rpow_of_exponent_le hR1 (by norm_num : (1 : ℝ) ≤ 3 / 2)
    simpa using h
  have hBX_le : B X ≤ |B X| := le_abs_self _
  linarith [abs_nonneg (B X)]
