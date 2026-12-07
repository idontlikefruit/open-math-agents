import OMAStatements.S_mo_242796
import Mathlib

namespace OMA.P_mo_242796

open OMA.S_mo_242796
open MeasureTheory Set
open scoped ContDiff

private theorem smooth_space_slice {u : ℝ → ℝ → ℝ}
    (hu : ContDiff ℝ ∞ (Function.uncurry u)) (t : ℝ) :
    ContDiff ℝ ∞ (fun x => u x t) :=
  hu.comp (contDiff_prodMk_left t)

private theorem smooth_time_slice {u : ℝ → ℝ → ℝ}
    (hu : ContDiff ℝ ∞ (Function.uncurry u)) (x : ℝ) :
    ContDiff ℝ ∞ (u x) :=
  hu.comp (contDiff_prodMk_right x)

private noncomputable def dt (u : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ :=
  deriv (u x) t

private theorem smooth_dx {u : ℝ → ℝ → ℝ}
    (hu : ContDiff ℝ ∞ (Function.uncurry u)) : ContDiff ℝ ∞ (Function.uncurry (dx u)) := by
  have heq : Function.uncurry (dx u) =
      fun p => fderiv ℝ (Function.uncurry u) p ((1, 0) : ℝ × ℝ) := by
    funext p
    have hline : HasDerivAt (fun x : ℝ => (x, p.2)) (1, 0) p.1 :=
      (hasDerivAt_id' p.1).prodMk (hasDerivAt_const p.1 p.2)
    exact ((hu.differentiable (by simp) p).hasFDerivAt.comp_hasDerivAt p.1 hline).deriv
  rw [heq]
  exact (contDiff_infty_iff_fderiv.mp hu).2.clm_apply contDiff_const

private theorem smooth_dt {u : ℝ → ℝ → ℝ}
    (hu : ContDiff ℝ ∞ (Function.uncurry u)) : ContDiff ℝ ∞ (Function.uncurry (dt u)) := by
  have heq : Function.uncurry (dt u) =
      fun p => fderiv ℝ (Function.uncurry u) p ((0, 1) : ℝ × ℝ) := by
    funext p
    have hline : HasDerivAt (fun t : ℝ => (p.1, t)) (0, 1) p.2 :=
      (hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id' p.2)
    exact ((hu.differentiable (by simp) p).hasFDerivAt.comp_hasDerivAt p.2 hline).deriv
  rw [heq]
  exact (contDiff_infty_iff_fderiv.mp hu).2.clm_apply contDiff_const

private theorem periodic_dx {u : ℝ → ℝ → ℝ} {t L : ℝ}
    (hp : Function.Periodic (fun x => u x t) L) :
    Function.Periodic (fun x => dx u x t) L := by
  intro x
  change deriv (fun y => u y t) (x + L) = deriv (fun y => u y t) x
  rw [← deriv_comp_add_const, hp.funext]

private noncomputable def momentum (u : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ :=
  u x t - dx (dx u) x t

private noncomputable def flux (u : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ :=
  u x t * dx (dx u) x t + dx u x t ^ 2 - (4 / 3) * u x t ^ 3

private theorem flux_derivative {u : ℝ → ℝ → ℝ}
    (hu : ContDiff ℝ ∞ (Function.uncurry u)) (x t : ℝ) :
    HasDerivAt (fun y => flux u y t)
      (u x t * dx (dx (dx u)) x t + 3 * dx u x t * dx (dx u) x t -
        4 * u x t ^ 2 * dx u x t) x := by
  have h0 : HasDerivAt (fun y => u y t) (dx u x t) x :=
    ((smooth_space_slice hu t).differentiable (by simp) x).hasDerivAt
  have h1 : HasDerivAt (fun y => dx u y t) (dx (dx u) x t) x :=
    ((smooth_space_slice (smooth_dx hu) t).differentiable (by simp) x).hasDerivAt
  have h2 : HasDerivAt (fun y => dx (dx u) y t) (dx (dx (dx u)) x t) x :=
    ((smooth_space_slice (smooth_dx (smooth_dx hu)) t).differentiable
      (by simp) x).hasDerivAt
  have hvalue :
      dx u x t * dx (dx u) x t + u x t * dx (dx (dx u)) x t +
          2 * dx u x t ^ 1 * dx (dx u) x t - (4 / 3) * (3 * u x t ^ 2 * dx u x t) =
        u x t * dx (dx (dx u)) x t + 3 * dx u x t * dx (dx u) x t -
          4 * u x t ^ 2 * dx u x t := by ring
  rw [← hvalue]
  exact ((h0.mul h2).add (h1.pow 2)).sub ((h0.pow 3).const_mul (4 / 3))

private theorem integral_momentum {u : ℝ → ℝ → ℝ} {L t : ℝ}
    (hu : ContDiff ℝ ∞ (Function.uncurry u)) (hp : Function.Periodic (fun x => u x t) L) :
    (∫ x in (0 : ℝ)..L, momentum u x t) = ∫ x in (0 : ℝ)..L, u x t := by
  have hs := smooth_space_slice (smooth_dx hu) t
  have hper : dx u L t = dx u 0 t := by simpa using periodic_dx hp 0
  have hz : (∫ x in (0 : ℝ)..L, dx (dx u) x t) = 0 := by
    change (∫ x in (0 : ℝ)..L, deriv (fun y => dx u y t) x) = 0
    rw [intervalIntegral.integral_deriv_of_contDiffOn_uIcc
      (hs.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)).contDiffOn, hper, sub_self]
  unfold momentum
  rw [intervalIntegral.integral_sub
    ((smooth_space_slice hu t).continuous.intervalIntegrable 0 L)
    ((smooth_space_slice (smooth_dx (smooth_dx hu)) t).continuous.intervalIntegrable 0 L),
    hz, sub_zero]

private theorem integral_momentum_change {u : ℝ → ℝ → ℝ} {L a b : ℝ}
    (hu : ContDiff ℝ ∞ (Function.uncurry u))
    (hp : ∀ t, Function.Periodic (fun x => u x t) L)
    (he : ∀ t ∈ uIcc a b, Equation u t) :
    (∫ x in (0 : ℝ)..L, momentum u x b) =
      ∫ x in (0 : ℝ)..L, momentum u x a := by
  have hm : ContDiff ℝ ∞ (Function.uncurry (momentum u)) :=
    hu.sub (smooth_dx (smooth_dx hu))
  have hdt := smooth_dt hm
  have hzero (t : ℝ) (ht : t ∈ uIcc a b) : (∫ x in (0 : ℝ)..L, dt (momentum u) x t) = 0 := by
    have hf (x : ℝ) : HasDerivAt (fun y => flux u y t) (dt (momentum u) x t) x := by
      change HasDerivAt (fun y => flux u y t) (deriv (fun s => u x s - dx (dx u) x s) t) x
      rw [he t ht x]
      exact flux_derivative hu x t
    have hperiod : flux u L t = flux u 0 t := by
      have h0 : u L t = u 0 t := by simpa using hp t 0
      have h1 : dx u L t = dx u 0 t := by simpa using periodic_dx (hp t) 0
      have h2 : dx (dx u) L t = dx (dx u) 0 t := by
        simpa using periodic_dx (periodic_dx (hp t)) 0
      simp only [flux, h0, h1, h2]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hf x)
      ((smooth_space_slice hdt t).continuous.intervalIntegrable 0 L), hperiod, sub_self]
  have hintegrable :
      IntegrableOn (Function.uncurry (dt (momentum u)))
        (uIoc (0 : ℝ) L ×ˢ uIoc a b) :=
    (hdt.continuous.continuousOn.integrableOn_compact (isCompact_uIcc.prod isCompact_uIcc)).mono_set
      (Set.prod_mono uIoc_subset_uIcc uIoc_subset_uIcc)
  have htime (x : ℝ) : (∫ t in a..b, dt (momentum u) x t) =
      momentum u x b - momentum u x a :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t _ => ((smooth_time_slice hm x).differentiable (by simp) t).hasDerivAt)
      ((smooth_time_slice hdt x).continuous.intervalIntegrable a b)
  apply sub_eq_zero.mp
  rw [← intervalIntegral.integral_sub
    ((smooth_space_slice hm b).continuous.intervalIntegrable 0 L)
    ((smooth_space_slice hm a).continuous.intervalIntegrable 0 L)]
  simp_rw [← htime]
  rw [intervalIntegral_intervalIntegral_swap hintegrable]
  calc
    _ = ∫ _ in a..b, (0 : ℝ) := intervalIntegral.integral_congr (fun t ht => hzero t ht)
    _ = 0 := by simp

private theorem order_zero_integral (L : ℝ) (u : ℝ → ℝ → ℝ) (t : ℝ) :
    conservedIntegral (n := 0) (fun f => f 0) L u t = ∫ x in (0 : ℝ)..L, u x t := by
  simp [conservedIntegral, iteratedDeriv_zero]

private theorem constant_equation (c : ℝ) (t : ℝ) : Equation (fun _ _ => c) t := by
  intro x
  simp [dx]

end OMA.P_mo_242796

open OMA.S_mo_242796 OMA.P_mo_242796 in
theorem OMA.solution : type_of% @OMA.S_mo_242796.main := by
  refine ⟨0, fun f => f 0, contDiff_apply ℝ ℝ 0, ?_⟩
  intro L hL
  constructor
  · intro u a b hu hp he
    rw [order_zero_integral, order_zero_integral, ← integral_momentum hu (hp a),
      ← integral_momentum hu (hp b)]
    exact (integral_momentum_change hu hp he).symm
  · refine ⟨fun _ _ => 0, fun _ _ => 1, contDiff_const, contDiff_const, ?_, ?_⟩
    · exact fun t => ⟨fun _ => rfl, fun _ => rfl, constant_equation 0 t, constant_equation 1 t⟩
    · rw [order_zero_integral, order_zero_integral]
      simpa [intervalIntegral.integral_const] using hL.ne
