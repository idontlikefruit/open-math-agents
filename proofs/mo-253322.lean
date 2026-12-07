import OMAStatements.S_mo_253322
import Mathlib

/-!
The real part of the Chern form at `(z, v)` is the directional derivative of `h` divided by
`2 h z`, so the form vanishes identically exactly when the real derivative of `h` vanishes
everywhere, that is when `h` is constant (a normed space is connected). For the second
statement take `h z = exp (re z)`: its derivative at `0` in the direction `1` equals `1`, so the
real part of the Chern form at `(0, 1)` is `1 / 2`.
-/

private lemma mo_253322_re (a b : ℝ) : ((a : ℂ) - Complex.I * (b : ℂ)).re = a := by
  simp

theorem OMA.solution : type_of% @OMA.S_mo_253322.main := by
  refine ⟨?_, ?_⟩
  · intro E _ _ h hdiff hpos
    constructor
    · intro H
      have hzero : ∀ z, fderiv ℝ h z = 0 := by
        intro z
        refine ContinuousLinearMap.ext fun v => ?_
        have h1 := congrArg Complex.re (H z v)
        unfold OMA.S_mo_253322.chernForm at h1
        rw [mo_253322_re, Complex.zero_re] at h1
        exact (div_eq_zero_iff.1 h1).resolve_right (mul_pos two_pos (hpos z)).ne'
      exact ⟨h 0, fun z => is_const_of_fderiv_eq_zero hdiff hzero z 0⟩
    · rintro ⟨c, hc⟩ z v
      have hh : h = fun _ => c := funext hc
      have hf : fderiv ℝ h z = 0 := by
        rw [hh]
        exact fderiv_const_apply c
      unfold OMA.S_mo_253322.chernForm
      rw [hf]
      simp
  · refine ⟨fun z : ℂ => Real.exp z.re, Real.contDiff_exp.comp Complex.reCLM.contDiff,
      fun _ => Real.exp_pos _, 0, 1, ?_⟩
    have hd : HasFDerivAt (fun z : ℂ => Real.exp z.re)
        (Real.exp (Complex.reCLM (0 : ℂ)) • Complex.reCLM) 0 :=
      (Real.hasDerivAt_exp _).comp_hasFDerivAt (0 : ℂ) Complex.reCLM.hasFDerivAt
    have hval : fderiv ℝ (fun z : ℂ => Real.exp z.re) 0 1 = 1 := by
      rw [hd.fderiv]
      simp
    intro h0
    have h1 := congrArg Complex.re h0
    unfold OMA.S_mo_253322.chernForm at h1
    rw [mo_253322_re, Complex.zero_re, hval] at h1
    simp at h1
