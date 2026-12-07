import OMAStatements.S_mo_344237
import Mathlib

/-!
The statement is false. Take `n = 1`, `ε = 1`, `S = 0`, `A = (I)`, eigenvalue `I` and the standard
basis. The ODE becomes `x' = -x / t`, so `t • x t` has zero derivative and is a constant `c` on
`(0, 1)`. Since `‖t ^ (-I)‖ = 1`, the norm of `t • (t ^ (-I) • x t)` equals `‖c‖`, while it tends
to `0 · ‖v‖ = 0`; hence `c = 0`, so `x t = 0` near `0` and the limit `v` would be `0`.
-/

open Filter Topology in
open scoped Matrix.Norms.Frobenius in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_344237.main) := by
  intro h
  let A : Matrix (Fin 1) (Fin 1) ℂ := Matrix.of ![![Complex.I]]
  have hA : ∀ w : Fin 1 → ℂ, A.mulVec w = Complex.I • w := by
    intro w
    ext i
    fin_cases i
    simp [A, Matrix.mulVec, dotProduct]
  have hAc : A.conjTranspose = -A := by
    ext i j
    fin_cases i
    fin_cases j
    simp [A]
  obtain ⟨x, -, hder, hlim⟩ := h 1 1 one_pos A (fun _ => 0) hAc (fun _ _ => by simp)
    analyticOnNhd_const (fun _ => Complex.I) (Pi.basisFun ℂ (Fin 1))
    (Function.injective_of_subsingleton _) (fun _ => hA _)
  have hderiv : ∀ t ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt (fun s : ℝ => s • x 0 s) 0 t := by
    intro t ht
    have h1 := (hasDerivAt_id t).smul (hder 0 t ht)
    have ht0 : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 ht.1.ne'
    have hs : (t : ℂ) * (Complex.I / (t : ℂ)) * Complex.I = -1 := by
      linear_combination (Complex.I * Complex.I) * mul_inv_cancel₀ ht0 + Complex.I_mul_I
    refine h1.congr_deriv ?_
    show t • ((Complex.I / (t : ℂ)) • A.mulVec (x 0 t) +
      Complex.I • (0 : Matrix (Fin 1) (Fin 1) ℂ).mulVec (x 0 t)) + (1 : ℝ) • x 0 t = 0
    rw [hA, Matrix.zero_mulVec, smul_zero, add_zero, one_smul, ← Complex.coe_smul, smul_smul,
      smul_smul, hs, neg_one_smul, neg_add_cancel]
  have hcst : ∀ t ∈ Set.Ioo (0 : ℝ) 1, t • x 0 t = (1 / 2 : ℝ) • x 0 (1 / 2) := fun t ht =>
    isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
      (fun s hs => (hderiv s hs).differentiableAt.differentiableWithinAt)
      (fun s hs => (hderiv s hs).deriv) ht ⟨by norm_num, by norm_num⟩
  have hl0 : Tendsto (fun t : ℝ => (t : ℂ) ^ (-Complex.I) • x 0 t) (𝓝[>] 0)
      (𝓝 (Pi.basisFun ℂ (Fin 1) 0)) := hlim 0
  have ht : Tendsto (fun t : ℝ => t) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have hT := (ht.smul hl0).norm
  have hev : (fun t : ℝ => ‖t • ((t : ℂ) ^ (-Complex.I) • x 0 t)‖) =ᶠ[𝓝[>] 0]
      fun _ => ‖(1 / 2 : ℝ) • x 0 (1 / 2)‖ := by
    filter_upwards [Ioo_mem_nhdsGT one_pos] with t ht
    rw [smul_comm, norm_smul, Complex.norm_cpow_eq_rpow_re_of_pos ht.1, hcst t ht]
    simp
  have hc := tendsto_nhds_unique (hT.congr' hev) tendsto_const_nhds
  rw [zero_smul, norm_zero] at hc
  have hc0 := norm_eq_zero.1 hc.symm
  have hy0 : ∀ t ∈ Set.Ioo (0 : ℝ) 1, x 0 t = 0 := fun t ht => by
    have h1 := hcst t ht
    rw [hc0] at h1
    exact (smul_eq_zero.1 h1).resolve_left ht.1.ne'
  have hev2 : (fun t : ℝ => (t : ℂ) ^ (-Complex.I) • x 0 t) =ᶠ[𝓝[>] 0] fun _ => 0 := by
    filter_upwards [Ioo_mem_nhdsGT one_pos] with t ht
    rw [hy0 t ht, smul_zero]
  exact (Pi.basisFun ℂ (Fin 1)).ne_zero 0 (tendsto_nhds_unique (hl0.congr' hev2) tendsto_const_nhds)
