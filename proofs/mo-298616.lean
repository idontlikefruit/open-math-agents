import OMAStatements.S_mo_298616
import Mathlib

open MeasureTheory
theorem OMA.solution : type_of% @OMA.S_mo_298616.main := by
  intro σ μ g hs hm hg hn β a c d p q M v f
  have hp : Continuous p := (continuous_const.mul hm).div (hs.pow 2) (fun x => pow_ne_zero _ (hn x))
  have hq : Continuous q := (continuous_const.mul (continuous_const.sub hg)).div (hs.pow 2) (fun x => pow_ne_zero _ (hn x))
  have hM (x : ℝ) : HasDerivAt M (M x * p x) x := (hp.integral_hasStrictDerivAt a x).hasDerivAt.exp
  have hMc : Continuous M := continuous_iff_continuousAt.mpr fun x => (hM x).continuousAt
  have hMn (x : ℝ) : M x ≠ 0 := Real.exp_ne_zero _
  have hv (x : ℝ) : HasDerivAt v (q x - p x * v x) x := by
    convert ((((hMc.mul hq).integral_hasStrictDerivAt a x).hasDerivAt.const_add d).div (hM x) (hMn x)) using 1 <;> try rfl
    simp only [v, Pi.mul_apply]
    field_simp [hMn x]
  have hvc : Continuous v := continuous_iff_continuousAt.mpr fun x => (hv x).continuousAt
  have hf : deriv f = v := funext fun x => ((hvc.integral_hasStrictDerivAt a x).hasDerivAt.const_add c).deriv
  refine ⟨?_, ?_, ?_⟩
  · simp [f]
  · simp [hf, v, M]
  · intro x
    rw [hf, (hv x).deriv]
    dsimp only [p, q]
    field_simp [hn x]
    ring
