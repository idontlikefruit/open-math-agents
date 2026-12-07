import OMAStatements.S_mo_220359
import Mathlib

/-!
If the determinant u.re * v.im - u.im * v.re is positive then u is nonzero, and the imaginary
part of v / u is that determinant divided by normSq u. Conversely the determinant of
(u, u * τ) is normSq u * τ.im.
-/

theorem OMA.solution : type_of% @OMA.S_mo_220359.main := by
  refine ⟨fun u v h => ?_, fun u τ hu hτ => ?_⟩
  · have hu : u ≠ 0 := by
      rintro rfl
      simp at h
    have hn : 0 < Complex.normSq u := Complex.normSq_pos.2 hu
    refine ⟨hu, ?_, mul_div_cancel₀ v hu⟩
    rw [Complex.div_im]
    have e : v.im * u.re / Complex.normSq u - v.re * u.im / Complex.normSq u
        = (u.re * v.im - u.im * v.re) / Complex.normSq u := by ring
    rw [e]
    exact div_pos h hn
  · have hn : 0 < Complex.normSq u := Complex.normSq_pos.2 hu
    refine ⟨?_, mul_div_cancel_left₀ τ hu⟩
    have e : u.re * (u * τ).im - u.im * (u * τ).re = Complex.normSq u * τ.im := by
      simp only [Complex.mul_im, Complex.mul_re, Complex.normSq_apply]
      ring
    rw [e]
    exact mul_pos hn hτ
