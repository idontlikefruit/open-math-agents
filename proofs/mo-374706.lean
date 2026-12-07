import OMAStatements.S_mo_374706
import Mathlib

/-!
# Proof for MO 374706

Proves that any continuous ring homomorphism `f : ℂ →+* ℂ` is either the
identity or complex conjugation: `f` fixes `ℚ`, hence fixes `ℝ` by density of
`ℚ` in `ℝ` and continuity, and sends `i` to `±i` since `(f i)^2 = -1`.
-/

/-- Proof of `OMA.S_mo_374706.main`. -/
theorem OMA.solution : type_of% @OMA.S_mo_374706.main := by
  intro f hf
  have hf_real : ∀ x : ℝ, f (x : ℂ) = (x : ℂ) := by
    have hcont : Continuous (fun x : ℝ => f (x : ℂ)) := hf.comp Complex.continuous_ofReal
    have hq : ∀ q : ℚ, f ((q : ℝ) : ℂ) = ((q : ℝ) : ℂ) := by
      intro q
      have h1 : ((q : ℝ) : ℂ) = (q : ℂ) := by norm_cast
      rw [h1]
      exact map_ratCast f q
    exact congr_fun (Rat.denseRange_cast.equalizer hcont Complex.continuous_ofReal (funext hq))
  have hIsq : (f Complex.I) ^ 2 = Complex.I ^ 2 := by
    calc
      (f Complex.I) ^ 2 = f (Complex.I ^ 2) := (map_pow f Complex.I 2).symm
      _ = f (-1) := by rw [Complex.I_sq]
      _ = -1 := by simp
      _ = Complex.I ^ 2 := Complex.I_sq.symm
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hIsq with hI | hI
  · left
    ext z
    calc
      f z = f ((z.re : ℂ) + (z.im : ℂ) * Complex.I) := by rw [Complex.re_add_im z]
      _ = (z.re : ℂ) + (z.im : ℂ) * Complex.I := by
        rw [map_add, map_mul, hf_real, hf_real, hI]
      _ = (RingHom.id ℂ) z := by simpa using Complex.re_add_im z
  · right
    ext z
    calc
      f z = f ((z.re : ℂ) + (z.im : ℂ) * Complex.I) := by rw [Complex.re_add_im z]
      _ = (z.re : ℂ) + (z.im : ℂ) * (-Complex.I) := by
        rw [map_add, map_mul, hf_real, hf_real, hI]
      _ = starRingEnd ℂ z := Complex.ext (by simp) (by simp)
