import OMAStatements.S_mo_282457
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_282457.main := by
  intro a b c r p hp ha h6 hd
  haveI := Fact.mk hp
  have hpa : ¬ (p : ℤ) ∣ a := fun h => h6 (dvd_mul_of_dvd_right h 6)
  have hp2 : ¬ (p : ℤ) ∣ 2 := fun h => h6 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h 3) a |>.trans (by
    refine ⟨1, ?_⟩; ring))
  have haZ : (a : ZMod p) ≠ 0 := by
    rwa [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]
  have h2Z : ((2 : ℤ) : ZMod p) ≠ 0 := by
    rwa [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]
  push_cast at h2Z
  have hdZ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).2 hd
  push_cast at hdZ
  have h2a : (2 * (a : ZMod p)) ≠ 0 := mul_ne_zero h2Z haZ
  have h4a : (4 * (a : ZMod p)) ≠ 0 := by
    have : (4 : ZMod p) = 2 * 2 := by norm_num
    rw [this]; exact mul_ne_zero (mul_ne_zero h2Z h2Z) haZ
  set m : ZMod p := (-(b : ZMod p) - a * r) * (2 * (a : ZMod p))⁻¹ with hmdef
  have hm : 2 * (a : ZMod p) * m = -b - a * r := by
    rw [hmdef, mul_comm, mul_assoc, inv_mul_cancel₀ h2a, mul_one]
  refine ⟨(m.val : ℤ), ?_, ?_⟩
  · rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [ZMod.natCast_zmod_val]
    apply (mul_right_inj' h4a).1
    rw [mul_zero]
    linear_combination (2 * (a : ZMod p) * m + b - a * r) * hm + hdZ
  · rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [ZMod.natCast_zmod_val]
    apply (mul_right_inj' h4a).1
    rw [mul_zero]
    linear_combination (2 * (a : ZMod p) * m + b + 3 * a * r) * hm + hdZ
