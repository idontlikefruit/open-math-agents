import OMAReductions.R_ReedOmegaDeltaChi_reed_omega_delta_chi_conjecture_R1_H2_R1

theorem OMA.solution :
    OMA.R_ReedOmegaDeltaChi_reed_omega_delta_chi_conjecture_R1_H2_R1.H1 := by
  intro hcore V G hlt
  cases hΔ : G.emaxDegree with
  | top =>
    simp
  | coe d =>
    cases hω : G.ecliqueNum with
    | top =>
      rw [hω, hΔ] at hlt
      exact False.elim (not_top_lt hlt)
    | coe ω =>
      rw [hω, hΔ] at hlt
      have hωd : ω < d := Nat.cast_lt.mp hlt
      have hcol : G.Colorable ((ω + d + 2) / 2) := hcore G ω d hω hΔ hωd
      have hchi : G.chromaticNumber ≤ (((ω + d + 2) / 2 : ℕ) : ℕ∞) :=
        hcol.chromaticNumber_le
      calc 2 * G.chromaticNumber
          ≤ 2 * (((ω + d + 2) / 2 : ℕ) : ℕ∞) := by gcongr
        _ = ((2 * ((ω + d + 2) / 2) : ℕ) : ℕ∞) := by push_cast; rfl
        _ ≤ ((ω + d + 2 : ℕ) : ℕ∞) := Nat.cast_le.mpr (Nat.mul_div_le (ω + d + 2) 2)
        _ = (ω : ℕ∞) + (d : ℕ∞) + 2 := by push_cast; rfl
