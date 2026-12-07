import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H2_R2_H2_R4_H2_R1_H1_R1_H2_R1
import Mathlib

/-!
# Proof of `WeierstrassCurve.Affine.Rat.weakBSD.R1.H3.R1.H2.R2.H2.R4.H2.R1.H1.R1.H2.R1.H3`

The Gaussian integers of norm `1` are precisely the four units `1, -1, i, -i`. Any function
`w : GaussianInt → ℂ` taking value `1` on all units therefore satisfies
`∑' z, (if z.norm = 1 then w z else 0) = 4`.
-/

private lemma gaussianInt_norm_eq_one_iff (z : GaussianInt) :
    z.norm = 1 ↔ z ∈ ({⟨1, 0⟩, ⟨-1, 0⟩, ⟨0, 1⟩, ⟨0, -1⟩} : Finset GaussianInt) := by
  constructor
  · intro hz
    have hnorm : z.re * z.re + z.im * z.im = 1 := by
      rw [Zsqrtd.norm_def] at hz
      linarith
    have hre_le : -1 ≤ z.re ∧ z.re ≤ 1 := ⟨by nlinarith, by nlinarith⟩
    have him_le : -1 ≤ z.im ∧ z.im ≤ 1 := ⟨by nlinarith, by nlinarith⟩
    have hre : z.re = -1 ∨ z.re = 0 ∨ z.re = 1 := by omega
    have him : z.im = -1 ∨ z.im = 0 ∨ z.im = 1 := by omega
    simp only [Finset.mem_insert, Finset.mem_singleton]
    rcases hre with h1 | h1 | h1 <;> rcases him with h2 | h2 | h2
    · exfalso; nlinarith
    · right; left; exact Zsqrtd.ext h1 h2
    · exfalso; nlinarith
    · right; right; right; exact Zsqrtd.ext h1 h2
    · exfalso; nlinarith
    · right; right; left; exact Zsqrtd.ext h1 h2
    · exfalso; nlinarith
    · left; exact Zsqrtd.ext h1 h2
    · exfalso; nlinarith
  · intro hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl | rfl <;> norm_num [Zsqrtd.norm_def]

theorem OMA.solution :
    OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H2_R2_H2_R4_H2_R1_H1_R1_H2_R1.H3 := by
  intro w hw
  let S : Finset GaussianInt := {⟨1, 0⟩, ⟨-1, 0⟩, ⟨0, 1⟩, ⟨0, -1⟩}
  have htsum : (∑' z : GaussianInt, if z.norm = (1 : ℤ) then w z else 0) =
      ∑ z ∈ S, (if z.norm = (1 : ℤ) then w z else 0) := by
    apply tsum_eq_sum
    intro z hz
    have hne : z.norm ≠ 1 := fun h => hz ((gaussianInt_norm_eq_one_iff z).mp h)
    simp [hne]
  rw [htsum]
  have hsum : (∑ z ∈ S, if z.norm = (1 : ℤ) then w z else 0) = ∑ _z ∈ S, (1 : ℂ) := by
    refine Finset.sum_congr rfl (fun z hz => ?_)
    have hnorm : z.norm = 1 := (gaussianInt_norm_eq_one_iff z).mpr hz
    have hu : IsUnit z := (Zsqrtd.norm_eq_one_iff' (by decide) z).mp hnorm
    obtain ⟨u, rfl⟩ := hu
    simp [hnorm, hw u]
  rw [hsum, Finset.sum_const, nsmul_eq_mul, mul_one]
  have hcard : S.card = 4 := by
    dsimp only [S]
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
      Finset.card_insert_of_notMem, Finset.card_singleton]
    all_goals simp [Zsqrtd.ext_iff]
  rw [hcard]
  norm_num
