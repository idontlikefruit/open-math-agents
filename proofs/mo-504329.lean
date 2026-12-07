import OMAStatements.S_mo_504329
import Mathlib

open CategoryTheory CategoryTheory.Limits in
theorem Yepi_of_sep {A : Type*} [Category A] [Preadditive A] (P : A) (hP : IsSeparator P)
    {Y Z : A} (h : Y ⟶ Z) (hl : ∀ a : P ⟶ Z, ∃ b : P ⟶ Y, b ≫ h = a) : Epi h := by
  constructor
  intro W u v huv
  rw [← sub_eq_zero]
  have hz : h ≫ (u - v) = 0 := by simp [huv]
  apply (isSeparator_def P).1 hP
  intro a
  obtain ⟨b, rfl⟩ := hl a
  simp [huv]

open CategoryTheory CategoryTheory.Limits in
theorem OMA.solution : type_of% @OMA.S_mo_504329.main := by
  intro A D _ _ _ _ Q R adj P hP _ _ S hS
  letI : R.IsRightAdjoint := ⟨Q, ⟨adj⟩⟩
  have := hS.mono_f
  have := hS.epi_g
  haveI : PreservesLimitsOfSize.{0, 0} R := adj.rightAdjoint_preservesLimits.{0, 0}
  haveI : R.PreservesZeroMorphisms := inferInstance
  have hepi : Epi (R.map S.g) := by
    apply Yepi_of_sep P hP
    intro a
    obtain ⟨b, hb⟩ := Projective.factors ((adj.homEquiv _ _).symm a) S.g
    refine ⟨adj.homEquiv _ _ b, ?_⟩
    rw [← Adjunction.homEquiv_naturality_right, hb]
    simp
  exact
    { exact := hS.exact.map_of_mono_of_preservesKernel R hS.mono_f inferInstance
      mono_f := (inferInstance : Mono (R.map S.f))
      epi_g := hepi }
