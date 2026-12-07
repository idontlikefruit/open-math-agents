import OMAStatements.S_mo_67489
import Mathlib

open OMA.S_mo_67489 in
theorem OMA.solution : type_of% @OMA.S_mo_67489.main := by
  intro G X _ _ _ _ H Y h1 h2
  have hcont : Continuous (shrinkMap H Y) := by
    unfold shrinkMap
    exact Continuous.quotient_map' continuous_subtype_val _
  have hmk : ∀ y : Y, shrinkMap H Y (Quotient.mk'' y) = Quotient.mk'' (y : X) := fun y => rfl
  have hinj : Function.Injective (shrinkMap H Y) := by
    intro a b
    refine Quotient.inductionOn₂' a b ?_
    intro y z h
    rw [hmk, hmk, Quotient.eq''] at h
    rw [Quotient.eq'']
    exact MulAction.orbitRel_apply.mpr (h2 y z (MulAction.orbitRel_apply.mp h))
  have hsurj : Function.Surjective (shrinkMap H Y) := by
    intro q
    refine Quotient.inductionOn' q ?_
    intro x
    obtain ⟨y, hy⟩ := h1 x
    refine ⟨Quotient.mk'' y, ?_⟩
    rw [hmk, Quotient.eq'']
    exact MulAction.orbitRel_apply.mpr (MulAction.mem_orbit_symm.mp hy)
  refine ⟨hcont, ⟨hinj, hsurj⟩, ?_⟩
  rintro (hYo | ⟨hYc, hT2⟩)
  · have hopen : IsOpenMap (shrinkMap H Y) := by
      intro U hU
      have hpre : IsOpen ((Quotient.mk'' : Y → Quotient (MulAction.orbitRel H Y)) ⁻¹' U) :=
        hU.preimage continuous_quotient_mk'
      obtain ⟨W, hW, hWV⟩ := isOpen_induced_iff.mp hpre
      have h3 : IsOpenMap (Quotient.mk'' : X → Quotient (MulAction.orbitRel G X)) :=
        isOpenMap_quotient_mk'_mul
      have h4 := h3 _ (hW.inter hYo)
      have e : shrinkMap H Y '' U =
          (Quotient.mk'' : X → Quotient (MulAction.orbitRel G X)) '' (W ∩ (Y : Set X)) := by
        ext q
        constructor
        · rintro ⟨a, ha, rfl⟩
          revert ha
          refine Quotient.inductionOn' a ?_
          intro y hy
          have hy' : y ∈ (Subtype.val ⁻¹' W : Set Y) := by rw [hWV]; exact hy
          exact ⟨(y : X), ⟨hy', y.2⟩, rfl⟩
        · rintro ⟨x, ⟨hxW, hxY⟩, rfl⟩
          have hy' : (⟨x, hxY⟩ : Y) ∈ (Subtype.val ⁻¹' W : Set Y) := hxW
          rw [hWV] at hy'
          exact ⟨Quotient.mk'' ⟨x, hxY⟩, hy', rfl⟩
      rw [e]
      exact h4
    exact isHomeomorph_iff_exists_homeomorph.mp ⟨hcont, hopen, ⟨hinj, hsurj⟩⟩
  · haveI : CompactSpace Y := isCompact_iff_compactSpace.mp hYc
    haveI := hT2
    exact isHomeomorph_iff_exists_homeomorph.mp
      (isHomeomorph_iff_continuous_bijective.mpr ⟨hcont, hinj, hsurj⟩)
