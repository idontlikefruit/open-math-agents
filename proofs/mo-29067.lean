import OMAStatements.S_mo_29067
import Mathlib

-- Problem: More on continuous images of dense orders
-- Upstream: formal-conjectures statements/mo-29067.lean:0 (declaration OMA.S_mo_29067.main)
-- Credit: @shingokmg (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

theorem OMA.solution : type_of% @OMA.S_mo_29067.main := by
  intro X _ _ _ _ f hf hsurj hinj
  have hopen : ∀ x : X, IsOpen ({x} : Set X) := by
    intro x
    have : ({x} : Set X) = f ⁻¹' {f x} := by
      ext y
      simp [hinj.eq_iff]
    rw [this]
    exact (isOpen_discrete _).preimage hf
  have key : ∀ a b : X, a < b → False := by
    intro a b hab
    have : (nhdsWithin a (Set.Ioi a)).NeBot := nhdsGT_neBot_of_exists_gt ⟨b, hab⟩
    have hmem : Set.Ioi a ∩ ({a} : Set X) ∈ nhdsWithin a (Set.Ioi a) :=
      inter_mem_nhdsWithin _ ((hopen a).mem_nhds rfl)
    have hempty : Set.Ioi a ∩ ({a} : Set X) = ∅ := by
      ext y
      simp only [Set.mem_inter_iff, Set.mem_singleton_iff, Set.mem_Ioi, Set.mem_empty_iff_false,
        iff_false, not_and]
      intro hy hya
      rw [hya] at hy
      exact lt_irrefl a hy
    rw [hempty] at hmem
    exact this.ne (Filter.empty_mem_iff_bot.mp hmem)
  obtain ⟨x, hx⟩ := hsurj 0
  obtain ⟨y, hy⟩ := hsurj 1
  have hxy : x ≠ y := by
    intro h
    rw [h, hy] at hx
    exact absurd hx (by decide)
  rcases lt_or_gt_of_ne hxy with h | h
  · exact key x y h
  · exact key y x h

