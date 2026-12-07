import OMAStatements.S_mo_217873
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_217873.main := by
  intro X _ _ _ Y hY I r hr hfix hsep hint
  have hc : Continuous (fun (x : X) (i : I) => r i x) := continuous_pi hr
  have hinj : Function.Injective (fun (x : X) (i : I) => r i x) :=
    fun x z h => hsep x z (fun i => congrFun h i)
  have hclosed : IsClosed (Set.range (fun (x : X) (i : I) => r i x)) :=
    (isCompact_range hc).isClosed
  have hsurj : Function.Surjective (fun (x : X) (i : I) => r i x) := by
    intro v
    have hv : v ∈ closure (Set.range (fun (x : X) (i : I) => r i x)) := by
      rw [mem_closure_iff]
      intro o ho hvo
      obtain ⟨s, u, hu, hsub⟩ := isOpen_pi_iff.mp ho v hvo
      obtain ⟨x, hx⟩ := hint s v
      refine ⟨fun i => r i x, hsub ?_, ⟨x, rfl⟩⟩
      intro i hi
      show r i x ∈ u i
      rw [hx i hi]
      exact (hu i hi).2
    rw [hclosed.closure_eq] at hv
    exact hv
  exact ⟨Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective _ ⟨hinj, hsurj⟩) hc⟩
