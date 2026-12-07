import OMAStatements.S_mo_221415
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_221415.main := by
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · show @Continuous _ _ OMA.S_mo_221415.lengthTopology _ OMA.S_mo_221415.arclength
    exact continuous_induced_dom
  · intro τ hτ
    exact continuous_iff_le_induced.mp hτ
  · intro U
    exact isOpen_induced_iff
  · intro γ δ
    letI : TopologicalSpace OMA.S_mo_221415.Curve := OMA.S_mo_221415.lengthTopology
    have hind : Topology.IsInducing OMA.S_mo_221415.arclength := ⟨rfl⟩
    exact hind.inseparable_iff.symm.trans inseparable_iff_eq
