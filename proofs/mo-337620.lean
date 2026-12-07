import OMAStatements.S_mo_337620
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_337620.main := by
  intro V _ b d
  refine ⟨fun hd h => ?_, fun h => ?_⟩
  · have h0 : OMA.S_mo_337620.transform b d d = 0 := by
      simp [OMA.S_mo_337620.transform, h]
    refine ⟨h0, fun hi => hd (hi (h0.trans (by simp [OMA.S_mo_337620.transform])))⟩
  · simp [OMA.S_mo_337620.transform, h]
    abel
