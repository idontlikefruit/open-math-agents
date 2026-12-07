import OMAStatements.S_mo_479255
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_479255.main := by
  refine ⟨1, fun _ => 1, ∅, by norm_num, fun _ => by norm_num, ?_, ?_⟩
  · exact ⟨⟨0, 0⟩, by simp⟩
  · rintro ⟨edges, h1, _, _, _, h5⟩
    have hempty : edges = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro e he
      have := h1 e he
      have a := e.1.1.isLt
      have b := e.2.1.isLt
      omega
    have hmem : (⟨0, 0⟩ : OMA.S_mo_479255.HalfEdge (fun _ : Fin 1 => 1)) ∈
        Finset.univ \ (∅ : Finset (OMA.S_mo_479255.HalfEdge (fun _ : Fin 1 => 1))) := by simp
    rw [← h5, hempty] at hmem
    simp at hmem
