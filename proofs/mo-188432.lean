-- Credit: @zhibuzhibu
import OMAStatements.S_mo_188432

open scoped Matrix.Norms.Frobenius

namespace OMA.Work

open OMA.S_mo_188432

noncomputable def firstLine : SubspaceK 2 1 :=
  ⟨Submodule.span ℝ {(![1, 0] : Fin 2 → ℝ)}, by
    apply finrank_span_singleton
    intro h
    have hzero := congrFun h (0 : Fin 2)
    norm_num at hzero⟩

noncomputable def secondLine : SubspaceK 2 1 :=
  ⟨Submodule.span ℝ {(![0, 1] : Fin 2 → ℝ)}, by
    apply finrank_span_singleton
    intro h
    have hzero := congrFun h (1 : Fin 2)
    norm_num at hzero⟩

lemma lines_ne : firstLine ≠ secondLine := by
  intro h
  have hmem : (![1, 0] : Fin 2 → ℝ) ∈ secondLine.1 := by
    rw [← h]
    exact Submodule.mem_span_singleton_self _
  change (![1, 0] : Fin 2 → ℝ) ∈
    Submodule.span ℝ {(![0, 1] : Fin 2 → ℝ)} at hmem
  obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp hmem
  have hcoord := congrFun ha (0 : Fin 2)
  norm_num at hcoord

lemma invariant_one {n : ℕ} (U : Submodule ℝ (Fin n → ℝ)) :
    IsInvariant (1 : Matrix (Fin n) (Fin n) ℝ) U := by
  intro v hv
  simpa only [Matrix.one_mulVec] using hv

end OMA.Work

open OMA.S_mo_188432 OMA.Work

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_188432.main) := by
  classical
  intro h
  obtain ⟨inst, hmetric⟩ := h 2 1 (by decide) (by decide)
  letI : MetricSpace (SubspaceK 2 1) := inst
  have hpos : 0 < dist firstLine secondLine := dist_pos.mpr lines_ne
  obtain ⟨δ, hδ, hclose⟩ := hmetric _ hpos
  have hlt := hclose 1 1 firstLine secondLine
    (by simpa only [dist_self] using hδ)
    (by simpa only [Matrix.GeneralLinearGroup.coe_one] using invariant_one firstLine.1)
    (by simpa only [Matrix.GeneralLinearGroup.coe_one] using invariant_one secondLine.1)
  exact (lt_irrefl _ hlt)
