import OMAStatements.S_arxiv_2111_10741
import Mathlib

namespace OMA.P_arxiv_2111_10741

open Set Filter
open scoped Topology

theorem solution_main : type_of% @OMA.S_arxiv_2111_10741.main := by
  intro K _ _ _ π hπ hsmall
  have hpos : 0 < ‖π‖ := norm_pos_iff.mpr hπ
  have hP : ProperSpace K :=
    ProperSpace.of_nontriviallyNormedField_of_weaklyLocallyCompactSpace K
  have hzpos : ∀ k : ℤ, 0 < ‖π‖ ^ k := fun k => zpow_pos hpos k
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · refine Metric.nhds_basis_closedBall.to_hasBasis ?_ ?_
    · intro ε hε
      obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hε hsmall
      refine ⟨(n : ℤ), trivial, ?_⟩
      apply Metric.closedBall_subset_closedBall
      rw [zpow_natCast]
      exact hn.le
    · intro k _
      exact ⟨‖π‖ ^ k, hzpos k, le_rfl⟩
  · intro k
    apply Metric.closedBall_subset_closedBall
    exact zpow_le_zpow_right_of_le_one₀ hpos hsmall.le (by omega)
  · intro k
    refine ⟨IsUltrametricDist.isOpen_closedBall _ (hzpos k).ne', Metric.isClosed_closedBall,
      isCompact_closedBall _ _⟩
  · apply eq_univ_of_forall
    intro x
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt ‖x‖ (one_lt_inv₀ hpos |>.mpr hsmall)
    refine mem_iUnion.mpr ⟨-(n : ℤ), ?_⟩
    rw [OMA.S_arxiv_2111_10741.fractionalBall, Metric.mem_closedBall, dist_zero_right, zpow_neg, zpow_natCast,
      ← inv_pow]
    exact hn.le
  · apply Subset.antisymm
    · intro x hx
      rw [mem_singleton_iff]
      by_contra hx0
      have hxpos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
      obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hxpos hsmall
      have := mem_iInter.mp hx (n : ℤ)
      rw [OMA.S_arxiv_2111_10741.fractionalBall, Metric.mem_closedBall, dist_zero_right, zpow_natCast] at this
      linarith
    · intro x hx
      rw [mem_singleton_iff] at hx
      subst hx
      refine mem_iInter.mpr fun k => ?_
      rw [OMA.S_arxiv_2111_10741.fractionalBall, Metric.mem_closedBall, dist_self]
      exact (hzpos k).le

end OMA.P_arxiv_2111_10741

theorem OMA.solution : type_of% @OMA.S_arxiv_2111_10741.main :=
  OMA.P_arxiv_2111_10741.solution_main
