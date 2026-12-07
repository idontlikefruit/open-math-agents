import OMAStatements.S_arxiv_1910_03305
import Mathlib

open scoped BigOperators
open MvPolynomial Matrix

namespace OMA.P_arxiv_1910_03305

theorem exists_minor {m k : ℕ} (A : Matrix (Fin m) (Fin k) ℂ)
    (h : ∀ β, A *ᵥ β = 0 → β = 0) :
    ∃ rows : Fin k ↪ Fin m, (A.submatrix rows id).det ≠ 0 := by
  have hinj : Function.Injective A.mulVecLin := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro β hβ
    exact h β hβ
  have hrank : A.rank = k := by
    rw [Matrix.rank, LinearMap.finrank_range_of_inj hinj, Module.finrank_fin_fun]
  obtain ⟨κ, a, ha, hspan, hli⟩ := exists_linearIndependent' ℂ A.row
  have : Finite κ := Finite.of_injective a ha
  haveI := Fintype.ofFinite κ
  have hcard : Fintype.card κ = k := by
    rw [← finrank_span_eq_card hli, hspan, ← Matrix.rank_eq_finrank_span_row, hrank]
  let e : Fin k ≃ κ := (Fintype.equivFinOfCardEq hcard).symm
  refine ⟨⟨a ∘ e, ha.comp e.injective⟩, ?_⟩
  have hli2 : LinearIndependent ℂ (A.submatrix (a ∘ e) id).row := by
    have := hli.comp e e.injective
    exact this
  have hu := Matrix.linearIndependent_rows_iff_isUnit.1 hli2
  rw [Matrix.isUnit_iff_isUnit_det] at hu
  exact hu.ne_zero

end OMA.P_arxiv_1910_03305

open Matrix OMA.P_arxiv_1910_03305 OMA.S_arxiv_1910_03305 in
theorem OMA.solution : type_of% @OMA.S_arxiv_1910_03305.main := by
  intro m n k a
  have hS : fittingConfigurations (m := m) a = zeroLocus ℂ (minorIdeal (m := m) a) := by
    ext x
    rw [mem_zeroLocus_iff]
    have hgen : (∀ p ∈ minorIdeal (m := m) a, aeval x p = 0) ↔
        ∀ rows : Fin k ↪ Fin m,
          (((monomialMatrix (m := m) a).map (aeval x)).submatrix rows id).det = 0 := by
      constructor
      · intro hx rows
        have := hx _ (Ideal.subset_span ⟨rows, rfl⟩)
        rw [AlgHom.map_det] at this
        simpa [Matrix.submatrix_map] using this
      · intro hx p hp
        have hle : minorIdeal (m := m) a ≤ RingHom.ker (aeval x : MvPolynomial (Fin m × Fin n) ℂ →ₐ[ℂ] ℂ) := by
          unfold minorIdeal
          rw [Ideal.span_le]
          rintro _ ⟨rows, rfl⟩
          rw [SetLike.mem_coe, RingHom.mem_ker]
          have := hx rows
          show aeval x (((monomialMatrix a).submatrix (⇑rows) id).det) = 0
          rw [AlgHom.map_det]
          simpa [Matrix.submatrix_map] using this
        exact hle hp
    rw [hgen]
    constructor
    · rintro ⟨β, hβ0, hβ⟩ rows
      rw [← Matrix.exists_mulVec_eq_zero_iff]
      refine ⟨β, hβ0, ?_⟩
      funext i
      have := congrFun hβ (rows i)
      simpa [Matrix.mulVec, dotProduct] using this
    · intro hx
      by_contra hne
      have hall : ∀ β, ((monomialMatrix (m := m) a).map (aeval x)) *ᵥ β = 0 → β = 0 := by
        intro β hβ
        by_contra hβ0
        exact hne ⟨β, hβ0, hβ⟩
      obtain ⟨rows, hrows⟩ := exists_minor _ hall
      exact hrows (hx rows)
  rw [hS]
  exact le_antisymm (zeroLocus_anti_mono (le_vanishingIdeal_zeroLocus _))
    (zeroLocus_vanishingIdeal_le _)
