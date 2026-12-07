import OMAStatements.S_mo_236445
import Mathlib

open Filter in
theorem OMA.solution : type_of% @OMA.S_mo_236445.main := by
  intro m G A _ _ Gi _ Ki g a gi hg ha h1 h2
  have hle : g.ker ≤ a.ker := by
    intro w hw
    rw [MonoidHom.mem_ker] at hw ⊢
    have e1 := h1 w
    have e2 := h2 w
    obtain ⟨i, hi1, hi2⟩ := (e1.and e2).exists
    have : gi i w = 1 := hi1.mpr hw
    exact hi2.mp (this ▸ (Ki i).one_mem)
  let e := QuotientGroup.quotientKerEquivOfSurjective g hg
  let φ : G →* A := (QuotientGroup.lift g.ker a hle).comp e.symm.toMonoidHom
  have hφg : ∀ w, φ (g w) = a w := by
    intro w
    have : e.symm (g w) = (QuotientGroup.mk w : FreeGroup (Fin m) ⧸ g.ker) := by
      rw [MulEquiv.symm_apply_eq]
      rfl
    show QuotientGroup.lift g.ker a hle (e.symm (g w)) = a w
    rw [this]
    rfl
  refine ⟨φ, ?_, ?_, ?_⟩
  · intro x
    obtain ⟨w, rfl⟩ := ha x
    exact ⟨g w, hφg w⟩
  · refine MonoidHom.ext fun w => ?_
    simp only [MonoidHom.comp_apply]
    exact hφg w
  · intro w
    rw [MonoidHom.mem_ker, hφg]
    constructor
    · intro haw
      exact (h2 w).mono fun i hi => hi.mpr haw
    · intro hev
      obtain ⟨i, hi1, hi2⟩ := (hev.and (h2 w)).exists
      exact hi2.mp hi1
