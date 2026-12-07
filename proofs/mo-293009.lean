import OMAStatements.S_mo_293009
import Mathlib

/-!
Schur's lemma. Each a in A acts on V by a complex-linear map (A is commutative and the actions
are compatible), which has an eigenvalue c since V is a nonzero finite-dimensional complex space.
The c-eigenspace of a is an A-submodule (A is commutative) and is nonzero, so it is all of V:
a acts as the scalar c. For v nonzero, A v = V by simplicity, so every vector is a complex
multiple of v and the dimension is one.
-/

theorem OMA.solution : type_of% @OMA.S_mo_293009.main := by
  intro A V _ _ _ _ _ _ _ _
  have := IsSimpleModule.nontrivial A V
  have hcomm : ∀ (a : A) (c : ℂ) (w : V), a • (c • w) = c • (a • w) := by
    intro a c w
    rw [← algebraMap_smul A c w, ← algebraMap_smul A c (a • w), smul_smul, smul_smul, mul_comm]
  have hscal : ∀ a : A, ∃ c : ℂ, ∀ w : V, a • w = c • w := by
    intro a
    let f : Module.End ℂ V :=
      { toFun := fun w => a • w
        map_add' := fun x y => smul_add a x y
        map_smul' := fun c w => hcomm a c w }
    obtain ⟨c, hc⟩ := Module.End.exists_eigenvalue f
    obtain ⟨u, hu⟩ := hc.exists_hasEigenvector
    let E : Submodule A V :=
      { carrier := {w | a • w = c • w}
        add_mem' := fun {x y} hx hy => by
          have hx' : a • x = c • x := hx
          have hy' : a • y = c • y := hy
          show a • (x + y) = c • (x + y)
          rw [smul_add, smul_add, hx', hy']
        zero_mem' := by
          show a • (0 : V) = c • (0 : V)
          rw [smul_zero, smul_zero]
        smul_mem' := fun b x hx => by
          have hx' : a • x = c • x := hx
          show a • (b • x) = c • (b • x)
          rw [smul_smul, mul_comm, ← smul_smul, hx', hcomm b c x] }
    have huE : u ∈ E := hu.apply_eq_smul
    have hE : E = ⊤ := (eq_bot_or_eq_top E).resolve_left fun h => by
      rw [h] at huE
      exact hu.2 ((Submodule.mem_bot A).1 huE)
    refine ⟨c, fun w => ?_⟩
    have hw : w ∈ E := by
      rw [hE]
      exact Submodule.mem_top
    exact hw
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  rw [finrank_eq_one_iff_of_nonzero' v hv]
  intro w
  have hw : w ∈ Submodule.span A {v} := by
    rw [IsSimpleModule.span_singleton_eq_top A hv]
    exact Submodule.mem_top
  obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hw
  obtain ⟨c, hc⟩ := hscal a
  exact ⟨c, (hc v).symm⟩
