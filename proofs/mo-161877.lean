import OMAStatements.S_mo_161877
import Mathlib

-- Problem: Regular cross-sections of a dodecahedron; analogous sections of 4-polytopes
-- Upstream: formal-conjectures statements/mo-161877.lean:0 (declaration OMA.S_mo_161877.main)
-- Credit: @shingokmg (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

theorem OMA.solution : type_of% @OMA.S_mo_161877.main := by
  rintro ⟨f, hf⟩
  have key : ∀ σ : Equiv.Perm (Fin 5), Equiv.Perm.sign σ = 1 → σ ^ 4 = 1 → σ ^ 2 = 1 := by
    decide +kernel
  have hz : ∀ a : Multiplicative (ZMod 2), a ^ 2 = 1 := by decide
  have hr4 : (DihedralGroup.r 1 : DihedralGroup 4) ^ 4 = 1 := by decide
  have hr2 : (DihedralGroup.r 1 : DihedralGroup 4) ^ 2 ≠ 1 := by decide
  have h4 : (f (DihedralGroup.r 1)) ^ 4 = 1 := by rw [← map_pow, hr4, map_one]
  have h4' : (((f (DihedralGroup.r 1)).2 : alternatingGroup (Fin 5)) : Equiv.Perm (Fin 5)) ^ 4 = 1 := by
    have := congrArg (fun p : Multiplicative (ZMod 2) × alternatingGroup (Fin 5) =>
      ((p.2 : alternatingGroup (Fin 5)) : Equiv.Perm (Fin 5))) h4
    simpa using this
  have h2 : (f (DihedralGroup.r 1)) ^ 2 = 1 := by
    refine Prod.ext ?_ ?_
    · simp only [Prod.pow_fst, Prod.fst_one]
      exact hz _
    · apply Subtype.ext
      simp only [Prod.pow_snd, Prod.snd_one, SubgroupClass.coe_pow, OneMemClass.coe_one]
      exact key _ (Equiv.Perm.mem_alternatingGroup.mp (f (DihedralGroup.r 1)).2.2) h4'
  apply hr2
  apply hf
  rw [map_pow, h2, map_one]

