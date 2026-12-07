import OMAStatements.S_arxiv_1905_01868
import Mathlib

open CategoryTheory

theorem OMA.solution : type_of% @OMA.S_arxiv_1905_01868.main := by
  intro B C E _ _ _ rest extend incl approx coassembly assembly hc hu X Y W φ τ
  let hF := coassembly.fullyFaithfulROfIsIsoCounit
  let hI := assembly.fullyFaithfulLOfIsIsoUnit
  have eqv : ∀ lift : extend.obj (rest.obj X) ⟶ extend.obj (incl.obj (approx.obj (rest.obj Y))),
      (coassembly.unit.app X ≫ lift ≫ extend.map (assembly.counit.app (rest.obj Y)) =
        τ ≫ coassembly.unit.app Y) ↔
      (hF.preimage lift ≫ assembly.counit.app (rest.obj Y) = rest.map τ) := by
    intro lift
    have h1 : coassembly.unit.app X ≫ lift ≫ extend.map (assembly.counit.app (rest.obj Y)) =
        coassembly.homEquiv _ _ (hF.preimage lift ≫ assembly.counit.app (rest.obj Y)) := by
      rw [Adjunction.homEquiv_unit, Functor.map_comp, hF.map_preimage]
    have h2 : τ ≫ coassembly.unit.app Y = coassembly.homEquiv _ _ (rest.map τ) := by
      rw [Adjunction.homEquiv_unit]
      exact coassembly.unit.naturality τ
    rw [h1, h2]
    exact (coassembly.homEquiv _ _).injective.eq_iff
  let g := rest.map τ
  let k : W ⟶ approx.obj (rest.obj Y) := assembly.homEquiv W (rest.obj Y) (φ.hom ≫ g)
  have hk : incl.map k ≫ assembly.counit.app (rest.obj Y) = φ.hom ≫ g := by
    rw [show incl.map k ≫ assembly.counit.app (rest.obj Y) = (assembly.homEquiv _ _).symm k
      from (assembly.homEquiv_counit _ _ k).symm]
    exact (assembly.homEquiv _ _).symm_apply_apply _
  let ℓ := φ.inv ≫ incl.map k
  have hℓ : ℓ ≫ assembly.counit.app (rest.obj Y) = g := by
    simp only [ℓ, Category.assoc, hk, Iso.inv_hom_id_assoc]
  have huniq : ∀ ℓ' : rest.obj X ⟶ incl.obj (approx.obj (rest.obj Y)),
      ℓ' ≫ assembly.counit.app (rest.obj Y) = g → ℓ' = ℓ := by
    intro ℓ' h'
    have hp : hI.preimage (φ.hom ≫ ℓ') = k := by
      apply (assembly.homEquiv _ _).symm.injective
      rw [assembly.homEquiv_counit, hI.map_preimage, Category.assoc, h']
      exact ((assembly.homEquiv _ _).symm_apply_apply _).symm
    have : φ.hom ≫ ℓ' = incl.map k := by rw [← hp, hI.map_preimage]
    simp only [ℓ, ← this, Iso.inv_hom_id_assoc]
  refine ⟨extend.map ℓ, (eqv _).2 (by rw [hF.preimage_map]; exact hℓ), fun lift hl => ?_⟩
  have := huniq _ ((eqv lift).1 hl)
  rw [← hF.map_preimage lift, this]
