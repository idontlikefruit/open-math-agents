import OMAStatements.S_mo_264316
import Mathlib

namespace OMA.P264316

theorem ex_x {F : Type} [Field F] [Infinite F] (D : MvPolynomial (Fin 5 × Fin 6) F) (hD : D ≠ 0) :
    ∃ x : Fin 5 × Fin 6 → F, MvPolynomial.eval x D ≠ 0 := by
  by_contra h
  push Not at h
  exact hD (MvPolynomial.funext fun x => by simpa using h x)

theorem ev {F K : Type} [Field F] [Field K] [Algebra F K] (D : MvPolynomial (Fin 5 × Fin 6) F)
    (x : Fin 5 × Fin 6 → F) :
    MvPolynomial.eval₂ (algebraMap F K) (fun z => algebraMap F K (x z)) D =
      algebraMap F K (MvPolynomial.eval x D) := by
  rw [MvPolynomial.eval, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_comp_left]
  rfl

theorem lift {F : Type} [Field F] (K : Type) [Field K] [Algebra F K] [Algebra.IsIntegral F K]
    (s : Fin 3264 → OMA.S_mo_264316.C K) (p : Fin 3264 → Fin 5 → OMA.S_mo_264316.P K) :
    ∃ (L : IntermediateField F K), FiniteDimensional F L ∧
      ∃ (s' : Fin 3264 → OMA.S_mo_264316.C L) (p' : Fin 3264 → Fin 5 → OMA.S_mo_264316.P L),
        (fun j i => (s' j i : K)) = s ∧ (fun j l i => (p' j l i : K)) = p := by
  let S : Set K := Set.range (fun q : Fin 3264 × Fin 6 => s q.1 q.2) ∪
    Set.range (fun q : Fin 3264 × Fin 5 × Fin 3 => p q.1 q.2.1 q.2.2)
  haveI : Finite S := ((Set.finite_range _).union (Set.finite_range _)).to_subtype
  refine ⟨IntermediateField.adjoin F S,
    IntermediateField.finiteDimensional_adjoin fun y _ => Algebra.IsIntegral.isIntegral y,
    fun j i => ⟨s j i, IntermediateField.subset_adjoin F S (Or.inl ⟨(j, i), rfl⟩)⟩,
    fun j l i => ⟨p j l i, IntermediateField.subset_adjoin F S (Or.inr ⟨(j, l, i), rfl⟩)⟩, rfl, rfl⟩

end OMA.P264316

theorem OMA.solution : type_of% @OMA.S_mo_264316.main := by
  intro F _ _ h2 K D hD hgen
  obtain ⟨x, hx⟩ := OMA.P264316.ex_x D hD
  have hv := OMA.P264316.ev (K := K) D x
  obtain ⟨s, p, hcfg⟩ := hgen (fun j i => algebraMap F K (x (j, i)))
    (by rw [hv]; exact (map_ne_zero (algebraMap F K)).mpr hx)
  obtain ⟨L, hL, s', p', hs, hp⟩ := OMA.P264316.lift (F := F) K s p
  refine ⟨fun j i => x (j, i), L, hL, s', p', ?_⟩
  rw [hs, hp]
  exact hcfg
