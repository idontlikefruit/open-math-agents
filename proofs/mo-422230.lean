import OMAStatements.S_mo_422230
import Mathlib

namespace OMA.P_mo_422230

lemma unit_or_nil (K : Type*) {A M : Type*} [Field K] [Ring A] [Algebra K A] [FiniteDimensional K A]
    [AddCommGroup M] [Module Aᵐᵒᵖ M] [Module K M] [IsScalarTower K Aᵐᵒᵖ M]
    [SMulCommClass Aᵐᵒᵖ K M] [FiniteDimensional K M] [Nontrivial M]
    (hind : ∀ S T : Submodule Aᵐᵒᵖ M, IsCompl S T → S = ⊥ ∨ T = ⊥)
    (f : Module.End Aᵐᵒᵖ M) : IsUnit f ∨ IsNilpotent f := by
  haveI : IsNoetherian Aᵐᵒᵖ M := isNoetherian_of_tower K inferInstance
  haveI : IsArtinian Aᵐᵒᵖ M := isArtinian_of_tower K inferInstance
  obtain ⟨n, hn, hn1⟩ := ((f.eventually_isCompl_ker_pow_range_pow).and
    (Filter.eventually_ge_atTop 1)).exists
  rcases hind _ _ hn with h | h
  · left
    have hinj : Function.Injective (f ^ n) := LinearMap.ker_eq_bot.1 h
    have hsurj : Function.Surjective (f ^ n) := by
      rw [← LinearMap.range_eq_top]
      have := hn.sup_eq_top
      rwa [h, bot_sup_eq] at this
    have hu : IsUnit (f ^ n) := (Module.End.isUnit_iff _).2 ⟨hinj, hsurj⟩
    exact (isUnit_pow_iff (by omega)).1 hu
  · right
    refine ⟨n, ?_⟩
    rw [← LinearMap.range_eq_bot]
    exact h

lemma nil_mem_jacobson (K : Type*) {A M : Type*} [Field K] [Ring A] [Algebra K A] [FiniteDimensional K A]
    [AddCommGroup M] [Module Aᵐᵒᵖ M] [Module K M] [IsScalarTower K Aᵐᵒᵖ M]
    [SMulCommClass Aᵐᵒᵖ K M] [FiniteDimensional K M] [Nontrivial M]
    (hind : ∀ S T : Submodule Aᵐᵒᵖ M, IsCompl S T → S = ⊥ ∨ T = ⊥)
    (f : Module.End Aᵐᵒᵖ M) (hf : IsNilpotent f) : f ∈ Ring.jacobson (Module.End Aᵐᵒᵖ M) := by
  rw [Ring.jacobson_eq_sInf_isMaximal, Submodule.mem_sInf]
  intro m hm
  by_contra hfm
  have hsup : m ⊔ Ideal.span {f} = ⊤ := by
    apply hm.1.2
    refine lt_of_le_of_ne le_sup_left (fun h => hfm ?_)
    rw [h]
    exact Ideal.mem_sup_right (Ideal.subset_span (Set.mem_singleton f))
  have h1 : (1 : Module.End Aᵐᵒᵖ M) ∈ m ⊔ Ideal.span {f} := by rw [hsup]; trivial
  obtain ⟨x, hx, y, hy, hxy⟩ := Submodule.mem_sup.1 h1
  obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton'.1 hy
  have hrf : IsNilpotent (r * f) := by
    rcases unit_or_nil K hind (r * f) with hu | hn
    · exfalso
      obtain ⟨u, hu⟩ := hu
      have hinj : Function.Injective f := by
        intro a b hab
        have e : (↑u⁻¹ * (r * f)) a = (↑u⁻¹ * (r * f)) b := by
          simp only [Module.End.mul_apply, hab]
        rwa [← hu, Units.inv_mul, Module.End.one_apply, Module.End.one_apply] at e
      obtain ⟨N, hN⟩ := hf
      have hinjN : Function.Injective (f ^ N) := by
        rw [Module.End.coe_pow]; exact hinj.iterate N
      rw [hN] at hinjN
      obtain ⟨a, b, hab⟩ := exists_pair_ne M
      exact hab (hinjN (by simp))
    · exact hn
  have hxu : IsUnit x := by
    have : x = 1 - r * f := by rw [← hxy]; abel
    rw [this]
    exact hrf.isUnit_one_sub
  exact hm.ne_top (Ideal.eq_top_of_isUnit_mem _ hx hxu)

lemma jac_nil (K : Type*) {A M : Type*} [Field K] [Ring A] [Algebra K A] [FiniteDimensional K A]
    [AddCommGroup M] [Module Aᵐᵒᵖ M] [Module K M] [IsScalarTower K Aᵐᵒᵖ M]
    [SMulCommClass Aᵐᵒᵖ K M] [FiniteDimensional K M] [Nontrivial M]
    (hind : ∀ S T : Submodule Aᵐᵒᵖ M, IsCompl S T → S = ⊥ ∨ T = ⊥)
    (f : Module.End Aᵐᵒᵖ M) (hf : f ∈ Ring.jacobson (Module.End Aᵐᵒᵖ M)) : IsNilpotent f := by
  rcases unit_or_nil K hind f with hu | hn
  · exfalso
    have htop : Ring.jacobson (Module.End Aᵐᵒᵖ M) = ⊤ := Ideal.eq_top_of_isUnit_mem _ hf hu
    obtain ⟨m, hm, _⟩ := Ideal.exists_le_maximal (⊥ : Ideal (Module.End Aᵐᵒᵖ M)) bot_ne_top
    have := Ring.jacobson_le_of_isMaximal m
    rw [htop, top_le_iff] at this
    exact hm.ne_top this
  · exact hn

end OMA.P_mo_422230

open OMA.P_mo_422230 in
theorem OMA.solution : type_of% @OMA.S_mo_422230.main := by
  intro K A M _ _ _ _ _ _ _ _ _ _ _ hind r s radicalBasis socleBasis
  constructor
  · intro h i j
    have hn := jac_nil K hind _ (radicalBasis i).2
    exact h _ hn (socleBasis j).2
  · intro h f hf x hx
    have hfJ := nil_mem_jacobson K hind f hf
    have hrep := radicalBasis.sum_repr ⟨f, hfJ⟩
    have hfsum : f = ∑ i, radicalBasis.repr ⟨f, hfJ⟩ i • (radicalBasis i : Module.End _ M) := by
      have := congrArg Subtype.val hrep
      simp only [Submodule.coe_sum, Submodule.coe_smul] at this
      exact this.symm
    have hxs := socleBasis.sum_repr ⟨x, hx⟩
    have hxsum : x = ∑ j, socleBasis.repr ⟨x, hx⟩ j • (socleBasis j : M) := by
      have := congrArg Subtype.val hxs
      simp only [Submodule.coe_sum, Submodule.coe_smul] at this
      exact this.symm
    rw [LinearMap.mem_ker, hxsum, hfsum]
    simp only [map_sum, LinearMap.map_smul_of_tower, LinearMap.sum_apply, LinearMap.smul_apply,
      h, smul_zero, Finset.sum_const_zero]
