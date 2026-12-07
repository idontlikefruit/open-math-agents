import OMAStatements.S_mo_302735
import Mathlib

namespace OMA.P302735
open OMA.S_mo_302735

noncomputable def endCongr {A B : Type*} [AddCommGroup A] [AddCommGroup B] (e : B ≃+ A) :
    AddMonoid.End B ≃+* AddMonoid.End A where
  toFun g := (e : B →+ A).comp (g.comp (e.symm : A →+ B))
  invFun g := (e.symm : A →+ B).comp (g.comp (e : B →+ A))
  left_inv g := by
    ext x; change e.symm (e (g (e.symm (e x)))) = g x; simp
  right_inv g := by
    ext x; change e (e.symm (g (e (e.symm x)))) = g x; simp
  map_mul' f g := by
    ext x; change e (f (g (e.symm x))) = e (f (e.symm (e (g (e.symm x))))); simp
  map_add' f g := by
    ext x; change e ((f + g) (e.symm x)) = e (f (e.symm x)) + e (g (e.symm x))
    exact map_add e _ _

noncomputable def phi {ι : Type*} (N : Submodule ℤ (Free ι)) :
    stabilizer N →+* AddMonoid.End (Free ι ⧸ N) where
  toFun f := (N.mapQ N (f : Module.End ℤ (Free ι)) (fun x hx => f.2 x hx)).toAddMonoidHom
  map_one' := by
    ext x
    obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective N x
    rfl
  map_mul' f g := by
    ext x
    obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective N x
    rfl
  map_zero' := by
    ext x
    obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective N x
    rfl
  map_add' f g := by
    ext x
    obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective N x
    rfl

theorem phi_mk {ι : Type*} (N : Submodule ℤ (Free ι)) (f : stabilizer N) (y : Free ι) :
    phi N f (Submodule.Quotient.mk y) = Submodule.Quotient.mk ((f : Module.End ℤ (Free ι)) y) :=
  rfl

theorem phi_surj {ι : Type*} (N : Submodule ℤ (Free ι)) : Function.Surjective (phi N) := by
  intro g
  obtain ⟨h, hh⟩ := Module.projective_lifting_property (N.mkQ)
    ((g.toIntLinearMap).comp N.mkQ) (Submodule.mkQ_surjective N)
  have hN : ∀ x ∈ N, h x ∈ N := by
    intro x hx
    have := congrArg (fun F => F x) hh
    simp only [LinearMap.coe_comp, Function.comp_apply, Submodule.mkQ_apply] at this
    rw [← Submodule.Quotient.mk_eq_zero, this, (Submodule.Quotient.mk_eq_zero N).2 hx, map_zero]
  refine ⟨⟨h, hN⟩, ?_⟩
  ext x
  obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective N x
  have := congrArg (fun F => F y) hh
  simp only [LinearMap.coe_comp, Function.comp_apply, Submodule.mkQ_apply] at this
  rw [phi_mk]; exact this

theorem mem_ker_phi {ι : Type*} (N : Submodule ℤ (Free ι)) (f : stabilizer N) :
    f ∈ RingHom.ker (phi N) ↔ ∀ x, (f : Module.End ℤ (Free ι)) x ∈ N := by
  rw [RingHom.mem_ker]
  constructor
  · intro h x
    have := congrArg (fun F : AddMonoid.End (Free ι ⧸ N) => F (Submodule.Quotient.mk x)) h
    rw [phi_mk] at this
    change Submodule.Quotient.mk _ = (0 : Free ι ⧸ N) at this
    rwa [Submodule.Quotient.mk_eq_zero] at this
  · intro h
    ext x
    obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective N x
    rw [phi_mk]
    change Submodule.Quotient.mk _ = (0 : Free ι ⧸ N)
    rw [Submodule.Quotient.mk_eq_zero]; exact h y

end OMA.P302735

open OMA.P302735 OMA.S_mo_302735 in
theorem OMA.solution : type_of% @OMA.S_mo_302735.main := by
  intro R _
  constructor
  · rintro ⟨A, _, ⟨eR⟩⟩
    let π : Free A →ₗ[ℤ] A := Finsupp.linearCombination ℤ id
    have hπ : Function.Surjective π := fun a => ⟨Finsupp.single a 1, by simp [π]⟩
    let N := LinearMap.ker π
    let e : (Free A ⧸ N) ≃ₗ[ℤ] A := π.quotKerEquivOfSurjective hπ
    refine ⟨A, N, RingHom.ker (phi N), inferInstance, mem_ker_phi N, ⟨?_⟩⟩
    exact eR.trans ((endCongr e.toAddEquiv).symm.trans
      (RingHom.quotientKerEquivOfSurjective (phi_surj N)).symm)
  · rintro ⟨ι, N, I, _, hI, ⟨eR⟩⟩
    have hIk : I = RingHom.ker (phi N) := by
      ext f; rw [hI, mem_ker_phi]
    exact ⟨Free ι ⧸ N, inferInstance, ⟨eR.trans ((Ideal.quotEquivOfEq hIk).trans
      (RingHom.quotientKerEquivOfSurjective (phi_surj N)))⟩⟩
