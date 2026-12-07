import OMAStatements.S_mo_254047
import Mathlib

/-!
# Proof of MathOverflow 254047: Descent of flatness from algebras to monoids II

Given sharp rational polyhedral cones `σ ≤ τ` in a finite-dimensional real vector space `V`
with lattice `N` and dual lattice `M`, let `A = τ^∨ ∩ M`, `B = σ^∨ ∩ M`, and `u : A →+ B`
be the inclusion. If `R[u] : R[A] →+* R[B]` is flat for some nontrivial commutative ring `R`,
then `u` is a flat monoid map.

Key steps:
1. Both `A` and `B` generate `M` as a group (since `σ` and `τ` are sharp rational polyhedral
   cones, their duals contain an interior lattice vector `m₀` strictly positive on `cone \ {0}`).
2. For any `b ∈ B`, write `b = a₁ - a₂` with `a₁, a₂ ∈ A`, giving `f s₂ * t = f s₁` for the
   monomials `t = x^b`, `s₁ = x^{a₁}`, `s₂ = x^{a₂}`.
3. Applying `Module.Flat.lTensor_exact` to the exact sequence `ker g → S × S → S` with
   `g (c₁, c₂) = (-s₂) * c₁ + s₁ * c₂` and cancelling the monomial `f s₂` shows `1 ∈ Ideal.map f I`
   for `I = {c ∈ R[A] : ∃ d ∈ R[A], f c * t = f d}`.
4. Extracting a term contributing to the degree-`0` coefficient `1 ≠ 0` yields `a ∈ A` and
   `b' ∈ B` with `u a + b' = 0` and `u a + b ∈ Set.range u`, giving `IsFlatMonoidMap u`.
-/

namespace OMA.Mo254047

open OMA.S_mo_254047

section ConePart

lemma mem_dualLattice_iff {V : Type*} [AddCommGroup V] [Module ℝ V] {ι : Type*}
    (basis : Module.Basis ι ℝ V) (m : Module.Dual ℝ V) :
    m ∈ dualLattice basis ↔ ∀ i, ∃ k : ℤ, (k : ℝ) = m (basis i) := by
  simp [dualLattice, AddSubgroup.mem_iInf, AddSubgroup.mem_comap, AddSubgroup.mem_zmultiples_iff]

lemma mem_latticeDual_iff {V : Type*} [AddCommGroup V] [Module ℝ V] {ι : Type*}
    (basis : Module.Basis ι ℝ V) (cone : PointedCone ℝ V) (m : Module.Dual ℝ V) :
    m ∈ latticeDual basis cone ↔ (∀ v ∈ cone, 0 ≤ m v) ∧ m ∈ dualLattice basis := by
  simp [latticeDual, Submodule.mem_toAddSubmonoid, PointedCone.mem_dual]

lemma dualLattice_subset_sub {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    (basis : Module.Basis (Fin (Module.finrank ℝ V)) ℝ V) (cone : PointedCone ℝ V)
    (hsal : cone.toConvexCone.Salient) (hrat : IsRationalPolyhedral basis cone)
    (u : Module.Dual ℝ V) (hu : u ∈ dualLattice basis) :
    ∃ a₁ a₂ : latticeDual basis cone, (a₁ : Module.Dual ℝ V) - (a₂ : Module.Dual ℝ V) = u := by
  classical
  rcases hrat with ⟨normals, hnormals_lat, rfl⟩
  have hnorm_mem :
      ∀ m ∈ normals, m ∈ latticeDual basis (PointedCone.dual LinearMap.id (normals : Set (Module.Dual ℝ V))) := by
    intro m hm
    rw [mem_latticeDual_iff]
    exact ⟨fun v hv => hv hm, hnormals_lat m hm⟩
  let m₀ : Module.Dual ℝ V := ∑ m ∈ normals, m
  have hm₀_mem :
      m₀ ∈ latticeDual basis (PointedCone.dual LinearMap.id (normals : Set (Module.Dual ℝ V))) :=
    sum_mem (fun m hm => hnorm_mem m hm)
  have hm₀_pos :
      ∀ v ∈ PointedCone.dual LinearMap.id (normals : Set (Module.Dual ℝ V)), v ≠ 0 → 0 < m₀ v := by
    intro v hv hv0
    have hnonneg : ∀ m ∈ normals, 0 ≤ m v := fun m hm => hv hm
    have hsum_nonneg : 0 ≤ ∑ m ∈ normals, m v := Finset.sum_nonneg hnonneg
    have hm₀_eval : m₀ v = ∑ m ∈ normals, m v := by simp [m₀]
    rw [hm₀_eval]
    refine lt_of_le_of_ne hsum_nonneg ?_
    intro hzero
    have hall : ∀ m ∈ normals, m v = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hzero.symm
    have hneg_mem : -v ∈ PointedCone.dual LinearMap.id (normals : Set (Module.Dual ℝ V)) := by
      intro m hm
      simp [hall m hm]
    exact hsal v hv hv0 hneg_mem
  let e := basis.equivFun
  let E := Fin (Module.finrank ℝ V) → ℝ
  let S : Set E :=
    {x : E | ‖x‖ = 1 ∧ e.symm x ∈ PointedCone.dual LinearMap.id (normals : Set (Module.Dual ℝ V))}
  by_cases hS : S.Nonempty
  · have hclosed_S : IsClosed S := by
      have h1 : IsClosed {x : E | ‖x‖ = 1} := isClosed_eq continuous_norm continuous_const
      have h2 :
          IsClosed {x : E | e.symm x ∈ PointedCone.dual LinearMap.id (normals : Set (Module.Dual ℝ V))} := by
        have heq :
            {x : E | e.symm x ∈ PointedCone.dual LinearMap.id (normals : Set (Module.Dual ℝ V))} =
              ⋂ m ∈ normals, {x : E | 0 ≤ m (e.symm x)} := by
          ext x
          simp [PointedCone.mem_dual]
        rw [heq]
        refine isClosed_biInter (fun m _ => ?_)
        exact isClosed_le continuous_const
          (LinearMap.continuous_of_finiteDimensional (m.comp e.symm.toLinearMap))
      exact h1.inter h2
    have hcompact_S : IsCompact S := by
      refine IsCompact.of_isClosed_subset (isCompact_closedBall (0 : E) 1) hclosed_S ?_
      intro x hx
      simp [Metric.mem_closedBall, dist_zero_right, hx.1]
    have hcont_f : Continuous (fun x : E => m₀ (e.symm x)) :=
      LinearMap.continuous_of_finiteDimensional (m₀.comp e.symm.toLinearMap)
    obtain ⟨x₀, hx₀S, hx₀min⟩ := hcompact_S.exists_isMinOn hS hcont_f.continuousOn
    have hx₀_ne : e.symm x₀ ≠ 0 := by
      intro h0
      have : x₀ = 0 := by simpa using congrArg e h0
      have hnorm : ‖x₀‖ = 0 := by simp [this]
      linarith [hx₀S.1]
    have hδ : 0 < m₀ (e.symm x₀) := hm₀_pos (e.symm x₀) hx₀S.2 hx₀_ne
    let δ := m₀ (e.symm x₀)
    let B : ℝ := ∑ i, |u (basis i)|
    obtain ⟨K, hK⟩ := exists_nat_ge (B / δ)
    have hKδ : B ≤ (K : ℝ) * δ := (div_le_iff₀ hδ).mp hK
    let w : Module.Dual ℝ V := (K : ℕ) • m₀ + u
    have hw_lat : w ∈ dualLattice basis :=
      add_mem (nsmul_mem ((mem_latticeDual_iff basis _ m₀).mp hm₀_mem).2 K) hu
    have hw_nonneg : ∀ v ∈ PointedCone.dual LinearMap.id (normals : Set (Module.Dual ℝ V)), 0 ≤ w v := by
      intro v hv
      by_cases hv0 : v = 0
      · simp [hv0]
      · have hev0 : e v ≠ 0 := by
          intro h
          exact hv0 (e.injective (by simp [h]))
        let r := ‖e v‖
        have hr : 0 < r := norm_pos_iff.mpr hev0
        let x : E := r⁻¹ • e v
        have hx_norm : ‖x‖ = 1 := by
          simp [x, r, norm_smul, inv_mul_cancel₀ hr.ne']
        have hx_cone :
            e.symm x ∈ PointedCone.dual LinearMap.id (normals : Set (Module.Dual ℝ V)) := by
          have hr_nonneg : 0 ≤ r⁻¹ := inv_nonneg.mpr hr.le
          have : e.symm x = r⁻¹ • v := by simp [x, map_smul, e.symm_apply_apply]
          rw [this]
          exact PointedCone.smul_mem _ hr_nonneg hv
        have hxS : x ∈ S := ⟨hx_norm, hx_cone⟩
        have hm₀_lb : δ ≤ m₀ (e.symm x) := hx₀min hxS
        have hu_ub : |u (e.symm x)| ≤ B := by
          have hrep : e.symm x = ∑ i, x i • basis i := by simp [e]
          rw [hrep, map_sum]
          calc |∑ i, u (x i • basis i)|
              ≤ ∑ i, |u (x i • basis i)| := Finset.abs_sum_le_sum_abs _ _
            _ = ∑ i, |x i| * |u (basis i)| := by
                refine Finset.sum_congr rfl (fun i _ => ?_)
                simp [map_smul, abs_mul]
            _ ≤ ∑ i, 1 * |u (basis i)| := by
                refine Finset.sum_le_sum (fun i _ => ?_)
                refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
                calc |x i| = ‖x i‖ := (Real.norm_eq_abs _).symm
                  _ ≤ ‖x‖ := norm_le_pi_norm x i
                  _ = 1 := hx_norm
            _ = B := by simp [B]
        have hw_x : 0 ≤ w (e.symm x) := by
          have hu_lb : -B ≤ u (e.symm x) := (abs_le.mp hu_ub).1
          have hKm₀ : (K : ℝ) * δ ≤ (K : ℝ) * m₀ (e.symm x) :=
            mul_le_mul_of_nonneg_left hm₀_lb (Nat.cast_nonneg K)
          simp only [w, LinearMap.add_apply, LinearMap.smul_apply, nsmul_eq_mul]
          linarith
        have hrel : e.symm x = r⁻¹ • v := by simp [x, map_smul, e.symm_apply_apply]
        rw [hrel, map_smul, smul_eq_mul] at hw_x
        have : 0 ≤ r * (r⁻¹ * w v) := mul_nonneg hr.le hw_x
        simpa [← mul_assoc, mul_inv_cancel₀ hr.ne'] using this
    refine ⟨⟨w, (mem_latticeDual_iff basis _ w).mpr ⟨hw_nonneg, hw_lat⟩⟩,
      ⟨(K : ℕ) • m₀, nsmul_mem hm₀_mem K⟩, ?_⟩
    simp [w]
  · have htriv : ∀ v ∈ PointedCone.dual LinearMap.id (normals : Set (Module.Dual ℝ V)), v = 0 := by
      intro v hv
      by_contra hv0
      have hev0 : e v ≠ 0 := fun h => hv0 (e.injective (by simp [h]))
      let r := ‖e v‖
      have hr : 0 < r := norm_pos_iff.mpr hev0
      let x := r⁻¹ • e v
      have hx_norm : ‖x‖ = 1 := by simp [x, r, norm_smul, inv_mul_cancel₀ hr.ne']
      have hx_cone :
          e.symm x ∈ PointedCone.dual LinearMap.id (normals : Set (Module.Dual ℝ V)) := by
        have : e.symm x = r⁻¹ • v := by simp [x, map_smul, e.symm_apply_apply]
        rw [this]
        exact PointedCone.smul_mem _ (inv_nonneg.mpr hr.le) hv
      exact hS ⟨x, hx_norm, hx_cone⟩
    refine ⟨⟨u, (mem_latticeDual_iff basis _ u).mpr ⟨fun v hv => by simp [htriv v hv], hu⟩⟩, 0, ?_⟩
    simp

end ConePart

section FlatPart

lemma coeff_single_mul_eq {R : Type*} {M : Type*} [CommRing R] [AddCommGroup M]
    {B : AddSubmonoid M} (b m : B) (g : AddMonoidAlgebra R B) :
    (AddMonoidAlgebra.single b (1 : R) * g).coeff (b + m) = g.coeff m := by
  classical
  refine AddMonoidAlgebra.induction_linear g (by simp) ?_ ?_
  · intro g₁ g₂ hg₁ hg₂
    simp [mul_add, hg₁, hg₂]
  · intro m' r
    rw [AddMonoidAlgebra.single_mul_single, one_mul, AddMonoidAlgebra.coeff_single,
      AddMonoidAlgebra.coeff_single, Finsupp.single_apply, Finsupp.single_apply]
    simp

lemma single_mul_eq_zero_iff {R : Type*} {M : Type*} [CommRing R] [AddCommGroup M]
    {B : AddSubmonoid M} (b : B) (g : AddMonoidAlgebra R B) :
    AddMonoidAlgebra.single b (1 : R) * g = 0 → g = 0 := by
  intro hg
  refine AddMonoidAlgebra.ext (Finsupp.ext fun m => ?_)
  have h := congrArg (fun p : AddMonoidAlgebra R B => p.coeff (b + m)) hg
  rw [coeff_single_mul_eq] at h
  simpa using h

lemma coeff_mapDomain_mul_single {R : Type*} {M : Type*} [CommRing R] [AddCommGroup M]
    {A B : AddSubmonoid M} (hAB : A ≤ B)
    (c : AddMonoidAlgebra R A) (b : B) (a : A) :
    (AddMonoidAlgebra.mapDomainRingHom R (AddSubmonoid.inclusion hAB) c *
      AddMonoidAlgebra.single b (1 : R)).coeff (AddSubmonoid.inclusion hAB a + b) = c.coeff a := by
  classical
  let u := AddSubmonoid.inclusion hAB
  change (AddMonoidAlgebra.mapDomainRingHom R u c * AddMonoidAlgebra.single b (1 : R)).coeff (u a + b) =
    c.coeff a
  refine AddMonoidAlgebra.induction_linear c (by simp) ?_ ?_
  · intro c₁ c₂ hc₁ hc₂
    rw [RingHom.map_add, add_mul, AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_add,
      Finsupp.add_apply, Finsupp.add_apply, hc₁, hc₂]
  · intro x r
    rw [AddMonoidAlgebra.mapDomainRingHom_apply, AddMonoidAlgebra.mapDomain_single,
      AddMonoidAlgebra.single_mul_single, mul_one,
      AddMonoidAlgebra.coeff_single, AddMonoidAlgebra.coeff_single,
      Finsupp.single_apply, Finsupp.single_apply]
    have hinj : u x + b = u a + b ↔ x = a := by
      constructor
      · intro h
        have h1 : u x = u a := add_right_cancel h
        have h2 : (u x : M) = (u a : M) := congrArg (Subtype.val : B → M) h1
        exact Subtype.ext h2
      · intro h
        subst h
        rfl
    simp [hinj]

lemma coeff_mapDomain_eq_zero_of_not_mem_range {R : Type*} {M : Type*} [CommRing R] [AddCommGroup M]
    {A B : AddSubmonoid M} (hAB : A ≤ B)
    (c : AddMonoidAlgebra R A) {m : B}
    (hm : m ∉ Set.range (AddSubmonoid.inclusion hAB)) :
    (AddMonoidAlgebra.mapDomainRingHom R (AddSubmonoid.inclusion hAB) c).coeff m = 0 := by
  classical
  let u := AddSubmonoid.inclusion hAB
  change (AddMonoidAlgebra.mapDomainRingHom R u c).coeff m = 0
  refine AddMonoidAlgebra.induction_linear c (by simp) ?_ ?_
  · intro c₁ c₂ hc₁ hc₂
    rw [RingHom.map_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, hc₁, hc₂, add_zero]
  · intro x r
    rw [AddMonoidAlgebra.mapDomainRingHom_apply, AddMonoidAlgebra.mapDomain_single,
      AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
    have hne : u x ≠ m := fun h => hm ⟨x, h⟩
    simp [hne]

lemma coeff_mapDomain_apply {R : Type*} {M : Type*} [CommRing R] [AddCommGroup M]
    {A B : AddSubmonoid M} (hAB : A ≤ B) (c : AddMonoidAlgebra R A) (a : A) :
    (AddMonoidAlgebra.mapDomainRingHom R (AddSubmonoid.inclusion hAB) c).coeff
      (AddSubmonoid.inclusion hAB a) = c.coeff a := by
  classical
  let u := AddSubmonoid.inclusion hAB
  change (AddMonoidAlgebra.mapDomainRingHom R u c).coeff (u a) = c.coeff a
  refine AddMonoidAlgebra.induction_linear c (by simp) ?_ ?_
  · intro c₁ c₂ hc₁ hc₂
    rw [RingHom.map_add, AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_add,
      Finsupp.add_apply, Finsupp.add_apply, hc₁, hc₂]
  · intro x r
    rw [AddMonoidAlgebra.mapDomainRingHom_apply, AddMonoidAlgebra.mapDomain_single,
      AddMonoidAlgebra.coeff_single, AddMonoidAlgebra.coeff_single,
      Finsupp.single_apply, Finsupp.single_apply]
    have hinj : u x = u a ↔ x = a := by
      constructor
      · intro h
        have h2 : (u x : M) = (u a : M) := congrArg (Subtype.val : B → M) h
        exact Subtype.ext h2
      · intro h
        subst h
        rfl
    simp [hinj]

lemma exists_of_coeff_zero_mul_ne_zero {R : Type*} {M : Type*} [CommRing R] [AddCommGroup M]
    {A B : AddSubmonoid M} (hAB : A ≤ B)
    (c : AddMonoidAlgebra R A) (q : AddMonoidAlgebra R B) :
    (AddMonoidAlgebra.mapDomainRingHom R (AddSubmonoid.inclusion hAB) c * q).coeff 0 ≠ 0 →
    ∃ (a : A) (b' : B), c.coeff a ≠ 0 ∧ AddSubmonoid.inclusion hAB a + b' = 0 := by
  classical
  let u := AddSubmonoid.inclusion hAB
  intro h
  rw [AddMonoidAlgebra.coeff_mul] at h
  change ((AddMonoidAlgebra.mapDomainRingHom R u c).coeff.sum fun m₁ r₁ =>
      q.coeff.sum fun m₂ r₂ => if m₁ + m₂ = 0 then r₁ * r₂ else 0) ≠ 0 at h
  obtain ⟨m₁, hm₁, hne₁⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  obtain ⟨m₂, _, hne₂⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne₁
  dsimp only at hne₂
  split_ifs at hne₂ with heq
  · have hm₁_nz : (AddMonoidAlgebra.mapDomainRingHom R u c).coeff m₁ ≠ 0 := by
      simpa using Finsupp.mem_support_iff.mp hm₁
    have hm₁_range : m₁ ∈ Set.range u := by
      by_contra hnot
      exact hm₁_nz (coeff_mapDomain_eq_zero_of_not_mem_range hAB c hnot)
    obtain ⟨a, ha⟩ := hm₁_range
    refine ⟨a, m₂, ?_, ?_⟩
    · rw [← coeff_mapDomain_apply hAB c a, ha]
      exact hm₁_nz
    · rw [ha]
      exact heq
  · contradiction

lemma mem_ideal_map_exists {S T : Type*} [CommRing S] [CommRing T] (f : S →+* T)
    (I : Ideal S) {y : T} (hy : y ∈ Ideal.map f I) :
    ∃ L : List (T × S), (∀ p ∈ L, p.2 ∈ I) ∧ y = (L.map (fun p => p.1 * f p.2)).sum := by
  classical
  rw [Ideal.map] at hy
  refine Submodule.span_induction (p := fun y _ =>
      ∃ L : List (T × S), (∀ p ∈ L, p.2 ∈ I) ∧ y = (L.map (fun p => p.1 * f p.2)).sum) ?_ ?_ ?_ ?_ hy
  · intro x hx
    rcases hx with ⟨c, hc, rfl⟩
    exact ⟨[(1, c)], fun p hp => by simp only [List.mem_singleton] at hp; rw [hp]; exact hc, by simp⟩
  · exact ⟨[], fun _ hp => by simp at hp, by simp⟩
  · intro x y _ _ ⟨L₁, hL₁, hx⟩ ⟨L₂, hL₂, hy'⟩
    refine ⟨L₁ ++ L₂, fun p hp => ?_, ?_⟩
    · rcases List.mem_append.mp hp with hp1 | hp2
      · exact hL₁ p hp1
      · exact hL₂ p hp2
    · simp [hx, hy']
  · intro r x _ ⟨L, hL, hx⟩
    refine ⟨L.map (fun p => (r * p.1, p.2)), fun p hp => ?_, ?_⟩
    · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
      exact hL q hq
    · rw [smul_eq_mul, hx]
      clear hL hx
      induction L with
      | nil => simp
      | cons p ps ih =>
        simp only [List.map_cons, List.sum_cons]
        rw [mul_add, ← ih, mul_assoc]

lemma flat_monoid_of_ringHom_flat
    {M : Type*} [AddCommGroup M] {A B : AddSubmonoid M} (hAB : A ≤ B)
    (hgen : ∀ b : B, ∃ a₁ a₂ : A, (a₁ : M) - (a₂ : M) = b)
    {R : Type*} [CommRing R] [Nontrivial R]
    (hflat : RingHom.Flat (AddMonoidAlgebra.mapDomainRingHom R (AddSubmonoid.inclusion hAB))) :
    IsFlatMonoidMap (AddSubmonoid.inclusion hAB) := by
  classical
  let u := AddSubmonoid.inclusion hAB
  let S := AddMonoidAlgebra R A
  let T := AddMonoidAlgebra R B
  let f : S →+* T := AddMonoidAlgebra.mapDomainRingHom R u
  let _ : Algebra S T := f.toAlgebra
  have _ : Module.Flat S T := hflat
  have hstep : ∀ b : B, ∃ a f_elt : A, -(f_elt : M) ∈ B ∧ (a : M) - (f_elt : M) = (b : M) := by
    intro b
    obtain ⟨a₁, a₂, ha⟩ := hgen b
    have hua : u a₂ + b = u a₁ := by
      apply Subtype.ext
      change (a₂ : M) + (b : M) = (a₁ : M)
      rw [← ha]
      abel
    let t : T := AddMonoidAlgebra.single b (1 : R)
    let s₁ : S := AddMonoidAlgebra.single a₁ (1 : R)
    let s₂ : S := AddMonoidAlgebra.single a₂ (1 : R)
    have hft : f s₂ * t = f s₁ := by
      rw [show f s₂ = AddMonoidAlgebra.single (u a₂) (1 : R) from by
        rw [show f = AddMonoidAlgebra.mapDomainRingHom R u from rfl,
          AddMonoidAlgebra.mapDomainRingHom_apply, AddMonoidAlgebra.mapDomain_single]]
      rw [show f s₁ = AddMonoidAlgebra.single (u a₁) (1 : R) from by
        rw [show f = AddMonoidAlgebra.mapDomainRingHom R u from rfl,
          AddMonoidAlgebra.mapDomainRingHom_apply, AddMonoidAlgebra.mapDomain_single]]
      rw [AddMonoidAlgebra.single_mul_single, one_mul, hua]
    let I : Ideal S :=
      { carrier := {c : S | ∃ d : S, f c * t = f d}
        zero_mem' := ⟨0, by simp⟩
        add_mem' := fun {c₁ c₂} ⟨d₁, hd₁⟩ ⟨d₂, hd₂⟩ =>
          ⟨d₁ + d₂, by simp [map_add, add_mul, hd₁, hd₂]⟩
        smul_mem' := fun r {c} ⟨d, hd⟩ =>
          ⟨r * d, by
            rw [smul_eq_mul, map_mul, mul_assoc, hd, ← map_mul]⟩ }
    let g : S × S →ₗ[S] S :=
      { toFun := fun p => (-s₂) * p.1 + s₁ * p.2
        map_add' := fun p q => by simp; ring
        map_smul' := fun r p => by simp [smul_eq_mul]; ring }
    let ι : g.ker →ₗ[S] S × S := g.ker.subtype
    have hex_ker : Function.Exact ⇑ι ⇑g := LinearMap.exact_subtype_ker_map g
    have hex_T : Function.Exact ⇑(LinearMap.lTensor T ι) ⇑(LinearMap.lTensor T g) :=
      Module.Flat.lTensor_exact T hex_ker
    let w : TensorProduct S T (S × S) :=
      t ⊗ₜ[S] (1, 0) + (1 : T) ⊗ₜ[S] (0, 1)
    have hgw : (LinearMap.lTensor T g) w = 0 := by
      simp only [w, map_add, LinearMap.lTensor_tmul, g, LinearMap.coe_mk, AddHom.coe_mk,
        mul_one, mul_zero, add_zero, zero_add]
      have h1 : t ⊗ₜ[S] (-s₂) = ((-s₂) • t) ⊗ₜ[S] (1 : S) := by
        calc t ⊗ₜ[S] (-s₂) = t ⊗ₜ[S] ((-s₂) • (1 : S)) := by simp
          _ = ((-s₂) • t) ⊗ₜ[S] (1 : S) := (TensorProduct.smul_tmul (-s₂) t (1 : S)).symm
      have h2 : (1 : T) ⊗ₜ[S] s₁ = (s₁ • (1 : T)) ⊗ₜ[S] (1 : S) := by
        calc (1 : T) ⊗ₜ[S] s₁ = (1 : T) ⊗ₜ[S] (s₁ • (1 : S)) := by simp
          _ = (s₁ • (1 : T)) ⊗ₜ[S] (1 : S) := (TensorProduct.smul_tmul s₁ (1 : T) (1 : S)).symm
      rw [h1, h2, ← TensorProduct.add_tmul]
      have hsum : (-s₂) • t + s₁ • (1 : T) = 0 := by
        rw [neg_smul, Algebra.smul_def, Algebra.smul_def]
        change -(f s₂ * t) + f s₁ * 1 = 0
        rw [hft, mul_one, neg_add_cancel]
      rw [hsum, TensorProduct.zero_tmul]
    obtain ⟨ξ, hξ⟩ := hex_T w |>.mp hgw
    let π₂ : TensorProduct S T (S × S) →ₗ[S] T :=
      TensorProduct.lift
        { toFun := fun z =>
            { toFun := fun p => z * f p.2
              map_add' := fun p q => by simp [mul_add]
              map_smul' := fun r p => by
                change z * f (r * p.2) = r • (z * f p.2)
                rw [map_mul, Algebra.smul_def]
                change z * (f r * f p.2) = f r * (z * f p.2)
                ring }
          map_add' := fun z₁ z₂ => LinearMap.ext fun p => by simp [add_mul]
          map_smul' := fun r z => LinearMap.ext fun p => by
            dsimp
            rw [Algebra.smul_def, Algebra.smul_def]
            ring }
    have hπw : π₂ w = 1 := by
      simp [w, π₂]
    have hmem_J : ∀ η : TensorProduct S T g.ker, π₂ ((LinearMap.lTensor T ι) η) ∈ Ideal.map f I := by
      intro η
      refine TensorProduct.induction_on η (by simp) ?_ ?_
      · intro z k
        have hk : (-s₂) * k.1.1 + s₁ * k.1.2 = 0 := k.2
        have hrelS : s₁ * k.1.2 = s₂ * k.1.1 := by
          have := eq_neg_of_add_eq_zero_right hk
          rw [this]
          ring
        have hrelT : f s₁ * f k.1.2 = f s₂ * f k.1.1 := by
          simpa [map_mul] using congrArg f hrelS
        have hcancel : f s₂ * (f k.1.2 * t - f k.1.1) = 0 := by
          calc f s₂ * (f k.1.2 * t - f k.1.1)
              = (f s₂ * t) * f k.1.2 - f s₂ * f k.1.1 := by ring
            _ = f s₁ * f k.1.2 - f s₂ * f k.1.1 := by rw [hft]
            _ = 0 := sub_eq_zero.mpr hrelT
        have hfs₂ : f s₂ = AddMonoidAlgebra.single (u a₂) (1 : R) := by
          rw [show f = AddMonoidAlgebra.mapDomainRingHom R u from rfl,
            AddMonoidAlgebra.mapDomainRingHom_apply, AddMonoidAlgebra.mapDomain_single]
        rw [hfs₂] at hcancel
        have hkI : k.1.2 ∈ I := ⟨k.1.1, sub_eq_zero.mp (single_mul_eq_zero_iff (u a₂) _ hcancel)⟩
        have hval : π₂ ((LinearMap.lTensor T ι) (z ⊗ₜ[S] k)) = z * f k.1.2 := by
          simp [π₂, ι]
        rw [hval]
        exact Ideal.mul_mem_left _ z (Ideal.mem_map_of_mem f hkI)
      · intro x y hx hy
        simp only [map_add]
        exact Ideal.add_mem _ hx hy
    have h1J : (1 : T) ∈ Ideal.map f I := by
      rw [← hπw, ← hξ]
      exact hmem_J ξ
    obtain ⟨L, hLI, hLsum⟩ := mem_ideal_map_exists f I h1J
    have hcoeff1 : ((L.map (fun p => p.1 * f p.2)).sum).coeff 0 ≠ 0 := by
      rw [← hLsum]
      simp
    have hex_term : ∃ p ∈ L, (f p.2 * p.1).coeff 0 ≠ 0 := by
      clear hLI hLsum
      induction L with
      | nil => simp at hcoeff1
      | cons p ps ih =>
        simp only [List.map_cons, List.sum_cons] at hcoeff1
        rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply] at hcoeff1
        by_cases hp : (p.1 * f p.2).coeff 0 ≠ 0
        · refine ⟨p, List.mem_cons.mpr (Or.inl rfl), ?_⟩
          simpa [mul_comm] using hp
        · have hps : ((ps.map (fun p => p.1 * f p.2)).sum).coeff 0 ≠ 0 := by
            intro h0
            apply hcoeff1
            simp [not_ne_iff.mp hp, h0]
          obtain ⟨q, hqL, hq0⟩ := ih hps
          exact ⟨q, List.mem_cons.mpr (Or.inr hqL), hq0⟩
    obtain ⟨⟨q, c⟩, hqcL, hcq0⟩ := hex_term
    have hcI : c ∈ I := hLI (q, c) hqcL
    obtain ⟨d, hd⟩ := hcI
    obtain ⟨a_bot, b', hca_bot, hab'⟩ := exists_of_coeff_zero_mul_ne_zero hAB c q hcq0
    have hfd_nz : (f d).coeff (u a_bot + b) ≠ 0 := by
      rw [← hd]
      rw [coeff_mapDomain_mul_single hAB c b a_bot]
      exact hca_bot
    have hrange : u a_bot + b ∈ Set.range u := by
      by_contra hnot
      exact hfd_nz (coeff_mapDomain_eq_zero_of_not_mem_range hAB d hnot)
    obtain ⟨a_top, ha_top⟩ := hrange
    refine ⟨a_top, a_bot, ?_, ?_⟩
    · have hval : -(a_bot : M) = (b' : M) := by
        have := congrArg Subtype.val hab'
        change (a_bot : M) + (b' : M) = 0 at this
        exact eq_neg_of_add_eq_zero_right this |>.symm
      rw [hval]
      exact b'.2
    · have hval := congrArg Subtype.val ha_top
      change (a_top : M) = (a_bot : M) + (b : M) at hval
      rw [hval]
      abel
  constructor
  · intro b b'
    obtain ⟨a₁, f₁, hf₁B, h1⟩ := hstep b
    obtain ⟨a₂, f₂, hf₂B, h2⟩ := hstep b'
    have hc_mem : -((f₁ : M) + (f₂ : M)) ∈ B := by
      rw [neg_add]
      exact B.add_mem hf₁B hf₂B
    let c : B := ⟨-((f₁ : M) + (f₂ : M)), hc_mem⟩
    refine ⟨c, a₁ + f₂, a₂ + f₁, ?_, ?_⟩
    · apply Subtype.ext
      change (a₁ : M) + (f₂ : M) + -((f₁ : M) + (f₂ : M)) = (b : M)
      rw [← h1]
      abel
    · apply Subtype.ext
      change (a₂ : M) + (f₁ : M) + -((f₁ : M) + (f₂ : M)) = (b' : M)
      rw [← h2]
      abel
  · intro b a a' h
    have ha : a = a' := by
      apply Subtype.ext
      have := congrArg Subtype.val h
      change (a : M) + (b : M) = (a' : M) + (b : M) at this
      exact add_right_cancel this
    subst ha
    exact ⟨b, 0, by simp, rfl⟩

end FlatPart

end OMA.Mo254047

theorem OMA.solution : type_of% @OMA.S_mo_254047.main := by
  intro V _ _ _ basis σ τ _ _ hτ_sal hτ_rat h ⟨R, _, _, hflat⟩
  refine OMA.Mo254047.flat_monoid_of_ringHom_flat _ ?_ hflat
  intro b
  exact OMA.Mo254047.dualLattice_subset_sub basis τ hτ_sal hτ_rat (b : Module.Dual ℝ V) b.2.2
