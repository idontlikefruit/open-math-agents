import OMAReductions.R_arxiv_2111_10976_R1
import Mathlib

-- Projective dimension theorem: homogeneous f_1..f_k in m > k variables over an algebraically closed field have a common nonzero zero (Nullstellensatz, Krull height theorem, translation invariance of maximal ideal heights).

namespace OMA.P_A2111R1H2

open MvPolynomial Ideal

section
variable {F : Type} [Field F] [IsAlgClosed F] {m : ℕ}

/-- translation `X i ↦ X i + a i` -/
noncomputable def shift (a : Fin m → F) :
    MvPolynomial (Fin m) F ≃ₐ[F] MvPolynomial (Fin m) F :=
  AlgEquiv.ofAlgHom (aeval fun i => X i + C (a i)) (aeval fun i => X i - C (a i))
    (by ext i : 1; simp) (by ext i : 1; simp)

theorem aeval_shift (a x : Fin m → F) (p : MvPolynomial (Fin m) F) :
    aeval x (shift a p) = aeval (x + a) p := by
  show aeval x (aeval (fun i => X i + C (a i)) p) = _
  rw [← AlgHom.comp_apply, MvPolynomial.comp_aeval]
  have hfun : (fun i => aeval x (X i + C (a i))) = x + a := by
    funext i
    simp
  rw [hfun]

theorem vanishing_eq_comap (a : Fin m → F) :
    (vanishingIdeal F ({a} : Set (Fin m → F)) : Ideal (MvPolynomial (Fin m) F)) =
      (vanishingIdeal F ({0} : Set (Fin m → F))).comap (shift a).toRingEquiv := by
  ext p
  rw [Ideal.mem_comap, mem_vanishingIdeal_singleton_iff, mem_vanishingIdeal_singleton_iff]
  show _ ↔ aeval 0 (shift a p) = 0
  rw [aeval_shift, zero_add]

theorem height_eq (a : Fin m → F) :
    (vanishingIdeal F ({a} : Set (Fin m → F)) : Ideal (MvPolynomial (Fin m) F)).height =
      (vanishingIdeal F ({0} : Set (Fin m → F)) : Ideal (MvPolynomial (Fin m) F)).height := by
  rw [vanishing_eq_comap a, RingEquiv.height_comap]

theorem dim_eq : ringKrullDim (MvPolynomial (Fin m) F) = m := by
  rw [MvPolynomial.ringKrullDim_of_isNoetherianRing, ringKrullDim_eq_zero_of_field, Nat.card_fin,
    zero_add]

theorem m_le_height : (m : WithBot ℕ∞) ≤
    ((vanishingIdeal F ({0} : Set (Fin m → F)) : Ideal (MvPolynomial (Fin m) F)).height :
      WithBot ℕ∞) := by
  have h : ringKrullDim (MvPolynomial (Fin m) F) ≤
      ((vanishingIdeal F ({0} : Set (Fin m → F)) : Ideal (MvPolynomial (Fin m) F)).height :
        WithBot ℕ∞) := by
    rw [ringKrullDim_le_iff_isMaximal_height_le]
    intro P hP
    obtain ⟨a, rfl⟩ := isMaximal_iff_eq_vanishingIdeal_singleton.mp hP
    rw [height_eq a]
  rwa [dim_eq] at h

theorem h2_core (k : ℕ) (f : Fin k → MvPolynomial (Fin m) F) (e : Fin k → ℕ)
    (he : ∀ i, 0 < e i) (hf : ∀ i, (f i).IsHomogeneous (e i)) (hkm : k < m) :
    ∃ x : Fin m → F, x ≠ 0 ∧ ∀ i : Fin k, MvPolynomial.eval x (f i) = 0 := by
  classical
  by_contra hcon
  push Not at hcon
  set I : Ideal (MvPolynomial (Fin m) F) := Ideal.span (Set.range f) with hI
  set M0 : Ideal (MvPolynomial (Fin m) F) := vanishingIdeal F ({0} : Set (Fin m → F)) with hM0
  have hzero : ∀ i, eval 0 (f i) = 0 := by
    intro i
    rw [MvPolynomial.eval_zero, constantCoeff_eq]
    by_contra h
    have := hf i h
    simp at this
    exact (he i).ne this
  have hZ : zeroLocus F I = {0} := by
    ext x
    rw [hI, zeroLocus_span]
    simp only [Set.mem_ofPred_eq, Set.forall_mem_range, Set.mem_singleton_iff]
    constructor
    · intro h
      by_contra hx
      obtain ⟨i, hi⟩ := hcon x hx
      exact hi (h i)
    · rintro rfl i
      exact hzero i
  have hrad : I.radical = M0 := by
    rw [← vanishingIdeal_zeroLocus_eq_radical (K := F), hZ]
  have hIM : I ≤ M0 := hrad ▸ Ideal.le_radical
  have hKr := height_le_ringKrullDim_quotient_add_spanFinrank (p := M0) hIM
  have hD : ringKrullDim (MvPolynomial (Fin m) F ⧸ I) ≤ 0 := by
    have : Ring.KrullDimLE 0 (MvPolynomial (Fin m) F ⧸ I) := by
      refine Ring.KrullDimLE.mk₀ fun Q hQ => ?_
      have hc : (Q.comap (Ideal.Quotient.mk I)).IsPrime := Ideal.IsPrime.comap _
      have hle : I ≤ Q.comap (Ideal.Quotient.mk I) := by
        intro x hx
        rw [Ideal.mem_comap, Ideal.Quotient.eq_zero_iff_mem.mpr hx]
        exact Q.zero_mem
      have hle2 : M0 ≤ Q.comap (Ideal.Quotient.mk I) := by
        rw [← hrad]
        exact (Ideal.IsPrime.radical_le_iff hc).mpr hle
      have hmax0 : M0.IsMaximal := by rw [hM0]; infer_instance
      have heq : Q.comap (Ideal.Quotient.mk I) = M0 :=
        (hmax0.eq_of_le hc.ne_top hle2).symm
      have hmax : (Q.comap (Ideal.Quotient.mk I)).IsMaximal := heq ▸ hmax0
      have hQ' : Q = (Q.comap (Ideal.Quotient.mk I)).map (Ideal.Quotient.mk I) :=
        (Ideal.map_comap_of_surjective _ Ideal.Quotient.mk_surjective Q).symm
      rw [hQ']
      refine hmax.map_of_surjective_of_ker_le Ideal.Quotient.mk_surjective ?_
      rw [Ideal.mk_ker]
      exact hle
    exact Ring.krullDimLE_iff.mp this
  have hS : I.spanFinrank ≤ k := by
    have h1 := Submodule.spanFinrank_span_le_ncard_of_finite (R := MvPolynomial (Fin m) F)
      (Set.finite_range f)
    have h2 : (Set.range f).ncard ≤ k := by
      have := Set.ncard_image_le (f := f) (Set.finite_univ (α := Fin k))
      rw [Set.image_univ, Set.ncard_univ, Nat.card_fin] at this
      exact this
    exact h1.trans h2
  have hm := m_le_height (F := F) (m := m)
  have hchain : (m : WithBot ℕ∞) ≤ 0 + (k : WithBot ℕ∞) := by
    refine hm.trans (hKr.trans ?_)
    gcongr
  rw [zero_add] at hchain
  have : m ≤ k := by exact_mod_cast hchain
  omega

end

end OMA.P_A2111R1H2

theorem OMA.solution : OMA.R_arxiv_2111_10976_R1.H2 := fun _ _ hAC m k f e he hf hkm => @OMA.P_A2111R1H2.h2_core _ _ hAC m k f e he hf hkm
