import OMAStatements.S_mo_403284

namespace OMA.P_mo_403284

private lemma exists_eval_ne {K : Type} [Field K] [CharZero K] {n : ℕ}
    (f : MvPolynomial (Fin n) K) (hf : ∀ c : K, f ≠ MvPolynomial.C c) :
    ∃ p q : Fin n → K, MvPolynomial.eval p f ≠ MvPolynomial.eval q f := by
  by_contra h
  push Not at h
  have heq : f = MvPolynomial.C (MvPolynomial.eval 0 f) := by
    apply MvPolynomial.funext
    intro x
    rw [MvPolynomial.eval_C]
    exact h x 0
  exact hf (MvPolynomial.eval 0 f) heq

private lemma not_isUnit_of_one_le_natDegree {L : Type*} [Field L]
    {P : Polynomial L} (hP : 1 ≤ P.natDegree) : ¬ IsUnit P := by
  intro hu
  have h0 := Polynomial.natDegree_eq_zero_of_isUnit hu
  omega

end OMA.P_mo_403284

theorem OMA.solution : type_of% @OMA.S_mo_403284.main := by
  intro K _ _ n hn f hf
  have : NeZero n := ⟨by omega⟩
  rcases OMA.P_mo_403284.exists_eval_ne f hf with ⟨p, q, hpq⟩
  refine ⟨fun i => MvPolynomial.C (q i - p i) * MvPolynomial.X 0 ^ 2 + MvPolynomial.C (p i), ?_⟩
  dsimp only
  set L := AlgebraicClosure K
  set ι : K →+* L := algebraMap K L
  set u : Fin n → MvPolynomial (Fin n) K :=
    fun i => MvPolynomial.C (q i - p i) * MvPolynomial.X 0 ^ 2 + MvPolynomial.C (p i)
  set h : Polynomial K :=
    MvPolynomial.eval₂ Polynomial.C (fun i => Polynomial.C (q i - p i) * Polynomial.X + Polynomial.C (p i)) f
  set g : Polynomial K :=
    MvPolynomial.eval₂ Polynomial.C (fun i => Polynomial.C (q i - p i) * Polynomial.X ^ 2 + Polynomial.C (p i)) f
  have hev0 : h.eval 0 = MvPolynomial.eval p f := by
    have hcomp : (Polynomial.evalRingHom (0 : K)).comp
        (MvPolynomial.eval₂Hom Polynomial.C
          (fun i => Polynomial.C (q i - p i) * Polynomial.X + Polynomial.C (p i))) =
        MvPolynomial.eval p := by
      apply MvPolynomial.ringHom_ext
      · intro c; simp
      · intro i; simp
    exact RingHom.congr_fun hcomp f
  have hev1 : h.eval 1 = MvPolynomial.eval q f := by
    have hcomp : (Polynomial.evalRingHom (1 : K)).comp
        (MvPolynomial.eval₂Hom Polynomial.C
          (fun i => Polynomial.C (q i - p i) * Polynomial.X + Polynomial.C (p i))) =
        MvPolynomial.eval q := by
      apply MvPolynomial.ringHom_ext
      · intro c; simp
      · intro i; simp
    exact RingHom.congr_fun hcomp f
  have hh_deg : 1 ≤ h.natDegree := by
    by_contra h0
    have hdeg0 : h.natDegree = 0 := by omega
    rw [Polynomial.eq_C_of_natDegree_eq_zero hdeg0] at hev0 hev1
    simp only [Polynomial.eval_C] at hev0 hev1
    exact hpq (hev0.symm.trans hev1)
  have hg_comp : g = h.comp (Polynomial.X ^ 2) := by
    have hcomp : (Polynomial.eval₂RingHom Polynomial.C (Polynomial.X ^ 2 : Polynomial K)).comp
        (MvPolynomial.eval₂Hom Polynomial.C
          (fun i => Polynomial.C (q i - p i) * Polynomial.X + Polynomial.C (p i))) =
        MvPolynomial.eval₂Hom Polynomial.C
          (fun i => Polynomial.C (q i - p i) * Polynomial.X ^ 2 + Polynomial.C (p i)) := by
      apply MvPolynomial.ringHom_ext
      · intro c; simp
      · intro i; simp
    have hfun := RingHom.congr_fun hcomp f
    exact hfun.symm
  have hg_deg : 2 ≤ g.natDegree := by
    rw [hg_comp, Polynomial.natDegree_comp, Polynomial.natDegree_X_pow]
    omega
  set gBar : Polynomial L := Polynomial.map ι g
  have hgBar_deg : 2 ≤ gBar.natDegree := by
    rw [show gBar = Polynomial.map ι g from rfl,
      Polynomial.natDegree_map_eq_of_injective (RingHom.injective ι) g]
    exact hg_deg
  have hgBar_ne : gBar ≠ 0 := by
    intro h0
    rw [h0, Polynomial.natDegree_zero] at hgBar_deg
    omega
  have hgBar_deg_ne : gBar.degree ≠ 0 := by
    intro h0
    have := Polynomial.natDegree_eq_zero_iff_degree_le_zero.mpr (le_of_eq h0)
    omega
  rcases IsAlgClosed.exists_root gBar hgBar_deg_ne with ⟨r, hr⟩
  rcases Polynomial.dvd_iff_isRoot.mpr hr with ⟨w, hw⟩
  have hw_ne : w ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hw
    exact hgBar_ne hw
  have hw_deg : 1 ≤ w.natDegree := by
    have hmul : gBar.natDegree = (Polynomial.X - Polynomial.C r).natDegree + w.natDegree := by
      rw [hw, Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero r) hw_ne]
    rw [Polynomial.natDegree_X_sub_C] at hmul
    omega
  set evX0 : Polynomial L →+* MvPolynomial (Fin n) L :=
    Polynomial.eval₂RingHom MvPolynomial.C (MvPolynomial.X 0)
  set toPoly : MvPolynomial (Fin n) L →+* Polynomial L :=
    MvPolynomial.eval₂Hom Polynomial.C (fun i => if i = 0 then Polynomial.X else 0)
  have hleft : ∀ P : Polynomial L, toPoly (evX0 P) = P := by
    have hcomp : toPoly.comp evX0 = RingHom.id (Polynomial L) := by
      apply Polynomial.ringHom_ext
      · intro c; simp [toPoly, evX0]
      · simp [toPoly, evX0]
    exact fun P => RingHom.congr_fun hcomp P
  have hv_eq : MvPolynomial.map ι (MvPolynomial.eval₂Hom MvPolynomial.C u f) = evX0 gBar := by
    have hcomp : (MvPolynomial.map ι).comp (MvPolynomial.eval₂Hom MvPolynomial.C u) =
        evX0.comp ((Polynomial.mapRingHom ι).comp
          (MvPolynomial.eval₂Hom Polynomial.C
            (fun i => Polynomial.C (q i - p i) * Polynomial.X ^ 2 + Polynomial.C (p i)))) := by
      apply MvPolynomial.ringHom_ext
      · intro c; simp [evX0]
      · intro i; simp [u, evX0]
    exact RingHom.congr_fun hcomp f
  rw [hv_eq]
  refine ⟨?_, ?_, ?_⟩
  · intro h0
    have hP := congrArg toPoly h0
    rw [hleft gBar, map_zero] at hP
    exact hgBar_ne hP
  · intro hu
    have hu' := RingHom.isUnit_map toPoly hu
    rw [hleft gBar] at hu'
    exact OMA.P_mo_403284.not_isUnit_of_one_le_natDegree (by omega) hu'
  · intro hirr
    have hprod : evX0 gBar = evX0 (Polynomial.X - Polynomial.C r) * evX0 w := by
      rw [← map_mul, ← hw]
    rcases hirr.isUnit_or_isUnit hprod with ha | hb
    · have ha' := RingHom.isUnit_map toPoly ha
      rw [hleft] at ha'
      exact OMA.P_mo_403284.not_isUnit_of_one_le_natDegree
        (by rw [Polynomial.natDegree_X_sub_C]) ha'
    · have hb' := RingHom.isUnit_map toPoly hb
      rw [hleft] at hb'
      exact OMA.P_mo_403284.not_isUnit_of_one_le_natDegree hw_deg hb'
