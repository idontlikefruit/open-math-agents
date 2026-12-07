import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H2_R2_H2_R4_H2_R1_H1_R1_H2_R1
import Mathlib

/-!
# Proof of `WeierstrassCurve.Affine.Rat.weakBSD.R1.H3.R1.H2.R2.H2.R4.H2.R1.H1.R1.H2.R1.H1`

For coprime natural numbers `a, b`, multiplication defines a 4-to-1 map from pairs of Gaussian
integers of norms `a` and `b` to Gaussian integers of norm `a * b`. For `a, b > 0`, any `z`
with `z.norm = a * b` has `g = gcd(z, a)` of exact norm `a` (proved via Bézout on `gcd(z, a)`
and `gcd(z, b)` together with `z * star z = a * b`), yielding a canonical bijection with
`{z // z.norm = a * b} × GaussianIntˣ ≃ {z // z.norm = a * b} × Fin 4`.
-/

private lemma gaussianInt_norm_eq_one_cases (z : GaussianInt) (hz : z.norm = 1) :
    z = ⟨1, 0⟩ ∨ z = ⟨-1, 0⟩ ∨ z = ⟨0, 1⟩ ∨ z = ⟨0, -1⟩ := by
  have hnorm : z.re * z.re + z.im * z.im = 1 := by
    rw [Zsqrtd.norm_def] at hz
    linarith
  have hre_le : -1 ≤ z.re ∧ z.re ≤ 1 := ⟨by nlinarith, by nlinarith⟩
  have him_le : -1 ≤ z.im ∧ z.im ≤ 1 := ⟨by nlinarith, by nlinarith⟩
  have hre : z.re = -1 ∨ z.re = 0 ∨ z.re = 1 := by omega
  have him : z.im = -1 ∨ z.im = 0 ∨ z.im = 1 := by omega
  rcases hre with h1 | h1 | h1 <;> rcases him with h2 | h2 | h2
  · exfalso; nlinarith
  · right; left; exact Zsqrtd.ext h1 h2
  · exfalso; nlinarith
  · right; right; right; exact Zsqrtd.ext h1 h2
  · exfalso; nlinarith
  · right; right; left; exact Zsqrtd.ext h1 h2
  · exfalso; nlinarith
  · left; exact Zsqrtd.ext h1 h2
  · exfalso; nlinarith

private def unitOfFin4 : Fin 4 → GaussianIntˣ
  | ⟨0, _⟩ => ⟨⟨1, 0⟩, ⟨1, 0⟩, by ext <;> norm_num, by ext <;> norm_num⟩
  | ⟨1, _⟩ => ⟨⟨-1, 0⟩, ⟨-1, 0⟩, by ext <;> norm_num, by ext <;> norm_num⟩
  | ⟨2, _⟩ => ⟨⟨0, 1⟩, ⟨0, -1⟩, by ext <;> norm_num, by ext <;> norm_num⟩
  | ⟨3, _⟩ => ⟨⟨0, -1⟩, ⟨0, 1⟩, by ext <;> norm_num, by ext <;> norm_num⟩

private def fin4OfUnit (u : GaussianIntˣ) : Fin 4 :=
  if u.val.re = 1 then 0
  else if u.val.re = -1 then 1
  else if u.val.im = 1 then 2
  else 3

private def gaussianIntUnitsEquivFin4 : GaussianIntˣ ≃ Fin 4 where
  toFun := fin4OfUnit
  invFun := unitOfFin4
  left_inv u := by
    have hnorm : u.val.norm = 1 := (Zsqrtd.norm_eq_one_iff' (by decide) u.val).mpr u.isUnit
    rcases gaussianInt_norm_eq_one_cases u.val hnorm with h | h | h | h
    · apply Units.ext; simp [fin4OfUnit, unitOfFin4, h]
    · apply Units.ext; simp [fin4OfUnit, unitOfFin4, h]
    · apply Units.ext; simp [fin4OfUnit, unitOfFin4, h]
    · apply Units.ext; simp [fin4OfUnit, unitOfFin4, h]
  right_inv i := by
    fin_cases i <;> rfl

private lemma gaussianInt_norm_eq_one_equiv_fin4 :
    Nonempty ({z : GaussianInt // z.norm = (1 : ℤ)} ≃ Fin 4) := by
  refine ⟨Equiv.trans ?_ gaussianIntUnitsEquivFin4⟩
  exact
    { toFun := fun z =>
        let hu : IsUnit z.1 := (Zsqrtd.norm_eq_one_iff' (by decide) z.1).mp z.2
        Classical.choose hu
      invFun := fun u => ⟨u.val, (Zsqrtd.norm_eq_one_iff' (by decide) u.val).mpr u.isUnit⟩
      left_inv := fun z => by
        apply Subtype.ext
        exact Classical.choose_spec ((Zsqrtd.norm_eq_one_iff' (by decide) z.1).mp z.2)
      right_inv := fun u => by
        apply Units.ext
        exact Classical.choose_spec
          ((Zsqrtd.norm_eq_one_iff' (by decide) u.val).mp
            ((Zsqrtd.norm_eq_one_iff' (by decide) u.val).mpr u.isUnit)) }

private lemma gaussianInt_gcd_norm_dvd {a b : ℕ} (hab : a.Coprime b)
    {z : GaussianInt} (hz : z.norm = ((a * b : ℕ) : ℤ)) :
    (EuclideanDomain.gcd z (a : GaussianInt)).norm ∣ (a : ℤ) := by
  let g := EuclideanDomain.gcd z (a : GaussianInt)
  have hgz : g.norm ∣ (a : ℤ) * (b : ℤ) := by
    obtain ⟨q, hq⟩ := EuclideanDomain.gcd_dvd_left z (a : GaussianInt)
    refine ⟨q.norm, ?_⟩
    have h := congrArg Zsqrtd.norm hq
    rw [hz, Zsqrtd.norm_mul] at h
    simpa [Nat.cast_mul] using h
  have hga : g.norm ∣ (a : ℤ) * (a : ℤ) := by
    obtain ⟨q, hq⟩ := EuclideanDomain.gcd_dvd_right z (a : GaussianInt)
    refine ⟨q.norm, ?_⟩
    have h := congrArg Zsqrtd.norm hq
    rw [Zsqrtd.norm_natCast, Zsqrtd.norm_mul] at h
    exact h
  have hbez : (1 : ℤ) = (a : ℤ) * Nat.gcdA a b + (b : ℤ) * Nat.gcdB a b := by
    have h := Nat.gcd_eq_gcd_ab a b
    rw [hab.gcd_eq_one] at h
    simpa using h
  have ha_eq : (a : ℤ) = (a : ℤ) * (a : ℤ) * Nat.gcdA a b + (a : ℤ) * (b : ℤ) * Nat.gcdB a b := by
    linear_combination (a : ℤ) * hbez
  rw [ha_eq]
  exact dvd_add (dvd_mul_of_dvd_left hga _) (dvd_mul_of_dvd_left hgz _)

private lemma gaussianInt_gcd_norm_eq {a b : ℕ} (hab : a.Coprime b) (ha : a ≠ 0) (hb : b ≠ 0)
    {z : GaussianInt} (hz : z.norm = ((a * b : ℕ) : ℤ)) :
    (EuclideanDomain.gcd z (a : GaussianInt)).norm = (a : ℤ) := by
  let g := EuclideanDomain.gcd z (a : GaussianInt)
  let g' := EuclideanDomain.gcd z (b : GaussianInt)
  have hga : g.norm ∣ (a : ℤ) := gaussianInt_gcd_norm_dvd hab hz
  have hz' : z.norm = ((b * a : ℕ) : ℤ) := by rw [Nat.mul_comm]; exact hz
  have hgb : g'.norm ∣ (b : ℤ) := gaussianInt_gcd_norm_dvd hab.symm hz'
  have hz_dvd_gg : z ∣ g * g' := by
    have hg_eq : g = z * EuclideanDomain.gcdA z (a : GaussianInt) +
        (a : GaussianInt) * EuclideanDomain.gcdB z (a : GaussianInt) :=
      EuclideanDomain.gcd_eq_gcd_ab z (a : GaussianInt)
    have hg'_eq : g' = z * EuclideanDomain.gcdA z (b : GaussianInt) +
        (b : GaussianInt) * EuclideanDomain.gcdB z (b : GaussianInt) :=
      EuclideanDomain.gcd_eq_gcd_ab z (b : GaussianInt)
    have hab_eq : (a : GaussianInt) * (b : GaussianInt) = z * star z := by
      have h1 : (z.norm : GaussianInt) = z * star z := Zsqrtd.norm_eq_mul_conj z
      rw [hz] at h1
      simpa [Nat.cast_mul] using h1
    set u1 := EuclideanDomain.gcdA z (a : GaussianInt)
    set v1 := EuclideanDomain.gcdB z (a : GaussianInt)
    set u2 := EuclideanDomain.gcdA z (b : GaussianInt)
    set v2 := EuclideanDomain.gcdB z (b : GaussianInt)
    refine ⟨u1 * z * u2 + u1 * (b : GaussianInt) * v2 +
        (a : GaussianInt) * v1 * u2 + v1 * v2 * star z, ?_⟩
    calc g * g'
        = (z * u1 + (a : GaussianInt) * v1) * (z * u2 + (b : GaussianInt) * v2) := by
            rw [hg_eq, hg'_eq]
      _ = z * (u1 * z * u2 + u1 * (b : GaussianInt) * v2 + (a : GaussianInt) * v1 * u2) +
            v1 * v2 * ((a : GaussianInt) * (b : GaussianInt)) := by ring
      _ = z * (u1 * z * u2 + u1 * (b : GaussianInt) * v2 + (a : GaussianInt) * v1 * u2) +
            v1 * v2 * (z * star z) := by rw [hab_eq]
      _ = z * (u1 * z * u2 + u1 * (b : GaussianInt) * v2 +
            (a : GaussianInt) * v1 * u2 + v1 * v2 * star z) := by ring
  have hab_dvd : (a : ℤ) * (b : ℤ) ∣ g.norm * g'.norm := by
    obtain ⟨q, hq⟩ := hz_dvd_gg
    refine ⟨q.norm, ?_⟩
    have h := congrArg Zsqrtd.norm hq
    rw [Zsqrtd.norm_mul, Zsqrtd.norm_mul, hz] at h
    simpa [Nat.cast_mul] using h
  have ha_pos : (0 : ℤ) < (a : ℤ) := Int.natCast_pos.mpr (Nat.pos_of_ne_zero ha)
  have hb_pos : (0 : ℤ) < (b : ℤ) := Int.natCast_pos.mpr (Nat.pos_of_ne_zero hb)
  have hg_nonneg : 0 ≤ g.norm := Zsqrtd.norm_nonneg (by decide) g
  have hg'_nonneg : 0 ≤ g'.norm := Zsqrtd.norm_nonneg (by decide) g'
  have hgle : g.norm ≤ (a : ℤ) := Int.le_of_dvd ha_pos hga
  have hg'le : g'.norm ≤ (b : ℤ) := Int.le_of_dvd hb_pos hgb
  have hprod_ne : g.norm * g'.norm ≠ 0 := by
    have hg_ne0 : g.norm ≠ 0 := by
      intro h0; rw [h0, zero_dvd_iff] at hga; linarith
    have hg'_ne0 : g'.norm ≠ 0 := by
      intro h0; rw [h0, zero_dvd_iff] at hgb; linarith
    exact mul_ne_zero hg_ne0 hg'_ne0
  have hprod_pos : 0 < g.norm * g'.norm :=
    lt_of_le_of_ne (mul_nonneg hg_nonneg hg'_nonneg) (Ne.symm hprod_ne)
  have hprod_ge : (a : ℤ) * (b : ℤ) ≤ g.norm * g'.norm := Int.le_of_dvd hprod_pos hab_dvd
  have hgb_mul : g.norm * g'.norm ≤ g.norm * (b : ℤ) := mul_le_mul_of_nonneg_left hg'le hg_nonneg
  nlinarith

theorem OMA.solution :
    OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H2_R2_H2_R4_H2_R1_H1_R1_H2_R1.H1 := by
  intro a b hab
  by_cases ha : a = 0
  · subst ha
    have hb : b = 1 := by simpa [Nat.Coprime] using hab
    subst hb
    obtain ⟨e1⟩ := gaussianInt_norm_eq_one_equiv_fin4
    refine ⟨{
      toFun := fun p => (⟨0, by simp [Zsqrtd.norm_zero]⟩, e1 p.2)
      invFun := fun q => (⟨0, by simp [Zsqrtd.norm_zero]⟩, e1.symm q.2)
      left_inv := fun p => by
        apply Prod.ext
        · apply Subtype.ext
          exact ((Zsqrtd.norm_eq_zero_iff (by decide) p.1.1).mp (by simpa using p.1.2)).symm
        · exact e1.symm_apply_apply p.2
      right_inv := fun q => by
        apply Prod.ext
        · apply Subtype.ext
          exact ((Zsqrtd.norm_eq_zero_iff (by decide) q.1.1).mp (by simpa using q.1.2)).symm
        · exact e1.apply_symm_apply q.2 }, ?_⟩
    intro p
    have hp1 : p.1.1 = 0 := (Zsqrtd.norm_eq_zero_iff (by decide) p.1.1).mp (by simpa using p.1.2)
    simp [hp1]
  · by_cases hb : b = 0
    · subst hb
      have ha1 : a = 1 := by simpa [Nat.Coprime] using hab
      subst ha1
      obtain ⟨e1⟩ := gaussianInt_norm_eq_one_equiv_fin4
      refine ⟨{
        toFun := fun p => (⟨0, by simp [Zsqrtd.norm_zero]⟩, e1 p.1)
        invFun := fun q => (e1.symm q.2, ⟨0, by simp [Zsqrtd.norm_zero]⟩)
        left_inv := fun p => by
          apply Prod.ext
          · exact e1.symm_apply_apply p.1
          · apply Subtype.ext
            exact ((Zsqrtd.norm_eq_zero_iff (by decide) p.2.1).mp (by simpa using p.2.2)).symm
        right_inv := fun q => by
          apply Prod.ext
          · apply Subtype.ext
            exact ((Zsqrtd.norm_eq_zero_iff (by decide) q.1.1).mp (by simpa using q.1.2)).symm
          · exact e1.apply_symm_apply q.2 }, ?_⟩
      intro p
      have hp2 : p.2.1 = 0 :=
        (Zsqrtd.norm_eq_zero_iff (by decide) p.2.1).mp (by simpa using p.2.2)
      simp [hp2]
    · let Va := {z : GaussianInt // z.norm = (a : ℤ)}
      let Vb := {z : GaussianInt // z.norm = (b : ℤ)}
      let Vab := {z : GaussianInt // z.norm = ((a * b : ℕ) : ℤ)}
      let g : Vab → GaussianInt := fun z => EuclideanDomain.gcd z.1 (a : GaussianInt)
      have hg_norm : ∀ z : Vab, (g z).norm = (a : ℤ) := fun z =>
        gaussianInt_gcd_norm_eq hab ha hb z.2
      have hg_ne : ∀ z : Vab, g z ≠ 0 := by
        intro z h0
        have hn := hg_norm z
        rw [h0, Zsqrtd.norm_zero] at hn
        exact ha (Int.natCast_eq_zero.mp hn.symm)
      let h : Vab → GaussianInt := fun z =>
        Classical.choose (EuclideanDomain.gcd_dvd_left z.1 (a : GaussianInt))
      have hgh : ∀ z : Vab, g z * h z = z.1 := fun z =>
        (Classical.choose_spec (EuclideanDomain.gcd_dvd_left z.1 (a : GaussianInt))).symm
      have hh_norm : ∀ z : Vab, (h z).norm = (b : ℤ) := by
        intro z
        have hn := congrArg Zsqrtd.norm (hgh z)
        rw [Zsqrtd.norm_mul, hg_norm z, z.2, Nat.cast_mul] at hn
        have ha_ne : (a : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr ha
        exact mul_left_cancel₀ ha_ne hn
      have hx_unit : ∀ (p : Va × Vb),
          ∃ u : GaussianIntˣ,
            u.val * g ⟨p.1.1 * p.2.1, by rw [Zsqrtd.norm_mul, p.1.2, p.2.2, Nat.cast_mul]⟩ =
              p.1.1 := by
        intro p
        let z : Vab := ⟨p.1.1 * p.2.1, by rw [Zsqrtd.norm_mul, p.1.2, p.2.2, Nat.cast_mul]⟩
        have h1 : p.1.1 ∣ z.1 := ⟨p.2.1, rfl⟩
        have h2 : p.1.1 ∣ (a : GaussianInt) := by
          refine ⟨star p.1.1, ?_⟩
          have hc := Zsqrtd.norm_eq_mul_conj p.1.1
          rw [p.1.2] at hc
          simpa using hc
        have hdvd : p.1.1 ∣ g z := EuclideanDomain.dvd_gcd h1 h2
        obtain ⟨w, hw⟩ := hdvd
        have hwn : w.norm = 1 := by
          have hn := congrArg Zsqrtd.norm hw
          rw [hg_norm z, Zsqrtd.norm_mul, p.1.2] at hn
          have ha_ne : (a : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr ha
          exact mul_left_cancel₀ ha_ne (by simpa using hn.symm)
        have hwu : IsUnit w := (Zsqrtd.norm_eq_one_iff' (by decide) w).mp hwn
        obtain ⟨u0, hu0⟩ := hwu
        refine ⟨u0⁻¹, ?_⟩
        calc (u0⁻¹).val * g z = (u0⁻¹).val * (p.1.1 * u0.val) := by rw [hw, hu0]
          _ = p.1.1 * ((u0⁻¹).val * u0.val) := by ring
          _ = p.1.1 := by simp
      let eU : Va × Vb ≃ Vab × GaussianIntˣ :=
        { toFun := fun p =>
            (⟨p.1.1 * p.2.1, by rw [Zsqrtd.norm_mul, p.1.2, p.2.2, Nat.cast_mul]⟩,
             Classical.choose (hx_unit p))
          invFun := fun q =>
            (⟨q.2.val * g q.1, by
                rw [Zsqrtd.norm_mul, (Zsqrtd.norm_eq_one_iff' (by decide) q.2.val).mpr q.2.isUnit,
                  hg_norm q.1, one_mul]⟩,
             ⟨(q.2⁻¹).val * h q.1, by
                rw [Zsqrtd.norm_mul,
                  (Zsqrtd.norm_eq_one_iff' (by decide) (q.2⁻¹).val).mpr (q.2⁻¹).isUnit,
                  hh_norm q.1, one_mul]⟩)
          left_inv := fun p => by
            let z : Vab := ⟨p.1.1 * p.2.1, by rw [Zsqrtd.norm_mul, p.1.2, p.2.2, Nat.cast_mul]⟩
            let u : GaussianIntˣ := Classical.choose (hx_unit p)
            have hu : u.val * g z = p.1.1 := Classical.choose_spec (hx_unit p)
            apply Prod.ext
            · exact Subtype.ext hu
            · apply Subtype.ext
              have hx_ne : p.1.1 ≠ 0 := by
                intro h0
                have hn := p.1.2
                rw [h0, Zsqrtd.norm_zero] at hn
                exact ha (Int.natCast_eq_zero.mp hn.symm)
              apply mul_left_cancel₀ hx_ne
              calc p.1.1 * ((u⁻¹).val * h z)
                  = (u.val * g z) * ((u⁻¹).val * h z) := by rw [hu]
                _ = (u.val * (u⁻¹).val) * (g z * h z) := by ring
                _ = z.1 := by rw [Units.mul_inv, one_mul, hgh z]
                _ = p.1.1 * p.2.1 := rfl
          right_inv := fun q => by
            let p : Va × Vb :=
              (⟨q.2.val * g q.1, by
                  rw [Zsqrtd.norm_mul,
                    (Zsqrtd.norm_eq_one_iff' (by decide) q.2.val).mpr q.2.isUnit,
                    hg_norm q.1, one_mul]⟩,
               ⟨(q.2⁻¹).val * h q.1, by
                  rw [Zsqrtd.norm_mul,
                    (Zsqrtd.norm_eq_one_iff' (by decide) (q.2⁻¹).val).mpr (q.2⁻¹).isUnit,
                    hh_norm q.1, one_mul]⟩)
            have hprod : p.1.1 * p.2.1 = q.1.1 := by
              change (q.2.val * g q.1) * ((q.2⁻¹).val * h q.1) = q.1.1
              calc (q.2.val * g q.1) * ((q.2⁻¹).val * h q.1)
                  = (q.2.val * (q.2⁻¹).val) * (g q.1 * h q.1) := by ring
                _ = q.1.1 := by rw [Units.mul_inv, one_mul, hgh q.1]
            have hz_eq :
                (⟨p.1.1 * p.2.1, by rw [Zsqrtd.norm_mul, p.1.2, p.2.2, Nat.cast_mul]⟩ : Vab) =
                  q.1 := Subtype.ext hprod
            apply Prod.ext
            · exact hz_eq
            · apply Units.ext
              have hg_eq : g ⟨p.1.1 * p.2.1, by rw [Zsqrtd.norm_mul, p.1.2, p.2.2, Nat.cast_mul]⟩ =
                  g q.1 := congrArg g hz_eq
              have hu' : (Classical.choose (hx_unit p)).val * g q.1 = q.2.val * g q.1 := by
                calc (Classical.choose (hx_unit p)).val * g q.1
                    = (Classical.choose (hx_unit p)).val *
                        g ⟨p.1.1 * p.2.1, by rw [Zsqrtd.norm_mul, p.1.2, p.2.2, Nat.cast_mul]⟩ :=
                          congrArg ((Classical.choose (hx_unit p)).val * ·) hg_eq.symm
                  _ = p.1.1 := Classical.choose_spec (hx_unit p)
                  _ = q.2.val * g q.1 := rfl
              exact mul_right_cancel₀ (hg_ne q.1) hu' }
      refine ⟨eU.trans (Equiv.prodCongr (Equiv.refl Vab) gaussianIntUnitsEquivFin4), ?_⟩
      intro p
      rfl
