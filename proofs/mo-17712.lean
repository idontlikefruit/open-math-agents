import OMAStatements.S_mo_17712
import Mathlib

/-!
# Proof for mo-17712: Bounded homogeneous quartics and Z-eigenvalues

Proves Qi's 2005 characterization: a totally symmetric homogeneous quartic
form on `ℝ^N` is bounded below iff every real unit Z-eigenvalue is nonnegative.
Since the quartic is homogeneous of degree 4, boundedness below is equivalent
to global nonnegativity, which holds iff its minimum on the unit Euclidean
sphere is nonnegative; the spherical minimizer satisfies the Z-eigenvalue
equation by stationarity along coordinate perturbations.
-/

namespace OMA.P_mo_17712

open OMA.S_mo_17712

private lemma sym12 {N : ℕ} {A : Coeff N} (hA : TotallySymmetric A) (i j k l : Fin N) :
    A i j k l = A j i k l :=
  (hA i j k l).1

private lemma sym23 {N : ℕ} {A : Coeff N} (hA : TotallySymmetric A) (i j k l : Fin N) :
    A i j k l = A i k j l :=
  (hA i j k l).2.1

private lemma sym34 {N : ℕ} {A : Coeff N} (hA : TotallySymmetric A) (i j k l : Fin N) :
    A i j k l = A i j l k :=
  (hA i j k l).2.2

private lemma quartic_smul {N : ℕ} (A : Coeff N) (c : ℝ) (x : Fin N → ℝ) :
    quartic A (fun i => c * x i) = c ^ 4 * quartic A x := by
  unfold quartic
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  refine Finset.sum_congr rfl fun j _ => ?_
  refine Finset.sum_congr rfl fun k _ => ?_
  refine Finset.sum_congr rfl fun l _ => ?_
  ring

private lemma bounded_iff_nonneg {N : ℕ} (A : Coeff N) :
    (∃ b : ℝ, ∀ x : Fin N → ℝ, b ≤ quartic A x) ↔ ∀ x : Fin N → ℝ, 0 ≤ quartic A x := by
  constructor
  · rintro ⟨b, hb⟩ x
    by_contra hx
    push Not at hx
    have hpos : 0 < -quartic A x := neg_pos.mpr hx
    set c : ℝ := max 1 ((|b| + 1) / (-quartic A x))
    have hc1 : 1 ≤ c := le_max_left _ _
    have hc0 : 0 ≤ c := zero_le_one.trans hc1
    have hc_le_pow : c ≤ c ^ 4 := by
      calc
        c = c * 1 := (mul_one c).symm
        _ ≤ c * c ^ 3 := mul_le_mul_of_nonneg_left (one_le_pow₀ hc1) hc0
        _ = c ^ 4 := by ring
    have hbig : |b| + 1 ≤ (-quartic A x) * c ^ 4 := by
      have hc2 : (|b| + 1) / (-quartic A x) ≤ c := le_max_right _ _
      calc
        |b| + 1 = (-quartic A x) * ((|b| + 1) / (-quartic A x)) := (mul_div_cancel₀ _ hpos.ne').symm
        _ ≤ (-quartic A x) * c := mul_le_mul_of_nonneg_left hc2 hpos.le
        _ ≤ (-quartic A x) * c ^ 4 := mul_le_mul_of_nonneg_left hc_le_pow hpos.le
    have hle : b ≤ quartic A (fun i => c * x i) := hb (fun i => c * x i)
    rw [quartic_smul] at hle
    have hnegb : -b ≤ |b| := neg_le_abs b
    linarith
  · intro h
    exact ⟨0, h⟩

private lemma quartic_eq_sum_eigen {N : ℕ} (A : Coeff N) (x : Fin N → ℝ) :
    quartic A x = ∑ i : Fin N, x i * (∑ j, ∑ k, ∑ l, A i j k l * x j * x k * x l) := by
  unfold quartic
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  ring

private lemma continuous_quartic {N : ℕ} (A : Coeff N) : Continuous (quartic A) := by
  unfold quartic
  refine continuous_finsetSum _ fun i _ => ?_
  refine continuous_finsetSum _ fun j _ => ?_
  refine continuous_finsetSum _ fun k _ => ?_
  refine continuous_finsetSum _ fun l _ => ?_
  exact (((continuous_const.mul (continuous_apply i)).mul (continuous_apply j)).mul
    (continuous_apply k)).mul (continuous_apply l)

private lemma hasDerivAt_quartic_perturb {N : ℕ} (A : Coeff N) (hA : TotallySymmetric A)
    (x₀ : Fin N → ℝ) (i : Fin N) :
    HasDerivAt
      (fun t : ℝ => quartic A (fun j => x₀ j + if j = i then t else 0))
      (4 * ∑ j, ∑ k, ∑ l, A i j k l * x₀ j * x₀ k * x₀ l) 0 := by
  let y : ℝ → Fin N → ℝ := fun t j => x₀ j + if j = i then t else 0
  let d : Fin N → ℝ := fun j => if j = i then 1 else 0
  have hy : ∀ j : Fin N, HasDerivAt (fun t : ℝ => y t j) (d j) 0 := by
    intro j
    by_cases hj : j = i
    · subst hj
      simp only [y, d, ↓reduceIte]
      simpa using (hasDerivAt_id (0 : ℝ)).const_add (x₀ j)
    · simp only [y, d, hj, ↓reduceIte]
      simpa using hasDerivAt_const (0 : ℝ) (x₀ j + 0)
  have hy0 : ∀ j, y 0 j = x₀ j := by
    intro j
    simp [y]
  have hsum : HasDerivAt (fun t : ℝ => quartic A (y t))
      (∑ a, ∑ b, ∑ c, ∑ e,
        A a b c e *
          (((d a * x₀ b + x₀ a * d b) * x₀ c + x₀ a * x₀ b * d c) * x₀ e +
            x₀ a * x₀ b * x₀ c * d e)) 0 := by
    unfold quartic
    refine HasDerivAt.fun_sum fun a _ => ?_
    refine HasDerivAt.fun_sum fun b _ => ?_
    refine HasDerivAt.fun_sum fun c _ => ?_
    refine HasDerivAt.fun_sum fun e _ => ?_
    have hprod : HasDerivAt (fun t : ℝ => y t a * y t b * y t c * y t e)
        (((d a * y 0 b + y 0 a * d b) * y 0 c + y 0 a * y 0 b * d c) * y 0 e +
          y 0 a * y 0 b * y 0 c * d e) 0 :=
      (((hy a).mul (hy b)).mul (hy c)).mul (hy e)
    simp only [hy0] at hprod
    have hcm := hprod.const_mul (A a b c e)
    simpa only [mul_assoc] using hcm
  convert hsum using 1
  have hsplit : ∀ a b c e : Fin N,
      A a b c e *
          (((d a * x₀ b + x₀ a * d b) * x₀ c + x₀ a * x₀ b * d c) * x₀ e +
            x₀ a * x₀ b * x₀ c * d e) =
        A a b c e * d a * x₀ b * x₀ c * x₀ e +
        A a b c e * x₀ a * d b * x₀ c * x₀ e +
        A a b c e * x₀ a * x₀ b * d c * x₀ e +
        A a b c e * x₀ a * x₀ b * x₀ c * d e := fun a b c e => by ring
  simp only [hsplit, Finset.sum_add_distrib]
  have hT1 : (∑ a, ∑ b, ∑ c, ∑ e, A a b c e * d a * x₀ b * x₀ c * x₀ e) =
      ∑ j, ∑ k, ∑ l, A i j k l * x₀ j * x₀ k * x₀ l := by
    rw [Finset.sum_eq_single i]
    · simp only [d, ↓reduceIte, mul_one]
    · intro a _ ha
      simp [d, ha]
    · intro hi
      exact absurd (Finset.mem_univ i) hi
  have hT2 : (∑ a, ∑ b, ∑ c, ∑ e, A a b c e * x₀ a * d b * x₀ c * x₀ e) =
      ∑ j, ∑ k, ∑ l, A i j k l * x₀ j * x₀ k * x₀ l := by
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_eq_single i]
    · simp only [d, ↓reduceIte, mul_one]
      refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun e _ => ?_
      rw [sym12 hA a i c e]
    · intro b _ hb
      simp [d, hb]
    · intro hi
      exact absurd (Finset.mem_univ i) hi
  have hT3 : (∑ a, ∑ b, ∑ c, ∑ e, A a b c e * x₀ a * x₀ b * d c * x₀ e) =
      ∑ j, ∑ k, ∑ l, A i j k l * x₀ j * x₀ k * x₀ l := by
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.sum_eq_single i]
    · simp only [d, ↓reduceIte, mul_one]
      refine Finset.sum_congr rfl fun e _ => ?_
      rw [sym23 hA a b i e, sym12 hA a i b e]
    · intro c _ hc
      simp [d, hc]
    · intro hi
      exact absurd (Finset.mem_univ i) hi
  have hT4 : (∑ a, ∑ b, ∑ c, ∑ e, A a b c e * x₀ a * x₀ b * x₀ c * d e) =
      ∑ j, ∑ k, ∑ l, A i j k l * x₀ j * x₀ k * x₀ l := by
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
      Finset.sum_congr rfl fun c _ => ?_
    rw [Finset.sum_eq_single i]
    · simp only [d, ↓reduceIte, mul_one]
      rw [sym34 hA a b c i, sym23 hA a b i c, sym12 hA a i b c]
    · intro e _ he
      simp [d, he]
    · intro hi
      exact absurd (Finset.mem_univ i) hi
  rw [hT1, hT2, hT3, hT4]
  ring

private lemma hasDerivAt_normSq_sq_perturb {N : ℕ} (x₀ : Fin N → ℝ)
    (hx₀ : (∑ j : Fin N, x₀ j ^ 2) = 1) (i : Fin N) :
    HasDerivAt
      (fun t : ℝ => (∑ j : Fin N, (x₀ j + if j = i then t else 0) ^ 2) ^ 2)
      (4 * x₀ i) 0 := by
  let y : ℝ → Fin N → ℝ := fun t j => x₀ j + if j = i then t else 0
  let d : Fin N → ℝ := fun j => if j = i then 1 else 0
  have hy : ∀ j : Fin N, HasDerivAt (fun t : ℝ => y t j) (d j) 0 := by
    intro j
    by_cases hj : j = i
    · subst hj
      simp only [y, d, ↓reduceIte]
      simpa using (hasDerivAt_id (0 : ℝ)).const_add (x₀ j)
    · simp only [y, d, hj, ↓reduceIte]
      simpa using hasDerivAt_const (0 : ℝ) (x₀ j + 0)
  have hy0 : ∀ j, y 0 j = x₀ j := fun j => by simp [y]
  have hsum : HasDerivAt (fun t : ℝ => ∑ j : Fin N, (y t j) ^ 2)
      (∑ j : Fin N, (2 : ℕ) * (x₀ j) ^ (2 - 1) * d j) 0 := by
    refine HasDerivAt.fun_sum fun j _ => ?_
    simpa [hy0 j] using (hy j).fun_pow 2
  have hsum_val : (∑ j : Fin N, (2 : ℕ) * (x₀ j) ^ (2 - 1) * d j) = 2 * x₀ i := by
    rw [Finset.sum_eq_single i]
    · simp [d]
    · intro j _ hj
      simp [d, hj]
    · intro hi
      exact absurd (Finset.mem_univ i) hi
  rw [hsum_val] at hsum
  have hsq := hsum.fun_pow 2
  have hbase : (∑ j : Fin N, (y 0 j) ^ 2) = 1 := by simpa [hy0] using hx₀
  rw [hbase] at hsq
  exact hsq.congr_deriv (by norm_num; ring)

private lemma forward_dir {N : ℕ} (A : Coeff N) :
    (∃ b : ℝ, ∀ x : Fin N → ℝ, b ≤ quartic A x) →
    ∀ r : ℝ, IsRealUnitEigenvalue A r → 0 ≤ r := by
  intro hbd r ⟨x, hxnorm, hxeig⟩
  have hnonneg := (bounded_iff_nonneg A).mp hbd x
  have hq : quartic A x = r := by
    rw [quartic_eq_sum_eigen]
    calc
      ∑ i : Fin N, x i * (∑ j, ∑ k, ∑ l, A i j k l * x j * x k * x l)
          = ∑ i : Fin N, x i * (r * x i) :=
            Finset.sum_congr rfl fun i _ => by rw [hxeig i]
      _ = r * ∑ i : Fin N, x i ^ 2 := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ => by ring
      _ = r := by rw [hxnorm, mul_one]
  linarith

private lemma backward_dir {N : ℕ} (A : Coeff N) (hA : TotallySymmetric A) :
    (∀ r : ℝ, IsRealUnitEigenvalue A r → 0 ≤ r) →
    ∃ b : ℝ, ∀ x : Fin N → ℝ, b ≤ quartic A x := by
  intro heig
  rw [bounded_iff_nonneg]
  cases N with
  | zero =>
    intro x
    simp [quartic]
  | succ n =>
    let S : Set (Fin (n + 1) → ℝ) := {x | (∑ i, x i ^ 2) = 1}
    have hS_closed : IsClosed S :=
      isClosed_eq (continuous_finsetSum _ fun i _ => (continuous_apply i).pow 2) continuous_const
    have hS_sub : S ⊆ Metric.closedBall (0 : Fin (n + 1) → ℝ) 1 := by
      intro x hx
      rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
      intro i
      have hsq : x i ^ 2 ≤ 1 := by
        calc
          x i ^ 2 ≤ ∑ j : Fin (n + 1), x j ^ 2 :=
            Finset.single_le_sum (fun j _ => sq_nonneg (x j)) (Finset.mem_univ i)
          _ = 1 := hx
      rw [Real.norm_eq_abs]
      nlinarith [sq_abs (x i)]
    have hS_compact : IsCompact S :=
      (isCompact_closedBall (0 : Fin (n + 1) → ℝ) 1).of_isClosed_subset hS_closed hS_sub
    have hS_nonempty : S.Nonempty := by
      refine ⟨fun j : Fin (n + 1) => if j = 0 then 1 else 0, ?_⟩
      simp [S]
    obtain ⟨x₀, hx₀S, hx₀min⟩ := hS_compact.exists_isMinOn hS_nonempty (continuous_quartic A).continuousOn
    set r : ℝ := quartic A x₀
    have hx₀norm : (∑ i : Fin (n + 1), x₀ i ^ 2) = 1 := hx₀S
    have hglob : ∀ y : Fin (n + 1) → ℝ, r * (∑ i, y i ^ 2) ^ 2 ≤ quartic A y := by
      intro y
      by_cases hy0 : (∑ i : Fin (n + 1), y i ^ 2) = 0
      · have hy_each : ∀ i : Fin (n + 1), y i = 0 := by
          intro i
          have hle : y i ^ 2 ≤ 0 := by
            calc
              y i ^ 2 ≤ ∑ j : Fin (n + 1), y j ^ 2 :=
                Finset.single_le_sum (fun j _ => sq_nonneg (y j)) (Finset.mem_univ i)
              _ = 0 := hy0
          exact sq_eq_zero_iff.mp (le_antisymm hle (sq_nonneg (y i)))
        simp [quartic, hy_each]
      · have hypos : 0 < ∑ i : Fin (n + 1), y i ^ 2 :=
          lt_of_le_of_ne (Finset.sum_nonneg fun i _ => sq_nonneg (y i)) (Ne.symm hy0)
        set s : ℝ := ∑ i : Fin (n + 1), y i ^ 2
        set t : ℝ := Real.sqrt s
        have htpos : 0 < t := Real.sqrt_pos.mpr hypos
        have htsq : t ^ 2 = s := Real.sq_sqrt hypos.le
        let u : Fin (n + 1) → ℝ := fun i => t⁻¹ * y i
        have huS : u ∈ S := by
          change (∑ i : Fin (n + 1), (t⁻¹ * y i) ^ 2) = 1
          calc
            ∑ i : Fin (n + 1), (t⁻¹ * y i) ^ 2
                = (t ^ 2)⁻¹ * ∑ i : Fin (n + 1), y i ^ 2 := by
                  rw [Finset.mul_sum]
                  refine Finset.sum_congr rfl fun i _ => by ring
            _ = s⁻¹ * s := by rw [htsq]
            _ = 1 := inv_mul_cancel₀ hy0
        have hmin : r ≤ quartic A u := hx₀min huS
        have hquart : quartic A u = (t ^ 4)⁻¹ * quartic A y := by
          change quartic A (fun i => t⁻¹ * y i) = (t ^ 4)⁻¹ * quartic A y
          rw [quartic_smul]
          ring
        rw [hquart] at hmin
        have ht4pos : 0 < t ^ 4 := pow_pos htpos 4
        have hs2 : t ^ 4 = s ^ 2 := by
          calc
            t ^ 4 = (t ^ 2) ^ 2 := by ring
            _ = s ^ 2 := by rw [htsq]
        rw [hs2] at hmin
        have hs2pos : 0 < s ^ 2 := pow_pos hypos 2
        calc
          r * s ^ 2 ≤ (s ^ 2)⁻¹ * quartic A y * s ^ 2 :=
            mul_le_mul_of_nonneg_right hmin hs2pos.le
          _ = quartic A y := by field_simp
    have hEig : IsRealUnitEigenvalue A r := by
      refine ⟨x₀, hx₀norm, fun i => ?_⟩
      let f : ℝ → ℝ := fun t =>
        quartic A (fun j => x₀ j + if j = i then t else 0) -
          r * (∑ j : Fin (n + 1), (x₀ j + if j = i then t else 0) ^ 2) ^ 2
      have hf0 : f 0 = 0 := by
        simp [f, hx₀norm, r]
      have hf_min : IsLocalMin f 0 := by
        refine Filter.Eventually.of_forall fun t => ?_
        rw [hf0]
        exact sub_nonneg.mpr (hglob _)
      have hderiv := (hasDerivAt_quartic_perturb A hA x₀ i).sub
        ((hasDerivAt_normSq_sq_perturb x₀ hx₀norm i).const_mul r)
      have hzero := hf_min.hasDerivAt_eq_zero hderiv
      linarith
    have hr0 : 0 ≤ r := heig r hEig
    intro y
    have h1 := hglob y
    have h2 : 0 ≤ r * (∑ i : Fin (n + 1), y i ^ 2) ^ 2 :=
      mul_nonneg hr0 (sq_nonneg _)
    linarith

end OMA.P_mo_17712

/-- Proof of `OMA.S_mo_17712.main`. -/
theorem OMA.solution : type_of% @OMA.S_mo_17712.main := by
  intro N A hA
  exact ⟨OMA.P_mo_17712.forward_dir A, OMA.P_mo_17712.backward_dir A hA⟩
