import OMAStatements.S_mo_400698
import Mathlib.Tactic

/-!
# Disproof for MathOverflow 400698 (Sparse-Perturbation Conjecture)

We disprove the sparse-perturbation conjecture `OMA.S_mo_400698.main` for `t = 1` using the
standard counterexample (path graph adjacency matrix perturbed by a single diagonal entry):
for any `n ≥ 5`, let `A` be the undirected path matrix on `Fin n` (`A i j = 1` iff `|i - j| = 1`)
and let `B` be the rank-1 matrix with a single `1` at `(2, 2)`.
Then `A` and `B` are binary, `A` and `A + B` are irreducible, `B` has support disjoint from `A`
of cardinality `1 ≤ 1`, every row sum of `A` is at most `2` (so `radius A ≤ 2`), while the test
vector `w = (1, 2, 3, 2, 1, 0, ...)` gives Rayleigh quotient `41 / 19` for the real symmetric
matrix `A + B`, forcing `41 / 19 ≤ radius (A + B)`. Thus `|radius (A + B) - radius A| ≥ 3 / 19`
for all `n ≥ 5`, refuting the `O(1 / n)` bound.
-/

namespace Disproof400698

open Matrix
open scoped ComplexConjugate

/-- Adjacency matrix of the undirected path graph on `Fin n`. -/
def pathMat (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  fun i j => if (i : ℕ) + 1 = (j : ℕ) ∨ (j : ℕ) + 1 = (i : ℕ) then 1 else 0

/-- Single diagonal perturbation at index `(2, 2)`. -/
def bumpMat (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  fun i j => if (i : ℕ) = 2 ∧ (j : ℕ) = 2 then 1 else 0

private lemma pathMat_binary (n : ℕ) : OMA.S_mo_400698.binary (pathMat n) := by
  intro i j
  unfold pathMat
  split_ifs <;> simp

private lemma bumpMat_binary (n : ℕ) : OMA.S_mo_400698.binary (bumpMat n) := by
  intro i j
  unfold bumpMat
  split_ifs <;> simp

private lemma pathMat_symm (n : ℕ) (i j : Fin n) : pathMat n i j = pathMat n j i := by
  unfold pathMat
  simp only [or_comm]

private lemma bumpMat_symm (n : ℕ) (i j : Fin n) : bumpMat n i j = bumpMat n j i := by
  unfold bumpMat
  simp only [and_comm]

private lemma bump_disjoint_path (n : ℕ) (i j : Fin n) :
    bumpMat n i j = 1 → pathMat n i j = 0 := by
  intro h
  unfold bumpMat at h
  split_ifs at h with hij
  · unfold pathMat
    rw [if_neg]
    omega
  · norm_num at h

private lemma bump_ncard_le_one {n : ℕ} (hn : 5 ≤ n) :
    Set.ncard {ij : Fin n × Fin n | bumpMat n ij.1 ij.2 = 1} ≤ 1 := by
  let p0 : Fin n × Fin n := (⟨2, by omega⟩, ⟨2, by omega⟩)
  have hset : {ij : Fin n × Fin n | bumpMat n ij.1 ij.2 = 1} = {p0} := by
    ext ⟨i, j⟩
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, Prod.ext_iff, Fin.ext_iff, p0]
    unfold bumpMat
    split_ifs with h
    · simpa using h
    · constructor
      · intro h0; norm_num at h0
      · rintro ⟨hi, hj⟩; exact False.elim (h ⟨hi, hj⟩)
  rw [hset, Set.ncard_singleton]

private lemma pathMat_step_up {n : ℕ} (i : Fin n) (hi : (i : ℕ) + 1 < n) :
    0 < pathMat n i ⟨(i : ℕ) + 1, hi⟩ := by
  unfold pathMat
  rw [if_pos (Or.inl rfl)]
  norm_num

private lemma pathMat_step_down {n : ℕ} (j : Fin n) (hj : (j : ℕ) + 1 < n) :
    0 < pathMat n ⟨(j : ℕ) + 1, hj⟩ j := by
  unfold pathMat
  rw [if_pos (Or.inr rfl)]
  norm_num

private lemma pathMat_path_lt {n : ℕ} {i j : Fin n} (hij : (i : ℕ) < (j : ℕ)) :
    ∃ p : @Quiver.Path (Fin n) (pathMat n).toQuiver i j,
      0 < @Quiver.Path.length (Fin n) (pathMat n).toQuiver i j p := by
  suffices h : ∀ d : ℕ, ∀ j : Fin n, (i : ℕ) < (j : ℕ) → (j : ℕ) - (i : ℕ) - 1 = d →
      ∃ p : @Quiver.Path (Fin n) (pathMat n).toQuiver i j,
        0 < @Quiver.Path.length (Fin n) (pathMat n).toQuiver i j p from
    h ((j : ℕ) - (i : ℕ) - 1) j hij rfl
  intro d
  induction d with
  | zero =>
    intro j hij hd
    have hstep : (i : ℕ) + 1 = (j : ℕ) := by omega
    have hj_eq : j = ⟨(i : ℕ) + 1, by omega⟩ := Fin.ext hstep.symm
    have e : @Quiver.Hom (Fin n) (pathMat n).toQuiver i j := by
      refine PLift.up ?_
      rw [hj_eq]
      exact pathMat_step_up i (by omega)
    exact ⟨@Quiver.Path.cons (Fin n) (pathMat n).toQuiver i i j
      (@Quiver.Path.nil (Fin n) (pathMat n).toQuiver i) e, Nat.succ_pos _⟩
  | succ d ih =>
    intro j hij hd
    let j0 : Fin n := ⟨(j : ℕ) - 1, by omega⟩
    obtain ⟨p, _⟩ := ih j0 (by dsimp [j0]; omega) (by dsimp [j0]; omega)
    have hpos : 0 < pathMat n j0 j := by
      have hj_eq : j = ⟨(j0 : ℕ) + 1, by dsimp [j0]; omega⟩ := Fin.ext (by dsimp [j0]; omega)
      rw [hj_eq]
      exact pathMat_step_up j0 (by dsimp [j0]; omega)
    have e : @Quiver.Hom (Fin n) (pathMat n).toQuiver j0 j := PLift.up hpos
    exact ⟨@Quiver.Path.cons (Fin n) (pathMat n).toQuiver i j0 j p e, Nat.succ_pos _⟩

private lemma pathMat_path_gt {n : ℕ} {i j : Fin n} (hji : (j : ℕ) < (i : ℕ) ) :
    ∃ p : @Quiver.Path (Fin n) (pathMat n).toQuiver i j,
      0 < @Quiver.Path.length (Fin n) (pathMat n).toQuiver i j p := by
  suffices h : ∀ d : ℕ, ∀ j : Fin n, (j : ℕ) < (i : ℕ) → (i : ℕ) - (j : ℕ) - 1 = d →
      ∃ p : @Quiver.Path (Fin n) (pathMat n).toQuiver i j,
        0 < @Quiver.Path.length (Fin n) (pathMat n).toQuiver i j p from
    h ((i : ℕ) - (j : ℕ) - 1) j hji rfl
  intro d
  induction d with
  | zero =>
    intro j hji hd
    have hstep : (j : ℕ) + 1 = (i : ℕ) := by omega
    have hi_eq : i = ⟨(j : ℕ) + 1, by omega⟩ := Fin.ext hstep.symm
    have hpos : 0 < pathMat n i j := by
      rw [hi_eq]
      exact pathMat_step_down j (by omega)
    have e : @Quiver.Hom (Fin n) (pathMat n).toQuiver i j := PLift.up hpos
    exact ⟨@Quiver.Path.cons (Fin n) (pathMat n).toQuiver i i j
      (@Quiver.Path.nil (Fin n) (pathMat n).toQuiver i) e, Nat.succ_pos _⟩
  | succ d ih =>
    intro j hji hd
    let j1 : Fin n := ⟨(j : ℕ) + 1, by omega⟩
    obtain ⟨p, _⟩ := ih j1 (by dsimp [j1]; omega) (by dsimp [j1]; omega)
    have hpos : 0 < pathMat n j1 j := pathMat_step_down j (by omega)
    have e : @Quiver.Hom (Fin n) (pathMat n).toQuiver j1 j := PLift.up hpos
    exact ⟨@Quiver.Path.cons (Fin n) (pathMat n).toQuiver i j1 j p e, Nat.succ_pos _⟩

private lemma pathMat_irreducible {n : ℕ} (hn : 2 ≤ n) : (pathMat n).IsIrreducible := by
  refine ⟨fun i j => by unfold pathMat; split_ifs <;> norm_num, fun i j => ?_⟩
  rcases lt_trichotomy (i : ℕ) (j : ℕ) with hij | heq | hji
  · exact pathMat_path_lt hij
  · have hij : i = j := Fin.ext heq
    subst hij
    by_cases hi0 : (i : ℕ) = 0
    · let k : Fin n := ⟨1, by omega⟩
      have hi_eq : i = ⟨0, by omega⟩ := Fin.ext hi0
      have e1 : @Quiver.Hom (Fin n) (pathMat n).toQuiver i k := by
        refine PLift.up ?_
        have hk : k = ⟨(i : ℕ) + 1, by omega⟩ := Fin.ext (by dsimp [k]; omega)
        rw [hk]
        exact pathMat_step_up i (by omega)
      have e2 : @Quiver.Hom (Fin n) (pathMat n).toQuiver k i := by
        refine PLift.up ?_
        have hk : k = ⟨(i : ℕ) + 1, by omega⟩ := Fin.ext (by dsimp [k]; omega)
        rw [hk]
        exact pathMat_step_down i (by omega)
      exact ⟨@Quiver.Path.cons (Fin n) (pathMat n).toQuiver i k i
        (@Quiver.Path.cons (Fin n) (pathMat n).toQuiver i i k
          (@Quiver.Path.nil (Fin n) (pathMat n).toQuiver i) e1) e2, Nat.succ_pos _⟩
    · let k : Fin n := ⟨(i : ℕ) - 1, by omega⟩
      have hi_eq : i = ⟨(k : ℕ) + 1, by dsimp [k]; omega⟩ := Fin.ext (by dsimp [k]; omega)
      have e1 : @Quiver.Hom (Fin n) (pathMat n).toQuiver i k := by
        refine PLift.up ?_
        rw [hi_eq]
        exact pathMat_step_down k (by dsimp [k]; omega)
      have e2 : @Quiver.Hom (Fin n) (pathMat n).toQuiver k i := by
        refine PLift.up ?_
        rw [hi_eq]
        exact pathMat_step_up k (by dsimp [k]; omega)
      exact ⟨@Quiver.Path.cons (Fin n) (pathMat n).toQuiver i k i
        (@Quiver.Path.cons (Fin n) (pathMat n).toQuiver i i k
          (@Quiver.Path.nil (Fin n) (pathMat n).toQuiver i) e1) e2, Nat.succ_pos _⟩
  · exact pathMat_path_gt hji

private noncomputable def liftPathNonneg {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ)
    (hB : ∀ i j, 0 ≤ B i j) (i : Fin n) {j : Fin n}
    (p : @Quiver.Path (Fin n) A.toQuiver i j) :
    { q : @Quiver.Path (Fin n) (A + B).toQuiver i j //
      @Quiver.Path.length (Fin n) (A + B).toQuiver i j q =
      @Quiver.Path.length (Fin n) A.toQuiver i j p } :=
  @Quiver.Path.rec (Fin n) A.toQuiver i
    (fun k qA => { q : @Quiver.Path (Fin n) (A + B).toQuiver i k //
      @Quiver.Path.length (Fin n) (A + B).toQuiver i k q =
      @Quiver.Path.length (Fin n) A.toQuiver i k qA })
    ⟨@Quiver.Path.nil (Fin n) (A + B).toQuiver i, rfl⟩
    (fun {b c} _ e ih =>
      let e' : @Quiver.Hom (Fin n) (A + B).toQuiver b c :=
        PLift.up (add_pos_of_pos_of_nonneg e.down (hB b c))
      ⟨@Quiver.Path.cons (Fin n) (A + B).toQuiver i b c ih.1 e', congrArg Nat.succ ih.2⟩)
    j p

private lemma isIrreducible_add_nonneg {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsIrreducible) (hB : ∀ i j, 0 ≤ B i j) : (A + B).IsIrreducible := by
  refine ⟨fun i j => add_nonneg (hA.nonneg i j) (hB i j), fun i j => ?_⟩
  obtain ⟨p, hp⟩ := hA.connected i j
  let r := liftPathNonneg A B hB i p
  exact ⟨r.1, by rw [r.2]; exact hp⟩

private lemma sum_eq_nat_le_one (n k : ℕ) :
    (∑ j : Fin n, if (j : ℕ) = k then (1 : ℝ) else 0) ≤ 1 := by
  by_cases hk : k < n
  · have hcongr : (∑ j : Fin n, if (j : ℕ) = k then (1 : ℝ) else 0) =
        ∑ j : Fin n, if j = ⟨k, hk⟩ then (1 : ℝ) else 0 := by
      refine Finset.sum_congr rfl fun j _ => ?_
      simp [Fin.ext_iff]
    rw [hcongr]
    simp
  · have hzero : (∑ j : Fin n, if (j : ℕ) = k then (1 : ℝ) else 0) = 0 := by
      refine Finset.sum_eq_zero fun j _ => ?_
      rw [if_neg]
      intro hj
      exact hk (hj ▸ j.isLt)
    rw [hzero]
    norm_num

private lemma pathMat_row_norm_le {n : ℕ} (i : Fin n) :
    ∑ j : Fin n, ‖(pathMat n).map Complex.ofReal i j‖ ≤ 2 := by
  have h1 : ∀ j : Fin n, ‖(pathMat n).map Complex.ofReal i j‖ ≤
      (if (j : ℕ) = (i : ℕ) + 1 then (1 : ℝ) else 0) +
      (if (i : ℕ) = (j : ℕ) + 1 then (1 : ℝ) else 0) := by
    intro j
    by_cases h12 : (j : ℕ) = (i : ℕ) + 1 <;> by_cases h21 : (i : ℕ) = (j : ℕ) + 1
    · omega
    · simp [pathMat, h12]; split_ifs <;> norm_num
    · simp [pathMat, h21]; split_ifs <;> norm_num
    · simp [pathMat, h12, h21, Ne.symm h12, Ne.symm h21]
  calc ∑ j : Fin n, ‖(pathMat n).map Complex.ofReal i j‖
      ≤ ∑ j : Fin n, ((if (j : ℕ) = (i : ℕ) + 1 then (1 : ℝ) else 0) +
          (if (i : ℕ) = (j : ℕ) + 1 then (1 : ℝ) else 0)) :=
        Finset.sum_le_sum fun j _ => h1 j
    _ = (∑ j : Fin n, if (j : ℕ) = (i : ℕ) + 1 then (1 : ℝ) else 0) +
        (∑ j : Fin n, if (i : ℕ) = (j : ℕ) + 1 then (1 : ℝ) else 0) :=
        Finset.sum_add_distrib
    _ ≤ 1 + 1 := by
        refine add_le_add (sum_eq_nat_le_one n ((i : ℕ) + 1)) ?_
        by_cases hi0 : 1 ≤ (i : ℕ)
        · have hcongr : (∑ j : Fin n, if (i : ℕ) = (j : ℕ) + 1 then (1 : ℝ) else 0) =
              ∑ j : Fin n, if (j : ℕ) = (i : ℕ) - 1 then (1 : ℝ) else 0 := by
            refine Finset.sum_congr rfl fun j _ => ?_
            by_cases hj : (j : ℕ) = (i : ℕ) - 1
            · rw [if_pos (by omega), if_pos hj]
            · rw [if_neg (by omega), if_neg hj]
          rw [hcongr]
          exact sum_eq_nat_le_one n ((i : ℕ) - 1)
        · have hzero : (∑ j : Fin n, if (i : ℕ) = (j : ℕ) + 1 then (1 : ℝ) else 0) = 0 := by
            refine Finset.sum_eq_zero fun j _ => ?_
            rw [if_neg (by omega)]
          rw [hzero]
          norm_num
    _ = 2 := by norm_num

private lemma bumpMat_row_norm_le {n : ℕ} (i : Fin n) :
    ∑ j : Fin n, ‖(bumpMat n).map Complex.ofReal i j‖ ≤ 1 := by
  have h1 : ∀ j : Fin n, ‖(bumpMat n).map Complex.ofReal i j‖ ≤
      if (j : ℕ) = 2 then (1 : ℝ) else 0 := by
    intro j
    by_cases hi : (i : ℕ) = 2 <;> by_cases hj : (j : ℕ) = 2 <;> simp [bumpMat, hi, hj]
  calc ∑ j : Fin n, ‖(bumpMat n).map Complex.ofReal i j‖
      ≤ ∑ j : Fin n, if (j : ℕ) = 2 then (1 : ℝ) else 0 :=
        Finset.sum_le_sum fun j _ => h1 j
    _ ≤ 1 := sum_eq_nat_le_one n 2

private lemma add_row_norm_le {n : ℕ} (i : Fin n) :
    ∑ j : Fin n, ‖(pathMat n + bumpMat n).map Complex.ofReal i j‖ ≤ 3 := by
  have h1 : ∀ j : Fin n, ‖(pathMat n + bumpMat n).map Complex.ofReal i j‖ ≤
      ‖(pathMat n).map Complex.ofReal i j‖ + ‖(bumpMat n).map Complex.ofReal i j‖ := by
    intro j
    simp only [Matrix.map_apply, Matrix.add_apply, Complex.ofReal_add]
    exact norm_add_le _ _
  calc ∑ j : Fin n, ‖(pathMat n + bumpMat n).map Complex.ofReal i j‖
      ≤ ∑ j : Fin n, (‖(pathMat n).map Complex.ofReal i j‖ +
          ‖(bumpMat n).map Complex.ofReal i j‖) :=
        Finset.sum_le_sum fun j _ => h1 j
    _ = (∑ j : Fin n, ‖(pathMat n).map Complex.ofReal i j‖) +
        (∑ j : Fin n, ‖(bumpMat n).map Complex.ofReal i j‖) :=
        Finset.sum_add_distrib
    _ ≤ 2 + 1 := add_le_add (pathMat_row_norm_le i) (bumpMat_row_norm_le i)
    _ = 3 := by norm_num

private lemma spectrum_norm_le_of_row_sum {n : ℕ} (hn : 0 < n)
    (M : Matrix (Fin n) (Fin n) ℂ) (R : ℝ) (hM : ∀ i, ∑ j, ‖M i j‖ ≤ R)
    {μ : ℂ} (hμ : μ ∈ spectrum ℂ M) : ‖μ‖ ≤ R := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  rw [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one, Matrix.isUnit_iff_isUnit_det,
    isUnit_iff_ne_zero, not_not] at hμ
  obtain ⟨v, hv0, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hμ
  have hMv : M *ᵥ v = μ • v := by
    ext i
    have hvi := congr_fun hv i
    simp only [Matrix.mulVec, dotProduct, Matrix.sub_apply, Matrix.smul_apply,
      smul_eq_mul, Matrix.one_apply, mul_ite, mul_one, mul_zero, sub_mul, ite_mul, zero_mul,
      Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
      Pi.zero_apply] at hvi
    simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul]
    exact sub_eq_zero.mp hvi |>.symm
  obtain ⟨i₀, _, hi₀⟩ := Finset.exists_max_image Finset.univ (fun i => ‖v i‖) Finset.univ_nonempty
  have hvi₀ : 0 < ‖v i₀‖ := by
    by_contra hle
    have h0 : ∀ i, v i = 0 := by
      intro i
      have hnorm0 : ‖v i‖ ≤ 0 := le_trans (hi₀ i (Finset.mem_univ i)) (le_of_not_gt hle)
      exact norm_le_zero_iff.mp hnorm0
    exact hv0 (funext h0)
  have hbound : ‖μ‖ * ‖v i₀‖ ≤ R * ‖v i₀‖ := by
    have hlhs : ‖μ‖ * ‖v i₀‖ = ‖(M *ᵥ v) i₀‖ := by
      rw [hMv, Pi.smul_apply, smul_eq_mul, norm_mul]
    rw [hlhs]
    calc ‖(M *ᵥ v) i₀‖
        = ‖∑ j : Fin n, M i₀ j * v j‖ := by simp [Matrix.mulVec, dotProduct]
      _ ≤ ∑ j : Fin n, ‖M i₀ j * v j‖ := norm_sum_le _ _
      _ = ∑ j : Fin n, ‖M i₀ j‖ * ‖v j‖ := by simp only [norm_mul]
      _ ≤ ∑ j : Fin n, ‖M i₀ j‖ * ‖v i₀‖ :=
          Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hi₀ j (Finset.mem_univ j)) (norm_nonneg _)
      _ = (∑ j : Fin n, ‖M i₀ j‖) * ‖v i₀‖ := (Finset.sum_mul _ _ _).symm
      _ ≤ R * ‖v i₀‖ := mul_le_mul_of_nonneg_right (hM i₀) (le_of_lt hvi₀)
  exact le_of_mul_le_mul_right hbound hvi₀

private lemma spectralRadius_le_of_row_sum {n : ℕ} (hn : 0 < n)
    (M : Matrix (Fin n) (Fin n) ℂ) {R : ℝ} (hR : 0 ≤ R) (hM : ∀ i, ∑ j, ‖M i j‖ ≤ R) :
    spectralRadius ℂ M ≤ (Real.toNNReal R : ENNReal) := by
  unfold spectralRadius
  refine iSup₂_le fun μ hμ => ?_
  refine ENNReal.coe_le_coe.mpr ?_
  exact NNReal.coe_le_coe.mp (by simpa [Real.coe_toNNReal R hR] using spectrum_norm_le_of_row_sum hn M R hM hμ)

private lemma toReal_spectralRadius_le_of_row_sum {n : ℕ} (hn : 0 < n)
    (M : Matrix (Fin n) (Fin n) ℂ) {R : ℝ} (hR : 0 ≤ R) (hM : ∀ i, ∑ j, ‖M i j‖ ≤ R) :
    (spectralRadius ℂ M).toReal ≤ R := by
  have hle := spectralRadius_le_of_row_sum hn M hR hM
  have htoReal : (spectralRadius ℂ M).toReal ≤ ((Real.toNNReal R : ENNReal)).toReal :=
    ENNReal.toReal_mono ENNReal.coe_ne_top hle
  simpa [ENNReal.coe_toReal, Real.coe_toNNReal R hR] using htoReal

private lemma hermitian_of_real_symm {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (hsym : ∀ i j, M i j = M j i) : (M.map Complex.ofReal).IsHermitian := by
  ext i j
  rw [Matrix.conjTranspose_apply, Matrix.map_apply, Matrix.map_apply,
    RCLike.star_def, Complex.conj_ofReal, hsym j i]

private def applyMat {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ)
    (v : EuclideanSpace ℂ (Fin n)) : EuclideanSpace ℂ (Fin n) :=
  WithLp.toLp 2 (M.mulVec v.ofLp)

private lemma applyMat_add {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ)
    (u v : EuclideanSpace ℂ (Fin n)) :
    applyMat M (u + v) = applyMat M u + applyMat M v := by
  ext i
  simp [applyMat, Matrix.mulVec_add]

private lemma applyMat_smul {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ)
    (c : ℂ) (u : EuclideanSpace ℂ (Fin n)) :
    applyMat M (c • u) = c • applyMat M u := by
  ext i
  simp [applyMat, Matrix.mulVec_smul]

private lemma applyMat_sum {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ)
    (s : Finset (Fin n)) (f : Fin n → EuclideanSpace ℂ (Fin n)) :
    applyMat M (∑ i ∈ s, f i) = ∑ i ∈ s, applyMat M (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => ext k; simp [applyMat]
  | @insert a s ha ih => rw [Finset.sum_insert ha, applyMat_add, ih, Finset.sum_insert ha]

private def testWeight (k : ℕ) : ℝ :=
  if k = 0 then 1 else if k = 1 then 2 else if k = 2 then 3 else if k = 3 then 2 else if k = 4 then 1 else 0

private def testVec (n : ℕ) : EuclideanSpace ℂ (Fin n) :=
  WithLp.toLp 2 (fun i : Fin n => (testWeight (i : ℕ) : ℂ))

private lemma rayleigh_testVec {n : ℕ} (hn : 5 ≤ n) :
    Complex.re (inner ℂ (testVec n) (applyMat ((pathMat n + bumpMat n).map Complex.ofReal) (testVec n))) = 41 ∧
    ‖testVec n‖ ^ 2 = 19 := by
  let i0 : Fin n := ⟨0, by omega⟩
  let i1 : Fin n := ⟨1, by omega⟩
  let i2 : Fin n := ⟨2, by omega⟩
  let i3 : Fin n := ⟨3, by omega⟩
  let i4 : Fin n := ⟨4, by omega⟩
  let S5 : Finset (Fin n) := {i0, i1, i2, i3, i4}
  have hS5_zero : ∀ i : Fin n, i ∉ S5 → testWeight (i : ℕ) = 0 := by
    intro i hi
    simp only [S5, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, i0, i1, i2, i3, i4] at hi
    unfold testWeight
    rw [if_neg (by tauto), if_neg (by tauto), if_neg (by tauto), if_neg (by tauto), if_neg (by tauto)]
  have hsum5 : ∀ f : Fin n → ℂ, (∀ i ∉ S5, f i = 0) →
      (∑ i : Fin n, f i) = f i0 + f i1 + f i2 + f i3 + f i4 := by
    intro f hf
    rw [← Finset.sum_subset (Finset.subset_univ S5) (fun i _ hi => hf i hi)]
    have h0 : i0 ∉ ({i1, i2, i3, i4} : Finset (Fin n)) := by simp [Fin.ext_iff, i0, i1, i2, i3, i4]
    have h1 : i1 ∉ ({i2, i3, i4} : Finset (Fin n)) := by simp [Fin.ext_iff, i1, i2, i3, i4]
    have h2 : i2 ∉ ({i3, i4} : Finset (Fin n)) := by simp [Fin.ext_iff, i2, i3, i4]
    have h3 : i3 ∉ ({i4} : Finset (Fin n)) := by simp [Fin.ext_iff, i3, i4]
    dsimp [S5]
    rw [Finset.sum_insert h0, Finset.sum_insert h1, Finset.sum_insert h2,
      Finset.sum_insert h3, Finset.sum_singleton]
    ring
  have hsum5R : ∀ f : Fin n → ℝ, (∀ i ∉ S5, f i = 0) →
      (∑ i : Fin n, f i) = f i0 + f i1 + f i2 + f i3 + f i4 := by
    intro f hf
    rw [← Finset.sum_subset (Finset.subset_univ S5) (fun i _ hi => hf i hi)]
    have h0 : i0 ∉ ({i1, i2, i3, i4} : Finset (Fin n)) := by simp [Fin.ext_iff, i0, i1, i2, i3, i4]
    have h1 : i1 ∉ ({i2, i3, i4} : Finset (Fin n)) := by simp [Fin.ext_iff, i1, i2, i3, i4]
    have h2 : i2 ∉ ({i3, i4} : Finset (Fin n)) := by simp [Fin.ext_iff, i2, i3, i4]
    have h3 : i3 ∉ ({i4} : Finset (Fin n)) := by simp [Fin.ext_iff, i3, i4]
    dsimp [S5]
    rw [Finset.sum_insert h0, Finset.sum_insert h1, Finset.sum_insert h2,
      Finset.sum_insert h3, Finset.sum_singleton]
    ring
  constructor
  · rw [PiLp.inner_apply]
    have hinner : ∀ i : Fin n,
        inner ℂ ((testVec n).ofLp i) ((applyMat ((pathMat n + bumpMat n).map Complex.ofReal) (testVec n)).ofLp i) =
        (testWeight (i : ℕ) : ℂ) * ∑ j : Fin n,
          (((pathMat n i j + bumpMat n i j : ℝ) : ℂ) * (testWeight (j : ℕ) : ℂ)) := by
      intro i
      rw [RCLike.inner_apply]
      simp only [testVec, applyMat, WithLp.ofLp_toLp, Complex.conj_ofReal,
        Matrix.mulVec, dotProduct, Matrix.map_apply, Matrix.add_apply, Complex.ofReal_add]
      ring
    simp_rw [hinner]
    have ho : (∑ i : Fin n, (testWeight (i : ℕ) : ℂ) *
        ∑ j : Fin n, (((pathMat n i j + bumpMat n i j : ℝ) : ℂ) * (testWeight (j : ℕ) : ℂ))) =
        ((testWeight (i0 : ℕ) : ℂ) * ∑ j : Fin n, (((pathMat n i0 j + bumpMat n i0 j : ℝ) : ℂ) * (testWeight (j : ℕ) : ℂ))) +
        ((testWeight (i1 : ℕ) : ℂ) * ∑ j : Fin n, (((pathMat n i1 j + bumpMat n i1 j : ℝ) : ℂ) * (testWeight (j : ℕ) : ℂ))) +
        ((testWeight (i2 : ℕ) : ℂ) * ∑ j : Fin n, (((pathMat n i2 j + bumpMat n i2 j : ℝ) : ℂ) * (testWeight (j : ℕ) : ℂ))) +
        ((testWeight (i3 : ℕ) : ℂ) * ∑ j : Fin n, (((pathMat n i3 j + bumpMat n i3 j : ℝ) : ℂ) * (testWeight (j : ℕ) : ℂ))) +
        ((testWeight (i4 : ℕ) : ℂ) * ∑ j : Fin n, (((pathMat n i4 j + bumpMat n i4 j : ℝ) : ℂ) * (testWeight (j : ℕ) : ℂ))) :=
      hsum5 _ fun i hi => by simp [hS5_zero i hi]
    have hij : ∀ i : Fin n,
        (∑ j : Fin n, (((pathMat n i j + bumpMat n i j : ℝ) : ℂ) * (testWeight (j : ℕ) : ℂ))) =
        (((pathMat n i i0 + bumpMat n i i0 : ℝ) : ℂ) * (testWeight (i0 : ℕ) : ℂ)) +
        (((pathMat n i i1 + bumpMat n i i1 : ℝ) : ℂ) * (testWeight (i1 : ℕ) : ℂ)) +
        (((pathMat n i i2 + bumpMat n i i2 : ℝ) : ℂ) * (testWeight (i2 : ℕ) : ℂ)) +
        (((pathMat n i i3 + bumpMat n i i3 : ℝ) : ℂ) * (testWeight (i3 : ℕ) : ℂ)) +
        (((pathMat n i i4 + bumpMat n i i4 : ℝ) : ℂ) * (testWeight (i4 : ℕ) : ℂ)) :=
      fun i => hsum5 _ fun j hj => by simp [hS5_zero j hj]
    rw [ho]
    simp_rw [hij]
    have hval : ((testWeight (i0 : ℕ) : ℂ) *
        ((((pathMat n i0 i0 + bumpMat n i0 i0 : ℝ) : ℂ) * (testWeight (i0 : ℕ) : ℂ)) +
         (((pathMat n i0 i1 + bumpMat n i0 i1 : ℝ) : ℂ) * (testWeight (i1 : ℕ) : ℂ)) +
         (((pathMat n i0 i2 + bumpMat n i0 i2 : ℝ) : ℂ) * (testWeight (i2 : ℕ) : ℂ)) +
         (((pathMat n i0 i3 + bumpMat n i0 i3 : ℝ) : ℂ) * (testWeight (i3 : ℕ) : ℂ)) +
         (((pathMat n i0 i4 + bumpMat n i0 i4 : ℝ) : ℂ) * (testWeight (i4 : ℕ) : ℂ))) +
        (testWeight (i1 : ℕ) : ℂ) *
        ((((pathMat n i1 i0 + bumpMat n i1 i0 : ℝ) : ℂ) * (testWeight (i0 : ℕ) : ℂ)) +
         (((pathMat n i1 i1 + bumpMat n i1 i1 : ℝ) : ℂ) * (testWeight (i1 : ℕ) : ℂ)) +
         (((pathMat n i1 i2 + bumpMat n i1 i2 : ℝ) : ℂ) * (testWeight (i2 : ℕ) : ℂ)) +
         (((pathMat n i1 i3 + bumpMat n i1 i3 : ℝ) : ℂ) * (testWeight (i3 : ℕ) : ℂ)) +
         (((pathMat n i1 i4 + bumpMat n i1 i4 : ℝ) : ℂ) * (testWeight (i4 : ℕ) : ℂ))) +
        (testWeight (i2 : ℕ) : ℂ) *
        ((((pathMat n i2 i0 + bumpMat n i2 i0 : ℝ) : ℂ) * (testWeight (i0 : ℕ) : ℂ)) +
         (((pathMat n i2 i1 + bumpMat n i2 i1 : ℝ) : ℂ) * (testWeight (i1 : ℕ) : ℂ)) +
         (((pathMat n i2 i2 + bumpMat n i2 i2 : ℝ) : ℂ) * (testWeight (i2 : ℕ) : ℂ)) +
         (((pathMat n i2 i3 + bumpMat n i2 i3 : ℝ) : ℂ) * (testWeight (i3 : ℕ) : ℂ)) +
         (((pathMat n i2 i4 + bumpMat n i2 i4 : ℝ) : ℂ) * (testWeight (i4 : ℕ) : ℂ))) +
        (testWeight (i3 : ℕ) : ℂ) *
        ((((pathMat n i3 i0 + bumpMat n i3 i0 : ℝ) : ℂ) * (testWeight (i0 : ℕ) : ℂ)) +
         (((pathMat n i3 i1 + bumpMat n i3 i1 : ℝ) : ℂ) * (testWeight (i1 : ℕ) : ℂ)) +
         (((pathMat n i3 i2 + bumpMat n i3 i2 : ℝ) : ℂ) * (testWeight (i2 : ℕ) : ℂ)) +
         (((pathMat n i3 i3 + bumpMat n i3 i3 : ℝ) : ℂ) * (testWeight (i3 : ℕ) : ℂ)) +
         (((pathMat n i3 i4 + bumpMat n i3 i4 : ℝ) : ℂ) * (testWeight (i4 : ℕ) : ℂ))) +
        (testWeight (i4 : ℕ) : ℂ) *
        ((((pathMat n i4 i0 + bumpMat n i4 i0 : ℝ) : ℂ) * (testWeight (i0 : ℕ) : ℂ)) +
         (((pathMat n i4 i1 + bumpMat n i4 i1 : ℝ) : ℂ) * (testWeight (i1 : ℕ) : ℂ)) +
         (((pathMat n i4 i2 + bumpMat n i4 i2 : ℝ) : ℂ) * (testWeight (i2 : ℕ) : ℂ)) +
         (((pathMat n i4 i3 + bumpMat n i4 i3 : ℝ) : ℂ) * (testWeight (i3 : ℕ) : ℂ)) +
         (((pathMat n i4 i4 + bumpMat n i4 i4 : ℝ) : ℂ) * (testWeight (i4 : ℕ) : ℂ)))) = (41 : ℂ) := by
      simp [testWeight, pathMat, bumpMat, i0, i1, i2, i3, i4]
      norm_num
    rw [hval]
    norm_num
  · rw [EuclideanSpace.norm_sq_eq]
    have hsq : ∀ i : Fin n, ‖(testVec n).ofLp i‖ ^ 2 = (testWeight (i : ℕ)) ^ 2 := by
      intro i
      simp [testVec, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    simp_rw [hsq]
    rw [hsum5R _ fun i hi => by simp [hS5_zero i hi]]
    simp [testWeight, i0, i1, i2, i3, i4]
    norm_num

private lemma radius_add_ge {n : ℕ} (hn : 5 ≤ n) :
    (41 : ℝ) / 19 ≤ OMA.S_mo_400698.radius (pathMat n + bumpMat n) := by
  let M : Matrix (Fin n) (Fin n) ℂ := (pathMat n + bumpMat n).map Complex.ofReal
  have hM : M.IsHermitian :=
    hermitian_of_real_symm _ (fun i j => by simp [pathMat_symm, bumpMat_symm])
  let b := hM.eigenvectorBasis
  let c : Fin n → ℂ := fun i => inner ℂ (b i) (testVec n)
  have heig_spec : ∀ i : Fin n, (hM.eigenvalues i : ℂ) ∈ spectrum ℂ M := by
    intro i
    rw [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one, Matrix.isUnit_iff_isUnit_det,
      isUnit_iff_ne_zero, not_not]
    refine Matrix.exists_mulVec_eq_zero_iff.mp ⟨(b i).ofLp, ?_, ?_⟩
    · intro hzero
      have hbi0 : b i = 0 := by ext k; exact congr_fun hzero k
      have hnorm : ‖b i‖ = 1 := b.orthonormal.1 i
      rw [hbi0, norm_zero] at hnorm
      norm_num at hnorm
    · have hmul : M.mulVec (b i).ofLp = (hM.eigenvalues i : ℂ) • (b i).ofLp := by
        simpa [Complex.real_smul] using hM.mulVec_eigenvectorBasis i
      ext k
      have hk := congr_fun hmul k
      simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at hk
      simp only [Matrix.mulVec, dotProduct, Matrix.sub_apply, Matrix.smul_apply,
        smul_eq_mul, Matrix.one_apply, mul_ite, mul_one, mul_zero, sub_mul, ite_mul, zero_mul,
        Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
        Pi.zero_apply]
      rw [hk, sub_self]
  have hrepr : ∑ i : Fin n, c i • b i = testVec n := b.sum_repr' (testVec n)
  have happly : applyMat M (testVec n) =
      ∑ i : Fin n, (c i * (hM.eigenvalues i : ℂ)) • b i := by
    calc applyMat M (testVec n)
        = applyMat M (∑ i : Fin n, c i • b i) := by rw [hrepr]
      _ = ∑ i : Fin n, applyMat M (c i • b i) := applyMat_sum M Finset.univ _
      _ = ∑ i : Fin n, c i • applyMat M (b i) := by
          refine Finset.sum_congr rfl fun i _ => applyMat_smul M (c i) (b i)
      _ = ∑ i : Fin n, c i • ((hM.eigenvalues i : ℂ) • b i) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          congr 1
          ext k
          simpa [applyMat, Complex.real_smul] using congr_fun (hM.mulVec_eigenvectorBasis i) k
      _ = ∑ i : Fin n, (c i * (hM.eigenvalues i : ℂ)) • b i := by
          refine Finset.sum_congr rfl fun i _ => smul_smul _ _ _
  have hre : Complex.re (inner ℂ (testVec n) (applyMat M (testVec n))) =
      ∑ i : Fin n, ‖c i‖ ^ 2 * hM.eigenvalues i := by
    have h1 : inner ℂ (testVec n) (applyMat M (testVec n)) =
        ∑ i : Fin n, ((‖c i‖ ^ 2 * hM.eigenvalues i : ℝ) : ℂ) := by
      rw [happly, inner_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [inner_smul_right, ← inner_conj_symm]
      have hcc : (c i * starRingEnd ℂ (c i)) = ((‖c i‖ ^ 2 : ℝ) : ℂ) := by
        rw [RCLike.mul_conj]
        norm_cast
      calc (c i * (hM.eigenvalues i : ℂ)) * starRingEnd ℂ (c i)
          = (c i * starRingEnd ℂ (c i)) * (hM.eigenvalues i : ℂ) := by ring
        _ = ((‖c i‖ ^ 2 : ℝ) : ℂ) * (hM.eigenvalues i : ℂ) := by rw [hcc]
        _ = ((‖c i‖ ^ 2 * hM.eigenvalues i : ℝ) : ℂ) := (Complex.ofReal_mul _ _).symm
    rw [h1, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ => Complex.ofReal_re _
  obtain ⟨hnum, hden⟩ := rayleigh_testVec hn
  have hparseval : ∑ i : Fin n, ‖c i‖ ^ 2 = 19 := by
    simpa [c, hden] using b.sum_sq_norm_inner_right (testVec n)
  have hex : ∃ i₀ : Fin n, (41 : ℝ) / 19 ≤ hM.eigenvalues i₀ := by
    by_contra! hlt
    have hpos : ∃ j : Fin n, 0 < ‖c j‖ ^ 2 := by
      have hne : ∑ i : Fin n, ‖c i‖ ^ 2 ≠ 0 := by rw [hparseval]; norm_num
      obtain ⟨j, _, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
      exact ⟨j, lt_of_le_of_ne (sq_nonneg _) (Ne.symm hj)⟩
    obtain ⟨j, hj⟩ := hpos
    have hlt_sum : ∑ i : Fin n, ‖c i‖ ^ 2 * hM.eigenvalues i <
        ∑ i : Fin n, ‖c i‖ ^ 2 * ((41 : ℝ) / 19) := by
      refine Finset.sum_lt_sum (fun i _ => mul_le_mul_of_nonneg_left (le_of_lt (hlt i)) (sq_nonneg _))
        ⟨j, Finset.mem_univ j, mul_lt_mul_of_pos_left (hlt j) hj⟩
    have hrhs : ∑ i : Fin n, ‖c i‖ ^ 2 * ((41 : ℝ) / 19) = 41 := by
      rw [← Finset.sum_mul, hparseval]
      norm_num
    rw [hrhs, ← hre] at hlt_sum
    linarith
  obtain ⟨i₀, hi₀⟩ := hex
  have hsr_top : spectralRadius ℂ M ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.coe_ne_top
      (spectralRadius_le_of_row_sum (by omega) M (by norm_num) add_row_norm_le)
  have hnorm_ge : ((Real.toNNReal ((41 : ℝ) / 19) : NNReal) : ENNReal) ≤ ‖(hM.eigenvalues i₀ : ℂ)‖₊ := by
    refine ENNReal.coe_le_coe.mpr (NNReal.coe_le_coe.mp ?_)
    rw [Real.coe_toNNReal _ (by norm_num)]
    calc (41 : ℝ) / 19 ≤ hM.eigenvalues i₀ := hi₀
      _ ≤ |hM.eigenvalues i₀| := le_abs_self _
      _ = ‖(hM.eigenvalues i₀ : ℂ)‖ := by simp [Complex.norm_real]
  have hle_sr : ((Real.toNNReal ((41 : ℝ) / 19) : NNReal) : ENNReal) ≤ spectralRadius ℂ M := by
    refine le_trans hnorm_ge ?_
    exact le_iSup₂ (f := fun μ (_ : μ ∈ spectrum ℂ M) => (‖μ‖₊ : ENNReal))
      (hM.eigenvalues i₀ : ℂ) (heig_spec i₀)
  have htoReal := ENNReal.toReal_mono hsr_top hle_sr
  simpa [OMA.S_mo_400698.radius, M, ENNReal.coe_toReal, Real.coe_toNNReal] using htoReal

end Disproof400698

open Disproof400698

/-- Disproves the sparse-perturbation conjecture `OMA.S_mo_400698.main` at `t = 1`. -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_400698.main) := by
  intro hmain
  obtain ⟨C, N, hC, hbound⟩ := hmain 1
  let n : ℕ := max (max N 5) (Nat.ceil (19 * C / 3) + 1)
  have hN : N ≤ n := le_trans (le_max_left _ _) (le_max_left _ _)
  have hn5 : 5 ≤ n := le_trans (le_max_right _ _) (le_max_left _ _)
  have h19C : 19 * C / 3 < (n : ℝ) := by
    have hceil : 19 * C / 3 ≤ (Nat.ceil (19 * C / 3) : ℝ) := Nat.le_ceil _
    have hlt : (Nat.ceil (19 * C / 3) : ℝ) < ((Nat.ceil (19 * C / 3) + 1 : ℕ) : ℝ) := by
      push_cast
      linarith
    have hle : ((Nat.ceil (19 * C / 3) + 1 : ℕ) : ℝ) ≤ (n : ℝ) := by
      exact_mod_cast le_max_right (max N 5) (Nat.ceil (19 * C / 3) + 1)
    linarith
  have hmain_n := hbound n hN (pathMat n) (bumpMat n)
    (pathMat_binary n) (bumpMat_binary n) (pathMat_irreducible (by omega))
    (isIrreducible_add_nonneg (pathMat_irreducible (by omega))
      (fun i j => by unfold bumpMat; split_ifs <;> norm_num))
    (bump_disjoint_path n) (bump_ncard_le_one hn5)
  have hradA : OMA.S_mo_400698.radius (pathMat n) ≤ 2 := by
    simpa [OMA.S_mo_400698.radius] using
      toReal_spectralRadius_le_of_row_sum (by omega) ((pathMat n).map Complex.ofReal)
        (by norm_num) pathMat_row_norm_le
  have hradAB : (41 : ℝ) / 19 ≤ OMA.S_mo_400698.radius (pathMat n + bumpMat n) :=
    radius_add_ge hn5
  have hgap : (3 : ℝ) / 19 ≤ |OMA.S_mo_400698.radius (pathMat n + bumpMat n) -
      OMA.S_mo_400698.radius (pathMat n)| := by
    have hdiff : (3 : ℝ) / 19 ≤ OMA.S_mo_400698.radius (pathMat n + bumpMat n) -
        OMA.S_mo_400698.radius (pathMat n) := by linarith
    exact le_trans hdiff (le_abs_self _)
  have hCn : C * ((1 : ℕ) : ℝ) / (n : ℝ) < (3 : ℝ) / 19 := by
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    rw [Nat.cast_one, mul_one, div_lt_div_iff₀ hn_pos (by norm_num)]
    linarith
  linarith
