import OMAStatements.S_mo_132005

/-!
# Counterexample to avoiding a linear subspace in a standard graded algebra

Source: https://mathoverflow.net/questions/132005

We disprove `OMA.S_mo_132005.main` using the standard graded `ℚ`-algebra
`R = ℚ[t, y, z, u] / (u*y, u*z, u^2)`, modeled as the square-zero extension
`MvPolynomial (Fin 3) ℚ ⋉ Polynomial ℚ` where `MvPolynomial (Fin 3) ℚ` acts on
`Polynomial ℚ` by evaluating `X 0 ↦ X` and `X 1, X 2 ↦ 0`.

For `a = 2` and `V = ℚ · (t * u)`, we have `dim V + dim R₁ = 1 + 4 < 7 = dim R₂`,
`t` is a linear non-zero-divisor, yet every linear non-zero-divisor `x ∈ R₁` has a
nonzero `t`-coefficient `c₀`, so `x * u = c₀ • (t * u)` is a nonzero element of `V`.
-/

namespace OMA.P_mo_132005

noncomputable section

open scoped BigOperators DirectSum

/-- Projection `ℚ[t, y, z] →+* ℚ[t]` setting `t ↦ X` and `y, z ↦ 0`. -/
private def proj : MvPolynomial (Fin 3) ℚ →+* Polynomial ℚ :=
  MvPolynomial.eval₂Hom Polynomial.C ![Polynomial.X, 0, 0]

private lemma proj_X_zero : proj (MvPolynomial.X 0) = Polynomial.X := by
  simp [proj]

private lemma proj_X_one : proj (MvPolynomial.X 1) = 0 := by
  simp [proj]

private lemma proj_X_two : proj (MvPolynomial.X 2) = 0 := by
  simp [proj]

private lemma proj_C (c : ℚ) : proj (MvPolynomial.C c) = Polynomial.C c := by
  simp [proj]

private lemma proj_coeff_eq_zero_of_isHomogeneous {p : MvPolynomial (Fin 3) ℚ} {n m : ℕ}
    (hp : p.IsHomogeneous n) (hm : (proj p).coeff m ≠ 0) : m = n := by
  have hsum : p = ∑ d ∈ p.support, MvPolynomial.monomial d (p.coeff d) :=
    MvPolynomial.as_sum p
  rw [hsum, map_sum, Polynomial.finsetSum_coeff] at hm
  obtain ⟨d, hd, hdm⟩ := Finset.exists_ne_zero_of_sum_ne_zero hm
  have hdeg : d 0 + d 1 + d 2 = n := by
    have := hp (MvPolynomial.mem_support_iff.mp hd)
    simpa [Finsupp.weight_apply, Finsupp.sum_fintype, Fin.sum_univ_three, add_assoc] using this
  have hmon : MvPolynomial.monomial d (p.coeff d) =
      MvPolynomial.C (p.coeff d) * (MvPolynomial.X 0) ^ (d 0) *
        (MvPolynomial.X 1) ^ (d 1) * (MvPolynomial.X 2) ^ (d 2) := by
    rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (fun _ => by simp),
      Fin.prod_univ_three]
    ring
  rw [hmon, map_mul, map_mul, map_mul, proj_C, map_pow, map_pow, map_pow,
    proj_X_zero, proj_X_one, proj_X_two] at hdm
  by_cases hd1 : d 1 = 0
  · by_cases hd2 : d 2 = 0
    · simp only [hd1, hd2, pow_zero, mul_one, Polynomial.coeff_C_mul_X_pow] at hdm
      split_ifs at hdm with hmd0
      · omega
      · exact absurd rfl hdm
    · simp [hd2] at hdm
  · simp [hd1] at hdm

/-- The standard graded `ℚ`-algebra `ℚ[t, y, z, u] / (u*y, u*z, u^2)`, represented as
pairs `(p, q)` representing `p(t, y, z) + q(t) * u` with `u * y = u * z = u^2 = 0`. -/
private structure CounterRing : Type where
  poly : MvPolynomial (Fin 3) ℚ
  tail : Polynomial ℚ

private lemma CounterRing.ext {a b : CounterRing} (hp : a.poly = b.poly) (ht : a.tail = b.tail) :
    a = b := by
  cases a; cases b; cases hp; cases ht; rfl

private instance : Zero CounterRing := ⟨⟨0, 0⟩⟩
private instance : One CounterRing := ⟨⟨1, 0⟩⟩
private instance : Add CounterRing := ⟨fun a b => ⟨a.poly + b.poly, a.tail + b.tail⟩⟩
private instance : Neg CounterRing := ⟨fun a => ⟨-a.poly, -a.tail⟩⟩
private instance : Sub CounterRing := ⟨fun a b => ⟨a.poly - b.poly, a.tail - b.tail⟩⟩
private instance : Mul CounterRing :=
  ⟨fun a b => ⟨a.poly * b.poly, proj a.poly * b.tail + proj b.poly * a.tail⟩⟩

private instance : NatCast CounterRing := ⟨fun n => ⟨n, 0⟩⟩
private instance : IntCast CounterRing := ⟨fun z => ⟨z, 0⟩⟩

@[simp] private lemma zero_poly : (0 : CounterRing).poly = 0 := rfl
@[simp] private lemma zero_tail : (0 : CounterRing).tail = 0 := rfl
@[simp] private lemma one_poly : (1 : CounterRing).poly = 1 := rfl
@[simp] private lemma one_tail : (1 : CounterRing).tail = 0 := rfl
@[simp] private lemma add_poly (a b : CounterRing) : (a + b).poly = a.poly + b.poly := rfl
@[simp] private lemma add_tail (a b : CounterRing) : (a + b).tail = a.tail + b.tail := rfl
@[simp] private lemma neg_poly (a : CounterRing) : (-a).poly = -a.poly := rfl
@[simp] private lemma neg_tail (a : CounterRing) : (-a).tail = -a.tail := rfl
@[simp] private lemma sub_poly (a b : CounterRing) : (a - b).poly = a.poly - b.poly := rfl
@[simp] private lemma sub_tail (a b : CounterRing) : (a - b).tail = a.tail - b.tail := rfl
@[simp] private lemma mul_poly (a b : CounterRing) : (a * b).poly = a.poly * b.poly := rfl
@[simp] private lemma mul_tail (a b : CounterRing) :
    (a * b).tail = proj a.poly * b.tail + proj b.poly * a.tail := rfl
@[simp] private lemma natCast_poly (n : ℕ) : (n : CounterRing).poly = n := rfl
@[simp] private lemma natCast_tail (n : ℕ) : (n : CounterRing).tail = 0 := rfl
@[simp] private lemma intCast_poly (z : ℤ) : (z : CounterRing).poly = z := rfl
@[simp] private lemma intCast_tail (z : ℤ) : (z : CounterRing).tail = 0 := rfl

private instance : CommRing CounterRing where
  add_assoc a b c := by apply CounterRing.ext <;> simp [add_assoc]
  zero_add a := by apply CounterRing.ext <;> simp
  add_zero a := by apply CounterRing.ext <;> simp
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel a := by apply CounterRing.ext <;> simp
  sub_eq_add_neg a b := by apply CounterRing.ext <;> simp [sub_eq_add_neg]
  add_comm a b := by apply CounterRing.ext <;> simp [add_comm]
  left_distrib a b c := by apply CounterRing.ext <;> (simp [map_add]; try ring)
  right_distrib a b c := by apply CounterRing.ext <;> (simp [map_add]; try ring)
  zero_mul a := by apply CounterRing.ext <;> simp
  mul_zero a := by apply CounterRing.ext <;> simp
  mul_assoc a b c := by apply CounterRing.ext <;> (simp [map_mul]; try ring)
  one_mul a := by apply CounterRing.ext <;> simp
  mul_one a := by apply CounterRing.ext <;> simp
  mul_comm a b := by apply CounterRing.ext <;> simp [mul_comm, add_comm]
  natCast := Nat.cast
  natCast_zero := by apply CounterRing.ext <;> simp
  natCast_succ n := by apply CounterRing.ext <;> simp
  intCast := Int.cast
  intCast_ofNat n := by apply CounterRing.ext <;> simp
  intCast_negSucc n := by apply CounterRing.ext <;> simp

private def algMap : ℚ →+* CounterRing where
  toFun c := ⟨MvPolynomial.C c, 0⟩
  map_one' := by apply CounterRing.ext <;> simp
  map_mul' c d := by apply CounterRing.ext <;> simp
  map_zero' := by apply CounterRing.ext <;> simp
  map_add' c d := by apply CounterRing.ext <;> simp

private instance : Algebra ℚ CounterRing := algMap.toAlgebra

@[simp]
private lemma algebraMap_apply (c : ℚ) : algebraMap ℚ CounterRing c = ⟨MvPolynomial.C c, 0⟩ := by
  rw [RingHom.algebraMap_toAlgebra]
  rfl

@[simp]
private lemma qsmul_poly (c : ℚ) (a : CounterRing) : (c • a).poly = c • a.poly := by
  rw [Algebra.smul_def, algebraMap_apply, mul_poly]
  exact (MvPolynomial.smul_eq_C_mul a.poly c).symm

@[simp]
private lemma qsmul_tail (c : ℚ) (a : CounterRing) : (c • a).tail = c • a.tail := by
  rw [Algebra.smul_def, algebraMap_apply, mul_tail, proj_C, mul_zero, add_zero, Polynomial.C_mul']

/-- The `n`-th homogeneous piece of `CounterRing`: `p` is homogeneous of degree `n`
in `t, y, z`, and `q` is nonzero only in degree `n - 1` (since `u` has degree `1`). -/
private def grade (n : ℕ) : Submodule ℚ CounterRing where
  carrier := {x | x.poly.IsHomogeneous n ∧ ∀ k, x.tail.coeff k ≠ 0 → k + 1 = n}
  zero_mem' := ⟨MvPolynomial.isHomogeneous_zero _ _ _, by simp⟩
  add_mem' := by
    intro a b ha hb
    refine ⟨ha.1.add hb.1, fun k hk => ?_⟩
    rw [add_tail, Polynomial.coeff_add] at hk
    by_cases ha0 : a.tail.coeff k = 0
    · exact hb.2 k (by simpa [ha0] using hk)
    · exact ha.2 k ha0
  smul_mem' := by
    intro c a ha
    refine ⟨?_, fun k hk => ?_⟩
    · rw [qsmul_poly]
      exact (MvPolynomial.homogeneousSubmodule (Fin 3) ℚ n).smul_mem c ha.1
    · rw [qsmul_tail, Polynomial.coeff_smul, smul_eq_mul] at hk
      exact ha.2 k (right_ne_zero_of_mul hk)

private lemma grade_mul_mem {i j : ℕ} {a b : CounterRing}
    (ha : a ∈ grade i) (hb : b ∈ grade j) : a * b ∈ grade (i + j) := by
  refine ⟨ha.1.mul hb.1, fun k hk => ?_⟩
  rw [mul_tail, Polynomial.coeff_add] at hk
  by_cases h1 : (proj a.poly * b.tail).coeff k = 0
  · have h2 : (proj b.poly * a.tail).coeff k ≠ 0 := by
      intro h2'
      apply hk
      rw [h1, h2', add_zero]
    rw [Polynomial.coeff_mul] at h2
    obtain ⟨⟨u, v⟩, huv, hterm⟩ := Finset.exists_ne_zero_of_sum_ne_zero h2
    have hmem : u + v = k := by simpa using huv
    have hu : (proj b.poly).coeff u ≠ 0 := left_ne_zero_of_mul hterm
    have hv : a.tail.coeff v ≠ 0 := right_ne_zero_of_mul hterm
    have huj := proj_coeff_eq_zero_of_isHomogeneous hb.1 hu
    have hvi := ha.2 v hv
    omega
  · rw [Polynomial.coeff_mul] at h1
    obtain ⟨⟨u, v⟩, huv, hterm⟩ := Finset.exists_ne_zero_of_sum_ne_zero h1
    have hmem : u + v = k := by simpa using huv
    have hu : (proj a.poly).coeff u ≠ 0 := left_ne_zero_of_mul hterm
    have hv : b.tail.coeff v ≠ 0 := right_ne_zero_of_mul hterm
    have hui := proj_coeff_eq_zero_of_isHomogeneous ha.1 hu
    have hvj := hb.2 v hv
    omega

private def gradePart (x : CounterRing) (n : ℕ) : CounterRing :=
  ⟨MvPolynomial.homogeneousComponent n x.poly,
    if n = 0 then 0 else Polynomial.monomial (n - 1) (x.tail.coeff (n - 1))⟩

private lemma gradePart_mem (x : CounterRing) (n : ℕ) : gradePart x n ∈ grade n := by
  refine ⟨MvPolynomial.homogeneousComponent_isHomogeneous n x.poly, fun k hk => ?_⟩
  dsimp only [gradePart] at hk
  split_ifs at hk with hn
  · simp at hk
  · rw [Polynomial.coeff_monomial] at hk
    split_ifs at hk with hkn
    · omega
    · exact absurd rfl hk

private lemma sum_gradePart_eq (x : CounterRing) (N : ℕ)
    (hN1 : x.poly.totalDegree < N) (hN2 : x.tail.natDegree + 2 ≤ N) :
    (∑ n ∈ Finset.range N, gradePart x n) = x := by
  have hsum_poly : ∀ M : ℕ, (∑ n ∈ Finset.range M, gradePart x n).poly =
      ∑ n ∈ Finset.range M, (gradePart x n).poly := by
    intro M
    induction M with
    | zero => simp
    | succ M ih => rw [Finset.sum_range_succ, Finset.sum_range_succ, add_poly, ih]
  have hsum_tail : ∀ M : ℕ, (∑ n ∈ Finset.range M, gradePart x n).tail =
      ∑ n ∈ Finset.range M, (gradePart x n).tail := by
    intro M
    induction M with
    | zero => simp
    | succ M ih => rw [Finset.sum_range_succ, Finset.sum_range_succ, add_tail, ih]
  apply CounterRing.ext
  · rw [hsum_poly N]
    dsimp only [gradePart]
    rw [← Finset.sum_range_add_sum_Ico _ (Nat.succ_le_of_lt hN1)]
    have hsum1 : (∑ n ∈ Finset.range (x.poly.totalDegree + 1),
        MvPolynomial.homogeneousComponent n x.poly) = x.poly :=
      MvPolynomial.sum_homogeneousComponent x.poly
    have hsum2 : (∑ n ∈ Finset.Ico (x.poly.totalDegree + 1) N,
        MvPolynomial.homogeneousComponent n x.poly) = 0 := by
      apply Finset.sum_eq_zero
      intro n hn
      exact MvPolynomial.homogeneousComponent_eq_zero n x.poly (Finset.mem_Ico.mp hn).1
    rw [hsum1, hsum2, add_zero]
  · rw [hsum_tail N]
    dsimp only [gradePart]
    cases N with
    | zero => omega
    | succ M =>
      rw [Finset.sum_range_succ']
      simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, add_zero]
      have hM : x.tail.natDegree < M := by omega
      ext k
      rw [Polynomial.finsetSum_coeff]
      by_cases hk : k < M
      · rw [Finset.sum_eq_single k]
        · simp
        · intro b _ hbk
          simp [Polynomial.coeff_monomial, hbk]
        · intro hkmem
          exact absurd (Finset.mem_range.mpr hk) hkmem
      · have hzero : x.tail.coeff k = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
        rw [hzero]
        apply Finset.sum_eq_zero
        intro b hb
        have hbk : b ≠ k := by have := Finset.mem_range.mp hb; omega
        simp [Polynomial.coeff_monomial, hbk]

private def decomposeCounter (x : CounterRing) : ⨁ n : ℕ, grade n :=
  ∑ n ∈ Finset.range (max (x.poly.totalDegree + 1) (x.tail.natDegree + 2)),
    DirectSum.of (fun i => grade i) n ⟨gradePart x n, gradePart_mem x n⟩

private lemma decomposeCounter_eq_sum (x : CounterRing) (N : ℕ)
    (hN1 : x.poly.totalDegree < N) (hN2 : x.tail.natDegree + 2 ≤ N) :
    decomposeCounter x =
      ∑ n ∈ Finset.range N, DirectSum.of (fun i => grade i) n ⟨gradePart x n, gradePart_mem x n⟩ := by
  let M := max (x.poly.totalDegree + 1) (x.tail.natDegree + 2)
  have hzero : ∀ n, M ≤ n → gradePart x n = 0 := by
    intro n hn
    have hn1 : x.poly.totalDegree < n := by omega
    have hn2 : x.tail.natDegree < n - 1 := by omega
    apply CounterRing.ext
    · exact MvPolynomial.homogeneousComponent_eq_zero n x.poly hn1
    · dsimp only [gradePart]
      rw [if_neg (by omega), Polynomial.coeff_eq_zero_of_natDegree_lt hn2, Polynomial.monomial_zero_right]
      rfl
  have hle : M ≤ N := max_le (Nat.succ_le_of_lt hN1) hN2
  unfold decomposeCounter
  rw [← Finset.sum_range_add_sum_Ico _ hle]
  have hico : (∑ n ∈ Finset.Ico M N,
      DirectSum.of (fun i => grade i) n ⟨gradePart x n, gradePart_mem x n⟩) = 0 := by
    apply Finset.sum_eq_zero
    intro n hn
    have heq : (⟨gradePart x n, gradePart_mem x n⟩ : grade n) = 0 := Subtype.ext (hzero n (Finset.mem_Ico.mp hn).1)
    rw [heq, map_zero]
  rw [hico, add_zero]

private lemma decomposeCounter_grade {i : ℕ} {y : CounterRing} (hy : y ∈ grade i) :
    decomposeCounter y = DirectSum.of (fun n => grade n) i ⟨y, hy⟩ := by
  let N := max (max (y.poly.totalDegree + 1) (y.tail.natDegree + 2)) (i + 1)
  rw [decomposeCounter_eq_sum y N (by omega) (by omega)]
  rw [Finset.sum_eq_single i]
  · congr 1
    apply Subtype.ext
    apply CounterRing.ext
    · dsimp only [gradePart]
      rw [MvPolynomial.homogeneousComponent_of_mem hy.1, if_pos rfl]
    · dsimp only [gradePart]
      rcases eq_or_ne i 0 with rfl | hi0
      · rw [if_pos rfl]
        symm
        ext k
        by_contra hk
        exact absurd (hy.2 k hk) (by omega)
      · rw [if_neg hi0]
        ext k
        rw [Polynomial.coeff_monomial]
        by_cases hk : k = i - 1
        · subst hk; simp
        · rw [if_neg (Ne.symm hk)]
          symm
          by_contra hk0
          exact hk (by have := hy.2 k hk0; omega)
  · intro n _ hni
    have hyn : gradePart y n = 0 := by
      apply CounterRing.ext
      · dsimp only [gradePart]
        rw [MvPolynomial.homogeneousComponent_of_mem hy.1, if_neg hni, zero_poly]
      · dsimp only [gradePart]
        split_ifs with hn0
        · rfl
        · have hcoeff : y.tail.coeff (n - 1) = 0 := by
            by_contra hc
            exact hni (by have := hy.2 (n - 1) hc; omega)
          rw [hcoeff, Polynomial.monomial_zero_right]
          rfl
    have heq : (⟨gradePart y n, gradePart_mem y n⟩ : grade n) = 0 := Subtype.ext hyn
    rw [heq, map_zero]
  · intro himem
    exact absurd (Finset.mem_range.mpr (by omega)) himem

private instance : GradedAlgebra grade where
  one_mem := ⟨MvPolynomial.isHomogeneous_one _ _, by simp⟩
  mul_mem := fun _ _ _ _ ha hb => grade_mul_mem ha hb
  decompose' := decomposeCounter
  left_inv x := by
    let N := max (x.poly.totalDegree + 1) (x.tail.natDegree + 2)
    have hcoe : DirectSum.coeAddMonoidHom (fun n => grade n) (decomposeCounter x) =
        ∑ n ∈ Finset.range N, gradePart x n := by
      unfold decomposeCounter
      rw [map_sum]
      apply Finset.sum_congr rfl
      intro n _
      rw [DirectSum.coeAddMonoidHom_of]
    rw [hcoe]
    exact sum_gradePart_eq x N (by omega) (by omega)
  right_inv d := by
    induction d using DirectSum.induction_on with
    | zero =>
      have h0 : decomposeCounter 0 = 0 := by
        rw [decomposeCounter_eq_sum 0 2 (by simp) (by simp)]
        apply Finset.sum_eq_zero
        intro n _
        have heq : (⟨gradePart 0 n, gradePart_mem 0 n⟩ : grade n) = 0 := by
          apply Subtype.ext
          apply CounterRing.ext <;> simp [gradePart]
        rw [heq, map_zero]
      simpa using h0
    | of i y =>
      rw [DirectSum.coeAddMonoidHom_of]
      exact decomposeCounter_grade y.2
    | add a b iha ihb =>
      let sa := DirectSum.coeAddMonoidHom (fun n => grade n) a
      let sb := DirectSum.coeAddMonoidHom (fun n => grade n) b
      let N := max (max (sa.poly.totalDegree + 1) (sa.tail.natDegree + 2))
        (max (max (sb.poly.totalDegree + 1) (sb.tail.natDegree + 2))
          (max ((sa + sb).poly.totalDegree + 1) ((sa + sb).tail.natDegree + 2)))
      have hadd : decomposeCounter (sa + sb) = decomposeCounter sa + decomposeCounter sb := by
        rw [decomposeCounter_eq_sum (sa + sb) N (by omega) (by omega),
          decomposeCounter_eq_sum sa N (by omega) (by omega),
          decomposeCounter_eq_sum sb N (by omega) (by omega), ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro n _
        rw [← (DirectSum.of (fun i => grade i) n).map_add]
        congr 1
        apply Subtype.ext
        apply CounterRing.ext
        · dsimp only [gradePart]
          simp [map_add]
        · dsimp only [gradePart]
          split_ifs <;> (ext k; simp [Polynomial.coeff_monomial, Polynomial.coeff_add])
      rw [map_add]
      change decomposeCounter (sa + sb) = a + b
      rw [hadd]
      exact congrArg₂ (· + ·) iha ihb

private lemma isHomogeneous_zero_eq_C {p : MvPolynomial (Fin 3) ℚ} (hp : p.IsHomogeneous 0) :
    p = MvPolynomial.C (p.coeff 0) := by
  ext d
  rw [MvPolynomial.coeff_C]
  split_ifs with hd
  · subst hd; rfl
  · by_contra hne
    have hdeg := hp hne
    have h0 : d 0 + d 1 + d 2 = 0 := by
      simpa [Finsupp.weight_apply, Finsupp.sum_fintype, Fin.sum_univ_three, add_assoc] using hdeg
    apply hd
    ext i
    fin_cases i
    · exact (by omega : (0 : ℕ) = d 0)
    · exact (by omega : (0 : ℕ) = d 1)
    · exact (by omega : (0 : ℕ) = d 2)

private lemma grade_zero_eq_range :
    grade 0 = LinearMap.range (Algebra.linearMap ℚ CounterRing) := by
  apply le_antisymm
  · intro x hx
    refine ⟨x.poly.coeff 0, ?_⟩
    change algebraMap ℚ CounterRing (x.poly.coeff 0) = x
    rw [algebraMap_apply]
    apply CounterRing.ext
    · exact (isHomogeneous_zero_eq_C hx.1).symm
    · symm
      ext k
      by_contra hk
      exact absurd (hx.2 k hk) (by omega)
  · rintro _ ⟨c, rfl⟩
    change algebraMap ℚ CounterRing c ∈ grade 0
    rw [algebraMap_apply]
    refine ⟨MvPolynomial.isHomogeneous_C _ c, fun k hk => ?_⟩
    simp at hk

private def deg1Exp (i : Fin 3) : Fin 3 →₀ ℕ := Finsupp.single i 1

private def genVec1 (i : Fin 4) : CounterRing :=
  match i with
  | 0 => ⟨MvPolynomial.X 0, 0⟩
  | 1 => ⟨MvPolynomial.X 1, 0⟩
  | 2 => ⟨MvPolynomial.X 2, 0⟩
  | 3 => ⟨0, 1⟩

private lemma genVec1_mem (i : Fin 4) : genVec1 i ∈ grade 1 := by
  fin_cases i
  · exact ⟨MvPolynomial.isHomogeneous_X _ _, by simp [genVec1]⟩
  · exact ⟨MvPolynomial.isHomogeneous_X _ _, by simp [genVec1]⟩
  · exact ⟨MvPolynomial.isHomogeneous_X _ _, by simp [genVec1]⟩
  · refine ⟨MvPolynomial.isHomogeneous_zero _ _ _, fun k hk => ?_⟩
    dsimp only [genVec1] at hk
    rw [Polynomial.coeff_one] at hk
    split_ifs at hk with hk0
    · omega
    · exact absurd rfl hk

private lemma grade_one_finrank :
    Module.Finite ℚ (grade 1) ∧ Module.finrank ℚ (grade 1) = 4 := by
  let b : Fin 4 → grade 1 := fun i => ⟨genVec1 i, genVec1_mem i⟩
  have hli : LinearIndependent ℚ b := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    have hc' : (∑ j : Fin 4, c j • genVec1 j) = 0 := by
      have hsub := congrArg Subtype.val hc
      simpa using hsub
    have hpoly := congrArg CounterRing.poly hc'
    have htail := congrArg CounterRing.tail hc'
    simp only [zero_poly, zero_tail, Fin.sum_univ_four, add_poly, add_tail,
      qsmul_poly, qsmul_tail, genVec1, smul_zero, add_zero, zero_add] at hpoly htail
    fin_cases i
    · have h := congrArg (MvPolynomial.coeff (Finsupp.single 0 1)) hpoly
      simpa [MvPolynomial.coeff_X, Finsupp.single_eq_single_iff] using h
    · have h := congrArg (MvPolynomial.coeff (Finsupp.single 1 1)) hpoly
      simpa [MvPolynomial.coeff_X, Finsupp.single_eq_single_iff] using h
    · have h := congrArg (MvPolynomial.coeff (Finsupp.single 2 1)) hpoly
      simpa [MvPolynomial.coeff_X, Finsupp.single_eq_single_iff] using h
    · have h := congrArg (fun q : Polynomial ℚ => q.coeff 0) htail
      simpa using h
  have hsp : ⊤ ≤ Submodule.span ℚ (Set.range b) := by
    intro ⟨x, hx⟩ _
    have hsum : x = x.poly.coeff (deg1Exp 0) • genVec1 0 +
        x.poly.coeff (deg1Exp 1) • genVec1 1 +
        x.poly.coeff (deg1Exp 2) • genVec1 2 +
        x.tail.coeff 0 • genVec1 3 := by
      have h1ne : ∀ a b : Fin 3, a ≠ b → Finsupp.single a (1 : ℕ) ≠ Finsupp.single b 1 :=
        fun a b hab h => hab (by
          have := congrFun (congrArg DFunLike.coe h) a
          rw [Finsupp.single_eq_same, Finsupp.single_eq_of_ne hab] at this
          omega)
      have h01 : Finsupp.single (0 : Fin 3) 1 ≠ Finsupp.single 1 1 := h1ne 0 1 (by decide)
      have h02 : Finsupp.single (0 : Fin 3) 1 ≠ Finsupp.single 2 1 := h1ne 0 2 (by decide)
      have h12 : Finsupp.single (1 : Fin 3) 1 ≠ Finsupp.single 2 1 := h1ne 1 2 (by decide)
      apply CounterRing.ext
      · rw [add_poly, add_poly, add_poly, qsmul_poly, qsmul_poly, qsmul_poly, qsmul_poly]
        dsimp only [genVec1]
        ext d
        simp only [MvPolynomial.coeff_add, MvPolynomial.coeff_smul, smul_eq_mul,
          MvPolynomial.coeff_zero, mul_zero, add_zero, MvPolynomial.coeff_X, deg1Exp]
        by_cases h0 : d = Finsupp.single 0 1
        · subst h0
          simp [h01.symm, h02.symm]
        · by_cases h1 : d = Finsupp.single 1 1
          · subst h1
            simp [h01, h12.symm]
          · by_cases h2 : d = Finsupp.single 2 1
            · subst h2
              simp [h02, h12]
            · have hzero : x.poly.coeff d = 0 := by
                by_contra hne
                have hdeg := hx.1 hne
                have hsumdeg : d 0 + d 1 + d 2 = 1 := by
                  simpa [Finsupp.weight_apply, Finsupp.sum_fintype, Fin.sum_univ_three, add_assoc] using hdeg
                have hcases : (d 0 = 1 ∧ d 1 = 0 ∧ d 2 = 0) ∨
                    (d 0 = 0 ∧ d 1 = 1 ∧ d 2 = 0) ∨
                    (d 0 = 0 ∧ d 1 = 0 ∧ d 2 = 1) := by omega
                rcases hcases with ⟨ha, hb, hc⟩ | ⟨ha, hb, hc⟩ | ⟨ha, hb, hc⟩
                · exact h0 (by ext j; fin_cases j <;> simp [ha, hb, hc])
                · exact h1 (by ext j; fin_cases j <;> simp [ha, hb, hc])
                · exact h2 (by ext j; fin_cases j <;> simp [ha, hb, hc])
              simp [hzero, Ne.symm h0, Ne.symm h1, Ne.symm h2]
      · rw [add_tail, add_tail, add_tail, qsmul_tail, qsmul_tail, qsmul_tail, qsmul_tail]
        dsimp only [genVec1]
        ext k
        simp only [Polynomial.coeff_add, Polynomial.coeff_smul, smul_eq_mul, Polynomial.coeff_zero,
          mul_zero, zero_add, Polynomial.coeff_one]
        rcases k with _ | k
        · simp
        · simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, mul_zero]
          by_contra hk
          exact absurd (hx.2 (k + 1) hk) (by omega)
    have hmem : (⟨x, hx⟩ : grade 1) =
        x.poly.coeff (deg1Exp 0) • b 0 + x.poly.coeff (deg1Exp 1) • b 1 +
        x.poly.coeff (deg1Exp 2) • b 2 + x.tail.coeff 0 • b 3 := by
      apply Subtype.ext
      simpa [b] using hsum
    rw [hmem]
    refine Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) ?_) ?_ <;>
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)
  let B := Module.Basis.mk hli hsp
  exact ⟨Module.Finite.of_basis B, by rw [Module.finrank_eq_card_basis B, Fintype.card_fin]⟩

private def deg2Exp (i : Fin 6) : Fin 3 →₀ ℕ :=
  match i with
  | 0 => Finsupp.single 0 2
  | 1 => Finsupp.single 0 1 + Finsupp.single 1 1
  | 2 => Finsupp.single 0 1 + Finsupp.single 2 1
  | 3 => Finsupp.single 1 2
  | 4 => Finsupp.single 1 1 + Finsupp.single 2 1
  | 5 => Finsupp.single 2 2

private lemma deg2Exp_sum (i : Fin 6) :
    deg2Exp i 0 + deg2Exp i 1 + deg2Exp i 2 = 2 := by
  fin_cases i <;> simp [deg2Exp]

private lemma deg2Exp_injective : Function.Injective deg2Exp := by
  intro i j h
  fin_cases i <;> fin_cases j
  all_goals first
    | rfl
    | (exfalso
       have hc0 := congrFun (congrArg DFunLike.coe h) 0
       have hc1 := congrFun (congrArg DFunLike.coe h) 1
       have hc2 := congrFun (congrArg DFunLike.coe h) 2
       simp [deg2Exp] at hc0 hc1 hc2
       try omega)

private def genVec2 (i : Fin 7) : CounterRing :=
  match i with
  | 0 => ⟨MvPolynomial.monomial (deg2Exp 0) 1, 0⟩
  | 1 => ⟨MvPolynomial.monomial (deg2Exp 1) 1, 0⟩
  | 2 => ⟨MvPolynomial.monomial (deg2Exp 2) 1, 0⟩
  | 3 => ⟨MvPolynomial.monomial (deg2Exp 3) 1, 0⟩
  | 4 => ⟨MvPolynomial.monomial (deg2Exp 4) 1, 0⟩
  | 5 => ⟨MvPolynomial.monomial (deg2Exp 5) 1, 0⟩
  | 6 => ⟨0, Polynomial.X⟩

private lemma isHomogeneous_monomial_two (e : Fin 3 →₀ ℕ) (he : e 0 + e 1 + e 2 = 2) :
    (MvPolynomial.monomial e (1 : ℚ)).IsHomogeneous 2 := by
  intro d hd
  rw [MvPolynomial.coeff_monomial] at hd
  split_ifs at hd with hed
  · subst hed
    simpa [Finsupp.weight_apply, Finsupp.sum_fintype, Fin.sum_univ_three, add_assoc] using he
  · exact absurd rfl hd

private lemma genVec2_mem (i : Fin 7) : genVec2 i ∈ grade 2 := by
  fin_cases i
  · exact ⟨isHomogeneous_monomial_two _ (deg2Exp_sum 0), by simp [genVec2]⟩
  · exact ⟨isHomogeneous_monomial_two _ (deg2Exp_sum 1), by simp [genVec2]⟩
  · exact ⟨isHomogeneous_monomial_two _ (deg2Exp_sum 2), by simp [genVec2]⟩
  · exact ⟨isHomogeneous_monomial_two _ (deg2Exp_sum 3), by simp [genVec2]⟩
  · exact ⟨isHomogeneous_monomial_two _ (deg2Exp_sum 4), by simp [genVec2]⟩
  · exact ⟨isHomogeneous_monomial_two _ (deg2Exp_sum 5), by simp [genVec2]⟩
  · refine ⟨MvPolynomial.isHomogeneous_zero _ _ _, fun k hk => ?_⟩
    dsimp only [genVec2] at hk
    rw [Polynomial.coeff_X] at hk
    split_ifs at hk with hk1
    · omega
    · exact absurd rfl hk

private lemma grade_two_finrank : Module.finrank ℚ (grade 2) = 7 := by
  let b : Fin 7 → grade 2 := fun i => ⟨genVec2 i, genVec2_mem i⟩
  have hli : LinearIndependent ℚ b := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    have hc' : (∑ j : Fin 7, c j • genVec2 j) = 0 := by
      have hsub := congrArg Subtype.val hc
      simpa using hsub
    have hpoly := congrArg CounterRing.poly hc'
    have htail := congrArg CounterRing.tail hc'
    have hpc : ∀ k : Fin 6, (∑ j : Fin 7, c j • genVec2 j).poly.coeff (deg2Exp k) = c k.castSucc := by
      intro k
      simp only [add_poly, qsmul_poly, Fin.sum_univ_seven, genVec2, MvPolynomial.coeff_add,
        MvPolynomial.coeff_smul, smul_eq_mul, MvPolynomial.coeff_zero, mul_zero, add_zero,
        MvPolynomial.coeff_monomial]
      fin_cases k <;> simp [deg2Exp_injective.eq_iff]
    fin_cases i
    · simpa using (hpc 0).symm.trans (congrArg (MvPolynomial.coeff (deg2Exp 0)) hpoly)
    · simpa using (hpc 1).symm.trans (congrArg (MvPolynomial.coeff (deg2Exp 1)) hpoly)
    · simpa using (hpc 2).symm.trans (congrArg (MvPolynomial.coeff (deg2Exp 2)) hpoly)
    · simpa using (hpc 3).symm.trans (congrArg (MvPolynomial.coeff (deg2Exp 3)) hpoly)
    · simpa using (hpc 4).symm.trans (congrArg (MvPolynomial.coeff (deg2Exp 4)) hpoly)
    · simpa using (hpc 5).symm.trans (congrArg (MvPolynomial.coeff (deg2Exp 5)) hpoly)
    · simp only [zero_tail, Fin.sum_univ_seven, add_tail, qsmul_tail, genVec2,
        smul_zero, zero_add] at htail
      have h := congrArg (fun q : Polynomial ℚ => q.coeff 1) htail
      simpa using h
  have hsp : ⊤ ≤ Submodule.span ℚ (Set.range b) := by
    intro ⟨x, hx⟩ _
    have hsum_poly : ∀ (s : Finset (Fin 6)) (f : Fin 6 → CounterRing),
        (∑ k ∈ s, f k).poly = ∑ k ∈ s, (f k).poly := by
      intro s f
      induction s using Finset.induction with
      | empty => simp
      | insert a s has ih => rw [Finset.sum_insert has, Finset.sum_insert has, add_poly, ih]
    have hsum_tail : ∀ (s : Finset (Fin 6)) (f : Fin 6 → CounterRing),
        (∑ k ∈ s, f k).tail = ∑ k ∈ s, (f k).tail := by
      intro s f
      induction s using Finset.induction with
      | empty => simp
      | insert a s has ih => rw [Finset.sum_insert has, Finset.sum_insert has, add_tail, ih]
    have hgp : ∀ j : Fin 6, (genVec2 j.castSucc).poly = MvPolynomial.monomial (deg2Exp j) 1 :=
      fun j => by fin_cases j <;> rfl
    have hgt : ∀ j : Fin 6, (genVec2 j.castSucc).tail = 0 :=
      fun j => by fin_cases j <;> rfl
    have hsum : x = (∑ k : Fin 6, x.poly.coeff (deg2Exp k) • genVec2 k.castSucc) +
        x.tail.coeff 1 • genVec2 6 := by
      apply CounterRing.ext
      · rw [add_poly, hsum_poly]
        simp_rw [qsmul_poly, hgp]
        dsimp only [genVec2]
        ext d
        simp only [MvPolynomial.coeff_add, MvPolynomial.coeff_sum, MvPolynomial.coeff_smul,
          smul_eq_mul, MvPolynomial.coeff_zero, mul_zero, add_zero, MvPolynomial.coeff_monomial]
        by_cases hmem : ∃ k : Fin 6, deg2Exp k = d
        · obtain ⟨k, rfl⟩ := hmem
          rw [Finset.sum_eq_single k]
          · simp
          · intro j _ hjk
            rw [if_neg (fun h => hjk (deg2Exp_injective h)), mul_zero]
          · intro hk; exact absurd (Finset.mem_univ k) hk
        · push Not at hmem
          have hzero : x.poly.coeff d = 0 := by
            by_contra hne
            have hdeg := hx.1 hne
            have hsumdeg : d 0 + d 1 + d 2 = 2 := by
              simpa [Finsupp.weight_apply, Finsupp.sum_fintype, Fin.sum_univ_three, add_assoc] using hdeg
            have hcases : (d 0 = 2 ∧ d 1 = 0 ∧ d 2 = 0) ∨
                (d 0 = 1 ∧ d 1 = 1 ∧ d 2 = 0) ∨
                (d 0 = 1 ∧ d 1 = 0 ∧ d 2 = 1) ∨
                (d 0 = 0 ∧ d 1 = 2 ∧ d 2 = 0) ∨
                (d 0 = 0 ∧ d 1 = 1 ∧ d 2 = 1) ∨
                (d 0 = 0 ∧ d 1 = 0 ∧ d 2 = 2) := by omega
            rcases hcases with ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ |
                ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩
            · exact hmem 0 (by ext j; fin_cases j <;> simp [deg2Exp, h0, h1, h2])
            · exact hmem 1 (by ext j; fin_cases j <;> simp [deg2Exp, h0, h1, h2])
            · exact hmem 2 (by ext j; fin_cases j <;> simp [deg2Exp, h0, h1, h2])
            · exact hmem 3 (by ext j; fin_cases j <;> simp [deg2Exp, h0, h1, h2])
            · exact hmem 4 (by ext j; fin_cases j <;> simp [deg2Exp, h0, h1, h2])
            · exact hmem 5 (by ext j; fin_cases j <;> simp [deg2Exp, h0, h1, h2])
          rw [hzero, Finset.sum_eq_zero]
          intro j _
          rw [if_neg (hmem j), mul_zero]
      · rw [add_tail, hsum_tail]
        simp_rw [qsmul_tail, hgt]
        dsimp only [genVec2]
        ext k
        simp only [Polynomial.coeff_add, Polynomial.finsetSum_coeff, Polynomial.coeff_smul,
          smul_eq_mul, Polynomial.coeff_zero, mul_zero, Finset.sum_const_zero, zero_add,
          Polynomial.coeff_X]
        by_cases hk : k = 1
        · subst hk; simp
        · rw [if_neg (Ne.symm hk), mul_zero]
          by_contra hne
          exact hk (by have := hx.2 k hne; omega)
    have hmem : (⟨x, hx⟩ : grade 2) =
        (∑ k : Fin 6, x.poly.coeff (deg2Exp k) • b k.castSucc) + x.tail.coeff 1 • b 6 := by
      apply Subtype.ext
      simpa [b] using hsum
    rw [hmem]
    refine Submodule.add_mem _ (Submodule.sum_mem _ fun k _ => ?_) ?_ <;>
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)
  let B := Module.Basis.mk hli hsp
  rw [Module.finrank_eq_card_basis B, Fintype.card_fin]

private lemma adjoin_grade_one_eq_top :
    Algebra.adjoin ℚ (grade 1 : Set CounterRing) = ⊤ := by
  rw [eq_top_iff]
  intro x _
  let S := Algebra.adjoin ℚ (grade 1 : Set CounterRing)
  have hpoly : ∀ p : MvPolynomial (Fin 3) ℚ, (⟨p, 0⟩ : CounterRing) ∈ S := by
    intro p
    induction p using MvPolynomial.induction_on with
    | C c =>
      change algebraMap ℚ CounterRing c ∈ S
      exact S.algebraMap_mem c
    | add p q hp hq =>
      have : (⟨p + q, 0⟩ : CounterRing) = ⟨p, 0⟩ + ⟨q, 0⟩ := by apply CounterRing.ext <;> simp
      rw [this]
      exact S.add_mem hp hq
    | mul_X p i hp =>
      have hi : (⟨MvPolynomial.X i, 0⟩ : CounterRing) ∈ S := by
        apply Algebra.subset_adjoin
        fin_cases i
        · exact genVec1_mem 0
        · exact genVec1_mem 1
        · exact genVec1_mem 2
      have hmul : (⟨p * MvPolynomial.X i, 0⟩ : CounterRing) = ⟨p, 0⟩ * ⟨MvPolynomial.X i, 0⟩ := by
        apply CounterRing.ext <;> simp
      rw [hmul]
      exact S.mul_mem hp hi
  have hpowX0 : ∀ k : ℕ, (genVec1 0) ^ k = ⟨(MvPolynomial.X 0) ^ k, 0⟩ := by
    intro k
    induction k with
    | zero => apply CounterRing.ext <;> simp
    | succ k ih =>
      rw [pow_succ, pow_succ, ih]
      apply CounterRing.ext <;> simp [genVec1]
  have htail : ∀ q : Polynomial ℚ, (⟨0, q⟩ : CounterRing) ∈ S := by
    intro q
    induction q using Polynomial.induction_on' with
    | add p q hp hq =>
      have : (⟨0, p + q⟩ : CounterRing) = ⟨0, p⟩ + ⟨0, q⟩ := by apply CounterRing.ext <;> simp
      rw [this]
      exact S.add_mem hp hq
    | monomial n a =>
      have hx0 : genVec1 0 ∈ S := Algebra.subset_adjoin (genVec1_mem 0)
      have hu : genVec1 3 ∈ S := Algebra.subset_adjoin (genVec1_mem 3)
      have hterm : (⟨0, Polynomial.monomial n a⟩ : CounterRing) =
          a • ((genVec1 0) ^ n * genVec1 3) := by
        rw [hpowX0 n]
        apply CounterRing.ext
        · simp [genVec1]
        · rw [qsmul_tail, mul_tail]
          dsimp only [genVec1]
          rw [map_pow, proj_X_zero]
          simp [Polynomial.smul_eq_C_mul, Polynomial.C_mul_X_pow_eq_monomial]
      rw [hterm]
      exact S.smul_mem (S.mul_mem (S.pow_mem hx0 n) hu) a
  have hx : x = ⟨x.poly, 0⟩ + ⟨0, x.tail⟩ := by apply CounterRing.ext <;> simp
  rw [hx]
  exact S.add_mem (hpoly x.poly) (htail x.tail)

private lemma genVec1_zero_mem_nonZeroDivisors : genVec1 0 ∈ nonZeroDivisors CounterRing := by
  rw [mem_nonZeroDivisors_iff]
  refine ⟨fun y hy => ?_, fun y hy => ?_⟩
  · have hp : MvPolynomial.X 0 * y.poly = 0 := congrArg CounterRing.poly hy
    have ht : Polynomial.X * y.tail + proj y.poly * 0 = 0 := by
      simpa [genVec1, proj_X_zero] using congrArg CounterRing.tail hy
    rw [mul_zero, add_zero] at ht
    apply CounterRing.ext
    · exact (mul_eq_zero.mp hp).resolve_left (MvPolynomial.X_ne_zero 0)
    · exact (mul_eq_zero.mp ht).resolve_left Polynomial.X_ne_zero
  · rw [mul_comm] at hy
    have hp : MvPolynomial.X 0 * y.poly = 0 := congrArg CounterRing.poly hy
    have ht : Polynomial.X * y.tail + proj y.poly * 0 = 0 := by
      simpa [genVec1, proj_X_zero] using congrArg CounterRing.tail hy
    rw [mul_zero, add_zero] at ht
    apply CounterRing.ext
    · exact (mul_eq_zero.mp hp).resolve_left (MvPolynomial.X_ne_zero 0)
    · exact (mul_eq_zero.mp ht).resolve_left Polynomial.X_ne_zero

end

end OMA.P_mo_132005

/-- Disproves `OMA.S_mo_132005.main` using the standard graded `ℚ`-algebra
`ℚ[t, y, z, u] / (u*y, u*z, u^2)` with `a = 2` and `V = ℚ · (t * u)`. -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_132005.main) := by
  intro hmain
  have h1 := OMA.P_mo_132005.grade_one_finrank
  have : Module.Finite ℚ (OMA.P_mo_132005.grade 1) := h1.1
  let v0 : OMA.P_mo_132005.CounterRing := OMA.P_mo_132005.genVec2 6
  have hv0_mem : v0 ∈ OMA.P_mo_132005.grade 2 := OMA.P_mo_132005.genVec2_mem 6
  have hv0_ne : v0 ≠ 0 := by
    intro h
    have := congrArg OMA.P_mo_132005.CounterRing.tail h
    simp [v0, OMA.P_mo_132005.genVec2] at this
  let V : Submodule ℚ OMA.P_mo_132005.CounterRing := Submodule.span ℚ {v0}
  have hVle : V ≤ OMA.P_mo_132005.grade 2 :=
    Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hv0_mem)
  have hVrank : Module.finrank ℚ V = 1 := finrank_span_singleton hv0_ne
  have hdim : Module.finrank ℚ V + Module.finrank ℚ (OMA.P_mo_132005.grade 1) <
      Module.finrank ℚ (OMA.P_mo_132005.grade 2) := by
    rw [hVrank, h1.2, OMA.P_mo_132005.grade_two_finrank]
    omega
  obtain ⟨x, hx1, hxnzd, hxavoid⟩ :=
    hmain ℚ OMA.P_mo_132005.CounterRing OMA.P_mo_132005.grade
      OMA.P_mo_132005.grade_zero_eq_range h1.1 OMA.P_mo_132005.adjoin_grade_one_eq_top
      ⟨OMA.P_mo_132005.genVec1 0, OMA.P_mo_132005.genVec1_mem 0,
        OMA.P_mo_132005.genVec1_zero_mem_nonZeroDivisors⟩
      2 (le_refl 2) V hVle hdim
  let u : OMA.P_mo_132005.CounterRing := OMA.P_mo_132005.genVec1 3
  have hu1 : u ∈ OMA.P_mo_132005.grade 1 := OMA.P_mo_132005.genVec1_mem 3
  have hu_ne : u ≠ 0 := by
    intro h
    have := congrArg OMA.P_mo_132005.CounterRing.tail h
    simp [u, OMA.P_mo_132005.genVec1] at this
  have hproj_deg : ∀ m, (OMA.P_mo_132005.proj x.poly).coeff m ≠ 0 → m = 1 :=
    fun _ hm => OMA.P_mo_132005.proj_coeff_eq_zero_of_isHomogeneous hx1.1 hm
  let c₀ : ℚ := (OMA.P_mo_132005.proj x.poly).coeff 1
  have hproj_eq : OMA.P_mo_132005.proj x.poly = c₀ • Polynomial.X := by
    ext m
    rw [Polynomial.coeff_smul, smul_eq_mul, Polynomial.coeff_X]
    by_cases hm : m = 1
    · subst hm; simp [c₀]
    · rw [if_neg (Ne.symm hm), mul_zero]
      by_contra hne
      exact hm (hproj_deg m hne)
  have hmul_eq : x * u = c₀ • v0 := by
    apply OMA.P_mo_132005.CounterRing.ext
    · simp [u, OMA.P_mo_132005.genVec1, v0, OMA.P_mo_132005.genVec2]
    · simp [u, OMA.P_mo_132005.genVec1, v0, OMA.P_mo_132005.genVec2, hproj_eq]
  have hc0 : c₀ ≠ 0 := by
    intro hzero
    have hxu0 : x * u = 0 := by rw [hmul_eq, hzero, zero_smul]
    exact hu_ne ((mem_nonZeroDivisors_iff.mp hxnzd).1 u hxu0)
  have hmemV : x * u ∈ V := by
    rw [hmul_eq]
    exact Submodule.smul_mem V c₀ (Submodule.subset_span (Set.mem_singleton v0))
  have hxu0 : x * u = 0 := hxavoid u hu1 hmemV
  rw [hmul_eq, smul_eq_zero] at hxu0
  exact hxu0.elim hc0 hv0_ne
