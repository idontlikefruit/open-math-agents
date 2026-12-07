import OMAStatements.S_mo_124897
import Mathlib

/-!
Disproof using `A = Polynomial ℂ` and the locally nilpotent derivation `D = derivative`:
for the graded subalgebra `S 0 = ker D`, `S 1 = ker D`, `S (i + 2) = ker D^{i + 3}`,
any `D`-invariant subalgebra `B` realizing `S 2` contains `X^2 - r` with `r ∈ ker D^2`,
forcing `D(X^2 - r) ∈ B ∩ ker D^2 ⊆ S 1 = ker D` and hence `2 = D^2(X^2) = 0`.
-/

open OMA.S_mo_124897

private noncomputable def derivD : Derivation ℂ (Polynomial ℂ) (Polynomial ℂ) where
  toFun := Polynomial.derivative
  map_add' x y := Polynomial.derivative_add
  map_smul' c p := by simp
  map_one_eq_zero' := Polynomial.derivative_one
  leibniz' a b := by
    simp [Polynomial.derivative_mul, smul_eq_mul]
    ring

private lemma derivD_iterate (k : ℕ) (p : Polynomial ℂ) :
    (⇑derivD)^[k] p = Polynomial.derivative^[k] p := by
  induction k generalizing p with
  | zero => rfl
  | succ k ih =>
    simp only [Function.iterate_succ_apply']
    exact congrArg Polynomial.derivative (ih p)

private lemma der_pow_apply {A : Type} [CommRing A] [Algebra ℂ A] (D : Derivation ℂ A A)
    (k : ℕ) (x : A) :
    ((D : A →ₗ[ℂ] A) ^ k) x = (⇑D)^[k] x := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ']
    change D (((D : A →ₗ[ℂ] A) ^ k) x) = (⇑D)^[k + 1] x
    rw [ih, Function.iterate_succ_apply']

private lemma mem_filt_iff {A : Type} [CommRing A] [Algebra ℂ A] (D : Derivation ℂ A A)
    {i : ℕ} {x : A} : x ∈ filt D i ↔ (⇑D)^[i + 1] x = 0 := by
  simp only [filt, LinearMap.mem_ker, der_pow_apply]

private lemma finiteType_poly_complex : Algebra.FiniteType ℂ (Polynomial ℂ) := by
  let s : Finset (Polynomial ℂ) := {Polynomial.X}
  have hmem : ∀ p : Polynomial ℂ, p ∈ Algebra.adjoin ℂ (s : Set (Polynomial ℂ)) := by
    intro p
    induction p using Polynomial.induction_on' with
    | add p q hp hq => exact Subalgebra.add_mem _ hp hq
    | monomial n c =>
      have hX : Polynomial.X ∈ Algebra.adjoin ℂ (s : Set (Polynomial ℂ)) :=
        Algebra.subset_adjoin (Finset.mem_coe.mpr (Finset.mem_singleton_self _))
      have hXn : Polynomial.X ^ n ∈ Algebra.adjoin ℂ (s : Set (Polynomial ℂ)) :=
        Subalgebra.pow_mem _ hX n
      rw [← Polynomial.C_mul_X_pow_eq_monomial, ← Polynomial.smul_eq_C_mul]
      exact Subalgebra.smul_mem _ hXn c
  exact ⟨⟨s, eq_top_iff.mpr fun p _ => hmem p⟩⟩

private lemma filt_mono {A : Type} [CommRing A] [Algebra ℂ A] (D : Derivation ℂ A A)
    {i j : ℕ} (hij : i ≤ j) : filt D i ≤ filt D j := by
  intro x hx
  rw [mem_filt_iff] at hx ⊢
  induction hij with
  | refl => exact hx
  | @step m _ ih =>
    rw [Function.iterate_succ_apply', ih, map_zero]

private lemma filt_mul {A : Type} [CommRing A] [Algebra ℂ A] (D : Derivation ℂ A A) :
    ∀ n i j : ℕ, i + j = n → ∀ a b : A, a ∈ filt D i → b ∈ filt D j → a * b ∈ filt D (i + j) := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro i j hij a b ha hb
    cases i with
    | zero =>
      have hDa : D a = 0 := by simpa [mem_filt_iff] using ha
      have hiter : ∀ k : ℕ, (⇑D)^[k] (a * b) = a * (⇑D)^[k] b := by
        intro k
        induction k with
        | zero => rfl
        | succ k ihk =>
          rw [Function.iterate_succ_apply', ihk, D.leibniz, hDa, smul_zero, add_zero, smul_eq_mul]
          rw [Function.iterate_succ_apply']
      rw [mem_filt_iff] at hb ⊢
      rw [zero_add, hiter (j + 1), hb, mul_zero]
    | succ i' =>
      cases j with
      | zero =>
        have hDb : D b = 0 := by simpa [mem_filt_iff] using hb
        have hiter : ∀ k : ℕ, (⇑D)^[k] (a * b) = (⇑D)^[k] a * b := by
          intro k
          induction k with
          | zero => rfl
          | succ k ihk =>
            rw [Function.iterate_succ_apply', ihk, D.leibniz, hDb, smul_zero, zero_add,
              smul_eq_mul, mul_comm]
            rw [Function.iterate_succ_apply']
        rw [mem_filt_iff] at ha ⊢
        rw [add_zero, hiter (i' + 2), ha, zero_mul]
      | succ j' =>
        have hDa : D a ∈ filt D i' := by
          rw [mem_filt_iff] at ha ⊢
          rwa [Function.iterate_succ_apply] at ha
        have hDb : D b ∈ filt D j' := by
          rw [mem_filt_iff] at hb ⊢
          rwa [Function.iterate_succ_apply] at hb
        have h1 : a * D b ∈ filt D ((i' + 1) + j') :=
          ih ((i' + 1) + j') (by omega) (i' + 1) j' rfl a (D b) ha hDb
        have h2 : D a * b ∈ filt D (i' + (j' + 1)) :=
          ih (i' + (j' + 1)) (by omega) i' (j' + 1) rfl (D a) b hDa hb
        have hidx1 : (i' + 1) + j' = i' + j' + 1 := by omega
        have hidx2 : i' + (j' + 1) = i' + j' + 1 := by omega
        rw [hidx1] at h1
        rw [hidx2] at h2
        have hsum : D (a * b) ∈ filt D (i' + j' + 1) := by
          have hleib : D (a * b) = a * D b + D a * b := by
            rw [D.leibniz, smul_eq_mul, smul_eq_mul, mul_comm b (D a)]
          rw [hleib]
          exact Submodule.add_mem _ h1 h2
        rw [mem_filt_iff] at hsum ⊢
        have hidx3 : (i' + 1) + (j' + 1) + 1 = (i' + j' + 1 + 1) + 1 := by omega
        rw [hidx3, Function.iterate_succ_apply]
        exact hsum

private lemma der_mem_filt {A : Type} [CommRing A] [Algebra ℂ A] (D : Derivation ℂ A A)
    {i : ℕ} {x : A} (hx : x ∈ filt D (i + 1)) : D x ∈ filt D i := by
  rw [mem_filt_iff] at hx ⊢
  rwa [Function.iterate_succ_apply] at hx

private lemma der_pow_two_of_ker {A : Type} [CommRing A] [Algebra ℂ A] (D : Derivation ℂ A A)
    {x : A} (hx : D x ∈ filt D 0) : (⇑D)^[2] x = 0 := by
  rw [mem_filt_iff] at hx
  simpa [Function.iterate_succ_apply] using hx

private lemma der_pow_two_of_filt1 {A : Type} [CommRing A] [Algebra ℂ A] (D : Derivation ℂ A A)
    {x : A} (hx : x ∈ filt D 1) : (⇑D)^[2] x = 0 := by
  rwa [mem_filt_iff] at hx

private lemma der_iterate_two_add {A : Type} [CommRing A] [Algebra ℂ A] (D : Derivation ℂ A A)
    (x y : A) (hx : (⇑D)^[2] x = 0) (hy : (⇑D)^[2] y = 0) : (⇑D)^[2] (x + y) = 0 := by
  change D (D (x + y)) = 0
  rw [map_add, map_add]
  have hx' : D (D x) = 0 := hx
  have hy' : D (D y) = 0 := hy
  rw [hx', hy', add_zero]

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_124897.main) := by
  intro hmain
  have hln : IsLocallyNilpotentDer derivD := by
    intro f
    refine ⟨f.natDegree + 1, ?_⟩
    rw [derivD_iterate]
    exact Polynomial.iterate_derivative_eq_zero (Nat.lt_succ_self f.natDegree)
  let S : ℕ → Submodule ℂ (Polynomial ℂ) := fun i =>
    if i = 1 then filt derivD 0 else filt derivD i
  have hS : IsGradedSubalgebra derivD S := by
    refine ⟨?_, ?_, ?_⟩
    · intro i
      rcases i with _ | _ | k
      · simp [S, filtPrev]
      · simp [S, filtPrev, filt_mono derivD (Nat.zero_le 1)]
      · simp [S, filtPrev, filt_mono derivD (Nat.le_succ (k + 1))]
    · simp [S, mem_filt_iff]
    · intro i j a b ha hb
      by_cases hij : i + j = 1
      · have hij_cases : (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) := by omega
        rcases hij_cases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · have ha0 : a ∈ filt derivD 0 := by simpa [S] using ha
          have hb0 : b ∈ filt derivD 0 := by simpa [S] using hb
          simpa [S] using filt_mul derivD 0 0 0 rfl a b ha0 hb0
        · have ha0 : a ∈ filt derivD 0 := by simpa [S] using ha
          have hb0 : b ∈ filt derivD 0 := by simpa [S] using hb
          simpa [S] using filt_mul derivD 0 0 0 rfl a b ha0 hb0
      · have ha' : a ∈ filt derivD i := by
          by_cases hi : i = 1
          · subst hi; exact filt_mono derivD (Nat.zero_le 1) (by simpa [S] using ha)
          · simpa [S, hi] using ha
        have hb' : b ∈ filt derivD j := by
          by_cases hj : j = 1
          · subst hj; exact filt_mono derivD (Nat.zero_le 1) (by simpa [S] using hb)
          · simpa [S, hj] using hb
        simpa [S, hij] using filt_mul derivD (i + j) i j rfl a b ha' hb'
  obtain ⟨B, hBinv, hgr⟩ :=
    @hmain (Polynomial ℂ) _ _ finiteType_poly_complex _ derivD hln S hS
  have hX2_d1 : Polynomial.derivative ((Polynomial.X : Polynomial ℂ) ^ 2) =
      Polynomial.X + Polynomial.X := by
    rw [sq, Polynomial.derivative_mul, Polynomial.derivative_X, mul_one, one_mul]
  have hX2_d2 : Polynomial.derivative (Polynomial.X + Polynomial.X : Polynomial ℂ) = 2 := by
    rw [Polynomial.derivative_add, Polynomial.derivative_X, one_add_one_eq_two]
  have hX2_d3 : Polynomial.derivative (2 : Polynomial ℂ) = 0 := by
    rw [← one_add_one_eq_two, Polynomial.derivative_add, Polynomial.derivative_one, add_zero]
  have hX2_mem : (Polynomial.X : Polynomial ℂ) ^ 2 ∈ filt derivD 2 := by
    rw [mem_filt_iff, derivD_iterate]
    change Polynomial.derivative (Polynomial.derivative (Polynomial.derivative
      ((Polynomial.X : Polynomial ℂ) ^ 2))) = 0
    rw [hX2_d1, hX2_d2, hX2_d3]
  have hgr2 : (Polynomial.X : Polynomial ℂ) ^ 2 ∈ grOf derivD B 2 := by
    rw [hgr 2]
    simpa [S] using hX2_mem
  rw [grOf, filtPrev, Submodule.mem_sup] at hgr2
  rcases hgr2 with ⟨y, hy, r, hr, hyr⟩
  rcases hy with ⟨hyB, hy2⟩
  change y ∈ filt derivD 2 at hy2
  change r ∈ filt derivD 1 at hr
  have hDyB : derivD y ∈ B := hBinv y hyB
  have hDy1 : derivD y ∈ filt derivD 1 := der_mem_filt derivD hy2
  have hDy_gr1 : derivD y ∈ grOf derivD B 1 :=
    Submodule.mem_sup_left ⟨hDyB, hDy1⟩
  rw [hgr 1] at hDy_gr1
  have hDy0 : derivD y ∈ filt derivD 0 := by simpa [S] using hDy_gr1
  have hD2y : (⇑derivD)^[2] y = 0 := der_pow_two_of_ker derivD hDy0
  have hD2r : (⇑derivD)^[2] r = 0 := der_pow_two_of_filt1 derivD hr
  have hD2X2 : (⇑derivD)^[2] ((Polynomial.X : Polynomial ℂ) ^ 2) = 0 := by
    rw [← hyr]
    exact der_iterate_two_add derivD y r hD2y hD2r
  rw [derivD_iterate] at hD2X2
  change Polynomial.derivative (Polynomial.derivative ((Polynomial.X : Polynomial ℂ) ^ 2)) = 0
    at hD2X2
  rw [hX2_d1, hX2_d2] at hD2X2
  exact two_ne_zero hD2X2
