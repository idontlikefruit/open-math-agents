import OMAStatements.S_mo_208017
import Mathlib

open scoped DirectSum
open OMA.S_mo_208017

def Qd (d : ℤ) (x : ⨁ i, Level11Form i) : Prop := ∀ j, d < j → x j = 0

lemma Qd_mono {a b : ℤ} {x : ⨁ i, Level11Form i} (hab : a ≤ b) (h : Qd a x) : Qd b x :=
  fun j hj => h j (lt_of_le_of_lt hab hj)

lemma Qd_add {a : ℤ} {x y : ⨁ i, Level11Form i} (hx : Qd a x) (hy : Qd a y) : Qd a (x + y) := by
  intro j hj
  rw [DirectSum.add_apply, hx j hj, hy j hj, add_zero]

lemma Qd_zero (a : ℤ) : Qd a (0 : ⨁ i, Level11Form i) := by
  intro j _; rfl

lemma Qd_of {a k : ℤ} (f : Level11Form k) (hk : k ≤ a) :
    Qd a (DirectSum.of Level11Form k f) := by
  intro j hj
  exact DirectSum.of_eq_of_ne _ _ _ (by omega)

lemma Qd_sum {ι : Type*} (s : Finset ι) (a : ℤ) (f : ι → ⨁ i, Level11Form i)
    (h : ∀ i ∈ s, Qd a (f i)) : Qd a (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Qd_zero a
  | insert x s hx ih =>
    rw [Finset.sum_insert hx]
    exact Qd_add (h x (Finset.mem_insert_self _ _))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

lemma Qd_mul {a b : ℤ} {x y : ⨁ i, Level11Form i} (hx : Qd a x) (hy : Qd b y) :
    Qd (a + b) (x * y) := by
  classical
  rw [DirectSum.mul_eq_sum_support_ghas_mul]
  apply Qd_sum
  intro ij hij
  rw [Finset.mem_product, DFinsupp.mem_support_iff, DFinsupp.mem_support_iff] at hij
  apply Qd_of
  have h1 : ij.1 ≤ a := by
    by_contra h; exact hij.1 (hx _ (by omega))
  have h2 : ij.2 ≤ b := by
    by_contra h; exact hij.2 (hy _ (by omega))
  omega

lemma Qd_one : Qd 0 (1 : ⨁ i, Level11Form i) := by
  rw [DirectSum.one_def]
  exact Qd_of _ le_rfl

lemma Qd_pow {x : ⨁ i, Level11Form i} {a : ℤ} (hx : Qd a x) (n : ℕ) : Qd (n * a) (x ^ n) := by
  induction n with
  | zero => simpa using Qd_one
  | succ n ih =>
    rw [pow_succ]
    have := Qd_mul ih hx
    convert this using 1
    push_cast; ring

lemma Qd_prod {ι : Type*} (s : Finset ι) (a : ι → ℤ) (f : ι → ⨁ i, Level11Form i)
    (h : ∀ i ∈ s, Qd (a i) (f i)) : Qd (∑ i ∈ s, a i) (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Qd_one
  | insert x s hx ih =>
    rw [Finset.prod_insert hx, Finset.sum_insert hx]
    exact Qd_mul (h x (Finset.mem_insert_self _ _))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem OMA.solution : type_of% @OMA.S_mo_208017.main := by
  intro φ C P hC hP hEq
  set φ' : Fin 2 → ⨁ i, Level11Form i := fun i => DirectSum.of Level11Form 2 (φ i) with hφ'
  have hQ : Qd 4 (MvPolynomial.aeval φ' P) := by
    conv => arg 2; rw [MvPolynomial.as_sum P]
    rw [map_sum]
    apply Qd_sum
    intro m hm
    rw [MvPolynomial.aeval_monomial, DirectSum.algebraMap_apply]
    have hdeg := MvPolynomial.le_totalDegree hm
    rw [hP] at hdeg
    have h1 : Qd (∑ i ∈ m.support, ((m i : ℕ) : ℤ) * 2) (m.prod fun i k => φ' i ^ k) := by
      unfold Finsupp.prod
      apply Qd_prod
      intro i _
      exact Qd_pow (Qd_of (φ i) le_rfl) (m i)
    have h2 := Qd_mul (Qd_of (k := 0) (a := 0) (DirectSum.GAlgebra.toFun (A := Level11Form)
      (MvPolynomial.coeff m P)) le_rfl) h1
    apply Qd_mono _ h2
    have : (∑ i ∈ m.support, ((m i : ℕ) : ℤ) * 2) = ((m.sum fun _ e => e : ℕ) : ℤ) * 2 := by
      unfold Finsupp.sum
      push_cast
      rw [Finset.sum_mul]
    rw [this]
    omega
  have hL := congrArg (fun x : ⨁ i, Level11Form i => x (((2 : ℕ) : ℤ) * 4)) hEq
  simp only at hL
  rw [ModularForm.directSum_of_pow, DirectSum.of_eq_same, hQ _ (by norm_num)] at hL
  apply hC
  ext z
  have := congrArg (fun f => f z) hL
  simp only [ModularForm.coe_pow, Pi.pow_apply] at this
  simpa using this
