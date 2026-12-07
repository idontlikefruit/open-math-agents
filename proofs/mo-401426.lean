import OMAStatements.S_mo_401426
import Mathlib

open Polynomial OMA.S_mo_401426

theorem OMA.coeffD (n : ℕ) (x : Fin n → ℝ) (i : ℕ) (hi : i < n) :
      (deletedProductSum x).coeff i =
        (i + 1 : ℝ) * (-1) ^ (n - (i + 1)) * elementarySum x (n - (i + 1)) := by
  have hD : deletedProductSum x = derivative (∏ j, (X - C (x j))) := by
    rw [derivative_prod_finset]; simp [deletedProductSum]
  have hP : (∏ j, (X - C (x j))) = ((Finset.univ.val.map x).map (fun t => X - C t)).prod := by
    rw [Finset.prod_eq_multiset_prod, Multiset.map_map]; rfl
  have hc : Multiset.card (Finset.univ.val.map x) = n := by simp
  rw [hD, coeff_derivative, hP, Multiset.prod_X_sub_C_coeff _ (by omega), hc, elementarySum,
    MvPolynomial.aeval_esymm_eq_multiset_esymm]
  push_cast; ring

theorem OMA.newton (n : ℕ) (x : Fin n → ℝ) (k : ℕ) :
      (k : ℝ) * elementarySum x k =
        (-1 : ℝ) ^ (k + 1) * ∑ a ∈ (Finset.HasAntidiagonal.antidiagonal k).filter (fun a => a.1 < k),
          (-1 : ℝ) ^ a.1 * elementarySum x a.1 * powerSum x a.2 := by
  have h := congrArg (MvPolynomial.aeval x) (MvPolynomial.mul_esymm_eq_sum (Fin n) ℝ k)
  simp only [map_mul, map_sum, map_pow, map_neg, map_one, map_natCast] at h
  simpa [elementarySum, powerSum, MvPolynomial.psum] using h

theorem OMA.part3 (n : ℕ) (x : Fin n → ℝ) : (∀ i : ℕ, i + 2 < n →
      let c := (deletedProductSum x).coeff
      let e := elementarySum x
      let k := n - (i + 3)
      (0 ≤ c (i + 1) ^ 2 - 4 * c i * c (i + 2)) ↔
        4 * (i + 1 : ℝ) * (i + 3 : ℝ) * e (k + 2) * e k ≤
          (i + 2 : ℝ) ^ 2 * e (k + 1) ^ 2) := by
  intro i hi
  simp only
  rw [OMA.coeffD n x i (by omega), OMA.coeffD n x (i+1) (by omega), OMA.coeffD n x (i+2) (by omega)]
  obtain ⟨k, hk⟩ : ∃ k, n = i + 3 + k := ⟨n - (i+3), by omega⟩
  subst hk
  have h1 : i + 3 + k - (i + 1) = k + 2 := by omega
  have h2 : i + 3 + k - (i + 1 + 1) = k + 1 := by omega
  have h3 : i + 3 + k - (i + 2 + 1) = k := by omega
  have h4 : i + 3 + k - (i + 3) = k := by omega
  simp only [h1, h2, h3, h4]
  push_cast
  have hsq : ((-1:ℝ)^k)^2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
  have key : ((↑i + 1 + 1:ℝ) * (-1) ^ (k + 1) * elementarySum x (k + 1)) ^ 2 -
        4 * ((↑i + 1) * (-1) ^ (k + 2) * elementarySum x (k + 2)) * ((↑i + 2 + 1) * (-1) ^ k * elementarySum x k)
      = (↑i + 2) ^ 2 * elementarySum x (k + 1) ^ 2 - 4 * (↑i + 1) * (↑i + 3) * elementarySum x (k + 2) * elementarySum x k := by
    rw [pow_succ, pow_succ, pow_succ]
    linear_combination ((↑i + 2:ℝ) ^ 2 * elementarySum x (k + 1) ^ 2 - 4 * (↑i + 1) * (↑i + 3) * elementarySum x (k + 2) * elementarySum x k) * hsq
  rw [key, sub_nonneg]

theorem OMA.solution : type_of% @OMA.S_mo_401426.main := by
  intro n x _
  exact ⟨fun i hi => OMA.coeffD n x i hi, fun k _ => OMA.newton n x k, OMA.part3 n x⟩
