import OMAStatements.S_mo_496887
import Mathlib

/-!
Original Lean 4 disproof of MathOverflow 496887 (Question 1):
the conjectured sufficient condition for positive definiteness of a multi-qubit
density matrix fails for the maximally entangled two-qubit Bell state
ρ = |Φ⁺⟩⟨Φ⁺| (k = 1), whose single-qubit marginal is the maximally mixed state
(1/2) I₂ (strictly positive definite with positive operator norm) and whose Pauli
expectations all vanish, yet ρ has rank 1 and is not positive definite.

Prior work: Carlo Beenakker's Bell-state counterexample noted in the discussion and
follow-up answer by Joseph Malkoun on MathOverflow 496887
(https://mathoverflow.net/questions/496887).
-/

namespace MO496887Disproof

open Matrix OMA.S_mo_496887
open scoped ComplexOrder Matrix.Norms.L2Operator

/-- Density matrix `|Φ⁺⟩⟨Φ⁺|` of the two-qubit Bell state `(1/√2)(|00⟩ + |11⟩)` at `k = 1`. -/
private noncomputable def bellRho : Matrix (Qubits 1) (Qubits 1) ℂ :=
  Matrix.of fun a b => if a.1 = a.2 ∧ b.1 = b.2 then (1 / 2 : ℂ) else 0

private lemma bellRho_isHermitian : bellRho.IsHermitian := by
  ext a b
  simp only [Matrix.conjTranspose_apply, bellRho, Matrix.of_apply]
  by_cases h1 : a.1 = a.2 <;> by_cases h2 : b.1 = b.2 <;> simp [h1, h2]

private lemma sum_fin_pow_one {α : Type*} [AddCommMonoid α] (f : Fin (2 ^ 1) → α) :
    ∑ i : Fin (2 ^ 1), f i = f 0 + f 1 :=
  Fin.sum_univ_two f

private lemma fin_zero_ne_one_pow : (0 : Fin (2 ^ 1)) ≠ 1 := by decide
private lemma fin_one_ne_zero_pow : (1 : Fin (2 ^ 1)) ≠ 0 := by decide
private lemma fin_one_ne_zero_two : (1 : Fin 2) ≠ 0 := by decide

private lemma bellRho_posSemidef : bellRho.PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨bellRho_isHermitian, fun x => ?_⟩
  have hval : star x ⬝ᵥ bellRho.mulVec x =
      (1 / 2 : ℂ) * (star (x (0, 0) + x (1, 1)) * (x (0, 0) + x (1, 1))) := by
    simp only [dotProduct, Matrix.mulVec, bellRho, Matrix.of_apply, Pi.star_apply,
      Fintype.sum_prod_type, sum_fin_pow_one, Fin.sum_univ_two, Fin.isValue]
    simp only [and_true, Fin.zero_ne_one, fin_one_ne_zero_pow, and_false,
      ite_true, ite_false, zero_mul, add_zero, zero_add, mul_zero, star_add]
    ring
  rw [hval]
  set z : ℂ := x (0, 0) + x (1, 1)
  have hz : star z * z = ((Complex.normSq z : ℝ) : ℂ) := by
    rw [mul_comm, RCLike.star_def, Complex.mul_conj]
  rw [hz]
  have hcast : (1 / 2 : ℂ) * ((Complex.normSq z : ℝ) : ℂ) =
      (((1 / 2 : ℝ) * Complex.normSq z : ℝ) : ℂ) := by push_cast; ring
  rw [hcast, Complex.zero_le_real]
  exact mul_nonneg (by norm_num) (Complex.normSq_nonneg z)

private lemma bellRho_trace : bellRho.trace = 1 := by
  simp only [Matrix.trace, Matrix.diag, bellRho, Matrix.of_apply,
    Fintype.sum_prod_type, sum_fin_pow_one, Fin.sum_univ_two, Fin.isValue]
  simp only [and_self, Fin.zero_ne_one, fin_one_ne_zero_pow,
    ite_true, ite_false, add_zero, zero_add]
  norm_num

private lemma marginal_bellRho :
    marginal bellRho = (1 / 2 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  ext a a'
  fin_cases a <;> fin_cases a' <;>
    simp [marginal, bellRho, Fin.sum_univ_two]

private lemma marginal_bellRho_posDef : (marginal bellRho).PosDef := by
  rw [marginal_bellRho, Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨?_, fun x hx => ?_⟩
  · ext a b
    fin_cases a <;> fin_cases b <;> simp
  · have hval : star x ⬝ᵥ (((1 / 2 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)).mulVec x) =
        (((1 / 2 : ℝ) * (Complex.normSq (x 0) + Complex.normSq (x 1)) : ℝ) : ℂ) := by
      simp only [dotProduct, Matrix.mulVec, Matrix.smul_apply, Matrix.one_apply,
        Pi.star_apply, sum_fin_pow_one, Fin.sum_univ_two, Fin.isValue, smul_eq_mul,
        Fin.zero_ne_one, fin_one_ne_zero_pow, ite_true, ite_false, mul_one, mul_zero]
      have h0 : star (x 0) * x 0 = ((Complex.normSq (x 0) : ℝ) : ℂ) := by
        rw [mul_comm, RCLike.star_def, Complex.mul_conj]
      have h1 : star (x 1) * x 1 = ((Complex.normSq (x 1) : ℝ) : ℂ) := by
        rw [mul_comm, RCLike.star_def, Complex.mul_conj]
      push_cast
      linear_combination (1 / 2 : ℂ) * h0 + (1 / 2 : ℂ) * h1
    rw [hval, Complex.zero_lt_real]
    have hpos : 0 < Complex.normSq (x 0) + Complex.normSq (x 1) := by
      by_contra hle
      push Not at hle
      have h0 : Complex.normSq (x 0) = 0 :=
        le_antisymm (by linarith [Complex.normSq_nonneg (x 1)]) (Complex.normSq_nonneg (x 0))
      have h1 : Complex.normSq (x 1) = 0 :=
        le_antisymm (by linarith [Complex.normSq_nonneg (x 0)]) (Complex.normSq_nonneg (x 1))
      apply hx
      ext i
      fin_cases i
      · exact Complex.normSq_eq_zero.mp h0
      · exact Complex.normSq_eq_zero.mp h1
    linarith

private lemma expectation_bellRho (i : Fin 3) : expectation bellRho i = 0 := by
  fin_cases i <;>
    simp [expectation, bellRho, pauli, Matrix.trace, Matrix.diag, Matrix.mul_apply,
      Fintype.sum_prod_type, Fin.sum_univ_two]

private lemma norm_marginal_bellRho_pos : 0 < ‖marginal bellRho‖ := by
  rw [norm_pos_iff]
  intro h0
  have h00 := congrFun (congrFun h0 0) 0
  rw [marginal_bellRho] at h00
  simp at h00

private lemma not_bellRho_posDef : ¬ bellRho.PosDef := by
  intro hpd
  let v : Qubits 1 → ℂ := fun a => if a = (0, 1) then 1 else 0
  have hv_ne : v ≠ 0 := by
    intro h0
    have := congrFun h0 (0, 1)
    simp [v] at this
  have hlt : (0 : ℂ) < star v ⬝ᵥ bellRho.mulVec v :=
    (Matrix.posDef_iff_dotProduct_mulVec.mp hpd).2 hv_ne
  have hzero : star v ⬝ᵥ bellRho.mulVec v = 0 := by
    simp [v, dotProduct, Matrix.mulVec, bellRho]
  rw [hzero] at hlt
  exact lt_irrefl 0 hlt

end MO496887Disproof

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_496887.main) := by
  intro h
  have hpd := h 1 MO496887Disproof.bellRho
    MO496887Disproof.bellRho_posSemidef
    MO496887Disproof.bellRho_trace
    MO496887Disproof.marginal_bellRho_posDef
    (by
      simp only [MO496887Disproof.expectation_bellRho, norm_zero, zero_pow (by norm_num : 2 ≠ 0),
        Finset.sum_const_zero, Real.sqrt_zero]
      exact MO496887Disproof.norm_marginal_bellRho_pos)
  exact MO496887Disproof.not_bellRho_posDef hpd
