import OMAStatements.S_mo_277662
import Mathlib

namespace P277662
open OMA.S_mo_277662

theorem geo (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) :
    Summable (fun n : ℕ => ((1 - p) ^ 2) ^ n) ∧ Summable (fun n : ℕ => (1 - p) ^ n) ∧
    Summable (fun n : ℕ => (n : ℝ) * ((1 - p) ^ 2) ^ n) ∧
    Summable (fun n : ℕ => (n : ℝ) * (1 - p) ^ n) ∧
    ∑' n : ℕ, ((1 - p) ^ 2) ^ n = (1 - (1 - p) ^ 2)⁻¹ ∧
    ∑' n : ℕ, (1 - p) ^ n = (1 - (1 - p))⁻¹ ∧
    ∑' n : ℕ, (n : ℝ) * ((1 - p) ^ 2) ^ n = (1 - p) ^ 2 / (1 - (1 - p) ^ 2) ^ 2 ∧
    ∑' n : ℕ, (n : ℝ) * (1 - p) ^ n = (1 - p) / (1 - (1 - p)) ^ 2 := by
  have hq0 : 0 < 1 - p := by linarith
  have hq1 : 1 - p < 1 := by linarith
  have hr0 : 0 ≤ (1 - p) ^ 2 := by positivity
  have hr1 : (1 - p) ^ 2 < 1 := by nlinarith
  have hrn : ‖(1 - p) ^ 2‖ < 1 := by rw [Real.norm_eq_abs, abs_of_nonneg hr0]; exact hr1
  have hqn : ‖(1 - p)‖ < 1 := by rw [Real.norm_eq_abs, abs_of_pos hq0]; exact hq1
  refine ⟨summable_geometric_of_lt_one hr0 hr1, summable_geometric_of_lt_one hq0.le hq1, ?_, ?_,
    tsum_geometric_of_lt_one hr0 hr1, tsum_geometric_of_lt_one hq0.le hq1,
    tsum_coe_mul_geometric_of_norm_lt_one hrn, tsum_coe_mul_geometric_of_norm_lt_one hqn⟩
  · simpa using summable_pow_mul_geometric_of_norm_lt_one 1 hrn
  · simpa using summable_pow_mul_geometric_of_norm_lt_one 1 hqn

theorem e1 (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) (i : ℕ) : Pdiag p i * Real.log (Pdiag p i) =
    (2 * p ^ 2 * Real.log (1 - p)) * ((i : ℝ) * ((1 - p) ^ 2) ^ i) +
      (2 * p ^ 2 * Real.log p) * ((1 - p) ^ 2) ^ i := by
  have hq0 : 0 < 1 - p := by linarith
  simp only [Pdiag]
  have hl : Real.log (((1 - p) ^ i * p) ^ 2) = 2 * ((i : ℝ) * Real.log (1 - p) + Real.log p) := by
    rw [Real.log_pow, Real.log_mul (pow_pos hq0 i).ne' hp0.ne', Real.log_pow]
    push_cast; ring
  have h1 : ((1 - p) ^ i * p) ^ 2 = p ^ 2 * ((1 - p) ^ 2) ^ i := by
    rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm i 2]; ring
  rw [hl, h1]; ring

theorem e2 (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) (x : ℕ × ℕ) : Poff p x * Real.log (Poff p x) =
    (2 * p ^ 2 * (1 - p) * (Real.log 2 + 2 * Real.log p + Real.log (1 - p))) *
        (((1 - p) ^ 2) ^ x.1 * (1 - p) ^ x.2) +
      (4 * p ^ 2 * (1 - p) * Real.log (1 - p)) * (((x.1 : ℝ) * ((1 - p) ^ 2) ^ x.1) * (1 - p) ^ x.2) +
      (2 * p ^ 2 * (1 - p) * Real.log (1 - p)) * (((1 - p) ^ 2) ^ x.1 * ((x.2 : ℝ) * (1 - p) ^ x.2)) := by
  have hq0 : 0 < 1 - p := by linarith
  obtain ⟨a, b⟩ := x
  simp only [Poff]
  have hA : 0 < (1 - p) ^ a * p := mul_pos (pow_pos hq0 a) hp0
  have hB : 0 < (1 - p) ^ (a + b + 1) * p := mul_pos (pow_pos hq0 _) hp0
  have h2A : (2 : ℝ) * ((1 - p) ^ a * p) ≠ 0 := by positivity
  have hl : Real.log (2 * ((1 - p) ^ a * p) * ((1 - p) ^ (a + b + 1) * p)) =
      Real.log 2 + 2 * Real.log p + (2 * (a : ℝ) + b + 1) * Real.log (1 - p) := by
    rw [Real.log_mul h2A hB.ne', Real.log_mul (by norm_num) hA.ne',
      Real.log_mul (pow_pos hq0 a).ne' hp0.ne', Real.log_mul (pow_pos hq0 _).ne' hp0.ne',
      Real.log_pow, Real.log_pow]
    push_cast; ring
  have hpw : (1 - p) ^ (a + b + 1) = (1 - p) ^ a * (1 - p) ^ b * (1 - p) := by
    rw [pow_succ, pow_add]
  have hsq : ((1 - p) ^ 2) ^ a = (1 - p) ^ a * (1 - p) ^ a := by
    rw [← pow_mul, mul_comm, pow_mul, sq]
  rw [hl, hpw, hsq]
  ring

theorem s1 (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) :
    ∑' i : ℕ, Pdiag p i * Real.log (Pdiag p i) =
      (2 * p ^ 2 * Real.log (1 - p)) * ((1 - p) ^ 2 / (1 - (1 - p) ^ 2) ^ 2) +
        (2 * p ^ 2 * Real.log p) * (1 - (1 - p) ^ 2)⁻¹ := by
  obtain ⟨sR, -, sIR, -, tR, -, tIR, -⟩ := geo p hp0 hp1
  rw [tsum_congr (e1 p hp0 hp1), (sIR.mul_left _).tsum_add (sR.mul_left _),
    tsum_mul_left, tsum_mul_left, tR, tIR]

theorem prodS {f g : ℕ → ℝ} (hf : Summable f) (hg : Summable g) (nf : ∀ n, 0 ≤ f n)
    (ng : ∀ n, 0 ≤ g n) : Summable (fun x : ℕ × ℕ => f x.1 * g x.2) ∧
    ∑' x : ℕ × ℕ, f x.1 * g x.2 = (∑' n, f n) * ∑' n, g n := by
  have h := Summable.mul_of_nonneg hf hg nf ng
  exact ⟨h, (hf.tsum_mul_tsum hg h).symm⟩

theorem s2 (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) :
    ∑' x : ℕ × ℕ, Poff p x * Real.log (Poff p x) =
      (2 * p ^ 2 * (1 - p) * (Real.log 2 + 2 * Real.log p + Real.log (1 - p))) *
          ((1 - (1 - p) ^ 2)⁻¹ * (1 - (1 - p))⁻¹) +
        (4 * p ^ 2 * (1 - p) * Real.log (1 - p)) *
          ((1 - p) ^ 2 / (1 - (1 - p) ^ 2) ^ 2 * (1 - (1 - p))⁻¹) +
        (2 * p ^ 2 * (1 - p) * Real.log (1 - p)) *
          ((1 - (1 - p) ^ 2)⁻¹ * ((1 - p) / (1 - (1 - p)) ^ 2)) := by
  have hq0 : 0 < 1 - p := by linarith
  obtain ⟨sR, sQ, sIR, sDQ, tR, tQ, tIR, tDQ⟩ := geo p hp0 hp1
  have nR : ∀ n : ℕ, 0 ≤ ((1 - p) ^ 2) ^ n := fun n => pow_nonneg (sq_nonneg _) n
  have nQ : ∀ n : ℕ, 0 ≤ (1 - p) ^ n := fun n => pow_nonneg hq0.le n
  have nIR : ∀ n : ℕ, 0 ≤ (n : ℝ) * ((1 - p) ^ 2) ^ n :=
    fun n => mul_nonneg (Nat.cast_nonneg n) (nR n)
  have nDQ : ∀ n : ℕ, 0 ≤ (n : ℝ) * (1 - p) ^ n := fun n => mul_nonneg (Nat.cast_nonneg n) (nQ n)
  obtain ⟨sRQ, pRQ⟩ := prodS sR sQ nR nQ
  obtain ⟨sIRQ, pIRQ⟩ := prodS sIR sQ nIR nQ
  obtain ⟨sRDQ, pRDQ⟩ := prodS sR sDQ nR nDQ
  rw [tsum_congr (e2 p hp0 hp1),
    ((sRQ.mul_left _).add (sIRQ.mul_left _)).tsum_add (sRDQ.mul_left _),
    (sRQ.mul_left _).tsum_add (sIRQ.mul_left _),
    tsum_mul_left, tsum_mul_left, tsum_mul_left, pRQ, pIRQ, pRDQ, tR, tQ, tIR, tDQ]

theorem alg (p L2 Lp Lq : ℝ) (hp0 : 0 < p) (hp1 : p < 1) :
    ((2 * p ^ 2 * Lq) * ((1 - p) ^ 2 / (1 - (1 - p) ^ 2) ^ 2) +
        (2 * p ^ 2 * Lp) * (1 - (1 - p) ^ 2)⁻¹) +
      ((2 * p ^ 2 * (1 - p) * (L2 + 2 * Lp + Lq)) * ((1 - (1 - p) ^ 2)⁻¹ * (1 - (1 - p))⁻¹) +
        (4 * p ^ 2 * (1 - p) * Lq) * ((1 - p) ^ 2 / (1 - (1 - p) ^ 2) ^ 2 * (1 - (1 - p))⁻¹) +
        (2 * p ^ 2 * (1 - p) * Lq) * ((1 - (1 - p) ^ 2)⁻¹ * ((1 - p) / (1 - (1 - p)) ^ 2))) =
      (2 - 2 * p) / (2 - p) * L2 + 2 * Lp + (2 - 2 * p) / p * Lq := by
  have h1r : 1 - (1 - p) ^ 2 = p * (2 - p) := by ring
  have h1q : 1 - (1 - p) = p := by ring
  have h2p : 2 - p ≠ 0 := by linarith
  have hp : p ≠ 0 := hp0.ne'
  rw [h1r, h1q]
  field_simp
  ring

end P277662

theorem OMA.solution : type_of% @OMA.S_mo_277662.main := by
  intro p hp0 hp1
  unfold OMA.S_mo_277662.entropy2
  rw [P277662.s1 p hp0 hp1, P277662.s2 p hp0 hp1]
  exact P277662.alg p _ _ _ hp0 hp1
