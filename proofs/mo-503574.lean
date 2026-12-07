import OMAStatements.S_mo_503574
import Mathlib

/-!
Take f x = (1 + cos (π x²)) / 2, C = 1, ε = 1/4. On the edge [M, M + 1/2^n] with M = 2^(n+1),
a simplicial realization g is affine, while f takes the values 1, 0, 1 at the increasing points
M, √(M² + 1), √(M² + 2) of that edge; no affine function stays within 1/4 of these three values.
-/

theorem OMA.solution : type_of% @OMA.S_mo_503574.main := by
  refine ⟨fun x => (1 + Real.cos (Real.pi * x ^ 2)) / 2, 1, 1 / 4, by fun_prop, ?_, one_pos,
    by norm_num, ?_, ?_⟩
  · intro x _
    have h1 := Real.neg_one_le_cos (Real.pi * x ^ 2)
    have h2 := Real.cos_le_one (Real.pi * x ^ 2)
    simp only [Set.mem_Icc]
    constructor <;> linarith
  · intro x y
    have h1 := Real.neg_one_le_cos (Real.pi * x ^ 2)
    have h2 := Real.cos_le_one (Real.pi * x ^ 2)
    have h3 := Real.neg_one_le_cos (Real.pi * y ^ 2)
    have h4 := Real.cos_le_one (Real.pi * y ^ 2)
    have h5 : 0 ≤ dist x y := dist_nonneg
    have h6 : |(1 + Real.cos (Real.pi * x ^ 2)) / 2 - (1 + Real.cos (Real.pi * y ^ 2)) / 2| ≤ 1 := by
      rw [abs_le]
      constructor <;> linarith
    exact (Real.dist_eq _ _).trans_le (h6.trans (by linarith))
  · intro n m g hg hclose
    obtain ⟨v, -, hv⟩ := hg
    have hpos : (0 : ℝ) < 2 ^ n := by positivity
    obtain ⟨M, hM⟩ : ∃ M : ℝ, M = 2 ^ n * 2 := ⟨_, rfl⟩
    obtain ⟨e, he⟩ : ∃ e : ℝ, e = 1 / 2 ^ n := ⟨_, rfl⟩
    have hee : 2 ^ n * e = 1 := by rw [he, mul_one_div_cancel hpos.ne']
    have he0 : 0 < e := by rw [he]; positivity
    have hM0 : 0 < M := by rw [hM]; positivity
    have hMe : M * e = 2 := by rw [hM]; linear_combination 2 * hee
    have key : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → g (M + t / 2 ^ n) =
        (1 - t) * OMA.S_mo_503574.dyadicVertex m (v (2 ^ (n + 1) * 2 ^ n)).val +
          t * OMA.S_mo_503574.dyadicVertex m (v (2 ^ (n + 1) * 2 ^ n + 1)).val := by
      intro t ht0 ht1
      have hj : OMA.S_mo_503574.dyadicVertex n (2 ^ (n + 1) * 2 ^ n) = M := by
        unfold OMA.S_mo_503574.dyadicVertex
        push_cast
        rw [hM, pow_succ, mul_div_assoc, div_self hpos.ne', mul_one]
      rw [← hj]
      exact hv _ t ht0 ht1
    generalize OMA.S_mo_503574.dyadicVertex m (v (2 ^ (n + 1) * 2 ^ n)).val = a at key
    generalize OMA.S_mo_503574.dyadicVertex m (v (2 ^ (n + 1) * 2 ^ n + 1)).val = b at key
    have gen : ∀ p, M ≤ p → p ≤ M + e →
        g p = (1 - (p - M) * 2 ^ n) * a + ((p - M) * 2 ^ n) * b := by
      intro p h1 h2
      have h3 : M + (p - M) * 2 ^ n / 2 ^ n = p := by
        rw [mul_div_assoc, div_self hpos.ne', mul_one]
        ring
      have h4 := key ((p - M) * 2 ^ n) (mul_nonneg (by linarith) hpos.le)
        (by nlinarith [mul_nonneg (sub_nonneg.2 h2) hpos.le])
      rw [h3] at h4
      exact h4
    obtain ⟨N, hN⟩ : ∃ N : ℕ, N = 2 ^ (2 * n + 1) := ⟨_, rfl⟩
    have hM2 : M ^ 2 = (N : ℝ) * 2 := by
      rw [hM, hN]
      push_cast
      ring
    have c0 : Real.cos (Real.pi * M ^ 2) = 1 := by
      rw [hM2, show Real.pi * ((N : ℝ) * 2) = N * (2 * Real.pi) by ring]
      exact Real.cos_nat_mul_two_pi N
    have s1 : Real.sqrt (M ^ 2 + 1) ^ 2 = M ^ 2 + 1 := Real.sq_sqrt (by positivity)
    have s2 : Real.sqrt (M ^ 2 + 2) ^ 2 = M ^ 2 + 2 := Real.sq_sqrt (by positivity)
    have c1 : Real.cos (Real.pi * Real.sqrt (M ^ 2 + 1) ^ 2) = -1 := by
      rw [s1, hM2, show Real.pi * ((N : ℝ) * 2 + 1) = N * (2 * Real.pi) + Real.pi by ring]
      exact Real.cos_nat_mul_two_pi_add_pi N
    have c2 : Real.cos (Real.pi * Real.sqrt (M ^ 2 + 2) ^ 2) = 1 := by
      rw [s2, hM2, show Real.pi * ((N : ℝ) * 2 + 2) = ((N + 1 : ℕ) : ℝ) * (2 * Real.pi) by
        push_cast; ring]
      exact Real.cos_nat_mul_two_pi (N + 1)
    have hp1 : M ≤ Real.sqrt (M ^ 2 + 1) := by
      calc M = Real.sqrt (M ^ 2) := (Real.sqrt_sq hM0.le).symm
        _ ≤ _ := Real.sqrt_le_sqrt (by linarith)
    have hp12 : Real.sqrt (M ^ 2 + 1) ≤ Real.sqrt (M ^ 2 + 2) := Real.sqrt_le_sqrt (by linarith)
    have hp2 : Real.sqrt (M ^ 2 + 2) ≤ M + e := by
      calc Real.sqrt (M ^ 2 + 2) ≤ Real.sqrt ((M + e) ^ 2) :=
            Real.sqrt_le_sqrt (by nlinarith [sq_nonneg e, hMe])
        _ = M + e := Real.sqrt_sq (by linarith)
    have f0 := hclose M
    have f1 := hclose (Real.sqrt (M ^ 2 + 1))
    have f2 := hclose (Real.sqrt (M ^ 2 + 2))
    simp only [Real.dist_eq, abs_le] at f0 f1 f2
    rw [c0, gen M le_rfl (by linarith)] at f0
    rw [c1, gen _ hp1 (by linarith)] at f1
    rw [c2, gen _ (hp1.trans hp12) hp2] at f2
    obtain ⟨-, f0⟩ := f0
    obtain ⟨f1, -⟩ := f1
    obtain ⟨-, f2⟩ := f2
    have ht1 : 0 ≤ (Real.sqrt (M ^ 2 + 1) - M) * 2 ^ n := mul_nonneg (sub_nonneg.2 hp1) hpos.le
    have ht12 : (Real.sqrt (M ^ 2 + 1) - M) * 2 ^ n ≤ (Real.sqrt (M ^ 2 + 2) - M) * 2 ^ n :=
      mul_le_mul_of_nonneg_right (by linarith) hpos.le
    rcases le_or_gt a b with hab | hab
    · nlinarith [mul_nonneg ht1 (sub_nonneg.2 hab)]
    · nlinarith [mul_nonneg (sub_nonneg.2 ht12) (sub_nonneg.2 hab.le)]
