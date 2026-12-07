import OMAStatements.S_oeis_a218851

/-!
Proof of `OMA.S_oeis_a218851.main`: refutation of the `k`-tuple conjecture for OEIS A218851.

For `g(n) = n + sin(n) / (2 * sin(1/2))`, the trig identity
`sin(n + 2) - sin(n) = 2 * cos(n + 1) * sin(1) = 4 * cos(n + 1) * sin(1/2) * cos(1/2)`
yields `g(n + 2) - g(n) = 2 + 2 * cos(n + 1) * cos(1/2) ≥ 2 * (1 - cos(1/2)) > 0`.
Hence for all sufficiently large `n`, `g(n) ≥ 0` and
`(g(n + 2) * log(n + 2) - g(n) * log(n)) ≥ 2 * (1 - cos(1/2)) * log(n) ≥ 4`,
so `sequence (n + 2) - sequence n ≥ 8 > 6`, making the admissible triple `(0, 2, 6)`
impossible beyond a bounded threshold.
-/

namespace OMA.S_oeis_a218851.Proof

private noncomputable def g (n : ℕ) : ℝ :=
  (n : ℝ) + Real.sin (n : ℝ) / (2 * Real.sin (1 / 2))

private noncomputable def f (n : ℕ) : ℝ :=
  g n * Real.log (n : ℝ)

private lemma sin_half_pos : 0 < Real.sin (1 / 2) :=
  Real.sin_pos_of_pos_of_lt_pi (by norm_num) (by linarith [Real.pi_gt_three])

private lemma cos_half_pos : 0 < Real.cos (1 / 2) :=
  Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three], by linarith [Real.pi_gt_three]⟩

private lemma cos_half_lt_one : Real.cos (1 / 2) < 1 := by
  have hlt := Real.strictAntiOn_cos
    ⟨le_rfl, Real.pi_pos.le⟩
    ⟨by norm_num, by linarith [Real.pi_gt_three]⟩
    (by norm_num : (0 : ℝ) < 1 / 2)
  simpa [Real.cos_zero] using hlt

private lemma g_step_ge (n : ℕ) :
    2 * (1 - Real.cos (1 / 2)) ≤ g (n + 2) - g n := by
  have hs0 : 2 * Real.sin (1 / 2) ≠ 0 := by linarith [sin_half_pos]
  have hsin_diff : Real.sin ((n : ℝ) + 2) - Real.sin (n : ℝ) =
      4 * Real.cos ((n : ℝ) + 1) * Real.sin (1 / 2) * Real.cos (1 / 2) := by
    have h1 : (n : ℝ) + 2 = ((n : ℝ) + 1) + 1 := by ring
    have h2 : (n : ℝ) = ((n : ℝ) + 1) - 1 := by ring
    have hs1 : Real.sin 1 = 2 * Real.sin (1 / 2) * Real.cos (1 / 2) := by
      simpa [show (2 : ℝ) * (1 / 2) = 1 by norm_num] using Real.sin_two_mul (1 / 2)
    rw [h1]
    nth_rw 2 [h2]
    rw [Real.sin_add, Real.sin_sub, hs1]
    ring
  have hdiff : g (n + 2) - g n = 2 + 2 * Real.cos ((n : ℝ) + 1) * Real.cos (1 / 2) := by
    dsimp [g]
    push_cast
    calc
      (n : ℝ) + 2 + Real.sin ((n : ℝ) + 2) / (2 * Real.sin (1 / 2)) -
          ((n : ℝ) + Real.sin (n : ℝ) / (2 * Real.sin (1 / 2)))
          = 2 + (Real.sin ((n : ℝ) + 2) - Real.sin (n : ℝ)) / (2 * Real.sin (1 / 2)) := by ring
      _ = 2 + (4 * Real.cos ((n : ℝ) + 1) * Real.sin (1 / 2) * Real.cos (1 / 2)) /
            (2 * Real.sin (1 / 2)) := by rw [hsin_diff]
      _ = 2 + (2 * Real.cos ((n : ℝ) + 1) * Real.cos (1 / 2)) * (2 * Real.sin (1 / 2)) /
            (2 * Real.sin (1 / 2)) := by ring
      _ = 2 + 2 * Real.cos ((n : ℝ) + 1) * Real.cos (1 / 2) := by
            rw [mul_div_cancel_right₀ _ hs0]
  have hcos_ge : -1 ≤ Real.cos ((n : ℝ) + 1) := Real.neg_one_le_cos _
  have hprod : (-1 : ℝ) * (2 * Real.cos (1 / 2)) ≤ Real.cos ((n : ℝ) + 1) * (2 * Real.cos (1 / 2)) :=
    mul_le_mul_of_nonneg_right hcos_ge (by linarith [cos_half_pos])
  rw [hdiff]
  linarith

end OMA.S_oeis_a218851.Proof

open OMA.S_oeis_a218851 OMA.S_oeis_a218851.Proof in
theorem OMA.solution : type_of% @OMA.S_oeis_a218851.main := by
  intro hall
  let b : Fin 2 → ℕ := fun i => if i = 0 then 1 else 3
  have hb_mono : StrictMono b := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [b]
  have hb_pos : ∀ i : Fin 2, 0 < b i := by
    intro i
    fin_cases i <;> simp [b]
  have hinf := hall 2 b (by omega) hb_mono hb_pos
  let c : ℝ := 2 * (1 - Real.cos (1 / 2))
  have hc_pos : 0 < c := by
    dsimp [c]
    linarith [cos_half_lt_one]
  obtain ⟨N₁, hN₁⟩ := exists_nat_ge (1 / (2 * Real.sin (1 / 2)))
  obtain ⟨N₂, hN₂⟩ := exists_nat_ge (Real.exp (4 / c))
  let N₀ : ℕ := max (max N₁ 2) N₂
  have hex : ∃ n ∈ {n : ℕ | 1 ≤ n ∧ ∀ i : Fin 2,
      sequence (n + (i.val + 1)) = sequence n + 2 * (b i : ℤ)}, N₀ ≤ n := by
    by_contra hno
    apply hinf
    refine (Finset.Iic N₀).finite_toSet.subset (fun n hn => ?_)
    simp only [Finset.coe_Iic, Set.mem_Iic]
    by_contra hgt
    exact hno ⟨n, hn, le_of_not_ge hgt⟩
  obtain ⟨n, ⟨_, hn_eq⟩, hn_ge⟩ := hex
  have hnN1 : N₁ ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hn_ge
  have hn2 : 2 ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hn_ge
  have hnN2 : N₂ ≤ n := le_trans (le_max_right _ _) hn_ge
  have hg_nonneg : 0 ≤ g n := by
    have h1 : (1 / (2 * Real.sin (1 / 2)) : ℝ) ≤ n := le_trans hN₁ (by exact_mod_cast hnN1)
    have hs_ge : (-1 : ℝ) / (2 * Real.sin (1 / 2)) ≤ Real.sin (n : ℝ) / (2 * Real.sin (1 / 2)) :=
      div_le_div_of_nonneg_right (Real.neg_one_le_sin _) (by linarith [sin_half_pos])
    rw [neg_div] at hs_ge
    dsimp [g]
    linarith
  have hn_pos : (0 : ℝ) < (n : ℝ) := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn2
    linarith
  have hlog_le : Real.log (n : ℝ) ≤ Real.log ((n + 2 : ℕ) : ℝ) :=
    Real.log_le_log hn_pos (by exact_mod_cast (by omega : n ≤ n + 2))
  have hlog_ge : 4 / c ≤ Real.log (n : ℝ) := by
    have hle : Real.exp (4 / c) ≤ n := le_trans hN₂ (by exact_mod_cast hnN2)
    calc
      4 / c = Real.log (Real.exp (4 / c)) := (Real.log_exp (4 / c)).symm
      _ ≤ Real.log (n : ℝ) := Real.log_le_log (Real.exp_pos _) hle
  have hlog_nonneg : 0 ≤ Real.log (n : ℝ) := by
    have : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
    exact Real.log_nonneg this
  have hf_ge : 4 ≤ f (n + 2) - f n := by
    have hstep : c ≤ g (n + 2) - g n := g_step_ge n
    have h1 : c * Real.log (n : ℝ) ≤ (g (n + 2) - g n) * Real.log ((n + 2 : ℕ) : ℝ) := by
      have htmp : c * Real.log (n : ℝ) ≤ c * Real.log ((n + 2 : ℕ) : ℝ) :=
        mul_le_mul_of_nonneg_left hlog_le hc_pos.le
      have htmp2 : c * Real.log ((n + 2 : ℕ) : ℝ) ≤ (g (n + 2) - g n) * Real.log ((n + 2 : ℕ) : ℝ) :=
        mul_le_mul_of_nonneg_right hstep (le_trans hlog_nonneg hlog_le)
      exact le_trans htmp htmp2
    have h2 : 0 ≤ g n * (Real.log ((n + 2 : ℕ) : ℝ) - Real.log (n : ℝ)) :=
      mul_nonneg hg_nonneg (sub_nonneg.mpr hlog_le)
    have hdecomp : f (n + 2) - f n =
        (g (n + 2) - g n) * Real.log ((n + 2 : ℕ) : ℝ) +
          g n * (Real.log ((n + 2 : ℕ) : ℝ) - Real.log (n : ℝ)) := by
      dsimp [f]
      ring
    have hc4 : 4 ≤ c * Real.log (n : ℝ) := by
      have hmul := mul_le_mul_of_nonneg_left hlog_ge hc_pos.le
      calc
        4 = c * (4 / c) := by field_simp [hc_pos.ne']
        _ ≤ c * Real.log (n : ℝ) := hmul
    rw [hdecomp]
    linarith
  have hseq := hn_eq 1
  change sequence (n + 2) = sequence n + 2 * ((3 : ℕ) : ℤ) at hseq
  have hfl_eq : Int.floor (f (n + 2)) = Int.floor (f n) + 3 := by
    dsimp [S_oeis_a218851.sequence] at hseq
    change 2 * Int.floor (f (n + 2)) + 1 = 2 * Int.floor (f n) + 1 + 6 at hseq
    omega
  have hf_lt : f (n + 2) - f n < 4 := by
    have hlt1 : f (n + 2) < (Int.floor (f (n + 2)) : ℝ) + 1 := Int.lt_floor_add_one _
    have hle2 : (Int.floor (f n) : ℝ) ≤ f n := Int.floor_le _
    have hfl_r : (Int.floor (f (n + 2)) : ℝ) = (Int.floor (f n) : ℝ) + 3 := by
      exact_mod_cast hfl_eq
    linarith
  linarith
