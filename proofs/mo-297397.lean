import OMAStatements.S_mo_297397
import Mathlib

/-!
Let `T m = ∑_{n ≤ m} M(m / n)`. Since `(m+1)/n = m/n + [n ∣ m+1]`, we get
`M((m+1)/n) = M(m/n) + [n ∣ m+1] μ((m+1)/n)`, hence
`T (m+1) = T m + ∑_{d ∣ m+1} μ d = T m + [m + 1 = 1]` (using `μ * ζ = 1`).
With `T 1 = 1`, induction gives `T N = 1` for every `N ≥ 1`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_297397.main := by
  have hM : ∀ x, OMA.S_mo_297397.M (x + 1) =
      OMA.S_mo_297397.M x + ArithmeticFunction.moebius (x + 1) := by
    intro x
    unfold OMA.S_mo_297397.M
    exact Finset.sum_Ioc_succ_top (Nat.zero_le _) _
  have hM0 : OMA.S_mo_297397.M 0 = 0 := by
    unfold OMA.S_mo_297397.M
    rw [Finset.Ioc_self, Finset.sum_empty]
  have hstep : ∀ m n, OMA.S_mo_297397.M ((m + 1) / n) = OMA.S_mo_297397.M (m / n) +
      if n ∣ m + 1 then ArithmeticFunction.moebius ((m + 1) / n) else 0 := by
    intro m n
    by_cases h : n ∣ m + 1
    · rw [if_pos h, Nat.succ_div_of_dvd h, hM]
    · rw [if_neg h, Nat.succ_div_of_not_dvd h, add_zero]
  have hdiv : ∀ x : ℕ, ∑ d ∈ x.divisors, ArithmeticFunction.moebius d = if x = 1 then 1 else 0 := by
    intro x
    rw [← ArithmeticFunction.coe_mul_zeta_apply, ArithmeticFunction.moebius_mul_coe_zeta,
      ArithmeticFunction.one_apply]
  have hT : ∀ m, ∑ n ∈ Finset.Ioc 0 (m + 1), OMA.S_mo_297397.M ((m + 1) / n) =
      ∑ n ∈ Finset.Ioc 0 m, OMA.S_mo_297397.M (m / n) + if m + 1 = 1 then 1 else 0 := by
    intro m
    have hf : {n ∈ Finset.Ioc 0 (m + 1) | n ∣ m + 1} = (m + 1).divisors := by
      ext n
      simp only [Finset.mem_filter, Finset.mem_Ioc, Nat.mem_divisors]
      constructor
      · rintro ⟨_, h⟩
        exact ⟨h, by omega⟩
      · rintro ⟨h, _⟩
        exact ⟨⟨Nat.pos_of_dvd_of_pos h (by omega), Nat.le_of_dvd (by omega) h⟩, h⟩
    rw [Finset.sum_congr rfl (fun n _ => hstep m n), Finset.sum_add_distrib,
      Finset.sum_Ioc_succ_top (Nat.zero_le m), Nat.div_eq_of_lt (by omega : m < m + 1), hM0,
      add_zero, ← Finset.sum_filter, hf, Nat.sum_div_divisors, hdiv]
  intro N hN
  obtain ⟨m, rfl⟩ : ∃ m, N = m + 1 := ⟨N - 1, by omega⟩
  clear hN
  induction m with
  | zero => rw [hT, if_pos rfl, Finset.Ioc_self, Finset.sum_empty, zero_add]
  | succ k ih => rw [hT, ih, if_neg (by omega), add_zero]
