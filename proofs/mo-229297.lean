import OMAStatements.S_mo_229297
import Mathlib

open MeasureTheory ProbabilityTheory

theorem OMA.solution : type_of% @OMA.S_mo_229297.main := by
  intro Ω _ μ _ n X δ t hn hδ ht hX hind
  have hNpos : 0 < (n : ℝ) ^ (1 + δ) := by
    have : (0 : ℝ) < n := by exact_mod_cast hn
    positivity
  set N := (n : ℝ) ^ (1 + δ) with hN
  set S : Ω → ℝ := ∑ i, X i with hS
  have hSm : MemLp S 2 μ := memLp_finset_sum' _ (fun i _ => hX i)
  have hint : μ[S] = ∑ i, ∫ u, X i u ∂μ := by
    simp only [hS, Finset.sum_apply]
    rw [integral_finset_sum _ (fun i _ => (hX i).integrable one_le_two)]
  have hvar : variance S μ = ∑ i, variance (X i) μ :=
    IndepFun.variance_sum (fun i _ => hX i)
      (fun i _ j _ hij => hind (Set.mem_univ i) (Set.mem_univ j) hij)
  have hset : {ω | t ≤ |(∑ i, X i ω) / N - (∑ i, ∫ u, X i u ∂μ) / N|} =
      {ω | N * t ≤ |S ω - μ[S]|} := by
    ext ω
    show _ ↔ N * t ≤ |S ω - μ[S]|
    rw [hint]
    simp only [Set.mem_setOf_eq, hS, Finset.sum_apply]
    rw [← sub_div, abs_div, abs_of_pos hNpos, le_div_iff₀ hNpos, mul_comm]
  rw [hset, ← hvar]
  exact meas_ge_le_variance_div_sq hSm (by positivity)
