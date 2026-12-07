import OMAStatements.S_mo_503992
import Mathlib

open MvPolynomial

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_503992.main) := by
  intro h
  have ha : (HahnSeries.single (-((1 : ℕ) : ℤ)) (1 : ℂ) : HahnSeries ℤ ℂ) ≠ 0 := by
    rw [Ne, HahnSeries.single_eq_zero_iff]; exact one_ne_zero
  obtain ⟨p, q, hf, hdeg⟩ := h 1 0 (X 0) (HahnSeries.single (-((1 : ℕ) : ℤ)) (1 : ℂ))
    (fun i => i.elim0) Nat.one_pos ha
    (by simp [OMA.S_mo_503992.atInfinity])
    (fun i => i.elim0) (fun i => i.elim0)
  have hX : weightedTotalDegree' (![0, 1] : Fin 2 → ℕ) (X 0 : MvPolynomial (Fin 2) ℂ) ≤ ((0 : ℕ) : WithBot ℕ) := by
    unfold weightedTotalDegree'
    apply Finset.sup_le
    intro s hs
    rw [support_X] at hs
    simp only [Finset.mem_singleton] at hs
    subst hs
    simp [Finsupp.weight_apply, Finsupp.sum_single_index]
  by_cases hq : q = 0
  · subst hq
    have h2 := congrArg (MvPolynomial.aeval (![Polynomial.X, 0] : Fin 2 → Polynomial ℂ)) hf
    simp only [map_pow, add_zero, aeval_X] at h2
    have h3 := congrArg Polynomial.natDegree h2
    rw [Polynomial.natDegree_pow] at h3
    simp at h3
    omega
  · have hne : weightedTotalDegree' (![0, 1] : Fin 2 → ℕ) q ≠ ⊥ := by
      rw [Ne, weightedTotalDegree'_eq_bot_iff]; exact hq
    obtain ⟨k, hk⟩ := WithBot.ne_bot_iff_exists.mp hne
    have := hdeg.trans hX
    rw [← hk] at this
    simp at this
    norm_cast at this
