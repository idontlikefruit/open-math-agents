import OMAStatements.S_mo_29266

open scoped BigOperators

theorem OMA.solution : type_of% @OMA.S_mo_29266.main := by
  intro n k A P i j hstep
  have hij : i ≠ j := fun h => by subst j; omega
  let δ : Fin n → ℂ := fun t =>
    (t.val : ℂ) * k ((P * Equiv.swap i j) t) - (t.val : ℂ) * k (P t)
  have hδ : (∑ t, δ t) = δ i + δ j := by
    rw [← Finset.sum_pair hij]
    apply (Finset.sum_subset (Finset.subset_univ _) ?_).symm
    intro t _ ht
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at ht
    simp [δ, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne ht.1 ht.2]
  have hdiff :
      (∑ t : Fin n, (t.val : ℂ) * k ((P * Equiv.swap i j) t)) -
        (∑ t : Fin n, (t.val : ℂ) * k (P t)) = k (P i) - k (P j) := by
    rw [← Finset.sum_sub_distrib]
    change (∑ t, δ t) = _
    rw [hδ]
    simp [δ, Equiv.Perm.mul_apply]
    rw [hstep]
    push_cast
    ring
  have hsign : (((P * Equiv.swap i j).sign : ℤ) : ℂ) = -((P.sign : ℤ) : ℂ) := by
    simp [Equiv.Perm.sign_mul, Equiv.Perm.sign_swap hij]
  have hne : ((P.sign : ℤ) : ℂ) ≠ 0 := by
    exact_mod_cast Units.ne_zero P.sign
  dsimp only [A]
  rw [hsign, sub_eq_iff_eq_add.mp hdiff, add_comm (k (P i) - k (P j)), mul_add, Complex.exp_add]
  field_simp [hne, Complex.exp_ne_zero]
