import OMAStatements.S_mo_168474

-- Problem: MO 168474 (for n ≥ 2 there is a nonzero {−1,0,1}-valued vector on Fin n whose
-- coordinate sum vanishes)
-- Credit: @dashu-code

theorem OMA.solution : type_of% @OMA.S_mo_168474.main := by
  intro n hn
  haveI : NeZero n := ⟨by omega⟩
  have hn1 : 1 < n := by omega
  have h01 : (0 : Fin n) ≠ 1 := by
    intro h
    have hv : ((0 : Fin n) : ℕ) = ((1 : Fin n) : ℕ) := congrArg Fin.val h
    rw [Fin.val_zero, Fin.val_one', Nat.mod_eq_of_lt hn1] at hv
    exact Nat.zero_ne_one hv
  let v : Fin n → ℤ := fun i => if i = 0 then 1 else if i = 1 then -1 else 0
  refine ⟨v, ?_, ?_, ?_⟩
  · intro h
    have h0 := congrFun h 0
    simp [v, h01] at h0
  · intro i
    by_cases h0 : i = 0
    · subst h0
      simp [v, h01]
    · by_cases h1 : i = 1
      · subst h1
        simp [v, Ne.symm h01]
      · simp [v, h0, h1]
  · intro i
    simp only [one_mul]
    have hdecomp : ∀ x : Fin n, v x = (if x = 0 then (1 : ℤ) else 0) + (if x = 1 then (-1 : ℤ) else 0) := by
      intro x
      by_cases h0 : x = 0
      · subst h0; simp [v, h01]
      · by_cases h1 : x = 1
        · subst h1; simp [v, Ne.symm h01]
        · simp [v, h0, h1]
    rw [show (∑ x : Fin n, v x) =
        ∑ x : Fin n, ((if x = 0 then (1 : ℤ) else 0) + (if x = 1 then (-1 : ℤ) else 0))
        from Finset.sum_congr rfl (fun x _ => hdecomp x)]
    rw [Finset.sum_add_distrib]
    simp
