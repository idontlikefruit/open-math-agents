import OMAStatements.S_mo_248049

/-!
# Proof of OMA.S_mo_248049.main

The McCormick inequalities `feasible z w` over `Bool` enforce `w i j = z i && z j`
by exhaustive case split on the three booleans, identifying `linear _ w` with
`quadratic _ z`. Choosing `zOpt` maximizing the ratio `quadratic a z / quadratic b z`
over the nonempty finite set where both quadratic forms are positive yields both
Dinkelbach equivalences directly.
-/

namespace OMA.P_mo_248049

open OMA.S_mo_248049

private lemma feasible_iff {m : ℕ} (z : Fin m → Bool) (w : Fin m → Fin m → Bool) :
    feasible z w ↔ ∀ i j, w i j = (z i && z j) := by
  constructor
  · intro h i j
    have h1 := (h i j).1
    have h2 := (h i j).2.1
    have h3 := (h i j).2.2
    cases hwij : w i j <;> cases hzi : z i <;> cases hzj : z j <;>
      simp [hwij, hzi, hzj, binary] at h1 h2 h3 ⊢ <;> linarith
  · intro h i j
    rw [h i j]
    cases z i <;> cases z j <;> norm_num [binary]

private lemma linear_eq_quadratic {m : ℕ} (c : Fin m → Fin m → ℝ)
    {z : Fin m → Bool} {w : Fin m → Fin m → Bool} (h : feasible z w) :
    linear c w = quadratic c z := by
  have hw := (feasible_iff z w).mp h
  dsimp [linear, quadratic]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [hw i j, mul_assoc]
  congr 1
  cases z i <;> cases z j <;> simp [binary]

end OMA.P_mo_248049

open OMA.S_mo_248049 OMA.P_mo_248049 in
theorem OMA.solution : type_of% @OMA.S_mo_248049.main := by
  intro m a b _ _ h₀
  refine ⟨feasible_iff, ?_⟩
  let S : Finset (Fin m → Bool) := Finset.univ.filter fun z => 0 < quadratic a z ∧ 0 < quadratic b z
  have hS : S.Nonempty := by
    obtain ⟨z₀, hz₀⟩ := h₀
    exact ⟨z₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz₀⟩⟩
  obtain ⟨zOpt, hzOpt_mem, hzOpt_max⟩ :=
    Finset.exists_max_image S (fun z => quadratic a z / quadratic b z) hS
  have hzOpt_pos : 0 < quadratic a zOpt ∧ 0 < quadratic b zOpt := (Finset.mem_filter.mp hzOpt_mem).2
  refine ⟨zOpt, hzOpt_pos, fun t => ?_⟩
  let optimum := quadratic a zOpt / quadratic b zOpt
  let wOpt : Fin m → Fin m → Bool := fun i j => zOpt i && zOpt j
  have hwOpt_feas : feasible zOpt wOpt := (feasible_iff zOpt wOpt).mpr fun _ _ => rfl
  have hwaOpt : linear a wOpt = quadratic a zOpt := linear_eq_quadratic a hwOpt_feas
  have hwbOpt : linear b wOpt = quadratic b zOpt := linear_eq_quadratic b hwOpt_feas
  constructor
  · constructor
    · intro ht
      refine ⟨zOpt, wOpt, hwOpt_feas, hwaOpt ▸ hzOpt_pos.1, hwbOpt ▸ hzOpt_pos.2, ?_⟩
      rw [hwaOpt, hwbOpt, sub_pos]
      exact (lt_div_iff₀ hzOpt_pos.2).mp ht
    · rintro ⟨z, w, hzw, hwa, hwb, hpos⟩
      have hqa : quadratic a z = linear a w := (linear_eq_quadratic a hzw).symm
      have hqb : quadratic b z = linear b w := (linear_eq_quadratic b hzw).symm
      have hzS : z ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hqa ▸ hwa, hqb ▸ hwb⟩
      have hmax : quadratic a z / quadratic b z ≤ optimum := hzOpt_max z hzS
      have hlt : t < quadratic a z / quadratic b z := by
        rw [lt_div_iff₀ (hqb ▸ hwb), hqa, hqb]
        linarith
      exact hlt.trans_le hmax
  · constructor
    · rintro rfl
      constructor
      · refine ⟨zOpt, wOpt, hwOpt_feas, hwaOpt ▸ hzOpt_pos.1, hwbOpt ▸ hzOpt_pos.2, ?_⟩
        rw [hwaOpt, hwbOpt, div_mul_cancel₀ _ hzOpt_pos.2.ne', sub_self]
      · intro z w hzw hwa hwb
        have hqa : quadratic a z = linear a w := (linear_eq_quadratic a hzw).symm
        have hqb : quadratic b z = linear b w := (linear_eq_quadratic b hzw).symm
        have hzS : z ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hqa ▸ hwa, hqb ▸ hwb⟩
        have hmax : quadratic a z / quadratic b z ≤ optimum := hzOpt_max z hzS
        rw [← hqa, ← hqb, sub_nonpos]
        exact (div_le_iff₀ (hqb ▸ hwb)).mp hmax
    · rintro ⟨⟨z, w, hzw, hwa, hwb, hzero⟩, hle⟩
      have hqa : quadratic a z = linear a w := (linear_eq_quadratic a hzw).symm
      have hqb : quadratic b z = linear b w := (linear_eq_quadratic b hzw).symm
      have hzS : z ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hqa ▸ hwa, hqb ▸ hwb⟩
      have hmax : quadratic a z / quadratic b z ≤ optimum := hzOpt_max z hzS
      have ht_le : t ≤ optimum := by
        have ht_eq : t = quadratic a z / quadratic b z := by
          rw [eq_div_iff (hqb ▸ hwb).ne', hqa, hqb]
          linarith
        exact ht_eq ▸ hmax
      have hopt_le : optimum ≤ t := by
        have hopt_le' := hle zOpt wOpt hwOpt_feas (hwaOpt ▸ hzOpt_pos.1) (hwbOpt ▸ hzOpt_pos.2)
        rw [hwaOpt, hwbOpt, sub_nonpos] at hopt_le'
        exact (div_le_iff₀ hzOpt_pos.2).mpr hopt_le'
      exact le_antisymm ht_le hopt_le
