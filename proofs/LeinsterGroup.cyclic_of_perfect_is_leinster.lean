import FormalConjectures.Wikipedia.LeinsterGroup

-- Based on the accepted kernel-bijection proof by savioxavier and subsequent contributors.
open Nat

open scoped IsMulCommutative in
theorem OMA.solution : type_of% @LeinsterGroup.cyclic_of_perfect_is_leinster := by
  intro G _ _ _ h
  change _ = _
  rw [← (perfect_iff_sum_divisors_eq_two_mul h.2).1 h]
  have c := IsCyclic.card_powMonoidHom_ker G
  refine Finset.sum_nbij' (fun H ↦ Nat.card H.1) (fun d ↦ ⟨(powMonoidHom d).ker, inferInstance⟩)
    (fun H _ ↦ by simpa [mem_divisors] using H.1.card_subgroup_dvd_card)
    (by simp) (fun H _ ↦ Subtype.ext ?_)
    (by simp_all [c, mem_divisors, gcd_eq_right_iff_dvd]) (by simp)
  symm
  apply Subgroup.eq_of_le_of_card_ge
  · exact fun x hx ↦ orderOf_dvd_iff_pow_eq_one.1 (H.1.orderOf_dvd_natCard hx)
  · rw [c]; exact gcd_le_right _ card_pos
