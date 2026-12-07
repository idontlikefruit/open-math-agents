import OMAStatements.S_mo_429424
import Mathlib

/-!
The map `(x, y) ↦ (x, x*y + 1)` sends the first set to the second (since `x*y ≠ 0`),
and `(u, v) ↦ (u, (v - 1)/u)` is its inverse; both inverse laws are field identities.
-/

theorem OMA.solution : type_of% @OMA.S_mo_429424.main := by
  intro S T
  let e : S ≃ T :=
    { toFun := fun p => ⟨(p.val.1, p.val.1 * p.val.2 + 1), p.prop.1, p.prop.2.2,
        fun h => mul_ne_zero p.prop.1 p.prop.2.1 (by linear_combination h)⟩
      invFun := fun q => ⟨(q.val.1, (q.val.2 - 1) / q.val.1), q.prop.1,
        div_ne_zero (sub_ne_zero.2 q.prop.2.2) q.prop.1, by
          show q.val.1 * ((q.val.2 - 1) / q.val.1) + 1 ≠ 0
          rw [mul_div_cancel₀ _ q.prop.1, sub_add_cancel]
          exact q.prop.2.1⟩
      left_inv := fun p => Subtype.ext (Prod.ext rfl (by
        show (p.val.1 * p.val.2 + 1 - 1) / p.val.1 = p.val.2
        rw [add_sub_cancel_right, mul_div_cancel_left₀ _ p.prop.1]))
      right_inv := fun q => Subtype.ext (Prod.ext rfl (by
        show q.val.1 * ((q.val.2 - 1) / q.val.1) + 1 = q.val.2
        rw [mul_div_cancel₀ _ q.prop.1, sub_add_cancel])) }
  exact ⟨e, fun _ => rfl⟩
